use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    ops::Range,
};

use anyhow::{Context, Result, bail};
use gimli::{
    BaseAddresses, CallFrameInstruction, CieOrFde, DwEhPe, EhFrame, EndianSlice, LittleEndian,
    Pointer, Reader, UnwindSection, Vendor, constants,
};
use object::{
    Architecture, Endianness, Object, ObjectSection, ObjectSymbol, ObjectSymbolTable,
    RelocationFlags, RelocationTarget, SectionKind, SymbolKind,
    elf::{self, DynamicTag},
    read::elf::{Dyn, ElfFile64, FileHeader, ProgramHeader},
};
use rayon::prelude::*;

pub struct Segment<'a> {
    pub addr: u64,
    pub size: u64,
    pub align: u64,
    pub writable: bool,
    pub data: &'a [u8],
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ImportKind {
    Function,
    Data,
}

pub struct SymbolSlot {
    pub slot: u64,
    pub name: String,
    pub kind: ImportKind,
    pub weak: bool,
    pub addend: i64,
}

#[derive(Default)]
pub struct Init {
    pub init: Option<u64>,
    pub fini: Option<u64>,
    pub preinit_array: Option<Range<u64>>,
    pub init_array: Option<Range<u64>>,
    pub fini_array: Option<Range<u64>>,
}

pub struct Program<'a> {
    pub arch: Architecture,
    pub entry: u64,
    pub text: Range<u64>,
    pub segments: Vec<Segment<'a>>,
    pub code: Vec<Range<u64>>,
    pub tls: Option<Segment<'a>>,
    pub phdr: Option<u64>,
    pub phnum: u64,
    pub eh_frame_hdr: Option<u64>,
    pub init: Init,
    pub function_symbols: usize,
    pub symbols: BTreeMap<u64, u64>,
    // function and data symbols; local ones of different files can share a name
    pub names: BTreeMap<&'a str, BTreeSet<u64>>,
    // the end and the name of the symbol at each address
    pub(crate) located: BTreeMap<u64, (u64, &'a str)>,
    pub(crate) vtables: BTreeMap<u64, u64>,
    pub unwind: BTreeMap<u64, (u64, Option<u64>)>,
    // by function, the registers its unwind rules bring back: x0-x30, and v0-v31 from bit 32 on
    pub(crate) unwound: BTreeMap<u64, u64>,
    pub relative: Vec<(u64, u64)>,
    pub pointer_relocations: usize,
    pub code_pointers: BTreeSet<u64>,
    pub slots: Vec<SymbolSlot>,
    pub unhandled: Vec<u64>,
    pub stubs: BTreeMap<u64, String>,
    pub landing_pads: BTreeSet<u64>,
    // call-site ranges with a landing pad: start -> (end, pad)
    pub call_sites: BTreeMap<u64, (u64, u64)>,
    pub setjmp: BTreeSet<u64>,
    // plain accesses that the source makes through std::atomic, by the DWARF inlining records
    pub atomics: BTreeSet<u64>,
    pub needed: Vec<String>,
    pub imports: BTreeSet<String>,
    pub dlopen: BTreeSet<String>,
    pub compilers: Vec<String>,
    pub(crate) stand_in: bool,
}

impl<'a> Program<'a> {
    /// A program of empty functions that uses all a runtime defines, for a link that knows no game. `defined` tells
    /// the runtime's functions from its data.
    pub fn stand_in(defined: &'a BTreeMap<String, bool>) -> Self {
        let named = |prefix| defined.keys().filter_map(move |s| s.strip_prefix(prefix));
        let functions: BTreeSet<&str> = ["hook_", "wrap_", "sym_"]
            .into_iter()
            .flat_map(named)
            .chain(crate::placement::HOOKS)
            .collect();
        let code: &[u8] = vec![0xd65f_03c0u32.to_le_bytes(); functions.len()]
            .leak()
            .as_flattened();
        let end = code.len() as u64;
        let slots: Vec<_> = defined
            .iter()
            .filter_map(|(s, &function)| Some((s.strip_prefix("imp_")?, function)))
            .zip(0..)
            .map(|((name, function), i)| SymbolSlot {
                slot: end.next_multiple_of(8) + 8 * i,
                name: name.to_owned(),
                kind: match function {
                    true => ImportKind::Function,
                    false => ImportKind::Data,
                },
                weak: false,
                addend: 0,
            })
            .collect();
        let starts = || (0..end).step_by(4);
        Self {
            arch: Architecture::Aarch64,
            entry: 0,
            text: 0..end,
            segments: vec![Segment {
                addr: 0,
                size: end.next_multiple_of(8) + 8 * slots.len() as u64,
                align: 16,
                writable: false,
                data: code,
            }],
            code: std::iter::once(0..end).collect(),
            tls: None,
            phdr: None,
            phnum: 0,
            eh_frame_hdr: None,
            init: Init::default(),
            function_symbols: functions.len(),
            symbols: starts().map(|a| (a, a + 4)).collect(),
            names: functions
                .into_iter()
                .zip(starts().map(|a| BTreeSet::from([a])))
                .collect(),
            located: BTreeMap::new(),
            vtables: BTreeMap::new(),
            unwind: BTreeMap::new(),
            unwound: BTreeMap::new(),
            relative: Vec::new(),
            pointer_relocations: 0,
            code_pointers: BTreeSet::new(),
            slots,
            unhandled: Vec::new(),
            stubs: BTreeMap::new(),
            landing_pads: BTreeSet::new(),
            call_sites: BTreeMap::new(),
            setjmp: BTreeSet::new(),
            atomics: BTreeSet::new(),
            needed: Vec::new(),
            imports: BTreeSet::new(),
            dlopen: BTreeSet::new(),
            compilers: Vec::new(),
            stand_in: true,
        }
    }

    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let file = ElfFile64::<Endianness>::parse(data)?;
        let endian = file.endian();
        let (relative, symbolic) = match file.architecture() {
            Architecture::Aarch64 => (
                elf::R_AARCH64_RELATIVE,
                [
                    elf::R_AARCH64_GLOB_DAT,
                    elf::R_AARCH64_JUMP_SLOT,
                    elf::R_AARCH64_ABS64,
                ],
            ),
            Architecture::X86_64 => (
                elf::R_X86_64_RELATIVE,
                [
                    elf::R_X86_64_GLOB_DAT,
                    elf::R_X86_64_JUMP_SLOT,
                    elf::R_X86_64_64,
                ],
            ),
            arch => bail!("unsupported architecture {arch:?}"),
        };
        let section = |name| {
            file.section_by_name(name)
                .with_context(|| format!("no {name} section"))
        };
        let text = section(".text")?;
        let text = text.address()..text.address() + text.size();
        let code = file
            .sections()
            .filter(|s| s.kind() == SectionKind::Text)
            .map(|s| s.address()..s.address() + s.size())
            .collect();

        let mut segments = Vec::new();
        let mut tls = None;
        let mut phdr = None;
        let mut eh_frame_hdr = None;
        let mut init = Init::default();
        for ph in file.elf_program_headers() {
            let segment = || -> Result<Segment<'a>> {
                Ok(Segment {
                    addr: ph.p_vaddr(endian),
                    size: ph.p_memsz(endian),
                    align: ph.p_align(endian),
                    writable: ph.p_flags(endian).0 & elf::PF_W.0 != 0,
                    data: ph
                        .data(endian, data)
                        .map_err(|()| anyhow::anyhow!("segment out of file"))?,
                })
            };
            match ph.p_type(endian) {
                elf::PT_LOAD => segments.push(segment()?),
                elf::PT_TLS => tls = Some(segment()?),
                elf::PT_PHDR => phdr = Some(ph.p_vaddr(endian)),
                elf::PT_GNU_EH_FRAME => eh_frame_hdr = Some(ph.p_vaddr(endian)),
                elf::PT_DYNAMIC => {
                    let tags: BTreeMap<DynamicTag, u64> = ph
                        .dynamic(endian, data)?
                        .into_iter()
                        .flatten()
                        .map(|d| (d.d_tag(endian), d.d_val(endian)))
                        .collect();
                    let array = |at, size| {
                        Some(*tags.get(&at)?..tags.get(&at)? + tags.get(&size).copied()?)
                    };
                    init = Init {
                        init: tags.get(&elf::DT_INIT).copied(),
                        fini: tags.get(&elf::DT_FINI).copied(),
                        preinit_array: array(elf::DT_PREINIT_ARRAY, elf::DT_PREINIT_ARRAYSZ),
                        init_array: array(elf::DT_INIT_ARRAY, elf::DT_INIT_ARRAYSZ),
                        fini_array: array(elf::DT_FINI_ARRAY, elf::DT_FINI_ARRAYSZ),
                    };
                }
                _ => {}
            }
        }

        // without PT_PHDR the headers are mapped when the first segment starts at file offset 0
        let header = file.elf_header();
        let phdr = phdr.or_else(|| {
            let first = file
                .elf_program_headers()
                .iter()
                .find(|ph| ph.p_type(endian) == elf::PT_LOAD)?;
            (first.p_offset(endian) == 0).then(|| first.p_vaddr(endian) + header.e_phoff(endian))
        });
        let phnum = header.e_phnum(endian).into();

        let mut symbols = BTreeMap::new();
        let mut names: BTreeMap<_, BTreeSet<u64>> = BTreeMap::new();
        let mut located = BTreeMap::new();
        let mut vtables = BTreeMap::new();
        let mut function_symbols = 0;
        for s in file.symbols().filter(|s| {
            matches!(s.kind(), SymbolKind::Text | SymbolKind::Data)
                && s.is_definition()
                && s.size() > 0
        }) {
            names.entry(s.name()?).or_default().insert(s.address());
            let symbol = (s.address() + s.size(), s.name()?);
            let first = located.entry(s.address()).or_insert(symbol);
            *first = symbol.min(*first);
            if s.kind() == SymbolKind::Text {
                function_symbols += 1;
                let end = symbols.entry(s.address()).or_insert(0);
                *end = (*end).max(s.address() + s.size());
            } else if s.name()?.starts_with("_ZTV") && s.size() > 16 {
                // Itanium ABI offset-to-top and typeinfo precede the first method.
                vtables.insert(s.address() + 16, s.address() + s.size());
            }
        }

        let (mut unwind, mut unwound) = (BTreeMap::new(), BTreeMap::new());
        if let Some(eh) = file.section_by_name(".eh_frame") {
            let mut eh_frame = EhFrame::new(eh.data()?, LittleEndian);
            eh_frame.set_vendor(Vendor::AArch64);
            let bases = BaseAddresses::default()
                .set_eh_frame(eh.address())
                .set_text(text.start);
            let mut entries = eh_frame.entries(&bases);
            while let Some(entry) = entries.next()? {
                if let CieOrFde::Fde(fde) = entry {
                    let fde = fde.parse(UnwindSection::cie_from_offset)?;
                    let lsda = match fde.lsda() {
                        Some(Pointer::Direct(a)) => Some(a),
                        Some(Pointer::Indirect(_)) => bail!("indirect LSDA pointer"),
                        None => None,
                    };
                    unwind.insert(fde.initial_address(), (fde.end_address(), lsda));
                    let mut rules = fde.instructions(&eh_frame, &bases);
                    let mut all = 0;
                    while let Some(rule) = rules.next()? {
                        if let CallFrameInstruction::Offset { register, .. }
                        | CallFrameInstruction::OffsetExtendedSf { register, .. } = rule
                        {
                            all |= match register.0 {
                                n @ 0..31 => 1 << n,
                                n @ 64..96 => 1 << (n - 32),
                                _ => 0,
                            };
                        }
                    }
                    unwound.insert(fde.initial_address(), all);
                }
            }
        }

        let dynsyms = file.dynamic_symbol_table();
        let mut pointer_relocations = 0;
        let mut relative_relocs = Vec::new();
        let mut code_pointers = BTreeSet::new();
        let mut slots = Vec::new();
        let mut unhandled = Vec::new();
        for (offset, reloc) in file.dynamic_relocations().into_iter().flatten() {
            let RelocationFlags::Elf { r_type } = reloc.flags() else {
                unhandled.push(offset);
                continue;
            };
            if r_type == relative {
                let target = reloc.addend() as u64;
                relative_relocs.push((offset, target));
                if text.contains(&target) {
                    pointer_relocations += 1;
                    code_pointers.insert(target);
                }
            } else if symbolic.contains(&r_type)
                && let (RelocationTarget::Symbol(index), Some(table)) = (reloc.target(), &dynsyms)
                && let symbol = table.symbol_by_index(index)?
                && symbol.is_undefined()
                && !symbol.name()?.is_empty()
            {
                slots.push(SymbolSlot {
                    slot: offset,
                    name: symbol.name()?.to_owned(),
                    kind: match symbol.kind() {
                        SymbolKind::Text => ImportKind::Function,
                        _ => ImportKind::Data,
                    },
                    weak: symbol.is_weak(),
                    addend: reloc.addend(),
                });
            } else {
                unhandled.push(offset);
            }
        }

        let mut stubs = BTreeMap::new();
        if file.architecture() == Architecture::Aarch64 {
            let by_slot: BTreeMap<u64, &str> =
                slots.iter().map(|s| (s.slot, s.name.as_str())).collect();
            for s in file
                .sections()
                .filter(|s| s.name().is_ok_and(|n| n.starts_with(".plt")))
            {
                let words: Vec<u32> = s
                    .data()?
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|w| u32::from_le_bytes(*w))
                    .collect();
                for (i, pair) in words.windows(2).enumerate() {
                    let pc = s.address() + 4 * i as u64;
                    if let Some(slot) = plt_slot(pc, pair[0], pair[1])
                        && let Some(name) = by_slot.get(&slot)
                    {
                        stubs.insert(pc, (*name).to_owned());
                    }
                }
            }
        }

        let mut call_sites = BTreeMap::new();
        for (&start, &(_, lsda)) in &unwind {
            let Some(lsda) = lsda else { continue };
            let pads = segments
                .iter()
                .find(|s| s.addr <= lsda && lsda < s.addr + s.data.len() as u64)
                .and_then(|s| parse_lsda(&s.data[(lsda - s.addr) as usize..], start).ok())
                .with_context(|| format!("malformed LSDA at {lsda:#x}"))?;
            call_sites.extend(
                pads.into_iter()
                    .map(|(start, end, pad)| (start, (end, pad))),
            );
        }
        let landing_pads = call_sites.values().map(|&(_, pad)| pad).collect();
        let is_setjmp = |n: &str| SETJMP.contains(&n);
        let setjmp = file
            .symbols()
            .filter(|s| {
                s.kind() == SymbolKind::Text && s.is_definition() && s.name().is_ok_and(is_setjmp)
            })
            .map(|s| s.address())
            .chain(stubs.iter().filter(|(_, n)| is_setjmp(n)).map(|(&a, _)| a))
            .collect();

        let needed = file
            .import_libraries()?
            .map(|lib| lib.map(|lib| String::from_utf8_lossy(lib.name()).into_owned()))
            .collect::<object::Result<Vec<_>>>()?;
        let imports = file
            .dynamic_symbols()
            .filter(|s| s.is_undefined())
            .map(|s| s.name().map(str::to_owned))
            .collect::<object::Result<_>>()?;

        let mut dlopen = BTreeSet::new();
        for s in file.sections().filter(|s| {
            matches!(
                s.kind(),
                SectionKind::ReadOnlyData | SectionKind::ReadOnlyString
            )
        }) {
            for word in s.data()?.split(|&b| b == 0) {
                if let Ok(name) = std::str::from_utf8(word)
                    && is_soname(name)
                    && !needed.iter().any(|n| n == name)
                {
                    dlopen.insert(name.to_owned());
                }
            }
        }

        let compilers = match file.section_by_name(".comment") {
            Some(comment) => comment
                .data()?
                .split(|&b| b == 0)
                .filter(|s| !s.is_empty())
                .map(|s| String::from_utf8_lossy(s).into_owned())
                .collect(),
            None => Vec::new(),
        };

        Ok(Self {
            arch: file.architecture(),
            entry: file.entry(),
            text,
            segments,
            code,
            tls,
            phdr,
            phnum,
            eh_frame_hdr,
            init,
            function_symbols,
            symbols,
            names,
            located,
            vtables,
            unwind,
            unwound,
            relative: relative_relocs,
            pointer_relocations,
            code_pointers,
            slots,
            unhandled,
            stubs,
            landing_pads,
            call_sites,
            setjmp,
            atomics: atomics(&file)?,
            needed,
            imports,
            dlopen,
            compilers,
            stand_in: false,
        })
    }

    // The functions whose address the executable holds, by relocation, or makes with adr, or adrp and an add in one function,
    // and those the runtime starts.
    pub fn addressed(&self) -> BTreeSet<u64> {
        let made = self.symbols.par_iter().flat_map_iter(|(&start, &end)| {
            let mut pages: [BTreeSet<u64>; 32] = Default::default();
            let (mut sums, mut found) = (Vec::new(), Vec::new());
            for (a, w) in (start..end)
                .step_by(4)
                .filter_map(|a| Some((a, self.word(a)?)))
            {
                let (d, n) = ((w & 31) as usize, (w >> 5 & 31) as usize);
                let near = (w >> 5 & 0x7_ffff) << 2 | w >> 29 & 3;
                let near = i64::from((near << 11) as i32 >> 11);
                match w {
                    _ if w & 0x9f00_0000 == 0x9000_0000 => {
                        pages[d].insert((a & !0xfff).wrapping_add_signed(near << 12));
                    }
                    _ if w & 0x9f00_0000 == 0x1000_0000 => found.push(a.wrapping_add_signed(near)),
                    _ if w & 0xff80_0000 == 0x9100_0000 => {
                        sums.push((n, u64::from(w >> 10 & 0xfff) << (12 * (w >> 22 & 1))));
                    }
                    _ => {}
                }
            }
            for (n, more) in sums {
                found.extend(pages[n].iter().map(|page| page + more));
            }
            found
        });
        let made: BTreeSet<u64> = made.filter(|a| self.symbols.contains_key(a)).collect();
        let started = [Some(self.entry), self.init.init, self.init.fini];
        let started: BTreeSet<u64> = started.into_iter().flatten().collect();
        &(&made | &self.code_pointers) | &started
    }

    pub fn bytes(&self, addr: u64, len: u64) -> Option<&'a [u8]> {
        let s = self
            .segments
            .iter()
            .find(|s| s.addr <= addr && addr + len <= s.addr + s.data.len() as u64)?;
        let at = (addr - s.addr) as usize;
        Some(&s.data[at..at + len as usize])
    }

    pub fn constant(&self, addr: u64, len: u64) -> Option<&'a [u8]> {
        let mut writable = self.segments.iter().filter(|s| s.writable);
        let fixed = writable.all(|s| !(s.addr..s.addr + s.size).contains(&addr));
        self.bytes(addr, len).filter(|_| fixed)
    }

    pub fn unique(&self, name: &str) -> Option<u64> {
        let found = self.names.get(name)?;
        found.first().filter(|_| found.len() == 1).copied()
    }

    pub fn word(&self, addr: u64) -> Option<u32> {
        self.bytes(addr, 4)
            .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub fn code_end(&self, addr: u64) -> Option<u64> {
        self.code.iter().find(|r| r.contains(&addr)).map(|r| r.end)
    }

    pub fn end(&self) -> u64 {
        self.segments
            .iter()
            .map(|s| s.addr + s.size)
            .max()
            .unwrap_or(0)
    }
}

const SETJMP: [&str; 5] = ["setjmp", "_setjmp", "__setjmp", "sigsetjmp", "__sigsetjmp"];

// .gcc_except_table call-site records with a landing pad, reached only through the unwinder: (start, end, pad)
fn parse_lsda(data: &[u8], func: u64) -> gimli::Result<Vec<(u64, u64, u64)>> {
    let mut r = EndianSlice::new(data, LittleEndian);
    let encoded = |r: &mut EndianSlice<LittleEndian>, enc: DwEhPe| -> gimli::Result<u64> {
        Ok(match enc.format() {
            constants::DW_EH_PE_absptr
            | constants::DW_EH_PE_udata8
            | constants::DW_EH_PE_sdata8 => r.read_u64()?,
            constants::DW_EH_PE_uleb128 => r.read_uleb128()?,
            constants::DW_EH_PE_udata2 => r.read_u16()?.into(),
            constants::DW_EH_PE_udata4 => r.read_u32()?.into(),
            constants::DW_EH_PE_sleb128 => r.read_sleb128()? as u64,
            constants::DW_EH_PE_sdata2 => r.read_i16()? as u64,
            constants::DW_EH_PE_sdata4 => r.read_i32()? as u64,
            _ => return Err(gimli::Error::UnknownPointerEncoding(enc)),
        })
    };
    let lpstart = match DwEhPe(r.read_u8()?) {
        constants::DW_EH_PE_omit => func,
        enc => encoded(&mut r, enc)?,
    };
    if DwEhPe(r.read_u8()?) != constants::DW_EH_PE_omit {
        r.read_uleb128()?;
    }
    let enc = DwEhPe(r.read_u8()?);
    let len = r.read_uleb128()? as usize;
    let mut table = r.split(len)?;
    let mut pads = Vec::new();
    while !table.is_empty() {
        let (start, len, pad) = (
            encoded(&mut table, enc)?,
            encoded(&mut table, enc)?,
            encoded(&mut table, enc)?,
        );
        table.read_uleb128()?;
        if pad != 0 {
            let start = func.wrapping_add(start);
            pads.push((start, start.wrapping_add(len), lpstart.wrapping_add(pad)));
        }
    }
    Ok(pads)
}

// A relaxed std::atomic access compiles to a plain load or store that only the DWARF records tell apart: its line lies
// in a libstdc++ atomics header and its inlining record names the member. Frame slots there are spills and local
// copies.
fn atomics(file: &ElfFile64<Endianness>) -> Result<BTreeSet<u64>> {
    let mut found = BTreeSet::new();
    if file.architecture() != Architecture::Aarch64 {
        return Ok(found);
    }
    let Some(text) = file.section_by_name(".text") else {
        return Ok(found);
    };
    let (base, code) = (text.address(), text.data()?.as_chunks::<4>().0);
    let single = |a: u64| {
        let word = u32::from_le_bytes(code[((a - base) / 4) as usize]);
        word >> 27 & 7 == 7 && !matches!(word >> 5 & 31, 29 | 31)
    };
    let dwarf = gimli::Dwarf::load(|id| -> Result<_> {
        let data = match file.section_by_name(id.name()) {
            Some(s) => s.data()?,
            None => &[],
        };
        Ok(EndianSlice::new(data, LittleEndian))
    })?;
    let inside = |begin: u64, end: u64| base <= begin && end <= base + 4 * code.len() as u64;
    let mut units = dwarf.units();
    while let Some(header) = units.next()? {
        let unit = dwarf.unit(header)?;
        let mut lines = BTreeSet::new();
        if let Some(program) = unit.line_program.clone() {
            let (mut rows, mut open) = (program.rows(), None);
            while let Some((header, row)) = rows.next_row()? {
                let end = row.address();
                if let Some(start) = open.take()
                    && inside(start, end)
                {
                    lines.extend((start..end).step_by(4).filter(|&a| single(a)));
                }
                if let Some(f) = row.file(header)
                    && !row.end_sequence()
                    && let path = dwarf.attr_string(&unit, f.path_name())?
                    && let Some(b"atomic" | b"atomic_base.h" | b"shared_ptr_base.h") =
                        path.slice().rsplit(|&b| b == b'/').next()
                {
                    open = Some(end);
                }
            }
        }
        if lines.is_empty() {
            continue;
        }
        // A record can precede the member it names.
        let mut members = BTreeSet::new();
        let mut entries = unit.entries();
        while let Some(e) = entries.next_dfs()? {
            if let Some(name) = e.attr_value(constants::DW_AT_name)
                && let name = dwarf.attr_string(&unit, name)?
                && let Some(b"load" | b"store" | b"_M_get_use_count") =
                    name.slice().split(|&b| b == b'<').next()
            {
                members.insert(e.offset());
            }
        }
        let mut entries = unit.entries();
        while let Some(e) = entries.next_dfs()? {
            if !matches!(
                e.tag(),
                constants::DW_TAG_subprogram | constants::DW_TAG_inlined_subroutine
            ) {
                continue;
            }
            let origin = match e.attr_value(constants::DW_AT_abstract_origin) {
                Some(gimli::AttributeValue::UnitRef(o)) => o,
                _ => e.offset(),
            };
            // A function of the program can be named load too: what it inlines belongs to the innermost record.
            let mut ranges = dwarf.die_ranges(&unit, e)?;
            while let Some(r) = ranges.next()? {
                if !inside(r.begin, r.end) {
                    continue;
                }
                for &a in lines.range(r.begin..r.end) {
                    match members.contains(&origin) {
                        true => found.insert(a),
                        false => found.remove(&a),
                    };
                }
            }
        }
    }
    Ok(found)
}

// `adrp x16, page; ldr x17, [x16, #off]`: AArch64 PLT stub head
fn plt_slot(pc: u64, adrp: u32, ldr: u32) -> Option<u64> {
    if adrp & 0x9f00_001f != 0x9000_0010 || ldr & 0xffc0_03ff != 0xf940_0211 {
        return None;
    }
    let imm = ((adrp >> 29 & 3) | (adrp >> 3 & 0x1f_fffc)) as u64;
    let page = (pc & !0xfff).wrapping_add(((imm << 43) as i64 >> 31) as u64);
    Some(page + ((ldr >> 10 & 0xfff) as u64) * 8)
}

fn is_soname(s: &str) -> bool {
    let Some((stem, version)) = s.split_once(".so") else {
        return false;
    };
    let name_ok = stem.strip_prefix("lib").is_some_and(|n| {
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_+-.".contains(&b))
    });
    let version_ok = version.is_empty()
        || version.strip_prefix('.').is_some_and(|v| {
            v.split('.')
                .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        });
    name_ok && version_ok
}

impl fmt::Display for Program<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let functions: BTreeSet<u64> = self.symbols.keys().copied().collect();
        let mib = (self.text.end - self.text.start) as f64 / (1 << 20) as f64;
        writeln!(f, "arch           {:?}", self.arch)?;
        writeln!(f, "text           {mib:.1} MiB at {:#x}", self.text.start)?;
        writeln!(
            f,
            "functions      {} symbols at {} addresses",
            self.function_symbols,
            functions.len()
        )?;
        writeln!(
            f,
            "unwind         {} entries, {} at a function symbol",
            self.unwind.len(),
            self.unwind.keys().filter(|a| functions.contains(a)).count()
        )?;
        writeln!(
            f,
            "code pointers  {} targets from {} relocations, {} at a function symbol",
            self.code_pointers.len(),
            self.pointer_relocations,
            self.code_pointers.intersection(&functions).count()
        )?;
        writeln!(
            f,
            "atomics        {} plain accesses named by inlining records",
            self.atomics.len()
        )?;
        writeln!(
            f,
            "imports        {} from {}",
            self.imports.len(),
            self.needed.join(" ")
        )?;
        writeln!(
            f,
            "dlopen         {}",
            Vec::from_iter(self.dlopen.iter().map(String::as_str)).join(" ")
        )?;
        for compiler in &self.compilers {
            writeln!(f, "compiler       {compiler}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_own_executable() {
        let data = std::fs::read(std::env::current_exe().unwrap()).unwrap();
        let program = Program::parse(&data).unwrap();
        assert!(program.symbols.len() > 100);
        assert!(
            program
                .unwind
                .keys()
                .filter(|a| program.symbols.contains_key(a))
                .count()
                > 100
        );
        assert!(program.needed.iter().any(|n| n.starts_with("libc.so")));
    }

    #[test]
    fn parses_lsda() {
        let lsda = [
            0xff, 0x9b, 0x0d, 0x01, 0x08, 0x04, 0x10, 0x20, 0x00, 0x30, 0x08, 0x00, 0x00,
        ];
        assert_eq!(
            parse_lsda(&lsda, 0x1000).unwrap(),
            [(0x1004, 0x1014, 0x1020)]
        );
    }

    #[test]
    fn decodes_plt_stub() {
        assert_eq!(
            plt_slot(0x11a26a0, 0xf0016af0, 0xf9430211),
            Some(0x3f01000 + 0x600)
        );
    }

    #[test]
    fn recognizes_sonames() {
        for name in [
            "libGL.so.1",
            "libX11-xcb.so.1",
            "libsteam_api.so",
            "libstdc++.so.6",
            "libpipewire-0.3.so.0",
        ] {
            assert!(is_soname(name), "{name}");
        }
        for name in [
            "lib.so",
            "libfoo.so.",
            "libfoo.so.x",
            "foo.so.1",
            "libfoo.dll",
        ] {
            assert!(!is_soname(name), "{name}");
        }
    }
}
