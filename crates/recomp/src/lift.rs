use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write as _},
    fs, mem,
    path::Path,
};

use anyhow::{Context, Result, bail};
use object::{Architecture, read::archive::ArchiveFile};
use rayon::prelude::*;
use yaxpeax_arch::{Decoder, U8Reader};
use yaxpeax_arm::armv8::a64::{InstDecoder, Instruction, Opcode, Operand, ShiftStyle, SizeCode};

use crate::profile::Profile;
use crate::program::{ImportKind, Program};
use crate::{group, table};

pub const LOAD_BASE: u64 = 0x100_0000;
pub(crate) const NZCV: u16 = 0x5a10;
// Functions that do not return to their fallthrough (imports or static C++ unwind/abort symbols)
const NORETURN: [&str; 22] = [
    "abort",
    "exit",
    "_exit",
    "_Exit",
    "quick_exit",
    "pthread_exit",
    "__assert_fail",
    "__stack_chk_fail",
    "__fortify_fail",
    "longjmp",
    "_longjmp",
    "siglongjmp",
    "__longjmp_chk",
    "__cxa_throw",
    "__cxa_rethrow",
    "_Unwind_Resume",
    "_Unwind_Resume_or_Rethrow",
    "_ZSt9terminatev",
    "__cxa_bad_cast",
    "__cxa_bad_typeid",
    "__cxa_pure_virtual",
    "__cxa_deleted_virtual",
];
const FILE_BYTES: usize = 4 << 20;
// instructions per piece of a giant function
const PIECE: u64 = 16384;
const RT_H: &str = include_str!("rt.h");

#[derive(Default)]
pub struct Stats {
    pub functions: usize,
    pub instructions: usize,
    pub swept: usize,
    pub unsupported: BTreeMap<String, usize>,
    pub tables: usize,
    pub unrecovered: usize,
    pub indirect: usize,
    pub samples: u64,
    pub hot: usize,
    pub promoted: usize,
    pub specialized: usize,
    pub scans: usize,
    pub c_bytes: usize,
    pub files: usize,
    pub hooks: usize,
    // hooks the runtime defines for functions this program lacks
    pub unhooked: Vec<String>,
}

impl Stats {
    fn add(&mut self, o: &Stats) {
        self.functions += o.functions;
        self.instructions += o.instructions;
        self.swept += o.swept;
        self.tables += o.tables;
        self.unrecovered += o.unrecovered;
        self.indirect += o.indirect;
        self.promoted += o.promoted;
        self.c_bytes += o.c_bytes;
        for (k, n) in &o.unsupported {
            *self.unsupported.entry(k.clone()).or_default() += n;
        }
    }
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let pct = |a: usize, b: usize| 100.0 * a as f64 / b.max(1) as f64;
        writeln!(
            f,
            "functions      {}, {} optimized scans",
            self.functions, self.scans
        )?;
        writeln!(
            f,
            "instructions   {} of {} ({:.3}%)",
            self.instructions,
            self.swept,
            pct(self.instructions, self.swept)
        )?;
        writeln!(
            f,
            "jump tables    {} recovered, {} unrecovered, {} other indirect br",
            self.tables, self.unrecovered, self.indirect
        )?;
        if self.hooks + self.unhooked.len() > 0 {
            writeln!(
                f,
                "hooks          {} applied, unmatched: {}",
                self.hooks,
                self.unhooked.join(" ")
            )?;
        }
        if self.samples != 0 {
            writeln!(
                f,
                "profile        {} samples, {} hot functions, {} guarded direct calls, {} specialized functions",
                self.samples, self.hot, self.promoted, self.specialized
            )?;
        }
        writeln!(
            f,
            "C              {:.1} MiB in {} files",
            self.c_bytes as f64 / (1 << 20) as f64,
            self.files
        )?;
        if self.unsupported.is_empty() {
            return Ok(());
        }
        let mut missing: Vec<_> = self.unsupported.iter().collect();
        missing.sort_by_key(|(k, n)| (std::cmp::Reverse(**n), *k));
        let list: Vec<String> = missing.iter().map(|(k, n)| format!("{k} {n}")).collect();
        writeln!(f, "unsupported    {}", list.join(", "))
    }
}

pub(crate) struct Env<'p> {
    pub p: &'p Program<'p>,
    pub trace: bool,
    pub entries: BTreeMap<u64, u64>,
    // C functions standing in for guest code: imports at their stubs, hooks at the functions they replace
    pub imports: BTreeMap<u64, String>,
    // functions whose runtime wrapper calls the translated original
    pub wraps: BTreeSet<u64>,
    pub noreturn: BTreeSet<u64>,
    pub nothrow: BTreeSet<u64>,
    pub guards: BTreeMap<u64, u64>,
    pub counted: BTreeMap<u64, Vec<u64>>,
}

impl Env<'_> {
    pub fn decode(&self, a: u64) -> Option<Instruction> {
        let word = self.p.word(a)?;
        match InstDecoder::default().decode(&mut U8Reader::new(&word.to_le_bytes()[..])) {
            Ok(i) if i.opcode != Opcode::Invalid => Some(i),
            // SVE and SME encodings, undefined on the modeled CPU: its hwcaps report neither
            _ if word >> 25 & 0xf == 0b0010 || word >> 25 & 0xf == 0 && word >> 31 == 1 => {
                Some(Instruction {
                    opcode: Opcode::UDF,
                    operands: [Operand::Nothing; 4],
                })
            }
            _ => None,
        }
    }

    // every path from the entry and the landing pads loops, traps, or calls or jumps to a function known not to return
    fn never_returns(&self, entry: u64) -> bool {
        let end = self.entries[&entry];
        let pads = self.p.landing_pads.range(entry..end).copied();
        let (mut seen, mut work) = (BTreeSet::new(), Vec::from_iter(pads.chain([entry])));
        while let Some(a) = work.pop() {
            if !(entry..end).contains(&a) {
                return false;
            }
            let Some(i) = self.decode(a).filter(|_| seen.insert(a)) else {
                continue;
            };
            match (flow(a, &i), i.opcode) {
                (Flow::Next, _) => work.push(a + 4),
                (Flow::Call, _) if !self.calls_noreturn(a, &i) => work.push(a + 4),
                (Flow::Branch(t), _) => work.extend([a + 4, t]),
                (Flow::Jump(t), _) if !self.noreturn.contains(&t) => work.push(t),
                (Flow::Stop, Opcode::BRK | Opcode::UDF | Opcode::HLT)
                | (Flow::Call | Flow::Jump(_), _) => {}
                (Flow::Stop, _) => return false,
            }
        }
        true
    }

    pub(crate) fn calls_noreturn(&self, a: u64, i: &Instruction) -> bool {
        matches!(i.operands[0], Operand::PCOffset(off) if self.noreturn.contains(&a.wrapping_add_signed(off)))
    }

    pub(crate) fn compute_nothrow(&mut self) {
        self.nothrow = self.entries.keys().copied().collect();
        loop {
            let remove: BTreeSet<u64> = self
                .nothrow
                .iter()
                .copied()
                .filter(|&entry| {
                    let end = self.entries[&entry];
                    if self.p.landing_pads.range(entry..end).next().is_some() {
                        return true;
                    }
                    (entry..end).step_by(4).any(|a| {
                        let Some(i) = self.decode(a) else {
                            return false;
                        };
                        if i.opcode == Opcode::BLR {
                            return true;
                        }
                        if !matches!(flow(a, &i), Flow::Call) {
                            return false;
                        }
                        let Some(Operand::PCOffset(off)) = i.operands.first() else {
                            return true;
                        };
                        let target = a.wrapping_add_signed(*off);
                        self.imports.contains_key(&target)
                            || self.calls_noreturn(a, &i)
                            || !self.nothrow.contains(&target)
                    })
                })
                .collect();
            if remove.is_empty() {
                break;
            }
            for entry in remove {
                self.nothrow.remove(&entry);
            }
        }
    }

    // Whether code entered at `a` may read the condition flags before setting them. A path ends at a call or return,
    // across which the flags are undefined, and at an import, which never reads them.
    pub fn reads_flags(&self, a: u64) -> bool {
        let (mut seen, mut work) = (BTreeSet::new(), vec![a]);
        while let Some(a) = work.pop() {
            if self.imports.contains_key(&a) || !seen.insert(a) {
                continue;
            }
            let Some(i) = self.decode(a) else { continue };
            use Opcode::*;
            let sets = match i.opcode {
                Bcc(_) | CSEL | CSINC | CSINV | CSNEG | CCMP | CCMN | FCCMP | FCCMPE | FCSEL
                | ADC | ADCS | SBC | SBCS | SETF8 | SETF16 | RMIF | BR => return true,
                MRS if i.operands[1] == Operand::SystemReg(NZCV) => return true,
                RET if i.operands[0] != Operand::Register(SizeCode::X, 30) => return true,
                MSR => i.operands[0] == Operand::SystemReg(NZCV),
                ADDS | SUBS | ANDS | BICS | FCMP | FCMPE => true,
                _ => false,
            };
            match flow(a, &i) {
                _ if sets => {}
                Flow::Next => work.push(a + 4),
                Flow::Branch(t) => work.extend([a + 4, t]),
                Flow::Jump(t) => work.push(t),
                Flow::Call | Flow::Stop => {}
            }
        }
        false
    }

    pub fn next_entry(&self, a: u64) -> u64 {
        let end = self.p.code_end(a).unwrap_or(a);
        let entry = self.entries.range(a + 1..).next().map_or(end, |(&e, _)| e);
        let stub = self.imports.range(a + 1..).next().map_or(end, |(&e, _)| e);
        end.min(entry).min(stub)
    }
}

// Giant one-off functions such as static initializers compile slowly in clang and in V8's optimizing tier. They are
// cut every PIECE instructions into pieces that tail-call the next. A landing pad, and a branch target reached from
// another piece, start pieces of their own, so jumps and resumed calls between pieces are tail calls too. Indirect
// branches, setjmp and exclusive-monitor sequences, which a piece boundary would break, keep a function whole.
fn cuts(env: &Env, start: u64, end: u64) -> Vec<u64> {
    let mut branches = Vec::new();
    for a in (start..end).step_by(4) {
        let Some(i) = env.decode(a) else { continue };
        use Opcode::*;
        let exclusive = matches!(
            i.opcode,
            LDXR | LDAXR | LDXRB | LDAXRB | LDXRH | LDAXRH | LDXP | LDAXP
        );
        match (flow(a, &i), i.opcode, i.operands[0]) {
            (Flow::Jump(t) | Flow::Branch(t), ..) if (start..end).contains(&t) => {
                branches.push((a, t))
            }
            (Flow::Stop, BR, _) => return Vec::new(),
            (Flow::Call, _, Operand::PCOffset(off))
                if env.p.setjmp.contains(&a.wrapping_add_signed(off)) =>
            {
                return Vec::new();
            }
            _ if exclusive => return Vec::new(),
            _ => {}
        }
    }
    let mut pieces: BTreeSet<u64> = (start + 4 * PIECE..end)
        .step_by(4 * PIECE as usize)
        .chain(env.p.call_sites.range(start..end).map(|(_, &(_, pad))| pad))
        .filter(|&a| a > start && a < end)
        .collect();
    loop {
        let piece = |a: u64| pieces.range(..=a).next_back().copied().unwrap_or(start);
        let crossing: Vec<u64> = branches
            .iter()
            .filter(|&&(a, t)| piece(a) != piece(t) && t != start && !pieces.contains(&t))
            .map(|&(_, t)| t)
            .collect();
        if crossing.is_empty() {
            return pieces.into_iter().collect();
        }
        pieces.extend(crossing);
    }
}

pub(crate) struct Lifted {
    // the function's C, with markers where `Stores::emit` puts the registers each store keeps
    pub c: String,
    pub callees: BTreeSet<u64>,
    pub promotions: Vec<(String, String)>,
    pub imports: BTreeSet<String>,
    pub stats: Stats,
    pub stores: crate::sem::Stores,
}

// The symbols an archive defines, from its index.
pub fn defined(archive: &[u8]) -> Result<BTreeSet<String>> {
    let file = ArchiveFile::parse(archive)?;
    let symbols = file.symbols()?.context("archive without a symbol index")?;
    symbols
        .map(|s| Ok(String::from_utf8(s?.name().to_vec())?))
        .collect()
}

// `runtime` names what the runtime defines: hook_<symbol> replaces that guest function; wrap_<symbol> replaces it
// too, entered as wrap_<symbol>(c, f) with the translated original as f; the runtime's u64 sym_<symbol> holds the
// guest address of that function or data symbol before main; and a weak import without imp_<name> resolves to 0 as
// a dynamic linker leaves it.
// `out` takes each file of the translation by name.
pub fn translate(
    p: &Program,
    out: &mut Out,
    trace: bool,
    runtime: &BTreeSet<String>,
    profile: Option<&Path>,
) -> Result<Stats> {
    if p.arch != Architecture::Aarch64 {
        bail!("translation reads AArch64 only, not {:?}", p.arch);
    }
    let image = Image::new(p, runtime)?;
    let imports: BTreeMap<u64, &str> = image
        .stubs
        .iter()
        .map(|(&a, n)| (a, n.as_str()))
        .chain(image.synthetic.iter().map(|(n, &a)| (a, n.as_str())))
        .collect();
    let hooks: Vec<(&String, Option<u64>)> = runtime
        .iter()
        .filter_map(|h| {
            let name = ["hook_", "wrap_", "sym_"]
                .iter()
                .find_map(|p| h.strip_prefix(p))?;
            Some((h, name))
        })
        .map(|(h, name)| match p.names.get(name) {
            Some(a) if a.len() > 1 => bail!("{h}: {} symbols are named {name}", a.len()),
            a => Ok((h, a.and_then(BTreeSet::first).copied())),
        })
        .collect::<Result<_>>()?;
    let mut replaced = BTreeMap::new();
    for (h, a) in hooks.iter().filter(|(h, _)| !h.starts_with("sym_")) {
        if let Some(other) = a.and_then(|a| replaced.insert(a, h)) {
            bail!("{h} and {other} replace the same function");
        }
    }
    let found = |prefix: &'static str| {
        hooks
            .iter()
            .filter(move |(h, _)| h.starts_with(prefix))
            .filter_map(|&(h, a)| Some((a?, h)))
    };
    // calls to a wrapped function enter w_<address>, which hands the wrapper the original
    let wraps: BTreeMap<u64, &String> = found("wrap_").collect();
    let syms: Vec<(u64, &String)> = found("sym_").collect();
    let hooked = found("hook_")
        .map(|(a, h)| (a, h.clone()))
        .chain(wraps.keys().map(|a| (*a, format!("w_{a:x}"))));
    let mut env = Env {
        p,
        trace,
        guards: BTreeMap::new(),
        counted: BTreeMap::new(),
        entries: BTreeMap::new(),
        imports: imports
            .iter()
            .map(|(&a, n)| (a, format!("imp_{n}")))
            .chain(hooked)
            .collect(),
        wraps: wraps.keys().copied().collect(),
        noreturn: imports
            .iter()
            .filter(|(_, n)| NORETURN.contains(n))
            .map(|(&a, _)| a)
            .chain(
                NORETURN
                    .iter()
                    .filter_map(|n| p.names.get(n))
                    .flatten()
                    .copied(),
            )
            .collect(),
        nothrow: BTreeSet::new(),
    };
    let starts: BTreeSet<u64> = p
        .symbols
        .keys()
        .chain(p.unwind.keys())
        .chain(&p.code_pointers)
        .chain([p.entry].iter().chain(&p.init.init).chain(&p.init.fini))
        .copied()
        .filter(|a| {
            p.code_end(*a).is_some() && (wraps.contains_key(a) || !env.imports.contains_key(a))
        })
        .collect();
    for &a in &starts {
        let end = p.symbols.get(&a).or(p.unwind.get(&a).map(|u| &u.0));
        env.entries.insert(a, end.copied().unwrap_or(0));
    }
    for &a in &starts {
        if env.entries[&a] <= a {
            let next = env.next_entry(a);
            env.entries.insert(a, next);
        }
    }
    let giants: Vec<(u64, u64)> = env
        .entries
        .iter()
        .filter(|&(&s, &e)| e > s + 8 * PIECE)
        .map(|(&s, &e)| (s, e))
        .collect();
    // piece starts that only cutting made: left out of the dispatch table, so a landing pad among them is resumed
    // from the frame that owns its call site (a tail call there) rather than nested inside the unwinder's frames
    let mut pieces = BTreeSet::new();
    for (start, end) in giants {
        let cuts = cuts(&env, start, end);
        pieces.extend(cuts.iter().filter(|c| !starts.contains(c)));
        for (&a, &b) in [start].iter().chain(&cuts).zip(cuts.iter().chain([&end])) {
            env.entries.insert(a, b);
        }
    }

    let entries: Vec<u64> = env.entries.keys().copied().collect();
    loop {
        let found: Vec<bool> = entries
            .par_iter()
            .map(|&e| !env.noreturn.contains(&e) && env.never_returns(e))
            .collect();
        let before = env.noreturn.len();
        env.noreturn.extend(
            entries
                .iter()
                .zip(found)
                .filter(|(_, f)| *f)
                .map(|(&e, _)| e),
        );
        if env.noreturn.len() == before {
            break;
        }
    }
    env.compute_nothrow();

    let profile_dir = profile;
    let roots: Vec<u64> = if !trace && runtime.contains("guest_registers") {
        [crate::placement::TICK, crate::placement::PREPARE]
            .into_iter()
            .filter_map(|sym| p.names.get(sym).and_then(BTreeSet::first).copied())
            .collect()
    } else {
        Vec::new()
    };
    let profile = profile
        .map(|dir| Profile::read(dir, roots))
        .transpose()?
        .unwrap_or_default();
    env.guards = profile.promotions(&env);
    if !trace {
        env.counted = profile.frequent_targets(&env, &starts);
    }
    let loops = crate::sem::loops::Loops::find(&env);
    let mut lifted: BTreeMap<u64, Lifted> = BTreeMap::new();
    let mut todo: Vec<u64> = env.entries.keys().copied().collect();
    while !todo.is_empty() {
        let results: Vec<Lifted> = todo
            .par_iter()
            .map(|&a| {
                let in_loop = loops.hot.contains(&a);
                let hot = profile.hot(a) || in_loop;
                crate::sem::lift(&env, a, hot, in_loop)
            })
            .collect();
        let mut found = BTreeSet::new();
        for (a, l) in todo.iter().zip(results) {
            found.extend(l.callees.iter().filter(|t| !env.entries.contains_key(t)));
            lifted.insert(*a, l);
        }
        for &t in &found {
            let end = env.next_entry(t);
            env.entries.insert(t, end);
        }
        todo = found.into_iter().collect();
    }

    let order = profile.order(&lifted, &env)?;
    let needs = crate::sem::needs(&lifted, &env.nothrow);
    let mut texts: Vec<String> = lifted
        .values_mut()
        .collect::<Vec<_>>()
        .into_par_iter()
        .enumerate()
        .map(|(k, l)| {
            // Together the drafts outgrow the texts made from them, and a browser has 4 GiB.
            let (c, stores) = (mem::take(&mut l.c), mem::take(&mut l.stores));
            stores.emit(&c, &needs, k, &env.nothrow)
        })
        .collect();
    let scans = loops.emit(&needs, &mut texts);
    // Check each loop against its complete ordinary body. Only then add
    // profiled alternatives at surviving calls, identified by the return PC.
    for (text, f) in texts.iter_mut().zip(lifted.values()) {
        for (call, guard) in &f.promotions {
            if let Some(at) = text.find(call) {
                text.insert_str(at, guard);
            }
        }
    }

    crate::placement::emit(&env, out, profile_dir)?;
    out("branches.txt", &recorded(profile_dir, "branches")?)?;
    let mut stats = Stats {
        samples: profile.samples,
        scans,
        hot: order.len(),
        hooks: hooks.iter().filter(|(_, a)| a.is_some()).count(),
        unhooked: hooks
            .iter()
            .filter(|(_, a)| a.is_none())
            .map(|(h, _)| h.to_string())
            .collect(),
        ..Stats::default()
    };
    let mut file = String::new();
    let mut decls = BTreeSet::new();
    let mut n = 0;
    let flush = |out: &mut Out, file: &mut String, decls: &mut BTreeSet<String>, n: &mut usize| {
        let head: String = decls
            .iter()
            .map(|d| format!("void {d}(Ctx *);\n"))
            .collect();
        out(
            &format!("f{n:04}.c"),
            format!(
                "#include \"rt.h\"\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{head}{file}#ifdef __cplusplus\n}}\n#endif\n"
            )
            .as_bytes(),
        )?;
        *n += 1;
        file.clear();
        decls.clear();
        anyhow::Ok(())
    };
    // Keep the original index order through store analysis.
    let inlines = if trace || order.is_empty() {
        BTreeMap::new()
    } else {
        let counted = env.counted.iter().flat_map(|(site, targets)| {
            let caller = env.entries.range(..=*site).next_back();
            targets
                .iter()
                .filter_map(move |&t| caller.map(|(&a, _)| (a, t)))
        });
        profile.inlines(
            lifted.keys().copied().zip(texts.iter().map(String::as_str)),
            counted,
        )
    };
    let specialized = profile.registers(lifted.keys().copied().zip(texts.iter().map(String::len)));
    let mut bodies: Vec<_> = lifted.iter().zip(&texts).collect();
    if !order.is_empty() {
        bodies.sort_by_key(|((a, _), _)| order.get(a).copied());
    }
    let mut included = BTreeSet::new();
    let mut extra = 0;
    for ((a, l), source) in bodies {
        stats.add(&l.stats);
        let mut declare = |t: u64, body: &Lifted| {
            decls.insert(format!("f_{t:x}"));
            decls.extend(body.callees.iter().map(|c| format!("f_{c:x}")));
            decls.extend(body.imports.iter().cloned());
        };
        declare(*a, l);
        let mut c = Cow::Borrowed(source.as_str());
        let start = file.len();
        for &(b, callee) in inlines.get(a).into_iter().flatten() {
            let (ty, prefix, alias, args) = match callee.signature {
                Some(sig) if sig.starts_with("void ") => ("void", "leaf", "inline_leaf", "("),
                Some(_) => ("u64", "leaf", "inline_leaf", "("),
                None => ("void", "f", "inline", "(c);"),
            };
            if included.insert(b) {
                declare(b, &lifted[&b]);
                file.push_str(&callee.body.replacen(
                    &format!("{ty} {prefix}_"),
                    &format!("static inline __attribute__((always_inline)) {ty} {alias}_"),
                    1,
                ));
            }
            // Keep TAIL, the dispatch table and an indirect guard's fallback intact.
            c = Cow::Owned(c.replace(
                &format!(" {prefix}_{b:x}{args}"),
                &format!(" {alias}_{b:x}{args}"),
            ));
        }
        if specialized.contains(a) {
            let sig = format!("void f_{a:x}(Ctx *c) {{\n");
            if c.contains(&sig) {
                stats.specialized += 1;
                let plain =
                    format!("static __attribute__((noinline, hot)) void plain_{a:x}(Ctx *c) {{\n");
                file.push_str(&c.replacen(&sig, &plain, 1));
                let matches = table::selects!()
                    .replace("target", "c")
                    .replace("address", "&guest_registers");
                let entry = format!(
                    "{sig}extern Ctx guest_registers; if (__builtin_expect(!({matches}), 0)) TAIL(plain_{a:x}); c = &guest_registers;\n"
                );
                c = Cow::Owned(c.replacen(&sig, &entry, 1));
            }
        }
        stats.c_bytes += file.len() - start + c.len();
        extra += file.len() - start + c.len() - source.len();
        if order.contains_key(a) {
            writeln!(file, "__attribute__((hot)) void f_{a:x}(Ctx *);").unwrap();
        }
        file.push_str(&c);
        if file.len() - extra >= FILE_BYTES {
            flush(out, &mut file, &mut decls, &mut n)?;
            included.clear();
            extra = 0;
        }
    }
    if !file.is_empty() {
        flush(out, &mut file, &mut decls, &mut n)?;
    }
    stats.files = n;
    out("rt.h", RT_H.as_bytes())?;
    out(
        "dispatch.c",
        format!(
            "#include \"rt.h\"\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{}{}\n#ifdef __cplusplus\n}}\n#endif\n",
            dispatch(&env, &pieces, &wraps, &syms, &order)?,
            image.describe(p)
        )
        .as_bytes(),
    )?;
    out("imports.c", missing(&imports).as_bytes())?;
    out("image.bin", &image.bytes)?;
    // emcc flags that start Emscripten's static data, stack and heap above the image
    let above = (LOAD_BASE + image.bytes.len() as u64).next_multiple_of(1 << 16);
    out(
        "image.rsp",
        format!(
            "-sGLOBAL_BASE={above} -sINITIAL_MEMORY={}\n",
            above + (32 << 20)
        )
        .as_bytes(),
    )?;
    Ok(stats)
}

// All profiles of a kind in a directory, one after another
fn recorded(dir: Option<&Path>, kind: &str) -> Result<Vec<u8>> {
    let mut paths = Vec::new();
    for entry in dir.map(fs::read_dir).transpose()?.into_iter().flatten() {
        paths.push(entry?.path());
    }
    paths.retain(|p| p.extension().is_some_and(|e| e == kind));
    paths.sort();
    paths.iter().try_fold(Vec::new(), |mut all, p| {
        all.extend(fs::read(p).with_context(|| format!("reading {}", p.display()))?);
        Ok(all)
    })
}

pub type Out<'a> = dyn FnMut(&str, &[u8]) -> Result<()> + 'a;

/// Translates into a directory, dropping the numbered files, and what was compiled from them, of an earlier, larger
/// translation.
pub fn translate_into(
    p: &Program,
    dir: &Path,
    trace: bool,
    runtime: &BTreeSet<String>,
    profile: Option<&Path>,
) -> Result<Stats> {
    fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
    let mut out = |name: &str, bytes: &[u8]| write_if_changed(&dir.join(name), bytes);
    let stats = translate(p, &mut out, trace, runtime, profile)?;
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        let name = path
            .file_name()
            .and_then(|f| f.to_str())
            .unwrap_or_default();
        if let Some((k, _)) = name.strip_prefix('f').and_then(|f| f.split_once(".c"))
            && k.parse::<usize>().is_ok_and(|k| k >= stats.files)
        {
            fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
        }
    }
    Ok(stats)
}

// Unchanged files keep their mtime, so `just compile` rebuilds only what changed.
pub fn write_if_changed(path: &Path, bytes: &[u8]) -> Result<()> {
    if fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(());
    }
    fs::write(path, bytes).with_context(|| format!("writing {}", path.display()))
}

// The top 4 GiB of guest address space encodes runtime callbacks by Wasm table index.
fn dispatch(
    env: &Env,
    pieces: &BTreeSet<u64>,
    wraps: &BTreeMap<u64, &String>,
    syms: &[(u64, &String)],
    order: &BTreeMap<u64, usize>,
) -> Result<String> {
    // A guard can replace lookup only for the public function itself.
    // Check sampled and counted targets against the actual dispatch domain.
    for t in env.guards.values().chain(env.counted.values().flatten()) {
        if !env.entries.contains_key(t) || env.imports.contains_key(t) || pieces.contains(t) {
            bail!("indirect call guard would bypass dispatch at {t:#x}");
        }
    }
    let mut targets: Vec<(u64, String)> = env
        .entries
        .keys()
        .filter(|a| !pieces.contains(a) && !wraps.contains_key(a))
        .map(|&a| (a, format!("f_{a:x}")))
        .chain(env.imports.iter().map(|(&a, n)| (a, n.clone())))
        .collect();
    // Place address-taken functions first to shorten indirect calls.
    targets.sort_by_key(|(a, _)| !env.p.code_pointers.contains(a));
    let len = (targets.len() * 2).next_power_of_two().max(16);
    let mask = u32::try_from(len).context("dispatch table too large")? - 1;
    let shift = 32 - len.ilog2();
    let mut slots = vec![None; len];
    let mut cold = Vec::new();
    for (a, name) in &targets {
        let address = u32::try_from(*a)
            .ok()
            .and_then(|x| x.checked_add(LOAD_BASE as u32))
            .context("dispatch address exceeds 32 bits")?;
        let mut h = table::tag(table::hash(address), shift);
        while let Some((key, _, _)) = slots[h as usize] {
            if table::selects(u64::from(key), u64::from(address)) {
                bail!("duplicate dispatch address {address:#x}");
            }
            h = table::slot(h + 1, mask);
        }
        // Each browser worker instantiates the whole Wasm function table.
        // Share entries for cold code, retaining direct calls for imports
        // and profiled targets (all relocated pointers without a profile).
        let direct = env.imports.contains_key(a)
            || order.contains_key(a)
            || (order.is_empty() && env.p.code_pointers.contains(a));
        let rank = if direct {
            None
        } else {
            cold.push(name);
            Some((cold.len() - 1) as u64)
        };
        slots[h as usize] = Some((address, name, rank));
    }
    let mut c = String::new();
    writeln!(
        c,
        "_Static_assert(_Alignof(Ctx) >= {}, \"dispatch group exceeds Ctx alignment\");",
        group::SIZE
    )
    .unwrap();
    let names: BTreeSet<&String> = targets.iter().map(|(_, n)| n).collect();
    for n in names {
        writeln!(c, "void {n}(Ctx *);").unwrap();
    }
    for (a, w) in wraps {
        writeln!(c, "void {w}(Ctx *, Fn *);\nvoid f_{a:x}(Ctx *);").unwrap();
        writeln!(c, "void w_{a:x}(Ctx *c) {{ {w}(c, f_{a:x}); }}").unwrap();
    }
    if !syms.is_empty() {
        for (_, s) in syms {
            writeln!(c, "extern u64 {s};").unwrap();
        }
        c.push_str("__attribute__((constructor)) static void syms(void) {");
        for (a, s) in syms {
            write!(c, " {s} = {:#x};", LOAD_BASE + a).unwrap();
        }
        c.push_str(" }\n");
    }
    for (index, batch) in cold.chunks(group::SIZE).enumerate() {
        writeln!(c, "static void group_{index}(Ticket *t) {{").unwrap();
        writeln!(c, "  __UINTPTR_TYPE__ n = (__UINTPTR_TYPE__)t;").unwrap();
        writeln!(c, "  Ctx *c = (Ctx *)({});", group::base!()).unwrap();
        writeln!(c, "  switch ({}) {{", group::slot!()).unwrap();
        for (slot, name) in batch.iter().enumerate() {
            writeln!(c, "  case {slot}: TAIL({name});").unwrap();
        }
        c.push_str("  default: __builtin_trap();\n  }\n}\n");
    }
    writeln!(c, "const Target guest_targets[{len}] = {{").unwrap();
    for (i, s) in slots.iter().enumerate() {
        match *s {
            Some((a, name, None)) => writeln!(c, "[{i}] = {{{a:#x}, 0, {name}}},").unwrap(),
            Some((a, _, Some(n))) => writeln!(
                c,
                "[{i}] = {{{a:#x}, {}, group_{}}},",
                group::slot(n),
                group::block(n)
            )
            .unwrap(),
            None => {}
        }
    }
    write!(
        c,
        "}};
u64 guest_find(u64 a) {{
  if (a >> 32) return a >> 32 == 0xffffffffu && (u32)a ? a : 0;
  const u32 shift = {shift}, mask = {mask}, address = (u32)a;
  u32 mixed = {};
  for (u32 h = {};;) {{
    u32 value = guest_targets[h].address;
    if (!value) return 0;
    if (value == address) return (u64)h + 1;
    mixed = h + 1;
    h = {};
  }}
}}
void guest_call(Ctx *c, u64 a) {{
  u64 key = guest_find(a);
  if (!key) guest_trap(0, a);
  Target b = resolve_target(key);
  BRANCH(b, c);
}}
#ifdef __cpp_exceptions
void guest_unwind(void) {{ throw GuestUnwind{{}}; }}
int guest_try_call(Ctx *c, u64 a) {{
  try {{ guest_call(c, a); return 1; }}
  catch (...) {{ return 0; }}
}}
#else
void guest_unwind(void) {{}}
int guest_try_call(Ctx *c, u64 a) {{
  u64 ret = c->x[30];
  guest_call(c, a);
  return c->x[30] == ret;
}}
#endif
u32 pair_lock;
",
        table::hash!(),
        table::tag!(),
        table::slot!()
    )
    .unwrap();
    Ok(c)
}

// Weak stand-ins for every import, so a link succeeds whatever the runtime defines and a call to a missing one
// names it. Linked after the runtime archive: a weak definition already in the link keeps an archive member out.
fn missing(imports: &BTreeMap<u64, &str>) -> String {
    let names: BTreeSet<&str> = imports.values().copied().collect();
    let mut c = String::from(
        "#include \"rt.h\"\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n#define MISSING(n) __attribute__((weak)) void imp_##n(Ctx *c) { guest_missing(c, #n); }\n",
    );
    for n in names {
        writeln!(c, "MISSING({n})").unwrap();
    }
    c.push_str("#ifdef __cplusplus\n}\n#endif\n");
    c
}

struct Image {
    bytes: Vec<u8>,
    stubs: BTreeMap<u64, String>,
    synthetic: BTreeMap<String, u64>,
    data_imports: Vec<DataImport>,
}

struct DataImport {
    name: String,
    slot: u64,
    addend: i64,
}

impl Image {
    fn new(p: &Program, runtime: &BTreeSet<String>) -> Result<Self> {
        if let Some(at) = p.unhandled.first() {
            bail!(
                "{} dynamic relocations of unhandled type, first at {at:#x}",
                p.unhandled.len()
            );
        }
        let stubs = p.stubs.clone();
        let canonical: BTreeMap<&str, u64> =
            stubs.iter().rev().map(|(&a, n)| (n.as_str(), a)).collect();
        let end = p.end().next_multiple_of(16);
        let mut synthetic = BTreeMap::new();
        for s in p.slots.iter().filter(|s| s.kind == ImportKind::Function) {
            if !canonical.contains_key(s.name.as_str()) && !synthetic.contains_key(&s.name) {
                synthetic.insert(s.name.clone(), end + 4 * synthetic.len() as u64);
            }
        }
        let size = end + 4 * synthetic.len() as u64;
        let mut bytes = vec![0u8; size as usize];
        for s in &p.segments {
            bytes[s.addr as usize..][..s.data.len()].copy_from_slice(s.data);
        }
        let mut put = |at: u64, v: u64| -> Result<()> {
            bytes
                .get_mut(at as usize..at as usize + 8)
                .context("relocation outside the image")?
                .copy_from_slice(&v.to_le_bytes());
            Ok(())
        };
        for &(at, target) in &p.relative {
            put(at, LOAD_BASE + target)?;
        }
        let mut data_imports = Vec::new();
        for s in p
            .slots
            .iter()
            .filter(|s| !s.weak || runtime.contains(&format!("imp_{}", s.name)))
        {
            match s.kind {
                ImportKind::Function => {
                    let a = canonical
                        .get(s.name.as_str())
                        .or(synthetic.get(&s.name))
                        .context("import without address")?;
                    put(s.slot, (LOAD_BASE + a).wrapping_add_signed(s.addend))?;
                }
                ImportKind::Data => data_imports.push(DataImport {
                    name: s.name.clone(),
                    slot: LOAD_BASE + s.slot,
                    addend: s.addend,
                }),
            }
        }
        for name in stubs
            .values()
            .chain(synthetic.keys())
            .chain(data_imports.iter().map(|d| &d.name))
        {
            if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                bail!("import {name} is not a C identifier");
            }
        }
        Ok(Self {
            bytes,
            stubs,
            synthetic,
            data_imports,
        })
    }

    // the guest_image the runtime starts from, in guest addresses with 0 for what is absent
    fn describe(&self, p: &Program) -> String {
        let at = |a: Option<u64>| a.map_or(0, |a| LOAD_BASE + a);
        let range = |r: &Option<std::ops::Range<u64>>| {
            let r = r
                .as_ref()
                .map_or(0..0, |r| at(Some(r.start))..at(Some(r.end)));
            format!("{{{:#x}, {:#x}}}", r.start, r.end)
        };
        let tls = p.tls.as_ref().map_or(String::from("0, 0, 0, 0"), |t| {
            format!(
                "{:#x}, {:#x}, {:#x}, {:#x}",
                LOAD_BASE + t.addr,
                t.data.len(),
                t.size,
                t.align
            )
        });
        let mut c = String::new();
        for d in &self.data_imports {
            writeln!(c, "extern char imp_{}[] __attribute__((weak));", d.name).unwrap();
        }
        c.push_str("static const DataImport data[] = {");
        for d in &self.data_imports {
            write!(
                c,
                "{{{:#x}, {}, \"{n}\", imp_{n}}}, ",
                d.slot,
                d.addend,
                n = d.name
            )
            .unwrap();
        }
        let i = &p.init;
        writeln!(
            c,
            "{{0}}}};\nconst Image guest_image = {{{:#x}, {:#x}, {:#x}, {:#x}, {}, {:#x}, {:#x}, {:#x}, {}, {}, {}, {tls}, data}};",
            LOAD_BASE,
            LOAD_BASE + self.bytes.len() as u64,
            LOAD_BASE + p.entry,
            at(p.phdr),
            p.phnum,
            at(p.eh_frame_hdr),
            at(i.init),
            at(i.fini),
            range(&i.preinit_array),
            range(&i.init_array),
            range(&i.fini_array),
        )
        .unwrap();
        c
    }
}

pub(crate) enum Flow {
    Next,
    Jump(u64),
    Branch(u64),
    Call,
    Stop,
}

pub(crate) fn flow(a: u64, i: &Instruction) -> Flow {
    let target = |o: &Operand| match o {
        Operand::PCOffset(off) => Some(a.wrapping_add_signed(*off)),
        _ => None,
    };
    use Opcode::*;
    match i.opcode {
        B => target(&i.operands[0]).map_or(Flow::Stop, Flow::Jump),
        Bcc(_) => target(&i.operands[0]).map_or(Flow::Next, Flow::Branch),
        CBZ | CBNZ => target(&i.operands[1]).map_or(Flow::Next, Flow::Branch),
        TBZ | TBNZ => target(&i.operands[2]).map_or(Flow::Next, Flow::Branch),
        BL => Flow::Call,
        BR | RET | BRK | UDF | HLT | ERET | BRAA | BRAAZ | BRAB | BRABZ | RETAA | RETAB => {
            Flow::Stop
        }
        _ => Flow::Next,
    }
}

pub(crate) type Insts = BTreeMap<u64, Option<Instruction>>;
pub(crate) type Tables = BTreeMap<u64, Option<Vec<u64>>>;

// clang/gcc switch lowering: target = anchor (adr) + (table[index] << shift), table at adrp+add, index < bound
#[derive(Clone, Copy, PartialEq)]
pub(crate) struct Table {
    anchor: u64,
    pub base: u64,
    size: u8,
    signed: bool,
    shift: u8,
    bound: Option<u64>,
}

// the table load: its base is a constant of the dispatch sequence or the value x<n> holds at the load
#[derive(Clone, Copy)]
struct Load {
    at: u64,
    base: Option<u64>,
    reg: u16,
    index: u16,
    size: u8,
    signed: bool,
}

#[derive(Clone, Copy)]
enum Sym {
    Unknown,
    Const(u64),
    Entry(Load),
    Target(u64, Load, u8),
    Relative,
}

// None: an indirect jump; Some(None): a jump relative to a constant whose table was not found
pub(crate) fn jump_table(
    env: &Env,
    insts: &Insts,
    tables: &Tables,
    br: u64,
    alone: bool,
) -> Option<Option<Table>> {
    let cfg = Reach::new(env, insts, tables, br, alone);
    // the dispatch sequence: straight-line code entered only at its first instruction
    let mut start = br;
    while br - start < 4 * 24
        && !cfg.labels.contains(&start)
        && !env.p.landing_pads.contains(&start)
        && cfg
            .preds
            .get(&start)
            .is_some_and(|p| p.contains(&(start - 4)))
    {
        start -= 4;
    }
    let reg = |o: &Operand| match o {
        Operand::Register(_, n) | Operand::RegisterOrSP(_, n) => Some(*n as usize),
        _ => None,
    };
    let mut regs = [Sym::Unknown; 33];
    for a in (start..br).step_by(4) {
        let Some(Some(i)) = insts.get(&a) else {
            continue;
        };
        let o = &i.operands;
        use Opcode::*;
        let value = match (i.opcode, &o[1], &o[2]) {
            (ADRP, Operand::PCOffset(off), _) => Sym::Const((a & !0xfff).wrapping_add_signed(*off)),
            (ADR, Operand::PCOffset(off), _) => Sym::Const(a.wrapping_add_signed(*off)),
            (ADD, b, Operand::Immediate(v)) => match regs[reg(b)?] {
                Sym::Const(c) => Sym::Const(c + *v as u64),
                _ => Sym::Unknown,
            },
            (ORR, Operand::Register(_, 31), Operand::RegShift(ShiftStyle::LSL, 0, _, m)) => {
                regs[*m as usize]
            }
            (LDRB | LDRH | LDRSW | LDR | LDRSB | LDRSH, Operand::RegRegOffset(b, m, ..), _) => {
                let wide = matches!(o[0], Operand::Register(SizeCode::X, _));
                let (size, signed) = match i.opcode {
                    LDRB => (1, false),
                    LDRSB => (1, true),
                    LDRH => (2, false),
                    LDRSH => (2, true),
                    LDRSW => (4, true),
                    _ if wide => (8, false),
                    _ => (4, false),
                };
                let base = match regs[*b as usize] {
                    Sym::Const(t) => Some(t),
                    _ => None,
                };
                Sym::Entry(Load {
                    at: a,
                    base,
                    reg: *b,
                    index: *m,
                    size,
                    signed,
                })
            }
            (ADD, b, Operand::RegShift(style, amt, _, m)) => {
                match (regs[reg(b)?], regs[*m as usize]) {
                    (Sym::Const(anchor), Sym::Entry(load)) => {
                        let signed = load.signed
                            || matches!(
                                style,
                                ShiftStyle::SXTW | ShiftStyle::SXTH | ShiftStyle::SXTB
                            );
                        Sym::Target(anchor, Load { signed, ..load }, *amt)
                    }
                    (Sym::Const(_), _) => Sym::Relative,
                    _ => Sym::Unknown,
                }
            }
            _ => Sym::Unknown,
        };
        if let Some(d) = reg(&o[0]) {
            regs[d] = value;
        }
    }
    let Some(Some(i)) = insts.get(&br) else {
        return None;
    };
    let (anchor, load, shift) = match regs[reg(&i.operands[0])?] {
        Sym::Target(anchor, load, shift) => (anchor, load, shift),
        Sym::Relative => return Some(None),
        _ => return None,
    };
    let base = load.base.or_else(|| cfg.value(load.at, load.reg));
    Some(base.map(|base| Table {
        anchor,
        base,
        size: load.size,
        signed: load.signed,
        shift,
        bound: cfg.bound(load.at, load.index),
    }))
}

// Without a bound the table runs to the first entry that is no code of the function. Tables never overlap, so
// one also ends where another of the function starts.
pub(crate) fn targets(
    env: &Env,
    table: &Table,
    starts: &BTreeSet<u64>,
    lo: u64,
    hi: u64,
) -> Option<Vec<u64>> {
    let size = table.size as u64;
    let room = starts
        .range(table.base + 1..)
        .next()
        .map_or(65536, |&next| (next - table.base) / size);
    let mut targets = Vec::new();
    for k in 0..table.bound.unwrap_or(4096).min(room) {
        let Some(b) = env.p.bytes(table.base + k * size, size) else {
            break;
        };
        let raw = b.iter().rev().fold(0u64, |v, &x| v << 8 | x as u64);
        let bits = 64 - 8 * table.size as u32;
        let entry = if table.signed {
            ((raw << bits) as i64 >> bits) as u64
        } else {
            raw
        };
        let t = table.anchor.wrapping_add(entry << table.shift);
        let code = t.is_multiple_of(4) && env.p.code_end(t).is_some();
        match (table.bound, code && lo <= t && t < hi, code) {
            (None, false, _) => break,
            (Some(_), _, false) => return None,
            _ => targets.push(t),
        }
    }
    (!targets.is_empty()).then_some(targets)
}

// Backward walks over a function's control flow from the table load of dispatch `br`. Code with no known
// predecessor counts as reachable from `br` and, unless `alone`, from every other dispatch with unknown targets.
// `labels` are the targets of direct branches: table targets are left out, since entries read past the end of a
// table without a bound can land anywhere, including in a dispatch sequence.
struct Reach<'e> {
    env: &'e Env<'e>,
    insts: &'e Insts,
    preds: BTreeMap<u64, Vec<u64>>,
    open: Vec<u64>,
    labels: BTreeSet<u64>,
}

impl<'e> Reach<'e> {
    fn new(env: &'e Env<'e>, insts: &'e Insts, tables: &Tables, br: u64, alone: bool) -> Self {
        let (mut preds, mut open, mut labels) =
            (BTreeMap::<u64, Vec<u64>>::new(), vec![br], BTreeSet::new());
        for (&a, i) in insts {
            let succs = match i.map(|i| (i.opcode, flow(a, &i))) {
                Some((_, Flow::Call)) if i.is_some_and(|i| env.calls_noreturn(a, &i)) => Vec::new(),
                Some((_, Flow::Next | Flow::Call)) => vec![a + 4],
                Some((_, Flow::Branch(t))) => {
                    labels.insert(t);
                    vec![a + 4, t]
                }
                Some((_, Flow::Jump(t))) => {
                    labels.insert(t);
                    vec![t]
                }
                Some((Opcode::BR, _)) => match tables.get(&a) {
                    Some(Some(t)) => t.clone(),
                    _ if !alone && a != br => {
                        open.push(a);
                        Vec::new()
                    }
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            };
            for t in succs {
                preds.entry(t).or_default().push(a);
            }
        }
        Reach {
            env,
            insts,
            preds,
            open,
            labels,
        }
    }

    // Visits every path backward from `at` until `stop` ends it (Some(true): done, Some(false): go on, None:
    // give up), failing at a function entry or landing pad, whose callers are unknown.
    fn walk(
        &self,
        at: u64,
        mut stop: impl FnMut(u64, &Instruction, u64) -> Option<bool>,
    ) -> Option<()> {
        let (mut seen, mut work) = (BTreeSet::new(), vec![at]);
        while let Some(b) = work.pop() {
            if self.env.entries.contains_key(&b) || self.env.p.landing_pads.contains(&b) {
                return None;
            }
            for &p in self.preds.get(&b).unwrap_or(&self.open) {
                if seen.insert((p, b)) && !stop(p, self.insts.get(&p)?.as_ref()?, b)? {
                    work.push(p);
                }
            }
        }
        Some(())
    }

    // The value of x<r> just before `at` when every definition reaching it is the same constant: a table base
    // hoisted out of the loop that dispatches through it, possibly set on several paths or spilled around calls.
    // The walk follows the value back through copies, added offsets and frame slots (x29 or sp plus offset).
    fn value(&self, at: u64, r: u16) -> Option<u64> {
        use Opcode::*;
        use Operand::*;
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        enum Loc {
            Reg(u16),
            Slot(u16, i32),
        }
        enum Step {
            Back(Loc, u64),
            Found(u64),
        }
        let x = |o: &Operand| match *o {
            Register(SizeCode::X, n) if n != 31 => Some(n),
            _ => None,
        };
        let store = |op: Opcode| format!("{op:?}").starts_with("ST");
        let (mut found, mut seen, mut work) =
            (None, BTreeMap::new(), vec![(at, Loc::Reg(r), 0u64)]);
        while let Some((b, loc, add)) = work.pop() {
            if self.env.entries.contains_key(&b) || self.env.p.landing_pads.contains(&b) {
                return None;
            }
            for &p in self.preds.get(&b).unwrap_or(&self.open) {
                match seen.insert((p, b, loc), add) {
                    Some(old) if old == add => continue,
                    Some(_) => return None,
                    None => {}
                }
                let i = self.insts.get(&p)?.as_ref()?;
                let defs = crate::sem::defs(self.env, p, i);
                // bytes an access moves, and a base it writes back: the change and the access offset from the new base
                let width: i32 = i
                    .operands
                    .iter()
                    .map(|o| match *o {
                        Register(SizeCode::X, _) => 8,
                        Register(SizeCode::W, _) => 4,
                        SIMDRegister(s, _) => crate::sem::bytes(s),
                        SIMDRegisterGroup(_, _, _, k) => 16 * k as i32,
                        _ => 0,
                    })
                    .sum();
                let moved = i.operands.iter().find_map(|o| match *o {
                    RegPreIndex(m, w, true) => Some((m, w, 0)),
                    RegPostIndex(m, w) => Some((m, w, -w)),
                    _ => None,
                });
                let step = match (loc, i.opcode, &i.operands) {
                    (Loc::Reg(r), ..) if defs >> r & 1 == 0 => Step::Back(loc, 0),
                    (Loc::Reg(_), ADRP, [_, PCOffset(off), ..]) => {
                        Step::Found((p & !0xfff).wrapping_add_signed(*off))
                    }
                    (Loc::Reg(_), ADR, [_, PCOffset(off), ..]) => {
                        Step::Found(p.wrapping_add_signed(*off))
                    }
                    (Loc::Reg(_), ADD, [_, RegisterOrSP(SizeCode::X, n), Immediate(v), _]) => {
                        Step::Back(Loc::Reg(*n), *v as u64)
                    }
                    (
                        Loc::Reg(_),
                        ORR,
                        [
                            _,
                            Register(_, 31),
                            RegShift(ShiftStyle::LSL, 0, SizeCode::X, m),
                            _,
                        ],
                    ) => Step::Back(Loc::Reg(*m), 0),
                    (Loc::Reg(r), LDR | LDUR, [t, RegPreIndex(n, off, false), ..])
                        if x(t) == Some(r) =>
                    {
                        Step::Back(Loc::Slot(*n, *off), 0)
                    }
                    (Loc::Reg(r), LDP, [t, u, RegPreIndex(n, off, false), _])
                        if x(t) == Some(r) || x(u) == Some(r) =>
                    {
                        Step::Back(
                            Loc::Slot(*n, if x(t) == Some(r) { *off } else { *off + 8 }),
                            0,
                        )
                    }
                    (Loc::Reg(_), ..) => return None,
                    (Loc::Slot(n, _), ..) if n != 29 && n != 31 => return None,
                    // the frame moves: x29 or sp set from the other plus a constant, or written back by an access
                    (
                        Loc::Slot(n, off),
                        ADD | SUB,
                        [
                            RegisterOrSP(_, d),
                            RegisterOrSP(SizeCode::X, m),
                            Immediate(k),
                            _,
                        ],
                    ) if *d == n && (*m == 29 || *m == 31) => {
                        let k = *k as i32;
                        Step::Back(
                            Loc::Slot(*m, if i.opcode == ADD { off + k } else { off - k }),
                            0,
                        )
                    }
                    (Loc::Slot(n, off), op, _) if moved.is_some_and(|(m, ..)| m == n) => {
                        let (_, w, at) = moved?;
                        if store(op) && at < off + 8 && off < at + width {
                            return None;
                        }
                        Step::Back(Loc::Slot(n, off + w), 0)
                    }
                    (Loc::Slot(n, _), ..) if defs >> n & 1 != 0 => return None,
                    (Loc::Slot(n, off), STR | STUR, [s, RegPreIndex(m, at, false), ..])
                        if *m == n && *at == off =>
                    {
                        Step::Back(Loc::Reg(x(s)?), 0)
                    }
                    (Loc::Slot(n, off), STP, [s, t, RegPreIndex(m, at, false), _])
                        if *m == n && (*at == off || *at + 8 == off) =>
                    {
                        Step::Back(Loc::Reg(x(if *at == off { s } else { t })?), 0)
                    }
                    // any other store that can reach into the slot's eight bytes
                    (
                        Loc::Slot(n, off),
                        op,
                        [_, RegPreIndex(m, at, false), ..] | [_, _, RegPreIndex(m, at, false), _],
                    ) if *m == n && store(op) && *at < off + 8 && off < *at + width => {
                        return None;
                    }
                    (Loc::Slot(..), ..) => Step::Back(loc, 0),
                };
                match step {
                    // a frame that keeps moving around a loop no longer holds the slot
                    Step::Back(Loc::Slot(_, off), _) if !(-4096..4096).contains(&off) => {
                        return None;
                    }
                    Step::Back(l, k) => work.push((p, l, add.wrapping_add(k))),
                    Step::Found(v)
                        if *found.get_or_insert(v.wrapping_add(add)) != v.wrapping_add(add) =>
                    {
                        return None;
                    }
                    Step::Found(_) => {}
                }
            }
        }
        found
    }

    // the largest bound on x<index> at `at` that every path checks with `cmp` and an unsigned branch around it
    fn bound(&self, at: u64, index: u16) -> Option<u64> {
        let mut max = 0;
        self.walk(at, |p, i, b| {
            // the compare sets the flags only when the branch is entered from it alone
            let cmp = match (self.preds.get(&p), self.insts.get(&(p - 4))) {
                (Some(q), Some(Some(c))) if *q == [p - 4] && c.opcode == Opcode::SUBS => {
                    match (c.operands[0], c.operands[1], c.operands[2]) {
                        (
                            Operand::Register(_, 31),
                            Operand::Register(_, n) | Operand::RegisterOrSP(_, n),
                            Operand::Immediate(k),
                        ) if n == index => Some(k as u64),
                        _ => None,
                    }
                }
                _ => None,
            };
            let taken = matches!(flow(p, i), Flow::Branch(t) if t == b);
            let bound = match (i.opcode, taken, cmp) {
                (Opcode::Bcc(8), false, Some(k)) | (Opcode::Bcc(9), true, Some(k)) => k + 1,
                (Opcode::Bcc(2), false, Some(k)) | (Opcode::Bcc(3), true, Some(k)) => k,
                _ if crate::sem::defs(self.env, p, i) >> index & 1 != 0 => return None,
                _ => return Some(false),
            };
            max = max.max(bound);
            Some(true)
        })?;
        (max > 0).then_some(max)
    }
}
