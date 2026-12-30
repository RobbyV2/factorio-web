use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write as _},
    fs, mem,
    path::Path,
};

use anyhow::{Context, Result, bail, ensure};
use object::{Architecture, read::archive::ArchiveFile};
use rayon::prelude::*;
use yaxpeax_arch::{Decoder, U8Reader};
use yaxpeax_arm::armv8::a64::{InstDecoder, Instruction, Opcode, Operand, ShiftStyle, SizeCode};

use crate::profile::Profile;
use crate::program::{ImportKind, Program};
use crate::rules::{INSERTED, Optimizations, Report, digest};
use crate::sem::bank::Contract;
use crate::{group, offset, table};

pub const LOAD_BASE: u64 = 0x100_0000;
pub(crate) const NZCV: u16 = 0x5a10;
// Imports that neither throw nor run other code
const QUIET: [&str; 10] = [
    "memcpy", "memmove", "memset", "memcmp", "bcmp", "strlen", "malloc", "calloc", "realloc",
    "free",
];
// Functions that do not return to their fallthrough (imports or static C++ unwind/abort symbols)
const NORETURN: [&str; 21] = [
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
    "_ZSt9terminatev",
    "__cxa_bad_cast",
    "__cxa_bad_typeid",
    "__cxa_pure_virtual",
    "__cxa_deleted_virtual",
];
const FILE_BYTES: usize = 4 << 20;
// instructions per piece of a giant function
const PIECE: u64 = 16384;
pub const RT_H: &str = include_str!("rt.h");
// the first address an offset may reach is the first the guest has
const _: () = assert!(offset::folds(LOAD_BASE) && !offset::folds(LOAD_BASE + 1));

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
    // 8-byte loads of shared_ptr counts and guards, made as wide as the writes they read
    pub narrowed: usize,
    pub specialized: usize,
    pub inlined_pairs: usize,
    pub input_pairs: usize,
    // by a constant, written back from a multiplication
    pub divisions: usize,
    pub optimizations: Report,
    // Digests of the output and of the common C with the rule sources.
    pub text: String,
    pub base: Option<String>,
    pub rule_sources: String,
    sources: BTreeMap<String, String>,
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
        self.narrowed += o.narrowed;
        self.c_bytes += o.c_bytes;
        for (k, n) in &o.unsupported {
            *self.unsupported.entry(k.clone()).or_default() += n;
        }
    }
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let pct = |a: usize, b: usize| 100.0 * a as f64 / b.max(1) as f64;
        writeln!(f, "functions      {}", self.functions)?;
        writeln!(f, "optimizations  {}", self.optimizations)?;
        writeln!(f, "text           {}", self.text)?;
        if let Some(base) = &self.base {
            writeln!(f, "base           {base}")?;
        }
        writeln!(f, "rule-sources   {}", self.rule_sources)?;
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
        writeln!(
            f,
            "narrowed       {} loads of shared_ptr counts and guards",
            self.narrowed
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
            writeln!(
                f,
                "call pairs     {} inlined, {} additional pairs passing arguments directly",
                self.inlined_pairs, self.input_pairs
            )?;
        }
        writeln!(
            f,
            "divisions      {} by a constant, each compared with its instructions",
            self.divisions
        )?;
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

// What can be left out of a translation, by the names of optimizations.toml with _ for -
macro_rules! passes {
    ($($name:ident)*) => {
        #[derive(Clone, Copy)]
        pub(crate) struct Passes {
            $(pub $name: bool,)*
        }

        impl Passes {
            const NAMES: &[&str] = &[$(stringify!($name)),*];

            fn without(off: &BTreeSet<String>) -> Self {
                let on = |name: &str| !off.contains(&name.replace('_', "-"));
                Self { $($name: on(stringify!($name)),)* }
            }

            pub const ALL: Self = Self { $($name: true,)* };
        }
    };
}
passes! {
    flags_from_operands one_nan_test_per_run doubles_in_scalar_locals divisions_written_back offsets_in_the_access
    paired_saves returns_without_epilogue typed_leaf_calls inlined_callees guarded_calls jumps_by_table_index
    shared_call_table_entries fixed_registers prefetches hot_functions_together
    entities_in_update_order short_lived_blocks_apart shared_memory_bases
}

/// Whether the translator has a pass of this name
pub fn is_pass(name: &str) -> bool {
    matches!(
        name,
        "branch-hints" | "static-branch-hints" | "shared-cold-bodies"
    ) || Passes::NAMES.contains(&name.replace('-', "_").as_str())
}

pub(crate) struct Env<'p> {
    pub p: &'p Program<'p>,
    pub trace: bool,
    pub on: Passes,
    pub entries: BTreeMap<u64, u64>,
    // C functions standing in for guest code: imports at their stubs, hooks at the functions they replace
    pub imports: BTreeMap<u64, String>,
    // functions whose runtime wrapper calls the translated original
    pub wraps: BTreeSet<u64>,
    pub noreturn: BTreeSet<u64>,
    pub nothrow: BTreeSet<u64>,
    // functions that lead to nothing but `QUIET` imports, so that no landing pad of a caller follows them
    pub quiet: BTreeSet<u64>,
    pub guards: BTreeMap<u64, u64>,
    pub counted: BTreeMap<u64, Vec<u64>>,
    // where every jump table starts
    pub tables: BTreeSet<u64>,
    pub bank: BTreeMap<u64, Contract>,
    // what functions whose address is taken read of the bank or return changed: a call through a pointer, which may
    // reach any of them, passes it and takes it back, and so does every function
    pub shared: Contract,
    // functions the executable or the runtime has a pointer to
    pub addressed: BTreeSet<u64>,
    pub flag_results: BTreeSet<u64>,
    // entries that are no functions of their own: pieces of cut functions, and code only jumps lead to
    pub parts: BTreeSet<u64>,
}

impl Env<'_> {
    // whether its caller has to know that it reads registers of the bank or returns them changed
    fn shares(&self, a: u64) -> bool {
        let c = self.bank.get(&a);
        c.is_some_and(|c| c.join(self.shared) != self.shared)
    }

    pub fn decode(&self, a: u64) -> Option<Instruction> {
        let word = self.p.word(a)?;
        match InstDecoder::default().decode(&mut U8Reader::new(&word.to_le_bytes()[..])) {
            Ok(mut i) if i.opcode != Opcode::Invalid => {
                // yaxpeax calls the zero extension of w<m> in a 64-bit sum a left shift, which keeps 32 bits
                if let [
                    _,
                    Operand::RegisterOrSP(SizeCode::X, _),
                    Operand::RegShift(style @ ShiftStyle::LSL, _, SizeCode::W, _),
                    _,
                ] = &mut i.operands
                {
                    *style = ShiftStyle::UXTW;
                }
                Some(i)
            }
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

    // whether a call of `t` can neither throw nor longjmp
    pub fn is_quiet(&self, t: u64) -> bool {
        match self.imports.get(&t) {
            Some(n) => QUIET.contains(&n.trim_start_matches("imp_")),
            None => self.quiet.contains(&t) && !self.wraps.contains(&t),
        }
    }

    fn compute_quiet(&mut self) {
        // where each function goes, none if a register decides it
        let leads = |(&start, &end): (&u64, &u64)| {
            let mut to = Vec::new();
            for a in (start..end).step_by(4) {
                let Some(i) = self.decode(a) else { continue };
                match flow(a, &i) {
                    Flow::Call => match i.operands[0] {
                        Operand::PCOffset(off) if !self.calls_noreturn(a, &i) => {
                            to.push(a.wrapping_add_signed(off));
                        }
                        _ => return None,
                    },
                    Flow::Jump(t) | Flow::Branch(t) if !(start..end).contains(&t) => to.push(t),
                    _ if matches!(i.opcode, Opcode::BR | Opcode::SVC) => return None,
                    _ if i.opcode == Opcode::RET
                        && i.operands[0] != Operand::Register(SizeCode::X, 30) =>
                    {
                        return None;
                    }
                    Flow::Next if a + 4 == end => to.push(end),
                    _ => {}
                }
            }
            Some((start, to))
        };
        let mut found: Vec<(u64, Vec<u64>)> = self.entries.par_iter().filter_map(leads).collect();
        self.quiet = found.iter().map(|f| f.0).collect();
        loop {
            let before = found.len();
            found.retain(|(_, to)| to.iter().all(|&t| self.is_quiet(t)));
            if found.len() == before {
                return;
            }
            self.quiet = found.iter().map(|f| f.0).collect();
        }
    }

    pub fn reads_flags(&self, a: u64) -> bool {
        self.flags_from(a, true, self.flag_results.contains(&a))
    }

    pub fn flags_from(&self, a: u64, indirect: bool, result: bool) -> bool {
        let (mut seen, mut work) = (BTreeSet::new(), vec![a]);
        while let Some(a) = work.pop() {
            if self.imports.contains_key(&a) || !seen.insert(a) {
                continue;
            }
            let Some(i) = self.decode(a) else { continue };
            use Opcode::*;
            let sets = match i.opcode {
                Bcc(_) | CSEL | CSINC | CSINV | CSNEG | CCMP | CCMN | FCCMP | FCCMPE | FCSEL
                | ADC | ADCS | SBC | SBCS | SETF8 | SETF16 | RMIF => return true,
                BR if indirect => return true,
                MRS if i.operands[1] == Operand::SystemReg(NZCV) => return true,
                RET if result || i.operands[0] != Operand::Register(SizeCode::X, 30) => {
                    return true;
                }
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
    // Bound the exception paths V8 merges at one handler to limit compiler memory.
    let mut from = start;
    while let Some((&site, _)) = env.p.call_sites.range(from..end).nth(1024) {
        let last = pieces.range(from + 1..=site).next_back();
        from = last.copied().unwrap_or(site);
        pieces.insert(from);
    }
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
    pub flag_results: BTreeSet<u64>,
    pub promotions: Vec<(String, String)>,
    // where its jump tables start
    pub tables: Vec<u64>,
    pub divisions: Vec<crate::sem::division::Division>,
    pub imports: BTreeSet<String>,
    pub stats: Stats,
    pub groups: Vec<crate::sem::arithmetic::Group>,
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
// guest address of that function or data symbol before main; off_<optimization> is 1 there if the translation leaves it
// out; and a weak import without imp_<name> resolves to 0 as a dynamic linker leaves it.
// `out` takes each file of the translation by name.
pub fn translate(
    p: &Program,
    out: &mut Out,
    trace: bool,
    runtime: &BTreeSet<String>,
    profile: Option<&Path>,
    optimizations: &Optimizations,
) -> Result<Stats> {
    generate(p, out, trace, runtime, profile, optimizations, true)
}

pub(crate) fn generate(
    p: &Program,
    out: &mut Out,
    trace: bool,
    runtime: &BTreeSet<String>,
    profile: Option<&Path>,
    optimizations: &Optimizations,
    check_base: bool,
) -> Result<Stats> {
    if p.arch != Architecture::Aarch64 {
        bail!("translation reads AArch64 only, not {:?}", p.arch);
    }
    let mut written = BTreeMap::new();
    let out: &mut Out = &mut |name: &str, bytes: &[u8]| {
        written.insert(name.to_owned(), digest(bytes));
        out(name, bytes)
    };
    let image = Image::new(p, runtime)?;
    let switches = switches(optimizations, runtime)?;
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
    let mut wraps: BTreeMap<u64, Vec<String>> =
        found("wrap_").map(|(a, h)| (a, vec![h.clone()])).collect();
    let syms: Vec<(u64, &String)> = found("sym_").collect();
    let hooked = found("hook_")
        .map(|(a, h)| (a, h.clone()))
        .chain(wraps.keys().map(|a| (*a, format!("w_{a:x}"))));
    let mut env = Env {
        p,
        trace,
        on: Passes::ALL,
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
        quiet: BTreeSet::new(),
        tables: BTreeSet::new(),
        bank: BTreeMap::new(),
        shared: Contract::default(),
        addressed: BTreeSet::new(),
        flag_results: BTreeSet::new(),
        parts: BTreeSet::new(),
    };
    let mut starts: BTreeSet<u64> = p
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

    env.parts = pieces.clone();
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
    let base = check_base.then(|| {
        let bodies = env.entries.par_iter().map(|(&a, _)| {
            let lifted = crate::sem::lift(&env, a, false, None);
            digest(lifted.stores.plain(&lifted.c).as_bytes())
        });
        let common = digest(bodies.collect::<Vec<_>>().concat().as_bytes());
        digest((common + &optimizations.sources).as_bytes())
    });
    let (mut holding, mut report) = optimizations.compare(&env);
    env.on = Passes::without(optimizations.off());
    for replacement in &mut holding.replacements {
        for (a, name) in mem::take(&mut replacement.hooks) {
            let entered = if name.starts_with("wrap_") {
                let all = wraps.entry(a).or_default();
                // The first of several rules is entered first and calls the next.
                let mut own = name.clone();
                if !all.is_empty() {
                    write!(own, "_{}", all.len() + 1)?;
                    replacement.rename(&name, &own);
                }
                all.push(own);
                env.wraps.insert(a);
                format!("w_{a:x}")
            } else {
                env.entries.remove(&a);
                starts.remove(&a);
                name.clone()
            };
            if let Some(other) = env.imports.insert(a, entered.clone())
                && other != entered
            {
                bail!("{name} and {other} replace the same function");
            }
        }
    }
    env.compute_nothrow();
    env.compute_quiet();
    let jumps = env.entries.iter().filter(|&(&a, &end)| {
        let mut code = (a..end).step_by(4).filter_map(|a| p.word(a));
        code.any(|w| w & 0xffff_fc1f == 0xd61f_0000) // br
    });
    let jumps: Vec<u64> = jumps.map(|e| *e.0).collect();
    let tables = jumps
        .par_iter()
        .flat_map_iter(|&a| crate::sem::lift(&env, a, false, None).tables);
    env.tables = tables.collect();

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
    if env.on.guarded_calls {
        env.guards = profile.promotions(&env);
    }
    if env.on.guarded_calls && !trace {
        env.counted = profile.frequent_targets(&env, &starts);
    }
    let edited = optimizations.edited(&env, &report);
    let mut lifted: BTreeMap<u64, Lifted> = BTreeMap::new();
    env.addressed = p.addressed();
    env.addressed.extend(syms.iter().map(|s| s.0));
    let mut todo: BTreeSet<u64> = env.entries.keys().copied().collect();
    let mut callers: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
    let mut needs = loop {
        while !todo.is_empty() {
            let results: Vec<(u64, Lifted)> = todo
                .par_iter()
                .map(|&a| {
                    let edited = edited.get(&a).copied();
                    let hot = profile.hot(a) || edited.flatten().is_some();
                    let marked = edited.map(|vectors| vectors.unwrap_or(false));
                    (a, crate::sem::lift(&env, a, hot, marked))
                })
                .collect();
            todo.clear();
            let shared = env.shared;
            for (a, l) in &results {
                for &t in &l.callees {
                    callers.entry(t).or_default().insert(*a);
                    if !env.entries.contains_key(&t) {
                        todo.insert(t);
                    }
                }
            }
            for t in todo.clone() {
                let end = env.next_entry(t);
                env.entries.insert(t, end);
                env.parts.insert(t);
            }
            // Callers are lifted again when a contract turns out larger than they knew. It only grows, so this ends.
            for (a, mut l) in results {
                for &t in &l.flag_results {
                    if env.flag_results.insert(t) {
                        todo.insert(t);
                        todo.extend(callers.get(&t).into_iter().flatten());
                    }
                }
                let old = env.bank.get(&a).copied().unwrap_or_default();
                l.stores.contract = l.stores.contract.join(old);
                if l.stores.contract != old {
                    env.bank.insert(a, l.stores.contract);
                    todo.extend(callers.get(&a).into_iter().flatten());
                }
                lifted.insert(a, l);
            }
            for a in env.addressed.difference(&env.parts) {
                // what one of them changes the others give back as they got it
                let c = env.bank.get(a).copied().unwrap_or_default();
                env.shared.reads |= c.reads | c.changes;
                env.shared.changes |= c.changes;
            }
            // what a function returns changed and has no unwind rule for, an exception leaves changed too
            let throws = env.bank.iter().filter(|(a, _)| !env.is_quiet(**a));
            let left = throws.filter_map(|(a, c)| Some(c.changes & !p.unwound.get(a)?));
            let left = left.fold(0, |m, left| m | left);
            env.shared.reads |= left;
            env.shared.changes |= left;
            if env.shared != shared {
                todo.extend(env.entries.keys());
            }
        }
        let needs = crate::sem::needs(&lifted, &env);
        for (to, regs) in crate::sem::bank::owed(&lifted, &needs, &env) {
            let known = match to {
                Some(a) => env.bank.entry(a).or_default(),
                None => &mut env.shared,
            };
            known.reads |= regs;
            known.changes |= regs;
            match to {
                Some(a) => todo.extend(callers.get(&a).into_iter().flatten().chain([&a])),
                None => todo.extend(env.entries.keys()),
            }
        }
        if todo.is_empty() {
            break needs;
        }
    };

    let order = profile.order(&lifted, &env)?;
    let input_pairs = needs.direct_inputs(
        &lifted,
        profile
            .frequent_calls()
            .filter(|(a, _)| !edited.contains_key(a)),
    );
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
    let ahead = optimizations.edit(
        &env,
        &needs,
        edited.into_keys(),
        &holding,
        &mut texts,
        &mut report,
    )?;
    let replacements = &mut holding.replacements;
    let beside = optimizations.beside(&report);
    let mut direct = pieces;
    for &a in env.entries.keys() {
        let own = env.shares(a) || needs.unusual(a) || env.reads_flags(a);
        if own && !env.addressed.contains(&a) {
            direct.insert(a);
        }
    }
    direct.retain(|a| !env.imports.contains_key(a));
    optimizations.copy(
        &env,
        &needs,
        &texts,
        ahead,
        replacements,
        (&direct, &beside),
    )?;
    // Rules are checked against each complete ordinary body. Only now add
    // profiled alternatives at surviving calls, identified by the return PC.
    for (text, f) in texts.iter_mut().zip(lifted.values()) {
        for (call, guard) in &f.promotions {
            if let Some(at) = text.find(call) {
                text.insert_str(at, guard);
            }
        }
    }
    let mut sample = profile.sample_once(&env.wraps);
    for replacement in replacements.iter_mut() {
        replacement.sample(&lifted, &mut sample, &needs, &texts);
    }

    let texts_and_code = texts.iter().map(String::as_str);
    texts_and_code
        .chain(replacements.iter().map(|r| r.code.as_str()))
        .collect::<Vec<_>>()
        .into_par_iter()
        .try_for_each(offsets)?;

    let groups = lifted.values().flat_map(|l| &l.groups);
    let forms: BTreeMap<String, _> = groups.map(|g| (g.form(), g)).collect();
    let proofs: Vec<_> = (forms.values().enumerate())
        .map(|(k, g)| g.proof(k))
        .collect();
    let part = |i: usize| proofs.iter().map(|p| p[i].as_str()).collect::<String>();
    out("chains.h", part(0).as_bytes())?;
    let head = "noncomputable section\nnamespace Lists\nopen Group Rt\n";
    let claims: String = proofs.iter().map(|p| format!("{} ∧ ", p[2])).collect();
    let lists = format!(
        "prelude\nimport Group\nimport Groups\n{head}{}def groups : Prop := {claims}True\nend Lists\n",
        part(1)
    );
    out("Lists.lean", lists.as_bytes())?;
    // in parts, which Lean checks side by side
    let mut whole = String::from("prelude\n");
    for (k, some) in proofs.chunks(32).enumerate() {
        let some: String = some.iter().map(|p| p[3].as_str()).collect();
        let text = format!("prelude\nimport Agree\nimport Lists\n{head}{some}end Lists\n");
        out(&format!("Ties{k}.lean"), text.as_bytes())?;
        writeln!(whole, "import Ties{k}")?;
    }
    let names: String = (0..proofs.len()).map(|k| format!("t{k}, ")).collect();
    write!(
        whole,
        "import Lists\n{head}theorem hold : groups := ⟨{names}trivial⟩\nend Lists\n"
    )?;
    out("Ties.lean", whole.as_bytes())?;

    crate::placement::emit(&env, out, profile_dir)?;
    out("branches.txt", &recorded(profile_dir, "branches")?)?;
    let mut stats = Stats {
        samples: profile.samples,
        base,
        rule_sources: optimizations.sources.clone(),
        input_pairs,
        optimizations: report,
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
        let text = format!(
            "#include \"rt.h\"\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{head}{file}#ifdef __cplusplus\n}}\n#endif\n"
        );
        // what the proofs of the edits compare the file with
        let [open, close] = INSERTED;
        let mut parts = text.split(open);
        let start = parts.next().unwrap_or_default();
        let rest: String = parts.filter_map(|p| Some(p.split_once(close)?.1)).collect();
        if !rest.is_empty() {
            let old = [start, &rest].concat();
            out(&format!("f{n:04}.c.old"), old.as_bytes())?;
        }
        out(&format!("f{n:04}.c"), text.replace(INSERTED, "").as_bytes())?;
        *n += 1;
        file.clear();
        decls.clear();
        anyhow::Ok(())
    };
    let sizes = lifted.keys().copied().zip(texts.iter().map(String::len));
    let specialized = match env.on.fixed_registers {
        true => profile.registers(sizes),
        false => BTreeSet::new(),
    };
    // Keep the original index order through store analysis.
    let inlines = if trace || order.is_empty() || !env.on.inlined_callees {
        BTreeMap::new()
    } else {
        let sampled = env.guards.iter().map(|(&site, &t)| (site, t));
        let counted = env
            .counted
            .iter()
            .flat_map(|(&site, targets)| targets.iter().map(move |&t| (site, t)));
        profile.inlines(
            lifted.keys().copied().zip(texts.iter().map(String::as_str)),
            sampled.chain(counted).filter_map(|(site, t)| {
                let (&a, _) = env.entries.range(..=site).next_back()?;
                Some((a, site, t))
            }),
            &specialized,
        )
    };
    stats.inlined_pairs = inlines.values().map(Vec::len).sum();
    let mut bodies: Vec<_> = lifted.iter().zip(&texts).collect();
    let together = env.on.hot_functions_together && !order.is_empty();
    if together {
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
                crate::sem::division::check(&env, &lifted[&b].divisions, callee.body)
                    .with_context(|| format!("in the copy of f_{b:x}"))?;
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
        crate::sem::division::check(&env, &l.divisions, &c)
            .with_context(|| format!("in f_{a:x}"))?;
        stats.divisions += l.divisions.len();
        stats.c_bytes += file.len() - start + c.len();
        extra += file.len() - start + c.len() - source.len();
        if together && order.contains_key(a) {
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
    for r in &holding.replacements {
        out(&format!("f_{}.c", r.rule), r.code.as_bytes())?;
    }
    out("rt.h", RT_H.as_bytes())?;
    out(
        "dispatch.c",
        format!(
            "#include \"rt.h\"\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{}{}\n#ifdef __cplusplus\n}}\n#endif\n",
            dispatch(&env, &direct, &wraps, (&syms, &switches), &order, &beside)?,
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
    stats.text = digest(format!("{written:?}").as_bytes());
    stats.sources = written;
    Ok(stats)
}

// The runtime's variables for what is left out and is neither a rule nor a pass
fn switches(optimizations: &Optimizations, runtime: &BTreeSet<String>) -> Result<Vec<String>> {
    let names = optimizations.off().iter();
    let names = names.filter(|name| !optimizations.has(name) && !is_pass(name));
    let switch = |name: &String| {
        let switch = format!("off_{name}");
        ensure!(runtime.contains(&switch), "nothing can leave out {name}");
        Ok(switch)
    };
    names.map(switch).collect()
}

pub(crate) fn accesses(c: &str) -> impl Iterator<Item = (usize, &str, Option<u64>)> {
    c.match_indices("MEM(").map(|(at, _)| {
        let mut depth = 0;
        let access = c[at..].split_inclusive(|x| {
            depth += i32::from(x == '(') - i32::from(x == ')');
            x == ')' && depth == 0
        });
        let access = access.into_iter().next().unwrap_or_default();
        let offset = access.trim_end_matches(')').rsplit_once(", ");
        (at, access, offset.and_then(|(_, k)| k.parse().ok()))
    })
}

// Every offset the Wasm instruction adds to a guest address is one that cannot wrap where the guest's sum does not.
fn offsets(c: &str) -> Result<()> {
    for (_, access, offset) in accesses(c) {
        ensure!(offset.is_some_and(offset::folds), "the offset of {access}");
    }
    Ok(())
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

/// Translates into a directory, dropping the files, and what was compiled from them, that only an earlier translation
/// had.
pub fn translate_into(
    p: &Program,
    dir: &Path,
    trace: bool,
    runtime: &BTreeSet<String>,
    profile: Option<&Path>,
    optimizations: &Optimizations,
) -> Result<Stats> {
    fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
    let mut out = |name: &str, bytes: &[u8]| write_if_changed(&dir.join(name), bytes);
    let stats = translate(p, &mut out, trace, runtime, profile, optimizations)?;
    write_if_changed(
        &dir.join("sources.json"),
        &serde_json::to_vec(&stats.sources)?,
    )?;
    write_if_changed(
        &dir.join("clock-runtime"),
        optimizations.clock_runtime().as_bytes(),
    )?;
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        let name = path
            .file_name()
            .and_then(|f| f.to_str())
            .unwrap_or_default();
        let source = name.strip_suffix(".o").unwrap_or(name);
        if name.starts_with('f')
            && (source.ends_with(".c") || source.ends_with(".c.old"))
            && !stats.sources.contains_key(source)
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
    direct: &BTreeSet<u64>,
    wraps: &BTreeMap<u64, Vec<String>>,
    (syms, switches): (&[(u64, &String)], &[String]),
    order: &BTreeMap<u64, usize>,
    beside: &BTreeSet<u64>,
) -> Result<String> {
    // A guard can replace lookup only for the public function itself.
    // Check sampled and counted targets against the actual dispatch domain.
    for t in env.guards.values().chain(env.counted.values().flatten()) {
        if !env.entries.contains_key(t) || env.imports.contains_key(t) || direct.contains(t) {
            bail!("indirect call guard would bypass dispatch at {t:#x}");
        }
    }
    let mut targets: Vec<(u64, String)> = env
        .entries
        .keys()
        .filter(|a| !direct.contains(a) && !wraps.contains_key(a))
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
        let direct = !env.on.shared_call_table_entries
            || env.imports.contains_key(a)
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
    for (a, all) in wraps {
        let mut inner = format!("f_{a:x}");
        writeln!(c, "void {inner}(Ctx *);").unwrap();
        for (n, w) in all.iter().enumerate().rev() {
            let name = match n {
                0 => format!("w_{a:x}"),
                _ => format!("w{}_{a:x}", n + 1),
            };
            writeln!(c, "void {w}(Ctx *, Fn *);").unwrap();
            writeln!(c, "void {name}(Ctx *c) {{ {w}(c, {inner}); }}").unwrap();
            inner = name;
        }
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
    // Before any other constructor
    if !switches.is_empty() {
        for (i, s) in switches.iter().enumerate() {
            writeln!(c, "extern u32 off_{i} __asm__(\"{s}\");").unwrap();
        }
        c.push_str("__attribute__((constructor(101))) static void off(void) {");
        for i in 0..switches.len() {
            write!(c, " off_{i} = 1;").unwrap();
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
    c.push_str(
        "};\nu32 border_on, border_done, border_pages[2][BORDER_PAGES];\nu64 border_list, border_next;\n\
         __attribute__((weak)) void border_crossed(void) {}\n\
         __attribute__((weak)) int border_written(u64 a, u32 n) { return 0; }\n\
         __attribute__((weak)) void border_store(u64 a, u32 n, v128 v) {}\n\
         __attribute__((weak)) int border_freed(u64 a) { return 0; }\n",
    );
    let mut crossed = "";
    if !beside.is_empty() {
        crossed = "if (__builtin_expect(border_on, 0) && !(near[h >> 3] >> (h & 7) & 1)) border_crossed(); ";
        let near = |s: &Option<(u32, _, _)>| {
            s.is_some_and(|(a, _, _)| beside.contains(&(u64::from(a) - LOAD_BASE)))
        };
        let near = slots.chunks(8).map(|some| {
            let bits = some.iter().enumerate().map(|(i, s)| u8::from(near(s)) << i);
            bits.sum::<u8>().to_string()
        });
        let near = near.collect::<Vec<_>>().join(",");
        writeln!(c, "static const u8 near[] = {{{near}}};").unwrap();
    }
    write!(
        c,
        "u64 guest_find(u64 a) {{
  if (a >> 32) return a >> 32 == 0xffffffffu && (u32)a ? a : 0;
  const u32 address = (u32)a;
  u32 mixed = {};
  for (u32 h = {};;) {{
    u32 value = guest_targets[h].address;
    if (!value) return 0;
    if (value == address) {{ {crossed}return (u64)h + 1; }}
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
        table::tag!().replace("shift", &shift.to_string()),
        table::slot!().replace("mask", &mask.to_string())
    )
    .unwrap();
    tested(&c, shift, mask, &targets)?;
    Ok(c)
}

// Reads the emitted table back. It lists the targets and has a free row, and the search for each address it lists stops
// at that address's row. So the search for any other address stops at a free one (proof/table).
fn tested(c: &str, shift: u32, mask: u32, targets: &[(u64, String)]) -> Result<()> {
    let mut rows = vec![0; mask as usize + 1];
    let mut list = BTreeMap::new();
    let mut groups: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut group = "";
    for line in c.lines() {
        let words = line.split(|x: char| !x.is_ascii_alphanumeric() && !"_$".contains(x));
        match words.filter(|w| !w.is_empty()).collect::<Vec<_>>()[..] {
            ["static", "void", name, "Ticket", "t"] => group = name,
            ["case", slot, "TAIL", name] => {
                let cases = groups.entry(group).or_default();
                ensure!(slot.parse() == Ok(cases.len()), "{group}: {line}");
                cases.push(name);
            }
            [row, address, slot, name] if line.starts_with('[') => {
                let address = u32::from_str_radix(address.trim_start_matches("0x"), 16)?;
                let slot: usize = slot.parse()?;
                rows[row.parse::<usize>()?] = address;
                let name = groups
                    .get(name)
                    .map_or(Some(&name), |cases| cases.get(slot));
                list.insert(address, *name.with_context(|| line.to_owned())?);
            }
            _ => {}
        }
    }
    let find = |address| {
        let mut h = table::tag(table::hash(address), shift);
        while ![0, address].contains(&rows[h as usize]) {
            h = table::slot(h + 1, mask);
        }
        h as usize
    };
    ensure!(rows.contains(&0), "no free row in the dispatch table");
    for (row, &address) in rows.iter().enumerate() {
        ensure!(
            address == 0 || find(address) == row,
            "dispatch of {address:#x}"
        );
    }
    let wanted = targets
        .iter()
        .map(|(a, name)| ((a + LOAD_BASE) as u32, name.as_str()));
    ensure!(
        wanted.collect::<BTreeMap<_, _>>() == list,
        "dispatch of another function"
    );
    Ok(())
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
    // the load of an entry and the register that indexes it
    pub at: u64,
    pub index: u16,
    anchor: u64,
    pub base: u64,
    size: u8,
    signed: bool,
    shift: u8,
    pub bound: Option<u64>,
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
    Some(base.map(|base| {
        Table {
            at: load.at,
            index: load.index,
            anchor,
            base,
            size: load.size,
            signed: load.signed,
            shift,
            bound: cfg
                .bound(load.at, load.index)
                .or_else(|| cfg.bits(load.at, load.index, 16)?.checked_add(1)),
        }
    }))
}

// Without a bound the table runs to the first entry that is no code of the function. Tables never overlap, so
// one also ends where another starts, in this function or any other.
pub(crate) fn targets(
    env: &Env,
    table: &Table,
    starts: &BTreeSet<u64>,
    lo: u64,
    hi: u64,
) -> Option<Vec<u64>> {
    let size = table.size as u64;
    let next = [starts, &env.tables].map(|s| s.range(table.base + 1..).next());
    let next = next.into_iter().flatten().min();
    let room = next.map_or(65536, |&next| (next - table.base) / size);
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

    // The bits x<r> may have set before `at`, followed back `depth` steps through straight-line code.
    fn bits(&self, at: u64, r: u16, depth: usize) -> Option<u64> {
        use Opcode::*;
        use Operand::*;
        if r == 31 {
            return Some(0);
        }
        let mut a = at;
        let i = loop {
            match self.preds.get(&a).map(Vec::as_slice) {
                Some(&[p]) if p == a - 4 && !self.labels.contains(&a) => a = p,
                _ => return None,
            }
            let i = self.insts.get(&a)?.as_ref()?;
            if crate::sem::defs(self.env, a, i) >> r & 1 != 0 {
                break i;
            }
        };
        let of = |o: &Operand| match *o {
            Register(_, n) | RegShift(ShiftStyle::LSL, 0, _, n) => {
                self.bits(a, n, depth.checked_sub(1)?)
            }
            _ => None,
        };
        let [_, x, y, _] = &i.operands;
        match (i.opcode, x) {
            (MOVZ, _) => crate::sem::imm(x),
            (ORR, _) => Some(of(x)? | of(y)?),
            (CSEL, _) => Some(of(x)? | of(y)?),
            // adding 1 to a number without bit 0 sets that bit alone
            (CSINC, _) => Some(of(x)? | of(y).filter(|m| m & 1 == 0)? | 1),
            _ => None,
        }
    }

    // Where the low half of a value was before the instruction at a, if it is in `held` afterwards
    fn before(&self, a: u64, i: &Instruction, held: Held) -> Option<Held> {
        use Opcode::*;
        use Operand::*;
        let defs = crate::sem::defs(self.env, a, i);
        match (held, i.opcode, &i.operands) {
            (Held::Reg(n, _), ..) if defs >> n & 1 == 0 => Some(held),
            (
                Held::Reg(_, mask),
                ORR,
                [
                    _,
                    Register(_, 31),
                    RegShift(ShiftStyle::LSL, 0, _, n @ 0..31),
                    _,
                ],
            ) => Some(Held::Reg(*n, mask)),
            (Held::Reg(_, u64::MAX), AND, [_, Register(_, n @ 0..31), m, _]) => {
                Some(Held::Reg(*n, crate::sem::imm(m)?))
            }
            (
                Held::Reg(_, u64::MAX),
                LDR | LDUR,
                [_, RegPreIndex(n @ (29 | 31), off, false), ..],
            ) => Some(Held::Slot(*n, *off)),
            (Held::Reg(..), ..) => None,
            (Held::Slot(n, _), ..) if defs >> n & 1 != 0 => None,
            (
                Held::Slot(n, off),
                STR | STUR,
                [Register(_, r @ 0..31), RegPreIndex(m, to, false), ..],
            ) if (n, off) == (*m, *to) => Some(Held::Reg(*r, u64::MAX)),
            (Held::Slot(..), op, _) => {
                let other = format!("{op:?}").starts_with("ST") || matches!(flow(a, i), Flow::Call);
                (!other).then_some(held)
            }
        }
    }

    // the instruction before a, if a is reached from there alone
    fn above(&self, a: u64) -> Option<(u64, &Instruction)> {
        let p = a
            .checked_sub(4)
            .filter(|p| self.preds.get(&a) == Some(&vec![*p]))?;
        Some((p, self.insts.get(&p)?.as_ref()?))
    }

    // the number that the flags at the branch a compare the value in `held` with
    fn compared(&self, mut a: u64, mut held: Held) -> Option<u64> {
        let (mut other, k) = loop {
            let (p, i) = self.above(a)?;
            (a, held) = (p, self.before(p, i, held)?);
            match (i.opcode, &i.operands) {
                (
                    Opcode::SUBS,
                    [
                        _,
                        Operand::Register(_, n) | Operand::RegisterOrSP(_, n),
                        Operand::Immediate(k),
                        _,
                    ],
                ) => break (Held::Reg(*n, u64::MAX), u64::from(*k)),
                _ if crate::sem::keeps_flags(self.env, p, i) => {}
                _ => return None,
            }
        };
        for _ in 0..16 {
            if held == other {
                return Some(k);
            }
            let (p, i) = self.above(a)?;
            (held, other) = (self.before(p, i, held)?, self.before(p, i, other)?);
            a = p;
        }
        None
    }

    // the largest bound on x<index> at `at` that every path checks with `cmp` and an unsigned branch around it
    fn bound(&self, at: u64, index: u16) -> Option<u64> {
        let (mut max, mut seen) = (0, BTreeSet::new());
        let mut work = vec![(at, Held::Reg(index, u64::MAX))];
        while let Some((b, held)) = work.pop() {
            if self.env.entries.contains_key(&b) || self.env.p.landing_pads.contains(&b) {
                return None;
            }
            for &p in self.preds.get(&b).unwrap_or(&self.open) {
                if !seen.insert((p, b, held)) {
                    continue;
                }
                let i = self.insts.get(&p)?.as_ref()?;
                let taken = matches!(flow(p, i), Flow::Branch(t) if t == b);
                let k = match i.opcode {
                    Opcode::Bcc(2 | 3 | 8 | 9) => self.compared(p, held),
                    _ => None,
                };
                match (i.opcode, taken, k) {
                    (Opcode::Bcc(8), false, Some(k)) | (Opcode::Bcc(9), true, Some(k)) => {
                        max = max.max(k + 1);
                    }
                    (Opcode::Bcc(2), false, Some(k)) | (Opcode::Bcc(3), true, Some(k)) => {
                        max = max.max(k);
                    }
                    _ => work.push((p, self.before(p, i, held)?)),
                }
            }
        }
        (max > 0).then_some(max)
    }
}

// Where the low half of a value is: in a register, or a mask of what is there, or in a frame slot at x29 or sp plus offset
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Held {
    Reg(u16, u64),
    Slot(u16, i32),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn folded_offsets() {
        assert!(
            offsets(
                "{u64 a_ = x1 + 8; x0 = MEM(U64, a_, 0); x2 = MEM(U32, x3 + (x4 << 2), 32760);}"
            )
            .is_ok()
        );
        assert!(offsets("MEM(U64, x0, 0x1000001);").is_err());
        assert!(offsets("MEM(U64, x0, 16777217);").is_err());
        assert!(offsets("MEM(U64, x0, x1);").is_err());
    }

    #[test]
    fn dispatch_table() {
        let targets: Vec<_> = (0..6).map(|k| (k * 4, format!("f_{:x}", k * 4))).collect();
        let (shift, mask) = (28, 15);
        let mut rows = [None; 16];
        let mut c = String::from("static void group_0(Ticket *t) {\n");
        for (k, (a, name)) in targets.iter().enumerate() {
            let address = (a + LOAD_BASE) as u32;
            let mut h = table::tag(table::hash(address), shift);
            while rows[h as usize].is_some() {
                h = table::slot(h + 1, mask);
            }
            rows[h as usize] = Some((address, k));
            writeln!(c, "  case {k}: TAIL({name});").unwrap();
        }
        for (row, r) in rows.iter().enumerate() {
            if let Some((address, k)) = r {
                writeln!(c, "[{row}] = {{{address:#x}, {k}, group_0}},").unwrap();
            }
        }
        let test = |c: &str| tested(c, shift, mask, &targets).is_ok();
        assert!(test(&c));
        assert!(!test(&c.replacen("TAIL(f_4)", "TAIL(f_8)", 1)));
        assert!(!test(&c.replacen("{0x1000004", "{0x1000044", 1)));
        // each row in a place its search does not come to first
        let free = rows.iter().position(Option::is_none).unwrap();
        for row in rows
            .iter()
            .enumerate()
            .filter_map(|(row, r)| r.map(|_| row))
        {
            assert!(!test(&c.replacen(
                &format!("[{row}] ="),
                &format!("[{free}] ="),
                1
            )));
        }
    }
}
