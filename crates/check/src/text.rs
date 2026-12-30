// Reads one emitted C function back into rows. Nothing here comes from the translator's own analysis: the text says
// which registers each statement names, assigns, loads and stores and where it goes, and the executable says what the
// instruction at that address does. Any text it does not recognize fails the function.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, btree_map::Entry},
    ops::Range,
};

use anyhow::{Context, Result, bail, ensure};

use yaxpeax_arm::armv8::a64::{Instruction, Opcode, Operand, SIMDSizeCode, SizeCode};

use crate::arm::{self, FORMS, Facts, Flow, MONITOR, NZCV, SP, vector};
use crate::proof::rows::{self, BANK, FRAME, Row};
use crate::region::{self, Path};
use crate::table::{self, Switch};
use recomp::Insert;

pub const BASE: u64 = 0x100_0000;
// the kind of a row that stands for missing code
pub const END: u64 = 6;
// a transfer not yet known; the finished table has 0 there
const NONE: u64 = u64::MAX;
// the registers themselves, without other forms of them
pub const REGISTERS: u128 = NZCV - 1;

pub fn halved(m: u128) -> u128 {
    m | (m & 0xff) << rows::HALVES.trailing_zeros()
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Token<'a> {
    Id(&'a str),
    Num(&'a str),
    Punct(u8),
}

pub(crate) use Token::{Id, Num, Punct};

fn tokens(s: &str) -> Vec<Token<'_>> {
    let (b, mut out, mut i) = (s.as_bytes(), Vec::new(), 0);
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    while i < b.len() {
        let start = i;
        match b[i] {
            c if c.is_ascii_whitespace() => i += 1,
            // a comment or a pragma
            b'/' | b'#' if b[i] == b'#' || b.get(i + 1) == Some(&b'/') => {
                i += s[i..].find('\n').unwrap_or(s.len() - i);
            }
            c if c.is_ascii_digit() => {
                while i < b.len()
                    && (word(b[i])
                        || b[i] == b'.'
                        || matches!(b[i], b'+' | b'-')
                            && matches!(b[i - 1], b'e' | b'p' | b'E')
                            && (!s[start..i].starts_with("0x") || b[i - 1] == b'p'))
                {
                    i += 1;
                }
                out.push(Num(&s[start..i]));
            }
            c if word(c) => {
                while i < b.len() && word(b[i]) {
                    i += 1;
                }
                out.push(Id(&s[start..i]));
            }
            c => {
                out.push(Punct(c));
                i += 1;
            }
        }
    }
    out
}

fn number(t: Option<&Token>) -> Result<u64> {
    let Some(Num(s)) = t else {
        bail!("expected a number, found {t:?}")
    };
    let s = s.trim_end_matches(['u', 'l']);
    Ok(match s.strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16)?,
        None => s.parse()?,
    })
}

pub(crate) fn hex(name: &str, prefix: &str) -> Option<u64> {
    u64::from_str_radix(name.strip_prefix(prefix)?, 16).ok()
}

// whether two characters are one operator, a comparison, a shift or &&
pub(crate) fn operator(a: Token, b: Token) -> bool {
    match (a, b) {
        (Punct(b'=' | b'!' | b'<' | b'>'), Punct(b'=')) => true,
        (Punct(b'<' | b'>' | b'&'), b) => a == b,
        _ => false,
    }
}

// Whether the `&` at k takes an address: it stands behind no value, or behind a cast.
pub(crate) fn address(t: &[Token], k: usize) -> bool {
    let before = |n: usize| k.checked_sub(n).map(|j| t[j]);
    match (before(2), before(1)) {
        (_, Some(Id(_) | Num(_) | Punct(b']'))) => false,
        (Some(Id(ty)), Some(Punct(b')'))) => TYPES.contains(&ty),
        (Some(Num(_) | Punct(b')' | b']')), Some(Punct(b')'))) => false,
        _ => true,
    }
}

// The register a C local stands for: a general register or sp, or both halves of a vector register.
pub(crate) fn register(name: &str) -> Option<u128> {
    if name == "sp" {
        return Some(1 << 31);
    }
    let n = |p| name.strip_prefix(p)?.parse::<u16>().ok();
    match (n('x'), n('v')) {
        (Some(n @ 0..31), _) => Some(1 << n),
        (_, Some(n @ 0..32)) => Some(vector(n)),
        _ => None,
    }
}

// the Ctx slot an expression is
pub(crate) fn slot_of(t: &[Token]) -> Option<u128> {
    let [Id("c"), Punct(b'-'), Punct(b'>'), rest @ ..] = t else {
        return None;
    };
    match rest {
        [Id("sp")] => Some(1 << 31),
        [Id("nzcv")] => Some(NZCV),
        [Id("x"), Punct(b'['), Num(n), Punct(b']')] => {
            Some(1 << n.parse::<u32>().ok().filter(|n| *n < 31)?)
        }
        [Id("v"), Punct(b'['), Num(n), Punct(b']')] => {
            Some(vector(n.parse().ok().filter(|n| *n < 32)?))
        }
        _ => None,
    }
}

// the vector register or slot a low half is taken of
fn low<'t, 'a>(t: &'t [Token<'a>]) -> &'t [Token<'a>] {
    match t {
        [
            Punct(b'('),
            Punct(b'('),
            Id("f64x2"),
            Punct(b')'),
            inner @ ..,
            Punct(b')'),
            Punct(b'['),
            Num("0"),
            Punct(b']'),
        ] => inner,
        _ => t,
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Target {
    // an emitted function by its C name
    Body(String),
    // a runtime function
    Outside(String),
    Pointer,
}

pub struct Function {
    pub name: String,
    // the typed arguments of a leaf, as its C declaration lists them
    pub args: u128,
    pub signature: String,
    pub typed: bool,
    pub returns: bool,
    pub rows: Vec<Row>,
    // the address of the instruction a row starts, or one more for the other rows of its statement
    pub at: Vec<u64>,
    // callee of row k, with the signature its extern declaration gives
    pub calls: Vec<(usize, Target, String)>,
    // functions tried before a call through a pointer looks its target up
    pub guards: Vec<String>,
    pub instructions: usize,
    // where the C stops though the Arm code goes on: at instructions unknown to the translator, and after a call that ends
    // its function
    pub traps: Vec<u64>,
    // whether a return skips the epilogue
    pub early: bool,
    // how many jump tables it has, and how many of them it goes through by index
    pub tables: usize,
    pub indexed: usize,
    // hand-written blocks by address, and registers that the Arm code there could change in a way they do not stand for
    pub left: Vec<(u64, u128)>,
    // the edits found, by their number
    pub inserts: Vec<usize>,
    // by address, the registers a save or restore leaves out
    pub elided: BTreeMap<u64, u128>,
}

// What the checker needs from the executable.
pub trait Binary: Sync {
    fn word(&self, a: u64) -> Option<u32>;
    fn pad(&self, call: u64) -> Option<u64>;
    fn is_pad(&self, a: u64) -> bool;
    // whether this C name is what stands for the function at `a`
    fn names(&self, target: &Target, a: u64) -> bool;
    fn setjmp(&self, a: u64) -> bool;
    // whether a function of the executable ends at `a`
    fn ends(&self, a: u64) -> bool;
    // the edits of the rules, by the rule files
    fn inserts(&self) -> &[Insert];
    // bytes that nothing writes
    fn constant(&self, a: u64, len: u64) -> Option<&[u8]>;
}

// whether a register's local has a type that holds it
fn holds(ty: &str, register: u128) -> bool {
    match register < 1 << 32 {
        true => ty == "u64",
        false => ty == "v128" || ty == "f64",
    }
}

fn args(params: &str) -> Result<(u128, Vec<u128>)> {
    let mut list = Vec::new();
    for p in params.split(',').skip(1) {
        let (ty, name) = p.trim().split_once(' ').context("parameter")?;
        let r = register(name).with_context(|| format!("parameter {name}"))?;
        ensure!(holds(ty, r), "parameter {p}");
        list.push(if ty == "f64" {
            r & 0xffff_ffff_ffff_ffff
        } else {
            r
        });
    }
    Ok((list.iter().fold(0, |m, r| m | r), list))
}

#[derive(Clone, PartialEq, Debug)]
enum Exit {
    To(u64),
    Function(Target),
    Pointer,
    Return,
    Trap,
}

pub(crate) struct Reader<'a, B> {
    bin: &'a B,
    pub t: Vec<Token<'a>>,
    i: usize,
    rows: Vec<Row>,
    ats: Vec<u64>,
    calls: Vec<(usize, Target, String)>,
    guards: Vec<String>,
    // rows whose next (false) or other (true) is the first row of the line at an address
    gotos: Vec<(usize, bool, u64)>,
    // the first row of each line a hand-written block names, and where such a block ended on the current line
    names: BTreeMap<&'a str, usize>,
    // whether the line opens a block and nothing else
    lined: bool,
    block: usize,
    // rows that leave such a block for the first row of a named line
    ahead: Vec<(usize, &'a str)>,
    // the rows where one ends that stands for some Arm code: the branch before it, where that code starts, where it goes,
    // and whether it loops
    blocks: Vec<(usize, Option<u64>, u64, region::Exit<'a>, bool)>,
    // the registers that code could change where the block says nothing of them
    left: Vec<(u64, u128)>,
    resumes: Vec<(usize, u64)>,
    lines: BTreeMap<u64, usize>,
    // calls that a landing pad covers, or that come back to where setjmp returned
    guarded: Vec<(usize, Option<u64>)>,
    // the return address of each setjmp call and the bit for the stack pointer saved there
    saved: BTreeMap<u64, u128>,
    // the registers of BANK that `RA` reloads
    again: u128,
    copies: u128,
    early: bool,
    tables: usize,
    // the switches over an index, and the ways they take
    switches: Vec<Switch>,
    ways: Vec<Exit>,
    // whether the C function returns x0
    returns: bool,
    exits: Vec<Exit>,
    forms: BTreeMap<String, u128>,
    // the register an alternative form belongs to, in which rows
    base: Vec<(u128, u128, Range<usize>)>,
    // scalar registers whose value is somewhere right only up to the bits of a NaN of 32 or 64 bits: that value is a form
    // of the register, which comparisons and conversions read and a float instruction without a guard sets
    rough: Vec<(Scalar, u128)>,
    widened: Vec<usize>,
    spare: Vec<u128>,
    // the registers with a local, and the high halves of those that hold a low half
    declared: u128,
    scalar: u128,
    temps: Vec<&'a str>,
    facts: Facts,
    form: Option<&'static str>,
    // whether the statement is several instructions, and what it has assigned so far
    group: bool,
    done: u128,
    stage: u8,
    at: u64,
    // the instruction of the line before, whether the line has a label, and whether an edit stands before its instruction
    // without one
    behind: Option<u64>,
    label: bool,
    bare: bool,
    inserts: Vec<usize>,
    live: bool,
}

pub(crate) const TYPES: [&str; 32] = [
    "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "f32", "f64", "int", "v128",
    "volatile", "u8x16", "i8x16", "u16x8", "i16x8", "u32x4", "i32x4", "u64x2", "i64x2", "f32x4",
    "f64x2", "u8x8", "i8x8", "u16x4", "i16x4", "u32x2", "i32x2", "f32x2", "u64x1",
];
const COMPARES: [&str; 8] = [
    "csub32", "csub64", "cadd32", "cadd64", "cand32", "cand64", "cfcmp32", "cfcmp64",
];
// the other names of rt.h an expression may use
const HELPERS: [&str; 122] = [
    "PRIMARY_CACHE",
    "border_list",
    "border_next",
    "border_done",
    "vfloor",
    "vceil",
    "vtrunc",
    "vrint",
    "vfcvt",
    "raw_fadd32",
    "raw_fadd64",
    "raw_fsub32",
    "raw_fsub64",
    "raw_fmul32",
    "raw_fmul64",
    "raw_fdiv32",
    "raw_fdiv64",
    "fcvt32",
    "fcvt64",
    "vfcvt32",
    "vfcvt64",
    "round32",
    "round64",
    "fused32",
    "fused64",
    "solid32",
    "solid64",
    "U8",
    "U16",
    "U32",
    "U64",
    "I8",
    "I16",
    "I32",
    "F64",
    "V128",
    "MEM",
    "BORDER_MEM",
    "AT",
    "M",
    "TRUNC",
    "FV",
    "add32",
    "add64",
    "nz32",
    "nz64",
    "cc",
    "fcmp32",
    "fcmp64",
    "fadd32",
    "fadd64",
    "fsub32",
    "fsub64",
    "fmul32",
    "fmul64",
    "fdiv32",
    "fdiv64",
    "fsqrt32",
    "fsqrt64",
    "fma32",
    "fma64",
    "fmaxnm32",
    "fmaxnm64",
    "fminnm32",
    "fminnm64",
    "fmax32",
    "fmax64",
    "fmin32",
    "fmin64",
    "rnda32",
    "rnda64",
    "udiv32",
    "udiv64",
    "sdiv32",
    "sdiv64",
    "mulhu",
    "mulhs",
    "clz32",
    "clz64",
    "rev16",
    "crc32",
    "vfadd",
    "vfsub",
    "vfmul",
    "vfdiv",
    "vfsqrt",
    "vfmaxnm",
    "vfminnm",
    "vfmax",
    "vfmin",
    "vfma",
    "vrnda",
    "vshl",
    "vclz",
    "sqdmulh",
    "tbl",
    "ldn",
    "stn",
    "stx8",
    "stx16",
    "stx32",
    "stx64",
    "ldxp",
    "stxp",
    "cntvct",
    "pmull8",
    "pmull64",
    "aese",
    "aesd",
    "aesmc",
    "aesimc",
    "s",
    "u",
    "sizeof",
    "eor3",
    "bcax",
    "xar",
    "rax1",
    "sha1c",
    "sha1p",
    "sha1m",
    "sha1h",
];

// how the names of those without effects on registers start
const BUILTINS: [&str; 23] = [
    "__ATOMIC_",
    "__atomic_",
    "__builtin_bit",
    "__builtin_bswap",
    "__builtin_ceil",
    "__builtin_convertvector",
    "__builtin_elementwise_",
    "__builtin_expect",
    "__builtin_fabs",
    "__builtin_floor",
    "__builtin_reduce_",
    "__builtin_rint",
    "__builtin_rotateright",
    "__builtin_shufflevector",
    "__builtin_trunc",
    "__builtin_wasm_any_true",
    "__builtin_wasm_dot_s",
    "__builtin_wasm_memory_size",
    "__builtin_wasm_narrow_s",
    "__builtin_wasm_trunc_saturate",
    "sha1su",
    "sha256",
    "sha512",
];

// Whether a function of the emitted text changes memory.
fn stores(name: &str) -> bool {
    let reads = ["__atomic_load_n", "__atomic_thread_fence"];
    name.starts_with("st") || name.starts_with("__atomic_") && !reads.contains(&name)
}

// Whether a line stores: `MEM(..) = ..`, or a call that does.
fn writes_memory(t: &[Token]) -> bool {
    t.iter().enumerate().any(|(k, n)| match *n {
        Id("MEM") => {
            let mut depth = 0;
            let end = t[k + 1..].iter().position(|t| {
                depth += i32::from(*t == Punct(b'(')) - i32::from(*t == Punct(b')'));
                depth == 0
            });
            end.is_some_and(|n| {
                t.get(k + n + 2) == Some(&Punct(b'=')) && t.get(k + n + 3) != Some(&Punct(b'='))
            })
        }
        Id(n) => stores(n),
        _ => false,
    })
}

impl<'a, B: Binary> Reader<'a, B> {
    // Whether the test of an emitted conditional branch is the instruction's own (true) or its opposite.
    fn taken(&self, test: Range<usize>) -> Result<bool> {
        let text: String = self.t[test]
            .iter()
            .map(|t| match *t {
                Id(s) | Num(s) => s.to_owned(),
                Punct(c) => char::from(c).to_string(),
            })
            .collect();
        let w = self.bin.word(self.at).context("no instruction")?;
        let wide = |bit: u32| {
            if bit != 0 {
                format!("x{}", w & 31)
            } else {
                format!("(u32)x{}", w & 31)
            }
        };
        let own = match w >> 25 & 0x3f {
            0b01_1010 => wide(w >> 31),
            0b01_1011 => {
                let bit = w >> 26 & 32 | w >> 19 & 31;
                format!("({}>>{bit}&1)", wide(bit >> 5))
            }
            _ => {
                // the last argument is the condition's number, which differs from its opposite's in one bit
                let (f, k) = text
                    .strip_suffix(')')
                    .and_then(|t| t.rsplit_once(','))
                    .context("a test")?;
                ensure!(
                    w >> 24 == 0x54
                        && (f.starts_with("CC_IF(")
                            || f.starts_with("cc(")
                            || COMPARES.iter().any(|c| f.starts_with(c))),
                    "a test {text}"
                );
                let k: u32 = k.parse()?;
                ensure!(
                    k == w & 15 || k < 14 && k == w & 15 ^ 1,
                    "tests condition {k}"
                );
                return Ok(k == w & 15);
            }
        };
        let set = match text.strip_prefix('!') {
            Some(t) if t == own => false,
            None if text == own => true,
            _ => bail!("tests {text}, not {own}"),
        };
        // bit 24 tells cbnz and tbnz from cbz and tbz
        Ok(set == (w >> 24 & 1 != 0))
    }

    fn row(&mut self) -> &mut Row {
        self.rows.last_mut().expect("a row")
    }

    fn push(&mut self) -> usize {
        self.rows.push(Row {
            next: NONE,
            other: NONE,
            reads: self.facts.reads | self.facts.writes,
            ..blank(rows::FLOW)
        });
        self.ats.push(self.at | 1);
        self.stage = 0;
        self.live = true;
        self.rows.len() - 1
    }

    // No code follows row k, which is right only after a call that does not return: `check` rejects the row added here,
    // unless `prune` finds that nothing reaches it.
    fn ends(&mut self, k: usize) -> Result<()> {
        // but for rows that do nothing
        let idle = |r: &&Row| r.kind == rows::FLOW && r.names | r.sets | r.load | r.store == 0;
        let last = self.rows[..=k].iter().rev().find(|r| !idle(r));
        ensure!(
            last.is_some_and(|r| r.kind == rows::CALL),
            "falls out of its code"
        );
        let end = self.push();
        self.rows[end].kind = END;
        (self.rows[k].next, self.rows[k].other) = (end as u64, end as u64);
        Ok(())
    }

    // ends the current row by falling into a new one
    fn split(&mut self) {
        let k = self.rows.len() as u64;
        (self.row().next, self.row().other) = (k, k);
        self.push();
    }

    fn form(&mut self, tag: String, of: u128) -> Result<u128> {
        if let Some(&m) = self.forms.get(&tag) {
            return Ok(m);
        }
        let used = self.base.iter().fold(0, |m, b| m | b.0);
        let quotient = tag.starts_with("num_");
        let spare = if quotient { self.spare.pop() } else { None };
        let m = spare.unwrap_or(1 << (FORMS + used.count_ones()));
        ensure!(
            m & (FRAME | rows::HALVES) == 0,
            "too many flag and quotient forms"
        );
        let from = if quotient { self.rows.len() - 1 } else { 0 };
        self.forms.insert(tag, m);
        self.base.push((m, of, from..usize::MAX));
        Ok(m)
    }

    // Lets another form use the bit of a quotient whose last use this was.
    fn release(&mut self, tag: &str) {
        if let Some(m) = self.forms.remove(tag) {
            let rows = self.rows.len();
            if let Some(b) = self.base.iter_mut().rfind(|b| b.0 == m) {
                b.2.end = rows;
            }
            self.spare.push(m);
        }
    }

    // The forms of the registers m that hold up to the bits of a NaN.
    fn roughly(&self, m: u128) -> u128 {
        let of = self.rough.iter().filter(|r| m & arm::low(r.0.0) != 0);
        of.fold(0, |m, r| m | r.1)
    }

    // After registers m are loaded or a call has left them alone: a step of its own that finds their values right and leaves
    // them right up to a NaN. `function` fills it in.
    fn widen(&mut self, m: u128) {
        let forms = self.roughly(m);
        if forms != 0 {
            self.split();
            let row = self.row();
            (row.reads, row.writes) = (0, forms);
            self.widened.push(self.rows.len() - 1);
            self.split();
        }
    }

    // Has the rows of a line read and set the form of the scalars given.
    fn loosen(&mut self, first: usize, reads: &[Scalar], sets: &[Scalar]) {
        for row in &mut self.rows[first..] {
            for (s, form) in &self.rough {
                let low = arm::low(s.0);
                if reads.contains(s) && row.names & low != 0 {
                    row.names = row.names & !low | form;
                }
                if sets.contains(s) && row.sets & low != 0 {
                    row.sets = row.sets & !low | form;
                }
            }
        }
    }

    fn read(&mut self, m: u128) -> Result<()> {
        // an instruction reads its inputs before it writes
        ensure!(
            self.group || m & self.done & REGISTERS == 0,
            "reads what it has written: {m:#x}"
        );
        if self.stage == 2 {
            self.split();
        }
        self.stage = 1;
        // the statement naming a vector register reads the half its instruction reads
        let low = m & 0xffff_ffff_ffff_ffff;
        let high = m & !low & (0xffff_ffff << 64);
        let m = if high != 0 {
            low | high & self.facts.reads
        } else {
            m
        };
        let m = m & !self.done;
        self.row().names |= m;
        Ok(())
    }

    fn write(&mut self, m: u128) -> Result<()> {
        ensure!(
            self.group || m & self.done & REGISTERS == 0,
            "assigns twice: {m:#x}"
        );
        if self.stage == 2 {
            self.split();
        }
        self.stage = 1;
        // an f64 local has no place for a high half
        self.row().sets |= m & !(self.scalar & self.facts.high);
        self.done |= m;
        Ok(())
    }

    fn store(&mut self, m: u128) {
        self.stage = 2;
        self.row().store |= m;
    }

    fn load(&mut self, m: u128) {
        if self.stage != 0 {
            self.split();
        }
        self.row().load |= m;
        self.widen(m);
    }

    // Whether an expression may use a name that is no register: a declared local, a type, a builtin or what rt.h defines.
    pub(crate) fn known(&self, n: &str) -> bool {
        self.temps.contains(&n)
            || TYPES.contains(&n)
            || HELPERS.contains(&n)
            || BUILTINS.iter().any(|p| n.starts_with(p))
            || matches!(n, "void" | "pages_" | "__UINTPTR_TYPE__")
    }

    // Whether the statement's instruction is of a kind.
    fn is(&self, kind: fn(&Instruction) -> bool) -> bool {
        let i = self.bin.word(self.at).and_then(arm::decode);
        i.is_some_and(|i| kind(&i))
    }

    // Whether control goes to a.
    fn goes(&self, e: &Exit, a: u64) -> bool {
        match e {
            Exit::To(t) => *t == a,
            Exit::Function(t) => self.bin.names(t, a),
            _ => false,
        }
    }

    fn peek(&self) -> Option<Token<'a>> {
        self.t.get(self.i).copied()
    }

    fn eat(&mut self, c: u8) -> bool {
        let yes = self.peek() == Some(Punct(c));
        self.i += usize::from(yes);
        yes
    }

    fn need(&mut self, c: u8) -> Result<()> {
        ensure!(
            self.eat(c),
            "expected {:?}, found {:?}",
            c as char,
            self.peek()
        );
        Ok(())
    }

    fn id(&mut self) -> Result<&'a str> {
        let Some(Id(s)) = self.peek() else {
            bail!("expected a name, found {:?}", self.peek())
        };
        self.i += 1;
        Ok(s)
    }

    // the tokens up to the closing bracket of the one just opened
    fn group(&mut self) -> Result<std::ops::Range<usize>> {
        let (start, mut depth) = (self.i, 1);
        while let Some(t) = self.peek() {
            self.i += 1;
            match t {
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return Ok(start..self.i - 1);
            }
        }
        bail!("unbalanced brackets")
    }

    fn until(&mut self, end: u8) -> Result<std::ops::Range<usize>> {
        let (start, mut depth) = (self.i, 0);
        while let Some(t) = self.peek() {
            if t == Punct(end) && depth == 0 {
                self.i += 1;
                return Ok(start..self.i - 1);
            }
            self.i += 1;
            match t {
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                _ => {}
            }
        }
        bail!("no {:?}", end as char)
    }

    fn transfers(&self, r: std::ops::Range<usize>) -> bool {
        self.t[r].iter().any(|t| {
            matches!(
                t,
                Id("goto"
                    | "return"
                    | "TAIL"
                    | "JUMP"
                    | "guest_trap"
                    | "CALL_RET"
                    | "CALL_PAD"
                    | "guest_unwind")
            )
        })
    }

    fn expression(&mut self, r: std::ops::Range<usize>) -> Result<()> {
        let start = r.start;
        let t: Vec<Token> = self.t[r].to_vec();
        let mut k = 0;
        while k < t.len() {
            match (t[k], t.get(k + 1), t.get(k + 2)) {
                (Id("CC_IF"), ..) => {
                    let Some(
                        [
                            Punct(b'('),
                            Id(f),
                            Punct(b','),
                            Num(m),
                            Punct(b','),
                            _,
                            Punct(b')'),
                        ],
                    ) = t.get(k + 1..k + 8)
                    else {
                        bail!("condition")
                    };
                    let form = self.form(format!("{f} {m}"), NZCV)?;
                    self.read(form)?;
                    k += 8;
                    continue;
                }
                (Id("packed_flags"), ..) => {
                    ensure!(
                        t.get(k + 1..k + 10)
                            == Some(&[
                                Punct(b'('),
                                Id("nzcv"),
                                Punct(b','),
                                Id("ft_"),
                                Punct(b','),
                                Id("fa_"),
                                Punct(b','),
                                Id("fb_"),
                                Punct(b')')
                            ]),
                        "packed flags"
                    );
                    let form = self.form("packed".to_owned(), NZCV)?;
                    self.read(form)?;
                    k += 10;
                    continue;
                }
                (Id(f), Some(Punct(b'(')), Some(Id("fa_"))) if COMPARES.contains(&f) => {
                    ensure!(
                        t.get(k + 3..k + 6) == Some(&[Punct(b','), Id("fb_"), Punct(b',')]),
                        "compare"
                    );
                    let form = self.form(f.to_owned(), NZCV)?;
                    self.read(form)?;
                    k += 6;
                    continue;
                }
                (Punct(b','), Some(Punct(b'&')), Some(Id("nzcv"))) => {
                    self.write(NZCV)?;
                    k += 3;
                    continue;
                }
                (a, Some(b), _) if operator(a, *b) => {
                    k += 2;
                    continue;
                }
                // ({ declarations; value; })
                (Punct(b'('), Some(Punct(b'{')), _) => {
                    let (mut depth, mut from) = (0, k + 2);
                    let mut parts = Vec::new();
                    for (n, t) in t.iter().enumerate().skip(k) {
                        match t {
                            Punct(b'(' | b'{' | b'[') => depth += 1,
                            Punct(b')' | b'}' | b']') => depth -= 1,
                            Punct(b';') if depth == 2 => {
                                parts.push(start + from..start + n);
                                from = n + 1;
                            }
                            _ => {}
                        }
                        if depth == 0 {
                            k = n + 1;
                            break;
                        }
                    }
                    let value = parts.pop().context("a value")?;
                    for part in parts {
                        self.declaration(part)?;
                    }
                    self.expression(value)?;
                    continue;
                }
                (Punct(b'=' | b';'), ..)
                | (Punct(b'+'), Some(Punct(b'+')), _)
                | (Punct(b'-'), Some(Punct(b'-')), _) => bail!("an effect in an expression"),
                (Punct(b'&'), Some(Id(n)), _)
                    if !matches!(*n, "MEM" | "BORDER_MEM")
                        && !self.temps.contains(n)
                        && address(&t, k) =>
                {
                    bail!("the address of {n}")
                }
                (Id("c"), Some(Punct(b'-')), Some(Punct(b'>'))) => {
                    // thread pointer and floating-point control, which no emitted code caches
                    ensure!(
                        matches!(t.get(k + 3), Some(Id("tpidr" | "fpcr" | "fpsr"))),
                        "Ctx access {:?}",
                        t.get(k + 3)
                    );
                    k += 4;
                    continue;
                }
                (Id("nzcv"), ..) => self.read(NZCV)?,
                (Id("ea" | "ev" | "ev2"), ..) => self.read(MONITOR)?,
                (Id(n), ..) if n.starts_with("num_") => {
                    let m = *self
                        .forms
                        .get(n)
                        .with_context(|| format!("{n} before its definition"))?;
                    self.read(m)?;
                }
                (Id(n), ..) => {
                    if let Some(m) = register(n) {
                        self.read(m)?;
                    } else {
                        ensure!(self.known(n), "unknown name {n}");
                        ensure!(!stores(n) || self.is(arm::stores), "{n} for no store");
                    }
                }
                _ => {}
            }
            k += 1;
        }
        Ok(())
    }

    // the address of the next instruction
    fn after(&self) -> u64 {
        BASE + self.at + 4
    }

    fn halves(&self, m: u128) -> u128 {
        m & !((m & self.scalar) << 32)
    }

    // one comma-separated part of an expression statement
    fn part(&mut self, r: std::ops::Range<usize>) -> Result<()> {
        let t: Vec<Token<'a>> = self.t[r.clone()].to_vec();
        if t.iter()
            .any(|t| matches!(t, Id(n) if n.starts_with("leaf_") || n.starts_with("inline_leaf_")))
        {
            return self.leaf(&t);
        }
        let mut depth = 0;
        let equal = t.iter().position(|t| {
            match t {
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                _ => {}
            }
            depth == 0 && *t == Punct(b'=')
        });
        let equal = equal.filter(|&k| {
            t.get(k + 1) != Some(&Punct(b'='))
                && !matches!(t[k - 1], Punct(b'!' | b'<' | b'>' | b'='))
        });
        match &t[..] {
            [
                Id(m @ ("PX" | "PV" | "GX" | "GV")),
                Punct(b'('),
                Num(n),
                Punct(b')'),
            ] => {
                let n: u16 = n.parse()?;
                ensure!(n < 31 || m.ends_with('V') && n < 32, "register {n}");
                let reg = if m.ends_with('X') { 1 << n } else { vector(n) };
                if m.starts_with('P') {
                    self.store(reg)
                } else {
                    self.load(self.halves(reg))
                }
                return Ok(());
            }
            [Punct(b'('), Id("void"), Punct(b')'), Num("0")] | [] => return Ok(()),
            [
                Punct(b'('),
                Punct(b'*'),
                Punct(b'('),
                Id("V128"),
                Punct(b'*'),
                Punct(b')'),
                Punct(b'('),
                Id("c"),
                Punct(b'-'),
                Punct(b'>'),
                Id("x"),
                Punct(b'+'),
                Num(n),
                Punct(b')'),
                Punct(b'='),
                Punct(b'('),
                Id("v128"),
                Punct(b')'),
                Punct(b'{'),
                Id(a),
                Punct(b','),
                Id(b),
                Punct(b'}'),
                Punct(b')'),
            ] => {
                let n: u32 = n.parse()?;
                ensure!(
                    n < 30 && register(a) == Some(1 << n) && register(b) == Some(2 << n),
                    "store pair"
                );
                self.store(3 << n);
                return Ok(());
            }
            _ => {}
        }
        let Some(equal) = equal else {
            return self.expression(r);
        };
        let (to, from) = (&t[..equal], &t[equal + 1..]);
        if let Some(m) = slot_of(to) {
            if m == NZCV && from.first() == Some(&Id("packed_flags")) {
                if self.t.get(r.end + 1) == Some(&Id("JUMP")) && !self.forms.contains_key("packed")
                {
                    self.stage = 2;
                    self.row().spoil |= NZCV;
                    return Ok(());
                }
                // a step of its own that leaves the flags as they are and brings them into the slot's form
                self.split();
                let k = self.rows.len() - 1;
                (self.rows[k].reads, self.rows[k].writes) = (NZCV, NZCV);
                self.expression(r.start + equal + 1..r.end)?;
                self.write(NZCV)?;
                self.store(NZCV);
                return Ok(());
            }
            let named = match from {
                [Id("nzcv")] => Some(NZCV),
                [Id(n)] => register(n),
                [
                    Punct(b'('),
                    Id("v128"),
                    Punct(b')'),
                    Punct(b'('),
                    Id("f64x2"),
                    Punct(b')'),
                    Punct(b'{'),
                    Id(n),
                    Punct(b'}'),
                ] => register(n),
                _ => None,
            };
            ensure!(named == Some(m), "a Ctx slot stored from another value");
            self.store(m);
            return Ok(());
        }
        // one lane of a vector register: the others keep their value
        if let [Id(v), Punct(b'['), Num(_), Punct(b']')] = to
            && let Some(m) = register(v)
        {
            self.expression(r.start + equal + 1..r.end)?;
            if self.done & m == 0 {
                self.read(m)?;
                self.write(m)?;
            }
            return Ok(());
        }
        let [Id(to)] = *to else {
            // memory, a control register or a lane of a private vector
            let fits = match to {
                [Id("MEM"), ..] => self.is(arm::stores),
                [Id("c"), ..] => self.is(|i| i.opcode == Opcode::MSR),
                [Id(t), Punct(b'['), ..] => self.temps.contains(t),
                _ => false,
            };
            ensure!(fits, "assignment to {to:?}");
            self.expression(r.start..r.start + equal)?;
            return self.expression(r.start + equal + 1..r.end);
        };
        if self.copies != 0
            && from
                .iter()
                .any(|t| matches!(t, Id(n) if n.starts_with("entry_")))
        {
            let reg = register(to).context("restore destination")?;
            let m = reg & BANK;
            let value = if to.starts_with('x') {
                format!("entry_{to}")
            } else {
                format!("(v128){{entry_{to}}}")
            };
            ensure!(
                self.copies & m != 0 && from == tokens(&value) && self.is(arm::loads),
                "entry restore {to}"
            );
            self.write(reg)?;
            self.row().direct |= m;
            return Ok(());
        }
        if let Some(m) = slot_of(low(from)) {
            ensure!(
                register(to) == Some(m) || (to == "nzcv" && m == NZCV),
                "{to} loaded from another slot"
            );
            self.load(self.halves(m));
            return Ok(());
        }
        let from = r.start + equal + 1..r.end;
        match to {
            "fa_" | "fb_" | "fg_" => {
                self.expression(from)?;
                ensure!(
                    self.form.is_some() && (to != "fb_" || self.temps.contains(&"fa_")),
                    "{to} for no flags"
                );
                self.temps.push(to);
                if let ("fb_", Some(form)) = (to, self.form) {
                    if self.temps.contains(&"fg_") {
                        // the skipped comparison's literal flags pick the mask, written after this
                        self.temps.push("ccmp");
                    } else {
                        let form = self.form(form.to_owned(), NZCV)?;
                        self.write(form)?;
                    }
                }
            }
            "nzcv" => {
                self.expression(from)?;
                self.write(NZCV)?;
            }
            // how `packed_flags` rebuilds NZCV: from operands of the tagged operation, or 0 from nzcv itself
            "ft_" => {
                let tag = number(from.clone().next().and_then(|k| self.t.get(k)))?;
                let known = match self.form {
                    Some("cadd32") => tag == 4,
                    Some("csub32") => tag == 5,
                    Some("cadd64") => tag == 6,
                    Some("csub64") => tag == 7,
                    _ => false,
                };
                ensure!(
                    known && self.temps.contains(&"fb_") || tag == 0 && self.done & NZCV != 0,
                    "flag tag {tag}"
                );
                let form = self.form("packed".to_owned(), NZCV)?;
                self.write(form)?;
            }
            "ea" | "ev" | "ev2" => {
                self.expression(from)?;
                self.write(MONITOR)?;
            }
            n if n.starts_with("num_") => {
                self.expression(from)?;
                let of = self.facts.writes;
                let form = self.form(n.to_owned(), of)?;
                self.write(form)?;
            }
            n if n.starts_with("j_") => {
                let bit = hex(n, "j_").and_then(|a| self.saved.get(&a)).copied();
                let bit = bit.context("setjmp")?;
                ensure!(
                    self.t[from] == [Id("sp")] && hex(n, "j_") == Some(self.at + 4),
                    "setjmp"
                );
                self.read(SP)?;
                self.write(bit)?;
                (self.row().reads, self.row().writes) =
                    (self.facts.reads | SP, self.facts.writes | bit);
            }
            n => {
                ensure!(
                    n != "x30"
                        || !matches!(self.facts.flow, Flow::Call(_))
                        || self.t[from.clone()].len() == 1
                            && number(self.t.get(from.start))? == self.after(),
                    "another return address"
                );
                self.expression(from)?;
                match register(n) {
                    Some(m) => self.write(m)?,
                    None => ensure!(self.temps.contains(&n), "assignment to {n}"),
                }
            }
        }
        Ok(())
    }

    fn parts(&mut self, r: std::ops::Range<usize>) -> Result<()> {
        let (mut start, mut depth) = (r.start, 0);
        for k in r.clone() {
            match self.t[k] {
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                Punct(b',') if depth == 0 => {
                    self.part(start..k)?;
                    start = k + 1;
                }
                _ => {}
            }
        }
        self.part(start..r.end)
    }

    // [xN =] [c->x[N] =] leaf_<address>(c, arguments)
    fn leaf(&mut self, t: &[Token<'a>]) -> Result<()> {
        let at = t
            .iter()
            .position(|t| matches!(t, Id(n) if n.contains("leaf_")))
            .context("leaf")?;
        let Id(name) = t[at] else { bail!("leaf") };
        let (mut local, mut slot) = (0, 0);
        for to in t[..at]
            .split(|t| *t == Punct(b'='))
            .filter(|t| !t.is_empty())
        {
            match (to, slot_of(to)) {
                (_, Some(m)) => slot |= m,
                ([Id(n)], _) => local |= register(n).context("leaf result")?,
                _ => bail!("leaf result"),
            }
        }
        let signature = self
            .temps
            .iter()
            .rev()
            .find_map(|s| s.strip_prefix("extern "))
            .context("leaf without a declaration")?;
        let (_, params) = args(
            signature
                .split_once('(')
                .context("signature")?
                .1
                .trim_end_matches(')'),
        )?;
        let inner = &t[at + 1..];
        ensure!(
            inner.first() == Some(&Punct(b'(')) && inner.last() == Some(&Punct(b')')),
            "leaf call"
        );
        let (mut list, mut depth, mut start) = (Vec::new(), 0, 1);
        for (k, t) in inner.iter().enumerate().take(inner.len() - 1).skip(1) {
            match t {
                Punct(b'(' | b'{' | b'[') => depth += 1,
                Punct(b')' | b'}' | b']') => depth -= 1,
                Punct(b',') if depth == 0 => {
                    list.push(&inner[start..k]);
                    start = k + 1;
                }
                _ => {}
            }
        }
        list.push(&inner[start..inner.len() - 1]);
        ensure!(
            list.len() == params.len() + 1 && list[0] == [Id("c")],
            "leaf arguments"
        );
        let mut direct = 0;
        for (arg, &param) in list[1..].iter().zip(&params) {
            let arg = low(arg);
            match arg {
                [Id(n)] if register(n).is_some_and(|r| r & param == param) => direct |= param,
                _ => ensure!(
                    slot_of(arg).is_some_and(|m| m & param == param),
                    "leaf argument {arg:?}"
                ),
            }
        }
        let signature = (*signature).to_owned();
        let k = self.call(Target::Body(name.to_owned()), signature, false)?;
        (
            self.rows[k].direct,
            self.rows[k].to_local,
            self.rows[k].to_slot,
        ) = (direct, local, slot);
        Ok(())
    }

    fn call(&mut self, target: Target, signature: String, guarded: bool) -> Result<usize> {
        let saves = self.saved.contains_key(&(self.at + 4));
        let setjmp = matches!(self.facts.flow, Flow::Call(Some(a)) if self.bin.setjmp(a));
        ensure!(
            saves == setjmp && saves == (self.row().sets & FRAME != 0),
            "setjmp"
        );
        if setjmp {
            // it saves what a longjmp will bring back, so Ctx has to hold that
            self.split();
            let m = self.again;
            let row = self.row();
            (row.load, row.names, row.reads) = (m, m, row.reads | m);
        }
        let k = self.rows.len() - 1;
        self.row().kind = rows::CALL;
        match (&target, self.facts.flow) {
            (Target::Pointer, Flow::Call(None)) => {}
            (t, Flow::Call(Some(a))) => ensure!(
                self.bin.names(t, a),
                "calls {t:?}, the instruction calls {a:#x}"
            ),
            (t, f) => bail!("a call to {t:?} for {f:?}"),
        }
        self.calls.push((k, target, signature));
        // a typed leaf calls nothing, so nothing unwinds out of it (`run` checks that)
        let leaf =
            matches!(&self.calls.last(), Some((_, Target::Body(n), _)) if n.contains("leaf_"));
        let pad = self.bin.pad(self.at).filter(|_| !leaf);
        ensure!(
            guarded == (pad.is_some() || !leaf && !self.saved.is_empty()),
            "landing pad {pad:x?} on a call that {} it",
            if guarded { "has no" } else { "ignores" }
        );
        if guarded {
            self.guarded.push((k, pad));
        }
        self.row().next = k as u64 + 1;
        self.done = 0;
        self.push();
        self.row().reads = 0;
        self.widen(rows::SAVED);
        Ok(k)
    }

    fn callee(&self, name: &str) -> Result<Target> {
        Ok(
            if ["f_", "inline_", "plain_"]
                .iter()
                .any(|p| hex(name, p).is_some())
            {
                Target::Body(name.to_owned())
            } else if ["imp_", "hook_", "w_", "wrap_"]
                .iter()
                .any(|p| name.starts_with(p))
            {
                Target::Outside(name.to_owned())
            } else {
                bail!("call to {name}")
            },
        )
    }

    fn tail(&mut self, name: &str) -> Result<()> {
        let target = self.callee(name)?;
        self.exits.push(Exit::Function(target.clone()));
        let k = self.rows.len() - 1;
        self.row().kind = rows::TAIL;
        self.calls.push((k, target, String::new()));
        self.live = false;
        Ok(())
    }

    fn statement(&mut self) -> Result<()> {
        if !self.live {
            self.push();
            self.live = true;
        }
        if let Some(whole) = self.block()? {
            return self.region(whole);
        }
        match self.peek().context("end of line in a statement")? {
            Punct(b';') => self.i += 1,
            Punct(b'{') => {
                self.i += 1;
                while !self.eat(b'}') {
                    self.statement()?;
                }
            }
            Id("if") if self.t.get(self.i + 3) == Some(&Id("BORDER_STORE")) => {
                self.checked_store()?
            }
            Id("if") => {
                self.i += 1;
                self.need(b'(')?;
                let cond = self.group()?;
                let test = cond.clone();
                self.expression(cond)?;
                let start = self.i;
                self.skip()?;
                let then = start..self.i;
                let other = if self.peek() == Some(Id("else")) {
                    self.i += 1;
                    let start = self.i;
                    self.skip()?;
                    Some(start..self.i)
                } else {
                    None
                };
                let end = self.i;
                if !self.transfers(then.clone())
                    && !other.clone().is_some_and(|r| self.transfers(r))
                {
                    // either branch may run: what only one assigns keeps its old value on the other
                    let (sets, done) = (self.row().sets, self.done);
                    let slots = |r: &Self| {
                        let k = r.rows.len();
                        (
                            k,
                            r.rows[k - 1].store,
                            r.rows[k - 1].load,
                            r.rows[k - 1].spoil,
                            r.rows[k - 1].direct,
                        )
                    };
                    let before = slots(self);
                    self.i = then.start;
                    self.statement()?;
                    let first = self.row().sets;
                    (self.row().sets, self.done) = (sets, done);
                    if let Some(r) = other {
                        self.i = r.start;
                        self.statement()?;
                    }
                    ensure!(slots(self) == before, "a slot used on one way only");
                    let second = self.row().sets;
                    self.row().sets = first & second;
                    self.done = done | first & second;
                    self.done &= !(first ^ second);
                    self.read((first ^ second) & !sets)?;
                    self.i = end;
                    return Ok(());
                }
                if self.stage == 2 {
                    self.split();
                }
                let (k, first) = (self.rows.len() - 1, self.exits.len());
                self.rows[k].next = self.push() as u64;
                self.i = then.start;
                self.statement()?;
                if let (Flow::Branch(t), Some(exit)) = (self.facts.flow, self.exits.get(first)) {
                    ensure!(
                        t == self.at + 4 || self.taken(test)? == self.goes(exit, t),
                        "branches on the opposite test"
                    );
                }
                let joins = self.live.then(|| self.rows.len() - 1);
                self.rows[k].other = self.push() as u64;
                if let Some(r) = other {
                    self.i = r.start;
                    self.statement()?;
                }
                ensure!(joins.is_none(), "a branch that rejoins");
                self.i = end;
            }
            Id("goto") => {
                self.i += 1;
                let label = self.id()?;
                self.need(b';')?;
                let k = self.rows.len() - 1;
                if let Some(a) = hex(label, "L_") {
                    self.gotos.push((k, false, a));
                    self.gotos.push((k, true, a));
                    self.exits.push(Exit::To(a));
                } else {
                    bail!("goto {label}");
                }
                self.live = false;
            }
            Id("return") => {
                self.i += 1;
                let value = self.until(b';')?;
                let fits = match &self.t[value] {
                    [] => !self.returns,
                    value => self.returns && *value == [Id("x0")],
                };
                ensure!(fits, "returned value");
                let mut exit = Exit::Return;
                if let Flow::Branch(t) | Flow::Jump(t) = self.facts.flow {
                    // the C returns where the instruction goes to an epilogue
                    for (a, f) in epilogue(self.bin, t)? {
                        self.split();
                        *self.ats.last_mut().expect("a row") = a;
                        (self.row().reads, self.row().writes) = (f.reads, f.writes);
                    }
                    (self.early, exit) = (true, Exit::To(t));
                }
                self.row().kind = rows::RET;
                self.exits.push(exit);
                self.live = false;
            }
            Id("switch") => {
                self.i += 1;
                self.need(b'(')?;
                let on = self.group()?;
                // over the address, or over the index of the entry it comes from
                let index = match self.t[on.clone()] {
                    [Punct(b'('), Id("u32"), Punct(b')'), Id(n)] => {
                        register(n).filter(|r| *r < 1 << 31)
                    }
                    _ => None,
                };
                if let Some(r) = index {
                    self.facts.reads |= r;
                    self.row().reads |= r;
                    self.switches.push(Switch {
                        row: self.rows.len() - 1,
                        index: r.trailing_zeros() as u16,
                        cases: Vec::new(),
                    });
                }
                self.expression(on)?;
                // each case is a test of its own
                let on = self.row().names;
                self.need(b'{')?;
                while !self.eat(b'}') {
                    let mut word = self.id()?;
                    if word == "default" {
                        self.need(b':')?;
                        while self.peek() != Some(Punct(b'}')) {
                            self.statement()?;
                        }
                        // a jump table that leads somewhere else: it is taken to have no other cases, or `table` shows it
                        if self.row().kind == rows::TAIL {
                            self.calls.pop();
                            self.row().kind = rows::TRAP;
                            self.tables += 1;
                        }
                        continue;
                    }
                    let mut values = Vec::new();
                    loop {
                        ensure!(word == "case", "{word} in a switch");
                        values.push(number(self.peek().as_ref())?);
                        self.i += 1;
                        self.need(b':')?;
                        match self.peek() {
                            Some(Id("case")) => word = self.id()?,
                            _ => break,
                        }
                    }
                    let k = self.rows.len() - 1;
                    self.rows[k].next = self.push() as u64;
                    let before = self.exits.len();
                    self.statement()?;
                    ensure!(!self.live, "case {values:x?} goes on");
                    match (index, &self.exits[before..]) {
                        (Some(_), [way]) => {
                            let cases = values.iter().map(|&k| (k, self.ways.len()));
                            let switch = self.switches.last_mut().context("a switch")?;
                            switch.cases.extend(cases);
                            self.ways.push(way.clone());
                        }
                        (None, ways) => ensure!(
                            values.iter().all(|value| {
                                value
                                    .checked_sub(BASE)
                                    .is_some_and(|a| ways.iter().all(|e| self.goes(e, a)))
                            }),
                            "case {values:x?} goes to {ways:x?}"
                        ),
                        (_, ways) => bail!("case {values:x?} goes to {ways:x?}"),
                    }
                    self.exits.truncate(before);
                    self.rows[k].other = self.push() as u64;
                    self.row().names = on;
                }
            }
            Id("extern") => {
                self.i += 1;
                let r = self.until(b';')?;
                let mut s = String::from("extern ");
                for t in &self.t[r] {
                    match t {
                        Id(w) | Num(w) => {
                            if s.ends_with(|c: char| c.is_alphanumeric()) {
                                s.push(' ');
                            }
                            s.push_str(w);
                        }
                        Punct(b',') => s.push_str(", "),
                        Punct(b'*') => s.push_str(" *"),
                        Punct(c) => s.push(*c as char),
                    }
                }
                self.temps.push(Box::leak(s.into_boxed_str()));
            }
            Id("CALL_RET" | "CALL_PAD") => {
                let guarded = self.id()? == "CALL_PAD";
                self.need(b'(')?;
                let all = self.group()?;
                self.i = all.start;
                let mut target = None;
                loop {
                    ensure!(target.is_none(), "a second call");
                    match self.id()? {
                        "if" => {
                            // if (__builtin_expect(t_ == <address>, 1)) f(c); else ...
                            let Some(
                                [
                                    Punct(b'('),
                                    Id("__builtin_expect"),
                                    Punct(b'('),
                                    Id("t_"),
                                    Punct(b'='),
                                    Punct(b'='),
                                    n,
                                    Punct(b','),
                                    Num("1"),
                                    Punct(b')'),
                                    Punct(b')'),
                                    Id(f),
                                    Punct(b'('),
                                    Id("c"),
                                    Punct(b')'),
                                    Punct(b';'),
                                    Id("else"),
                                ],
                            ) = self.t.get(self.i..self.i + 17)
                            else {
                                bail!("guarded call")
                            };
                            let a = hex(f, "f_").or(hex(f, "inline_")).context("guarded call")?;
                            ensure!(
                                number(Some(n))? == BASE + a,
                                "the guard for {f} compares another address"
                            );
                            self.guards.push((*f).to_owned());
                            self.i += 17;
                        }
                        "guest_call" => {
                            ensure!(
                                self.t.get(self.i..self.i + 6)
                                    == Some(&[
                                        Punct(b'('),
                                        Id("c"),
                                        Punct(b','),
                                        Id("t_"),
                                        Punct(b')'),
                                        Punct(b';')
                                    ]),
                                "indirect call"
                            );
                            target = Some(Target::Pointer);
                            self.i += 6;
                        }
                        n => {
                            ensure!(
                                self.t.get(self.i..self.i + 4)
                                    == Some(&[Punct(b'('), Id("c"), Punct(b')'), Punct(b';')]),
                                "call"
                            );
                            target = Some(self.callee(n)?);
                            self.i += 4;
                        }
                    }
                    if self.eat(b',') {
                        break;
                    }
                }
                let rest = &self.t[self.i..all.end];
                let [
                    Id("c"),
                    Punct(b'-'),
                    Punct(b'>'),
                    Id("x"),
                    Punct(b'['),
                    Num("30"),
                    Punct(b']'),
                    Punct(b'!'),
                    Punct(b'='),
                    back,
                    stack @ ..,
                ] = rest
                else {
                    bail!("call")
                };
                let other = tokens("|| c->sp != sp");
                ensure!(
                    number(Some(back))? == self.after() && (stack.is_empty() || *stack == other),
                    "another return address"
                );
                self.i = all.end + 1;
                self.call(
                    target.context("call without a target")?,
                    String::new(),
                    guarded,
                )?;
            }
            Id("JUMP") => {
                self.i += 1;
                self.need(b'(')?;
                let r = self.group()?;
                ensure!(r.len() == 1, "a computed jump");
                self.expression(r)?;
                let k = self.rows.len() - 1;
                self.row().kind = rows::TAIL;
                self.calls.push((k, Target::Pointer, String::new()));
                self.exits.push(Exit::Pointer);
                self.live = false;
            }
            Id("TAIL") => {
                self.i += 1;
                self.need(b'(')?;
                let name = self.id()?;
                self.need(b')')?;
                self.need(b';')?;
                self.tail(name)?;
            }
            Id("guest_trap") => {
                self.until(b';')?;
                self.row().kind = rows::TRAP;
                self.exits.push(Exit::Trap);
                self.live = false;
            }
            Id("BARRIER" | "BORDER") => self.i += 1,
            Id("guest_svc") => bail!("system call"),
            Id(ty) if ty == "const" || TYPES.contains(&ty) => {
                let all = self.until(b';')?;
                self.declaration(all)?;
            }
            _ => {
                let r = self.until(b';')?;
                self.parts(r)?;
            }
        }
        Ok(())
    }

    // if (!BORDER_STORE(T, a, k, v)) MEM(T, a, k) = v; is that store, which beside a helper is made another way.
    fn checked_store(&mut self) -> Result<()> {
        self.i += 1;
        self.need(b'(')?;
        let given = self.group()?;
        let given = &self.t[given];
        let store = &self.t[self.i..];
        let split = store
            .windows(2)
            .position(|w| w == [Punct(b')'), Punct(b'=')]);
        let (place, value) = store.split_at(split.context("no store")?);
        let end = value.iter().position(|t| *t == Punct(b';'));
        let value = &value[2..end.context("no store")?];
        let same = [
            &[Punct(b'!'), Id("BORDER_STORE"), Punct(b'(')],
            place
                .strip_prefix(&[Id("MEM"), Punct(b'(')])
                .context("no store")?,
            &[Punct(b',')],
            value,
            &[Punct(b')')],
        ];
        ensure!(given == same.concat(), "another store than the one checked");
        self.statement()
    }

    // [const] type name = value, ...
    fn declaration(&mut self, all: Range<usize>) -> Result<()> {
        let end = std::mem::replace(&mut self.i, all.start);
        self.i += usize::from(self.peek() == Some(Id("const")));
        let ty = self.id()?;
        ensure!(TYPES.contains(&ty), "a declaration of type {ty}");
        loop {
            let name = self.id()?;
            ensure!(
                (name.ends_with('_') || name.starts_with("fp_"))
                    && !matches!(name, "fa_" | "fb_" | "fg_" | "ft_"),
                "declares {name}"
            );
            if self.eat(b'[') {
                self.until(b']')?;
            }
            if self.eat(b'=') {
                let (start, mut depth) = (self.i, 0);
                while self.i < all.end {
                    match self.t[self.i] {
                        Punct(b'(' | b'{' | b'[') => depth += 1,
                        Punct(b')' | b'}' | b']') => depth -= 1,
                        Punct(b',') if depth == 0 => break,
                        _ => {}
                    }
                    self.i += 1;
                }
                self.expression(start..self.i)?;
            }
            self.temps.push(name);
            if self.i >= all.end {
                break;
            }
            self.need(b',')?;
        }
        self.i = end;
        Ok(())
    }

    // The hand-written block that starts here, if one does: one with loops, or declarations on lines of their own.
    fn block(&mut self) -> Result<Option<Range<usize>>> {
        let start = self.i;
        if !matches!(self.t[start], Punct(b'{') | Id("do" | "if")) {
            return Ok(None);
        }
        self.skip()?;
        let whole = start..std::mem::replace(&mut self.i, start);
        let t = &self.t[whole.clone()];
        let hand = match t {
            [Id("do"), ..] => true,
            [Punct(b'{'), Id(n), ..] => TYPES.contains(n),
            [Id("if"), ..] => t.windows(2).any(|w| w == [Punct(b')'), Id("do")]),
            _ => false,
        };
        let lines = matches!(t, [Punct(b'{'), ..]) && self.lined;
        Ok((hand && (region::loops(t) || lines)).then_some(whole))
    }

    // The edit whose text, but for spaces and comments, a hand-written part of the line is, at this very place.
    fn edit(&self, part: &[Token]) -> Result<usize> {
        let bare = |t: &[Token]| t.len() - usize::from(t.ends_with(&[Punct(b';')]));
        for (n, e) in self.bin.inserts().iter().enumerate() {
            let behind = !self.label && self.behind.is_some_and(|b| b <= e.at) && e.at < self.at;
            if if e.before { e.at == self.at } else { behind } {
                let text = expand(&e.text)?;
                let text = tokens(&text);
                if text[..bare(&text)] == part[..bare(part)] {
                    return Ok(n);
                }
            }
        }
        bail!("a hand-written part that no rule puts here")
    }

    fn take(&mut self, edit: usize) {
        self.bare |= self.bin.inserts()[edit].before && !self.label;
        self.inserts.push(edit);
    }

    // A hand-written block: the text of a rule's edit, at the place the rule names. With a loop it stands for whole passes of
    // the Arm loop it begins or follows; that it does what they do is for the rule's own proof. One step takes
    // both programs to each place it may leave for: the registers it assigns are the statement's, and all others that the
    // Arm code on the way may write are lost.
    fn region(&mut self, whole: Range<usize>) -> Result<()> {
        // where the Arm code is: at the target of the branch taken before the block, or at this line
        let (at, start) = match self.t.get(whole.end..whole.end + 2) {
            Some([Id("goto"), Id(l)]) => (Some(self.at), hex(l, "L_").context("goto")?),
            _ => (None, self.at),
        };
        self.take(self.edit(&self.t[whole.clone()])?);
        let loops = region::loops(&self.t[whole.clone()]);
        let (names, slots, exits) = region::read(self, whole.clone())?;
        self.split();
        let (mut decide, mut falls) = (self.rows.len() - 1, Vec::new());
        let block = decide;
        self.rows[decide].reads = !FRAME;
        self.rows[decide].names = names;
        for (n, (to, path)) in exits.iter().enumerate() {
            if n > 0 {
                let k = self.push();
                (self.rows[k].reads, self.rows[k].names) = (!FRAME, names);
                self.rows[decide].other = k as u64;
                decide = k;
            }
            let mut k = self.push();
            self.rows[decide].next = k as u64;
            self.rows[decide].other = k as u64;
            (self.rows[k].reads, self.rows[k].writes) = (!FRAME, 0);
            if let Path { touched: true, .. } = path {
                self.blocks.push((k, at, start, *to, loops));
                // a register without a local of its own might as well have one here
                let own = path.spoil & !self.declared;
                let row = &mut self.rows[k];
                row.names = names | path.may & !path.must & !NZCV;
                row.load = slots;
                (row.sets, row.store) = (path.may & !NZCV | own, path.store | own);
                row.writes = path.may | path.spoil;
                if path.spoil != own {
                    self.split();
                    k = self.rows.len() - 1;
                    (self.rows[k].reads, self.rows[k].spoil) = (0, path.spoil & !own);
                }
            }
            match *to {
                region::Exit::To(a) => self.gotos.extend([(k, false, a), (k, true, a)]),
                region::Exit::Label(l) => self.ahead.push((k, l)),
                region::Exit::On => falls.push(k),
            }
        }
        self.rows[block..]
            .iter_mut()
            .for_each(|r| r.address = self.at);
        (self.i, self.block, self.done) = (whole.end, whole.end, 0);
        let k = self.push() as u64;
        for f in falls {
            (self.rows[f].next, self.rows[f].other) = (k, k);
        }
        Ok(())
    }

    // moves past one statement without reading it
    fn skip(&mut self) -> Result<()> {
        match self.peek().context("statement")? {
            Id("do") => {
                self.i += 1;
                self.skip()?;
                self.until(b';')?;
            }
            Punct(b'{') => {
                self.i += 1;
                self.group()?;
            }
            Id("if" | "switch") => {
                self.i += 1;
                self.need(b'(')?;
                self.group()?;
                self.skip()?;
                if self.peek() == Some(Id("else")) {
                    self.i += 1;
                    self.skip()?;
                }
            }
            _ => {
                self.until(b';')?;
            }
        }
        Ok(())
    }
}

// what a function's first row follows
pub fn entry() -> Row {
    let next = Row {
        next: 2,
        ..blank(rows::FLOW)
    };
    Row { other: 2, ..next }
}

pub fn blank(kind: u64) -> Row {
    Row {
        kind,
        next: 0,
        other: 0,
        callee: 0,
        owner: 0,
        address: 0,
        names: 0,
        sets: 0,
        reads: 0,
        writes: 0,
        load: 0,
        store: 0,
        direct: 0,
        to_local: 0,
        to_slot: 0,
        spoil: 0,
        local: 0,
        slot: 0,
        kept: 0,
        old: 0,
        base: 0,
        made: 0,
        low: 0,
        high: 0,
        moves: 0,
        a: 0,
        b: 0,
        c: 0,
        d: 0,
        bank: 0,
    }
}

fn combined(bin: &impl Binary, a: u64, n: usize) -> Result<(Facts, Option<&'static str>)> {
    let mut sum = Facts {
        reads: 0,
        writes: 0,
        high: 0,
        flow: Flow::Next,
    };
    let mut form = None;
    for k in 0..n as u64 {
        let at = a + 4 * k;
        let Some(i) = bin.word(at).and_then(arm::decode) else {
            ensure!(n == 1, "undecoded instruction in a group");
            return Ok((
                Facts {
                    flow: Flow::Stop,
                    ..sum
                },
                None,
            ));
        };
        let f = arm::facts(at, &i);
        ensure!(
            n == 1 || f.flow == Flow::Next && !arm::stores(&i),
            "a transfer or store in a group"
        );
        sum = Facts {
            reads: sum.reads | f.reads & !sum.writes,
            writes: sum.writes | f.writes,
            high: sum.high | f.high,
            flow: f.flow,
        };
        form = arm::form(&i);
    }
    Ok((sum, form))
}

// The instructions from a to a return, none of which changes memory: what a return in place of a branch to a leaves out.
fn epilogue(bin: &impl Binary, mut a: u64) -> Result<Vec<(u64, Facts)>> {
    let mut out = Vec::new();
    while out.len() < 64 {
        let i = bin.word(a).and_then(arm::decode).context("an epilogue")?;
        let f = arm::facts(a, &i);
        out.push((a, f));
        a = match f.flow {
            Flow::Ret => return Ok(out),
            Flow::Jump(t) => t,
            Flow::Next if arm::only_registers(&i) => a + 4,
            _ => bail!("a return in place of the code at {a:#x}"),
        };
    }
    bail!("a return in place of a long epilogue")
}

// What the Arm code that a hand-written block stands for does to registers: those it changes, and those it could change in
// other ways through it, which the block says nothing of. Such a block stands for a way that leaves the latter alone, if
// there is one. With `loops` it is a number of passes of the innermost loop around `from`, those that end with the branch at
// `at` if there is one, and then a step out of the loop to `to`; without, the way from `from` to `to`.
fn stretch(
    bin: &impl Binary,
    entry: u64,
    at: Option<u64>,
    [from, to]: [u64; 2],
    loops: bool,
    said: u128,
) -> Result<[u128; 2]> {
    let mut code: BTreeMap<u64, Step> = BTreeMap::new();
    let mut work = vec![entry, from];
    while let Some(a) = work.pop() {
        if let Entry::Vacant(place) = code.entry(a) {
            let step = Step::read(bin, a).context("a pass")?;
            work.extend(&step.next);
            place.insert(step);
        }
    }
    let mut before: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for (&a, step) in &code {
        for &n in &step.next {
            before.entry(n).or_default().push(a);
        }
    }
    // the instructions among `all` that `a` leads to, and those that lead to it
    let reach = |all: &BTreeSet<u64>, a: u64, back: bool| {
        let (mut seen, mut work) = (BTreeSet::new(), vec![a]);
        while let Some(a) = work.pop() {
            let next = if back {
                before.get(&a)
            } else {
                Some(&code[&a].next)
            };
            let next = next.into_iter().flatten().copied();
            work.extend(next.filter(|b| all.contains(b) && seen.insert(*b)));
        }
        seen
    };
    let around = |all: &BTreeSet<u64>| -> BTreeSet<u64> {
        match all.contains(&from) {
            true => &reach(all, from, false) & &reach(all, from, true),
            false => BTreeSet::new(),
        }
    };
    let (mut all, mut inner): (BTreeSet<u64>, _) =
        (code.keys().copied().collect(), BTreeSet::new());
    if !loops {
        all.remove(&to);
        inner = reach(&all, from, false);
        inner.insert(from);
        inner = &inner & &reach(&all, to, true);
    }
    let mut round = if loops { around(&all) } else { BTreeSet::new() };
    while round.contains(&from) {
        // a loop is entered at its head, without which only the loops inside are left
        let entered = |a: &u64| {
            before
                .get(a)
                .is_some_and(|b| b.iter().any(|b| !round.contains(b)))
        };
        let heads: BTreeSet<u64> = round.iter().copied().filter(entered).collect();
        all = &round - &heads;
        inner = round;
        if heads.is_empty() || heads.contains(&from) {
            break;
        }
        round = around(&all);
    }
    if let Some(at) = at.filter(|_| loops) {
        // without the other ways back
        let others = |a: &u64| *a != at && code[a].next.contains(&from);
        inner = around(&inner.iter().copied().filter(|a| !others(a)).collect());
    }
    // whether n is the way's end, or a jump out of the loop to it
    let arrives = |mut n: u64| loop {
        match bin.word(n).and_then(arm::decode) {
            _ if n == to => return true,
            Some(i) if !inner.contains(&n) => match arm::facts(n, &i).flow {
                Flow::Jump(t) => n = t,
                _ => return false,
            },
            _ => return false,
        }
    };
    // whether some way leaves the registers m alone, through every loop and out
    let ways = |m: u128| {
        let way = |goal: &dyn Fn(u64) -> bool| {
            let (mut seen, mut work) = (BTreeSet::new(), vec![from]);
            while let Some(a) = work.pop() {
                if !inner.contains(&a) || !seen.insert(a) || !code[&a].spares(bin, m, 0) {
                    continue;
                }
                if code[&a].next.iter().any(|&n| goal(n)) {
                    return true;
                }
                work.extend(&code[&a].next);
            }
            false
        };
        way(&arrives) && (!loops || way(&|n| n == from))
    };
    ensure!(ways(0), "no pass from {from:#x} and then to {to:#x}");
    let may = inner.iter().fold(0, |m, a| m | code[a].changes());
    let mut left = may & !said;
    if !ways(left) {
        let one = |k: &u32| left >> k & 1 != 0 && ways(1 << k);
        left = (0..128).filter(one).fold(0, |m, k| m | 1 << k);
    }
    if !ways(left) {
        left = 0;
    }
    Ok([may & !left, left])
}

// What an instruction leads to and writes, and the function it calls.
struct Step {
    next: Vec<u64>,
    writes: u128,
    call: Option<Option<u64>>,
}

impl Step {
    fn read(bin: &impl Binary, a: u64) -> Option<Self> {
        let f = arm::facts(a, &bin.word(a).and_then(arm::decode)?);
        let (next, call) = match f.flow {
            Flow::Next => (vec![a + 4], None),
            Flow::Call(t) => (vec![a + 4], Some(t)),
            Flow::Branch(t) => (vec![a + 4, t], None),
            Flow::Jump(t) => (vec![t], None),
            _ => (Vec::new(), None),
        };
        // The translator checked the exact BL and runtime object. Its only register output is x0.
        let clock = call.flatten().is_some_and(|t| {
            bin.inserts().iter().any(|e| e.clock_call(a, t))
                && bin.names(&Target::Outside("imp_clock_gettime".to_owned()), t)
        });
        let writes = f.writes | u128::from(clock);
        let call = call.filter(|_| !clock);
        Some(Self { next, writes, call })
    }

    fn changes(&self) -> u128 {
        self.writes | self.call.map_or(0, |_| !(rows::SAVED | FRAME))
    }

    // Whether it can leave the registers m alone, with what it calls.
    fn spares(&self, bin: &impl Binary, m: u128, depth: usize) -> bool {
        let through = |t: Option<u64>| {
            let (mut seen, mut work) = (BTreeSet::new(), Vec::from_iter(t.filter(|_| depth < 4)));
            while let Some(a) = work.pop() {
                let Some(step) = Step::read(bin, a).filter(|_| seen.insert(a)) else {
                    continue;
                };
                if step.next.is_empty() {
                    let i = bin.word(a).and_then(arm::decode);
                    if i.is_some_and(|i| arm::facts(a, &i).flow == Flow::Ret) {
                        return true;
                    }
                } else if step.spares(bin, m, depth + 1) {
                    work.extend(step.next);
                }
            }
            false
        };
        self.writes & m == 0
            && self
                .call
                .is_none_or(|t| self.changes() & m == 0 || through(t))
    }
}

// The macros a rule's text defines, by name: their parameters, if any, and what they stand for.
type Macros<'a> = BTreeMap<&'a str, (Option<Vec<&'a str>>, String)>;

// The names rt.h and the translator give a meaning of their own, which a macro would change for the functions after it.
const OWN: [&str; 17] = [
    "BRANCH",
    "PX",
    "PV",
    "GX",
    "GV",
    "RA",
    "RP",
    "CC_IF",
    "CALL_RET",
    "CALL_PAD",
    "JUMP",
    "TAIL",
    "BARRIER",
    "BORDER",
    "BORDER_STORE",
    "UNWIND_END",
    "SO",
];

// A function's text with the macros that a rule defines there expanded.
fn expand(text: &str) -> Result<String> {
    let (mut macros, mut out) = (Macros::new(), String::new());
    let mut lines = text.split('\n');
    while let Some(line) = lines.next() {
        if let Some(d) = line.trim_start().strip_prefix("#define ") {
            let end = d.find(|c: char| !c.is_ascii_alphanumeric() && c != '_');
            let (name, mut rest) = d.split_at(end.context("an empty macro")?);
            let own = OWN.contains(&name) || HELPERS.contains(&name) || TYPES.contains(&name);
            // a macro outlives its function: in capitals it is no register, keyword, label or function of a later one
            let capitals = name.bytes().all(|b| b.is_ascii_uppercase() || b == b'_');
            ensure!(!own && capitals && !name.starts_with('_'), "defines {name}");
            let mut parameters = None;
            if let Some(r) = rest.strip_prefix('(') {
                let (list, body) = r.split_once(')').context("macro parameters")?;
                parameters = Some(list.split(',').map(str::trim).collect());
                rest = body;
            }
            let mut body = rest.to_owned();
            while body.ends_with('\\') {
                body.pop();
                body.push_str(lines.next().context("a macro goes on")?);
            }
            macros.insert(name, (parameters, body));
        } else if let Some(name) = line.trim_start().strip_prefix("#undef ") {
            macros.remove(name.trim());
        } else {
            out.push_str(&replace(line, &macros)?);
            out.push('\n');
        }
    }
    out.pop();
    Ok(out)
}

fn replace(mut text: &str, macros: &Macros) -> Result<String> {
    let mut out = String::new();
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    while let Some(start) = text.find(word) {
        let len = text[start..].find(|c| !word(c));
        let (before, rest) = text.split_at(start);
        let (name, rest) = rest.split_at(len.unwrap_or(rest.len()));
        out.push_str(before);
        text = rest;
        let Some((parameters, body)) = macros.get(name) else {
            out.push_str(name);
            continue;
        };
        let mut body = body.clone();
        if let Some(parameters) = parameters {
            let inner = rest.strip_prefix('(').context("macro arguments")?;
            let (mut depth, mut from, mut list) = (0, 0, Vec::new());
            let end = inner.char_indices().find(|&(k, c)| {
                depth += i32::from(c == '(') - i32::from(c == ')');
                if depth < 0 || depth == 0 && c == ',' {
                    list.push(inner[from..k].trim());
                    from = k + 1;
                }
                depth < 0
            });
            text = &inner[end.context("macro arguments")?.0 + 1..];
            ensure!(list.len() == parameters.len(), "arguments of {name}");
            // arguments may use macros, the parameters' names mean nothing in them
            let list = list.into_iter().map(|a| Ok((None, replace(a, macros)?)));
            let list = list.collect::<Result<Vec<_>>>()?;
            body = replace(&body, &parameters.iter().copied().zip(list).collect())?;
        }
        // a macro does not use itself
        let mut others = macros.clone();
        others.remove(name);
        out.push_str(&replace(&body, &others)?);
    }
    out.push_str(text);
    Ok(out)
}

// Refuses what the translator and the rules never write and a C compiler takes otherwise than the tokens here: quotes, a
// comment behind code, a line that goes on behind a backslash, other spellings of brackets and of `#`.
fn plain(text: &str) -> Result<()> {
    let mut defines = false;
    for l in text.split('\n').map(str::trim_start) {
        defines |= l.starts_with("#define ");
        let code = if l.starts_with("//") { "" } else { l };
        let more = l.strip_suffix('\\').filter(|_| defines);
        let odd = ["//", "/*", "'", "<:", ":>", "<%", "%>", "%:", "??"];
        ensure!(
            !more.unwrap_or(l).contains('\\')
                && !odd.iter().any(|o| code.contains(o))
                && (!code.contains('"') || code.starts_with("v128 pair_"))
                && !code.get(1..).is_some_and(|c| c.contains('#')),
            "text that is not read: {l}"
        );
        defines = more.is_some();
    }
    Ok(())
}

// `text` runs from the head to the closing brace, `saved` and `pads` are what `RA` and `RP` reload.
pub fn function(bin: &impl Binary, saved: &str, pads: &str, text: &str) -> Result<Function> {
    plain(text)?;
    let text: &str = match text.contains("#define ") {
        true => Box::leak(expand(text)?.into_boxed_str()),
        false => text,
    };
    plain(text)?;
    let lines: Vec<&str> = text.split('\n').collect();
    let odd = |l: &&&str| {
        let l = l.trim_start();
        l.contains("/*") || l.starts_with('#') && !l.starts_with("#pragma clang loop ")
    };
    if let Some(l) = lines.iter().find(odd) {
        bail!("a line for the preprocessor: {l}");
    }
    let head = lines.first().context("empty function")?;
    let (before, rest) = head.split_once("(Ctx *c").context("signature")?;
    let name = before.rsplit(' ').next().context("name")?.to_owned();
    let address = hex(name.rsplit('_').next().context("address")?, "").context("address")?;
    let params = format!("Ctx *c{}", rest.strip_suffix(") {").context("signature")?);
    let params = params.as_str();
    let typed = name.contains("leaf_");
    let returns = typed && before.contains("u64 ");
    let (typed_args, _) = args(params)?;
    let mut r = Reader {
        bin,
        t: Vec::new(),
        i: 0,
        rows: Vec::new(),
        ats: Vec::new(),
        calls: Vec::new(),
        guards: Vec::new(),
        gotos: Vec::new(),
        names: BTreeMap::new(),
        lined: false,
        block: 0,
        ahead: Vec::new(),
        blocks: Vec::new(),
        left: Vec::new(),
        resumes: Vec::new(),
        lines: BTreeMap::new(),
        guarded: Vec::new(),
        saved: BTreeMap::new(),
        again: 0,
        copies: 0,
        early: false,
        tables: 0,
        switches: Vec::new(),
        ways: Vec::new(),
        returns,
        exits: Vec::new(),
        forms: BTreeMap::new(),
        base: Vec::new(),
        rough: Vec::new(),
        widened: Vec::new(),
        spare: Vec::new(),
        declared: typed_args,
        scalar: 0,
        temps: Vec::new(),
        facts: Facts {
            reads: 0,
            writes: 0,
            high: 0,
            flow: Flow::Next,
        },
        form: None,
        group: false,
        done: 0,
        stage: 0,
        at: address,
        behind: None,
        label: false,
        bare: false,
        inserts: Vec::new(),
        live: true,
    };
    r.push();
    // the groups of float instructions, each in braces of its own, and those without a guard
    let mut rough = Vec::new();
    for (at, _) in text.match_indices(" fp_0 = ") {
        let group = &text[text[..at].rfind('{').context("group")? + 1..];
        let mut depth = 1;
        let end = group.find(|c| {
            depth += i32::from(c == '{') - i32::from(c == '}');
            depth == 0
        });
        rough.extend(floats(&tokens(&group[..end.context("group")?]))?.sets);
    }
    for line in lines.iter().filter(|l| l.contains("raw_f")) {
        let line = line.split_once(':').map_or(*line, |l| l.1);
        rough.extend(single(&tokens(line))?.sets);
    }
    for s in rough {
        if r.rough.iter().all(|r| r.0 != s) {
            let form = r.form(format!("rough {s:?}"), arm::low(s.0))?;
            r.rough.push((s, form));
        }
    }
    let mut last = quotients(&lines[1..]);
    let mut lines = lines[1..].iter().copied().peekable();
    // f64 locals hold a low half; a parameter list can declare them too
    for (ty, n) in params.split(',').filter_map(|p| p.trim().split_once(' ')) {
        if ty == "f64" {
            r.scalar |= register(n).unwrap_or(0) & (0xffff_ffff << 32);
        }
    }
    let mut from = None;
    // declarations: what each local starts with
    while let Some(&line) = lines.peek() {
        if line.starts_with("extern Ctx guest_registers;") {
            ensure!(
                line == format!(
                    "extern Ctx guest_registers; if (__builtin_expect(!(c == &guest_registers), 0)) TAIL(plain_{address:x}); c = &guest_registers;"
                ),
                "entry guard"
            );
            r.rows[0].next = r.push() as u64;
            r.facts.flow = Flow::Jump(address);
            r.tail(&format!("plain_{address:x}"))?;
            r.rows[0].other = r.push() as u64;
        } else if let Some(rest) = line.strip_prefix("const u64 entry_") {
            let (name, _) = rest.split_once(" = ").context("entry copy")?;
            let m = register(name).context("entry register")? & BANK;
            let n = m.trailing_zeros();
            let slot = if n < 32 {
                format!("x[{n}]")
            } else {
                format!("v[{}][0]", n - 32)
            };
            ensure!(
                m != 0 && r.copies & m == 0 && rest == format!("{name} = c->{slot};"),
                "entry copy {rest}"
            );
            r.copies |= m;
        } else if let Some(rest) = line.strip_prefix("v128 pair_") {
            let n: u32 = rest.split(' ').next().context("pair")?.parse()?;
            ensure!(
                line == format!(
                    "v128 pair_{n} = *(V128*)(c->x + {n}); __asm__(\"\" : \"+r\"(pair_{n}));"
                ) && n < 30,
                "pair"
            );
        } else if let Some(list) = line.strip_prefix("u64 j_") {
            for (k, d) in list.trim_end_matches(';').split(", ").enumerate() {
                let a = hex(d.trim_start_matches("j_"), "")
                    .or_else(|| hex(d.trim_start_matches("j_").strip_suffix(" = 0")?, ""))
                    .context("setjmp")?;
                ensure!(k < 2, "more than 2 calls of setjmp");
                r.saved.insert(a, 1 << (126 + k));
                r.row().sets |= 1 << (126 + k);
                r.row().writes |= 1 << (126 + k);
            }
        } else if line.starts_with("goto L_") {
            from = Some(hex(line[5..].trim_end_matches(';'), "L_").context("entry")?);
        } else if let Some((ty @ ("u64" | "u32" | "f64" | "v128" | "int"), list)) =
            line.split_once(' ').filter(|_| line.ends_with(';'))
        {
            for d in list.trim_end_matches(';').split(", ") {
                let (n, v) = d.split_once(" = ").context("declaration")?;
                let Some(m) = register(n) else {
                    let fits = match n {
                        "nzcv" | "ft_" => ty == "u32",
                        "fg_" => ty == "int",
                        _ => ty == "u64",
                    };
                    ensure!(fits, "declaration {ty} {d}");
                    match (n, v) {
                        ("nzcv", "(u32)c->nzcv") => {
                            r.rows.last_mut().context("row")?.load |= NZCV;
                        }
                        ("nzcv" | "fa_" | "fb_" | "fg_" | "ft_" | "ev" | "ev2", "0")
                        | ("ea", "-1") => {}
                        ("pages_", "__builtin_wasm_memory_size(0)") => {}
                        (n, "0") if n.starts_with("num_") => {}
                        _ => bail!("declaration {d}"),
                    }
                    continue;
                };
                ensure!(holds(ty, m), "declaration {ty} {d}");
                r.declared |= m;
                if ty == "f64" {
                    r.scalar |= m & (0xffff_ffff << 32);
                }
                let k = m.trailing_zeros();
                let loaded = match v {
                    "0" | "{}" | "0.0" => false,
                    "c->sp" => k == 31,
                    _ if v == format!("c->x[{k}]") => k < 31,
                    _ if v == format!("pair_{k}[0]")
                        || k > 0 && v == format!("pair_{}[1]", k - 1) =>
                    {
                        k < 31
                    }
                    _ if k >= 32
                        && (v == format!("c->v[{}]", k - 32)
                            || v == format!("((f64x2)c->v[{}])[0]", k - 32)) =>
                    {
                        true
                    }
                    _ => bail!("declaration {d}"),
                };
                if loaded {
                    let m = r.halves(m);
                    r.rows.last_mut().context("row")?.load |= m;
                }
            }
        } else {
            break;
        }
        lines.next();
    }
    let first = r.rows[0].load | r.rows.last().context("row")?.load | typed_args;
    r.widen(first);
    r.again = r.halves(reloads(saved)?) & BANK;
    let prologue = r.rows.len() - 1;
    let mut falls = Some(prologue);
    let mut expected = if from.is_some() { None } else { Some(address) };
    if let Some(a) = from {
        // a function that begins with a jump may be entered where that jump goes
        let first = || Some(arm::facts(address, &arm::decode(bin.word(address)?)?).flow);
        ensure!(
            a == address || first() == Some(Flow::Jump(a)),
            "enters at {a:#x}"
        );
        r.gotos.extend([(prologue, false, a), (prologue, true, a)]);
        falls = None;
    }
    let (mut instructions, mut traps, mut elided) = (0, Vec::new(), BTreeMap::new());
    let mut covered = 0;
    let mut joined;
    while let Some(line) = lines.next() {
        let origin = line.as_ptr();
        if line == "}" {
            ensure!(lines.all(str::is_empty), "text after the function");
            break;
        }
        if let Some(cases) = line.strip_prefix("unwind_: switch (c->x[30]) {") {
            if let Some(k) = falls.take() {
                r.ends(k)?;
            }
            let cases = cases
                .trim()
                .strip_suffix("} UNWIND_END")
                .context("unwind handler")?
                .trim();
            for case in cases
                .split("break;")
                .map(str::trim)
                .filter(|c| !c.is_empty())
            {
                let (value, test) = case
                    .strip_prefix("case ")
                    .context("case")?
                    .split_once(": ")
                    .context("case")?;
                let a = hex(value, "0x")
                    .context("case")?
                    .checked_sub(BASE)
                    .context("case")?;
                let (own, bit) = match r.saved.get(&a) {
                    Some(&bit) => (format!("j_{a:x}"), bit),
                    None => ("sp".to_owned(), SP),
                };
                ensure!(bit != SP || bin.is_pad(a), "{a:#x} is no landing pad");
                ensure!(
                    ["R", "T"]
                        .iter()
                        .any(|l| test == format!("if (c->sp == {own}) {{goto {l}_{a:x};}}")),
                    "unwind case {a:#x}: {test}"
                );
                let k = r.push();
                (r.rows[k].reads, r.rows[k].names) = (bit, bit);
                r.rows[k].to_local = if bit == SP { BANK } else { 0 };
                r.rows[k].kind = rows::HANDLER;
                r.rows[k].address = a;
                r.resumes.push((k, a));
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("R_").or(line.strip_prefix("T_")) {
            let (a, rest) = rest.split_once(": ").context("resume")?;
            let a = hex(a, "").context("resume")?;
            let k = r.push();
            r.rows[k].reads = 0;
            for h in r.resumes.iter().filter(|h| h.1 == a) {
                r.rows[h.0].next = k as u64;
            }
            if line.starts_with("R_") {
                // a longjmp brings all registers back in Ctx, the unwinder those the frame has no locals for
                let (name, list) = match r.saved.contains_key(&a) {
                    true => ("RA", saved),
                    false => ("RP", pads),
                };
                ensure!(rest == format!("{name}; goto L_{a:x};"), "resume {a:#x}");
                r.rows[k].load |= r.halves(reloads(list)?);
                r.widen(r.rows[k].load);
                let k = r.rows.len() - 1;
                r.gotos.extend([(k, false, a), (k, true, a)]);
            } else {
                let tail = format!("TAIL(f_{a:x});");
                let put = rest.strip_suffix(&tail).context("resume")?;
                for part in put.split_terminator("; ").flat_map(|p| p.split(", ")) {
                    let m = stored(part).with_context(|| format!("store {part}"))?;
                    r.rows[k].store |= r.halves(m);
                }
                r.facts.flow = Flow::Jump(a);
                r.tail(&format!("f_{a:x}"))?;
            }
            continue;
        }
        // statements that span lines, and comments before them
        let mut line = line;
        if let Some(at) = line.find("//") {
            joined = line[..at].to_owned();
            while let Some(l) = lines
                .next_if(|l| l.starts_with("//"))
                .or_else(|| lines.next())
            {
                joined.push('\n');
                joined.push_str(l);
                if !l.starts_with("//") {
                    break;
                }
            }
            line = Box::leak(joined.into_boxed_str());
        }
        let depth = |s: &str| {
            s.bytes()
                .fold(0i32, |d, b| d + i32::from(b == b'{') - i32::from(b == b'}'))
        };
        if depth(line) != 0 {
            joined = line.to_owned();
            while depth(&joined) != 0 {
                joined.push('\n');
                joined.push_str(lines.next().context("unbalanced statement")?);
            }
            line = Box::leak(joined.into_boxed_str());
        }
        let mut body = line;
        let mut at = expected;
        if let Some(rest) = line.strip_prefix("L_") {
            let (label, rest) = rest.split_once(':').context("label")?;
            let label = hex(label, "").context("label")?;
            if at != Some(label) {
                ensure!(
                    at.is_none_or(|a| label > a) && covered == 0,
                    "label {label:#x} at {at:x?}"
                );
                // a region of its own: nothing may fall into it
                if let Some(k) = falls.take() {
                    r.ends(k)?;
                }
                at = Some(label);
            }
            body = rest;
        }
        let mut name = None;
        if let Some((n, rest)) = body.split_once(": ")
            && n.bytes().all(|b| b.is_ascii_lowercase() || b == b'_')
        {
            (name, body) = (Some(n), rest);
        }
        let at = at.context("code without an address")?;
        let group = body
            .matches(" fp_")
            .filter(|_| body.starts_with("{ f64 fp_0") || body.starts_with("{ f32 fp_0"))
            .count();
        let group = match group {
            0 => 1,
            _ => (0..)
                .take_while(|k| {
                    body.contains(&format!("f64 fp_{k} ="))
                        || body.contains(&format!("f32 fp_{k} ="))
                })
                .count(),
        };
        let i = bin.word(at).and_then(arm::decode);
        let registers_only = covered > 0 || group > 1 || i.is_none_or(|i| !arm::stores(&i));
        ensure!(
            !i.is_some_and(|i| arm::ordered(&i))
                || ["__ATOMIC_SEQ_CST", "stx", "ldxp"]
                    .iter()
                    .any(|n| body.contains(n)),
            "at {at:#x} an access without its ordering"
        );
        let own = if covered > 0 {
            covered -= 1;
            ensure!(!line.starts_with("L_"), "a label inside a group");
            (
                Facts {
                    reads: 0,
                    writes: 0,
                    high: 0,
                    flow: Flow::Next,
                },
                None,
            )
        } else {
            combined(bin, at, group)?
        };
        let split_lines = group > 1 && body.contains("else {");
        if group > 1 && !split_lines {
            covered = group - 1;
        }
        (r.facts, r.form) = own;
        r.label = line.starts_with("L_");
        ensure!(!(r.bare && r.label), "at {at:#x} an edit before the label");
        if r.at != at {
            r.behind = Some(r.at);
        }
        r.bare = false;
        r.at = at;
        r.group = group > 1;
        r.done = 0;
        r.exits.clear();
        r.temps.clear();
        r.t = tokens(body);
        (r.i, r.block, r.lined) = (0, 0, body.starts_with("{\n"));
        let first = r.push();
        let private = i.filter(|_| group == 1).map_or(0, |i| unnamed(&i, &r.t));
        if private != 0 {
            elided.insert(at, private);
            r.facts.reads &= !private;
        }
        r.rows[first].writes = r.facts.writes;
        r.rows[first].reads = r.facts.reads;
        r.ats[first] = at;
        // a block before the instruction has a line of its own: a jump leads to the one with the label
        if line.starts_with("L_") || !r.lines.contains_key(&at) {
            r.lines.insert(at, first);
        }
        if let Some(n) = name {
            let edit = r.edit(&[Id(n), Punct(b':')]);
            r.take(edit.with_context(|| format!("at {at:x}"))?);
            r.names.insert(n, first);
        }
        if let Some(k) = falls {
            (r.rows[k].next, r.rows[k].other) = (first as u64, first as u64);
        }
        while r.i < r.t.len() {
            r.statement().with_context(|| format!("at {at:x}"))?;
        }
        if matches!(
            &r.t[..],
            [Id("GX"), Punct(b'('), Num(_), Punct(b')'), Punct(b';')]
        ) {
            r.take(r.edit(&r.t).with_context(|| format!("reload at {at:x}"))?);
            r.block = r.t.len();
        }
        if r.block != 0 && r.block == r.t.len() {
            // the line's instruction follows
            r.rows[first].writes = 0;
            r.ats[first] |= 1;
            (falls, expected) = (Some(r.rows.len() - 1), Some(at));
            continue;
        }
        if !r.rough.is_empty() {
            if body.contains(" fp_0 = ") {
                let at = r.t.iter().position(|t| *t == Id("fp_0")).context("group")?;
                let f = floats(&r.t[at - 1..])?;
                r.loosen(first, &f.reads, &f.sets);
            } else if unguarded(&r.t).is_some() {
                let f = single(&r.t)?;
                r.loosen(first, &f.reads, &f.sets);
            } else if let Some(i) = i {
                r.loosen(first, &arm::numeric(&i), &[]);
            }
        }
        // the literal flags a skipped conditional comparison installs name the form its readers test
        if r.temps.contains(&"ccmp") {
            // `else nzcv = 0x..;` or `fg_ ? .. : 0x..;`
            let literal = body
                .rsplit(" 0x")
                .next()
                .and_then(|s| s.split(';').next())
                .context("literal")?;
            let flags = hex(literal, "").with_context(|| format!("literal flags in {body}"))? >> 28;
            let bit = |k: u64| flags >> k & 1 != 0;
            let mask = predicates(bit(3), bit(2), bit(1), bit(0));
            let form = r.form(format!("{} {mask:#x}", r.form.context("form")?), NZCV)?;
            r.rows[first].sets |= form;
        }
        // a statement that computes something needs every input of its instruction
        let line = &r.rows[first..];
        let named = line.iter().fold(0, |m, r| m | r.names);
        let base = r.base.iter().filter(|b| b.0 & named != 0);
        let missing = r.facts.reads & !base.fold(named, |m, b| m | b.1);
        ensure!(
            missing == 0
                || r.facts.flow == Flow::Ret
                || r.facts.flow == Flow::Next && line.iter().all(|r| r.sets == 0) && registers_only,
            "at {at:#x} the statement leaves out {missing:#x}"
        );
        ensure!(
            r.temps.contains(&"fa_") == r.temps.contains(&"fb_"),
            "at {at:#x} half of a comparison"
        );
        falls = r.live.then(|| r.rows.len() - 1);
        let after = at + if split_lines { 4 * group as u64 } else { 4 };
        instructions += if split_lines { group } else { 1 };
        expected = Some(after);
        leaves(&r, at, after, falls.is_some())?;
        let calls = r.rows[first..].iter().filter(|r| r.kind == rows::CALL);
        ensure!(
            calls.count() == usize::from(matches!(r.facts.flow, Flow::Call(_))),
            "at {at:#x} not one call"
        );
        // MSR sets a control register
        let to_memory = i.is_some_and(|i| {
            arm::stores(&i) && i.opcode != Opcode::MSR && !(private != 0 && whole(&i, private))
        });
        ensure!(
            !to_memory || writes_memory(&r.t) || r.exits.contains(&Exit::Trap),
            "at {at:#x} no store"
        );
        if r.exits.contains(&Exit::Trap) {
            let end = match r.facts.flow {
                Flow::Call(_) => bin.ends(after),
                // the code after the end stops too
                Flow::Next => {
                    bin.ends(after)
                        && bin
                            .word(after)
                            .and_then(arm::decode)
                            .is_none_or(|i| arm::facts(after, &i).flow == Flow::Stop)
                }
                _ => false,
            };
            // registers of features the program finds missing
            let system = i.is_some_and(|i| {
                matches!(
                    i.opcode,
                    Opcode::MRS | Opcode::MSR | Opcode::SYS(_) | Opcode::SYSL(_)
                )
            });
            // a jump table's index past its end is no case of the table
            let table = r.facts.flow == Flow::Indirect && r.t.contains(&Id("switch"));
            if i.is_none() || end || system || table {
                traps.push(at);
            } else {
                ensure!(r.facts.flow == Flow::Stop, "at {at:#x} the C stops");
            }
        }
        for n in last.remove(&origin).into_iter().flatten() {
            r.release(n);
        }
    }
    if let Some(k) = falls {
        r.ends(k)?;
    }
    for &(k, other, a) in &r.gotos {
        let to = *r
            .lines
            .get(&a)
            .with_context(|| format!("no line for {a:#x}"))? as u64;
        if other {
            r.rows[k].other = to
        } else {
            r.rows[k].next = to
        }
    }
    // The unwinder takes the pad of the call it returns to, and a longjmp goes where a setjmp call returned: a pad's own
    // handler is followed by those of the setjmp calls.
    let (setjmps, own): (Vec<(usize, u64)>, Vec<_>) =
        (r.resumes.iter()).partition(|h| r.saved.contains_key(&h.1));
    let after = |n: usize| setjmps.get(n).map_or(NONE, |h| h.0 as u64);
    for (n, h) in setjmps.iter().enumerate() {
        r.rows[h.0].other = after(n + 1);
    }
    for h in &own {
        r.rows[h.0].other = after(0);
    }
    for &(k, pad) in &r.guarded {
        let to = pad.map(|pad| own.iter().find(|h| h.1 == pad).map(|h| h.0 as u64));
        r.rows[k].other = to
            .unwrap_or(Some(after(0)))
            .with_context(|| format!("no handler for landing pad {pad:x?}"))?;
    }
    ensure!(
        r.resumes.iter().all(|h| r.rows[h.0].next != NONE),
        "a handler without a resume point"
    );
    for &(k, name) in &r.ahead {
        let to = *r
            .names
            .get(name)
            .with_context(|| format!("no line {name}"))? as u64;
        (r.rows[k].next, r.rows[k].other) = (to, to);
    }
    for &(k, at, from, to, loops) in &r.blocks {
        let to = match to {
            region::Exit::Label(l) => r.ats[r.names[l]] & !1,
            region::Exit::To(a) => a,
            region::Exit::On => from,
        };
        let said = r.rows[k].writes;
        let [writes, left] = stretch(bin, address, at, [from, to], loops, said | NZCV)?;
        r.rows[k].writes |= writes;
        r.left.push((from, left & REGISTERS));
    }
    let goes = |way: usize, a| r.goes(&r.ways[way], a);
    table::check(bin, &r.rows, &r.ats, &r.switches, goes)?;
    // an instruction that writes a register invalidates every form of it
    for (k, row) in r.rows.iter_mut().enumerate() {
        for (form, of, _) in r.base.iter().filter(|b| b.2.contains(&k)) {
            if row.writes & of != 0 {
                row.writes |= form;
            }
            if row.reads & of != 0 {
                row.reads |= form;
            }
        }
        // a value that is right is right up to a NaN too
        row.sets |= r
            .rough
            .iter()
            .filter(|r| row.sets & arm::low(r.0.0) != 0)
            .fold(0, |m, r| m | r.1);
    }
    // the forms that a later row reads, which are those a widening step has to set
    let mut live = vec![
        0;
        if r.widened.is_empty() {
            0
        } else {
            r.rows.len()
        }
    ];
    let after = |live: &[u128], row: &Row| {
        let next = [row.next, row.other].into_iter();
        next.fold(0, |m, t| m | live.get(t as usize).copied().unwrap_or(0))
    };
    loop {
        let before = live.clone();
        for (k, row) in r.rows.iter().enumerate().take(live.len()).rev() {
            live[k] = row.names | after(&live, row) & !row.writes;
        }
        if live == before {
            break;
        }
    }
    for &k in &r.widened {
        let row = &mut r.rows[k];
        let set = row.writes & after(&live, row);
        let of = r.rough.iter().filter(|r| set & r.1 != 0);
        row.names = of.fold(0, |m, r| m | arm::low(r.0.0));
        (row.reads, row.sets) = (row.names, set);
    }
    // row 0 stands for no row, and row 1 for what is there when the function is entered
    for row in &mut r.rows {
        for m in [
            &mut row.reads,
            &mut row.writes,
            &mut row.sets,
            &mut row.load,
            &mut row.store,
            &mut row.spoil,
            &mut row.direct,
            &mut row.to_local,
            &mut row.to_slot,
        ] {
            *m = halved(*m);
        }
        for t in [&mut row.next, &mut row.other] {
            *t = if *t == NONE { 0 } else { *t + 2 };
        }
    }
    r.rows.splice(0..0, [blank(rows::TRAP), entry()]);
    r.ats.splice(0..0, [0, address | 1]);
    r.calls.iter_mut().for_each(|c| c.0 += 2);
    Ok(Function {
        signature: format!("{} {name}({params})", if returns { "u64" } else { "void" }),
        name,
        args: typed_args,
        typed,
        returns,
        rows: r.rows,
        at: r.ats,
        calls: r.calls,
        guards: r.guards,
        instructions,
        traps,
        early: r.early,
        tables: r.tables,
        indexed: r.switches.len(),
        left: r.left,
        inserts: r.inserts,
        elided,
    })
}

// Registers of BANK that a plain load or store moves whole and the statement does not name: saves and restores left out,
// which `frame::keeps` has to find right.
fn unnamed(i: &Instruction, t: &[Token]) -> u128 {
    let banked = i.operands.iter().filter_map(moved);
    let left_out = banked.filter(|(_, n)| plain_access(i) && !t.contains(&Id(n)));
    left_out.fold(0, |all, (m, _)| all | m)
}

fn plain_access(i: &Instruction) -> bool {
    use Opcode::*;
    matches!(i.opcode, STP | STR | STUR | LDP | LDR | LDUR)
}

// The register of BANK an operand moves whole, and the name of its local.
fn moved(o: &Operand) -> Option<(u128, String)> {
    match *o {
        Operand::Register(SizeCode::X, n @ 19..=28) => Some((1 << n, format!("x{n}"))),
        Operand::SIMDRegister(SIMDSizeCode::D, n @ 8..=15) => {
            Some((1 << (32 + n), format!("v{n}")))
        }
        _ => None,
    }
}

// Whether the registers m are all an instruction moves.
fn whole(i: &Instruction, m: u128) -> bool {
    let data = if matches!(i.opcode, Opcode::STP) {
        2
    } else {
        1
    };
    let of = |o: &Operand| moved(o).is_some_and(|(r, _)| m & r != 0);
    i.operands[..data].iter().all(of)
}

// The registers a list of reloads from Ctx names, both halves of a vector register.
fn reloads(list: &str) -> Result<u128> {
    let mut all = 0;
    for part in list.split(", ").filter(|p| *p != "(void)0") {
        let n = |p: &str| part.strip_prefix(p)?.strip_suffix(')')?.parse::<u16>().ok();
        all |= match (n("GX("), n("GV("), part) {
            (Some(n @ 0..31), ..) => 1 << n,
            (_, Some(n @ 0..32), _) => vector(n),
            (.., "sp = c->sp") => 1 << 31,
            _ => {
                let (to, from) = part.split_once(" = ").context("reload")?;
                let m = register(to).context("reload")?;
                ensure!(
                    m >> 32 != 0
                        && from == format!("((f64x2)c->v[{}])[0]", m.trailing_zeros() - 32),
                    "reload {part}"
                );
                m
            }
        };
    }
    Ok(all)
}

// The register a store to Ctx names, both halves of a vector register.
fn stored(part: &str) -> Option<u128> {
    let n = |p: &str| part.strip_prefix(p)?.strip_suffix(')')?.parse::<u16>().ok();
    match (n("PX("), n("PV(")) {
        (Some(n @ 0..31), _) => Some(1 << n),
        (_, Some(n @ 0..32)) => Some(vector(n)),
        _ => {
            let v = part.strip_prefix("c->v[")?.split(']').next()?;
            let n = v.parse().ok()?;
            (part == format!("c->v[{n}] = (v128)(f64x2){{v{n}}}")).then(|| vector(n))
        }
    }
}

// The quotients whose uses are in straight-line code, by the line that uses them last.
fn quotients<'a>(lines: &[&'a str]) -> HashMap<*const u8, Vec<&'a str>> {
    // the last line, the labels before the first one, and whether there were no more before the last
    let mut found: HashMap<&str, (*const u8, usize, bool)> = HashMap::new();
    let mut labels = 0;
    for l in lines.iter().filter(|l| !l.starts_with("u64 ")) {
        labels += usize::from(l.contains(':'));
        for (at, _) in l.match_indices("num_") {
            let n = l[at..]
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next();
            let f = found
                .entry(n.unwrap_or(""))
                .or_insert((l.as_ptr(), labels, true));
            *f = (l.as_ptr(), f.1, f.2 && f.1 == labels);
        }
    }
    let mut last: HashMap<_, Vec<_>> = HashMap::new();
    for (n, (at, ..)) in found.into_iter().filter(|f| f.1.2) {
        last.entry(at).or_default().push(n);
    }
    last
}

// A scalar vector register and the width of the float in it.
pub type Scalar = (u16, u32);

// What a run of float instructions does that the C computes with its own operators: the scalars it reads and sets that are
// right only up to the bits of a NaN.
struct Floats {
    reads: Vec<Scalar>,
    sets: Vec<Scalar>,
}

// A float operand: a local, or lane 0 of a vector.
fn scalar(t: &[Token], lanes: &str) -> Option<String> {
    match t {
        [Id(n)] => Some((*n).to_owned()),
        [
            Punct(b'('),
            Punct(b'('),
            Id(l),
            Punct(b')'),
            Id(n),
            Punct(b')'),
            Punct(b'['),
            Num("0"),
            Punct(b']'),
        ] if *l == lanes => Some((*n).to_owned()),
        _ => None,
    }
}

fn vector_of(n: &str) -> Option<u16> {
    n.strip_prefix('v')?.parse().ok()
}

fn unguarded(t: &[Token]) -> Option<usize> {
    t.iter()
        .position(|t| matches!(t, Id(n) if n.starts_with("raw_f")))
}

// The same for one instruction without a guard, `vN = .. raw_fmul64(a, b) ..`
fn single(t: &[Token]) -> Result<Floats> {
    let at = unguarded(t).context("no operation without a guard")?;
    let ([Id(to), Punct(b'='), ..], [Id(f), Punct(b'('), operands @ ..]) = (t, &t[at..]) else {
        bail!("an operation without a guard")
    };
    let (lanes, width) = if f.ends_with("64") {
        ("f64x2", 64)
    } else {
        ("f32x4", 32)
    };
    let mut depth = 1;
    let end = operands.iter().position(|t| {
        depth += i32::from(*t == Punct(b'(')) - i32::from(*t == Punct(b')'));
        depth == 0
    });
    let operands = operands[..end.context("operands")?].split(|t| *t == Punct(b','));
    Ok(Floats {
        reads: operands
            .filter_map(|o| Some((vector_of(&scalar(o, lanes)?)?, width)))
            .collect(),
        sets: vec![(vector_of(to).context("float register")?, width)],
    })
}

// Reads `f64 fp_0 = a op b; ...`, then a test that some of the results are numbers around the assignments of registers, or
// the assignments alone. A result that is a number had numbers for operands, so a tested result vouches for all it was
// computed from: the C has the instructions' own values there, and runs the exact form otherwise.
fn floats(t: &[Token]) -> Result<Floats> {
    let (float, lanes, width) = match t.first() {
        Some(Id("f64")) => ("f64", "f64x2", 64),
        Some(Id("f32")) => ("f32", "f32x4", 32),
        _ => bail!("group"),
    };
    let scalar = |t: &[Token]| scalar(t, lanes);
    let index = |n: &str| n.strip_prefix("fp_").and_then(|n| n.parse::<usize>().ok());
    // the operands of each result, the tested results, and the result each register gets
    let (mut results, mut tested, mut out) = (Vec::new(), Vec::new(), Vec::new());
    // whether each instruction of the exact form goes without a guard
    let mut exact = Vec::new();
    for part in t.split(|t| matches!(t, Punct(b';'))) {
        match part {
            [Id(f), Id(n), Punct(b'='), rest @ ..]
                if *f == float && index(n) == Some(results.len()) =>
            {
                let at = rest
                    .iter()
                    .position(|t| matches!(t, Punct(b'+' | b'-' | b'*' | b'/')));
                let (a, b) = rest.split_at(at.context("float operation")?);
                let operands = scalar(a).zip(scalar(&b[1..]));
                results.push(operands.context("float operands")?);
            }
            [
                Id("if"),
                Punct(b'('),
                Id("__builtin_expect"),
                Punct(b'('),
                test @ ..,
            ] if tested.is_empty() && out.is_empty() => {
                let end = test
                    .iter()
                    .position(|t| *t == Punct(b','))
                    .context("guard")?;
                for pair in test[..end]
                    .split(|t| *t == Punct(b'&'))
                    .filter(|t| !t.is_empty())
                {
                    let [Id(test), Punct(b'('), Id(a), Punct(b')')] = pair else {
                        bail!("guard {pair:?}")
                    };
                    ensure!(*test == format!("fused{width}"), "a guard calls {test}");
                    tested.push(index(a).context("guard")?);
                }
                let first = test
                    .iter()
                    .position(|t| *t == Punct(b'{'))
                    .context("guard")?;
                out.push(&test[first + 1..]);
            }
            [Punct(b'}'), Id("else"), rest @ ..] => exact.push(unguarded(rest).is_some()),
            [Punct(b'}'), ..] | [] => {}
            _ if !exact.is_empty() => exact.push(unguarded(part).is_some()),
            _ => out.push(part),
        }
    }
    let mut sure = vec![false; results.len()];
    tested.iter().for_each(|&k| sure[k] = true);
    for k in (0..results.len()).rev() {
        for o in [&results[k].0, &results[k].1] {
            if let Some(j) = index(o).filter(|_| sure[k]) {
                sure[j] = true;
            }
        }
    }
    ensure!(
        exact.iter().zip(&sure).all(|(raw, sure)| !raw || !sure),
        "the exact form lacks a guard"
    );
    let mut sets = Vec::new();
    for part in out {
        let (n, k) = match part {
            [Id(n), Punct(b'='), Id(k)] => (n, k),
            [
                Id(n),
                Punct(b'='),
                Punct(b'('),
                Id("v128"),
                Punct(b')'),
                Punct(b'('),
                Id(l),
                Punct(b')'),
                Punct(b'{'),
                Id(k),
                Punct(b'}'),
            ] if *l == lanes => (n, k),
            _ => bail!("a group assigns {part:?}"),
        };
        let k = index(k).context("group result")?;
        if !*sure.get(k).context("group result")? {
            sets.push((vector_of(n).context("group register")?, width));
        }
    }
    // an operand of a result nobody vouches for may itself be right up to a NaN only, if no other result needs it
    let uses = |sound: bool| {
        let of = results.iter().zip(&sure).filter(move |r| *r.1 == sound);
        of.flat_map(|r| [&r.0.0, &r.0.1])
            .filter_map(|n| vector_of(n))
    };
    let exact: BTreeSet<u16> = uses(true).collect();
    let reads = uses(false)
        .filter(|n| !exact.contains(n))
        .map(|n| (n, width))
        .collect();
    Ok(Floats { reads, sets })
}

fn predicates(n: bool, z: bool, c: bool, v: bool) -> u16 {
    (0..16).fold(0, |m, k| {
        let r = match k >> 1 {
            0 => z,
            1 => c,
            2 => n,
            3 => v,
            4 => c && !z,
            5 => n == v,
            6 => n == v && !z,
            _ => true,
        };
        m | u16::from(if k & 1 != 0 && k != 15 { !r } else { r }) << k
    })
}

// The places the C goes after this line must be the instruction's.
fn leaves<B: Binary>(r: &Reader<B>, at: u64, after: u64, falls: bool) -> Result<()> {
    let trap = r.exits.contains(&Exit::Trap);
    let to = |a: u64| trap || r.exits.iter().any(|e| r.goes(e, a));
    let known = |allowed: &[u64]| {
        let one = |e: &Exit| *e == Exit::Trap || allowed.iter().any(|a| r.goes(e, *a));
        r.exits.iter().all(one)
    };
    let ok = match r.facts.flow {
        Flow::Next | Flow::Call(_) => known(&[after]) && (falls || to(after)),
        Flow::Jump(t) => known(&[t]) && !falls && to(t),
        Flow::Branch(t) => known(&[t, after]) && to(t) && (falls || to(after)),
        Flow::Ret => r.exits == [Exit::Return],
        Flow::Indirect => {
            !falls
                && r.exits
                    .iter()
                    .all(|e| matches!(e, Exit::Pointer | Exit::Trap))
        }
        Flow::Stop => !falls && r.exits == [Exit::Trap],
    };
    ensure!(
        ok,
        "at {at:#x} the C goes to {:x?}{}, the instruction is {:x?}",
        r.exits,
        if falls { " or on" } else { "" },
        r.facts.flow
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // code at 0x1000
    struct Code([u32; 2], Vec<Insert>);

    impl Binary for Code {
        fn word(&self, a: u64) -> Option<u32> {
            let k = a.checked_sub(0x1000)? / 4;
            self.0.get(usize::try_from(k).ok()?).copied()
        }

        fn pad(&self, _: u64) -> Option<u64> {
            None
        }

        fn is_pad(&self, _: u64) -> bool {
            false
        }

        fn names(&self, target: &Target, a: u64) -> bool {
            matches!(target, Target::Body(n) if hex(n, "f_") == Some(a))
        }

        fn setjmp(&self, _: u64) -> bool {
            false
        }

        fn ends(&self, _: u64) -> bool {
            false
        }

        fn inserts(&self) -> &[Insert] {
            &self.1
        }

        fn constant(&self, _: u64, _: u64) -> Option<&[u8]> {
            None
        }
    }

    #[test]
    fn resume_at_a_lists_next_entity() {
        let block = "{\n  u64 list_ = x0;\n  if (border_list == list_) { x8 = border_next; x19 = border_done; goto begun; }\n}\n";
        let insert =
            |before, text: &str| Insert::ordinary("resume".into(), 0x1000, before, text.into());
        let code = Code(
            [0xaa00_03f3, 0xd65f_03c0],
            vec![insert(true, block), insert(false, "begun: ")],
        );
        let text = format!(
            "void f_1000(Ctx *c) {{\nu64 x0 = c->x[0], x8 = 0, x19 = 0;\n{block}x19 = x0;\nbegun: return;\n}}"
        );
        function(&code, "(void)0", "", &text).unwrap();
        assert!(function(&code, "(void)0", "", &text.replace("x8 =", "x0 =")).is_err());
    }

    #[test]
    fn reads_only_known_shapes() {
        // an instruction, its C, and C that does something else
        let cases: [(u32, &str, &[&str]); 10] = [
            // mov x19, x0
            (
                0xaa00_03f3,
                "x19 = x0;",
                &[
                    "x19 = 0ull | x0; x0 += 8;",
                    "x19 = x0++;",
                    "x19 = (x0 = 5) + 1;",
                    "{u64 x19; x19 = x0;}",
                    "while (x0) x19 = x0;",
                    "x19 = x0; f_1000(c);",
                    "x19 = x0; x19 = x0;",
                    "x19 = 5;",
                    "TAIL(imp_free);",
                    "JUMP(x0)",
                    "x19 = x0; if (x0) PX(19);",
                    "x19 = x0; MEM(U64, x0, 0) = 0ull;",
                    "x19 = x0; c->tpidr = 5;",
                    "x19 = x0; __builtin_unreachable();",
                    "x19 = x0 /*; PX(19); */;",
                    "x19 = x0;}\nvoid f(Ctx *c) {",
                    "x19 = x0; // \\\nPX(19);",
                    "x19 = x0; // as the instruction",
                    "{ x19 = x0 + 0*'#'; x0 = 5;\n; }",
                    "x19 = x0 + 0*\"//\"[0]; x0 = 5;\n;",
                    "<% x19 = x0; %>",
                    "x19 = x0; add64(0, 0, 0, (u32 *)&x0);",
                    "x19 = x0; __atomic_add_fetch((volatile u64 *)M(x0), 1, __ATOMIC_SEQ_CST);",
                    "x19 = x0; add64(0, 0, 0, 1 ? &x0 : &x0);",
                    "x19 = x0;\n#define if(x) if (!(x))",
                    "x19 = x0;\n#define x19 x0",
                    "x19 = x0;\n#define BRANCH(b, ctx) guest_trap(c, 0)",
                ],
            ),
            // cmp w0, #6
            (
                0x7100_181f,
                "fa_ = (u32)x0; fb_ = 6u;",
                &["fb_ = 6u; add32((u32)x0, ~6u, 1, &nzcv);", "fa_ = (u32)x0;"],
            ),
            // add x2, x3, x4
            (
                0x8b04_0062,
                "x2 = x3 + x4;",
                &["x2 = x3 + x4; fa_ = x3; fb_ = x4;", "x2 = x3 + x3;"],
            ),
            // ldp x1, x2, [x1]
            (
                0xa940_0821,
                "{u64 a_ = x1; x1 = MEM(U64, a_, 0); x2 = MEM(U64, a_, 8);}",
                &["x1 = MEM(U64, x1, 0); x2 = MEM(U64, x1, 8);"],
            ),
            // bl 0x1000
            (
                0x9400_0000,
                "x30 = 0x1001004; CALL_RET( f_1000(c);, c->x[30] != 0x1001004) (void)0;",
                &[
                    "x30 = 0x1001008; CALL_RET( f_1000(c);, c->x[30] != 0x1001004) (void)0;",
                    "x30 = 0x1001004; CALL_RET( f_1000(c);, c->x[30] != 0x1001008) (void)0;",
                    "x30 = 0x1001004; CALL_RET( f_2000(c); f_1000(c);, c->x[30] != 0x1001004) (void)0;",
                    "x30 = 0x1001004; CALL_RET( f_2000(c);, c->x[30] != 0x1001004) (void)0;",
                    "x30 = 0x1001004;",
                    "x30 = 0x1001004; CALL_RET( f_1000(c);, c->x[30] != 0x1001004) (void)0; CALL_RET( f_1000(c);, c->x[30] != 0x1001004) (void)0;",
                ],
            ),
            // blr x5
            (
                0xd63f_00a0,
                "{u64 t_ = x5; x30 = 0x1001004; CALL_RET( guest_call(c, t_);, c->x[30] != 0x1001004) (void)0;}",
                &[
                    "{u64 t_ = 0; x30 = 0x1001004; CALL_RET( guest_call(c, t_);, c->x[30] != 0x1001004) (void)0;}",
                    "{u64 t_ = x5; x30 = 0x1001004;}",
                ],
            ),
            // str x20, [x1]
            (
                0xf900_0034,
                "MEM(U64, x1, 0) = x20;",
                &["(void)(x1 + x20);", "x19 = MEM(U64, x1, 0) == x20;"],
            ),
            (
                0xf900_0034,
                "if (!BORDER_STORE(U64, x1, 0, x20)) MEM(U64, x1, 0) = x20;",
                &[
                    "if (!BORDER_STORE(U32, x1, 0, x20)) MEM(U64, x1, 0) = x20;",
                    "if (!BORDER_STORE(U64, x1, 8, x20)) MEM(U64, x1, 0) = x20;",
                    "if (!BORDER_STORE(U64, x1, 0, x1)) MEM(U64, x1, 0) = x20;",
                ],
            ),
            // br x6
            (
                0xd61f_00c0,
                "JUMP(x6)",
                &[
                    "JUMP(0)",
                    "return;",
                    "{(void)(x6); guest_trap(c, 0x1001000);}",
                ],
            ),
            // dmb ish
            (
                0xd503_3bbf,
                "__atomic_thread_fence(__ATOMIC_SEQ_CST);",
                &[";"],
            ),
        ];
        for (word, right, wrong) in cases {
            let read = |c| {
                let text = format!("void f_1000(Ctx *c) {{\nu64 x0 = c->x[0];\n{c}\nreturn;\n}}");
                function(&Code([word, 0xd65f_03c0], vec![]), "(void)0", "", &text)
            };
            read(right).unwrap_or_else(|e| panic!("{right}: {e:#}"));
            for c in wrong {
                assert!(read(c).is_err(), "{c} for {right}");
            }
        }
    }
}
