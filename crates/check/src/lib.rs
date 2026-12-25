//! Reads the emitted C back and compares every statement with its Arm instruction: which registers it uses, whether it finds
//! their values where it looks, and where control goes next. `just prove rows` proves that a table `rows::check` accepts has
//! this property; that the table is the text's, and that a statement computes the right value from its registers, is
//! tested. Listed, not covered: registers the Arm code reads though its calling convention leaves them unset, and
//! instructions where the C stops. Counted, not covered: stores that could hit a saved register (`Breach` in Spec.lean).
pub mod arm;
pub mod frame;
#[macro_use]
pub mod proof;
mod region;
mod stray;
mod table;
mod text;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt, fs,
    path::{Path, PathBuf},
};

use anyhow::{Context, Result, bail, ensure};
use rayon::prelude::*;
use recomp::{Insert, Program};

use arm::{Flow, LINK, NZCV};
use frame::Lanes;
use proof::rows::{
    self, ARGUMENTS, BANK, CALL, Contract, ENTRY, FLOW, FP, FRAME, GPR, HANDLER, LOCALS, PAIR,
    PASSED, PLACE, RESULTS, RET, Row, SAVED, SP, TAIL, TOP,
};
use text::{Binary, Function, REGISTERS, Target};

struct Image<'a>(&'a Program<'a>, &'a [Insert]);

impl Binary for Image<'_> {
    fn word(&self, a: u64) -> Option<u32> {
        self.0.word(a)
    }

    fn pad(&self, call: u64) -> Option<u64> {
        let (_, &(end, pad)) = self.0.call_sites.range(..=call).next_back()?;
        (call < end).then_some(pad)
    }

    fn is_pad(&self, a: u64) -> bool {
        self.0.landing_pads.contains(&a)
    }

    fn names(&self, target: &Target, a: u64) -> bool {
        match target {
            Target::Body(n) => address(n) == Some(a),
            Target::Outside(n) => {
                if let Some(s) = n.strip_prefix("imp_") {
                    self.0.stubs.get(&a).is_some_and(|t| t == s)
                } else if let Some(s) = n.strip_prefix("hook_") {
                    self.0.names.get(s).is_some_and(|t| t.contains(&a))
                } else {
                    n.starts_with("w_") && address(n) == Some(a)
                }
            }
            Target::Pointer => false,
        }
    }

    fn setjmp(&self, a: u64) -> bool {
        self.0.setjmp.contains(&a)
    }

    fn ends(&self, a: u64) -> bool {
        let last = self.0.symbols.range(..a).next_back();
        last.is_some_and(|(_, &end)| end == a)
    }

    fn inserts(&self) -> &[Insert] {
        self.1
    }

    fn constant(&self, a: u64, len: u64) -> Option<&[u8]> {
        self.0.constant(a, len)
    }
}

fn address(name: &str) -> Option<u64> {
    u64::from_str_radix(name.rsplit('_').next()?, 16).ok()
}

// What the runtime functions below read; the others may read every argument, and leave by an exception.
fn outside(name: &str) -> (Contract, bool) {
    let name = name.strip_prefix("imp_").unwrap_or(name);
    let read = match name {
        "__errno_location" | "sched_yield" | "getpagesize" | "rand" | "abort" => 0,
        "strlen"
        | "free"
        | "malloc"
        | "pthread_mutex_lock"
        | "pthread_mutex_unlock"
        | "close"
        | "strdup"
        | "atoi" => 0x1,
        "strcmp" | "strnlen" | "strchr" | "strrchr" | "strstr" | "strcpy" | "strcat" | "calloc"
        | "realloc" | "munmap" | "clock_gettime" => 0x3,
        "memcpy" | "memmove" | "memset" | "memcmp" | "bcmp" | "memchr" | "strncmp" | "strncpy"
        | "posix_memalign" | "read" | "write" => 0x7,
        "sin" | "cos" | "tan" | "sqrt" | "exp" | "log" | "floor" | "ceil" | "sinf" | "cosf"
        | "sqrtf" | "expf" | "logf" => 1 << 32 | 1 << 64,
        "pow" | "atan2" | "fmod" | "powf" | "atan2f" => 0x3 << 32 | 0x3 << 64,
        _ => rows::ARGUMENTS,
    };
    let throws = read == rows::ARGUMENTS;
    let never = matches!(
        name,
        "abort"
            | "exit"
            | "_exit"
            | "_Exit"
            | "quick_exit"
            | "pthread_exit"
            | "__assert_fail"
            | "__stack_chk_fail"
            | "__fortify_fail"
            | "longjmp"
            | "_longjmp"
            | "siglongjmp"
            | "__longjmp_chk"
    );
    let contract = Contract {
        never: u64::from(never),
        inn: read | rows::SAVED & !BANK,
        ..POINTER
    };
    (contract, throws)
}

// Assumed never to return: it ends in a jump to a landing pad. GCC gives it an ordinary return too, behind a test of a
// register it has just set to 1; the check stops there as at a trap.
const UNWINDER: &str = "_Unwind_Resume";

type Read = (String, Result<Function>);

// An emitted function: its name, the registers `RA` and `RP` reload, the text from the head to the closing brace, and
// the ordinary entry of a typed leaf, which follows it.
struct Source<'a> {
    name: &'a str,
    saved: &'a str,
    pads: &'a str,
    text: &'a str,
    entry: &'a str,
}

// whether a line declares a function and does nothing else
fn declares(line: &str) -> bool {
    let line = line.strip_prefix("__attribute__((hot)) ").unwrap_or(line);
    let name = line
        .strip_prefix("void ")
        .and_then(|l| l.strip_suffix("(Ctx *);"));
    name.is_some_and(|n| n.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
}

// The functions of an emitted file. Anything else in it must be a declaration.
fn split(text: &str) -> Result<Vec<Source<'_>>> {
    let mut out = Vec::<Source>::new();
    let mut rest = text;
    loop {
        let at = rest.find("#define RA ");
        for line in rest[..at.unwrap_or(rest.len())].lines() {
            match out.last_mut() {
                Some(f) if f.name.starts_with("leaf_") && f.entry.is_empty() => f.entry = line,
                _ => ensure!(
                    matches!(
                        line,
                        "" | "#include \"rt.h\""
                            | "#ifdef __cplusplus"
                            | "#endif"
                            | "extern \"C\" {"
                            | "}"
                    ) || declares(line),
                    "text outside functions: {line}"
                ),
            }
        }
        let Some(at) = at else {
            break;
        };
        let body = &rest[at + 11..];
        let end = body.find("\n#undef RA").context("no #undef RA")?;
        let (saved, mut text) = body[..end].split_once('\n').context("reloads")?;
        let mut pads = "";
        if let Some(rest) = text.strip_prefix("#define RP ") {
            (pads, text) = rest.split_once('\n').context("reloads")?;
            text = text.strip_suffix("\n#undef RP").context("no #undef RP")?;
        }
        let head = text.lines().next().context("head")?;
        let name = head
            .split_once("(Ctx *c")
            .and_then(|h| h.0.rsplit(' ').next())
            .context("name")?;
        out.push(Source {
            name,
            saved,
            pads,
            text,
            entry: "",
        });
        rest = &body[end + "\n#undef RA\n".len()..];
    }
    Ok(out)
}

// The functions of one emitted file, named by their C names; copies private to a file carry its name.
fn file(image: &Image, path: &Path) -> Result<Vec<Read>> {
    let text = fs::read_to_string(path)?;
    let stem = path
        .file_stem()
        .context("file name")?
        .to_string_lossy()
        .into_owned();
    let mut out = Vec::new();
    for s in split(&text)? {
        let mut f = text::function(image, s.saved, s.pads, s.text);
        if let Ok(f) = &mut f {
            // what no path reaches, whatever the calls do
            let seen = reach(&f.rows, &[POINTER], false).0;
            let kept: Vec<usize> = (0..seen.len()).filter(|&k| seen[k]).collect();
            f.calls.retain(|c| seen[c.0]);
            for c in &mut f.calls {
                c.0 = kept.partition_point(|&k| k < c.0);
                if let Target::Body(n) = &mut c.1 {
                    *n = scoped(n, &stem);
                }
            }
            f.guards.iter_mut().for_each(|n| *n = scoped(n, &stem));
            prune(&mut f.rows, &mut f.at, &seen);
            f.rows = f.rows[..kept.len()].to_vec();
            f.at.truncate(kept.len());
        }
        out.push((scoped(s.name, &stem), f));
        if s.name.starts_with("leaf_") {
            let a = address(s.name).context("name")?;
            out.push((format!("f_{a:x}"), entry(&s, a)));
        }
    }
    Ok(out)
}

fn scoped(name: &str, file: &str) -> String {
    match name.starts_with("inline_") || name.starts_with("plain_") {
        true => format!("{file}:{name}"),
        false => name.to_owned(),
    }
}

fn entry(s: &Source, a: u64) -> Result<Function> {
    let (name, head) = (s.name, s.text.lines().next().context("head")?);
    let params = head
        .split_once('(')
        .context("leaf")?
        .1
        .trim_end_matches(") {");
    let returns = head.starts_with("u64 ");
    let mut arguments = String::from("c");
    for p in params.split(", ").skip(1) {
        let (ty, r) = p.split_once(' ').context("leaf")?;
        let n = &r[1..];
        arguments += &match (ty, &r[..1]) {
            ("u64", "x") => format!(", c->x[{n}]"),
            ("f64", "v") => format!(", ((f64x2)c->v[{n}])[0]"),
            ("v128", "v") => format!(", c->v[{n}]"),
            _ => bail!("leaf parameter {p}"),
        };
    }
    let result = if returns { "c->x[0] = " } else { "" };
    ensure!(
        s.entry == format!("void f_{a:x}(Ctx *c) {{ {result}{name}({arguments}); }}"),
        "leaf entry"
    );
    let call = Row {
        next: 3,
        to_slot: u128::from(returns),
        ..text::blank(rows::CALL)
    };
    Ok(Function {
        name: format!("f_{a:x}"),
        args: 0,
        signature: String::new(),
        typed: false,
        returns: false,
        rows: vec![
            text::blank(rows::TRAP),
            text::entry(),
            call,
            text::blank(rows::RET),
        ],
        at: vec![0, a | 1, a | 1, a | 1],
        calls: vec![(2, Target::Body(name.to_owned()), String::new())],
        guards: Vec::new(),
        instructions: 0,
        traps: Vec::new(),
        early: false,
        tables: 0,
        indexed: 0,
        left: Vec::new(),
        inserts: Vec::new(),
        elided: BTreeMap::new(),
    })
}

fn callee(contracts: &[Contract], r: &Row) -> Contract {
    contracts[r.callee as usize]
}

// The checker's own conditions on one row and one contract, to tell functions apart before the final check.
// a handler's condition holds for every slot
#[allow(clippy::bad_bit_mask)]
fn row_ok(r: Row, next: Row, other: Row, own: Contract, callee: Contract) -> bool {
    row!(r, next, other, own, callee);
    true
}

fn contract_ok(c: Contract, k: u64, entry: Row) -> bool {
    contract!(c, k, entry)
}

const POINTER: Contract = Contract {
    entry: 0,
    kind: 2,
    never: 0,
    early: 0,
    inn: rows::ARGUMENTS,
    out: PASSED,
    args: 0,
    ret: 0,
    keeps: SAVED,
    unset: 0,
    undef: 0,
    saves: 0,
    part: 0,
    lands: 0,
    quiet: 0,
    x19: 0,
    x20: 0,
    x21: 0,
    x22: 0,
    x23: 0,
    x24: 0,
    x25: 0,
    x26: 0,
    x27: 0,
    x28: 0,
    d8: 0,
    d9: 0,
    d10: 0,
    d11: 0,
    d12: 0,
    d13: 0,
    d14: 0,
    d15: 0,
};

macro_rules! set_home {
    (($c:ident, $homes:ident), $home:ident, $bit:literal) => {{
        $c.$home = $homes.get(&$bit).copied().map_or(0, frame::place);
        true
    }};
}

macro_rules! struck {
    (($r:ident, $c:ident, $puts:ident, $all:ident), $home:ident, $bit:literal) => {{
        if $c.$home + 8 > $r.low && $r.high > $c.$home && $puts & $bit == 0 {
            $all |= $bit << PAIR;
        }
        true
    }};
}

// What a row's certificate says of the frame: a to d, and bank.
type Certificate = [u64; 5];

fn meet(a: Certificate, b: Certificate) -> Certificate {
    let one = |a: u64, b: u64| match (a, b) {
        (u64::MAX, x) | (x, u64::MAX) => x,
        _ if a == b => a,
        _ => 0,
    };
    let [p, q, r, s, bank] = b;
    [
        one(a[0], p),
        one(a[1], q),
        one(a[2], r),
        one(a[3], s),
        a[4] & bank,
    ]
}

// The frame after a row that loses the pointers in `lost` and at most leaves `held` as they were at the entry.
fn onward(r: &Row, lanes: &Lanes, lost: u64, held: u64) -> Certificate {
    let writes = r.writes as u64;
    let moves = r.moves & LOCALS | r.moves >> PAIR & LOCALS;
    let mut all = [r.a, r.b, r.c, r.d, 0];
    for p in all.iter_mut().filter(|p| **p != u64::MAX) {
        if *p & GPR & (writes | lost) != 0 {
            *p = 0;
        }
    }
    if r.made != 0
        && let Some(lane) = lanes[(r.made & GPR).trailing_zeros() as usize]
    {
        all[usize::from(lane)] = r.made;
    }
    let bank = r.bank & LOCALS & !writes | moves & writes;
    all[4] = bank & held | r.bank & LOCALS << PAIR | (moves & !writes) << PAIR;
    all
}

// The largest certificate that satisfies the rows, given that of the entry. The checker trusts nothing here.
fn solve(f: &mut [Row], own: &Contract, contracts: &[Contract], lanes: &Lanes, first: Certificate) {
    loop {
        certify(f, own, contracts, lanes, first);
        // an operand whose place no field has carried there is at an unknown one
        let lost =
            |r: &&mut Row| r.base != 0 && r.moves == 0 && ![r.a, r.b, r.c, r.d].contains(&r.base);
        let mut more = false;
        for r in f.iter_mut().filter(lost) {
            (r.base, r.made, r.low, r.high, more) = (0, 0, 0, 0, true);
        }
        if !more {
            break;
        }
    }
}

fn certify(
    f: &mut [Row],
    own: &Contract,
    contracts: &[Contract],
    lanes: &Lanes,
    first: Certificate,
) {
    for r in f.iter_mut() {
        (r.local, r.slot, r.kept, r.old) = (!0, !0, !0, !0);
        [r.a, r.b, r.c, r.d, r.bank] = [u64::MAX; 5];
    }
    let idle = u128::from(own.undef & first[4]);
    (f[1].local, f[1].slot) = (own.args | idle | own.unset, own.inn | idle | own.unset);
    f[1].old = if own.early == 1 { !0 } else { 0 };
    [f[1].a, f[1].b, f[1].c, f[1].d, f[1].bank] = first;
    let lead = |f: &mut [Row], t: u64, [local, slot, kept, old]: [u128; 4], p: Certificate| {
        let n = &mut f[t as usize];
        let bank = [n.a, n.b, n.c, n.d, n.bank];
        let before = ([n.local, n.slot, n.kept, n.old], bank);
        let places = meet(bank, p);
        let idle = u128::from(own.undef & places[4]);
        let mask = [
            n.local & (local | idle),
            n.slot & (slot | idle),
            n.kept & kept,
            n.old & old,
        ];
        [n.local, n.slot, n.kept, n.old] = mask;
        [n.a, n.b, n.c, n.d, n.bank] = places;
        (t != 0 && before != (mask, places), places[4] != bank[4])
    };
    let handler = |local| [local, !0, !0, !0];
    let (mut due, mut next, mut again) = (vec![true; f.len()], 1, false);
    due[0] = false;
    loop {
        while let Some(k) = frame::sweep(&mut due, &mut next) {
            // what a row stores to is no save afterwards, nor does it have to be before
            let mut r = f[k];
            if r.low < r.high {
                let puts = (r.moves & LOCALS | r.moves >> PAIR & LOCALS) & !(r.writes as u64);
                let mut all = 0;
                let _ = homes!(struck, (r, own, puts, all));
                r.bank &= !all;
                f[k].bank = r.bank;
            }
            after!(r, own, loaded, local, slot, kept, old);
            let _ = loaded;
            let mut lead = |t: u64, m: [u128; 4], p: Certificate| {
                let (changed, less) = lead(f, t, m, p);
                due[t as usize] |= changed;
                again |= changed && less && own.undef != 0;
            };
            match r.kind {
                rows::FLOW => {
                    let places = onward(&r, lanes, 0, !0);
                    lead(r.next, [local, slot, kept, old], places);
                    lead(r.other, [local, slot, kept, old], places);
                }
                rows::CALL => {
                    let c = callee(contracts, &r);
                    let keeps = c.keeps as u64;
                    let places = onward(&r, lanes, !(keeps & SAVED as u64), keeps);
                    // what no exception leaves needs no landing pad
                    let pad = if c.quiet == 1 { [u64::MAX; 5] } else { places };
                    lead(r.other, handler(local & (c.keeps | !BANK)), pad);
                    if c.never == 0 {
                        let local = local & (c.keeps | FRAME) | r.to_local | r.unset;
                        let left = |m| (m | BANK & !c.keeps) & c.out | r.to_slot;
                        lead(r.next, [local, left(slot) | r.unset, left(kept), 0], places);
                    }
                }
                rows::HANDLER => {
                    lead(r.other, handler(r.local), onward(&r, lanes, 0, !0));
                    let set = (PASSED | BANK) & !r.to_local;
                    let places = match r.to_local {
                        0 => onward(&r, lanes, !(SP | FP), !own.saves),
                        _ => onward(&r, lanes, !(SAVED as u64), !0),
                    };
                    let local = r.local & (FRAME | r.to_local);
                    lead(r.next, [local, set, set, 0], places);
                }
                _ => {}
            }
        }
        // a landing pad that only such calls have is a row all the same
        let found = |r: &&Row| r.a != u64::MAX;
        let mut calls = f[1..].iter().filter(found).filter(|r| r.kind == CALL);
        let pad = calls.find(|r| r.other != 0 && f[r.other as usize].a == u64::MAX);
        if let Some(&r) = pad {
            let keeps = callee(contracts, &r).keeps as u64;
            let places = onward(&r, lanes, !(keeps & SAVED as u64), keeps);
            lead(f, r.other, [!0; 4], places);
            due[r.other as usize] = true;
        } else if std::mem::take(&mut again) {
            // what follows from being the caller's still falls with it
            due[1..].fill(true);
        } else {
            break;
        }
    }
    for r in f.iter_mut() {
        for p in [&mut r.a, &mut r.b, &mut r.c, &mut r.d] {
            if *p == u64::MAX {
                *p = 0;
            }
        }
        r.bank &= LOCALS | LOCALS << PAIR;
    }
}

const ALL: u128 = REGISTERS | NZCV;
// BANK and the upper halves of v8-v15: where the Arm code decides whether the value at an entry is read
const TRACKED: u128 = BANK | 0xff00 << 64;

// Who goes by AAPCS64, which leaves every register but those of ARGUMENTS and BANK unset at an entry and those of PASSED and
// BANK after a call. Two functions without unwind information, which are written in assembly, may agree on more.
struct Abi {
    // functions whose address is taken
    addressed: Vec<bool>,
    // compiled functions and outside code
    compiled: Vec<bool>,
    // compiled functions that begin there, and are not the rest of one
    begins: Vec<bool>,
    // setjmp, if the program has its own, which saves registers its caller may not know
    saves: Vec<bool>,
}

impl Abi {
    // The registers that are unset after a call, unless the callee leaves them alone.
    fn unset(&self, r: &Row, callee: &Contract) -> u128 {
        let own = self.compiled[r.owner as usize] || self.compiled[r.callee as usize];
        if own {
            ALL & !(PASSED | BANK | callee.keeps)
        } else {
            0
        }
    }
}

// What the frame analysis says of a function's registers of BANK.
#[derive(Default)]
struct Saves {
    // by row, in order: those a save reads or a restore loads, whose value means nothing to the function
    own: Vec<(u32, u128)>,
    // all it saves
    all: u128,
    lanes: Lanes,
    // by row, those the C saves itself
    made: Vec<(u32, u128)>,
    // up to where it reads its caller's frame
    stack: i32,
    reached: frame::Reached,
}

// What a function needs, given what the callees need and what its own callers need kept.
struct Demand {
    // slots at its entry
    inn: u128,
    // slots each callee must keep
    outs: Vec<(u64, u128)>,
    // registers it reads though they are unset at its entry or after a call: the row there, that of the call, and which.
    // A compiler does so in a choice whose outcome cannot depend on them.
    unset: Vec<(usize, usize, u128)>,
    // registers it takes from Ctx at a row without a use for them
    spare: Vec<(usize, u128)>,
}

impl Demand {
    // The registers of BANK it finds unset at its entry, and has to leave as they are.
    fn undef(&self, own: &Contract) -> u64 {
        let entry = self.unset.iter().filter(|u| u.0 == 1);
        entry.fold(0, |m, u| m | u.2 & BANK & own.keeps) as u64
    }

    // Names the others where nothing has set them: in the contract and in the rows of the calls.
    fn name(&self, f: &mut [Row], contracts: &mut [Contract]) {
        let id = f[1].owner as usize;
        contracts[id].undef = self.undef(&contracts[id]);
        contracts[id].unset = 0;
        f.iter_mut().for_each(|r| r.unset = 0);
        for &(k, call, m) in &self.unset {
            match k {
                1 => contracts[id].unset |= m & !BANK,
                _ => f[call].unset |= m,
            }
        }
    }
}

// The registers of BANK a row moves.
fn moved(r: &Row) -> u128 {
    u128::from(r.moves & LOCALS | r.moves >> PAIR & LOCALS)
}

// What it only saves it has no use for.
fn uses(r: &Row) -> u128 {
    r.reads & !(moved(r) & !r.writes)
}

// The rows that reload all registers where control comes back from the unwinder or a longjmp.
fn resumes(f: &[Row]) -> BTreeSet<u64> {
    let handlers = f.iter().filter(|r| r.kind == rows::HANDLER);
    handlers.map(|r| r.next).collect()
}

fn demand(f: &[Row], own: &Contract, contracts: &[Contract], abi: &Abi, saves: &Saves) -> Demand {
    // before each row: locals needed, slots needed, slots that must be kept, and registers of TRACKED that the Arm code
    // goes on to read, itself or in what it calls or returns to
    let mut need = vec![[0u128; 4]; f.len()];
    let begins = abi.begins[f[1].owner as usize];
    // what is left in Ctx of a register that is not kept is right by itself
    let given = BANK & !own.keeps;
    let back = |need: &[[u128; 4]], r: &Row| {
        let c = callee(contracts, r);
        match c.never {
            1 => [0; 4],
            _ => need[r.next as usize].map(|m| m & !abi.unset(r, &c)),
        }
    };
    let after = |need: &[[u128; 4]], r: &Row| match r.kind {
        rows::FLOW => {
            let (a, b) = (need[r.next as usize], need[r.other as usize]);
            [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
        }
        rows::CALL => {
            let (c, next) = (callee(contracts, r), back(need, r));
            let less = !(r.to_slot | BANK & !c.keeps);
            let handler = need[r.other as usize];
            [
                next[0] & !r.to_local | c.args & r.direct | handler[0],
                next[1] & less | c.inn | c.args & !r.direct,
                next[2] & less,
                next[3] & c.keeps | c.inn & TRACKED | handler[3],
            ]
        }
        rows::RET => [
            own.ret,
            own.out & given,
            own.out & !given,
            own.out & TRACKED,
        ],
        rows::HANDLER => {
            let (next, other) = (need[r.next as usize], need[r.other as usize]);
            let pad = |k: usize| next[k] & r.to_local | other[k];
            [pad(0), 0, 0, pad(3)]
        }
        rows::TAIL => {
            let c = callee(contracts, r);
            let slots = c.inn | own.out & given & c.keeps;
            [0, slots, own.out & !given, (c.inn | own.out) & TRACKED]
        }
        _ => [0; 4],
    };
    // a value brought back from the frame is that of the entry
    let mut asked;
    let resumes = resumes(f);
    let mut spare = Vec::new();
    loop {
        let mut changed = false;
        asked = 0;
        spare.clear();
        let mut own = saves.own.iter().rev().peekable();
        for (k, r) in f.iter().enumerate().skip(1).rev() {
            let [local, slot, kept, read] = after(&need, r);
            let mine = own.next_if(|s| s.0 as usize == k).map_or(0, |s| s.1);
            asked |= read & mine & r.writes;
            let reads = uses(r) & TRACKED & !(mine | if begins { saves.all } else { 0 });
            let local = (local | r.store & (slot | kept)) & !r.sets | r.names;
            if r.load & !local != 0 && !resumes.contains(&(k as u64)) {
                spare.push((k, r.load & !local));
            }
            let less = !(r.writes | r.store);
            let before = [
                local & !r.load,
                slot & less | local & r.load,
                kept & less,
                read & !r.writes | reads,
            ];
            changed |= need[k] != before;
            need[k] = before;
        }
        if !changed {
            break;
        }
    }
    asked |= need[1][3];
    let mut found = Demand {
        inn: need[1][1],
        outs: Vec::new(),
        unset: Vec::new(),
        spare,
    };
    let mut open = |k: usize, call: usize, locals: u128, slots: u128| {
        let [local, slot, kept, _] = need[k];
        // a slot it only passes on is as right as its caller's
        let slot = if k == 1 { slot } else { slot | kept };
        let m = local & locals | slot & slots;
        if m != 0 {
            found.unset.push((k, call, m));
        }
    };
    // what neither AAPCS64 nor the caller gives a value: of TRACKED, what the Arm code has no use for
    let stray = ALL & !(ARGUMENTS | BANK);
    let idle = TRACKED & !asked;
    if abi.saves[f[1].owner as usize] {
        open(1, 0, 0, BANK);
        found.inn &= !BANK;
    } else if abi.addressed[f[1].owner as usize] {
        open(1, 0, stray | idle, stray);
        found.inn &= !ALL | ARGUMENTS | BANK;
    } else {
        let none = if begins { stray & REGISTERS } else { 0 };
        open(1, 0, none | idle, 0);
    }
    for (k, r) in f.iter().enumerate().filter(|(_, r)| r.kind == CALL) {
        let c = callee(contracts, r);
        if c.never == 0 {
            let m = abi.unset(r, &c);
            open(r.next as usize, k, m, m);
        }
    }
    for r in f.iter().filter(|r| r.callee != 0) {
        let m = match r.kind {
            rows::TAIL => own.out,
            _ => {
                let next = back(&need, r);
                next[1] | next[2]
            }
        };
        found.outs.push((r.callee, m & !r.to_slot));
    }
    found
}

// The registers a function takes from its caller: those the Arm code, or what it calls, reads before it writes them. After
// a call of compiled code only what that restores still holds something of the caller's.
fn takes(f: &[Row], takes: &[u128], contracts: &[Contract], abi: &Abi) -> u128 {
    let mut need = vec![0u128; f.len()];
    loop {
        let mut changed = false;
        for (k, r) in f.iter().enumerate().skip(1).rev() {
            let (next, other) = (need[r.next as usize], need[r.other as usize]);
            let after = match r.kind {
                rows::FLOW => next | other,
                rows::CALL => {
                    let c = callee(contracts, r);
                    let left = match (c.never, abi.unset(r, &c)) {
                        (1, _) => 0,
                        (_, 0) => next,
                        _ => next & c.keeps & SAVED,
                    };
                    takes[r.callee as usize] | left | other
                }
                rows::HANDLER => next & SAVED | other,
                rows::TAIL => takes[r.callee as usize],
                _ => 0,
            };
            let before = uses(r) | after & !r.writes;
            changed |= need[k] != before;
            need[k] = before;
        }
        if !changed {
            return need[1];
        }
    }
}

// The rows control can reach, and whether the function can return.
fn reach(f: &[Row], contracts: &[Contract], unwinder: bool) -> (Vec<bool>, bool) {
    let (mut seen, mut work, mut returns) = (vec![false; f.len()], vec![1u64], false);
    while let Some(k) = work.pop() {
        if std::mem::replace(&mut seen[k as usize], true) {
            continue;
        }
        let r = &f[k as usize];
        match r.kind {
            rows::FLOW | rows::HANDLER => work.extend([r.next, r.other]),
            rows::CALL => {
                work.push(r.other);
                if callee(contracts, r).never == 0 {
                    work.push(r.next);
                }
            }
            rows::RET => returns = true,
            rows::TAIL => {
                returns |= if r.callee == 0 {
                    !unwinder
                } else {
                    callee(contracts, r).never == 0
                }
            }
            _ => {}
        }
    }
    seen[0] = true;
    (seen, returns)
}

// Moves the seen rows together and returns how many there are.
fn prune(f: &mut [Row], at: &mut [u64], seen: &[bool]) -> usize {
    let (mut index, mut n) = (vec![0; f.len()], 0);
    for k in (0..f.len()).filter(|&k| seen[k]) {
        (index[k], f[n], at[n]) = (n as u64, f[k], at[k]);
        n += 1;
    }
    for r in &mut f[..n] {
        for t in [&mut r.next, &mut r.other] {
            *t = index[*t as usize];
        }
    }
    n
}

// the names of registers, without the other forms of flags
fn registers(m: u128) -> String {
    let name = |k: u32| match k {
        31 => "sp".into(),
        0..32 => format!("x{k}"),
        32..64 => format!("d{}", k - 32),
        64..96 => format!("v{}.hi", k - 64),
        _ => "nzcv".into(),
    };
    (0..97)
        .filter(|k| m >> k & 1 != 0)
        .map(name)
        .collect::<Vec<String>>()
        .join(" ")
}

// The first condition of `rows::row` a rejected row fails, for the report.
fn why(r: &Row, own: &Contract, c: &Contract) -> String {
    after!(r, own, loaded, local, slot, kept, old);
    let given = BANK & !own.keeps;
    let (writes, saved) = (r.writes as u64, r.bank >> PAIR & LOCALS);
    let (one, two) = (r.moves & LOCALS, r.moves >> PAIR & LOCALS);
    let (moves, second) = (one | two, r.low + 8);
    let puts = moves & !writes;
    let rest = saved & !puts;
    let held = u128::from(r.bank & LOCALS & !writes | moves & writes);
    let mut checks = vec![
        (
            "names a register the instruction does not read:",
            r.names & !r.reads,
        ),
        ("reads a stale local:", r.names & !loaded),
        (
            "assigns a register the instruction does not write:",
            r.sets & !r.writes,
        ),
        (
            "saves a register that is not its caller's any more:",
            u128::from(puts & !r.bank),
        ),
        (
            "restores from a place that lost what was saved there:",
            u128::from(moves & writes & !saved),
        ),
    ];
    match r.kind {
        rows::CALL | rows::TAIL => {
            checks.push((
                "callee reads a stale slot:",
                (c.inn | c.args & !r.direct) & !(slot & !u128::from(own.undef & !c.undef)),
            ));
            checks.push(("passes a stale local:", c.args & r.direct & !local));
            if r.kind == rows::TAIL {
                checks.push((
                    "tail call loses a slot its caller reads:",
                    own.out & !((kept & !given | (slot | BANK & !c.keeps) & given) & c.out),
                ));
                if c.part == 0 && !(r.callee == 0 && own.lands == 1) {
                    checks.push(("jumps away without restoring:", own.keeps & BANK & !held));
                }
            }
        }
        rows::RET => {
            let kept = (kept | old & own.keeps & SAVED & !BANK) & !given | slot & given;
            checks.push(("returns with a stale slot:", own.out & !kept));
            checks.push(("returns a stale local:", own.ret & !local));
            checks.push(("returns without restoring:", own.keeps & BANK & !held));
        }
        _ => {}
    }
    checks.into_iter().find(|c| c.1 != 0).map_or_else(
        || match r.kind {
            text::END => "goes on without code".to_owned(),
            // a store to a register's place, or a pointer the next row does not find
            _ if r.base == 0 => "loses track of its frame".to_owned(),
            _ if !homes!(home, (r, own, one, two, rest, second)) => {
                "stores to where a register is saved".to_owned()
            }
            k => format!("kind {k} row"),
        },
        |(s, m)| format!("{s} {}", registers(m)),
    )
}

fn files(out: &Path) -> Result<Vec<PathBuf>> {
    let mut files: Vec<_> = fs::read_dir(out)?
        .map(|e| Ok(e?.path()))
        .collect::<Result<_>>()?;
    files.retain(|f| {
        f.file_name()
            .and_then(|n| n.to_str())
            .and_then(|n| n.strip_prefix('f')?.strip_suffix(".c"))
            .is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit()))
    });
    files.sort();
    Ok(files)
}

// The rows of one function, a part of the table of all.
struct Body<'a> {
    id: usize,
    start: usize,
    rows: &'a mut [Row],
    at: &'a mut [u64],
    elided: BTreeMap<u64, u128>,
    saves: Saves,
    // whether a rule's block stands for some of its Arm code, and may read less
    edited: bool,
}

// What dispatch.c holds pointers to.
struct Pointers<'a> {
    table: BTreeMap<u64, &'a str>,
    // functions a runtime wrapper gets
    wrapped: HashSet<&'a str>,
    // addresses the runtime takes itself
    taken: Vec<u64>,
}

// Each entry of the dispatch table must name the function at its address: directly, or through a group function whose
// case jumps to it. That guest_find finds an entry is the theorem of `just prove table` over the same text; nothing here
// looks at it.
fn pointers<'a>(image: &Image, dispatch: &'a str) -> Result<Pointers<'a>> {
    let mut groups: HashMap<&str, Vec<&str>> = HashMap::new();
    let (mut group, mut table) = ("", BTreeMap::new());
    let (mut wrapped, mut taken) = (HashSet::new(), Vec::new());
    for line in dispatch.lines() {
        if let Some(rest) = line.strip_prefix("static void group_") {
            group = rest.split('(').next().context("group")?;
        } else if let Some(rest) = line.strip_prefix("  case ") {
            let (slot, name) = rest
                .strip_suffix(");")
                .and_then(|r| r.split_once(": TAIL("))
                .context("group case")?;
            let cases = groups.entry(group).or_default();
            ensure!(slot.parse() == Ok(cases.len()), "group {group} case {slot}");
            cases.push(name);
        } else if let Some((_, rest)) = line
            .strip_suffix("},")
            .filter(|l| l.starts_with('['))
            .and_then(|l| l.split_once("] = {0x"))
        {
            let [a, slot, name] = rest.split(", ").collect::<Vec<_>>()[..] else {
                bail!("dispatch entry {line}")
            };
            let slot: usize = slot.parse()?;
            let name = match name.strip_prefix("group_") {
                Some(g) => *groups
                    .get(g)
                    .and_then(|g| g.get(slot))
                    .with_context(|| format!("dispatch entry {line}"))?,
                None => name,
            };
            let target = match name.starts_with("f_") {
                true => Target::Body(name.to_owned()),
                false => Target::Outside(name.to_owned()),
            };
            let a = u64::from_str_radix(a, 16)?.checked_sub(text::BASE);
            let a = a.context("dispatch entry")?;
            // an import only data points to has an address of the translator's, past the code
            ensure!(
                image.names(&target, a) || name.starts_with("imp_") && image.word(a).is_none(),
                "dispatch entry {line}"
            );
            // the unwinder enters a landing pad because no function is there
            ensure!(!image.is_pad(a), "dispatch entry {line} for a landing pad");
            ensure!(table.insert(a, name).is_none(), "{a:#x} dispatched twice");
        } else if let Some((name, rest)) = line
            .strip_prefix("void ")
            .and_then(|l| l.split_once("(Ctx *c) { "))
            .filter(|l| l.0.starts_with("w_"))
        {
            let (wrapper, f) = rest
                .strip_suffix("); }")
                .and_then(|r| r.split_once("(c, "))
                .context("wrapper")?;
            let symbol = wrapper.strip_prefix("wrap_").context("wrapper")?;
            let a = address(name).context("wrapper")?;
            ensure!(
                f == format!("f_{a:x}")
                    && image.0.names.get(symbol).is_some_and(|t| t.contains(&a)),
                "wrapper {line}"
            );
            wrapped.insert(f);
        } else if let Some((_, rest)) = line.split_once("static void syms(void) {") {
            for pair in rest.trim_end_matches('}').split_terminator(';') {
                let Some((_, a)) = pair.split_once(" = 0x") else {
                    ensure!(pair.trim().is_empty(), "address {pair}");
                    continue;
                };
                let a = u64::from_str_radix(a, 16)?.checked_sub(text::BASE);
                taken.push(a.context("address")?);
            }
        }
    }
    ensure!(!table.is_empty(), "no dispatch table");
    Ok(Pointers {
        table,
        wrapped,
        taken,
    })
}

fn names_at(p: &Program, a: u64) -> String {
    let name = p
        .names
        .iter()
        .find(|n| n.1.contains(&a))
        .map_or("", |n| n.0);
    format!("{a:x} {name}")
}

// The bodies that call each contract, and the body behind each.
fn graph(bodies: &[Body], contracts: usize) -> (Vec<Vec<u32>>, Vec<u32>) {
    let (mut callers, mut index) = (vec![Vec::new(); contracts], vec![u32::MAX; contracts]);
    for (k, b) in bodies.iter().enumerate() {
        index[b.id] = k as u32;
        for r in b.rows.iter().filter(|r| r.callee != 0) {
            callers[r.callee as usize].push(k as u32);
        }
    }
    (callers, index)
}

// A place where registers are read that nothing has set: the body, the address of the call before it or of the entry, the
// registers, and what depends on them, if anything does.
type Place = (usize, u64, u128, Option<stray::Why>);

// What it takes to decide that.
struct Places<'a> {
    code: stray::Code<'a, Image<'a>>,
    table: &'a [Body<'a>],
    contracts: &'a [Contract],
    throws: &'a [bool],
    first: &'a [Option<frame::State>],
    callers: &'a [Vec<u32>],
    // functions whose address is taken
    addressed: &'a [bool],
}

impl Places<'_> {
    fn states(&self, b: &Body) -> Vec<Option<frame::State>> {
        let Some(first) = self.first[b.id] else {
            return vec![None; b.rows.len()];
        };
        let (bin, contracts) = (self.code.bin, self.contracts);
        frame::states(b.rows, b.at, bin, first, contracts, self.throws).1
    }

    fn open(&self, b: &Body, unset: &[(usize, usize, u128)]) -> Vec<Place> {
        let states = self.states(b);
        let place = |&(k, _, m): &(usize, usize, u128)| {
            let at = b.at[k] & !1;
            let Some(frame) = states[k] else {
                return (b.id, at, m, Some((at, "where nothing leads")));
            };
            // at the entry, or after the call at that address
            let (first, open, fresh) = match k {
                1 => (at, false, !0),
                _ => (at + 4, frame::points(&states), RESULTS),
            };
            let s = stray::State::unset(m, frame, open, fresh);
            let end = self.code.follow(first, s);
            let why = end.and_then(|end| self.returned(b, end, 0));
            (b.id, at, m, why.err())
        };
        unset.iter().map(place).collect()
    }

    // Whether nothing depends on what the body returns so to its callers.
    fn returned(
        &self,
        b: &Body,
        end: Option<stray::State>,
        depth: usize,
    ) -> Result<(), stray::Why> {
        let own = self.contracts[b.id];
        let read = own.out | own.ret | if own.kind == 1 { RESULTS } else { 0 };
        let Some(end) = end.filter(|s| s.loose() & read != 0) else {
            return Ok(());
        };
        if self.addressed[b.id] || depth == 8 {
            let what = match end.upper(read) {
                true => "returned behind a pointer, bits 32 to 63",
                false => "returned behind a pointer",
            };
            return Err((b.at[1] & !1, what));
        }
        for &g in &self.callers[b.id] {
            let g = &self.table[g as usize];
            let states = self.states(g);
            for (k, r) in g.rows.iter().enumerate() {
                if r.callee as usize != b.id {
                    continue;
                }
                let a = g.at[k] & !1;
                let i = self.code.bin.word(a).and_then(arm::decode);
                let calls = i.is_some_and(|i| matches!(arm::facts(a, &i).flow, Flow::Call(_)));
                let end = match states[r.next as usize].filter(|_| r.kind == CALL && calls) {
                    Some(frame) => {
                        let s = end.returned(frame, frame::points(&states), own.keeps);
                        self.code.follow(a + 4, s)?
                    }
                    // it returns what it is returned
                    None => Some(end.clone()),
                };
                self.returned(g, end, depth + 1)?;
            }
        }
        Ok(())
    }
}

// Where the Arm code goes that the instruction itself does not say.
struct Ways {
    // by address of a call or jump, the contract of whom the C calls there
    callees: HashMap<u64, u32>,
    // the cases of jump tables
    tables: HashMap<u64, Vec<u64>>,
}

impl Ways {
    fn new(image: &Image, bodies: &[Body], names: &[String]) -> Self {
        let (mut callees, mut tables) = (HashMap::new(), HashMap::new());
        let found: Vec<_> = bodies
            .par_iter()
            .map(|b| {
                let (mut calls, mut cases) = (Vec::new(), Vec::new());
                for (k, r) in b.rows.iter().enumerate().skip(1) {
                    let a = b.at[k] & !1;
                    if r.callee != 0 {
                        calls.push((a, r.callee as u32));
                    }
                    // br
                    if b.at[k] & 1 == 0
                        && r.kind == FLOW
                        && image
                            .word(a)
                            .is_some_and(|w| w & 0xffff_fc1f == 0xd61f_0000)
                    {
                        cases.push((a, table(b, k, names)));
                    }
                }
                (calls, cases)
            })
            .collect();
        for (calls, cases) in found {
            callees.extend(calls);
            tables.extend(cases);
        }
        Self { callees, tables }
    }
}

// Where the rows of a jump table at row k lead.
fn table(b: &Body, k: usize, names: &[String]) -> Vec<u64> {
    let (at, mut to) = (b.at[k] & !1, Vec::new());
    let (mut seen, mut work) = (BTreeSet::from([0]), vec![k]);
    while let Some(k) = work.pop() {
        if !seen.insert(k) {
            continue;
        }
        let r = &b.rows[k];
        if b.at[k] & !1 != at {
            to.push(b.at[k] & !1);
        } else if r.kind == TAIL {
            to.extend(address(&names[r.callee as usize]));
        } else if r.kind == FLOW {
            work.extend([r.next as usize, r.other as usize]);
        }
    }
    to
}

// Why a function or a piece of one may not leave out its saves: another piece or a callee gets at one by its place.
fn exposed(
    table: &[Body],
    index: &[u32],
    pieces: &[usize],
    contracts: &[Contract],
) -> Vec<(usize, String)> {
    let mut frames: BTreeMap<usize, frame::Reached> = BTreeMap::new();
    for b in table {
        let all = frames.entry(pieces[b.id]).or_default();
        all.join(&b.saves.reached);
        let takes = |c: &Contract| (c.inn | c.args) >> 8 & 1 != 0;
        let read = (b.saves.reached.maybe.iter()).filter(|m| m.0 != 0 && takes(&contracts[m.0]));
        all.sent.extend(read.map(|m| m.1));
    }
    let why = |b: &Body| {
        let all = &frames[&pieces[b.id]];
        if let Some(why) = all.wrong() {
            return Some((b.id, format!("frame: {why}")));
        }
        let mut calls = b.rows.iter().filter(|r| r.kind == CALL && r.base != 0);
        let to = calls.find_map(|r| {
            let callee = table.get(index[r.callee as usize] as usize)?;
            let mut above = callee.saves.reached.above.iter();
            above.find(|a| all.hit(offset(r.high) + a.0, a.1))?;
            Some(callee.at[1] & !1)
        })?;
        Some((b.id, format!("frame: {to:x} gets at a save it leaves out")))
    };
    table.par_iter().filter_map(why).collect()
}

// The place of `frame::place` as bytes from sp at the entry.
fn offset(place: u64) -> i32 {
    (place as i64 - TOP as i64) as i32
}

// Finds what each function leaves as it found it and what it saves, which jump to landing pads, and which are wrong: they
// return to another address than their caller's or leave out more than saves and restores of their own. Last the state in
// which each is entered, and one piece to stand for all of its function.
#[allow(clippy::type_complexity)]
fn restore(
    image: &Image,
    bodies: &mut [Body],
    contracts: &mut [Contract],
    throws: &[bool],
) -> (
    BTreeMap<usize, String>,
    BTreeSet<usize>,
    Vec<Option<frame::State>>,
    Vec<usize>,
) {
    let (callers, index) = graph(bodies, contracts.len());
    let mut first: Vec<Option<frame::State>> = vec![None; contracts.len()];
    let rows = bodies.iter().flat_map(|b| b.rows.iter());
    let calls = rows.filter(|r| r.kind == CALL).map(|r| r.callee as usize);
    let alone = bodies.iter().map(|b| b.id);
    let alone = alone.filter(|&id| contracts[id].kind == 1 || callers[id].is_empty());
    let entered: BTreeSet<usize> = calls.chain(alone).collect();
    for &id in &entered {
        first[id] = Some(frame::ENTRY);
    }
    let (mut wrong, mut lands) = (BTreeMap::new(), BTreeSet::new());
    let mut strays = BTreeSet::new();
    let mut homes = vec![frame::Homes::new(); contracts.len()];
    let mut shared = BTreeSet::new();
    let mut due = vec![true; bodies.len()];
    while due.contains(&true) {
        let turn = bodies.par_iter_mut().enumerate().filter(|(k, _)| due[*k]);
        let found = turn.filter_map(|(k, b)| {
            let first = first[b.id]?;
            let found = frame::keeps(b.rows, b.at, image, first, contracts, throws, &b.elided);
            Some((k, b.id, found))
        });
        let mut next = BTreeSet::new();
        let found: Vec<_> = found.collect();
        for (k, id, mut f) in found {
            let all = f.own.iter().fold(0, |m, s| m | s.1);
            let (own, stack) = (f.own, f.stack);
            bodies[k].saves = Saves {
                own,
                all,
                stack,
                lanes: f.lanes,
                made: Vec::new(),
                reached: f.reached,
            };
            homes[id] = f.homes;
            match f.wrong {
                Some(why) => wrong.insert(id, why),
                None => wrong.remove(&id),
            };
            let (whole, parts): (Vec<_>, Vec<_>) =
                f.parts.into_iter().partition(|p| entered.contains(&p.0));
            for (part, state) in whole {
                f.kept &= state.held & contracts[part].keeps;
                f.strays |= state.held & LINK == 0;
            }
            if f.strays {
                strays.insert(id);
            }
            if f.lands {
                lands.insert(id);
            }
            if contracts[id].keeps & !f.kept != 0 {
                contracts[id].keeps &= f.kept;
                next.extend(&callers[id]);
            }
            for (part, state) in parts {
                if state != frame::ENTRY {
                    shared.insert((id, part));
                }
                let more = match &mut first[part] {
                    Some(old) => old.meet(&state),
                    old => {
                        *old = Some(state);
                        true
                    }
                };
                // one whose text was rejected has no rows
                if more && index[part] != u32::MAX {
                    next.insert(index[part]);
                }
            }
        }
        due.fill(false);
        next.into_iter().for_each(|k| due[k as usize] = true);
    }
    // the parts of a function save in one frame
    let mut more = true;
    while more {
        more = false;
        for &(a, b) in &shared {
            let mut all = homes[a].clone();
            all.extend(&homes[b]);
            more |= all != homes[a] || all != homes[b];
            (homes[a], homes[b]) = (all.clone(), all);
        }
    }
    for (id, homes) in homes.iter().enumerate() {
        let c = &mut contracts[id];
        c.saves = homes.keys().fold(0, |m, r| m | r);
        let _ = homes!(set_home, (c, homes));
        c.part = u64::from(first[id].is_some_and(|s| s != frame::ENTRY));
        c.lands = u64::from(lands.contains(&id));
        c.quiet = u64::from(!throws[id]);
    }
    let mut pieces: Vec<usize> = (0..contracts.len()).collect();
    for &(a, b) in &shared {
        let (from, to) = (pieces[a], pieces[b]);
        pieces
            .iter_mut()
            .filter(|p| **p == from)
            .for_each(|p| *p = to);
    }
    let parts: BTreeSet<usize> = shared.iter().flat_map(|s| [s.0, s.1]).collect();
    let joined = bodies.par_iter_mut().filter(|b| parts.contains(&b.id));
    joined.for_each(|b| {
        if let Some(first) = first[b.id] {
            let states = frame::states(b.rows, b.at, image, first, contracts, throws).1;
            let homes = &homes[b.id];
            b.saves.lanes = frame::describe(b.rows, b.at, image, &states, homes, &b.elided);
        }
    });
    // nothing was looked at in a body no way leads to
    for b in bodies.iter().filter(|b| first[b.id].is_none()) {
        wrong.insert(b.id, "nothing leads to it".to_owned());
    }
    let strayed = "returns to another address than its caller's";
    wrong.extend(strays.into_iter().map(|id| (id, strayed.to_owned())));
    (wrong, lands, first, pieces)
}

// A register a call may change is kept only by a function without a row that writes it, and without landing pads.
fn leave(bodies: &[Body], contracts: &mut [Contract], callers: &[Vec<u32>]) {
    let mut work: Vec<u32> = (0..bodies.len() as u32).collect();
    while let Some(k) = work.pop() {
        let b = &bodies[k as usize];
        let kept = b.rows[1..].iter().fold(!0, |m, r| {
            let c = callee(contracts, r);
            m & match r.kind {
                rows::HANDLER => 0,
                TAIL => !r.writes & c.keeps,
                CALL if c.never == 0 => !r.writes & c.keeps,
                _ => !r.writes,
            }
        });
        let keeps = contracts[b.id].keeps & (SAVED | kept);
        if keeps != contracts[b.id].keeps {
            contracts[b.id].keeps = keeps;
            work.extend(&callers[b.id]);
        }
    }
}

#[derive(Default)]
pub struct Report {
    pub functions: usize,
    pub instructions: usize,
    // stores, those at an unknown place and calls with sp at one, which are assumed to hit no saved register; loads, and
    // those at an unknown place, which may find one that is left out
    pub apart: [usize; 5],
    // how many places of a kind there are, and what is assumed of them
    pub assumed: Vec<(usize, &'static str)>,
    // jump tables, and those the C goes through by index, of which `table` shows that no case is missing. The others are
    // taken to have no cases but those the C lists: it stops where another would lead.
    pub tables: usize,
    pub indexed: usize,
    // where the C stops though the Arm code goes on, by function
    pub traps: BTreeMap<String, usize>,
    pub rows: usize,
    // the verdict on the rows of all accepted functions together, and how long it took
    pub together: bool,
    pub took: std::time::Duration,
    // function and reason
    pub rejected: Vec<(String, String)>,
    // functions of the executable: all, those with emitted bodies, those whose bodies are all accepted
    pub symbols: (usize, usize, usize),
    // functions with registers AAPCS64 makes a callee restore that they are not shown to
    pub breaks: Vec<(String, String)>,
    // where functions read registers that AAPCS64 leaves unset and something may depend on that: the function, the call or
    // its entry, which registers, and what may depend on them
    pub unset: Vec<(String, u64, String, String)>,
    // the same where nothing does
    pub idle: Vec<(String, u64, String)>,
    // where the C takes registers from Ctx that it has no use for or that its locals still hold
    pub spare: Vec<(String, u64, String)>,
    // saves the C leaves out or makes of another value, whose bytes are indeterminate, and what restores a register
    pub saves: Vec<(String, u64, String)>,
    // functions that jump to landing pads
    pub lands: Vec<String>,
    // hand-written blocks by address, and registers that the Arm code there could change in a way they do not stand for
    pub left: BTreeMap<u64, u128>,
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let accepted = self.functions - self.rejected.len();
        writeln!(
            f,
            "bodies         {}, {accepted} accepted, {} rejected",
            self.functions,
            self.rejected.len()
        )?;
        let (named, emitted, whole) = self.symbols;
        writeln!(
            f,
            "functions      {named} in the executable, {emitted} translated, {whole} with every body accepted"
        )?;
        writeln!(
            f,
            "instructions   {}, the C stops at {} of them",
            self.instructions,
            self.traps.values().sum::<usize>()
        )?;
        let [stores, unknown, calls, loads, open] = self.apart;
        writeln!(
            f,
            "stores         {stores}, assumed to hit no saved register: {unknown}, and {calls} calls"
        )?;
        writeln!(
            f,
            "loads          {loads}, at an unknown place {open}: what a save has left there is indeterminate"
        )?;
        writeln!(
            f,
            "saves          {} places: saves the C leaves out or makes of another value, and restores",
            self.saves.len()
        )?;
        for (n, what) in &self.assumed {
            writeln!(f, "assumed        {n} {what}")?;
        }
        writeln!(
            f,
            "jump tables    {}, {} by index",
            self.tables, self.indexed
        )?;
        writeln!(
            f,
            "rows           {}, checked together: {} in {:.2?}",
            self.rows, self.together, self.took
        )?;
        for (name, n) in &self.traps {
            writeln!(f, "stops at {n} instructions: {name}")?;
        }
        writeln!(f, "assumed never to return: {UNWINDER}")?;
        for (name, m) in &self.breaks {
            writeln!(f, "does not restore {m}: {name}")?;
        }
        writeln!(
            f,
            "unset registers may decide something in {} functions, at their entry or after {} calls, and nothing at {} places",
            self.unset
                .iter()
                .map(|u| &u.0)
                .collect::<BTreeSet<_>>()
                .len(),
            self.unset.len(),
            self.idle.len()
        )?;
        for name in &self.lands {
            writeln!(f, "jumps to landing pads: {name}")?;
        }
        for (a, m) in &self.left {
            writeln!(
                f,
                "the block at {a:x} stands for a way that leaves alone: {}",
                registers(*m)
            )?;
        }
        let mut kinds: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        for (name, why) in &self.rejected {
            kinds
                .entry(shape(why.split(" (row").next().unwrap_or(why)))
                .or_default()
                .push(name);
        }
        let mut kinds: Vec<_> = kinds.into_iter().collect();
        kinds.sort_by_key(|(_, v)| std::cmp::Reverse(v.len()));
        for (why, names) in kinds {
            writeln!(
                f,
                "{:7} {why}, such as {}",
                names.len(),
                names[..names.len().min(3)].join(", ")
            )?;
        }
        Ok(())
    }
}

// What the proof assumes at places of a kind, by the names it has for that, and how many there are.
fn assumed(all: &[Row], contracts: &[Contract]) -> Vec<(usize, &'static str)> {
    let callee = |r: &Row| contracts[r.callee as usize];
    let count = |of: &dyn Fn(&Row) -> bool| all.iter().filter(|r| of(r)).count();
    let distinct =
        |of: &dyn Fn(&Row) -> Option<u64>| all.iter().filter_map(of).collect::<BTreeSet<_>>().len();
    let calls = |r: &Row| matches!(r.kind, CALL | TAIL);
    let block = |r: &Row| r.kind == FLOW && r.base == 0 && r.address != 0;
    let bound = |r: &Row| {
        r.callee != 0 && (callee(r).never == 1 || callee(r).kind == 2 && callee(r).quiet == 1)
    };
    vec![
        (
            distinct(&|r| block(r).then_some(r.address)),
            "blocks of rules store over no save a restore still needs (edited)",
        ),
        (
            distinct(&|r| (r.writes >> 29 & 1 != 0).then_some(r.owner)),
            "functions that set x29 give it back (unframed)",
        ),
        (
            distinct(&|r| (r.kind != CALL && r.writes >> 30 & 1 != 0).then_some(r.owner)),
            "functions that load x30 return to where they were called (strayed)",
        ),
        (
            count(&|r| r.kind == HANDLER && r.to_local != 0),
            "landing pads find the registers a callee keeps given back (unwound)",
        ),
        (
            count(&|r| r.kind == HANDLER && r.to_local == 0),
            "returns of setjmp find what longjmp gives back (jumped)",
        ),
        (
            count(&|r| calls(r) && bound(r)),
            "calls of what never returns, or of outside code that never throws or calls back, keep to that (returned)",
        ),
        (
            count(&|r| calls(r) && r.callee == 0),
            "calls and jumps through registers lead to a function (unknown)",
        ),
    ]
}

// Checks every emitted function. `inserts` are the edits of the rules the C was translated with, from the rule files.
pub fn run(p: &Program, out: &Path, inserts: &[Insert]) -> Result<Report> {
    let image = Image(p, inserts);
    let clock = std::time::Instant::now();
    let done = |what: &str| eprintln!("{:6.1} s  {what}", clock.elapsed().as_secs_f32());
    // what every macro and helper of the emitted text means is the translator's rt.h, not whatever lies beside the text
    ensure!(
        fs::read_to_string(out.join("rt.h"))? == recomp::RT_H,
        "rt.h is not the translator's"
    );
    let dispatch = fs::read_to_string(out.join("dispatch.c"))?;
    let Pointers {
        table,
        wrapped: mut pointed,
        taken,
    } = pointers(&image, &dispatch)?;
    pointed.extend(table.values());
    let unwinds = |name: &str| {
        let at = p.names.get(UNWINDER);
        address(name).is_some_and(|a| at.is_some_and(|t| t.contains(&a)))
    };

    let (mut names, mut contracts, mut ids) = (vec![String::new()], vec![POINTER], HashMap::new());
    let mut rejected: BTreeMap<usize, String> = BTreeMap::new();
    let (mut parsed, mut signatures, mut instructions) = (Vec::new(), HashMap::new(), 0);
    let (mut tables, mut indexed) = (0, 0);
    let mut traps: BTreeMap<String, usize> = BTreeMap::new();
    let mut left: BTreeMap<u64, u128> = BTreeMap::new();
    let mut edits: BTreeSet<usize> = BTreeSet::new();
    // The rows of all functions, by turns read and moved here to hold them once.
    let (mut all, mut ats) = (Vec::<Row>::new(), Vec::<u64>::new());
    for files in files(out)?.chunks(8) {
        let read: Vec<Vec<Read>> = files
            .par_iter()
            .map(|f| file(&image, f).with_context(|| f.display().to_string()))
            .collect::<Result<_>>()?;
        for (name, f) in read.into_iter().flatten() {
            let id = contracts.len();
            ensure!(
                ids.insert(name.clone(), id).is_none(),
                "{name} is defined twice"
            );
            let mut c = Contract {
                entry: 0,
                kind: u64::from(pointed.contains(name.as_str())),
                never: 0,
                inn: 0,
                out: 0,
                keeps: (1 << arm::FORMS) - 1,
                ..POINTER
            };
            match f {
                Ok(mut f) => {
                    (c.args, c.ret) = (f.args, u128::from(f.returns));
                    c.early = u64::from(f.early);
                    if f.typed {
                        signatures.insert(name.clone(), f.signature.clone());
                    }
                    for &(a, m) in f.left.iter().filter(|l| l.1 != 0) {
                        *left.entry(a).or_default() |= m;
                    }
                    edits.extend(&f.inserts);
                    (tables, indexed) = (tables + f.tables, indexed + f.indexed);
                    instructions += f.instructions;
                    if let Some(a) = f.traps.first() {
                        let start = p.symbols.range(..=a).next_back().map_or(*a, |s| *s.0);
                        *traps.entry(names_at(p, start)).or_default() += f.traps.len();
                    }
                    let start = all.len();
                    all.extend(std::mem::take(&mut f.rows));
                    ats.extend(std::mem::take(&mut f.at));
                    parsed.push((id, start, f));
                }
                Err(e) => {
                    c.keeps = SAVED;
                    rejected.insert(id, format!("text: {e:#}"));
                }
            }
            contracts.push(c);
            names.push(name);
        }
    }
    if rejected.is_empty()
        && let Some((_, e)) = (inserts.iter().enumerate()).find(|(n, _)| !edits.contains(n))
    {
        let start = p.symbols.range(..=e.at).next_back().map_or(e.at, |s| *s.0);
        bail!(
            "{} lacks the edit of {} at {:#x}",
            names_at(p, start),
            e.rule,
            e.at
        );
    }
    let total = names.len() - 1;
    let mut throws = vec![true; names.len()];
    for (.., f) in &parsed {
        for (_, t, _) in &f.calls {
            if let Target::Outside(n) = t
                && !ids.contains_key(n)
            {
                ids.insert(n.clone(), contracts.len());
                let (contract, leaves) = outside(n);
                contracts.push(contract);
                throws.push(leaves);
                names.push(n.clone());
            }
        }
    }
    // a function tried ahead of the lookup is reached through the pointer too
    for n in parsed.iter().flat_map(|(.., f)| &f.guards) {
        let id = *ids
            .get(n)
            .with_context(|| format!("a guard calls {n}, which is not emitted"))?;
        ensure!(
            contracts[id].args == 0 && contracts[id].ret == 0,
            "a guard calls the typed {n}"
        );
        contracts[id].kind = 1;
    }
    if let Some(n) = pointed
        .iter()
        .find(|n| n.starts_with("f_") && !ids.contains_key(**n))
    {
        bail!("the dispatch table names {n}, which is not emitted");
    }
    // every address the executable or the runtime takes of a function leads to one
    let reached: BTreeSet<u64> = pointed.iter().filter_map(|n| address(n)).collect();
    let mut addressed = p.addressed();
    addressed.extend(taken);
    if let Some(a) = addressed
        .iter()
        .find(|a| !reached.contains(a) && ids.contains_key(&format!("f_{a:x}")))
    {
        bail!("the dispatch table lacks {a:#x}, whose address is taken");
    }
    let own = |n: &String| ids.contains_key(n) && n.starts_with("f_");
    if let Some(a) = p
        .symbols
        .keys()
        .find(|a| !table.contains_key(a) && !own(&format!("f_{a:x}")))
    {
        bail!("no code for {}", names_at(p, *a));
    }
    let place = |id: usize| address(&names[id]).filter(|_| contracts[id].kind != 2);
    let compiled = |a: u64| p.unwind.range(..=a).next_back().is_some_and(|u| a < u.1.0);
    let abi = Abi {
        addressed: (0..names.len())
            .map(|id| place(id).is_some_and(|a| addressed.contains(&a)))
            .collect(),
        compiled: (0..names.len())
            .map(|id| place(id).is_none_or(compiled))
            .collect(),
        begins: (0..names.len())
            .map(|id| place(id).is_some_and(|a| p.unwind.contains_key(&a)))
            .collect(),
        saves: (0..names.len())
            .map(|id| place(id).is_some_and(|a| p.setjmp.contains(&a)))
            .collect(),
    };
    let mut bodies: Vec<Body> = Vec::with_capacity(parsed.len());
    let (mut later, mut later_at) = (&mut all[..], &mut ats[..]);
    let mut ends = parsed
        .iter()
        .skip(1)
        .map(|f| f.1)
        .collect::<Vec<_>>()
        .into_iter();
    for (id, start, f) in parsed {
        let len = ends.next().map_or(later.len(), |end| end - start);
        let (rows, at);
        (rows, later) = later.split_at_mut(len);
        (at, later_at) = later_at.split_at_mut(len);
        for (k, t, signature) in &f.calls {
            rows[*k].callee = match t {
                Target::Pointer => 0,
                Target::Body(n) | Target::Outside(n) => *ids
                    .get(n)
                    .with_context(|| format!("{} calls {n}, which is not emitted", f.name))?
                    as u64,
            };
            if let Target::Body(n) = t
                && !signature.is_empty()
            {
                ensure!(
                    signatures.get(n).is_none_or(|s| signature == s),
                    "{} declares {n} as {signature}, not {:?}",
                    f.name,
                    signatures.get(n)
                );
            }
        }
        ensure!(
            !f.typed || f.calls.is_empty(),
            "typed leaf {} makes a call",
            f.name
        );
        let jumps = unwinds(&names[id]);
        for r in &mut rows[1..] {
            r.owner = id as u64;
            if jumps && r.kind == rows::RET {
                r.kind = rows::TRAP;
            }
        }
        bodies.push(Body {
            id,
            start,
            rows,
            at,
            elided: f.elided,
            saves: Saves::default(),
            edited: !f.inserts.is_empty(),
        });
    }

    done("read");
    // which functions never return: assume all, drop those that can
    for b in &bodies {
        contracts[b.id].never = 1;
    }
    let (callers, _) = graph(&bodies, contracts.len());
    let mut work: Vec<u32> = (0..bodies.len() as u32).collect();
    while !work.is_empty() {
        let found: Vec<u32> = work
            .par_iter()
            .copied()
            .filter(|&k| {
                reach(
                    bodies[k as usize].rows,
                    &contracts,
                    unwinds(&names[bodies[k as usize].id]),
                )
                .1
            })
            .collect();
        for &k in &found {
            contracts[bodies[k as usize].id].never = 0;
        }
        let next: BTreeSet<u32> = found
            .iter()
            .flat_map(|&k| &callers[bodies[k as usize].id])
            .copied()
            .collect();
        work = next
            .into_iter()
            .filter(|&k| contracts[bodies[k as usize].id].never == 1)
            .collect();
    }
    bodies.par_iter_mut().for_each(|b| {
        let seen = reach(b.rows, &contracts, false).0;
        let n = prune(b.rows, b.at, &seen);
        b.rows = &mut std::mem::take(&mut b.rows)[..n];
        assert!(
            b.rows
                .iter()
                .all(|r| r.kind != rows::FLOW || r.next != 0 && r.other != 0),
            "a dangling row"
        );
    });

    done("returns");
    // which functions an exception can leave: those that call or jump to one it can
    let (callers, _) = graph(&bodies, contracts.len());
    for b in bodies.iter().filter(|b| !rejected.contains_key(&b.id)) {
        throws[b.id] = false;
    }
    let mut work: Vec<u32> = (0..bodies.len() as u32).collect();
    while let Some(k) = work.pop() {
        let b = &bodies[k as usize];
        let calls = |r: &Row| matches!(r.kind, CALL | TAIL) && throws[r.callee as usize];
        if !throws[b.id] && b.rows.iter().any(calls) {
            throws[b.id] = true;
            work.extend(&callers[b.id]);
        }
    }
    let (wrong, lands, first, pieces) = restore(&image, &mut bodies, &mut contracts, &throws);
    for (id, why) in wrong {
        rejected.insert(id, format!("frame: {why}"));
    }
    // it decides later results, and no row has a place for it
    let rounds = |(r, a): (&Row, &u64)| {
        r.kind != rows::TRAP && image.word(a & !1).is_some_and(|w| w & !31 == 0xd51b_4400)
    };
    for b in &bodies {
        if b.rows.iter().zip(&b.at[..]).any(rounds) {
            rejected.insert(b.id, "sets the rounding mode".to_owned());
        }
    }
    let mut breaks = Vec::new();
    for b in &bodies {
        let lost = SAVED & !contracts[b.id].keeps;
        if lost != 0 {
            let a = address(&names[b.id]).context("a body's address")?;
            breaks.push((names_at(p, a), registers(lost)));
        }
    }

    // a register the caller takes back from Ctx is not counted on to be restored by a C that loads it back itself
    let (_, index) = graph(&bodies, contracts.len());
    let reloads = bodies.iter().flat_map(|b| {
        let calls = b.rows.iter().filter(|r| r.kind == CALL);
        calls.map(|r| (r.callee as usize, b.rows[r.next as usize].load & BANK))
    });
    let (mut work, mut lost) = (reloads.collect::<Vec<_>>(), vec![0; contracts.len()]);
    while let Some((id, m)) = work.pop() {
        if m & !lost[id] != 0
            && let Some(b) = bodies.get(index[id] as usize)
        {
            lost[id] |= m;
            for r in &b.rows[1..] {
                contracts[id].keeps &= !(m & moved(r) & r.sets);
                if r.kind == TAIL {
                    work.push((r.callee as usize, m));
                }
            }
        }
    }
    bodies.par_iter_mut().for_each(|b| {
        let keeps = contracts[b.id].keeps;
        for r in &mut b.rows[1..] {
            // what the C moves itself is a save or a restore only of a register that is kept
            let kept = (keeps | !(r.names | r.sets)) as u64 & LOCALS;
            r.moves &= kept | kept << PAIR;
        }
        // whether what the C saves itself is right shows once the locals are known
        let rows = b.rows.iter_mut().enumerate();
        let puts = rows.map(|(k, r)| (k as u32, r.names & moved(r) & !r.writes, r));
        b.saves.made = (puts.filter(|p| p.1 != 0).map(|(k, m, r)| {
            r.names &= !m;
            (k, m)
        }))
        .collect();
    });
    let ways = Ways::new(&image, &bodies, &names);
    let stacks: HashMap<usize, i32> = bodies.iter().map(|b| (b.id, b.saves.stack)).collect();
    done("frames");
    // A function that fails is taken as outside code without arguments, so that its callers do not fail for it.
    let mut table = bodies;
    // where: the function, its row there and the address
    let mut unset: Vec<Place>;
    let mut spare: Vec<(usize, u64, u128)>;
    loop {
        for &id in rejected.keys() {
            let c = &mut contracts[id];
            if c.kind != 2 {
                *c = Contract {
                    never: c.never,
                    inn: SAVED & !BANK,
                    keeps: c.keeps & SAVED,
                    quiet: c.quiet,
                    ..POINTER
                };
            }
        }
        table.retain(|b| !rejected.contains_key(&b.id));
        for b in &mut table {
            for &(k, m) in &b.saves.made {
                b.rows[k as usize].names &= !m;
            }
            let c = &mut contracts[b.id];
            c.inn = 0;
            c.out = if c.kind == 1 { rows::RESULTS } else { 0 };
        }
        let (callers, index) = graph(&table, contracts.len());
        leave(&table, &mut contracts, &callers);
        let mut work: Vec<u32> = (0..table.len() as u32).collect();
        let mut rounds = 0;
        while !work.is_empty() {
            let found: Vec<_> = work
                .par_iter()
                .map(|&k| {
                    demand(
                        table[k as usize].rows,
                        &contracts[table[k as usize].id],
                        &contracts,
                        &abi,
                        &table[k as usize].saves,
                    )
                })
                .collect();
            let mut next = BTreeSet::new();
            for (&k, Demand { inn, outs, .. }) in work.iter().zip(found) {
                let id = table[k as usize].id;
                if inn & !contracts[id].inn != 0 {
                    contracts[id].inn |= inn;
                    next.extend(&callers[id]);
                }
                for (g, m) in outs {
                    if m & !contracts[g as usize].out != 0 && index[g as usize] != u32::MAX {
                        contracts[g as usize].out |= m;
                        next.insert(index[g as usize]);
                    }
                }
            }
            work = next.into_iter().collect();
            rounds += 1;
        }
        done(&format!("contracts, {rounds} rounds"));
        let mut taken = vec![0u128; contracts.len()];
        for (t, c) in taken.iter_mut().zip(&contracts).filter(|t| t.1.kind == 2) {
            *t = c.inn;
        }
        let mut work: Vec<u32> = (0..table.len() as u32).collect();
        while !work.is_empty() {
            let found = work.par_iter().map(|&k| {
                let b = &table[k as usize];
                let any = if b.edited { ARGUMENTS } else { 0 };
                (b.id, takes(b.rows, &taken, &contracts, &abi) | any)
            });
            let mut next = BTreeSet::new();
            for (id, m) in found.collect::<Vec<_>>() {
                if m & !taken[id] != 0 {
                    taken[id] |= m;
                    next.extend(&callers[id]);
                }
            }
            work = next.into_iter().collect();
        }
        done("arguments");
        let known = |id: usize| {
            // the unwinder takes the exception and reads what functions saved on the stack, but never comes back
            let unwinder = unwinds(&names[id]);
            let code = address(&names[id]).filter(|_| contracts[id].kind != 2 && !unwinder);
            stray::Callee {
                contract: contracts[id],
                // what a compiled function reads of BANK though nobody passes it is a place of its own
                takes: if unwinder {
                    1
                } else {
                    taken[id] & (!BANK | contracts[id].inn)
                },
                compiled: abi.compiled[id],
                throws: throws[id],
                code,
                stack: match unwinder {
                    true => 0,
                    false => stacks.get(&id).copied().unwrap_or(0),
                },
            }
        };
        let called = |a: u64| {
            // a rule's block hides the calls it stands for, but not whom they go to
            let named = || {
                let i = arm::decode(image.word(a)?)?;
                let to = match arm::facts(a, &i).flow {
                    Flow::Call(to) => to?,
                    Flow::Jump(to) | Flow::Branch(to) => to,
                    _ => return None,
                };
                ids.get(&format!("f_{to:x}")).copied()
            };
            let id = ways.callees.get(&a).map(|&id| id as usize);
            let callee = known(id.or_else(named)?);
            Some(stray::Callee {
                compiled: callee.compiled || compiled(a),
                ..callee
            })
        };
        let places = Places {
            code: stray::Code {
                bin: &image,
                callee: &called,
                tables: &ways.tables,
                begins: &|a| p.symbols.contains_key(&a) || p.stubs.contains_key(&a),
            },
            table: &table,
            contracts: &contracts,
            throws: &throws,
            first: &first,
            callers: &callers,
            addressed: &abi.addressed,
        };
        let found: Vec<_> = table
            .par_iter()
            .map(|b| {
                let own = &contracts[b.id];
                let found = demand(b.rows, own, &contracts, &abi, &b.saves);
                let mut open = found.unset.clone();
                if !b.saves.made.is_empty() {
                    // what it saves though nothing has set it
                    let mut rows = b.rows.to_vec();
                    for &(k, m) in &b.saves.made {
                        rows[k as usize].names |= m;
                    }
                    let all = demand(&rows, own, &contracts, &abi, &b.saves).unset;
                    let old = u128::from(found.undef(own)) | !BANK;
                    let saved = all.iter().filter(|u| u.0 == 1 && u.2 & !old != 0);
                    open.extend(saved.map(|u| (1, 0, u.2 & !old)));
                }
                let open = match open.is_empty() {
                    true => Vec::new(),
                    false => places.open(b, &open),
                };
                (found, open)
            })
            .collect();
        (unset, spare) = (Vec::new(), Vec::new());
        for (b, (found, open)) in table.iter_mut().zip(found) {
            found.name(b.rows, &mut contracts);
            unset.extend(open);
            spare.extend(found.spare.iter().map(|&(k, m)| (b.id, b.at[k] & !1, m)));
        }
        done("unset registers");
        // a part is entered with the frame of all who jump to it
        let shared = |r: &Row| r.kind == TAIL && callee(&contracts, r).part == 1;
        let entered = |b: &Body| match first[b.id] {
            Some(s) if contracts[b.id].part == 1 => frame::entry(&s, contracts[b.id].saves),
            _ => [ENTRY, 0, 0, 0, LOCALS],
        };
        let mut firsts: Vec<Certificate> = table.iter().map(entered).collect();
        let mut due = vec![true; table.len()];
        while due.contains(&true) {
            let turn = table.par_iter_mut().zip(&firsts).zip(&due);
            let jumps = turn.filter(|t| *t.1).flat_map_iter(|((b, first), _)| {
                let lanes = &b.saves.lanes;
                solve(b.rows, &contracts[b.id], &contracts, lanes, *first);
                let jumps = b.rows.iter().filter(|r| shared(r));
                let jumps =
                    jumps.map(|r| (index[r.callee as usize] as usize, onward(r, lanes, 0, !0)));
                jumps.collect::<Vec<_>>()
            });
            let jumps: Vec<_> = jumps.collect();
            due.fill(false);
            for (k, places) in jumps {
                let met = meet(firsts[k], places);
                due[k] |= met != firsts[k];
                firsts[k] = met;
            }
        }
        for b in &mut table {
            for &(k, m) in &b.saves.made {
                let r = &mut b.rows[k as usize];
                let right = m & (r.local & !r.load | r.load & r.slot);
                r.names |= right;
                let (wrong, id) = (m & !right, b.id);
                if wrong != 0 && !unset.iter().any(|u| u.0 == id && wrong & !u.2 == 0) {
                    let why = (
                        b.at[k as usize] & !1,
                        "saved from a local that is not right",
                    );
                    unset.push((id, b.at[k as usize] & !1, wrong, Some(why)));
                }
            }
        }
        let entries: Vec<Row> = table.iter().map(|b| b.rows[1]).collect();
        let mut fresh: Vec<(usize, String)> = table
            .par_iter()
            .filter_map(|b| {
                let own = contracts[b.id];
                let bad = b.rows.iter().enumerate().skip(1).find(|(_, r)| {
                    let next = match shared(r) {
                        true => entries[index[r.callee as usize] as usize],
                        false => b.rows[r.next as usize],
                    };
                    let other = b.rows[r.other as usize];
                    !row_ok(**r, next, other, own, callee(&contracts, r))
                });
                if let Some((k, r)) = bad {
                    return Some((
                        b.id,
                        format!(
                            "row: {} (row {k} at {:x})",
                            why(r, &own, &callee(&contracts, r)),
                            b.at[k] & !1
                        ),
                    ));
                }
                let why = || {
                    let read = own.inn & !rows::ARGUMENTS;
                    let lost = SAVED & !own.keeps;
                    let through = "behind a pointer it";
                    format!(
                        "contract: {through} reads {}, loses {}",
                        registers(read),
                        registers(lost)
                    )
                };
                (!contract_ok(own, b.id as u64, b.rows[1])).then(|| (b.id, why()))
            })
            .collect();
        fresh.extend(exposed(&table, &index, &pieces, &contracts));
        for b in &table {
            let resumes = resumes(b.rows);
            let rows = b.rows.iter().enumerate().skip(1);
            let held = rows.filter(|(k, _)| !resumes.contains(&(*k as u64)));
            let held = held.filter(|(_, r)| r.load & r.local != 0);
            spare.extend(held.map(|(k, r)| (b.id, b.at[k] & !1, r.load & r.local)));
        }
        done(&format!("masks, {} rejected", fresh.len()));
        if fresh.is_empty() {
            break;
        }
        rejected.extend(fresh);
    }

    let apart = table.par_iter().map(|b| {
        let mut sums = [0; 5];
        for (r, &a) in b.rows.iter().zip(&b.at[..]) {
            let open = r.base == 0;
            let i = Some(a).filter(|a| a & 1 == 0);
            let i = i.and_then(|a| image.word(a)).and_then(arm::decode);
            let stores = i.is_some_and(|i| arm::stores(&i));
            let loads = i.is_some_and(|i| arm::loads(&i));
            let calls = matches!(r.kind, CALL | TAIL);
            let more = [stores, stores && open, calls && open, loads, loads];
            sums = std::array::from_fn(|k| sums[k] + usize::from(more[k]));
        }
        sums[4] -= b.saves.reached.near.min(sums[4]);
        sums
    });
    let apart = apart.reduce(|| [0; 5], |a, b| std::array::from_fn(|k| a[k] + b[k]));
    let saves = table.par_iter().flat_map_iter(|b| {
        let left = b.rows.iter().zip(&b.at[..]);
        let left = left.map(|(r, &a)| (a & !1, moved(r) & (r.writes | !r.names)));
        let name = &names[b.id];
        left.filter(|l| l.1 != 0)
            .map(move |(a, m)| (name.clone(), a, registers(m)))
    });
    let saves = saves.collect();
    // one table: the functions' own rows without their empty first ones
    let table = table.iter().map(|b| (b.id, b.start, b.rows.len()));
    let mut n = 1;
    for (id, start, len) in table.collect::<Vec<_>>() {
        let base = n - 1;
        contracts[id].entry = n as u64;
        for k in start + 1..start + len {
            let mut r = all[k];
            for t in [&mut r.next, &mut r.other].into_iter().filter(|t| **t != 0) {
                *t += base as u64;
            }
            all[n] = r;
            n += 1;
        }
    }
    all.truncate(n);
    // whoever calls the unwinder takes it as outside code: it reads what others have saved
    let mut unwinders = HashMap::new();
    let whole = |id: &&usize| SAVED & !BANK & !contracts[**id].inn == 0;
    let outside: Vec<usize> = lands.iter().filter(whole).copied().collect();
    for id in outside.into_iter().filter(|id| !rejected.contains_key(id)) {
        unwinders.insert(id as u64, contracts.len() as u64);
        contracts.push(Contract {
            entry: 0,
            kind: 2,
            keeps: contracts[id].keeps & SAVED,
            unset: 0,
            part: 0,
            undef: 0,
            ..contracts[id]
        });
    }
    for r in all.iter_mut().filter(|r| matches!(r.kind, CALL | TAIL)) {
        r.callee = unwinders.get(&r.callee).copied().unwrap_or(r.callee);
        let c = contracts[r.callee as usize];
        if r.kind == TAIL {
            r.next = if c.part == 1 { c.entry } else { 0 };
        }
    }
    all[0] = text::blank(rows::TRAP);
    let mut assumed = assumed(&all, &contracts);
    assumed.push((
        indexed,
        "jumps through a table by index go to the entry there (mistaken)",
    ));
    let start = std::time::Instant::now();
    let count = all.len();
    let together = rows::check(&all, &contracts);
    let took = start.elapsed();
    done("checked together");
    // the function of the executable each body belongs to
    let mut whole: BTreeMap<u64, bool> = BTreeMap::new();
    for (id, name) in names.iter().enumerate().take(total + 1).skip(1) {
        let a = address(name).context("a body's address")?;
        // the startup code has no symbols
        let start = p.symbols.range(..=a).next_back().map_or(a, |s| *s.0);
        *whole.entry(start).or_insert(true) &= !rejected.contains_key(&id);
    }
    let symbols = (
        p.symbols.len(),
        whole.len(),
        whole.values().filter(|w| **w).count(),
    );
    Ok(Report {
        symbols,
        breaks,
        idle: unset
            .iter()
            .filter(|u| u.3.is_none())
            .map(|&(id, a, m, _)| (names[id].clone(), a, registers(m)))
            .collect(),
        spare: spare
            .into_iter()
            .map(|(id, a, m)| (names[id].clone(), a, registers(m)))
            .collect(),
        unset: unset
            .into_iter()
            .filter_map(|(id, a, m, why)| Some((id, a, m, why?)))
            .map(|(id, a, m, (at, how))| {
                (
                    names[id].clone(),
                    a,
                    registers(m),
                    format!("{how} at {at:x}"),
                )
            })
            .collect(),
        left,
        saves,
        lands: (lands.iter().filter_map(|&id| address(&names[id])))
            .map(|a| names_at(p, a))
            .collect(),
        functions: total,
        instructions,
        apart,
        assumed,
        tables,
        indexed,
        traps,
        rows: count,
        together,
        took,
        rejected: rejected
            .into_iter()
            .map(|(id, why)| (names[id].clone(), why))
            .collect(),
    })
}

// an error message without its numbers, to count kinds of errors
fn shape(s: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in s.chars().chain([' ']) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            let digits = word.bytes().any(|b| b.is_ascii_digit());
            out += if digits { "N" } else { &word };
            word.clear();
            out.push(c);
        }
    }
    out.trim().to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    // The contracts of the runtime's functions against their declarations.
    #[test]
    fn contracts_fit_the_runtime() {
        let mut seen = 0;
        let sources = fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../runtime/src")).unwrap();
        for path in sources.map(|f| f.unwrap().path()) {
            let Ok(text) = fs::read_to_string(path) else {
                continue;
            };
            for (at, _) in text.match_indices("fn imp_") {
                let Some((names, rest)) = text[at + 3..].split_once('(') else {
                    continue;
                };
                let (parameters, body) = rest.split_once(')').unwrap();
                let body = &body[..body.find("\n\n").unwrap_or(body.len())];
                let types = parameters.split(',').filter_map(|p| p.split_once(": "));
                let (float, general): (Vec<_>, Vec<_>) = types.partition(|t| t.1.starts_with('f'));
                let first = |n: usize| (1u128 << n.min(8)) - 1;
                let reads =
                    first(general.len()) | first(float.len()) << 32 | first(float.len()) << 64;
                for name in names
                    .split('|')
                    .map(|n| n.split('[').next().unwrap().trim())
                {
                    let (contract, throws) = outside(name);
                    assert_eq!(reads & !contract.inn, 0, "{name}({parameters})");
                    // the game's code, which a function may run, can leave it by an exception
                    assert!(throws || !body.contains("call("), "{name}");
                    seen += 1;
                }
            }
        }
        assert!(seen > 300, "{seen} functions");
    }
}
