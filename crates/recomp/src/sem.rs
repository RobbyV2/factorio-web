use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use yaxpeax_arm::armv8::a64::{Instruction, Opcode, Operand, SIMDSizeCode, ShiftStyle, SizeCode};

use rayon::prelude::*;

use crate::lift::{
    Env, Flow, Insts, LOAD_BASE, Lifted, NZCV, Passes, Stats, Table, Tables, flow, jump_table,
    targets,
};

use crate::access;
use Opcode::*;
use Operand::*;
use bank::BANK;
use division::Division;

pub(crate) mod arithmetic;
pub(crate) mod bank;
pub(crate) mod division;
mod frame;
mod memory;
mod prefetch;

const CALLER_SAVED_X: u32 = 0x4007_ffff;
const CALLER_SAVED_V: u32 = 0xffff_00ff;
const CALLER_SAVED: u64 = CALLER_SAVED_X as u64 | (CALLER_SAVED_V as u64) << 32;
// SME and GCS state: the modeled CPU has neither, so like SVE and SME encodings and SYSL (which at EL0 only pops
// the guarded control stack) they are undefined and trap
const TPIDR2_EL0: u16 = 0x5e85;
const GCSPR_EL0: u16 = 0x5929;
const SVCR: u8 = 0x1b;

// Validate each edge independently of solver iteration order and join computation.
// A missing bit would let a value disappear on a later path, possibly around a loop.
fn certify(
    entry: u64,
    site: usize,
    read: u64,
    kill: u64,
    live: u64,
    successors: impl Iterator<Item = u64>,
) {
    let missing = std::iter::once(0)
        .chain(successors)
        .fold(0, |bad, next| bad | (read | next & !kill) & !live);
    assert_eq!(
        missing, 0,
        "invalid register flow in f_{entry:x} at site {site}: {missing:#x}"
    );
}

// one instruction's C with SO/SI sync sites, the registers it reads and writes (bits 0-31 x0-x30 and sp, 32-63 v0-v31),
// what it does to the flags, and what reads Ctx after the stores of its main part and of its fallthrough out of the
// function
struct Site {
    main: String,
    tail: String,
    used: u64,
    defd: u64,
    // BANK registers a call returns changed
    changes: u64,
    // those read after it by the function it falls through to, or by the caller through that
    after: u64,
    flags: Flags,
    reader: Option<Reader>,
    tail_reader: Option<Reader>,
}

// What reads the registers a store puts in Ctx: the target of a call or tail call, the caller after a return, the
// report of a trap (x30), or anything (--trace)
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Reader {
    Call(Target),
    Tail(Target),
    Tails,
    Ret,
    Trap,
    Any,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Target {
    Entry(u64),
    // a runtime wrapper that calls the translated function at this address
    Wrap(u64),
    Import(u64),
    Indirect,
}

// Flags set by a - b, a + b, a & b or a floating-point comparison of a width, with a and b (bits for floats) in fa_ and
// fb_, let a condition compare the operands; other flags are read from the packed nzcv
#[derive(Clone, Copy, PartialEq)]
enum Flags {
    Kept,
    Set(&'static str, u32),
    Conditional(&'static str, u32, u16),
    Other,
}

impl Flags {
    fn conditional(op: &'static str, bits: u32, literal: u64) -> Self {
        let [n, z, c, v] = [8, 4, 2, 1].map(|bit| literal & bit != 0);
        Self::Conditional(op, bits, crate::condition::predicates(n, z, c, v))
    }
}

struct F<'a> {
    env: &'a Env<'a>,
    on: Passes,
    hot: bool,
    defer_flags: bool,
    scalar_d: u32,
    insts: Insts,
    labels: BTreeSet<u64>,
    tables: Tables,
    // by address, the register that still indexes the table and is known to lie within it
    indexes: BTreeMap<u64, u16>,
    resume: BTreeSet<u64>,
    jumps: BTreeSet<u64>,
    loops: BTreeSet<u64>,
    excl: bool,
    // by address, the data operands that only save a BANK register or load it back
    elided: BTreeMap<u64, u8>,
    restored: BTreeMap<u64, u64>,
    // the access being lifted becomes one Wasm atomic
    atomic: bool,
    used: u64,
    defd: u64,
    flags: Flags,
    reader: Option<Reader>,
    tails: BTreeSet<u64>,
    pad_tails: BTreeSet<u64>,
    unwind_cases: BTreeMap<u64, String>,
    callees: BTreeSet<u64>,
    promotions: Vec<(String, String)>,
    imports: BTreeSet<String>,
    stats: Stats,
}

// The registers an instruction may change, all of them when it has no translation. A call or syscall returns
// results in x0-x7 with x8 for indirect ones; code that reads another caller-saved register after a call either
// relies on the callee leaving it alone (GCC's -fipa-ra) or never returns there.
pub(crate) fn defs(env: &Env, a: u64, i: &Instruction) -> u64 {
    let mut f = F::new(env);
    match f.inst(a, i) {
        Some(c) if c.contains("SI;") => f.defd | 0x1ff,
        Some(_) => f.defd,
        None => u64::MAX,
    }
}

pub(crate) fn keeps_flags(env: &Env, a: u64, i: &Instruction) -> bool {
    let mut f = F::new(env);
    f.inst(a, i).is_some()
        && matches!(
            (flow(a, i), &f.flags),
            (Flow::Next | Flow::Branch(_), Flags::Kept)
        )
}

// `edited` marks where the C of each instruction starts, for `Optimizations::edit` to take out again, and says whether
// all vector registers need the vector type.
pub(crate) fn lift(env: &Env, entry: u64, hot: bool, edited: Option<bool>) -> Lifted {
    let mut f = F::new(env);
    f.hot = hot && !env.trace;
    // Rules are written against the text with all passes.
    if edited.is_some() {
        f.on = Passes::ALL;
    }
    let end = env.entries[&entry];
    let reach = |insts: &Insts, t: u64, regions: &mut Vec<(u64, u64)>| {
        if env.p.code_end(t).is_some()
            && !insts.contains_key(&t)
            && !env.entries.contains_key(&t)
            && !env.imports.contains_key(&t)
        {
            regions.push((t, env.next_entry(t)));
        }
    };
    // tables as read so far; a table that fails is dropped and its dispatch counts as unrecovered
    let settle = |read: &mut BTreeMap<u64, Table>, tables: &mut Tables| {
        let starts: BTreeSet<u64> = read.values().map(|t| t.base).collect();
        read.retain(|&br, t| {
            let targets = targets(env, t, &starts, entry, end);
            let found = targets.is_some();
            tables.insert(br, targets);
            found
        });
    };
    let (mut regions, mut read, mut seen) = (vec![(entry, end)], BTreeMap::new(), BTreeSet::new());
    while !regions.is_empty() {
        while let Some((start, stop)) = regions.pop() {
            let mut a = start;
            while a < stop && !f.insts.contains_key(&a) {
                let i = env.decode(a);
                f.insts.insert(a, i);
                if let Some(Flow::Jump(t) | Flow::Branch(t)) = i.map(|i| flow(a, &i)) {
                    reach(&f.insts, t, &mut regions);
                }
                a += 4;
            }
        }
        let mut open: Vec<u64> = f
            .insts
            .iter()
            .filter(|&(&a, i)| i.is_some_and(|i| i.opcode == BR) && seen.insert(a))
            .map(|(&a, _)| a)
            .collect();
        // A dispatch is first read alone, taking code without known predecessors as its own targets. Reading
        // repeats while tables turn up, since the targets of one table can lead to the dispatch of another.
        while !open.is_empty() {
            let found = open.len();
            open.retain(|&br| match jump_table(env, &f.insts, &f.tables, br, true) {
                Some(Some(t)) => {
                    read.insert(br, t);
                    false
                }
                Some(None) => {
                    f.tables.insert(br, None);
                    true
                }
                None => false,
            });
            settle(&mut read, &mut f.tables);
            if open.len() == found {
                break;
            }
        }
        // Then each is read against the targets of all the others until the readings agree. A reading that
        // changes is taken for a few rounds; after that a change drops the table, so the rounds end.
        for round in 0.. {
            let changed: Vec<(u64, Option<Table>)> = read
                .iter()
                .filter_map(
                    |(&br, t)| match jump_table(env, &f.insts, &f.tables, br, false) {
                        Some(Some(again)) if again == *t => None,
                        Some(Some(again)) if round < 4 => Some((br, Some(again))),
                        _ => Some((br, None)),
                    },
                )
                .collect();
            if changed.is_empty() {
                break;
            }
            for (br, t) in changed {
                match t {
                    Some(t) => read.insert(br, t),
                    None => read.remove(&br),
                };
                f.tables.insert(br, None);
            }
            settle(&mut read, &mut f.tables);
        }
        for &t in f.tables.values().flatten().flatten() {
            reach(&f.insts, t, &mut regions);
        }
    }
    for (&a, i) in &f.insts {
        if let Some(i) = i
            && let Flow::Jump(t) | Flow::Branch(t) = flow(a, i)
        {
            f.labels.insert(t);
        }
    }
    f.labels.extend(f.tables.values().flatten().flatten());
    f.indexes = read
        .iter()
        .filter(|&(&br, t)| {
            if !f.on.jumps_by_table_index {
                return false;
            }
            let targets = f.tables.get(&br).into_iter().flatten().flatten().count() as u64;
            let mut way = f.insts.range(t.at..br);
            let keeps = |a: u64, i: &Instruction| defs(env, a, i) >> t.index & 1 == 0;
            t.bound == Some(targets) && way.all(|(&a, i)| i.is_some_and(|i| keeps(a, &i)))
        })
        .map(|(&br, t)| (br, t.index))
        .collect();
    let (lo, hi) = (
        *f.insts.keys().next().unwrap_or(&0),
        *f.insts.keys().last().unwrap_or(&0),
    );
    f.jumps = f
        .insts
        .iter()
        .filter_map(|(&a, i)| match i.map(|i| (i.opcode, i.operands[0])) {
            Some((BL, PCOffset(off))) if env.p.setjmp.contains(&a.wrapping_add_signed(off)) => {
                Some(a + 4)
            }
            _ => None,
        })
        .filter(|t| f.insts.contains_key(t))
        .collect();
    f.resume = env.p.landing_pads.range(lo..=hi).copied().collect();
    f.resume.retain(|t| f.insts.contains_key(t));
    f.resume.extend(&f.jumps);
    f.labels.extend(&f.resume);
    f.labels.retain(|t| f.insts.contains_key(t));
    // code below the entry, such as the middle of another function a branch leads into, comes first in the C
    let below = f.insts.range(..entry).next().is_some();
    if below {
        f.labels.insert(entry);
    }
    if f.hot && f.on.doubles_in_scalar_locals && edited != Some(true) {
        let (mut d_used, mut non_d) = (0u32, 0u32);
        for i in f.insts.values().flatten() {
            for o in &i.operands {
                match *o {
                    SIMDRegister(SIMDSizeCode::D, n) => d_used |= 1 << n,
                    SIMDRegister(_, n)
                    | SIMDRegisterElements(_, n, _)
                    | SIMDRegisterElementsLane(_, n, _, _) => non_d |= 1 << n,
                    SIMDRegisterGroup(_, n, _, k) | SIMDRegisterGroupLane(n, _, k, _) => {
                        for j in 0..u16::from(k) {
                            non_d |= 1 << ((n + j) & 31);
                        }
                    }
                    _ => {}
                }
            }
            // Only keep D-only registers whose operations are supported in scalar f64 form.
            if matches!(
                i.opcode,
                ADD | SUB
                    | CMEQ
                    | CMGT
                    | CMGE
                    | CMHI
                    | CMHS
                    | CMTST
                    | CMLT
                    | CMLE
                    | USHL
                    | SSHL
                    | SHL
                    | USHR
                    | SSHR
                    | USRA
                    | SSRA
                    | URSHR
                    | SRSHR
                    | SLI
                    | SRI
                    | NEG
                    | ABS
                    | SCVTF
                    | UCVTF
                    | FCVTZS
                    | FCVTZU
                    | FCVTNS
                    | FCVTNU
                    | FCVTMS
                    | FCVTMU
                    | FCVTPS
                    | FCVTPU
                    | FCVTAS
                    | FCVTAU
                    | AESE
                    | AESD
                    | AESMC
                    | AESIMC
                    | PMULL
                    | PMULL2
                    | SHA1C
                    | SHA1P
                    | SHA1M
                    | SHA1H
                    | SHA1SU0
                    | SHA1SU1
                    | SHA256H
                    | SHA256H2
                    | SHA256SU0
                    | SHA256SU1
                    | SHA512H
                    | SHA512H2
                    | SHA512SU0
                    | SHA512SU1
                    | EOR3
                    | BCAX
                    | XAR
                    | RAX1
                    | ADDP
                    | FADDP
                    | FMAXP
                    | FMINP
                    | FMAXNMP
                    | FMINNMP
                    | DUP
                    | LD1
                    | LD2
                    | LD3
                    | LD4
                    | LD1R
                    | LD2R
                    | LD3R
                    | LD4R
                    | ST1
                    | ST2
                    | ST3
                    | ST4
            ) {
                for o in &i.operands {
                    if let SIMDRegister(SIMDSizeCode::D, n) = *o {
                        // Allow scalar SCVTF/UCVTF/FCVT* only when o[0] or o[1] is GPR, not D-to-D int
                        if !matches!(
                            (i.opcode, i.operands[0], i.operands[1]),
                            (
                                SCVTF | UCVTF,
                                SIMDRegister(SIMDSizeCode::D, _),
                                Register(..)
                            ) | (
                                FCVTZS
                                    | FCVTZU
                                    | FCVTNS
                                    | FCVTNU
                                    | FCVTMS
                                    | FCVTMU
                                    | FCVTPS
                                    | FCVTPU
                                    | FCVTAS
                                    | FCVTAU,
                                Register(..),
                                SIMDRegister(SIMDSizeCode::D, _)
                            )
                        ) {
                            non_d |= 1 << n;
                        }
                    }
                }
            }
        }
        f.scalar_d = d_used & !non_d;
    }
    f.loops = f
        .insts
        .iter()
        .filter_map(|(&a, i)| match i.map(|i| flow(a, &i)) {
            Some(Flow::Jump(t) | Flow::Branch(t)) if t <= a && f.labels.contains(&t) => Some(t),
            _ => None,
        })
        .chain(f.tables.iter().flat_map(|(&a, table)| {
            let back = move |t: &u64| *t <= a;
            table.iter().flatten().copied().filter(back)
        }))
        .collect();

    let returns_flags = env.flag_results.contains(&entry);
    let mut flag_results = BTreeSet::new();
    let mut reload_flags = BTreeSet::new();
    for (&a, i) in &f.insts {
        if let Some(Instruction {
            opcode: BL,
            operands: [PCOffset(off), ..],
        }) = i
        {
            let t = a.wrapping_add_signed(*off);
            if f.insts.contains_key(&(a + 4))
                && !env.imports.contains_key(&t)
                && env.flags_from(a + 4, false, returns_flags)
            {
                flag_results.insert(t);
                reload_flags.insert(a);
            }
        }
    }
    f.defer_flags = f.hot
        && f.on.flags_from_operands
        && !returns_flags
        && reload_flags.is_empty()
        && f.insts.values().flatten().any(|i| {
            i.opcode == BR || (i.opcode == RET && i.operands[0] != Register(SizeCode::X, 30))
        })
        // Entry and return paths can reach the packed form before setting its operands.
        && !env.reads_flags(entry)
        && !f.insts.iter().any(|(&a, i)| {
            i.is_some_and(|i| matches!(i.opcode, BL | BLR))
                && f.insts.contains_key(&(a + 4))
                && env.flags_from(a + 4, true, false)
        });
    let mut code: Vec<Site> = Vec::new();
    let addrs: Vec<u64> = f.insts.keys().copied().collect();
    let index: BTreeMap<u64, usize> = addrs.iter().enumerate().map(|(k, &a)| (a, k)).collect();
    let succs: Vec<Vec<usize>> = addrs
        .iter()
        .map(|&a| {
            let next = index.get(&(a + 4)).copied();
            // a call that does not return continues only to a landing pad at its return address, which a transfer
            // reaches by returning from the call
            let returns = |i: &Instruction| {
                !env.calls_noreturn(a, i) || env.p.landing_pads.contains(&(a + 4))
            };
            let targets = match f.insts[&a].map(|i| (flow(a, &i), returns(&i))) {
                Some((Flow::Next, _) | (Flow::Call, true)) => next.into_iter().collect(),
                Some((Flow::Branch(t), _)) => {
                    next.into_iter().chain(index.get(&t).copied()).collect()
                }
                Some((Flow::Jump(t), _)) => index.get(&t).copied().into_iter().collect(),
                _ => Vec::new(),
            };
            let table = f.tables.get(&a).into_iter().flatten().flatten();
            targets
                .into_iter()
                .chain(table.filter_map(|t| index.get(t).copied()))
                .collect()
        })
        .collect();
    let contract = |t: u64| env.bank.get(&t).copied().unwrap_or_default();
    let mut bank = if env.trace {
        bank::Bank::default()
    } else {
        f.bank(&addrs, &index, &succs, entry)
    };
    f.restored = bank
        .restored
        .iter()
        .map(|(&k, &m)| (addrs[k], m))
        .filter(|(a, _)| !env.p.atomics.contains(a))
        .collect();
    f.elided = bank.elided.iter().map(|(&k, &m)| (addrs[k], m)).collect();
    // a callee may leave, and a caller may pass, an upper half that a local of the lower half alone would lose
    let insts = f.insts.iter().filter_map(|(&a, i)| Some((a, (*i)?)));
    let whole = insts.fold(bank.contract.reads, |m, (a, i)| m | f.bank_changes(a, &i));
    f.scalar_d &= !((whole >> 32) as u32);
    let insts = f.insts.iter().filter_map(|(&a, i)| Some((a, (*i)?)));
    let gives = insts.fold(bank.contract.changes, |m, (a, i)| m | f.bank_reads(a, &i));
    let mut prefetch = false;
    let mut multiply_high = false;
    for &a in &addrs {
        let i = f.insts[&a];
        prefetch |= i.is_some_and(|i| matches!(i.opcode, PRFM | PRFUM));
        multiply_high |= i.is_some_and(|i| i.opcode == UMULH);
        (f.used, f.defd, f.flags, f.reader) = (0, 0, Flags::Kept, None);
        let mut main = String::new();
        if f.labels.contains(&a) {
            write!(main, "L_{a:x}:").unwrap();
        }
        if f.loops.contains(&a) {
            main.push_str("BARRIER; ");
        }
        if env.trace {
            write!(
                main,
                "c->nzcv = nzcv; SO; guest_trace(c, {:#x}); ",
                LOAD_BASE + a
            )
            .unwrap();
        }
        // a word no path reaches is data in the code, such as a literal pool: it traps without counting
        let reached = a == entry
            || f.labels.contains(&a)
            || f.insts.get(&(a - 4)).is_some_and(|p| {
                p.is_some_and(|p| {
                    matches!(flow(a - 4, &p), Flow::Next | Flow::Branch(_) | Flow::Call)
                })
            });
        match i.and_then(|i| f.inst(a, &i)) {
            Some(c) => {
                f.stats.swept += 1;
                f.stats.instructions += 1;
                main.push_str(&c);
                if f.defer_flags && !matches!(f.flags, Flags::Kept | Flags::Set("add" | "sub", _)) {
                    main.push_str(" ft_ = 0;");
                }
            }
            None if !reached => main.push_str(&f.trap(a)),
            None => {
                f.stats.swept += 1;
                *f.stats
                    .unsupported
                    .entry(i.map_or("invalid".into(), |i| name(&i)))
                    .or_default() += 1;
                main.push_str(&f.trap(a));
            }
        }
        // a store no reader claimed keeps every register
        let any = |r: Option<Reader>, c: &str| match (env.trace || r.is_none()) && c.contains("SO;")
        {
            true => Some(Reader::Any),
            false => r,
        };
        let (mut used, defd, flags, mut reader) = (f.used, f.defd, f.flags, any(f.reader, &main));
        f.reader = None;
        let tail = match i {
            Some(i) if f.last_call(a, &i) && !env.calls_noreturn(a, &i) => f.trap(a + 4),
            Some(i)
                if matches!(flow(a, &i), Flow::Next | Flow::Branch(_))
                    && !f.insts.contains_key(&(a + 4))
                    || matches!(flow(a, &i), Flow::Call)
                        && !env.calls_noreturn(a, &i)
                        && !f.insts.contains_key(&(a + 4)) =>
            {
                f.jump(a + 4)
            }
            _ => String::new(),
        };
        let tail_reader = any(f.reader, &tail);
        let (mut changes, mut after) = (0, 0);
        if !env.trace {
            let i = i.as_ref();
            used |= i.map_or(0, |i| f.bank_reads(a, i));
            changes = i.map_or(0, |i| f.bank_changes(a, i));
            if bank.transfers.contains(&index[&a])
                && let Some(Reader::Tail(Target::Indirect)) = reader
            {
                reader = Some(Reader::Tail(Target::Import(ALL)));
            }
            // what the function returns changed is read where it leaves
            if matches!(reader, Some(Reader::Ret | Reader::Tail(_) | Reader::Tails)) {
                used |= bank.contract.changes;
            }
            if tail_reader.is_some() {
                after = bank.contract.changes | i.map_or(0, |i| f.bank_reads(a, i));
            }
        }
        code.push(Site {
            changes,
            after,
            main,
            tail,
            used,
            defd,
            flags,
            reader,
            tail_reader,
        });
    }

    if f.on.shared_memory_bases && !env.trace && edited.is_none() && (f.hot || !f.loops.is_empty())
    {
        memory::group(&f, &addrs, &mut code);
    }
    let nums = if multiply_high && f.on.divisions_written_back && !env.trace {
        arithmetic::quotients(&f, &addrs, &mut code)
    } else {
        Vec::new()
    };
    if prefetch && f.on.prefetches && !env.trace {
        prefetch::lower(&f, &addrs, &mut code);
    }
    let calls: Vec<bool> = code.iter().map(|c| c.main.contains("SI;")).collect();
    let falls = |k: usize| {
        matches!(
            f.insts[&addrs[k]].map(|i| flow(addrs[k], &i)),
            Some(Flow::Next | Flow::Branch(_) | Flow::Call)
        ) && addrs.get(k + 1) == Some(&(addrs[k] + 4))
    };
    let written = code.iter().fold(bank.contract.changes, |m, s| m | s.defd);
    let used = code.iter().fold(written, |m, s| m | s.used);
    // with --trace every register is loaded at entry and after calls, so no local copy is ever out of date
    let all = if env.trace { used } else { 0 };

    // A landing pad reads the caller's locals at the call. A longjmp reloads all registers.
    let pads: Vec<_> = calls
        .iter()
        .enumerate()
        .map(|(k, &call)| {
            if !call || f.resume.is_empty() {
                return None;
            }
            let pad = f.pad(addrs[k]).filter(|p| !f.jumps.contains(p))?;
            index.get(&pad).copied()
        })
        .collect();
    let at_call = |k: usize, live: &[u64]| {
        let pad = pads[k].map_or(0, |t| live[t] & BANK & !env.shared.changes);
        code[k].used | pad
    };
    let mut live = vec![0u64; addrs.len()];
    let mut live_out = vec![0u64; addrs.len()];
    // what a call may change
    let lost: Vec<u64> = code.iter().map(|c| CALLER_SAVED | c.changes).collect();
    let kill = |k: usize| code[k].defd | if calls[k] { lost[k] } else { 0 };
    let mut changed = true;
    while changed {
        changed = false;
        for k in (0..addrs.len()).rev() {
            let out = succs[k].iter().fold(code[k].after, |m, &s| m | live[s]);
            let inn = at_call(k, &live) | (out & !kill(k));
            if inn != live[k] || out != live_out[k] {
                (live[k], live_out[k], changed) = (inn, out, true);
            }
        }
    }
    let reload = |k: usize| (live_out[k] | all) & lost[k] & used;
    for (k, edges) in succs.iter().enumerate() {
        let next = edges.iter().map(|&t| live[t]);
        certify(entry, k, at_call(k, &live), kill(k), live[k], next.clone());
        if calls[k] {
            certify(entry, k, 0, !lost[k], reload(k), next);
        }
    }
    let first = index[&entry];
    if !env.trace && !f.resume.is_empty() && !env.parts.contains(&entry) {
        bank.contract.reads |= live[first] & BANK;
    }
    let passed = if env.trace {
        ALL
    } else {
        !BANK | bank.contract.reads
    };
    let loaded = (live[first] | all) & used & passed;
    if env.parts.contains(&entry) {
        assert_eq!(
            live[first] & used & !passed,
            0,
            "f_{entry:x} reads registers no jump passes on"
        );
    }

    // Registers whose local copy is newer than Ctx on every path (dirty). Ctx takes them where it is read. A path that
    // leaves a register dirty stores it where it meets a path that does not, so a store in a loop body is made once on
    // the way in. Nothing is dirty at entry, after a call or at a resume point: each register there matches Ctx or
    // holds a value no later code reads.
    // A BANK register is in its local wherever it is read, and any call may leave its slot in Ctx changed.
    let banked = if env.trace { 0 } else { BANK & used };
    let n = addrs.len();
    let starts: Vec<usize> = [entry].iter().chain(&f.resume).map(|a| index[a]).collect();
    let (mut dirty, mut seen) = (vec![0u64; n], vec![false; n]);
    let mut work = starts.clone();
    for &k in &work {
        (seen[k], dirty[k]) = (true, banked);
    }
    let out = |k: usize, dirty: &[u64], writes| match calls[k] {
        true => banked,
        false => dirty[k] | writes,
    };
    while let Some(k) = work.pop() {
        let d = out(k, &dirty, code[k].defd);
        for &t in &succs[k] {
            let d = if seen[t] { dirty[t] & d } else { d };
            if !seen[t] || d != dirty[t] {
                seen[t] = true;
                dirty[t] = d;
                work.push(t);
            }
        }
    }

    // Dual to liveness: a dirty successor needs a write here or an already dirty predecessor.
    for &k in &starts {
        assert_eq!(
            dirty[k] & !banked,
            0,
            "dirty entry in f_{entry:x} at site {k}"
        );
    }
    for (k, edges) in succs.iter().enumerate().filter(|(k, _)| seen[*k]) {
        let (writes, before) = match calls[k] {
            true => (0, banked),
            false => (code[k].defd, dirty[k]),
        };
        certify(entry, k, 0, writes, before, edges.iter().map(|&t| dirty[t]));
    }

    let groups = match f.hot && f.on.one_nan_test_per_run {
        true => arithmetic::fuse(&f, &addrs, &mut code, &succs, &dirty),
        false => Vec::new(),
    };

    // the flags each instruction finds, where every path sets them the same way
    let mut found: Vec<Option<Flags>> = vec![None; n];
    let mut work = starts;
    for &k in &work {
        found[k] = Some(Flags::Other);
    }
    while let Some(k) = work.pop() {
        let out = match (calls[k], code[k].flags) {
            (true, _) => Flags::Other,
            (false, Flags::Kept) => found[k].unwrap_or(Flags::Other),
            (false, set) => set,
        };
        for &t in &succs[k] {
            let merged = match found[t] {
                None => out,
                Some(old) if old == out => continue,
                Some(_) => Flags::Other,
            };
            if found[t] != Some(merged) {
                found[t] = Some(merged);
                work.push(t);
            }
        }
    }

    // Each store becomes a marker @<point>@ that `Stores::emit` fills with what may be read from Ctx after it
    let exits = if returns_flags {
        BTreeMap::new()
    } else {
        frame::exits(&f, entry, &index, &code)
    };
    let mut ordinary = Vec::new();
    let mut points = Vec::new();
    let mut point = |site: usize, cand: u64, at: At| {
        points.push(Point { site, cand, at });
        format!("@{}@", points.len() - 1)
    };
    let mut body = match below {
        true => format!("goto L_{entry:x};\n"),
        false => String::new(),
    };
    let get_r = |n: u64| get_reg(n, f.scalar_d);
    for (
        k,
        Site {
            main,
            tail,
            used: _,
            defd,
            changes: _,
            after: _,
            flags: _,
            reader,
            tail_reader: _,
        },
    ) in code.iter().enumerate()
    {
        let cand = dirty[k] | defd;
        let mut main = match reader {
            Some(Reader::Call(Target::Entry(address))) => {
                let (before, call) = main.split_once("SO;").expect("direct call stores");
                let (call, after) = call.split_once("SI;").expect("direct call reloads");
                let at = At::Direct(*address, ordinary.len());
                ordinary.push(call.to_owned());
                format!("{before}{}{after}", point(k, cand, at))
            }
            Some(Reader::Ret) => {
                let flags = if returns_flags {
                    "c->nzcv = nzcv; "
                } else {
                    ""
                };
                main.replace(
                    "SO; return;",
                    &format!("{flags}{}", point(k, cand, At::Return)),
                )
            }
            Some(_) => main.replace("SO;", &point(k, cand, At::Main)),
            None => main.clone(),
        };
        if calls[k] {
            main = main.replace("SI;", &format!("{};", regs(reload(k), &get_r)));
            if reload_flags.contains(&addrs[k]) {
                main.push_str(" nzcv = c->nzcv;");
            }
        }
        if main.contains("cc(nzcv, ") {
            let test = match found[k].filter(|_| f.on.flags_from_operands) {
                Some(Flags::Set(op, bits)) => Some(format!("c{op}{bits}(fa_, fb_, ")),
                Some(Flags::Conditional(op, bits, mask)) => {
                    Some(format!("CC_IF(c{op}{bits}, {mask:#x}, "))
                }
                _ if f.defer_flags => Some(format!("cc({}, ", f.packed())),
                _ => None,
            };
            if let Some(test) = test {
                main = main.replace("cc(nzcv, ", &test);
            }
        }
        let d = out(k, &dirty, *defd);
        let mut fall = String::new();
        let mut targets = succs[k].clone();
        targets.sort_unstable();
        targets.dedup();
        for t in targets {
            if let Some(&restored) = exits.get(&(k, t)) {
                let ret = point(k, cand, At::FrameExit(restored));
                main = main.replace(&format!("goto L_{:x};", addrs[t]), &format!("{{{ret}}}"));
                continue;
            }
            if d & !dirty[t] == 0 {
                continue;
            }
            let flush = point(k, d & !dirty[t], At::Edge(t));
            let goto = format!("goto L_{:x};", addrs[t]);
            main = main.replace(&goto, &format!("{{{flush}{goto}}}"));
            if t == k + 1 && falls(k) {
                fall = flush;
            }
        }
        let tail = if tail.is_empty() {
            String::new()
        } else {
            tail.replace("SO;", &point(k, d, At::Tail))
        };
        if edited.is_some() {
            write!(body, "\0{:x}\0", addrs[k]).unwrap();
        }
        writeln!(body, "{main}{fall}{tail}").unwrap();
    }
    if edited.is_some() {
        write!(body, "\0{:x}\0", u64::MAX).unwrap();
    }

    if !f.unwind_cases.is_empty() {
        write!(body, "unwind_: switch (c->x[30]) {{").unwrap();
        for (t, sp) in &f.unwind_cases {
            let resume = if f.resume.contains(t) {
                format!("goto R_{t:x};")
            } else {
                format!("goto T_{t:x};")
            };
            write!(
                body,
                " case {:#x}: if (c->sp == {sp}) {{{resume}}} break;",
                LOAD_BASE + t
            )
            .unwrap();
        }
        writeln!(body, " }} UNWIND_END").unwrap();
    }
    for t in &f.resume {
        // a longjmp brings back the registers of its setjmp; at a landing pad the locals still hold those of the call
        let all = if f.jumps.contains(t) { "RA" } else { "RP" };
        writeln!(body, "R_{t:x}: {all}; goto L_{t:x};").unwrap();
    }
    for t in &f.pad_tails {
        let put = match contract(*t).reads & banked {
            0 => String::new(),
            m => regs(m, &|n| put_reg(n, f.scalar_d)) + "; ",
        };
        writeln!(body, "T_{t:x}: {put}TAIL(f_{t:x});").unwrap();
    }
    let mut c = String::new();
    for n in bits(f.restored.values().fold(0, |m, mask| m | mask)) {
        let low = if n < 32 { "" } else { "[0]" };
        writeln!(c, "const u64 entry_{} = {}{low};", local(n), slot(n, 0)).unwrap();
    }
    if !nums.is_empty() {
        write!(c, "u64 ").unwrap();
        for (i, Division { number, .. }) in nums.iter().enumerate() {
            if i > 0 {
                c.push_str(", ");
            }
            write!(c, "num_{number} = 0").unwrap();
        }
        c.push_str(";\n");
    }
    if f.defer_flags {
        c.push_str("u32 ft_ = 0;\n");
    }
    let jdecl: Vec<String> = f.jumps.iter().map(|j| format!("j_{j:x} = 0")).collect();
    if !jdecl.is_empty() {
        writeln!(c, "u64 {};", jdecl.join(", ")).unwrap();
    }
    if body.contains("pages_") {
        c.push_str("u64 pages_ = __builtin_wasm_memory_size(0);\n");
    }
    if body.contains("nzcv") {
        let init = match env.reads_flags(entry) {
            true => "(u32)c->nzcv",
            false => "0",
        };
        writeln!(c, "u32 nzcv = {init};").unwrap();
    }
    if body.contains("fa_") {
        c.push_str("u64 fa_ = 0, fb_ = 0;\n");
    }
    if body.contains("fg_") {
        c.push_str("int fg_ = 0;\n");
    }
    if f.excl {
        c.push_str("u64 ea = -1, ev = 0, ev2 = 0;\n");
    }
    c.push_str(&body);
    c.push_str(if c.contains(": RP;") {
        "}\n#undef RP\n#undef RA\n"
    } else {
        "}\n#undef RA\n"
    });
    f.stats.functions = 1;
    let mut start = Vec::with_capacity(n + 1);
    let mut succ = Vec::new();
    for t in &succs {
        start.push(succ.len() as u32);
        succ.extend(t.iter().map(|&t| t as u32));
    }
    start.push(succ.len() as u32);
    let syncs = code
        .iter()
        .enumerate()
        .filter(|(_, s)| s.reader.is_some() || s.tail_reader.is_some())
        .map(|(k, s)| Sync {
            site: k as u32,
            main: s.reader,
            tail: s.tail_reader,
            reload: reload(k),
        })
        .collect();
    let mut jumps = Vec::new();
    for &k in &bank.exits {
        for r in [code[k].reader, code[k].tail_reader].into_iter().flatten() {
            match r {
                Reader::Tail(Target::Entry(a) | Target::Wrap(a)) => jumps.push(Some(a)),
                Reader::Tail(Target::Indirect) => jumps.push(None),
                Reader::Tails => jumps.extend(f.tails.iter().map(|&a| Some(a))),
                _ => {}
            }
        }
    }
    let mut readers = code
        .iter()
        .flat_map(|s| [s.reader, s.tail_reader])
        .flatten();
    let by_pointer = readers.any(|r| {
        matches!(
            r,
            Reader::Call(Target::Indirect) | Reader::Tail(Target::Indirect) | Reader::Tails
        )
    });
    // A typed leaf must return through x30 unchanged, without touching callee-saved registers.
    let leaf = if !env.trace
        && f.on.typed_leaf_calls
        && f.resume.is_empty()
        && !env.reads_flags(entry)
        && written & (X30 | CALLEE_SAVED) == 0
        && loaded & !(0x1ff | 0xff << 32) == 0
        && code.iter().all(|site| {
            site.tail_reader.is_none() && matches!(site.reader, None | Some(Reader::Ret))
        }) {
        if written & 1 != 0
            && code.iter().enumerate().all(|(k, site)| {
                !matches!(site.reader, Some(Reader::Ret)) || (loaded | dirty[k]) & 1 != 0
            })
        {
            LeafKind::U64
        } else if written & (1 | (1 << 32)) == 0 {
            LeafKind::Void
        } else if loaded != 0 && edited.is_none() {
            // A conditional x0 or vector result can still go through Ctx.
            LeafKind::Inputs
        } else {
            LeafKind::None
        }
    } else {
        LeafKind::None
    };
    Lifted {
        c,
        callees: f.callees,
        flag_results,
        promotions: f.promotions,
        tables: read.values().map(|t| t.base).collect(),
        divisions: nums,
        imports: f.imports,
        stats: f.stats,
        groups,
        stores: Stores {
            entry,
            paired: f.hot && f.on.paired_saves,
            scalar_d: f.scalar_d,
            used,
            leaf,
            banked,
            contract: bank.contract,
            gives,
            by_pointer,
            jumps,
            ordinary,
            first: first as u32,
            loaded,
            tails: f.tails.into_iter().collect(),
            defd: code.iter().map(|s| s.defd).collect(),
            start,
            succ,
            syncs,
            points,
        },
    }
}

const ALL: u64 = u64::MAX;
const CALLEE_SAVED: u64 = !CALLER_SAVED;
const X30: u64 = 1 << 30;
// The runtime reads arguments and the frame through Ctx.
const FRAME: u64 = CALLEE_SAVED & !BANK;
const ARGUMENTS: u64 = 0x1ff | 0xff << 32 | FRAME | X30;

#[derive(Clone, Copy)]
enum At {
    Main,
    Direct(u64, usize),
    Return,
    FrameExit(u64),
    Tail,
    Edge(usize),
}

struct Point {
    site: usize,
    cand: u64,
    at: At,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum LeafKind {
    #[default]
    None,
    U64,
    Void,
    Inputs,
}

// A function's control flow and stores, for the registers each store keeps
#[derive(Default)]
pub(crate) struct Stores {
    entry: u64,
    paired: bool,
    scalar_d: u32,
    used: u64,
    leaf: LeafKind,
    // the BANK registers among them, kept in locals only
    banked: u64,
    pub contract: bank::Contract,
    // BANK registers it stores to Ctx for others, and whether it calls or jumps through a pointer
    gives: u64,
    by_pointer: bool,
    // the functions it jumps to, none for one a register holds
    jumps: Vec<Option<u64>>,
    ordinary: Vec<String>,
    first: u32,
    loaded: u64,
    // functions that return to this function's caller from a site with no reader of its own: landing pads in other
    // pieces, and jump-table cases that leave the function
    tails: Vec<u64>,
    defd: Vec<u64>,
    start: Vec<u32>,
    succ: Vec<u32>,
    // by site, ascending
    syncs: Vec<Sync>,
    points: Vec<Point>,
}

// a site that stores registers: what reads Ctx after its main part and after its fallthrough, and what it reloads
#[derive(Clone, Copy)]
struct Sync {
    site: u32,
    main: Option<Reader>,
    tail: Option<Reader>,
    reload: u64,
}

// What each translated function reads from Ctx at entry (inn), itself or through what it calls before storing, and
// what its callers read after it returns (out). Direct calls and jumps between translated functions follow whatever
// convention the code has, as hand-written assembly passing values in other registers does; calls and returns across
// imports and the runtime follow the AAPCS64. Indirect calls also pass all scratch registers.
pub(crate) struct Needs {
    pub index: BTreeMap<u64, usize>,
    inn: Vec<u64>,
    out: Vec<u64>,
    leaves: Vec<Option<Leaf>>,
    inputs: BTreeMap<u64, BTreeSet<u64>>,
    shared: bank::Contract,
}

impl Needs {
    pub fn direct_inputs(
        &mut self,
        lifted: &BTreeMap<u64, Lifted>,
        edges: impl Iterator<Item = (u64, u64)>,
    ) -> usize {
        for (a, b) in edges {
            let (Some(caller), Some(callee)) = (lifted.get(&a), lifted.get(&b)) else {
                continue;
            };
            let s = &callee.stores;
            if s.leaf == LeafKind::Inputs
                && caller
                    .stores
                    .points
                    .iter()
                    .any(|p| matches!(p.at, At::Direct(t, _) if t == b) && p.cand & s.loaded != 0)
            {
                self.inputs.entry(b).or_default().insert(a);
                self.leaves[self.index[&b]] = Some(Leaf {
                    entry: b,
                    args: s.loaded,
                    scalar_d: s.scalar_d,
                    void: true,
                });
            }
        }
        self.inputs.values().map(BTreeSet::len).sum()
    }

    // Whether a function reads registers that AAPCS64 does not make its arguments
    pub fn unusual(&self, a: u64) -> bool {
        self.inn[self.index[&a]] & !ARGUMENTS != 0
    }

    fn inn(&self, t: Target) -> u64 {
        match t {
            Target::Entry(a) => self.inn[self.index[&a]],
            Target::Wrap(a) => self.inn[self.index[&a]] | ARGUMENTS,
            Target::Import(m) => m,
            Target::Indirect => !BANK | self.shared.reads,
        }
    }
}

#[derive(Clone, Copy)]
struct Leaf {
    entry: u64,
    args: u64,
    scalar_d: u32,
    void: bool,
}

fn local(n: u64) -> String {
    match n {
        31 => "sp".to_owned(),
        0..31 => format!("x{n}"),
        _ => format!("v{}", n - 32),
    }
}

fn slot(n: u64, scalar_d: u32) -> String {
    match n {
        31 => "c->sp".to_owned(),
        0..31 => format!("c->x[{n}]"),
        _ if scalar_d >> (n - 32) & 1 != 0 => format!("((f64x2)c->v[{}])[0]", n - 32),
        _ => format!("c->v[{}]", n - 32),
    }
}

impl Leaf {
    fn signature(self) -> String {
        let ret = if self.void { "void" } else { "u64" };
        let mut s = format!("{ret} leaf_{:x}(Ctx *c", self.entry);
        for n in bits(self.args) {
            let ty = if n < 32 {
                "u64"
            } else if self.scalar_d >> (n - 32) & 1 != 0 {
                "f64"
            } else {
                "v128"
            };
            write!(s, ", {ty} {}", local(n)).unwrap();
        }
        s + ")"
    }

    fn call(self, dirty: u64, caller_scalar_d: u32) -> String {
        let mut s = format!("leaf_{:x}(c", self.entry);
        for n in bits(self.args) {
            let callee_f64 = n >= 32 && self.scalar_d >> (n - 32) & 1 != 0;
            let caller_f64 = n >= 32 && caller_scalar_d >> (n - 32) & 1 != 0;
            let arg = if dirty >> n & 1 == 1 {
                let loc = local(n);
                match (caller_f64, callee_f64) {
                    (false, true) => format!("((f64x2){loc})[0]"),
                    (true, false) => format!("(v128)(f64x2){{{loc}}}"),
                    _ => loc,
                }
            } else {
                slot(n, self.scalar_d)
            };
            write!(s, ", {arg}").unwrap();
        }
        s + ");"
    }
}

impl Stores {
    fn successors(&self, k: usize) -> impl Iterator<Item = usize> {
        self.succ[self.start[k] as usize..self.start[k + 1] as usize]
            .iter()
            .map(|&t| t as usize)
    }

    fn after(&self, v: &[u64], k: usize) -> u64 {
        self.successors(k).fold(0, |m, t| m | v[t])
    }

    // A backward may-analysis over the sites to its fixpoint of what holds before each site. A site without a store
    // passes on what it does not write; one with a store adds what `at(sync, after)` says its main part (m) and its
    // fallthrough (t) keep, and only a conditional tail call or trap passes on the rest.
    fn backward(&self, mut at: impl FnMut(usize, u64) -> (u64, u64)) -> Vec<u64> {
        let n = self.defd.len();
        let mut v = vec![0u64; n];
        let mut changed = true;
        while changed {
            changed = false;
            let mut r = self.syncs.len();
            for k in (0..n).rev() {
                let sync = match r.checked_sub(1) {
                    Some(i) if self.syncs[i].site as usize == k => {
                        r = i;
                        Some(i)
                    }
                    _ => None,
                };
                let a = self.after(&v, k);
                let (m, t) = sync.map_or((0, 0), |i| at(i, a));
                let w = match sync.and_then(|i| self.syncs[i].main) {
                    None => a & !self.defd[k],
                    Some(Reader::Tail(_) | Reader::Tails | Reader::Trap) => m | a & !self.defd[k],
                    Some(_) => m,
                } | t;
                if w != v[k] {
                    (v[k], changed) = (w, true);
                }
            }
        }
        v
    }

    // Registers whose Ctx slot may be read before this function stores them again, before each site, and what each
    // store keeps
    fn live(
        &self,
        needs: &Needs,
        out: u64,
        nothrow: &BTreeSet<u64>,
    ) -> (Vec<u64>, Vec<(u64, u64)>) {
        // what a caller reads of the bank though this function does not return it changed was in Ctx at entry
        let out = out & (!BANK | self.contract.changes);
        let read = |r: Option<Reader>, reload: u64, after: u64| match r {
            None => 0,
            Some(Reader::Call(t)) => {
                let saved = match t {
                    Target::Entry(a) if nothrow.contains(&a) => 0,
                    _ => FRAME,
                };
                saved | X30 | needs.inn(t) | reload | after
            }
            Some(Reader::Tail(t)) => FRAME | X30 | needs.inn(t) | out,
            Some(Reader::Tails) => self
                .tails
                .iter()
                .fold(FRAME | X30 | needs.inn(Target::Indirect) | out, |m, &a| {
                    m | needs.inn[needs.index[&a]]
                }),
            Some(Reader::Ret) => out,
            Some(Reader::Trap) => X30,
            Some(Reader::Any) => ALL,
        };
        let mut masks = vec![(0, 0); self.syncs.len()];
        let cl = self.backward(|i, a| {
            let Sync {
                main, tail, reload, ..
            } = self.syncs[i];
            // after a call whose fallthrough leaves the function, the next function reads Ctx
            let t = read(tail, 0, 0);
            masks[i] = (read(main, reload, a | t), t);
            // the site itself stores its locals
            (masks[i].0 & !self.banked, t & !self.banked)
        });
        let mut syncs = self.syncs.iter().zip(&masks).peekable();
        for (k, &live) in cl.iter().enumerate() {
            let next = || self.successors(k).map(|t| cl[t]);
            let observed = match syncs.next_if(|(s, _)| s.site as usize == k) {
                Some((s, &(main, tail))) => {
                    if matches!(s.main, Some(Reader::Call(_))) {
                        certify(self.entry, k, s.reload | tail, 0, main, next());
                    }
                    main | tail
                }
                None => 0,
            };
            certify(
                self.entry,
                k,
                observed & !self.banked,
                self.defd[k],
                live,
                next(),
            );
        }
        (cl, masks)
    }

    // The function's C without stores, the same whoever calls it
    pub(crate) fn plain(&self, c: &str) -> String {
        let marker = |part: &str| match self.points[part.parse::<usize>().expect("store marker")].at
        {
            At::Direct(_, call) => self.ordinary[call].as_str(),
            At::Return | At::FrameExit(_) => "return;",
            _ => "",
        };
        let parts = c.split('@').enumerate();
        parts
            .map(|(i, part)| if i % 2 == 0 { part } else { marker(part) })
            .collect()
    }

    // what this function reads from Ctx at entry, and what each translated callee's caller reads after it returns
    pub(crate) fn summary(
        &self,
        needs: &Needs,
        out: u64,
        nothrow: &BTreeSet<u64>,
    ) -> (u64, Vec<(Target, u64)>) {
        // what the caller reads after this function returns is the caller's to keep, not this function's to read
        let (own, _) = self.live(needs, 0, nothrow);
        let (cl, masks) = self.live(needs, out, nothrow);
        let mut outs: Vec<(Target, u64)> = self
            .tails
            .iter()
            .map(|&p| (Target::Entry(p), out))
            .collect();
        for (s, (_, fall)) in self.syncs.iter().zip(masks) {
            for r in [s.main, s.tail].into_iter().flatten() {
                match r {
                    Reader::Call(t @ (Target::Entry(_) | Target::Wrap(_))) => {
                        outs.push((t, s.reload | self.after(&cl, s.site as usize) | fall))
                    }
                    Reader::Tail(t @ (Target::Entry(_) | Target::Wrap(_))) => outs.push((t, out)),
                    _ => {}
                }
            }
        }
        (
            (own[self.first as usize] | self.loaded) & !BANK | self.contract.reads,
            outs,
        )
    }

    // The function's C with each store keeping the registers that may be read from Ctx after it. A path that leaves
    // a register dirty stores it where it meets a path that does not only if a later store would keep it.
    pub(crate) fn emit(&self, c: &str, needs: &Needs, k: usize, nothrow: &BTreeSet<u64>) -> String {
        let (kept, masks) = self.live(needs, needs.out[k], nothrow);
        let sync = |site: usize| {
            self.syncs
                .binary_search_by_key(&(site as u32), |s| s.site)
                .ok()
        };
        let mut text = String::with_capacity(c.len());
        let entry = self.entry;
        // Callers publish arguments as separate words. A vector load spanning
        // two such stores stalls forwarding. Pair only the saved-register bank: x19 with x20 up to x27 with x28.
        let pairs = |mask: u64| match self.paired {
            true => mask & mask >> 1 & CALLEE_SAVED & CALLEE_SAVED >> 1 & 0x2aa9_5555,
            false => 0,
        };
        let scalar_d = self.scalar_d;
        let put_r = |n: u64| put_reg(n, scalar_d);
        let get_r = |n: u64| get_reg(n, scalar_d);
        let saves = |mask| {
            let first = pairs(mask);
            regs(mask & !(first << 1), &|n| {
                if first >> n & 1 != 0 {
                    format!("(*(V128*)(c->x + {n}) = (v128){{x{n}, x{}}})", n + 1)
                } else {
                    put_r(n)
                }
            })
        };
        let leaf = needs.leaves[k];
        let loaded = self.loaded;
        let args = leaf.map_or(0, |l| l.args);
        let header = leaf.map_or_else(|| format!("void f_{entry:x}(Ctx *c)"), Leaf::signature);
        writeln!(text, "#define RA {}", regs(self.used, &get_r)).unwrap();
        if c.contains(": RP;") {
            let pads = regs(self.used & (!self.banked | needs.shared.changes), &get_r);
            writeln!(text, "#define RP {pads}").unwrap();
        }
        writeln!(text, "{header} {{").unwrap();
        let first = pairs(loaded & !args);
        for n in bits(first) {
            // Keep LLVM from splitting a single checked load into two Memory64 accesses.
            writeln!(
                text,
                "v128 pair_{n} = *(V128*)(c->x + {n}); __asm__(\"\" : \"+r\"(pair_{n}));"
            )
            .unwrap();
        }
        let sd_mask = (scalar_d as u64) << 32;
        for (ty, mask, zero) in [
            ("u64", 0xffff_ffff, "0"),
            ("f64", sd_mask, "0.0"),
            ("v128", (0xffff_ffff << 32) & !sd_mask, "{}"),
        ] {
            let vars = self.used & !args & mask;
            if vars != 0 {
                let declarations = regs(vars, &|n| {
                    let value = if first >> n & 1 != 0 {
                        format!("pair_{n}[0]")
                    } else if (first << 1) >> n & 1 != 0 {
                        format!("pair_{}[1]", n - 1)
                    } else if loaded >> n & 1 != 0 {
                        slot(n, scalar_d)
                    } else {
                        zero.to_string()
                    };
                    format!("{} = {value}", local(n))
                });
                writeln!(text, "{ty} {declarations};").unwrap();
            }
        }
        for (i, part) in c.split('@').enumerate() {
            if i % 2 == 0 {
                text.push_str(part);
                continue;
            }
            let p = &self.points[part.parse::<usize>().expect("store marker")];
            let keep = match p.at {
                At::Main | At::Direct(..) | At::Return => {
                    p.cand & sync(p.site).map_or(ALL, |i| masks[i].0)
                }
                At::Tail => p.cand & sync(p.site).map_or(ALL, |i| masks[i].1),
                At::Edge(t) => p.cand & kept[t],
                // what the skipped epilogue would restore is still in Ctx
                At::FrameExit(restored) => p.cand & !restored & needs.out[k],
            };
            // The typed entry returns x0 itself, including at joins with a clean predecessor.
            let keep = if leaf.is_some_and(|l| !l.void) {
                keep & !1
            } else {
                keep
            };
            match p.at {
                At::Direct(a, slow) => {
                    let i = sync(p.site).expect("direct call");
                    let mut reload = self.syncs[i].reload;
                    let callee = needs.leaves[needs.index[&a]].filter(|_| {
                        needs
                            .inputs
                            .get(&a)
                            .is_none_or(|callers| callers.contains(&entry))
                    });
                    match callee {
                        Some(l) => {
                            let after = self.after(&kept, p.site) | masks[i].1;
                            let ret_mask = if l.void { 0 } else { 1 };
                            let later = (after | reload) & !ret_mask;
                            // A clean argument comes from Ctx; a dirty one must have reached the ordinary ABI.
                            certify(entry, p.site, l.args, 0, masks[i].0, std::iter::once(later));
                            assert_eq!(keep, p.cand & masks[i].0);
                            // The direct return supplies x0 when non-void. Every other later reader still sees Ctx.
                            certify(
                                entry,
                                p.site,
                                (reload | masks[i].1) & !ret_mask,
                                ret_mask,
                                later,
                                self.successors(p.site).map(|t| kept[t]),
                            );
                            // Arguments pass directly and the leaf never reads the link register.
                            let stores = keep & (!(l.args | X30) | later);
                            let dst = if !l.void && reload & 1 != 0 {
                                "x0 = "
                            } else {
                                ""
                            };
                            let save = if !l.void && after & 1 != 0 {
                                "c->x[0] = "
                            } else {
                                ""
                            };
                            write!(
                                text,
                                "{}; {{ extern {}; {dst}{save}{} }} ",
                                saves(stores),
                                l.signature(),
                                l.call(p.cand, scalar_d)
                            )
                            .unwrap();
                            reload &= !ret_mask;
                        }
                        None => write!(text, "{};{}", saves(keep), self.ordinary[slow]).unwrap(),
                    }
                    write!(text, "{};", regs(reload, &get_r)).unwrap();
                }
                At::FrameExit(_) if keep == 0 => text.push_str("return;"),
                At::Return | At::FrameExit(_) => {
                    let result = if leaf.is_some_and(|l| !l.void) {
                        " x0"
                    } else {
                        ""
                    };
                    write!(text, "{}; return{result};", saves(keep)).unwrap();
                }
                At::Edge(_) if keep == 0 => {}
                At::Edge(_) => write!(text, "{}; ", saves(keep)).unwrap(),
                _ => write!(text, "{};", saves(keep)).unwrap(),
            }
        }
        if let Some(l) = leaf {
            let assign = if l.void { "" } else { "c->x[0] = " };
            writeln!(
                text,
                "void f_{entry:x}(Ctx *c) {{ {assign}{} }}",
                l.call(0, scalar_d)
            )
            .unwrap();
        }
        text
    }
}

// The fixpoint over all functions of what their stores keep: inn grows from callees to callers, out from callers to
// callees, each function summarized again when what it depends on grew
pub(crate) fn needs(lifted: &BTreeMap<u64, Lifted>, env: &Env) -> Needs {
    let nothrow = &env.nothrow;
    let index: BTreeMap<u64, usize> = lifted.keys().enumerate().map(|(k, &a)| (a, k)).collect();
    let funcs: Vec<&Lifted> = lifted.values().collect();
    let mut callers = vec![Vec::new(); funcs.len()];
    let mut leaves = vec![None; funcs.len()];
    for (k, l) in funcs.iter().enumerate() {
        for &a in &l.stores.tails {
            callers[index[&a]].push(k);
        }
        for r in l.stores.syncs.iter().flat_map(|s| [s.main, s.tail]) {
            if let Some(
                Reader::Call(Target::Entry(a) | Target::Wrap(a))
                | Reader::Tail(Target::Entry(a) | Target::Wrap(a)),
            ) = r
            {
                let g = index[&a];
                callers[g].push(k);
                let callee = &funcs[g].stores;
                if matches!(r, Some(Reader::Call(Target::Entry(_))))
                    && matches!(callee.leaf, LeafKind::U64 | LeafKind::Void)
                {
                    leaves[g] = Some(Leaf {
                        entry: a,
                        args: callee.loaded,
                        scalar_d: callee.scalar_d,
                        void: callee.leaf == LeafKind::Void,
                    });
                }
            }
        }
    }
    let mut needs = Needs {
        index,
        leaves,
        inputs: BTreeMap::new(),
        inn: vec![0; funcs.len()],
        out: vec![!BANK | env.shared.changes; funcs.len()],
        shared: env.shared,
    };
    let mut todo: Vec<usize> = (0..funcs.len()).collect();
    while !todo.is_empty() {
        let sums: Vec<(u64, Vec<(Target, u64)>)> = todo
            .par_iter()
            .map(|&k| funcs[k].stores.summary(&needs, needs.out[k], nothrow))
            .collect();
        let mut next = BTreeSet::new();
        for (&k, (inn, outs)) in todo.iter().zip(sums) {
            if inn != needs.inn[k] {
                needs.inn[k] = inn;
                next.extend(&callers[k]);
            }
            for (t, m) in outs {
                if let Target::Entry(a) | Target::Wrap(a) = t {
                    let g = needs.index[&a];
                    if needs.out[g] | m != needs.out[g] {
                        needs.out[g] |= m;
                        next.insert(g);
                    }
                }
            }
        }
        todo = next.into_iter().collect();
    }
    // Check the converged summaries against all callers, including recursive edges.
    funcs.par_iter().enumerate().for_each(|(k, function)| {
        let stores = &function.stores;
        let (inn, outs) = stores.summary(&needs, needs.out[k], nothrow);
        certify(
            stores.entry,
            stores.first as usize,
            inn,
            0,
            needs.inn[k],
            std::iter::empty(),
        );
        for (t, read) in outs {
            if let Target::Entry(a) | Target::Wrap(a) = t {
                certify(
                    a,
                    0,
                    read,
                    0,
                    needs.out[needs.index[&a]],
                    std::iter::empty(),
                );
            }
        }
    });
    needs
}

fn bits(m: u64) -> impl Iterator<Item = u64> {
    (0..64).filter(move |n| m >> n & 1 != 0)
}

fn regs(m: u64, fmt: &dyn Fn(u64) -> String) -> String {
    let list: Vec<String> = bits(m).map(fmt).collect();
    if list.is_empty() {
        "(void)0".into()
    } else {
        list.join(", ")
    }
}

fn put_reg(n: u64, scalar_d: u32) -> String {
    match n {
        31 => "c->sp = sp".to_owned(),
        0..31 => format!("PX({n})"),
        _ if scalar_d >> (n - 32) & 1 != 0 => {
            format!("c->v[{}] = (v128)(f64x2){{v{}}}", n - 32, n - 32)
        }
        _ => format!("PV({})", n - 32),
    }
}

fn get_reg(n: u64, scalar_d: u32) -> String {
    match n {
        31 => "sp = c->sp".to_owned(),
        0..31 => format!("GX({n})"),
        _ if scalar_d >> (n - 32) & 1 != 0 => format!("v{} = ((f64x2)c->v[{}])[0]", n - 32, n - 32),
        _ => format!("GV({})", n - 32),
    }
}

fn name(i: &Instruction) -> String {
    let op = format!("{:?}", i.opcode);
    let op = op.split('(').next().unwrap_or_default();
    let vector = i.operands.iter().any(|o| {
        matches!(
            o,
            SIMDRegisterElements(..)
                | SIMDRegisterElementsLane(..)
                | SIMDRegisterGroup(..)
                | SIMDRegisterGroupLane(..)
        )
    });
    let scalar = i.operands.iter().any(|o| matches!(o, SIMDRegister(..)));
    format!(
        "{op}{}",
        if vector {
            ".v"
        } else if scalar {
            ".s"
        } else {
            ""
        }
    )
}

fn lower(op: Opcode) -> String {
    format!("{op:?}").to_lowercase()
}

fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    }
}

fn wide(o: &Operand) -> bool {
    matches!(
        o,
        Register(SizeCode::X, _) | RegisterOrSP(SizeCode::X, _) | RegShift(_, _, SizeCode::X, _)
    )
}

// a signed load widens to its destination register
fn sext(ty: &str, wide: bool, v: String) -> String {
    match (ty, wide) {
        ("I8" | "I16" | "I32", true) => format!("(u64)(i64){v}"),
        ("I8" | "I16" | "I32", false) => format!("(i32){v}"),
        _ => v,
    }
}

pub(crate) fn imm(o: &Operand) -> Option<u64> {
    match *o {
        Immediate(v) => Some(v as u64),
        Imm16(v) => Some(v as u64),
        Imm64(v) => Some(v),
        ImmShift(v, s) => Some((v as u64) << s),
        _ => None,
    }
}

fn ebits(s: SIMDSizeCode) -> u32 {
    match s {
        SIMDSizeCode::B => 8,
        SIMDSizeCode::H => 16,
        SIMDSizeCode::S => 32,
        SIMDSizeCode::D => 64,
        SIMDSizeCode::Q => 128,
    }
}

pub(crate) fn bytes(s: SIMDSizeCode) -> i32 {
    ebits(s) as i32 / 8
}

fn vty(bits: u32, k: char) -> String {
    format!("{k}{bits}x{}", 128 / bits)
}

fn half(bits: u32, k: char) -> String {
    format!("{k}{bits}x{}", 64 / bits)
}

fn shuffle(a: &str, b: &str, idx: &[u32]) -> String {
    let idx: Vec<String> = idx.iter().map(u32::to_string).collect();
    format!("__builtin_shufflevector({a}, {b}, {})", idx.join(", "))
}

fn range(lo: u32, n: u32) -> Vec<u32> {
    (lo..lo + n).collect()
}

fn fill(t: &str, a: &str, b: &str) -> String {
    t.replace("{a}", a).replace("{b}", b)
}

fn arrangement(o: &Operand) -> Option<(u32, u32, u16)> {
    match *o {
        SIMDRegisterElements(vs, n, es) => Some((ebits(vs), ebits(es), n)),
        _ => None,
    }
}

impl<'a> F<'a> {
    fn new(env: &'a Env<'a>) -> Self {
        F {
            env,
            on: env.on,
            hot: false,
            defer_flags: false,
            scalar_d: 0,
            insts: BTreeMap::new(),
            labels: BTreeSet::new(),
            tables: BTreeMap::new(),
            indexes: BTreeMap::new(),
            resume: BTreeSet::new(),
            jumps: BTreeSet::new(),
            loops: BTreeSet::new(),
            excl: false,
            elided: BTreeMap::new(),
            restored: BTreeMap::new(),
            atomic: false,
            used: 0,
            defd: 0,
            flags: Flags::Kept,
            reader: None,
            tails: BTreeSet::new(),
            pad_tails: BTreeSet::new(),
            unwind_cases: BTreeMap::new(),
            callees: BTreeSet::new(),
            promotions: Vec::new(),
            imports: BTreeSet::new(),
            stats: Stats::default(),
        }
    }

    // Where `a` calls or jumps out of this function, the landing pad of a call in another part of it included.
    fn targets(&self, a: u64, i: &Instruction) -> Vec<u64> {
        let table = self.tables.get(&a).into_iter().flatten().flatten().copied();
        let mut jumps: Vec<u64> = match flow(a, i) {
            Flow::Jump(t) => vec![t],
            Flow::Branch(t) => vec![t, a + 4],
            Flow::Call if self.env.calls_noreturn(a, i) || self.last_call(a, i) => Vec::new(),
            Flow::Next | Flow::Call => vec![a + 4],
            Flow::Stop => table.collect(),
        };
        if matches!(i.opcode, BL | BLR) {
            jumps.extend(self.pad(a));
        }
        jumps.retain(|t| !self.insts.contains_key(t));
        if let (BL, PCOffset(off)) = (i.opcode, i.operands[0]) {
            jumps.push(a.wrapping_add_signed(off));
        }
        jumps
    }

    // A compiler ends a function with a call that can return only where the code after it cannot run.
    fn last_call(&self, a: u64, i: &Instruction) -> bool {
        let ends = self.env.p.symbols.range(..=a).next_back();
        matches!(flow(a, i), Flow::Call) && ends.is_some_and(|(_, &end)| end == a + 4)
    }

    fn pad(&self, a: u64) -> Option<u64> {
        let (_, &(end, pad)) = self.env.p.call_sites.range(..=a).next_back()?;
        (a < end).then_some(pad)
    }

    // BANK registers read by the functions that `a` calls or jumps to. A setjmp saves whatever its caller holds.
    fn bank_reads(&self, a: u64, i: &Instruction) -> u64 {
        let targets = self.targets(a, i);
        let reads = |t: &u64| self.env.bank.get(t).map_or(0, |c| c.reads);
        let known = targets.iter().filter(|t| !self.env.p.setjmp.contains(t));
        known.fold(self.by_pointer(a, i).reads, |m, t| m | reads(t))
    }

    fn bank_changes(&self, a: u64, i: &Instruction) -> u64 {
        match (i.opcode, i.operands[0]) {
            (BL, PCOffset(off)) => {
                let t = a.wrapping_add_signed(off);
                self.env.bank.get(&t).map_or(0, |c| c.changes)
            }
            (BLR, _) => self.env.shared.changes,
            _ => 0,
        }
    }

    // what a call or jump whose target only a register holds passes on and gets back
    fn by_pointer(&self, a: u64, i: &Instruction) -> bank::Contract {
        match (i.opcode, i.operands[0]) {
            (RET, Register(_, 30)) => bank::Contract::default(),
            (BLR, _) => self.env.shared,
            (BR | RET, _) if !matches!(self.tables.get(&a), Some(Some(_))) => self.env.shared,
            _ => bank::Contract::default(),
        }
    }

    fn bank(
        &self,
        addrs: &[u64],
        index: &BTreeMap<u64, usize>,
        succs: &[Vec<usize>],
        entry: u64,
    ) -> bank::Bank {
        use bank::Exit;
        let steps: Vec<bank::Step> = addrs
            .iter()
            .map(|&a| {
                let i = self.insts[&a];
                let mut f = F::new(self.env);
                let c = i.and_then(|i| f.inst(a, &i));
                let (known, call) = (c.is_some(), c.is_some_and(|c| c.contains("SI;")));
                let (reads, changes) = i.map_or((0, 0), |i| {
                    (self.bank_reads(a, &i), self.bank_changes(a, &i))
                });
                let exit = match i.map(|i| (i.opcode, i.operands[0])) {
                    Some((RET, Register(_, 30))) => Exit::Return,
                    // the cases of a recovered jump table within the function are no exit
                    Some((RET | BR, _)) if !matches!(self.tables.get(&a), Some(Some(_))) => {
                        Exit::Tail
                    }
                    Some((op, _)) if self.targets(a, &i.unwrap()).len() > usize::from(op == BL) => {
                        Exit::Tail
                    }
                    _ => Exit::None,
                };
                let (gone, pointer) = match (exit, i) {
                    (Exit::Tail, Some(i)) => (self.targets(a, &i), self.by_pointer(a, &i)),
                    _ => Default::default(),
                };
                let gone = gone.iter().filter_map(|t| self.env.bank.get(t));
                bank::Step {
                    gone: gone.fold(pointer.changes, |m, c| m | c.changes),
                    i: i.filter(|_| known),
                    used: f.used,
                    passed: reads,
                    defd: f.defd | changes,
                    call,
                    exit,
                }
            })
            .collect();
        let entered = self.entered(entry);
        let edges: Vec<Vec<usize>> = succs
            .iter()
            .zip(addrs)
            .zip(&steps)
            .map(|((s, &a), step)| {
                let quiet = |i: Instruction| match i.operands[0] {
                    PCOffset(off) => self.env.is_quiet(a.wrapping_add_signed(off)),
                    _ => false,
                };
                let quiet = self.insts[&a].is_some_and(quiet);
                let pad = self.pad(a).filter(|_| step.call && !quiet);
                // C goes on behind such a call where a landing pad follows it, which no transfer reaches
                let never = entered != bank::Entered::Part
                    && self.insts[&a].is_some_and(|i| self.env.calls_noreturn(a, &i));
                let next = if never { &[][..] } else { &s[..] };
                next.iter()
                    .copied()
                    .chain(pad.and_then(|t| index.get(&t).copied()))
                    .collect()
            })
            .collect();
        let own = self.env.bank.get(&entry).copied().unwrap_or_default();
        let known = match entered {
            bank::Entered::Part => own,
            _ => own.join(bank::Contract {
                reads: self.env.shared.changes,
                changes: self.env.shared.changes,
            }),
        };
        bank::saves(&steps, index[&entry], &edges, entered, known)
    }

    fn entered(&self, entry: u64) -> bank::Entered {
        if self.env.parts.contains(&entry) {
            bank::Entered::Part
        } else if self.env.p.unwind.contains_key(&entry) {
            bank::Entered::Function
        } else {
            bank::Entered::Assembly
        }
    }

    fn x(&mut self, n: u16) -> String {
        self.used |= 1 << n;
        if n == 31 {
            "sp".into()
        } else {
            format!("x{n}")
        }
    }

    fn xd(&mut self, n: u16) -> String {
        self.defd |= 1 << n;
        if n == 31 {
            "sp".into()
        } else {
            format!("x{n}")
        }
    }

    pub(super) fn is_scalar_d(&self, n: u16) -> bool {
        self.scalar_d >> n & 1 != 0
    }

    fn v(&mut self, n: u16) -> String {
        self.used |= 1 << (32 + n);
        format!("v{n}")
    }

    fn vd(&mut self, n: u16) -> String {
        self.defd |= 1 << (32 + n);
        format!("v{n}")
    }

    fn r(&mut self, o: &Operand) -> Option<String> {
        Some(match *o {
            Register(SizeCode::X, 31) => "0ull".into(),
            Register(SizeCode::W, 31) => "0u".into(),
            Register(SizeCode::X, n) | RegisterOrSP(SizeCode::X, n) => self.x(n),
            Register(SizeCode::W, n) | RegisterOrSP(SizeCode::W, n) => {
                format!("(u32){}", self.x(n))
            }
            Immediate(v) => format!("{v:#x}u"),
            Imm16(v) => format!("{v:#x}u"),
            Imm64(v) => format!("{v:#x}ull"),
            ImmShift(v, s) => format!("{:#x}ull", (v as u64) << s),
            RegShift(st, amt, sz, n) => {
                let raw = if n == 31 { "0ull".into() } else { self.x(n) };
                let v = if sz == SizeCode::W {
                    format!("(u32){raw}")
                } else {
                    raw.clone()
                };
                let (t, s, b) = if sz == SizeCode::X {
                    ("u64", "i64", 64)
                } else {
                    ("u32", "i32", 32)
                };
                let ext = |c: &str| format!("((u64)({c}){raw} << {amt})");
                match st {
                    ShiftStyle::LSL if amt == 0 => v,
                    ShiftStyle::LSL => format!("({v} << {amt})"),
                    ShiftStyle::LSR => format!("({v} >> {amt})"),
                    ShiftStyle::ASR => format!("({t})(({s}){v} >> {amt})"),
                    ShiftStyle::ROR => format!("__builtin_rotateright{b}({v}, {amt})"),
                    ShiftStyle::UXTB => ext("u8"),
                    ShiftStyle::UXTH => ext("u16"),
                    ShiftStyle::UXTW => ext("u32"),
                    ShiftStyle::SXTB => ext("i64)(i8"),
                    ShiftStyle::SXTH => ext("i64)(i16"),
                    ShiftStyle::SXTW => ext("i64)(i32"),
                    ShiftStyle::UXTX | ShiftStyle::SXTX => format!("({raw} << {amt})"),
                }
            }
            _ => return None,
        })
    }

    fn packed(&self) -> &'static str {
        if self.defer_flags {
            "packed_flags(nzcv, ft_, fa_, fb_)"
        } else {
            "nzcv"
        }
    }

    fn w(&mut self, o: &Operand, e: &str) -> Option<String> {
        self.wk(o, e, false)
    }

    fn wk(&mut self, o: &Operand, e: &str, keep: bool) -> Option<String> {
        Some(match *o {
            Register(_, 31) if keep => format!("{e};"),
            Register(_, 31) => ";".into(),
            Register(SizeCode::X, n) | RegisterOrSP(SizeCode::X, n) => {
                format!("{} = {e};", self.xd(n))
            }
            Register(SizeCode::W, n) | RegisterOrSP(SizeCode::W, n) => {
                format!("{} = (u32)({e});", self.xd(n))
            }
            _ => return None,
        })
    }

    fn jump(&mut self, t: u64) -> String {
        if self.insts.contains_key(&t) {
            return format!("goto L_{t:x};");
        }
        if let Some(n) = self.env.imports.get(&t) {
            self.imports.insert(n.clone());
            self.reads(Reader::Tail(self.import(t)));
            return format!("{{SO; TAIL({n});}}");
        }
        if self.env.entries.contains_key(&t) {
            self.callees.insert(t);
            self.reads(Reader::Tail(Target::Entry(t)));
            return if self.env.reads_flags(t) {
                format!("{{SO; c->nzcv = {}; TAIL(f_{t:x});}}", self.packed())
            } else {
                format!("{{SO; TAIL(f_{t:x});}}")
            };
        }
        self.trap(t)
    }

    fn indirect_jump(&mut self, target: &str) -> String {
        self.reads(Reader::Tail(Target::Indirect));
        format!("SO; c->nzcv = {}; JUMP({target})", self.packed())
    }

    fn trap(&mut self, a: u64) -> String {
        self.reads(Reader::Trap);
        format!("{{SO; guest_trap(c, {:#x});}}", LOAD_BASE + a)
    }

    fn import(&self, t: u64) -> Target {
        if self.env.wraps.contains(&t) {
            return Target::Wrap(t);
        }
        let m = match self.env.imports.get(&t).map(String::as_str) {
            Some("imp___errno_location" | "imp_sched_yield" | "imp_getpagesize" | "imp_rand") => 0,
            Some(
                "imp_strlen"
                | "imp_free"
                | "imp_malloc"
                | "imp_pthread_mutex_lock"
                | "imp_pthread_mutex_unlock"
                | "imp_close"
                | "imp_strdup"
                | "imp_atoi",
            ) => 0x1,
            Some(
                "imp_strcmp" | "imp_strnlen" | "imp_strchr" | "imp_strrchr" | "imp_strstr"
                | "imp_strcpy" | "imp_strcat" | "imp_calloc" | "imp_realloc" | "imp_munmap"
                | "imp_clock_gettime",
            ) => 0x3,
            Some(
                "imp_memcpy" | "imp_memmove" | "imp_memset" | "imp_memcmp" | "imp_bcmp"
                | "imp_memchr" | "imp_strncmp" | "imp_strncpy" | "imp_posix_memalign" | "imp_read"
                | "imp_write",
            ) => 0x7,
            Some(
                "imp_sin" | "imp_cos" | "imp_tan" | "imp_sqrt" | "imp_exp" | "imp_log"
                | "imp_floor" | "imp_ceil" | "imp_sinf" | "imp_cosf" | "imp_sqrtf" | "imp_expf"
                | "imp_logf",
            ) => 1 << 32,
            Some("imp_pow" | "imp_atan2" | "imp_fmod" | "imp_powf" | "imp_atan2f") => 0x3 << 32,
            _ => ARGUMENTS,
        };
        let saved = if self.env.p.setjmp.contains(&t) {
            CALLEE_SAVED
        } else {
            FRAME
        };
        Target::Import(m | saved | X30)
    }

    // One reader per site; jump-table cases into other functions make the site's stores keep everything
    fn reads(&mut self, r: Reader) {
        self.reader = match (self.reader, r) {
            (Some(old), _) if old == r => Some(r),
            (
                Some(Reader::Tail(Target::Import(_) | Target::Indirect)),
                Reader::Tail(Target::Import(_) | Target::Indirect),
            ) => Some(Reader::Tail(Target::Indirect)),
            (
                Some(old @ (Reader::Tail(_) | Reader::Trap | Reader::Tails)),
                r @ (Reader::Tail(_) | Reader::Trap),
            ) => {
                for t in [old, r] {
                    if let Reader::Tail(Target::Entry(a) | Target::Wrap(a)) = t {
                        self.tails.insert(a);
                    }
                }
                Some(Reader::Tails)
            }
            (Some(old), _) => {
                for t in [old, r] {
                    if let Reader::Tail(Target::Entry(a) | Target::Wrap(a)) = t {
                        self.tails.insert(a);
                    }
                }
                Some(Reader::Any)
            }
            (None, _) => Some(r),
        };
    }

    // A callee returning with x30 changed is passing a longjmp or exception toward an outer frame. It resumes
    // here when x30 is the landing pad covering this call and sp is this call's, or x30 is a setjmp return and sp
    // what it was at that setjmp call (j_<return>, as alloca can move sp in between); otherwise this frame returns
    // too. When the return address is itself a landing pad, a transfer to it in an outer copy of this function
    // comes back with x30 unchanged, so sp tells the two apart.
    fn call(&mut self, a: u64, callee: String, target: Target) -> String {
        self.reads(Reader::Call(target));
        let (x30, ret) = (self.xd(30), LOAD_BASE + a + 4);
        let pad = self
            .env
            .p
            .call_sites
            .range(..=a)
            .next_back()
            .filter(|(_, (end, _))| a < *end)
            .map(|(_, &(_, pad))| pad)
            .filter(|t| self.resume.contains(t) || self.env.entries.contains_key(t))
            .map(|t| (t, self.x(31)));
        let targets: BTreeMap<u64, String> = self
            .jumps
            .iter()
            .map(|j| (*j, format!("j_{j:x}")))
            .chain(pad)
            .collect();
        let has_pad = !targets.is_empty();
        for (t, sp) in targets {
            // a pad starting another piece of a cut function reads its registers from Ctx, as R_ does
            if !self.resume.contains(&t) {
                self.callees.insert(t);
                self.tails.insert(t);
                self.pad_tails.insert(t);
            }
            self.unwind_cases.entry(t).or_insert(sp);
        }
        let save = match self.jumps.contains(&(a + 4)) {
            true => format!("j_{:x} = {}; ", a + 4, self.x(31)),
            false => String::new(),
        };
        let outer = match self.env.p.landing_pads.contains(&(a + 4)) {
            true => format!(" || c->sp != {}", self.x(31)),
            false => String::new(),
        };
        // All alternatives share the indirect call's register and unwind contract.
        let mut guard = String::new();
        if matches!(target, Target::Indirect) {
            let sampled = self.env.guards.get(&a);
            let counted = self.env.counted.get(&a).into_iter().flatten();
            for &t in sampled.into_iter().chain(counted) {
                self.callees.insert(t);
                self.stats.promoted += 1;
                let check = crate::table::selects!()
                    .replace("target", "t_")
                    .replace("address", &format!("{:#x}", LOAD_BASE + t));
                write!(guard, "if (__builtin_expect({check}, 1)) f_{t:x}(c); else ").unwrap();
            }
        }
        let call = format!("{callee};, c->x[30] != {ret:#x}{outer})");
        let invoke = if has_pad {
            format!("CALL_PAD( {call}")
        } else {
            format!("CALL_RET( {call}")
        };
        if !guard.is_empty() {
            self.promotions.push((call, guard));
        }
        let flags = match target {
            Target::Entry(t)
                if self
                    .env
                    .flags_from(t, false, self.env.flag_results.contains(&t)) =>
            {
                format!("c->nzcv = {}; ", self.packed())
            }
            _ => String::new(),
        };
        format!("{save}{x30} = {ret:#x}; {flags}SO; {invoke} SI;")
    }

    // The address as a u64 base plus a constant k, which `fold` takes from a nonnegative immediate: the wasm access
    // adds k without wrapping, as the guest does below 4 GiB.
    fn addr(&mut self, a: u64, o: &Operand, fold: bool) -> Option<(String, u64, String)> {
        Some(match *o {
            RegPreIndex(n, off, false) if fold && off >= 0 && self.on.offsets_in_the_access => {
                (self.x(n), off as u64, String::new())
            }
            RegPreIndex(n, off, wb) => {
                let b = self.x(n);
                let post = if wb {
                    format!("{} = a_;", self.xd(n))
                } else {
                    String::new()
                };
                (if off == 0 { b } else { format!("{b} + {off}") }, 0, post)
            }
            RegPostIndex(n, off) => {
                let b = self.x(n);
                (b, 0, format!("{} = a_ + {off};", self.xd(n)))
            }
            RegPostIndexReg(n, m) => {
                let b = self.x(n);
                let m = self.r(&Register(SizeCode::X, m))?;
                (b, 0, format!("{} = a_ + {m};", self.xd(n)))
            }
            RegRegOffset(n, m, sz, st, amt) => {
                let b = self.x(n);
                (
                    format!("{b} + {}", self.r(&RegShift(st, amt, sz, m))?),
                    0,
                    String::new(),
                )
            }
            PCOffset(off) => (
                format!("{:#x}ull", (LOAD_BASE + a).wrapping_add_signed(off)),
                0,
                String::new(),
            ),
            _ => return None,
        })
    }

    fn mem(
        &mut self,
        a: u64,
        o: &Operand,
        fold: bool,
        access: impl FnOnce(&mut Self, u64) -> Option<String>,
    ) -> Option<String> {
        let (e, k, post) = self.addr(a, o, fold)?;
        let body = access(self, k)?;
        Some(format!("{{u64 a_ = {e}; {body} {post}}}"))
    }

    fn single(
        &mut self,
        a: u64,
        o: &Operand,
        access: impl FnOnce(&mut Self, &str) -> Option<String>,
    ) -> Option<String> {
        let (e, k, post) = self.addr(a, o, true)?;
        if post.is_empty() {
            access(self, &format!("{e}, {k}"))
        } else {
            Some(format!(
                "{{u64 a_ = {e}; {} {post}}}",
                access(self, "a_, 0")?
            ))
        }
    }

    fn ld(&mut self, d: &Operand, ty: &str, at: &str) -> Option<String> {
        let v = match self.atomic {
            true => format!(
                "__atomic_load_n(&MEM({}, {at}), __ATOMIC_SEQ_CST)",
                ty.to_lowercase()
            ),
            false => format!("MEM({ty}, {at})"),
        };
        match *d {
            SIMDRegister(sz, n) => {
                let d = self.vd(n);
                Some(match sz {
                    SIMDSizeCode::Q => format!("{d} = {v};"),
                    SIMDSizeCode::D if self.is_scalar_d(n) && self.atomic => {
                        format!("{d} = __builtin_bit_cast(f64, {v});")
                    }
                    SIMDSizeCode::D if self.is_scalar_d(n) => {
                        format!("{d} = MEM(F64, {at});")
                    }
                    SIMDSizeCode::D => format!("{d} = (v128){{{v}}};"),
                    SIMDSizeCode::S => format!("{d} = (v128)(u32x4){{{v}}};"),
                    SIMDSizeCode::H => format!("{d} = (v128)(u16x8){{{v}}};"),
                    SIMDSizeCode::B => format!("{d} = (v128)(u8x16){{{v}}};"),
                })
            }
            _ => {
                let v = sext(ty, wide(d), v);
                self.w(d, &v)
            }
        }
    }

    fn st(&mut self, s: &Operand, ty: &str, at: &str) -> Option<String> {
        if let SIMDRegister(SIMDSizeCode::D, n) = *s
            && self.is_scalar_d(n)
        {
            let v = self.v(n);
            return Some(match self.atomic {
                true => format!(
                    "__atomic_store_n(&MEM(u64, {at}), __builtin_bit_cast(u64, {v}), __ATOMIC_SEQ_CST);"
                ),
                false => format!("MEM(F64, {at}) = {v};"),
            });
        }
        let v = match *s {
            SIMDRegister(sz, n) => {
                let v = self.v(n);
                match sz {
                    SIMDSizeCode::Q => v,
                    SIMDSizeCode::D => format!("{v}[0]"),
                    _ => format!("((u{0}x{1}){v})[0]", ebits(sz), 128 / ebits(sz)),
                }
            }
            _ => self.r(s)?,
        };
        Some(match self.atomic {
            true => format!(
                "__atomic_store_n(&MEM({}, {at}), {v}, __ATOMIC_SEQ_CST);",
                ty.to_lowercase()
            ),
            false => format!("MEM({ty}, {at}) = {v};"),
        })
    }

    fn reg_ty(o: &Operand) -> Option<(&'static str, u64)> {
        Some(match *o {
            Register(SizeCode::X, _) => ("U64", 8),
            Register(SizeCode::W, _) => ("U32", 4),
            SIMDRegister(SIMDSizeCode::Q, _) => ("V128", 16),
            SIMDRegister(SIMDSizeCode::D, _) => ("U64", 8),
            SIMDRegister(SIMDSizeCode::S, _) => ("U32", 4),
            SIMDRegister(SIMDSizeCode::H, _) => ("U16", 2),
            SIMDRegister(SIMDSizeCode::B, _) => ("U8", 1),
            _ => return None,
        })
    }

    fn fr(&mut self, o: &Operand) -> Option<String> {
        match *o {
            SIMDRegister(SIMDSizeCode::S, n) => Some(format!("((f32x4){})[0]", self.v(n))),
            SIMDRegister(SIMDSizeCode::D, n) if self.is_scalar_d(n) => Some(self.v(n)),
            SIMDRegister(SIMDSizeCode::D, n) => Some(format!("((f64x2){})[0]", self.v(n))),
            SIMDRegisterElementsLane(_, n, SIMDSizeCode::S, l) => {
                Some(format!("((f32x4){})[{l}]", self.v(n)))
            }
            SIMDRegisterElementsLane(_, n, SIMDSizeCode::D, l) => {
                Some(format!("((f64x2){})[{l}]", self.v(n)))
            }
            ImmediateDouble(f) => Some(format!("{f:?}")),
            Immediate(0) | Imm64(0) => Some("0.0".into()),
            _ => None,
        }
    }

    fn fw(&mut self, o: &Operand, e: &str) -> Option<String> {
        match *o {
            SIMDRegister(SIMDSizeCode::S, n) => {
                Some(format!("{} = (v128)(f32x4){{{e}}};", self.vd(n)))
            }
            SIMDRegister(SIMDSizeCode::D, n) if self.is_scalar_d(n) => {
                Some(format!("{} = {e};", self.vd(n)))
            }
            SIMDRegister(SIMDSizeCode::D, n) => {
                Some(format!("{} = (v128)(f64x2){{{e}}};", self.vd(n)))
            }
            _ => None,
        }
    }

    fn fbits(o: &Operand) -> Option<u32> {
        match *o {
            SIMDRegister(SIMDSizeCode::S, _) => Some(32),
            SIMDRegister(SIMDSizeCode::D, _) => Some(64),
            _ => None,
        }
    }

    fn vr(&mut self, o: &Operand, k: char) -> Option<String> {
        match *o {
            SIMDRegisterElements(_, n, es) => {
                Some(format!("(({}){})", vty(ebits(es), k), self.v(n)))
            }
            SIMDRegisterElementsLane(_, n, es, lane) => {
                let bits = ebits(es);
                let v = format!("(({}){})", vty(bits, k), self.v(n));
                let lanes = vec![lane.to_string(); 128 / bits as usize].join(", ");
                Some(format!("__builtin_shufflevector({v}, {v}, {lanes})"))
            }
            _ => None,
        }
    }

    fn vwr(&mut self, o: &Operand, e: &str) -> Option<String> {
        match *o {
            SIMDRegisterElements(vs, n, _) => {
                let d = self.vd(n);
                let z = if vs == SIMDSizeCode::D {
                    format!(" {d}[1] = 0;")
                } else {
                    String::new()
                };
                Some(format!("{d} = (v128)({e});{z}"))
            }
            _ => None,
        }
    }

    fn inst(&mut self, a: u64, i: &Instruction) -> Option<String> {
        let o = &i.operands;
        let w64 = wide(&o[0]);
        let (t, s, bits) = if w64 {
            ("u64", "i64", 64)
        } else {
            ("u32", "i32", 32)
        };
        let target = |o: &Operand| match *o {
            PCOffset(off) => Some(a.wrapping_add_signed(off)),
            _ => None,
        };
        let gpr = matches!(o[0], Register(..) | RegisterOrSP(..));
        Some(match i.opcode {
            B => self.jump(target(&o[0])?),
            Bcc(k) => format!("if (cc(nzcv, {k})) {}", self.jump(target(&o[0])?)),
            CBZ | CBNZ => {
                let r = self.r(&o[0])?;
                let j = self.jump(target(&o[1])?);
                format!("if ({}{r}) {j}", if i.opcode == CBZ { "!" } else { "" })
            }
            TBZ | TBNZ => {
                let r = self.r(&o[0])?;
                let bit = imm(&o[1])?;
                let j = self.jump(target(&o[2])?);
                format!(
                    "if ({}({r} >> {bit} & 1)) {j}",
                    if i.opcode == TBZ { "!" } else { "" }
                )
            }
            BL => {
                let t = target(&o[0])?;
                self.env.p.code_end(t)?;
                let (callee, target) = match self.env.imports.get(&t) {
                    Some(n) => {
                        self.imports.insert(n.clone());
                        (n.clone(), self.import(t))
                    }
                    None => {
                        self.callees.insert(t);
                        (format!("f_{t:x}"), Target::Entry(t))
                    }
                };
                self.call(a, format!("{callee}(c)"), target)
            }
            BLR => {
                let r = self.r(&o[0])?;
                format!(
                    "{{u64 t_ = {r}; {}}}",
                    self.call(a, "guest_call(c, t_)".into(), Target::Indirect)
                )
            }
            BR => {
                let r = self.r(&o[0])?;
                match self.tables.get(&a).cloned() {
                    Some(Some(targets)) => {
                        self.stats.tables += 1;
                        let index = self.indexes.get(&a).copied();
                        let mut cases = String::new();
                        for t in targets.iter().collect::<BTreeSet<_>>() {
                            match index {
                                Some(_) => {
                                    for k in (0..targets.len()).filter(|&k| targets[k] == *t) {
                                        write!(cases, "case {k}: ").unwrap();
                                    }
                                }
                                None => write!(cases, "case {:#x}: ", LOAD_BASE + t).unwrap(),
                            }
                            write!(cases, "{} ", self.jump(*t)).unwrap();
                        }
                        let on = index.map_or_else(|| r.clone(), |n| format!("(u32){}", self.x(n)));
                        let fallback = self.indirect_jump(&r);
                        format!("switch ({on}) {{ {cases}default: {fallback} }}")
                    }
                    Some(None) => {
                        self.stats.unrecovered += 1;
                        self.indirect_jump(&r)
                    }
                    None => {
                        self.stats.indirect += 1;
                        self.indirect_jump(&r)
                    }
                }
            }
            RET => match o[0] {
                Register(SizeCode::X, n) if n != 30 => {
                    let target = self.x(n);
                    self.indirect_jump(&target)
                }
                _ => {
                    self.reads(Reader::Ret);
                    "SO; return;".into()
                }
            },
            BRK | UDF | HLT | SYSL(_) => self.trap(a),
            SVC => {
                self.x(0);
                self.x(8);
                self.reads(Reader::Call(Target::Import(ARGUMENTS)));
                "SO; guest_svc(c); SI;".into()
            }
            ADD | SUB if gpr => {
                let (x, y) = (self.r(&o[1])?, self.r(&o[2])?);
                self.w(
                    &o[0],
                    &format!("{x} {} {y}", if i.opcode == ADD { '+' } else { '-' }),
                )?
            }
            ADDS | SUBS | ADCS | SBCS | ADC | SBC => {
                let (x, b) = (self.r(&o[1])?, self.r(&o[2])?);
                let y = match i.opcode {
                    SUBS | SBCS | SBC => format!("~({t})({b})"),
                    _ => b.clone(),
                };
                let (ci, capture) = match i.opcode {
                    ADDS => ("0", format!("fa_ = {x}; fb_ = {b}; ")),
                    SUBS => ("1", format!("fa_ = {x}; fb_ = {b}; ")),
                    _ => ("cc(nzcv, 2)", String::new()),
                };
                self.flags = match i.opcode {
                    ADDS => Flags::Set("add", bits),
                    SUBS => Flags::Set("sub", bits),
                    ADCS | SBCS => Flags::Other,
                    _ => Flags::Kept,
                };
                match i.opcode {
                    ADDS | SUBS if self.defer_flags => {
                        let sub = i.opcode == SUBS;
                        let tag = crate::deferred::tag(bits == 64, sub);
                        let result = self.w(&o[0], if sub { "fa_ - fb_" } else { "fa_ + fb_" })?;
                        format!("{capture}ft_ = {tag}; {result}")
                    }
                    ADC | SBC => self.w(&o[0], &format!("{x} + {y} + {ci}"))?,
                    _ => format!(
                        "{capture}{}",
                        self.wk(&o[0], &format!("add{bits}({x}, {y}, {ci}, &nzcv)"), true)?
                    ),
                }
            }
            AND | ORR | EOR | BIC | ORN | EON | ANDS | BICS if gpr => {
                let x = self.r(&o[1])?;
                let mut y = self.r(&o[2])?;
                if matches!(i.opcode, BIC | ORN | EON | BICS) {
                    y = format!("~({t})({y})");
                }
                let op = match i.opcode {
                    ORR | ORN => '|',
                    EOR | EON => '^',
                    _ => '&',
                };
                let e = format!("{x} {op} {y}");
                match i.opcode {
                    ANDS | BICS => {
                        self.flags = Flags::Set("and", bits);
                        format!(
                            "{{fa_ = {x}; fb_ = {y}; {t} r_ = {e}; nzcv = nz{bits}(r_); {}}}",
                            self.w(&o[0], "r_")?
                        )
                    }
                    _ => self.w(&o[0], &e)?,
                }
            }
            MOVZ => self.w(&o[0], &format!("{:#x}ull", imm(&o[1])?))?,
            MOVN => self.w(&o[0], &format!("{:#x}ull", !imm(&o[1])? & mask(bits)))?,
            MOVK => {
                let ImmShift(v, sh) = o[1] else { return None };
                let d = self.r(&o[0])?;
                let keep = !(0xffffu64 << sh) & mask(bits);
                self.w(
                    &o[0],
                    &format!("({d} & {keep:#x}ull) | {:#x}ull", (v as u64) << sh),
                )?
            }
            UBFM | SBFM | BFM => {
                let (r, sv) = (imm(&o[2])? as u32, imm(&o[3])? as u32);
                let n = self.r(&o[1])?;
                let e = match i.opcode {
                    UBFM if sv >= r => format!("({n} >> {r}) & {:#x}ull", mask(sv - r + 1)),
                    UBFM => format!("({n} & {:#x}ull) << {}", mask(sv + 1), bits - r),
                    SBFM if sv >= r => format!(
                        "({t})(({s})({n} << {}) >> {})",
                        bits - 1 - sv,
                        bits - 1 - sv + r
                    ),
                    SBFM => format!(
                        "({t})(({s})({n} << {0}) >> {0}) << {1}",
                        bits - 1 - sv,
                        bits - r
                    ),
                    _ => {
                        let d = self.r(&o[0])?;
                        let (field, shifted) = if sv >= r {
                            (mask(sv - r + 1), format!("{n} >> {r}"))
                        } else {
                            (mask(sv + 1) << (bits - r), format!("{n} << {}", bits - r))
                        };
                        format!(
                            "({d} & {:#x}ull) | (({shifted}) & {field:#x}ull)",
                            !field & mask(bits)
                        )
                    }
                };
                self.w(&o[0], &e)?
            }
            EXTR => {
                let (n, m, lsb) = (self.r(&o[1])?, self.r(&o[2])?, imm(&o[3])?);
                let e = if lsb == 0 {
                    m
                } else {
                    format!("({m} >> {lsb}) | ({n} << {})", bits - lsb as u32)
                };
                self.w(&o[0], &e)?
            }
            LSLV | LSRV | ASRV | RORV => {
                let (n, m) = (self.r(&o[1])?, self.r(&o[2])?);
                let e = match i.opcode {
                    LSLV => format!("{n} << ({m} & {})", bits - 1),
                    LSRV => format!("{n} >> ({m} & {})", bits - 1),
                    ASRV => format!("({t})(({s}){n} >> ({m} & {}))", bits - 1),
                    _ => format!("__builtin_rotateright{bits}({n}, {m})"),
                };
                self.w(&o[0], &e)?
            }
            MADD | MSUB => {
                let (n, m, acc) = (self.r(&o[1])?, self.r(&o[2])?, self.r(&o[3])?);
                self.w(
                    &o[0],
                    &format!(
                        "{acc} {} ({t}){n} * {m}",
                        if i.opcode == MADD { '+' } else { '-' }
                    ),
                )?
            }
            SMADDL | SMSUBL | UMADDL | UMSUBL => {
                let (n, m, acc) = (self.r(&o[1])?, self.r(&o[2])?, self.r(&o[3])?);
                let c = if matches!(i.opcode, SMADDL | SMSUBL) {
                    "(u64)(i64)(i32)"
                } else {
                    "(u64)"
                };
                let op = if matches!(i.opcode, SMADDL | UMADDL) {
                    '+'
                } else {
                    '-'
                };
                self.w(&o[0], &format!("{acc} {op} {c}{n} * {c}{m}"))?
            }
            SMULH | UMULH => {
                let (n, m) = (self.r(&o[1])?, self.r(&o[2])?);
                self.w(
                    &o[0],
                    &format!(
                        "mulh{}({n}, {m})",
                        if i.opcode == SMULH { 's' } else { 'u' }
                    ),
                )?
            }
            UDIV | SDIV => {
                let (n, m) = (self.r(&o[1])?, self.r(&o[2])?);
                self.w(
                    &o[0],
                    &format!(
                        "{}div{bits}({n}, {m})",
                        if i.opcode == UDIV { 'u' } else { 's' }
                    ),
                )?
            }
            CLZ | CLS | RBIT | REV | REV16 | REV32 if gpr => {
                let n = self.r(&o[1])?;
                let e = match i.opcode {
                    CLZ => format!("clz{bits}({n})"),
                    CLS => format!("clz{bits}({n} ^ ({t})(({s}){n} >> {})) - 1", bits - 1),
                    RBIT => format!("__builtin_bitreverse{bits}({n})"),
                    REV => format!("__builtin_bswap{bits}({n})"),
                    REV16 => format!("rev16({n})"),
                    _ => format!("__builtin_rotateright64(__builtin_bswap64({n}), 32)"),
                };
                self.w(&o[0], &e)?
            }
            CSEL | CSINC | CSINV | CSNEG => {
                let (n, m) = (self.r(&o[1])?, self.r(&o[2])?);
                let ConditionCode(k) = o[3] else { return None };
                let m = match i.opcode {
                    CSEL => m,
                    CSINC => format!("({t})({m} + 1)"),
                    CSINV => format!("({t})~({t}){m}"),
                    _ => format!("({t})-({t}){m}"),
                };
                self.w(&o[0], &format!("cc(nzcv, {k}) ? ({t}){n} : {m}"))?
            }
            CCMP | CCMN => {
                let (n, m) = (self.r(&o[0])?, self.r(&o[1])?);
                let (Some(f), ConditionCode(k)) = (imm(&o[2]), o[3]) else {
                    return None;
                };
                let (op, rhs, carry) = match i.opcode {
                    CCMP => ("sub", "~fb_", 1),
                    _ => ("add", "fb_", 0),
                };
                self.flags = Flags::conditional(op, bits, f);
                format!(
                    "fg_ = cc(nzcv, {k}); fa_ = {n}; fb_ = {m}; if (fg_) add{bits}(fa_, {rhs}, {carry}, &nzcv); else nzcv = {:#x};",
                    f << 28
                )
            }
            ADR => self.w(&o[0], &format!("{:#x}ull", LOAD_BASE + target(&o[1])?))?,
            ADRP => {
                let PCOffset(off) = o[1] else { return None };
                self.w(
                    &o[0],
                    &format!(
                        "{:#x}ull",
                        LOAD_BASE + (a & !0xfff).wrapping_add_signed(off)
                    ),
                )?
            }
            HINT | PACIASP | PACIBSP | AUTIASP | AUTIBSP | AUTIA1716 | AUTIB1716 | PACIA1716
            | PACIB1716 | XPACLRI | PRFM | PRFUM | ISB | SB | PSSBB | SSBB | PACIAZ | AUTIAZ
            | PACIBZ | AUTIBZ => ";".into(),
            CLREX => {
                self.excl = true;
                "ea = -1;".into()
            }
            DMB(_) | DSB(_) if access::fence(self.env.p.word(a)?.into()) => {
                "__atomic_thread_fence(__ATOMIC_SEQ_CST);".into()
            }
            MRS => {
                let e = match o[1] {
                    SystemReg(0x5e82) => "c->tpidr",
                    SystemReg(0x5a20) => "c->fpcr",
                    SystemReg(0x5a21) => "c->fpsr",
                    SystemReg(NZCV) => self.packed(),
                    SystemReg(0x5f00) => "1000000000ull",
                    SystemReg(0x5f02) => "cntvct()",
                    SystemReg(TPIDR2_EL0 | GCSPR_EL0) => return Some(self.trap(a)),
                    _ => return None,
                };
                self.w(&o[0], e)?
            }
            MSR => {
                // yaxpeax-arm 0.5 masks Rt of MSR (register) to four bits
                let v = self.r(&Register(SizeCode::X, (self.env.p.word(a)? & 31) as u16))?;
                match o[0] {
                    SystemReg(0x5e82) => format!("c->tpidr = {v};"),
                    SystemReg(0x5a20) => format!("c->fpcr = {v};"),
                    SystemReg(0x5a21) => format!("c->fpsr = {v};"),
                    SystemReg(NZCV) => {
                        self.flags = Flags::Other;
                        format!("nzcv = (u32){v} & 0xf0000000u;")
                    }
                    SystemReg(TPIDR2_EL0) | PstateField(SVCR) => self.trap(a),
                    _ => return None,
                }
            }
            CRC32B | CRC32H | CRC32W | CRC32X | CRC32CB | CRC32CH | CRC32CW | CRC32CX => {
                let (n, m) = (self.r(&o[1])?, self.r(&o[2])?);
                let bytes = match i.opcode {
                    CRC32B | CRC32CB => 1,
                    CRC32H | CRC32CH => 2,
                    CRC32W | CRC32CW => 4,
                    _ => 8,
                };
                let poly = if matches!(i.opcode, CRC32B | CRC32H | CRC32W | CRC32X) {
                    "0xedb88320u"
                } else {
                    "0x82f63b78u"
                };
                self.w(&o[0], &format!("crc32({n}, {m}, {bytes}, {poly})"))?
            }
            op => {
                return self
                    .memory(a, i)
                    .or_else(|| self.float(op, o))
                    .or_else(|| self.simd(a, i));
            }
        })
    }

    // WebAssembly orders no accesses of different width, but libstdc++ loads 8 bytes where other threads write fewer:
    // - the guard of a static, whose first byte the runtime writes: GCC tests bit 0 and calls __cxa_guard_acquire;
    // - both 4-byte counts of a shared_ptr, to release a sole owner without a read-modify-write. Loading only the first
    //   always takes the other side, which counts down 4 bytes at a time and may reuse the loaded count.
    fn narrow(&self, load: u64) -> Option<&'static str> {
        if self.env.trace {
            return None;
        }
        let at = |a| self.insts.get(&a)?.as_ref();
        let Register(SizeCode::X, value) = at(load)?.operands[0] else {
            return None;
        };
        let acquire = self.env.p.names.get("__cxa_guard_acquire");
        let acquires = |a: u64| match at(a).map(|i| (i.opcode, i.operands[0])) {
            Some((BL, PCOffset(off))) => {
                acquire.is_some_and(|f| f.contains(&a.wrapping_add_signed(off)))
            }
            _ => false,
        };
        let guard = |a: u64| match at(a).map(|i| (i.opcode, i.operands, flow(a, i))) {
            Some((TBZ, [Register(_, n), bit, ..], Flow::Branch(clear))) => {
                n == value && imm(&bit) == Some(0) && (clear..clear + 12).step_by(4).any(acquires)
            }
            _ => false,
        };
        if (load + 4..load + 12).step_by(4).any(guard) {
            return Some("U8");
        }
        let (cmp, ones) = (load + 4..load + 20).step_by(4).find_map(|a| {
            match at(a).map(|i| (i.opcode, i.operands))? {
                (
                    SUBS,
                    [
                        Register(_, 31),
                        Register(_, n),
                        RegShift(_, 0, SizeCode::X, m),
                        _,
                    ],
                ) if n == value => Some((a, m)),
                _ => None,
            }
        })?;
        let branch = at(cmp + 4)?;
        let sole = match (branch.opcode, flow(cmp + 4, branch)) {
            (Bcc(0), Flow::Branch(equal)) => equal,
            (Bcc(1), _) => cmp + 8,
            _ => return None,
        };
        let (_, set) = self
            .insts
            .range(..cmp)
            .rev()
            .find(|&(&a, i)| i.is_none_or(|i| defs(self.env, a, &i) >> ones & 1 == 1))?;
        let (set, zero) = (set.as_ref()?, at(sole + 4)?);
        (set.opcode == ORR
            && set.operands[1..3] == [Register(SizeCode::X, 31), Imm64(0x1_0000_0001)]
            && zero.opcode == STR
            && zero.operands[0] == Register(SizeCode::X, 31))
        .then_some("U32")
    }

    fn memory(&mut self, a: u64, i: &Instruction) -> Option<String> {
        let o = &i.operands;
        let gty = |o: &Operand| Self::reg_ty(o).map(|t| t.0);
        let ty = match i.opcode {
            LDR | LDUR | LDTR | STR | STUR | STTR | LDAR | LDAPR | LDLAR | LDAPUR | STLR
            | STLLR | STLUR | LDXR | LDAXR => gty(&o[0])?,
            LDRB | LDURB | LDTRB | STRB | STURB | STTRB | LDARB | LDAPRB | LDLARB | LDAPURB
            | STLRB | STLLRB | STLURB | LDXRB | LDAXRB | STXRB | STLXRB => "U8",
            LDRH | LDURH | LDTRH | STRH | STURH | STTRH | LDARH | LDAPRH | LDLARH | LDAPURH
            | STLRH | STLLRH | STLURH | LDXRH | LDAXRH | STXRH | STLXRH => "U16",
            LDRSB | LDURSB | LDTRSB | LDAPURSB => "I8",
            LDRSH | LDURSH | LDTRSH | LDAPURSH => "I16",
            LDRSW | LDURSW | LDTRSW | LDAPURSW | LDPSW => "I32",
            STXR | STLXR => gty(&o[1])?,
            _ => "",
        };
        let plain = |t: &str| t.to_lowercase();
        let named = self.env.p.atomics.contains(&a);
        let ordered = access::atomic(self.env.p.word(a)?.into(), named);
        if ordered && ty == "V128" {
            return None;
        }
        self.atomic = ordered;
        let restore = self.restored.get(&a).copied().unwrap_or(0);
        let m = self.elided.get(&a).copied().unwrap_or(0);
        if restore != 0 || m != 0 {
            let k = o
                .iter()
                .position(|o| matches!(o, RegPreIndex(..) | RegPostIndex(..)))?;
            return self.mem(a, &o[k], true, |f, at| {
                let mut kept = String::new();
                for (j, o) in o[..k].iter().enumerate().filter(|(j, _)| m >> j & 1 == 0) {
                    let (ty, size) = Self::reg_ty(o)?;
                    let at = format!("a_, {}", at + j as u64 * size);
                    match *o {
                        Register(SizeCode::X, n) if restore >> n & 1 != 0 => {
                            write!(kept, "{} = entry_x{n};", f.xd(n)).unwrap();
                            continue;
                        }
                        SIMDRegister(SIMDSizeCode::D, n) if restore >> (n + 32) & 1 != 0 => {
                            write!(kept, "{} = (v128){{entry_v{n}}};", f.vd(n)).unwrap();
                            continue;
                        }
                        _ => {}
                    }
                    kept += &match i.opcode {
                        LDP | LDR | LDUR => f.ld(o, ty, &at)?,
                        _ => f.st(o, ty, &at)?,
                    };
                }
                Some(kept)
            });
        }
        Some(match i.opcode {
            LDR | LDUR | LDTR | LDRB | LDURB | LDTRB | LDRH | LDURH | LDTRH | LDRSB | LDURSB
            | LDTRSB | LDRSH | LDURSH | LDTRSH | LDRSW | LDURSW | LDTRSW => {
                self.single(a, &o[1], |f, at| f.ld(&o[0], ty, at))?
            }
            STR | STUR | STTR | STRB | STURB | STTRB | STRH | STURH | STTRH => {
                self.single(a, &o[1], |f, at| f.st(&o[0], ty, at))?
            }
            LDP | LDNP | LDPSW | STP | STNP => {
                let (rty, size) = Self::reg_ty(&o[0])?;
                let (ty, size) = if i.opcode == LDPSW {
                    ("I32", 4)
                } else {
                    (rty, size)
                };
                self.mem(a, &o[2], true, |f, k| {
                    // Keep the frame visible to guest pointers and exceptions. Lane order follows
                    // the instruction (often x20, x19), independently of Ctx's register order.
                    if f.hot
                        && f.on.paired_saves
                        && matches!(i.opcode, LDP | STP)
                        && matches!(o[2], RegPreIndex(31, ..) | RegPostIndex(31, _))
                        && let [
                            Register(SizeCode::X, x @ 19..=30),
                            Register(SizeCode::X, y @ 19..=30),
                            ..,
                        ] = *o
                        && x.abs_diff(y) == 1
                    {
                        return Some(match i.opcode {
                            STP => {
                                format!("MEM(V128, a_, {k}) = (v128){{{}, {}}};", f.x(x), f.x(y))
                            }
                            _ => format!(
                                "v128 t_ = MEM(V128, a_, {k}); {} = t_[0]; {} = t_[1];",
                                f.xd(x),
                                f.xd(y)
                            ),
                        });
                    }
                    let (first, second) = (format!("a_, {k}"), format!("a_, {}", k + size));
                    Some(match i.opcode {
                        STP | STNP => {
                            format!("{} {}", f.st(&o[0], ty, &first)?, f.st(&o[1], ty, &second)?)
                        }
                        _ => format!("{} {}", f.ld(&o[0], ty, &first)?, f.ld(&o[1], ty, &second)?),
                    })
                })?
            }
            LDAR | LDAPR | LDLAR | LDAPUR | LDARB | LDAPRB | LDLARB | LDAPURB | LDARH | LDAPRH
            | LDLARH | LDAPURH | LDAPURSB | LDAPURSH | LDAPURSW
                if ordered =>
            {
                let ty = match self.narrow(a) {
                    Some(narrow) => {
                        self.stats.narrowed += 1;
                        narrow
                    }
                    None => ty,
                };
                let v = format!("__atomic_load_n(AT({}, a_), __ATOMIC_SEQ_CST)", plain(ty));
                let v = sext(ty, wide(&o[0]), v);
                self.mem(a, &o[1], false, |f, _| f.wk(&o[0], &v, true))?
            }
            STLR | STLLR | STLUR | STLRB | STLLRB | STLURB | STLRH | STLLRH | STLURH if ordered => {
                let v = self.r(&o[0])?;
                self.mem(a, &o[1], false, |_, _| {
                    Some(format!(
                        "__atomic_store_n(AT({}, a_), {v}, __ATOMIC_SEQ_CST);",
                        plain(ty)
                    ))
                })?
            }
            LDXR | LDAXR | LDXRB | LDAXRB | LDXRH | LDAXRH if ordered => {
                self.mem(a, &o[1], false, |f, _| {
                    f.excl = true;
                    Some(format!(
                        "ea = a_; ev = __atomic_load_n(AT({}, a_), __ATOMIC_SEQ_CST); {}",
                        plain(ty),
                        f.w(&o[0], "ev")?
                    ))
                })?
            }
            STXR | STLXR | STXRB | STLXRB | STXRH | STLXRH if ordered => {
                let v = self.r(&o[1])?;
                let n = &ty[1..];
                self.excl = true;
                self.mem(a, &o[2], false, |f, _| {
                    Some(format!(
                        "{} ea = -1;",
                        f.wk(&o[0], &format!("stx{n}(ea, ev, a_, {v})"), true)?
                    ))
                })?
            }
            LDXP | LDAXP if ordered => {
                let w = wide(&o[0]);
                self.excl = true;
                self.mem(a, &o[2], false, |f, _| {
                    Some(if w {
                        format!(
                            "ea = a_; ev = ldxp(a_, &ev2); {} {}",
                            f.w(&o[0], "ev")?,
                            f.w(&o[1], "ev2")?
                        )
                    } else {
                        format!(
                            "ea = a_; ev = __atomic_load_n(AT(u64, a_), __ATOMIC_SEQ_CST); {} {}",
                            f.w(&o[0], "ev")?,
                            f.w(&o[1], "ev >> 32")?
                        )
                    })
                })?
            }
            STXP | STLXP if ordered => {
                let (x, y) = (self.r(&o[1])?, self.r(&o[2])?);
                self.excl = true;
                let e = if wide(&o[1]) {
                    format!("stxp(ea, ev, ev2, a_, {x}, {y})")
                } else {
                    format!("stx64(ea, ev, a_, (u64){y} << 32 | {x})")
                };
                self.mem(a, &o[3], false, |f, _| {
                    Some(format!("{} ea = -1;", f.wk(&o[0], &e, true)?))
                })?
            }
            CAS(_) | CASB(_) | CASH(_) if ordered => {
                let t = match i.opcode {
                    CASB(_) => "u8",
                    CASH(_) => "u16",
                    _ if wide(&o[0]) => "u64",
                    _ => "u32",
                };
                let (rs, rt) = (self.r(&o[0])?, self.r(&o[1])?);
                self.mem(a, &o[2], false, |f, _| {
                    Some(format!(
                        "{t} e_ = ({t}){rs}; __atomic_compare_exchange_n(AT({t}, a_), &e_, ({t}){rt}, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); {}",
                        f.w(&o[0], "e_")?
                    ))
                })?
            }
            SWP(_) | SWPB(_) | SWPH(_) | LDADD(_) | LDADDB(_) | LDADDH(_) | LDCLR(_)
            | LDCLRB(_) | LDCLRH(_) | LDEOR(_) | LDEORB(_) | LDEORH(_) | LDSET(_) | LDSETB(_)
            | LDSETH(_) | LDSMAX(_) | LDSMAXB(_) | LDSMAXH(_) | LDSMIN(_) | LDSMINB(_)
            | LDSMINH(_) | LDUMAX(_) | LDUMAXB(_) | LDUMAXH(_) | LDUMIN(_) | LDUMINB(_)
            | LDUMINH(_)
                if ordered =>
            {
                let name = format!("{:?}", i.opcode);
                let base = name.split('(').next()?;
                let (op, size) = match (base.strip_suffix('B'), base.strip_suffix('H')) {
                    (Some(op), _) => (op, "8"),
                    (_, Some(op)) => (op, "16"),
                    _ => (base, if wide(&o[0]) { "64" } else { "32" }),
                };
                let signed = op == "LDSMAX" || op == "LDSMIN";
                let t = format!("{}{size}", if signed { 'i' } else { 'u' });
                let rs = self.r(&o[0])?;
                let call = match op {
                    "SWP" => {
                        format!("__atomic_exchange_n(AT({t}, a_), ({t}){rs}, __ATOMIC_SEQ_CST)")
                    }
                    "LDCLR" => {
                        format!("__atomic_fetch_and(AT({t}, a_), ~({t}){rs}, __ATOMIC_SEQ_CST)")
                    }
                    _ => {
                        let f = match op {
                            "LDADD" => "add",
                            "LDEOR" => "xor",
                            "LDSET" => "or",
                            "LDSMAX" | "LDUMAX" => "max",
                            _ => "min",
                        };
                        format!("__atomic_fetch_{f}(AT({t}, a_), ({t}){rs}, __ATOMIC_SEQ_CST)")
                    }
                };
                let call = if signed {
                    format!("(u{size})({call})")
                } else {
                    call
                };
                self.mem(a, &o[2], false, |f, _| f.wk(&o[1], &call, true))?
            }
            _ => return None,
        })
    }

    fn float(&mut self, op: Opcode, o: &[Operand; 4]) -> Option<String> {
        if matches!(o[0], SIMDRegisterElements(..)) {
            return None;
        }
        let fb = Self::fbits(&o[0]);
        let ft = |b: u32| if b == 32 { "f32" } else { "f64" };
        let suffix = |b: u32| if b == 32 { "f" } else { "" };
        Some(match op {
            FADD | FSUB | FMUL | FDIV | FNMUL | FMAX | FMIN | FMAXNM | FMINNM | FABD => {
                let b = fb?;
                let (x, y) = (self.fr(&o[1])?, self.fr(&o[2])?);
                let e = match op {
                    FNMUL => format!("-fmul{b}({x}, {y})"),
                    FABD => format!("__builtin_fabs{}(fsub{b}({x}, {y}))", suffix(b)),
                    _ => format!("{}{b}({x}, {y})", lower(op)),
                };
                self.fw(&o[0], &e)?
            }
            FABS | FNEG | FSQRT | FRINTN | FRINTX | FRINTI | FRINTM | FRINTP | FRINTZ | FRINTA => {
                let b = fb?;
                let x = self.fr(&o[1])?;
                let sf = suffix(b);
                let round = match op {
                    FRINTN | FRINTX | FRINTI => format!("__builtin_rint{sf}"),
                    FRINTM => format!("__builtin_floor{sf}"),
                    FRINTP => format!("__builtin_ceil{sf}"),
                    FRINTZ => format!("__builtin_trunc{sf}"),
                    _ => format!("rnda{b}"),
                };
                let e = match op {
                    FABS => format!("__builtin_fabs{sf}({x})"),
                    FNEG => format!("-{x}"),
                    FSQRT => format!("fsqrt{b}({x})"),
                    _ => format!("round{b}({round}({x}), {x})"),
                };
                self.fw(&o[0], &e)?
            }
            FCVT => {
                let b = fb?;
                Self::fbits(&o[1])?;
                let x = self.fr(&o[1])?;
                self.fw(&o[0], &format!("fcvt{b}({x})"))?
            }
            FCMP | FCMPE | FCCMP | FCCMPE => {
                let b = Self::fbits(&o[0])?;
                let (x, y) = (self.fr(&o[0])?, self.fr(&o[1])?);
                let bits = |v: &str| format!("__builtin_bit_cast(u{b}, (f{b})({v}))");
                let capture = format!("fa_ = {}; fb_ = {};", bits(&x), bits(&y));
                match op {
                    FCMP | FCMPE => {
                        self.flags = Flags::Set("fcmp", b);
                        format!("{capture} nzcv = fcmp{b}({x}, {y});")
                    }
                    _ => {
                        let (Some(f), ConditionCode(k)) = (imm(&o[2]), o[3]) else {
                            return None;
                        };
                        self.flags = Flags::conditional("fcmp", b, f);
                        format!(
                            "fg_ = cc(nzcv, {k}); {capture} nzcv = fg_ ? fcmp{b}({x}, {y}) : {:#x};",
                            f << 28
                        )
                    }
                }
            }
            FCSEL => {
                fb?;
                let (x, y) = (self.fr(&o[1])?, self.fr(&o[2])?);
                let ConditionCode(k) = o[3] else { return None };
                self.fw(&o[0], &format!("cc(nzcv, {k}) ? {x} : {y}"))?
            }
            FMLA | FMLS => {
                let b = fb?;
                let (d, n, m) = (self.fr(&o[0])?, self.fr(&o[1])?, self.fr(&o[2])?);
                let n = if op == FMLS { format!("-{n}") } else { n };
                self.fw(&o[0], &format!("fma{b}({n}, {m}, {d})"))?
            }
            FMADD | FMSUB | FNMADD | FNMSUB => {
                let b = fb?;
                let (n, m, acc) = (self.fr(&o[1])?, self.fr(&o[2])?, self.fr(&o[3])?);
                let e = match op {
                    FMADD => format!("fma{b}({n}, {m}, {acc})"),
                    FMSUB => format!("fma{b}(-{n}, {m}, {acc})"),
                    FNMADD => format!("fma{b}(-{n}, {m}, -{acc})"),
                    _ => format!("fma{b}({n}, {m}, -{acc})"),
                };
                self.fw(&o[0], &e)?
            }
            FMOV => match (o[0], o[1]) {
                (SIMDRegister(sz, d), SIMDRegister(_, n)) => {
                    let v = self.v(n);
                    let ds = self.is_scalar_d(d);
                    let ns = self.is_scalar_d(n);
                    let dd = self.vd(d);
                    match sz {
                        SIMDSizeCode::D => Some(match (ds, ns) {
                            (true, true) => format!("{dd} = {v};"),
                            (true, false) => format!("{dd} = ((f64x2){v})[0];"),
                            (false, true) => format!("{dd} = (v128)(f64x2){{{v}}};"),
                            (false, false) => format!("{dd} = (v128){{{v}[0]}};"),
                        })?,
                        SIMDSizeCode::S => format!("{dd} = (v128)(u32x4){{((u32x4){v})[0]}};"),
                        _ => return None,
                    }
                }
                (SIMDRegister(sz, d), Register(_, _)) => {
                    let x = self.r(&o[1])?;
                    let ds = self.is_scalar_d(d);
                    let dd = self.vd(d);
                    match sz {
                        SIMDSizeCode::D if ds => format!("{dd} = __builtin_bit_cast(f64, {x});"),
                        SIMDSizeCode::D => format!("{dd} = (v128){{{x}}};"),
                        SIMDSizeCode::S => format!("{dd} = (v128)(u32x4){{{x}}};"),
                        _ => return None,
                    }
                }
                (Register(_, _), SIMDRegister(sz, n)) => {
                    let ns = self.is_scalar_d(n);
                    let v = self.v(n);
                    match sz {
                        SIMDSizeCode::D if ns => {
                            self.w(&o[0], &format!("__builtin_bit_cast(u64, {v})"))?
                        }
                        SIMDSizeCode::D => self.w(&o[0], &format!("{v}[0]"))?,
                        SIMDSizeCode::S => self.w(&o[0], &format!("((u32x4){v})[0]"))?,
                        _ => return None,
                    }
                }
                (Register(_, _), SIMDRegisterElementsLane(_, n, SIMDSizeCode::D, 1)) => {
                    let v = self.v(n);
                    self.w(&o[0], &format!("{v}[1]"))?
                }
                (SIMDRegisterElementsLane(_, d, SIMDSizeCode::D, 1), Register(_, _)) => {
                    let x = self.r(&o[1])?;
                    self.v(d);
                    format!("{}[1] = {x};", self.vd(d))
                }
                (SIMDRegister(..), ImmediateDouble(_)) => {
                    let x = self.fr(&o[1])?;
                    self.fw(&o[0], &x)?
                }
                _ => return None,
            },
            SCVTF | UCVTF => {
                let b = fb?;
                let fbits = imm(&o[2]).unwrap_or(0);
                let src = match o[1] {
                    SIMDRegister(SIMDSizeCode::D, n) => format!("{}[0]", self.v(n)),
                    SIMDRegister(SIMDSizeCode::S, n) => format!("((u32x4){})[0]", self.v(n)),
                    _ => self.r(&o[1])?,
                };
                let w = matches!(o[1], SIMDRegister(SIMDSizeCode::D, _)) || wide(&o[1]);
                let cast = match (op, w) {
                    (SCVTF, true) => "(i64)",
                    (SCVTF, false) => "(i32)",
                    (_, true) => "(u64)",
                    _ => "(u32)",
                };
                let mut e = format!("({}){cast}{src}", ft(b));
                if fbits > 0 {
                    e = format!("{e} / {:?}", 2f64.powi(fbits as i32));
                }
                self.fw(&o[0], &e)?
            }
            FCVTZS | FCVTZU | FCVTNS | FCVTNU | FCVTMS | FCVTMU | FCVTPS | FCVTPU | FCVTAS
            | FCVTAU => {
                let b = Self::fbits(&o[1])?;
                let mut x = self.fr(&o[1])?;
                if let Some(f) = imm(&o[2]) {
                    x = format!("{x} * {:?}", 2f64.powi(f as i32));
                }
                let sf = suffix(b);
                let x = match op {
                    FCVTNS | FCVTNU => format!("__builtin_rint{sf}({x})"),
                    FCVTMS | FCVTMU => format!("__builtin_floor{sf}({x})"),
                    FCVTPS | FCVTPU => format!("__builtin_ceil{sf}({x})"),
                    FCVTAS | FCVTAU => format!("rnda{b}({x})"),
                    _ => x,
                };
                let sign = if matches!(op, FCVTZS | FCVTNS | FCVTMS | FCVTPS | FCVTAS) {
                    's'
                } else {
                    'u'
                };
                match o[0] {
                    SIMDRegister(sz, d) => {
                        let n = ebits(sz);
                        let d = self.vd(d);
                        format!(
                            "{d} = (v128)(u{n}x{}){{TRUNC({sign}, {n}, {}, {x})}};",
                            128 / n,
                            ft(b)
                        )
                    }
                    _ => {
                        let n = if wide(&o[0]) { 64 } else { 32 };
                        self.w(&o[0], &format!("TRUNC({sign}, {n}, {}, {x})", ft(b)))?
                    }
                }
            }
            _ => return None,
        })
    }

    fn simd(&mut self, a: u64, i: &Instruction) -> Option<String> {
        let o = &i.operands;
        let op = i.opcode;
        let binary = |op: Opcode| -> Option<(char, &'static str)> {
            Some(match op {
                ADD => ('u', "{a} + {b}"),
                SUB => ('u', "{a} - {b}"),
                MUL => ('u', "{a} * {b}"),
                AND => ('u', "{a} & {b}"),
                ORR => ('u', "{a} | {b}"),
                EOR => ('u', "{a} ^ {b}"),
                BIC => ('u', "{a} & ~{b}"),
                ORN => ('u', "{a} | ~{b}"),
                FADD => ('f', "FV(vfadd, {a}, {b})"),
                FSUB => ('f', "FV(vfsub, {a}, {b})"),
                FMUL => ('f', "FV(vfmul, {a}, {b})"),
                FDIV => ('f', "FV(vfdiv, {a}, {b})"),
                CMEQ => ('u', "{a} == {b}"),
                CMGT => ('i', "{a} > {b}"),
                CMGE => ('i', "{a} >= {b}"),
                CMHI => ('u', "{a} > {b}"),
                CMHS => ('u', "{a} >= {b}"),
                CMLT => ('i', "{a} < {b}"),
                CMLE => ('i', "{a} <= {b}"),
                CMTST => ('u', "({a} & {b}) != 0"),
                FCMEQ => ('f', "{a} == {b}"),
                FCMGT => ('f', "{a} > {b}"),
                FCMGE => ('f', "{a} >= {b}"),
                FCMLT => ('f', "{a} < {b}"),
                FCMLE => ('f', "{a} <= {b}"),
                FACGE => (
                    'f',
                    "__builtin_elementwise_abs({a}) >= __builtin_elementwise_abs({b})",
                ),
                FACGT => (
                    'f',
                    "__builtin_elementwise_abs({a}) > __builtin_elementwise_abs({b})",
                ),
                SMAX => ('i', "__builtin_elementwise_max({a}, {b})"),
                SMIN => ('i', "__builtin_elementwise_min({a}, {b})"),
                UMAX => ('u', "__builtin_elementwise_max({a}, {b})"),
                UMIN => ('u', "__builtin_elementwise_min({a}, {b})"),
                FMAX => ('f', "FV(vfmax, {a}, {b})"),
                FMIN => ('f', "FV(vfmin, {a}, {b})"),
                FMAXNM => ('f', "FV(vfmaxnm, {a}, {b})"),
                FMINNM => ('f', "FV(vfminnm, {a}, {b})"),
                FABD => ('f', "__builtin_elementwise_abs(FV(vfsub, {a}, {b}))"),
                SABD => (
                    'i',
                    "__builtin_elementwise_max({a}, {b}) - __builtin_elementwise_min({a}, {b})",
                ),
                UABD => (
                    'u',
                    "__builtin_elementwise_max({a}, {b}) - __builtin_elementwise_min({a}, {b})",
                ),
                UHADD => ('u', "({a} & {b}) + (({a} ^ {b}) >> 1)"),
                SHADD => ('i', "({a} & {b}) + (({a} ^ {b}) >> 1)"),
                URHADD => ('u', "({a} | {b}) - (({a} ^ {b}) >> 1)"),
                SRHADD => ('i', "({a} | {b}) - (({a} ^ {b}) >> 1)"),
                UQADD => ('u', "__builtin_elementwise_add_sat({a}, {b})"),
                SQADD => ('i', "__builtin_elementwise_add_sat({a}, {b})"),
                UQSUB => ('u', "__builtin_elementwise_sub_sat({a}, {b})"),
                SQSUB => ('i', "__builtin_elementwise_sub_sat({a}, {b})"),
                USHL => ('u', "vshl({a}, {b})"),
                SSHL => ('i', "vshl({a}, {b})"),
                SQDMULH => ('i', "sqdmulh({a}, {b})"),
                _ => return None,
            })
        };
        let unary = |op: Opcode| -> Option<(char, &'static str)> {
            Some(match op {
                NOT => ('u', "~{a}"),
                NEG => ('i', "-{a}"),
                ABS => ('i', "__builtin_elementwise_abs({a})"),
                FNEG => ('f', "-{a}"),
                FABS => ('f', "__builtin_elementwise_abs({a})"),
                FSQRT => ('f', "FV(vfsqrt, {a})"),
                CNT => ('u', "__builtin_elementwise_popcount({a})"),
                RBIT => ('u', "__builtin_elementwise_bitreverse({a})"),
                CLZ => ('u', "vclz({a})"),
                FRINTM => ('f', "FV(vfloor, {a})"),
                FRINTP => ('f', "FV(vceil, {a})"),
                FRINTZ => ('f', "FV(vtrunc, {a})"),
                FRINTN | FRINTX | FRINTI => ('f', "FV(vrint, {a})"),
                FRINTA => ('f', "FV(vrnda, {a})"),
                _ => return None,
            })
        };
        let pairwise = |op: Opcode| match op {
            ADDP => Some(ADD),
            FADDP => Some(FADD),
            FMAXP => Some(FMAX),
            FMINP => Some(FMIN),
            FMAXNMP => Some(FMAXNM),
            FMINNMP | FMINMNP => Some(FMINNM),
            SMAXP => Some(SMAX),
            SMINP => Some(SMIN),
            UMAXP => Some(UMAX),
            UMINP => Some(UMIN),
            _ => None,
        };
        let (vs, es, _) = arrangement(&o[0]).unwrap_or((0, 0, 0));
        let lanes = vs.checked_div(es).unwrap_or(0);
        let full = 128u32.checked_div(es).unwrap_or(0);
        Some(match op {
            _ if es > 0
                && binary(op).is_some()
                && matches!(o[1], SIMDRegisterElements(..))
                && o[3] == Nothing =>
            {
                let (k, tmpl) = binary(op)?;
                let x = self.vr(&o[1], k)?;
                let y = match o[2] {
                    Immediate(_) | Imm64(_) | ImmediateDouble(_) => "0".into(),
                    _ => self.vr(&o[2], k)?,
                };
                self.vwr(&o[0], &fill(tmpl, &x, &y))?
            }
            _ if es > 0 && unary(op).is_some() && o[2] == Nothing => {
                let (k, tmpl) = unary(op)?;
                let x = self.vr(&o[1], k)?;
                self.vwr(&o[0], &fill(tmpl, &x, ""))?
            }
            SABA | UABA if es > 0 => {
                let k = if op == SABA { 'i' } else { 'u' };
                let (d, x, y) = (self.vr(&o[0], k)?, self.vr(&o[1], k)?, self.vr(&o[2], k)?);
                let e = format!(
                    "{d} + __builtin_elementwise_max({x}, {y}) - __builtin_elementwise_min({x}, {y})"
                );
                self.vwr(&o[0], &e)?
            }
            _ if matches!(o[0], SIMDRegister(SIMDSizeCode::D, _))
                && matches!(o[1], SIMDRegister(SIMDSizeCode::D, _))
                && matches!(
                    op,
                    ADD | SUB
                        | CMEQ
                        | CMGT
                        | CMGE
                        | CMHI
                        | CMHS
                        | CMTST
                        | CMLT
                        | CMLE
                        | USHL
                        | SSHL
                        | SHL
                        | USHR
                        | SSHR
                        | USRA
                        | SSRA
                        | URSHR
                        | SRSHR
                        | SLI
                        | SRI
                        | NEG
                        | ABS
                ) =>
            {
                let lane = |o: Operand| match o {
                    SIMDRegister(SIMDSizeCode::D, n) => {
                        SIMDRegisterElements(SIMDSizeCode::D, n, SIMDSizeCode::D)
                    }
                    o => o,
                };
                let mut v = *i;
                v.operands = o.map(lane);
                return self.simd(a, &v);
            }
            MLA | MLS | FMLA | FMLS if es > 0 => {
                let k = if matches!(op, MLA | MLS) { 'u' } else { 'f' };
                let (d, x, y) = (self.vr(&o[0], k)?, self.vr(&o[1], k)?, self.vr(&o[2], k)?);
                let e = match op {
                    MLA => format!("{d} + {x} * {y}"),
                    MLS => format!("{d} - {x} * {y}"),
                    FMLA => format!("FV(vfma, {x}, {y}, {d})"),
                    _ => format!("FV(vfma, -{x}, {y}, {d})"),
                };
                self.vwr(&o[0], &e)?
            }
            ORR | BIC | MOVI | MVNI | FMOV if es > 0 => {
                let v = match o[1] {
                    ImmShiftMSL(v, sh) => ((v as u64) << sh) | mask(sh as u32),
                    ImmediateDouble(f) if es == 32 => (f as f32).to_bits() as u64,
                    ImmediateDouble(f) if es == 64 => f.to_bits(),
                    ImmediateDouble(_) => return None,
                    _ => imm(&o[1])?,
                };
                let v = if op == MVNI { !v & mask(es) } else { v };
                let t = vty(es, 'u');
                let splat = format!("(({t}){{}} + {v:#x}ull)");
                let e = match op {
                    ORR => format!("{} | {splat}", self.vr(&o[0], 'u')?),
                    BIC => format!("{} & ~{splat}", self.vr(&o[0], 'u')?),
                    _ => splat,
                };
                self.vwr(&o[0], &e)?
            }
            MOVI => {
                let SIMDRegister(SIMDSizeCode::D, d) = o[0] else {
                    return None;
                };
                let v = imm(&o[1])?;
                let sd = self.is_scalar_d(d);
                let d = self.vd(d);
                if sd {
                    format!("{d} = __builtin_bit_cast(f64, {v:#x}ull);")
                } else {
                    format!("{d} = (v128){{{v:#x}ull}};")
                }
            }
            SHL | USHR | SSHR | USRA | SSRA | SRSHR | URSHR | SLI | SRI if es > 0 => {
                let sh = imm(&o[2])? as u32;
                let k = if matches!(op, SSHR | SSRA | SRSHR) {
                    'i'
                } else {
                    'u'
                };
                let x = self.vr(&o[1], k)?;
                let sh_r = if sh >= es {
                    if k == 'i' { es - 1 } else { 0 }
                } else {
                    sh
                };
                let shr = if sh >= es && k == 'u' {
                    format!("({x} & 0)")
                } else {
                    format!("({x} >> {sh_r})")
                };
                let e = match op {
                    SHL => format!("{x} << {sh}"),
                    USHR | SSHR => shr,
                    USRA | SSRA => format!("{} + {shr}", self.vr(&o[0], k)?),
                    SRSHR | URSHR => format!("{shr} + (({x} >> {}) & 1)", sh - 1),
                    SLI => format!(
                        "({x} << {sh}) | ({} & {:#x}ull)",
                        self.vr(&o[0], k)?,
                        mask(sh)
                    ),
                    _ => format!(
                        "{shr} | ({} & {:#x}ull)",
                        self.vr(&o[0], k)?,
                        if sh >= es {
                            mask(es)
                        } else {
                            !(mask(es) >> sh) & mask(es)
                        }
                    ),
                };
                self.vwr(&o[0], &e)?
            }
            USHLL | SSHLL | USHLL2 | SSHLL2 | UMULL | SMULL | UMULL2 | SMULL2 | UMLAL | SMLAL
            | UMLAL2 | SMLAL2 | UMLSL | SMLSL | UMLSL2 | SMLSL2 | UADDL | SADDL | UADDL2
            | SADDL2 | USUBL | SSUBL | USUBL2 | SSUBL2 | UADDW | SADDW | UADDW2 | SADDW2
            | USUBW | SSUBW | USUBW2 | SSUBW2 | UABDL | SABDL | UABDL2 | SABDL2 | UABAL | SABAL
            | UABAL2 | SABAL2 | SHLL | SHLL2 => {
                let name = format!("{op:?}");
                let k = if name.starts_with('S') { 'i' } else { 'u' };
                let high = name.ends_with('2');
                let kind = &name[1..name.len() - high as usize];
                let wt = vty(es, k);
                let SIMDRegisterElements(_, dn, _) = o[0] else {
                    return None;
                };
                let widen = |f: &mut Self, o: &Operand| -> Option<String> {
                    let v = f.vr(o, k)?;
                    let idx = range(if high { full } else { 0 }, full);
                    Some(format!(
                        "__builtin_convertvector({}, {wt})",
                        shuffle(&v, &v, &idx)
                    ))
                };
                let x = if kind.ends_with('W') {
                    self.vr(&o[1], k)?
                } else {
                    widen(self, &o[1])?
                };
                let e = if kind == "SHLL" || kind == "HLL" {
                    format!("{x} << {}", imm(&o[2])?)
                } else {
                    let y = widen(self, &o[2])?;
                    let abd = format!(
                        "__builtin_elementwise_max({x}, {y}) - __builtin_elementwise_min({x}, {y})"
                    );
                    match kind {
                        "MULL" => format!("{x} * {y}"),
                        "MLAL" => format!("(({wt}){}) + {x} * {y}", self.v(dn)),
                        "MLSL" => format!("(({wt}){}) - {x} * {y}", self.v(dn)),
                        "ADDL" | "ADDW" => format!("{x} + {y}"),
                        "SUBL" | "SUBW" => format!("{x} - {y}"),
                        "ABDL" => abd,
                        _ => format!("(({wt}){}) + {abd}", self.v(dn)),
                    }
                };
                self.vwr(&o[0], &e)?
            }
            XTN | XTN2 | SHRN | SHRN2 | RSHRN | RSHRN2 | FCVTN | FCVTN2 | FCVTL | FCVTL2
            | ADDHN | ADDHN2 | SUBHN | SUBHN2 | SQXTN | SQXTN2 | UQXTN | UQXTN2 | SQSHRN
            | SQSHRN2 | UQSHRN | UQSHRN2 | SQRSHRN | SQRSHRN2 | UQRSHRN | UQRSHRN2 | SQSHRUN
            | SQSHRUN2 | SQRSHRUN | SQRSHRUN2
                if es > 0 =>
            {
                let (_, sb, _) = arrangement(&o[1])?;
                let k = match op {
                    FCVTN | FCVTN2 | FCVTL | FCVTL2 => 'f',
                    SQXTN | SQXTN2 | SQSHRN | SQSHRN2 | SQRSHRN | SQRSHRN2 | SQSHRUN | SQSHRUN2
                    | SQRSHRUN | SQRSHRUN2 => 'i',
                    _ => 'u',
                };
                if k == 'f' && (sb < 32 || es < 32) {
                    return None;
                }
                let src = self.vr(&o[1], k)?;
                let SIMDRegisterElements(_, d, _) = o[0] else {
                    return None;
                };
                if matches!(op, FCVTL | FCVTL2) {
                    let lo = if op == FCVTL2 { 2 } else { 0 };
                    let low = shuffle(&src, &src, &range(lo, 2));
                    return self.vwr(&o[0], &format!("vfcvt64({low})"));
                }
                let src = match op {
                    SHRN | SHRN2 | SQSHRN | SQSHRN2 | UQSHRN | UQSHRN2 | SQSHRUN | SQSHRUN2 => {
                        format!("({src} >> {})", imm(&o[2])?)
                    }
                    ADDHN | ADDHN2 => format!("(({src} + {}) >> {es})", self.vr(&o[2], k)?),
                    SUBHN | SUBHN2 => format!("(({src} - {}) >> {es})", self.vr(&o[2], k)?),
                    RSHRN | RSHRN2 | SQRSHRN | SQRSHRN2 | UQRSHRN | UQRSHRN2 | SQRSHRUN
                    | SQRSHRUN2 => {
                        let sh = imm(&o[2])?;
                        format!("(({src} >> {sh}) + (({src} >> {}) & 1))", sh - 1)
                    }
                    _ => src,
                };
                let wt = vty(sb, k);
                let src = match op {
                    SQXTN | SQXTN2 | SQSHRN | SQSHRN2 | SQRSHRN | SQRSHRN2 => format!(
                        "__builtin_elementwise_min(__builtin_elementwise_max({src}, ({wt}){{}} - {0}ll - 1), ({wt}){{}} + {0}ll)",
                        mask(es - 1)
                    ),
                    SQSHRUN | SQSHRUN2 | SQRSHRUN | SQRSHRUN2 => format!(
                        "__builtin_elementwise_min(__builtin_elementwise_max({src}, ({wt}){{}}), ({wt}){{}} + {:#x}ll)",
                        mask(es)
                    ),
                    UQXTN | UQXTN2 | UQSHRN | UQSHRN2 | UQRSHRN | UQRSHRN2 => {
                        format!(
                            "__builtin_elementwise_min({src}, ({wt}){{}} + {:#x}ull)",
                            mask(es)
                        )
                    }
                    _ => src,
                };
                let nt = half(es, k);
                let narrow = match k {
                    'f' => format!("vfcvt32({src})"),
                    _ => format!("__builtin_convertvector({src}, {nt})"),
                };
                let idx = range(0, 128 / es);
                let e = if format!("{op:?}").ends_with('2') {
                    shuffle(
                        &format!("(({nt})(u64x1){{{}[0]}})", self.v(d)),
                        &narrow,
                        &idx,
                    )
                } else {
                    shuffle(&narrow, &format!("(({nt}){{}})"), &idx)
                };
                format!("{} = (v128)({e});", self.vd(d))
            }
            UZP1 | UZP2 | ZIP1 | ZIP2 | TRN1 | TRN2 if es > 0 => {
                let (x, y) = (self.vr(&o[1], 'u')?, self.vr(&o[2], 'u')?);
                let mut idx = vec![0; full as usize];
                for j in 0..lanes {
                    let p = j / 2;
                    idx[j as usize] = match op {
                        UZP1 | UZP2 => {
                            let src = 2 * j + (op == UZP2) as u32;
                            if src < lanes { src } else { full + src - lanes }
                        }
                        ZIP1 | ZIP2 => {
                            let base = p + if op == ZIP2 { lanes / 2 } else { 0 };
                            if j % 2 == 0 { base } else { full + base }
                        }
                        _ => {
                            let src = 2 * p + (op == TRN2) as u32;
                            if j % 2 == 0 { src } else { full + src }
                        }
                    };
                }
                self.vwr(&o[0], &shuffle(&x, &y, &idx))?
            }
            _ if es > 0 && pairwise(op).is_some() && matches!(o[2], SIMDRegisterElements(..)) => {
                let (k, tmpl) = binary(pairwise(op)?)?;
                let (x, y) = (self.vr(&o[1], k)?, self.vr(&o[2], k)?);
                let pick = |odd: u32| -> Vec<u32> {
                    (0..full)
                        .map(|j| {
                            let src = 2 * j + odd;
                            if j >= lanes {
                                0
                            } else if src < lanes {
                                src
                            } else {
                                full + src - lanes
                            }
                        })
                        .collect()
                };
                let e = fill(tmpl, &shuffle(&x, &y, &pick(0)), &shuffle(&x, &y, &pick(1)));
                self.vwr(&o[0], &e)?
            }
            ADDP | FADDP | FMAXNMP | FMINNMP | FMINMNP | FMAXP | FMINP
                if matches!(o[0], SIMDRegister(..)) =>
            {
                let (_, sb, _) = arrangement(&o[1])?;
                let k = if op == ADDP { 'u' } else { 'f' };
                let v = self.vr(&o[1], k)?;
                let (x, y) = (format!("{v}[0]"), format!("{v}[1]"));
                let e = match pairwise(op)? {
                    ADD => format!("{x} + {y}"),
                    p => format!("{}{sb}({x}, {y})", lower(p)),
                };
                match o[0] {
                    SIMDRegister(SIMDSizeCode::D, d) if k == 'u' => {
                        format!("{} = (v128){{{e}}};", self.vd(d))
                    }
                    _ => self.fw(&o[0], &e)?,
                }
            }
            ADDV | UMAXV | UMINV | SMAXV | SMINV | FMAXNMV | FMINNMV | FMAXV | FMINV => {
                let (vsb, sb, _) = arrangement(&o[1])?;
                let SIMDRegister(_, d) = o[0] else {
                    return None;
                };
                let k = match op {
                    SMAXV | SMINV => 'i',
                    ADDV | UMAXV | UMINV => 'u',
                    _ => 'f',
                };
                let mut v = self.vr(&o[1], k)?;
                if vsb == 64 {
                    v = shuffle(&v, &v, &range(0, 64 / sb));
                }
                let e = match op {
                    ADDV => format!("__builtin_reduce_add({v})"),
                    UMAXV | SMAXV => format!("__builtin_reduce_max({v})"),
                    UMINV | SMINV => format!("__builtin_reduce_min({v})"),
                    _ => {
                        let f = match op {
                            FMAXNMV => "fmaxnm32",
                            FMINNMV => "fminnm32",
                            FMAXV => "fmax32",
                            _ => "fmin32",
                        };
                        if sb != 32 || vsb != 128 {
                            return None;
                        }
                        format!("{f}({f}({v}[0], {v}[1]), {f}({v}[2], {v}[3]))")
                    }
                };
                let d = self.vd(d);
                format!(
                    "{d} = (v128)({}){{{e}}};",
                    vty(sb, if k == 'f' { 'f' } else { 'u' })
                )
            }
            BSL | BIT | BIF => {
                let (x, y) = (self.vr(&o[1], 'u')?, self.vr(&o[2], 'u')?);
                let d = self.vr(&o[0], 'u')?;
                let e = match op {
                    BSL => format!("({d} & {x}) | (~{d} & {y})"),
                    BIT => format!("({x} & {y}) | ({d} & ~{y})"),
                    _ => format!("({d} & {y}) | ({x} & ~{y})"),
                };
                self.vwr(&o[0], &e)?
            }
            EXT => {
                let (x, y) = (self.vr(&o[1], 'u')?, self.vr(&o[2], 'u')?);
                let k = imm(&o[3])? as u32;
                let idx: Vec<u32> = (0..16)
                    .map(|j| match vs {
                        128 => k + j,
                        _ if j >= 8 => 0,
                        _ if k + j < 8 => k + j,
                        _ => 16 + k + j - 8,
                    })
                    .collect();
                self.vwr(&o[0], &shuffle(&x, &y, &idx))?
            }
            REV64 | REV32 | REV16 if es > 0 => {
                let x = self.vr(&o[1], 'u')?;
                let per = match op {
                    REV64 => 64,
                    REV32 => 32,
                    _ => 16,
                } / es;
                let idx: Vec<u32> = (0..full)
                    .map(|j| (j / per) * per + (per - 1 - j % per))
                    .collect();
                self.vwr(&o[0], &shuffle(&x, &x, &idx))?
            }
            DUP => match (o[0], o[1]) {
                (SIMDRegisterElements(..), Register(..)) => {
                    let x = self.r(&o[1])?;
                    self.vwr(&o[0], &format!("(({}){{}} + (u{es}){x})", vty(es, 'u')))?
                }
                (SIMDRegisterElements(..), SIMDRegisterElementsLane(..)) => {
                    let x = self.vr(&o[1], 'u')?;
                    self.vwr(&o[0], &x)?
                }
                (SIMDRegister(sz, d), SIMDRegisterElementsLane(_, n, _, lane)) => {
                    let b = ebits(sz);
                    let t = vty(b, 'u');
                    let v = self.v(n);
                    format!("{} = (v128)({t}){{(({t}){v})[{lane}]}};", self.vd(d))
                }
                _ => return None,
            },
            INS => {
                let SIMDRegisterElementsLane(_, d, e, lane) = o[0] else {
                    return None;
                };
                let t = vty(ebits(e), 'u');
                let x = match o[1] {
                    SIMDRegisterElementsLane(_, n, _, l) => format!("(({t}){})[{l}]", self.v(n)),
                    _ => self.r(&o[1])?,
                };
                let cur = self.v(d);
                format!(
                    "{{{t} t_ = ({t}){cur}; t_[{lane}] = {x}; {} = (v128)t_;}}",
                    self.vd(d)
                )
            }
            UMOV | SMOV => {
                let SIMDRegisterElementsLane(_, n, e, lane) = o[1] else {
                    return None;
                };
                let b = ebits(e);
                let k = if op == SMOV { 'i' } else { 'u' };
                let v = self.v(n);
                let x = format!("(({}){v})[{lane}]", vty(b, k));
                let x = if op == SMOV && wide(&o[0]) {
                    format!("(u64)(i64){x}")
                } else {
                    x
                };
                self.w(&o[0], &x)?
            }
            SCVTF | UCVTF | FCVTZS | FCVTZU if es >= 32 => {
                let f = imm(&o[2]).unwrap_or(0);
                let scale = 2f64.powi(f as i32);
                let e = match op {
                    SCVTF | UCVTF => {
                        let x = self.vr(&o[1], if op == SCVTF { 'i' } else { 'u' })?;
                        let c = if es == 64 {
                            format!("(f64x2){{(f64){x}[0], (f64){x}[1]}}")
                        } else {
                            format!("__builtin_convertvector({x}, {})", vty(es, 'f'))
                        };
                        if f > 0 { format!("{c} / {scale:?}") } else { c }
                    }
                    _ => {
                        let mut x = self.vr(&o[1], 'f')?;
                        if f > 0 {
                            x = format!("FV(vfmul, {x}, ({}){{}} + {scale:?})", vty(es, 'f'));
                        }
                        let sign = if op == FCVTZS { 's' } else { 'u' };
                        if es == 32 {
                            format!("__builtin_wasm_trunc_saturate_{sign}_i32x4_f32x4({x})")
                        } else {
                            format!(
                                "(u64x2){{TRUNC({sign}, 64, f64, {x}[0]), TRUNC({sign}, 64, f64, {x}[1])}}"
                            )
                        }
                    }
                };
                self.vwr(&o[0], &e)?
            }
            TBL | TBX => {
                let SIMDRegisterGroup(_, n, _, count) = o[1] else {
                    return None;
                };
                let regs: Vec<String> = (0..count as u16).map(|k| self.v((n + k) % 32)).collect();
                let idx = self.vr(&o[2], 'u')?;
                let def = if op == TBX {
                    self.vr(&o[0], 'u')?
                } else {
                    "(u8x16){}".into()
                };
                let e = format!(
                    "tbl((v128[]){{{}}}, {}, (v128){idx}, (v128){def})",
                    regs.join(", "),
                    16 * count as u32
                );
                self.vwr(&o[0], &e)?
            }
            LD1 | ST1 | LD2 | ST2 | LD3 | ST3 | LD4 | ST4 | LD1R | LD2R | LD3R | LD4R => {
                let store = matches!(op, ST1 | ST2 | ST3 | ST4);
                let k = match op {
                    LD1 | ST1 | LD1R => 1,
                    LD2 | ST2 | LD2R => 2,
                    LD3 | ST3 | LD3R => 3,
                    _ => 4,
                };
                match o[0] {
                    SIMDRegisterGroup(gs, n, e, count) => {
                        let bytes = ebits(gs) / 8;
                        let eb = ebits(e) / 8;
                        let regs: Vec<u16> = (0..count as u16).map(|j| (n + j) % 32).collect();
                        self.mem(a, &o[1], false, |f, _| {
                            let mut s = String::new();
                            if matches!(op, LD1R | LD2R | LD3R | LD4R) {
                                let t = vty(8 * eb, 'u');
                                for (j, &r) in regs.iter().enumerate() {
                                    let d = f.vd(r);
                                    let z = if bytes == 8 {
                                        format!(" {d}[1] = 0;")
                                    } else {
                                        String::new()
                                    };
                                    write!(
                                        s,
                                        "{d} = (v128)(({t}){{}} + MEM(U{}, a_, {}));{z} ",
                                        8 * eb,
                                        j as u32 * eb
                                    )
                                    .unwrap();
                                }
                            } else if k == 1 {
                                for (j, &r) in regs.iter().enumerate() {
                                    let at = format!("a_, {}", j as u32 * bytes);
                                    if store {
                                        let v = f.v(r);
                                        match bytes {
                                            16 => write!(s, "MEM(V128, {at}) = {v}; "),
                                            _ => write!(s, "MEM(U64, {at}) = {v}[0]; "),
                                        }
                                    } else {
                                        let d = f.vd(r);
                                        match bytes {
                                            16 => write!(s, "{d} = MEM(V128, {at}); "),
                                            _ => write!(s, "{d} = (v128){{MEM(U64, {at})}}; "),
                                        }
                                    }
                                    .unwrap();
                                }
                            } else if store {
                                let vs: Vec<String> = regs.iter().map(|&r| f.v(r)).collect();
                                write!(
                                    s,
                                    "stn(a_, {k}, {eb}, {bytes}, (v128[]){{{}}});",
                                    vs.join(", ")
                                )
                                .unwrap();
                            } else {
                                write!(s, "v128 r_[4] = {{}}; ldn(a_, {k}, {eb}, {bytes}, r_);")
                                    .unwrap();
                                for (j, &r) in regs.iter().enumerate() {
                                    write!(s, " {} = r_[{j}];", f.vd(r)).unwrap();
                                }
                            }
                            Some(s)
                        })?
                    }
                    SIMDRegisterGroupLane(n, e, count, lane) => {
                        let eb = ebits(e) / 8;
                        let t = vty(8 * eb, 'u');
                        let regs: Vec<u16> = (0..count as u16).map(|j| (n + j) % 32).collect();
                        self.mem(a, &o[1], false, |f, _| {
                            let mut s = String::new();
                            for (j, &r) in regs.iter().enumerate() {
                                let at = format!("a_, {}", j as u32 * eb);
                                let v = f.v(r);
                                if store {
                                    write!(s, "MEM(U{}, {at}) = (({t}){v})[{lane}]; ", 8 * eb).unwrap();
                                } else {
                                    let d = f.vd(r);
                                    write!(s, "{{{t} t_ = ({t}){v}; t_[{lane}] = MEM(U{}, {at}); {d} = (v128)t_;}} ", 8 * eb).unwrap();
                                }
                            }
                            Some(s)
                        })?
                    }
                    _ => return None,
                }
            }
            AESE | AESD | AESMC | AESIMC | PMULL | PMULL2 | SHA1C | SHA1P | SHA1M | SHA1H
            | SHA1SU0 | SHA1SU1 | SHA256H | SHA256H2 | SHA256SU0 | SHA256SU1 | SHA512H
            | SHA512H2 | SHA512SU0 | SHA512SU1 | EOR3 | BCAX | XAR | RAX1 => {
                let reg = |o: &Operand| match *o {
                    SIMDRegister(_, n) | SIMDRegisterElements(_, n, _) => Some(n),
                    _ => None,
                };
                let d = reg(&o[0])?;
                let mut args = Vec::new();
                if !matches!(
                    op,
                    AESMC | AESIMC | SHA1H | PMULL | PMULL2 | EOR3 | BCAX | XAR | RAX1
                ) {
                    args.push(self.v(d));
                }
                for o in &o[1..] {
                    match *o {
                        Imm16(k) => args.push(k.to_string()),
                        Nothing => {}
                        _ => args.push(self.v(reg(o)?)),
                    }
                }
                let name = match op {
                    PMULL | PMULL2 => {
                        args.push(u8::from(op == PMULL2).to_string());
                        format!("pmull{}", arrangement(&o[1])?.1)
                    }
                    _ => lower(op),
                };
                format!("{} = {name}({});", self.vd(d), args.join(", "))
            }
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::certify;

    #[test]
    fn check_join_and_kill() {
        certify(0, 0, 4, 2, 5, [1, 2].into_iter());
        certify(0, 1, 0, 1, 2, [3].into_iter());
        certify(0, 2, 4, 4, 4, std::iter::empty());
    }

    #[test]
    #[should_panic(expected = "invalid register flow")]
    fn rejects_missing_loop_edge() {
        certify(0, 3, 1, 0, 1, [1, 1 << 63].into_iter());
    }
}
