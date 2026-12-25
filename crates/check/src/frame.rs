// Proposes what a table says of stack frames. `rows::check` has to agree.
use std::collections::{BTreeMap, BTreeSet};

use recomp::frame;
pub use recomp::frame::{ENTRY, State};
use yaxpeax_arm::armv8::a64::{Instruction, Opcode, Operand};

use crate::{
    arm::{self, FORMS, LINK},
    proof::rows::{self, BANK, Contract, GPR, PAIR, PLACE, Row, SAVED, TOP},
    text::Binary,
};

// Where a function saves the registers of BANK, by their bits.
pub type Homes = BTreeMap<u64, i32>;
// The field of the certificate for each register that points into the frame, 0 to 3 for a to d.
pub type Lanes = [Option<u8>; 32];

// What a function does with its caller's registers.
pub struct Found {
    // those it leaves as it found them wherever it returns
    pub kept: u128,
    // the parts of it elsewhere that it jumps to with its frame in place
    pub parts: Vec<(usize, State)>,
    // whether it returns, or jumps to a function that will, with another address in x30 than it was called with
    pub strays: bool,
    // whether it jumps through a register with its frame in place, which no function is entered with: to a landing pad
    pub lands: bool,
    // the rows that save registers of BANK in the frame or load them back from there
    pub own: Vec<(u32, u128)>,
    pub homes: Homes,
    pub lanes: Lanes,
    // why the C may not leave out what it does
    pub wrong: Option<String>,
    // up to where it reads its caller's frame at known places, or may
    pub stack: i32,
    pub reached: Reached,
}

// Places in the frame, from sp at the entry of the function or of the one it is a piece of.
#[derive(Clone, Default)]
pub struct Reached {
    // of the saves and restores that the C leaves out
    pub slots: BTreeSet<i32>,
    // where anything else reads, with the size, and those whose address goes to other code or to memory
    pub loads: Vec<(i32, i32)>,
    pub sent: Vec<i32>,
    // of those in x8, whom to, who may not look at it
    pub maybe: Vec<(usize, i32)>,
    // where it reads or writes its caller's frame, with the size
    pub above: Vec<(i32, i32)>,
    // how many instructions load from known places
    pub near: usize,
}

impl Reached {
    pub fn join(&mut self, o: &Self) {
        self.slots.extend(&o.slots);
        self.loads.extend(&o.loads);
        self.sent.extend(&o.sent);
    }

    pub fn hit(&self, at: i32, size: i32) -> bool {
        self.slots.range(at - 7..at + size).next().is_some()
    }

    // Why the C may not leave out what it does.
    pub fn wrong(&self) -> Option<&'static str> {
        if self.loads.iter().any(|&(at, size)| self.hit(at, size)) {
            Some("reads a place whose save it leaves out")
        } else if self.sent.iter().any(|&at| self.hit(at, 1)) {
            Some("hands out the address of a save it leaves out")
        } else {
            None
        }
    }
}

// `first` is the state in which the function is entered. `throws` says of outside code whether it may leave by an exception.
// `elided` holds by address the registers of BANK that a load or store of the instruction moves and the C leaves out.
pub fn keeps(
    rows: &mut [Row],
    at: &[u64],
    bin: &impl Binary,
    first: State,
    contracts: &[Contract],
    throws: &[bool],
    elided: &BTreeMap<u64, u128>,
) -> Found {
    let (mut found, states) = states(rows, at, bin, first, contracts, throws);
    found.stack = stack(rows, at, bin, &states);
    let returns = |k: usize| returns(rows, contracts, k);
    found.wrong = sites(rows, at, bin, elided, &states, returns, &mut found).err();
    found.lanes = describe(rows, at, bin, &states, &found.homes, elided);
    let left = |k: usize| elided.get(&at[k]).map_or(0, |&m| m as u64);
    let moves = |r: &Row| r.moves | r.moves >> PAIR;
    if let Some(k) = (1..rows.len()).find(|&k| left(k) & !moves(&rows[k]) != 0) {
        let why = format!("leaves out no save or restore at {:x}", at[k]);
        found.wrong = Some(why);
    }
    found
}

// What each row finds, too.
pub fn states(
    rows: &[Row],
    at: &[u64],
    bin: &impl Binary,
    first: State,
    contracts: &[Contract],
    throws: &[bool],
) -> (Found, Vec<Option<State>>) {
    // the second time each row starts with the places of the first, so that one known only on some way counts nowhere
    let (_, states) = follow(rows, at, bin, first, contracts, throws, None);
    let places = |s: Option<State>| s.map_or([frame::NONE; 32], |s| s.places);
    let places: Vec<_> = states.into_iter().map(places).collect();
    follow(rows, at, bin, first, contracts, throws, Some(&places))
}

// Whether a register points into the frame anywhere, but for sp and x29.
pub fn points(states: &[Option<State>]) -> bool {
    let mut places = states.iter().flatten().flat_map(|s| &s.places[..29]);
    places.any(|&p| p != frame::NONE)
}

fn follow(
    rows: &[Row],
    at: &[u64],
    bin: &impl Binary,
    first: State,
    contracts: &[Contract],
    throws: &[bool],
    places: Option<&[[i32; 32]]>,
) -> (Found, Vec<Option<State>>) {
    let mut states: Vec<Option<State>> = vec![None; rows.len()];
    states[1] = Some(first);
    // rows are in the order of the code, so sweeps in that order come to an end soon
    let mut due = vec![false; rows.len()];
    due[1] = true;
    let mut next = 1;
    let mut found = Found {
        // the forms of a register mean something within one function only
        kept: (1 << FORMS) - 1,
        parts: Vec::new(),
        strays: false,
        lands: false,
        own: Vec::new(),
        homes: Homes::new(),
        lanes: [None; 32],
        wrong: None,
        stack: 0,
        reached: Reached::default(),
    };
    while let Some(k) = sweep(&mut due, &mut next) {
        let (r, mut s) = (&rows[k], states[k].expect("a state"));
        if let Some(places) = places {
            s.places = places[k];
        }
        match instruction(at[k], bin) {
            Some(i) => s.step(&i, r.writes, arm::stores(&i), |_, _, _, _| {}),
            None => s.lose(r.writes),
        }
        let mut go = |to: u64, s: State| {
            let old = &mut states[to as usize];
            let more = match old {
                Some(old) => old.meet(&s),
                None => {
                    *old = Some(s);
                    true
                }
            };
            due[to as usize] |= more && to != 0;
        };
        let callee = contracts[r.callee as usize];
        match r.kind {
            rows::FLOW => {
                go(r.next, s);
                go(r.other, s);
            }
            rows::CALL => {
                // the call's own landing pad, and where setjmp returned
                let (pad, mut handler) = (bin.pad(at[k] & !1), &rows[r.other as usize]);
                while handler.kind == rows::HANDLER && throws[r.callee as usize] {
                    let a = handler.address;
                    if pad == Some(a) || !bin.is_pad(a) {
                        let mut back = s;
                        back.lose(!(callee.keeps & SAVED));
                        go(handler.next, back);
                    }
                    handler = &rows[handler.other as usize];
                }
                s.lose(!callee.keeps);
                // places only the callee's own code tells apart, so that less about it never means more here
                for (n, p) in s.places.iter_mut().enumerate() {
                    if SAVED >> n & 1 == 0 {
                        *p = frame::NONE;
                    }
                }
                if callee.never == 0 {
                    go(r.next, s);
                }
            }
            rows::RET => {
                found.kept &= s.held;
                found.strays |= s.held & LINK == 0;
            }
            rows::TAIL if r.callee == 0 && s.places[31] != 0 => found.lands = true,
            rows::TAIL => {
                if s.places[31] == 0 || callee.kind == 2 {
                    found.kept &= s.held;
                    found.strays |= s.held & LINK == 0 && callee.never == 0;
                    // entered as by a call, which may be the only way in
                    if callee.kind != 2 {
                        found.parts.push((r.callee as usize, ENTRY));
                    }
                } else {
                    found.parts.push((r.callee as usize, s));
                }
                found.kept &= callee.keeps;
            }
            _ => {}
        }
    }
    (found, states)
}

fn instruction(at: u64, bin: &impl Binary) -> Option<Instruction> {
    let at = Some(at).filter(|a| a & 1 == 0)?;
    bin.word(at).and_then(arm::decode)
}

// Up to where a function reads its caller's frame. A jump to another function passes that on.
fn stack(rows: &[Row], at: &[u64], bin: &impl Binary, states: &[Option<State>]) -> i32 {
    let mut end = 0;
    for (k, state) in states.iter().enumerate().skip(1) {
        let (Some(mut s), Some(i)) = (*state, instruction(at[k], bin)) else {
            continue;
        };
        if rows[k].kind == rows::TAIL || s.places[..29].iter().any(|&p| p >= 0) {
            return i32::MAX;
        }
        s.step(&i, rows[k].writes, false, |_, at, size, _| {
            end = end.max(at + size)
        });
    }
    end
}

// Whether a way leads from row k to a return.
fn returns(rows: &[Row], contracts: &[Contract], k: usize) -> bool {
    let (mut seen, mut work) = (vec![false; rows.len()], vec![k as u64]);
    seen[0] = true;
    while let Some(k) = work.pop() {
        if std::mem::replace(&mut seen[k as usize], true) {
            continue;
        }
        let r = &rows[k as usize];
        match r.kind {
            rows::RET | rows::TAIL => return true,
            rows::CALL if contracts[r.callee as usize].never == 1 => work.push(r.other),
            rows::TRAP => {}
            _ => work.extend([r.next, r.other]),
        }
    }
    false
}

// Finds the saves and restores, and whether anything else gets at one that the C leaves out.
fn sites(
    rows: &[Row],
    at: &[u64],
    bin: &impl Binary,
    elided: &BTreeMap<u64, u128>,
    states: &[Option<State>],
    returns: impl Fn(usize) -> bool,
    found: &mut Found,
) -> Result<(), String> {
    let reached = &mut found.reached;
    let (mut saves, mut restored) = (Vec::new(), BTreeSet::new());
    for (k, state) in states.iter().enumerate().skip(1) {
        let (Some(mut s), Some(i)) = (*state, instruction(at[k], bin)) else {
            continue;
        };
        let out = elided.get(&at[k]).copied().unwrap_or(0);
        let stores = arm::stores(&i);
        let r = &rows[k];
        let given = match r.kind {
            rows::CALL | rows::TAIL => 0xff,
            _ if stores => r.reads as u64 & !reach(&i, r.writes).map_or(0, |r| 1 << r.by),
            _ => 0,
        };
        let given = (0..32).filter(|n| given >> n & 1 != 0);
        let given = given.map(|n| s.places[n]);
        reached.sent.extend(given.filter(|&p| p != frame::NONE));
        if matches!(r.kind, rows::CALL | rows::TAIL) && s.places[8] != frame::NONE {
            reached.maybe.push((r.callee as usize, s.places[8]));
        }
        let (mut mine, mut near) = (0, false);
        s.step(&i, rows[k].writes, stores, |register, at, size, right| {
            near = true;
            if right && register & BANK != 0 {
                mine |= register;
            }
            // one it stores and never loads back is a value like any other
            if register & BANK != 0 && (right && !stores || out & register != 0) {
                found.homes.entry(register as u64).or_insert(at);
            }
            match (out & register != 0, stores) {
                (true, true) => saves.push((k, at)),
                (true, false) => _ = restored.insert(at),
                (false, false) => reached.loads.push((at, size)),
                (false, true) => {}
            }
            if out & register != 0 {
                reached.slots.insert(at);
            }
            if at + size > 0 {
                reached.above.push((at, size));
            }
        });
        reached.near += usize::from(near && arm::loads(&i));
        if mine != 0 {
            found.own.push((k as u32, mine));
        }
    }
    if let Some(why) = reached.wrong() {
        Err(why.to_owned())
    } else if (saves.iter()).any(|(k, at)| !restored.contains(at) && returns(*k)) {
        Err("leaves out a save that it does not restore".to_owned())
    } else {
        Ok(())
    }
}

pub fn place(p: i32) -> u64 {
    TOP.wrapping_add_signed(p.into())
}

fn pointer(register: usize, at: i32) -> u64 {
    1 << register | place(at) << PLACE
}

// The certificate of a function's entry in the state given.
pub fn entry(s: &State, saves: u64) -> [u64; 5] {
    let known = |n: usize| match s.places[n] {
        frame::NONE => 0,
        p => pointer(n, p),
    };
    let held = (s.held & BANK) as u64;
    [known(31), known(29), 0, 0, held | saves << PAIR]
}

// Fills in what each row's instruction does in the frame.
pub fn describe(
    rows: &mut [Row],
    at: &[u64],
    bin: &impl Binary,
    states: &[Option<State>],
    homes: &Homes,
    elided: &BTreeMap<u64, u128>,
) -> Lanes {
    // by row: the pointers its instruction needs, and the one it makes of which
    let (mut uses, mut makes) = (vec![0u64; rows.len()], vec![None; rows.len()]);
    for r in &mut *rows {
        (r.base, r.made, r.low, r.high, r.moves) = (0, 0, 0, 0, 0);
    }
    for (k, state) in states.iter().enumerate().skip(1) {
        let (Some(s), r) = (*state, &mut rows[k]) else {
            continue;
        };
        let known = |n: usize| (s.places[n] != frame::NONE).then(|| pointer(n, s.places[n]));
        if matches!(r.kind, rows::CALL | rows::TAIL) {
            if let Some(sp) = known(31).filter(|_| s.places[31] <= 0) {
                (r.base, r.high, uses[k]) = (sp, sp >> PLACE, rows::SP | rows::FP);
            }
            continue;
        }
        if r.kind == rows::RET {
            (r.base, uses[k]) = (known(31).unwrap_or(0), rows::SP);
            continue;
        }
        let Some(i) = instruction(at[k], bin) else {
            continue;
        };
        let Some(reach) = reach(&i, r.writes) else {
            continue;
        };
        let n = reach.by;
        let Some(base) = known(n) else { continue };
        let to = |offset: i32| s.places[n] + offset;
        // what the C leaves out can only be one, and the check says whether it is
        let left = elided.get(&at[k]).copied().unwrap_or(0);
        let mut mine = 0;
        let mut after = s;
        after.step(&i, r.writes, arm::stores(&i), |register, at, _, right| {
            let left = left & register != 0;
            if (right || left) && homes.get(&(register as u64)) == Some(&at) {
                mine |= register as u64;
            }
        });
        let [first, second] = reach.moves.map(|m| m & mine);
        if first | second != 0 || reach.low < reach.high {
            // what lies above is the caller's
            if to(reach.high) > 0 {
                continue;
            }
            (r.low, r.high) = (place(to(reach.low)), place(to(reach.high)));
            (r.base, r.moves, uses[k]) = (base, first | second << PAIR, 1 << n);
        }
        makes[k] = reach
            .made
            .map(|(d, offset)| (n, d, base, pointer(d, to(offset))));
    }
    let mut lanes = [None; 32];
    (lanes[31], lanes[29]) = (Some(0), Some(1));
    let need = needs(rows, &uses, &makes);
    // a field for each register while there are some
    let mut meets = [0u64; 32];
    for m in &need {
        for n in (0..32).filter(|n| m >> n & 1 != 0) {
            meets[n] |= m & !(1 << n);
        }
    }
    let used = need.iter().fold(0, |all, m| all | m);
    for n in (0..29).rev().filter(|n| used >> n & 1 != 0) {
        let taken = (0..32).filter(|m| meets[n] >> m & 1 != 0);
        let taken: Vec<_> = taken.filter_map(|m| lanes[m]).collect();
        lanes[n] = (0..4).find(|lane| !taken.contains(lane));
    }
    for (k, make) in makes.iter().enumerate() {
        let after = need[rows[k].next as usize] | need[rows[k].other as usize];
        if let Some((_, d, base, made)) = *make
            && after >> d & 1 != 0
        {
            (rows[k].base, rows[k].made) = (base, made);
        }
    }
    lanes
}

type Make = Option<(usize, usize, u64, u64)>;

// Before each row, the registers whose place something after it needs.
fn needs(rows: &[Row], uses: &[u64], makes: &[Make]) -> Vec<u64> {
    let mut need = vec![0u64; rows.len()];
    loop {
        let mut changed = false;
        for (k, r) in rows.iter().enumerate().skip(1).rev() {
            let after = need[r.next as usize] | need[r.other as usize];
            let from = match makes[k] {
                Some((n, d, ..)) if after >> d & 1 != 0 => 1 << n,
                _ => 0,
            };
            let before = (uses[k] | from | after & !(r.writes as u64)) & GPR;
            changed |= need[k] != before;
            need[k] = before;
        }
        if !changed {
            return need;
        }
    }
}

// What an instruction does by a register and constants, as in `Row` but from that register on.
#[derive(Debug)]
pub struct Reach {
    pub by: usize,
    pub low: i32,
    pub high: i32,
    pub made: Option<(usize, i32)>,
    pub moves: [u64; 2],
}

pub fn reach(i: &Instruction, writes: u128) -> Option<Reach> {
    use Opcode::*;
    use Operand::*;
    let memory = i.operands.iter().find_map(|o| match *o {
        RegPreIndex(n, ..) | RegPostIndex(n, _) | RegPostIndexReg(n, _) => Some(n),
        _ => None,
    });
    let sum = match i.operands {
        [_, RegisterOrSP(_, n), ..] | [_, Register(_, 31), RegShift(.., n), _] => Some(n),
        _ => None,
    };
    let by = usize::from(memory.or(sum)?);
    let mut s = ENTRY;
    s.places[31] = frame::NONE;
    s.places[by] = 0;
    let (stores, mut sites) = (arm::stores(i), Vec::new());
    s.step(i, writes, stores, |register, at, size, _| {
        sites.push((register, at, size));
    });
    let low = sites.first().map_or(0, |s| s.1);
    let end = sites.iter().map(|s| s.1 + s.2).max().unwrap_or(low);
    let whole = matches!(i.opcode, LDR | LDUR | LDP | STR | STUR | STP);
    let moved = |at: i32| {
        let mut here = sites.iter().filter(|s| whole && s.1 == at && s.2 >= 8);
        here.next().map_or(0, |s| (s.0 & BANK) as u64)
    };
    let made = (0..32).find(|&d| writes >> d & 1 != 0 && s.places[d] != frame::NONE);
    Some(Reach {
        by,
        low,
        high: if stores { end } else { low },
        made: made.map(|d| (d, s.places[d])),
        moves: [moved(low), moved(low + 8)],
    })
}

// The next row that is due, from `next` on and then from the start.
pub fn sweep(due: &mut [bool], next: &mut usize) -> Option<usize> {
    let after = due[*next..].iter().position(|d| *d).map(|k| k + *next);
    let k = after.or_else(|| due.iter().position(|d| *d))?;
    (due[k], *next) = (false, k + 1);
    Some(k)
}
