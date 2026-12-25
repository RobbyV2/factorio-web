use super::*;
use SizeCode::X;

// x19-x28 and the low halves of v8-v15. A function that follows the AAPCS64 returns them as it found them and
// otherwise ignores what they hold at entry. Its caller has them in C locals, which no callee can change, so neither
// Ctx nor the stack frame has to carry them across a call. x29 stays: the unwinder computes frame addresses from it.
pub(crate) const BANK: u64 = 0x1ff8_0000 | 0xff00 << 32;

// x9-x18 and v16-v31, to which the AAPCS64 gives no meaning at entry
pub(super) const STRAY: u64 = 0x7fe00 | 0xffff_0000 << 32;

const NONE: i32 = i32::MIN;

// BANK registers a function reads before writing them, and those it returns changed
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub(crate) struct Contract {
    pub reads: u64,
    pub changes: u64,
}

#[derive(Clone, Copy, PartialEq)]
struct State {
    // BANK registers with their value from the entry on every path, and on some
    held: u64,
    may: u64,
    // those loaded back from their slot on some path and not written since
    back: u64,
    // offsets from sp at entry: what x0-x30 and sp point to, and where the held registers were saved
    places: [i32; 32],
    saved: [i32; 18],
}

impl Contract {
    pub fn join(self, o: Self) -> Self {
        Contract {
            reads: self.reads | o.reads,
            changes: self.changes | o.changes,
        }
    }
}

fn slot(n: u64) -> usize {
    (if n < 32 { n - 19 } else { n - 30 }) as usize
}

struct Access {
    at: i32,
    // each data operand: its size and the BANK register it moves whole
    parts: Vec<(i32, Option<u64>)>,
    base: Option<(u16, i32)>,
    store: bool,
}

fn access(i: &Instruction, s: &State) -> Option<Access> {
    let k = i.operands.iter().position(|o| {
        matches!(
            o,
            RegPreIndex(..) | RegPostIndex(..) | RegPostIndexReg(..) | RegRegOffset(..)
        )
    })?;
    let place = |n: u16, more: i32| match s.places[usize::from(n)] {
        NONE => NONE,
        p => p.saturating_add(more),
    };
    let (at, base) = match i.operands[k] {
        RegPreIndex(n, off, back) => (place(n, off), back.then(|| (n, place(n, off)))),
        RegPostIndex(n, off) => (place(n, 0), Some((n, place(n, off)))),
        RegPostIndexReg(n, _) => (place(n, 0), Some((n, NONE))),
        _ => (NONE, None),
    };
    let name = format!("{:?}", i.opcode);
    let whole = matches!(i.opcode, LDR | LDUR | LDP | STR | STUR | STP);
    let part = match name.as_str() {
        n if n.ends_with('B') => Some(1),
        n if n.ends_with('H') => Some(2),
        n if n.ends_with("SW") => Some(4),
        _ => None,
    };
    let parts = i.operands[..k]
        .iter()
        .map(|o| match *o {
            _ if let Some(size) = part => (size, None),
            Register(X, n @ 19..=28) if whole => (8, Some(u64::from(n))),
            SIMDRegister(SIMDSizeCode::D, n @ 8..=15) if whole => (8, Some(u64::from(n) + 32)),
            Register(SizeCode::W, _) => (4, None),
            SIMDRegister(z, _) => (bytes(z), None),
            SIMDRegisterGroup(_, _, _, n) => (16 * i32::from(n), None),
            SIMDRegisterGroupLane(_, z, n, _) => (bytes(z) * i32::from(n), None),
            _ => (8, None),
        })
        .collect();
    let atomic = [
        "SWP", "CAS", "LDADD", "LDCLR", "LDEOR", "LDSET", "LDSM", "LDUM",
    ];
    Some(Access {
        at,
        parts,
        base,
        store: name.starts_with("ST") || atomic.iter().any(|p| name.starts_with(p)),
    })
}

impl State {
    fn meet(&mut self, o: &State) -> bool {
        let before = *self;
        self.held &= o.held;
        self.may |= o.may;
        self.back |= o.back;
        let places = self.places.iter_mut().zip(o.places);
        for (a, b) in places.chain(self.saved.iter_mut().zip(o.saved)) {
            if *a != b {
                *a = NONE;
            }
        }
        *self != before
    }

    // Steps over an instruction that writes `defd`. `site` hears of each whole BANK register that is saved while held
    // or loaded back from there, by operand, and of every other access to a frame offset, with its size.
    fn step(
        &mut self,
        i: &Instruction,
        defd: u64,
        mut site: impl FnMut(usize, Option<u64>, i32, i32),
    ) {
        let (mut to, mut restored) = (None, 0);
        if let Some(a) = access(i, self) {
            to = a.base;
            let mut at = a.at;
            for (k, (size, whole)) in a.parts.into_iter().enumerate().filter(|_| a.at != NONE) {
                // a second store of a register that still has its value from the entry is a spill
                let own = whole.filter(|&n| match (a.store, self.saved[slot(n)]) {
                    (true, NONE) => self.held >> n & 1 != 0,
                    (_, saved) => saved == at && (!a.store || self.held >> n & 1 != 0),
                });
                for s in self.saved.iter_mut().filter(|s| a.store && **s != NONE) {
                    if at < *s + 8 && *s < at + size {
                        *s = NONE;
                    }
                }
                match own {
                    Some(n) if a.store => self.saved[slot(n)] = at,
                    Some(n) => restored |= 1 << n,
                    None => {}
                }
                site(k, own, at, size);
                at += size;
            }
        } else if let [RegisterOrSP(X, d), RegisterOrSP(_, n), more, _] = i.operands
            && let Some(v) = imm(&more).and_then(|v| i32::try_from(v).ok())
            && matches!(i.opcode, ADD | SUB)
        {
            let v = if i.opcode == ADD { v } else { -v };
            let p = self.places[usize::from(n)];
            to = Some((d, if p == NONE { NONE } else { p.saturating_add(v) }));
        } else if let (
            ORR,
            [
                Register(X, d @ 0..31),
                Register(_, 31),
                RegShift(ShiftStyle::LSL, 0, X, n @ 0..31),
                _,
            ],
        ) = (i.opcode, i.operands)
        {
            to = Some((d, self.places[usize::from(n)]));
        }
        self.held = self.held & !defd | restored;
        self.may = self.may & !defd | restored;
        self.back = self.back & !defd | restored;
        for n in bits(defd & 0xffff_ffff) {
            self.places[n as usize] = NONE;
        }
        if let Some((n, p)) = to {
            self.places[usize::from(n)] = p;
        }
        // the frame is gone, and a later one may save elsewhere
        if self.places[31] == 0 {
            self.saved = [NONE; 18];
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Exit {
    None,
    Return,
    Tail,
}

pub(super) struct Step {
    pub i: Option<Instruction>,
    pub used: u64,
    // what the functions it calls or jumps to take from Ctx
    pub passed: u64,
    pub defd: u64,
    // what the functions it jumps to return changed
    pub gone: u64,
    pub call: bool,
    pub exit: Exit,
}

#[derive(Default)]
pub(super) struct Bank {
    // by site, the operands that only save a register or load it back
    pub elided: BTreeMap<usize, u8>,
    // jumps out with the frame in place: a longjmp, an unwinder's last step or another part of the function
    pub transfers: BTreeSet<usize>,
    // every site a path reaches that leaves by a jump
    pub exits: Vec<usize>,
    pub contract: Contract,
}

// What an entry is: a function with an entry in the unwind table, which follows the AAPCS64 whatever paths a misread
// jump table seems to add; assembly without one; or code entered by jumps from another part, whose frame is in place.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Entered {
    Function,
    Assembly,
    Part,
}

// `succs` includes the landing pad of each call.
// `known`: what the contract holds in any case.
pub(super) fn saves(
    steps: &[Step],
    first: usize,
    succs: &[Vec<usize>],
    entered: Entered,
    known: Contract,
) -> Bank {
    let mut start = State {
        held: BANK,
        may: BANK,
        back: 0,
        places: [NONE; 32],
        saved: [NONE; 18],
    };
    if entered != Entered::Part {
        start.places[31] = 0;
    }
    let walk =
        |s: &mut State, step: &Step, site: &mut dyn FnMut(usize, Option<u64>, i32, i32)| match step
            .i
        {
            Some(i) if !step.call => s.step(&i, step.defd, site),
            _ => {
                s.held &= !step.defd;
                s.may &= !step.defd;
                s.back &= !step.defd;
                for n in (0..31).filter(|n| (CALLER_SAVED | step.defd) >> n & 1 != 0) {
                    s.places[n] = NONE;
                }
            }
        };
    let solve = |settled: &[Option<State>]| {
        let at = |k: usize, mut s: State| {
            s.places = settled
                .get(k)
                .copied()
                .flatten()
                .map_or(s.places, |s| s.places);
            s
        };
        let mut states: Vec<Option<State>> = vec![None; steps.len()];
        states[first] = Some(start);
        let mut work = vec![first];
        while let Some(k) = work.pop() {
            let mut s = at(k, states[k].expect("a reached site"));
            walk(&mut s, &steps[k], &mut |_, _, _, _| {});
            for &t in &succs[k] {
                let changed = match &mut states[t] {
                    Some(old) => old.meet(&s),
                    none => {
                        *none = Some(s);
                        true
                    }
                };
                if changed {
                    work.push(t);
                }
            }
        }
        let states = states.into_iter().enumerate();
        states.map(|(k, s)| Some(at(k, s?))).collect::<Vec<_>>()
    };
    // a store ends a save only at a place it has on every way
    let states = solve(&solve(&[]));
    let mut bank = Bank::default();
    let (mut sites, mut slots, mut others) = (Vec::new(), BTreeMap::new(), Vec::new());
    let (mut mixed, mut whole) = (0, true);
    // registers a return may leave changed: known, not known, and those a return may also leave unchanged
    let (mut written, mut unknown, mut partly) = (0, false, 0);
    // what this function's own caller has to pass for the functions it calls
    let mut asked = 0;
    // registers whose value from the entry may come back by a way that is no restore: stored a second time, or from
    // their slot by another access
    let mut door = 0;
    for (k, (state, step)) in states.iter().zip(steps).enumerate() {
        let Some(mut s) = *state else { continue };
        let (before, mut saving) = (s, 0);
        written |= (step.defd | step.gone) & BANK;
        let stores = step
            .i
            .is_some_and(|i| format!("{:?}", i.opcode).starts_with("ST"));
        let moved = |operand: usize| match step.i.map(|i| i.operands[operand]) {
            Some(Register(X, n @ 19..=28)) => 1 << n,
            Some(SIMDRegister(_, n @ 8..=15)) => 1 << (n + 32),
            _ => 0u64,
        };
        walk(&mut s, step, &mut |operand, own, at, size| {
            if let Some(n) = own {
                saving |= 1 << n;
                sites.push((k, operand, n));
                if *slots.entry(at).or_insert(n) != n {
                    mixed |= 1 << n | 1 << slots[&at];
                }
            } else {
                if stores {
                    door |= moved(operand) & before.may;
                }
                others.push((at, size));
            }
        });
        // checked apart from the order in which the solver met the paths
        for &t in &succs[k] {
            let known = states[t].is_some_and(|mut next| !next.meet(&s));
            assert!(known, "a frame state is missing at site {t}");
        }
        // Once a register is saved its old value means nothing to compiled code. The compiler may still name it where
        // the result does not depend on it. Assembly means what it names.
        asked |= step.passed & before.may;
        // what is read after it is restored has to be restored
        mixed |= (step.passed | step.used & !saving) & before.back;
        let read = step.used & !saving & before.may;
        let saved = |n: &u64| before.saved[slot(*n)] != NONE;
        let kept = bits(read).filter(|n| entered == Entered::Function && saved(n));
        let kept = kept.fold(0, |m, n| m | 1 << n);
        bank.contract.reads |= read & !kept;
        if step.exit == Exit::Tail {
            bank.exits.push(k);
        }
        match (step.exit, s.places[31]) {
            (Exit::None, _) => {}
            (_, 0) => {
                bank.contract.changes |= BANK & !s.held | step.gone;
                partly |= s.may;
            }
            (Exit::Return, _) => (whole, unknown) = (false, true),
            (Exit::Tail, _) => {
                bank.transfers.insert(k);
                whole = false;
            }
        }
    }
    for (at, size) in others {
        for (_, n) in slots.range(at - 7..at + size) {
            mixed |= 1 << n;
            door |= 1 << n;
        }
    }
    for ((a, m), (b, n)) in slots.iter().zip(slots.iter().skip(1)) {
        if b - a < 8 {
            mixed |= 1 << m | 1 << n;
        }
    }
    if entered == Entered::Function {
        // what a function saves is not an argument
        bank.contract.reads &= !slots.values().fold(0, |m, n| m | 1 << n);
        // nor does it have to be shown to restore what it does not write
        bank.contract.changes &= written;
        if unknown {
            (bank.contract.changes, partly) = (written, written);
        }
    }
    bank.contract = bank.contract.join(known);
    mixed |= bank.contract.changes;
    // what a caller takes back from Ctx it has to put there, unless every way through writes it and none brings the old
    // value back
    bank.contract.reads |= bank.contract.changes & (partly | door) | asked;
    for (k, operand, n) in sites {
        if whole && mixed >> n & 1 == 0 {
            *bank.elided.entry(k).or_default() |= 1u8 << operand;
        }
    }
    bank
}

// A function that jumps away owes its caller those registers it returns changed that the caller reads. They are in Ctx
// by then. Its target has to know of them if it or something it calls may store its own there, or if it takes over the
// frame, which then has the old values. Returns those targets, none standing for a pointer, with what they take over.
pub(crate) fn owed(
    lifted: &BTreeMap<u64, Lifted>,
    needs: &Needs,
    env: &Env,
) -> Vec<(Option<u64>, u64)> {
    let owes = |l: &Lifted| {
        let read = needs.out[needs.index[&l.stores.entry]];
        l.stores.contract.changes & !env.shared.changes & read
    };
    let owing: Vec<&Lifted> = lifted
        .values()
        .filter(|l| !l.stores.jumps.is_empty() && owes(l) != 0)
        .collect();
    if owing.is_empty() {
        return Vec::new();
    }
    let any = lifted.values().fold(0, |m, l| m | l.stores.gives);
    let own = |l: &Lifted| {
        if l.stores.by_pointer {
            any
        } else {
            l.stores.gives
        }
    };
    let mut gives: BTreeMap<u64, u64> = lifted.iter().map(|(&a, l)| (a, own(l))).collect();
    loop {
        let more = |(a, l): (&u64, &Lifted)| {
            let to = l.callees.iter().filter_map(|t| gives.get(t));
            let m = to.fold(gives[a], |m, t| m | t);
            (m != gives[a]).then_some((*a, m))
        };
        let more: Vec<(u64, u64)> = lifted.iter().filter_map(more).collect();
        if more.is_empty() {
            break;
        }
        gives.extend(more);
    }
    let mut found = Vec::new();
    for l in owing {
        for &t in &l.stores.jumps {
            let (told, stores) = match t {
                Some(t) => {
                    let told = env.bank.get(&t).map_or(0, |c| c.changes);
                    let stores = gives.get(&t).filter(|_| !env.parts.contains(&t));
                    (told, stores)
                }
                None => (env.shared.changes, Some(&any)),
            };
            let owe = owes(l) & !told & stores.copied().unwrap_or(BANK);
            if owe != 0 {
                found.push((t, owe));
            }
        }
    }
    found
}
