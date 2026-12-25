// Whether anything the program does can depend on what a register holds that nothing has set. The value is followed bit by
// bit through the Arm code, on every way on which some bit still depends on it, into the functions it is passed to and
// through the stack. It must decide no branch, be no part of an address and reach no memory but the function's own frame,
// no code behind a pointer and no result a caller reads. Then both programs do the same whatever the register holds.
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet, HashMap},
};

use recomp::frame;
use yaxpeax_arm::armv8::a64::{
    Instruction, Opcode, Operand, SIMDSizeCode as Size, ShiftStyle, SizeCode,
};

use crate::{
    arm::{self, Facts, Flow, NZCV},
    proof::rows::{ARGUMENTS, BANK, Contract, PASSED, RESULTS, SAVED},
    text::Binary,
};

const NONE: i32 = frame::NONE;
// how many instructions are followed for one place, and how many calls deep
const STEPS: usize = 2_000_000;
const DEPTH: usize = 12;
// how many ways to one instruction are kept apart
const WAYS: usize = 64;

// What is known of 64 bits: those that may depend on the unset register, and of the others those that are 0 or 1.
#[derive(Clone, Copy, PartialEq, Default)]
struct Bits {
    loose: u64,
    zero: u64,
    one: u64,
}

const ANY: Bits = Bits {
    loose: 0,
    zero: 0,
    one: 0,
};
const LOOSE: Bits = Bits {
    loose: !0,
    zero: 0,
    one: 0,
};

fn ones(n: u32) -> u64 {
    if n >= 64 { !0 } else { (1 << n) - 1 }
}

impl Bits {
    fn of(v: u64) -> Self {
        Self {
            loose: 0,
            zero: !v,
            one: v,
        }
    }

    fn known(self, width: u32) -> Option<u64> {
        let m = ones(width);
        ((self.zero | self.one) & m == m).then_some(self.one & m)
    }

    // the low bits, with 0 above
    fn low(self, width: u32) -> Self {
        let m = ones(width);
        Self {
            loose: self.loose & m,
            zero: self.zero | !m,
            one: self.one & m,
        }
    }

    fn left(self, n: u32) -> Self {
        let up = |v: u64| v.checked_shl(n).unwrap_or(0);
        Self {
            loose: up(self.loose),
            zero: up(self.zero) | ones(n),
            one: up(self.one),
        }
    }

    fn right(self, n: u32) -> Self {
        let down = |v: u64| v.checked_shr(n).unwrap_or(0);
        Self {
            loose: down(self.loose),
            zero: down(self.zero) | !down(!0),
            one: down(self.one),
        }
    }

    fn right_signed(self, n: u32) -> Self {
        let down = |v: u64| (v as i64 >> n.min(63)) as u64;
        Self {
            loose: down(self.loose),
            zero: down(self.zero),
            one: down(self.one),
        }
    }

    // the low bits, with copies of the highest above
    fn signed(self, width: u32) -> Self {
        let up = |v: u64| ((v << (64 - width)) as i64 >> (64 - width)) as u64;
        Self {
            loose: up(self.loose),
            zero: up(self.zero),
            one: up(self.one),
        }
    }

    fn and(self, o: Self) -> Self {
        Self {
            loose: self.loose & !o.zero | o.loose & !self.zero,
            zero: self.zero | o.zero,
            one: self.one & o.one,
        }
    }

    fn not(self) -> Self {
        Self {
            loose: self.loose,
            zero: self.one,
            one: self.zero,
        }
    }

    fn or(self, o: Self) -> Self {
        self.not().and(o.not()).not()
    }

    fn xor(self, o: Self) -> Self {
        Self {
            loose: self.loose | o.loose,
            zero: self.zero & o.zero | self.one & o.one,
            one: self.zero & o.one | self.one & o.zero,
        }
    }

    // a sum or difference: a carry goes up from the lowest loose bit
    fn sum(self, o: Self, minus: bool) -> Self {
        match (self.known(64), o.known(64)) {
            (Some(a), Some(b)) if minus => Self::of(a.wrapping_sub(b)),
            (Some(a), Some(b)) => Self::of(a.wrapping_add(b)),
            _ => match self.loose | o.loose {
                0 => ANY,
                m => Self {
                    loose: !ones(m.trailing_zeros()),
                    ..ANY
                },
            },
        }
    }

    // what holds of either
    fn join(self, o: Self) -> Self {
        let loose = self.loose | o.loose;
        Self {
            loose,
            zero: self.zero & o.zero & !loose,
            one: self.one & o.one & !loose,
        }
    }
}

// A byte of the stack.
#[derive(Clone, Copy, PartialEq)]
struct Byte {
    bits: Bits,
    // in the slot where a function saves a register for its caller, which nothing else touches (see `frame`)
    save: bool,
    // stored since the last call, as an argument on the stack is
    fresh: bool,
}

// What the flags were set from: a register's low bits against a number, or those bits of it that a mask selects. Of an
// instruction that also keeps its result, whether that is 0.
#[derive(Clone, Copy, PartialEq)]
enum From {
    Unknown,
    Compared(u16, u32, u64),
    Masked(u16, u64),
}

#[derive(Clone, PartialEq)]
pub struct State {
    x: [Bits; 32],
    v: [[Bits; 2]; 32],
    // N, Z, C and V in bits 3 to 0
    flags: Bits,
    from: From,
    // two registers of which one is a copy of the other
    copy: Option<(u16, u16)>,
    // which registers point into the stack, as offsets from sp at the function's entry
    frame: frame::State,
    // bytes there of which something is known
    memory: BTreeMap<i32, Byte>,
    // whether a pointer to a place on the stack is where it is not followed, so that anything may be read or changed there
    // but the slots of saved registers
    open: bool,
    // registers set since the last call
    fresh: u128,
}

// Who a call or jump leads to: its contract, whether it can leave by an exception, and where its code is.
#[derive(Clone)]
pub struct Callee {
    pub contract: Contract,
    // the registers it reads before it sets them
    pub takes: u128,
    // whether it or its caller goes by AAPCS64, by which most registers are unset after the call
    pub compiled: bool,
    pub throws: bool,
    pub code: Option<u64>,
    // up to where it reads its caller's frame, whose arguments lie there
    pub stack: i32,
}

// Whether only saved registers still hold the value, to be brought back, and which small numbers the registers are known
// to hold, 0 standing for none.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
struct Known {
    rests: bool,
    numbers: [u8; 32],
}

// What one search has used up and found on the way.
struct Search {
    left: Cell<usize>,
    // slots of the first function that hold a saved register while a pointer may lead anywhere on the stack, and those
    // from which one was brought back
    trusted: RefCell<BTreeSet<i32>>,
    restored: RefCell<BTreeSet<i32>>,
}

// How code ends that was followed: what holds at its returns and where an exception leaves it, if something still depends
// on the value there, and whether it also returns where nothing does.
#[derive(Default)]
struct Ends {
    back: Option<State>,
    thrown: Option<State>,
    clean: bool,
}

// Where a jump goes on, or what holds where the function returns that it was to.
type Jump = (Option<(u64, State)>, Option<State>);

// What holds after a call, whether it comes back, and what holds at the call's landing pad.
struct Called {
    after: State,
    returns: bool,
    pad: State,
}

pub struct Code<'a, B> {
    pub bin: &'a B,
    // by address of the call or jump, none for one through a register
    pub callee: &'a (dyn Fn(u64) -> Option<Callee> + Sync),
    pub tables: &'a HashMap<u64, Vec<u64>>,
    // whether a function begins at an address, which is entered with nothing in its frame
    pub begins: &'a (dyn Fn(u64) -> bool + Sync),
}

// The instruction at which something may depend on the value, and how.
pub type Why = (u64, &'static str);

enum Test {
    Known(bool),
    Either,
    Loose,
}

// Whether a condition holds for the flags N, Z, C, V.
fn holds(condition: u8, f: u64) -> bool {
    let [v, c, z, n] = [0, 1, 2, 3].map(|k| f >> k & 1 != 0);
    let is = match condition >> 1 {
        0 => z,
        1 => c,
        2 => n,
        3 => v,
        4 => c && !z,
        5 => n == v,
        6 => n == v && !z,
        _ => return true,
    };
    is != (condition & 1 != 0)
}

// the flags a comparison may have set
fn possible(f: Bits) -> impl Iterator<Item = u64> {
    (0..16).filter(move |v| v & f.zero == 0 && !v & f.one == 0)
}

fn test(f: Bits, condition: u8) -> Test {
    let mut seen = [[false; 2]; 16];
    for v in possible(f) {
        seen[(v & !f.loose) as usize][usize::from(holds(condition, v))] = true;
    }
    if seen.iter().any(|s| s[0] && s[1]) {
        Test::Loose
    } else if seen.iter().any(|s| s[0]) && seen.iter().any(|s| s[1]) {
        Test::Either
    } else {
        Test::Known(seen.iter().any(|s| s[1]))
    }
}

// N, Z, C, V of a - b, a + b or a & b.
fn compare(op: Opcode, a: Bits, b: Bits, width: u32) -> Bits {
    use Opcode::*;
    let (a, b) = (a.low(width), b.low(width));
    let top = |v: u64| v >> (width - 1) & 1 != 0;
    let pack =
        |n, z, c, v| u64::from(n) << 3 | u64::from(z) << 2 | u64::from(c) << 1 | u64::from(v);
    let small = |f: Bits| Bits {
        loose: f.loose & 15,
        ..f
    };
    let known = a.known(64).zip(b.known(64));
    if matches!(op, ANDS | BICS) {
        let r = a.and(if op == BICS { b.not() } else { b }).low(width);
        let mut f = Bits { zero: 0b11, ..ANY };
        let mut set = |bit: u64, is: Option<bool>, loose: bool| match is {
            Some(true) => f.one |= bit,
            Some(false) => f.zero |= bit,
            None if loose => f.loose |= bit,
            None => {}
        };
        let zero = if r.one != 0 {
            Some(false)
        } else {
            r.known(64).map(|v| v == 0)
        };
        set(4, zero, r.loose != 0);
        let sign = [r.zero, r.one].map(top);
        let sign = if sign[0] {
            Some(false)
        } else {
            sign[1].then_some(true)
        };
        set(8, sign, top(r.loose));
        return f;
    }
    let minus = matches!(op, SUBS | CCMP);
    if let Some((a, b)) = known {
        let r = if minus {
            a.wrapping_sub(b)
        } else {
            a.wrapping_add(b)
        } & ones(width);
        let carry = if minus { a >= b } else { r < a };
        let over = if minus {
            top((a ^ b) & (a ^ r))
        } else {
            top((a ^ r) & (b ^ r))
        };
        return small(Bits::of(pack(top(r), r == 0, carry, over)));
    }
    let mut f = if a.loose | b.loose != 0 {
        small(LOOSE)
    } else {
        ANY
    };
    // they differ in a bit
    if minus && (a.one & b.zero | a.zero & b.one) & ones(width) != 0 {
        (f.zero, f.loose) = (f.zero | 4, f.loose & !4);
    }
    // whatever the rest is, one is not below the other
    if minus && !a.zero < b.one {
        (f.zero, f.loose) = (f.zero | 6, f.loose & !6);
    }
    if minus && a.one >= !b.zero {
        (f.one, f.loose) = (f.one | 2, f.loose & !2);
    }
    f
}

fn wide(o: &Operand) -> u32 {
    match *o {
        Operand::Register(SizeCode::W, _)
        | Operand::RegisterOrSP(SizeCode::W, _)
        | Operand::RegShift(_, _, SizeCode::W, _) => 32,
        Operand::SIMDRegister(s, _) => match s {
            Size::B => 8,
            Size::H => 16,
            Size::S => 32,
            _ => 64,
        },
        _ => 64,
    }
}

fn is_memory(o: &Operand) -> bool {
    use Operand::*;
    matches!(
        o,
        RegPreIndex(..) | RegPostIndex(..) | RegPostIndexReg(..) | RegRegOffset(..)
    )
}

impl State {
    // Registers m that nothing has set, where the frame is as given. `open`: whether a pointer may lead to it. `fresh` were
    // set since the last call.
    pub fn unset(m: u128, frame: frame::State, open: bool, fresh: u128) -> Self {
        let mut s = State {
            x: [ANY; 32],
            v: [[ANY; 2]; 32],
            flags: ANY,
            from: From::Unknown,
            copy: None,
            frame,
            memory: BTreeMap::new(),
            open,
            fresh,
        };
        s.fill(m, LOOSE);
        s
    }

    // What a caller finds in its registers that has the frame given, after a callee that leaves `keeps` as it found them.
    pub fn returned(&self, frame: frame::State, open: bool, keeps: u128) -> Self {
        let mut s = State {
            x: self.x,
            v: self.v,
            ..State::unset(0, frame, open, RESULTS)
        };
        s.fill(SAVED & keeps, ANY);
        s
    }

    fn read(&self, o: &Operand) -> Bits {
        use Operand::*;
        match *o {
            Register(_, 31) => Bits::of(0),
            Register(s, n) | RegisterOrSP(s, n) if s == SizeCode::W => {
                self.x[usize::from(n)].low(32)
            }
            Register(_, n) | RegisterOrSP(_, n) => self.x[usize::from(n)],
            Immediate(v) => Bits::of(v.into()),
            Imm64(v) => Bits::of(v),
            Imm16(v) => Bits::of(v.into()),
            ImmShift(v, n) => Bits::of(u64::from(v) << n),
            RegShift(style, n, s, r) => {
                let width = if s == SizeCode::W { 32 } else { 64 };
                let v = self.read(&Register(s, r));
                let n = u32::from(n);
                match style {
                    ShiftStyle::LSL => v.left(n).low(width),
                    ShiftStyle::LSR => v.right(n),
                    ShiftStyle::ASR => v.signed(width).right_signed(n).low(width),
                    ShiftStyle::ROR => v.right(n).or(v.left(width - n)).low(width),
                    ShiftStyle::UXTB => v.low(8).left(n),
                    ShiftStyle::UXTH => v.low(16).left(n),
                    ShiftStyle::UXTW => v.low(32).left(n),
                    ShiftStyle::UXTX | ShiftStyle::SXTX => v.left(n),
                    ShiftStyle::SXTB => v.signed(8).left(n),
                    ShiftStyle::SXTH => v.signed(16).left(n),
                    ShiftStyle::SXTW => v.signed(32).left(n),
                }
            }
            SIMDRegister(_, n) => self.v[usize::from(n)][0].low(wide(o)),
            _ => ANY,
        }
    }

    // Sets a register to a value of the operand's width.
    fn set(&mut self, o: &Operand, v: Bits) {
        use Operand::*;
        match *o {
            Register(_, 31) => {}
            Register(_, n) | RegisterOrSP(_, n) => self.x[usize::from(n)] = v.low(wide(o)),
            SIMDRegister(_, n) => self.v[usize::from(n)] = [v.low(wide(o)), Bits::of(0)],
            _ => {}
        }
    }

    // the registers a mask names, all set to one value
    fn fill(&mut self, m: u128, v: Bits) {
        let vectors = self.v.iter_mut().flat_map(|v| v.iter_mut());
        let bits = (0..32).chain((0..32).flat_map(|n| [32 + n, 64 + n]));
        for (_, x) in bits
            .zip(self.x.iter_mut().chain(vectors))
            .filter(|(n, _)| m >> n & 1 != 0)
        {
            *x = v;
        }
        let kept = |c: &(u16, u16)| m >> c.0 & 1 == 0 && m >> c.1 & 1 == 0;
        self.copy = self.copy.filter(kept);
        if m & NZCV != 0 {
            (self.flags, self.from) = (v.low(4), From::Unknown);
        }
    }

    // the registers a mask names as another state has them, or anything else that does not depend on the value
    fn leave(&mut self, m: u128, o: &State) {
        let loose = |v: Bits| Bits {
            loose: v.loose,
            ..ANY
        };
        for n in 0..32 {
            if m >> n & 1 != 0 {
                self.x[n] = loose(o.x[n]);
            }
            for half in 0..2 {
                if m >> (32 + 32 * half + n) & 1 != 0 {
                    self.v[n][half] = loose(o.v[n][half]);
                }
            }
        }
        if m & NZCV != 0 {
            (self.flags, self.from) = (loose(o.flags), From::Unknown);
        }
    }

    // the registers with a loose bit
    pub fn loose(&self) -> u128 {
        let mut m = if self.flags.loose != 0 { NZCV } else { 0 };
        for n in 0..32 {
            m |= u128::from(self.x[n].loose != 0) << n;
            m |= u128::from(self.v[n][0].loose != 0) << (32 + n);
            m |= u128::from(self.v[n][1].loose != 0) << (64 + n);
        }
        m
    }

    // whether only upper halves of the registers m are loose
    pub fn upper(&self, m: u128) -> bool {
        let halves = (0..32).filter(|n| m >> n & 1 != 0);
        self.loose() & m >> 32 << 32 == 0
            && halves.map(|n| self.x[n].loose as u32).all(|low| low == 0)
    }

    fn hidden(&self) -> impl Iterator<Item = i32> {
        let loose = self.memory.iter().filter(|b| b.1.bits.loose != 0);
        loose.filter(|b| !b.1.save).map(|b| *b.0)
    }

    fn clean(&self) -> bool {
        self.loose() == 0 && self.memory.values().all(|b| b.bits.loose == 0)
    }

    // whether only the slots of saved registers hold the value
    fn rests(&self) -> bool {
        self.loose() == 0 && self.hidden().next().is_none()
    }

    // What else is known then makes no difference until it is brought back.
    fn rest(&mut self) {
        self.fill(!0, ANY);
        self.forget();
    }

    fn known(&self) -> Known {
        let number = |x: Bits| x.known(32).filter(|&v| v < 8).map_or(0, |v| v as u8 + 1);
        Known {
            rests: self.rests(),
            numbers: self.x.map(number),
        }
    }

    // Whether an instruction reads a loose bit.
    fn reads(&self, i: &Instruction, f: &Facts) -> bool {
        let loose = self.loose() & f.reads;
        if loose & !0xffff_ffff != 0 {
            // a scalar's upper bits are not read
            let scalar = |n: u32| {
                let mut read = i.operands.iter().filter(|o| arm::reads(o) >> n & 1 != 0);
                read.all(|o| matches!(o, Operand::SIMDRegister(..)) && self.read(o).loose == 0)
            };
            let vector = (32..64).filter(|n| loose >> n & 1 != 0).any(|n| !scalar(n));
            if vector || loose >> 64 != 0 {
                return true;
            }
        }
        let general = (0..31).filter(|n| loose >> n & 1 != 0);
        let mut general = general.map(|n| {
            let named = i.operands.iter().filter(|o| arm::reads(o) >> n & 1 != 0);
            let width = named.map(wide).max().unwrap_or(64);
            self.x[n as usize].low(width).loose
        });
        general.any(|m| m != 0)
    }

    // A pointer goes where it is not followed. If it is one to the stack, what is known there may change.
    fn lead(&mut self, place: i32) {
        if place != NONE {
            self.open = true;
            self.forget();
        }
    }

    // Keeps of the stack only what is loose.
    fn forget(&mut self) {
        self.memory.retain(|_, b| {
            (b.bits.zero, b.bits.one) = (0, 0);
            b.bits.loose != 0
        });
    }

    fn load(&self, at: i32, size: i32) -> [Bits; 2] {
        let mut v = [Bits::of(0); 2];
        for k in 0..size {
            let b = self.memory.get(&(at + k)).map_or(ANY, |b| b.bits);
            let half = &mut v[(k / 8) as usize & 1];
            let (n, m) = (8 * (k as u32 % 8), 0xff);
            half.loose |= (b.loose & m) << n;
            half.zero = half.zero & !(m << n) | (b.zero & m) << n;
            half.one |= (b.one & m) << n;
        }
        v
    }

    fn store(&mut self, at: i32, size: i32, v: [Bits; 2], save: bool) {
        for k in 0..size {
            let mut bits = v[(k / 8) as usize & 1].right(8 * (k as u32 % 8)).low(8);
            if self.open {
                (bits.zero, bits.one) = (0, 0);
            }
            if bits.loose | (bits.zero | bits.one) & 0xff == 0 {
                self.memory.remove(&(at + k));
            } else {
                let fresh = true;
                self.memory.insert(at + k, Byte { bits, save, fresh });
            }
        }
    }

    // Keeps what holds in both; whether that is less than before.
    fn meet(&mut self, o: &State) -> bool {
        let before = self.clone();
        for n in 0..32 {
            self.x[n] = self.x[n].join(o.x[n]);
            for half in 0..2 {
                self.v[n][half] = self.v[n][half].join(o.v[n][half]);
            }
        }
        self.flags = self.flags.join(o.flags);
        if self.from != o.from {
            self.from = From::Unknown;
        }
        self.copy = self.copy.filter(|_| self.copy == o.copy);
        for (a, b) in self.frame.places.into_iter().zip(o.frame.places) {
            if a != b {
                self.lead(a);
                self.lead(b);
            }
        }
        self.frame.meet(&o.frame);
        let places: BTreeSet<i32> = self.memory.keys().chain(o.memory.keys()).copied().collect();
        for at in places {
            let byte = |s: &State| s.memory.get(&at).copied();
            let (a, b) = (byte(self), byte(o));
            let bits = a.map_or(ANY, |b| b.bits).join(b.map_or(ANY, |b| b.bits));
            let plain = |b: Option<Byte>| b.is_some_and(|b| b.bits.loose != 0 && !b.save);
            let save = !plain(a) && !plain(b);
            if bits == ANY {
                self.memory.remove(&at);
            } else {
                let fresh = a.is_some_and(|b| b.fresh) || b.is_some_and(|b| b.fresh);
                self.memory.insert(at, Byte { bits, save, fresh });
            }
        }
        self.open |= o.open;
        if self.open {
            self.forget();
        }
        self.fresh |= o.fresh;
        *self != before
    }

    // What is known on the side of a branch where the condition holds or fails.
    fn assume(&mut self, condition: u8, is: bool) {
        let (mut all, mut any) = (15, 0);
        for v in possible(self.flags).filter(|&v| holds(condition, v) == is) {
            (all, any) = (all & v, any | v);
        }
        self.flags.one |= all;
        self.flags.zero |= !any & 15;
        self.flags.loose &= !(all | !any);
        let equal = condition == 0 && is || condition == 1 && !is;
        let differ = condition == 1 && is || condition == 0 && !is;
        match self.from {
            From::Compared(n, width, v) if equal => self.learn(n, !v & ones(width), v),
            From::Compared(n, width, 0) if differ => self.some(n, ones(width)),
            From::Masked(n, m) if equal => self.learn(n, m, 0),
            From::Masked(n, m) if differ => self.some(n, m),
            _ => {}
        }
    }

    // one of the bits m of a register is 1
    fn some(&mut self, n: u16, m: u64) {
        let left = m & !self.x[usize::from(n)].zero;
        if left.count_ones() == 1 {
            self.learn(n, 0, left);
        }
    }

    // Bits of a register, and of its copy, are found to be 0 and 1.
    fn learn(&mut self, n: u16, zero: u64, one: u64) {
        let copy = self.copy.filter(|c| c.0 == n || c.1 == n);
        for n in copy.map_or([n, n], |c| [c.0, c.1]) {
            let x = &mut self.x[usize::from(n)];
            (x.zero, x.one) = (x.zero | zero, x.one | one);
        }
    }
}

// The general and scalar results that are followed bit by bit, none for an instruction that is not.
fn result(s: &State, i: &Instruction) -> Option<Bits> {
    use Opcode::*;
    let o = &i.operands;
    let vector = |o: &Operand| arm::reads(o) >> 32 != 0;
    let scalar = |o: &Operand| matches!(o, Operand::SIMDRegister(..));
    if o.iter().any(|o| vector(o) && !scalar(o)) {
        return None;
    }
    let width = wide(&o[0]);
    let (a, b) = (s.read(&o[1]), s.read(&o[2]));
    let number = |o: &Operand| match *o {
        Operand::Immediate(v) => Some(v),
        _ => None,
    };
    Some(match i.opcode {
        MOVZ => a,
        MOVN => a.not(),
        MOVK => {
            let Operand::ImmShift(_, n) = o[1] else {
                return None;
            };
            let hole = Bits::of(!(0xffff << n));
            s.read(&o[0]).and(hole).or(a)
        }
        AND | ANDS => a.and(b),
        BIC | BICS => a.and(b.not()),
        ORR => a.or(b),
        ORN => a.or(b.not()),
        EOR => a.xor(b),
        EON => a.xor(b.not()),
        ADD | ADDS => a.sum(b, false),
        SUB | SUBS => a.sum(b, true),
        UBFM | SBFM | BFM => {
            let (r, top) = (number(&o[2])?, number(&o[3])?);
            let (n, at) = match top >= r {
                true => (top - r + 1, 0),
                false => (top + 1, width - r),
            };
            let field = a.low(width).right(if top >= r { r } else { 0 });
            match i.opcode {
                UBFM => field.low(n).left(at),
                SBFM => field.signed(n).left(at),
                _ => {
                    let m = Bits::of(ones(n) << at);
                    let old = s.read(&o[0]).and(m.not());
                    old.or(field.low(n).left(at))
                }
            }
        }
        LSLV | LSRV | ASRV => {
            let n = b.known(if width == 32 { 5 } else { 6 })? as u32;
            match i.opcode {
                LSLV => a.left(n),
                LSRV => a.low(width).right(n),
                _ => a.low(width).signed(width).right_signed(n),
            }
        }
        CSEL | CSINC | CSINV | CSNEG | FCSEL => {
            let Operand::ConditionCode(c) = o[3] else {
                return None;
            };
            let other = || match i.opcode {
                CSINC => b.sum(Bits::of(1), false),
                CSINV => b.not(),
                CSNEG => Bits::of(0).sum(b, true),
                _ => b,
            };
            match test(s.flags, c) {
                Test::Known(true) => a,
                Test::Known(false) => other(),
                Test::Either => a.join(other()),
                Test::Loose => LOOSE,
            }
        }
        FMOV if !matches!(o[1], Operand::ImmediateDouble(_)) => a,
        _ => return None,
    })
}

impl<B: Binary> Code<'_, B> {
    // Runs an instruction that goes on to the next.
    fn step(
        &self,
        s: &mut State,
        i: &Instruction,
        f: &Facts,
        first: Option<&Search>,
    ) -> Result<(), &'static str> {
        use Opcode::*;
        let o = &i.operands;
        let places = s.frame.places;
        let stores = arm::stores(i);
        let mut parts = Vec::new();
        s.frame.step(i, f.writes, stores, |_, at, size, right| {
            if let Some(search) = first.filter(|_| right && !stores) {
                search.restored.borrow_mut().insert(at);
            }
            parts.push((at, size, right && first.is_some()));
        });
        let from = std::mem::replace(&mut s.from, From::Unknown);
        s.fresh |= f.writes;
        let name = format!("{:?}", i.opcode);
        if let Some(k) = o.iter().position(is_memory) {
            if matches!(i.opcode, PRFM | PRFUM) {
                s.from = from;
                return Ok(());
            }
            let (base, index) = arm::address(i);
            if s.loose() & u128::from(base | index) != 0 {
                return Err("in an address");
            }
            let plain = ["LDR", "LDUR", "LDP", "LDNP", "STR", "STUR", "STP", "STNP"];
            let plain = plain.iter().any(|p| name.starts_with(p));
            for n in (0..31).filter(|n| f.reads >> n & 1 != 0) {
                // the address itself is followed where its place is known
                if base >> n & 1 == 0 || parts.is_empty() {
                    s.lead(places[n]);
                }
            }
            if parts.is_empty() && base >> 31 & 1 != 0 {
                s.lead(places[31]);
            }
            let held = parts.iter().any(|&(at, size, _)| {
                let mut bytes = s.memory.range(at..at + size);
                bytes.any(|b| b.1.bits.loose != 0)
            });
            // what a register has of the bytes
            let width = match name.as_bytes()[name.len() - 1] {
                b'B' => 8,
                b'H' => 16,
                _ => 64,
            };
            // of several registers or lanes, all or nothing is loose
            let several = ["LD1", "LD2", "LD3", "LD4", "ST1", "ST2", "ST3", "ST4"];
            if several.iter().any(|p| name.starts_with(p)) {
                let loose = s.reads(i, f) || !stores && held;
                if stores && loose && parts.is_empty() {
                    return Err("stored to memory");
                }
                if stores {
                    let v = if loose { LOOSE } else { ANY };
                    for (at, size, _) in parts {
                        for at in at..at + size {
                            s.store(at, 1, [v; 2], false);
                        }
                    }
                }
                s.fill(f.writes, if loose && !stores { LOOSE } else { ANY });
            } else if !plain {
                if held || s.reads(i, f) {
                    return Err("in an access that is not followed");
                }
                for (at, size, _) in parts {
                    s.store(at, size, [ANY; 2], false);
                }
                s.fill(f.writes, ANY);
            } else if stores {
                let value = |o: &Operand| match *o {
                    Operand::SIMDRegister(Size::Q, n) => s.v[usize::from(n)],
                    _ => [s.read(o), Bits::of(0)],
                };
                let values: Vec<[Bits; 2]> = o[..k].iter().map(value).collect();
                let loose = |v: &[Bits; 2]| v[0].low(width).loose | v[1].loose != 0;
                if parts.is_empty() && values.iter().any(loose) {
                    return Err("stored to memory");
                }
                for (v, (at, size, right)) in values.into_iter().zip(parts) {
                    s.store(at, size, v, right);
                }
                s.fill(f.writes, ANY);
            } else {
                let mut loaded = Vec::new();
                for (r, (at, size, _)) in o[..k].iter().zip(parts) {
                    let mut v = s.load(at, size);
                    if name.starts_with("LDRS") || name.starts_with("LDURS") || i.opcode == LDPSW {
                        v[0] = v[0].signed(8 * size as u32);
                    }
                    loaded.push((*r, v));
                }
                s.fill(f.writes, ANY);
                if loaded.is_empty() && !name.contains("RS") {
                    loaded.extend(o[..k].iter().map(|r| (*r, [ANY.low(width), Bits::of(0)])));
                    loaded.retain(|r| matches!(r.0, Operand::Register(..)));
                }
                for (r, v) in loaded {
                    s.set(&r, v[0]);
                    if let Operand::SIMDRegister(Size::Q, n) = r {
                        s.v[usize::from(n)] = v;
                    }
                }
            }
            if let From::Compared(n, ..) | From::Masked(n, _) = from
                && f.writes >> n & 1 == 0
            {
                s.from = from;
            }
            return self.kept(s, first);
        }
        if stores || matches!(i.opcode, SVC | MRS) {
            if s.reads(i, f) {
                return Err("in a system instruction");
            }
            for n in (0..32).filter(|n| f.reads >> n & 1 != 0) {
                s.lead(places[n]);
            }
            s.fill(f.writes, ANY);
            return Ok(());
        }
        // a pointer's copy and an offset from it are followed, and comparing it tells nothing of what lies there
        let copy = match (i.opcode, o[0], o[1], o[2]) {
            (
                ORR,
                Operand::Register(SizeCode::X, d),
                Operand::Register(_, 31),
                Operand::RegShift(ShiftStyle::LSL, 0, SizeCode::X, n),
            ) if d != 31 => Some((d, n)),
            _ => None,
        };
        if let Some((d, n)) = copy {
            s.frame.places[usize::from(d)] = places[usize::from(n)];
        } else if o[0] != Operand::Register(SizeCode::X, 31) {
            let offset = |n: usize| {
                matches!(i.opcode, ADD | SUB)
                    && matches!(o[2], Operand::Immediate(_) | Operand::ImmShift(..))
                    && matches!(o[1], Operand::RegisterOrSP(SizeCode::X, m) if usize::from(m) == n)
            };
            for n in (0..32).filter(|n| f.reads >> n & 1 != 0 && !offset(*n)) {
                s.lead(places[n]);
            }
        }
        let value = result(s, i);
        let flags = match i.opcode {
            SUBS | ADDS | ANDS | BICS => {
                let width = wide(&o[0]);
                Some(compare(i.opcode, s.read(&o[1]), s.read(&o[2]), width))
            }
            CCMP | CCMN => {
                let (Operand::Immediate(n), Operand::ConditionCode(c)) = (o[2], o[3]) else {
                    return Err("in a comparison that is not followed");
                };
                let set = compare(i.opcode, s.read(&o[0]), s.read(&o[1]), wide(&o[0]));
                let other = Bits::of(n.into());
                Some(match test(s.flags, c) {
                    Test::Known(true) => set,
                    Test::Known(false) => other,
                    Test::Either => set.join(other),
                    Test::Loose => LOOSE.low(4),
                })
            }
            _ => None,
        };
        let loose = value.is_none() && s.reads(i, f);
        let written = f.writes & !(if flags.is_some() { NZCV } else { 0 });
        match value {
            Some(v) => {
                s.fill(written, ANY);
                s.set(&o[0], v);
            }
            None => {
                s.fill(written, if loose { LOOSE } else { ANY });
                if let Operand::Register(SizeCode::W, n @ 0..31) = o[0]
                    && f.writes >> n & 1 != 0
                {
                    s.x[usize::from(n)] = s.x[usize::from(n)].low(32);
                }
            }
        }
        s.copy = copy.filter(|&(d, n)| n != 31 && n != d).or(s.copy);
        if let Some(f) = flags {
            s.flags = f;
            s.from = match (i.opcode, o[1], o[2]) {
                (SUBS | ADDS | ANDS | BICS, ..)
                    if o[0] != Operand::Register(SizeCode::X, 31)
                        && o[0] != Operand::Register(SizeCode::W, 31) =>
                {
                    match o[0] {
                        Operand::Register(_, n) | Operand::RegisterOrSP(_, n) if n != 31 => {
                            From::Compared(n, wide(&o[0]), 0)
                        }
                        _ => From::Unknown,
                    }
                }
                (
                    SUBS,
                    Operand::Register(_, n @ 0..31) | Operand::RegisterOrSP(_, n @ 0..31),
                    Operand::Immediate(v),
                ) => From::Compared(n, wide(&o[0]), v.into()),
                (ANDS, Operand::Register(_, n @ 0..31), Operand::Immediate(m)) => {
                    From::Masked(n, m.into())
                }
                (ANDS, Operand::Register(_, n @ 0..31), Operand::Imm64(m)) => From::Masked(n, m),
                _ => From::Unknown,
            };
        } else if f.writes & NZCV == 0 {
            s.from = from;
        }
        if let From::Compared(n, ..) | From::Masked(n, _) = s.from
            && f.writes >> n & 1 != 0
            && f.writes & NZCV == 0
        {
            s.from = From::Unknown;
        }
        self.kept(s, first)
    }

    // Whether what depends on the value lies only where no other pointer leads.
    fn kept(&self, s: &mut State, first: Option<&Search>) -> Result<(), &'static str> {
        let sp = s.frame.places[31];
        if sp == NONE {
            return match s.memory.values().any(|b| b.bits.loose != 0) {
                true => Err("on a stack whose pointer is not followed"),
                false => Ok(()),
            };
        }
        s.memory = s.memory.split_off(&sp);
        if !s.open {
            return Ok(());
        }
        if s.hidden().next().is_some() {
            return Err("on the stack where a pointer may lead");
        }
        if let Some(search) = first {
            let saves = s.memory.iter().filter(|b| b.1.bits.loose != 0);
            search.trusted.borrow_mut().extend(saves.map(|b| b.0));
        }
        Ok(())
    }

    // Runs a call: of a callee whose code is known, only if it gets something that depends on the value.
    fn call(
        &self,
        s: &State,
        to: Option<Callee>,
        depth: usize,
        search: &Search,
    ) -> Result<Called, Why> {
        let (takes, keeps, code) = match &to {
            Some(c) => (c.takes, c.contract.keeps, c.code),
            // behind a pointer an argument is what was set since the last call
            None => (ARGUMENTS & s.fresh, SAVED, None),
        };
        let changed = !(keeps | arm::SP);
        // What a call leaves unset is followed from there, if it is read. Assembly may leave its caller's.
        let compiled = to.as_ref().is_none_or(|c| c.compiled);
        let mut s = s.clone();
        if compiled {
            s.fill(changed & !(PASSED | BANK | takes), ANY);
        }
        let (sp, loose) = (s.frame.places[31], s.loose());
        // where results go it may leave its caller's too
        let results = if compiled { RESULTS & !SAVED } else { !0 };
        let given = loose & (takes | changed & results);
        // It can reach the whole stack through a pointer it takes, but for x29, which it only saves, or else its arguments.
        let reaches = |n: &usize| takes >> n & 1 != 0 && s.frame.places[*n] != NONE;
        let reaches = (0..29).any(|n| reaches(&n));
        let stack = match &to {
            Some(c) if code.is_some() || c.takes & ARGUMENTS != ARGUMENTS => c.stack,
            _ => i32::MAX,
        };
        // It has no business with the slots of saved registers, if they are that.
        let saves = s.memory.iter().filter(|b| reaches && b.1.save);
        let mut trusted = search.trusted.borrow_mut();
        trusted.extend(saves.filter(|b| b.1.bits.loose != 0).map(|b| b.0));
        drop(trusted);
        let argument = |at: i32, b: &Byte| at - sp < stack && (code.is_some() || b.fresh);
        let seen = |at: i32, b: &Byte| reaches || argument(at, b);
        let hidden = s.memory.iter().filter(|b| b.1.bits.loose != 0 && !b.1.save);
        let given_memory: BTreeMap<i32, Byte> = hidden
            .filter(|b| seen(*b.0, b.1))
            .map(|(at, b)| (at - sp, *b))
            .collect();

        // the caller's registers and stack afterwards, but for what the callee does with what it is given
        let mut rest = s.clone();
        (rest.fresh, rest.from) = (RESULTS, From::Unknown);
        rest.memory.values_mut().for_each(|b| b.fresh = false);
        rest.frame.lose(changed);
        rest.fill(changed, ANY);
        rest.leave(loose & changed & !given, &s);
        let gone = |s: &mut State| {
            s.open |= reaches;
            if reaches {
                s.forget();
            }
        };
        let returns = to.as_ref().is_none_or(|c| c.contract.never == 0);
        let unused = || {
            let mut after = rest.clone();
            gone(&mut after);
            after.leave(loose & given, &s);
            let mut pad = after.clone();
            pad.fill(changed, ANY);
            Called {
                after,
                returns,
                pad,
            }
        };
        if given == 0 && given_memory.is_empty() {
            return Ok(unused());
        }
        // what is only left lying in a result needs no following
        let left = given & takes == 0 && given_memory.is_empty();
        let Some(a) = code else {
            return match left {
                true => Ok(unused()),
                false => Err((0, "given to code that is not followed")),
            };
        };
        if sp == NONE {
            return Err((0, "on a stack whose pointer is not followed"));
        }
        if depth == DEPTH {
            return Err((0, "too many calls deep"));
        }
        let mut inner = State {
            flags: ANY,
            from: From::Unknown,
            copy: None,
            frame: frame::ENTRY,
            open: s.open,
            fresh: !0,
            memory: given_memory.clone(),
            ..s.clone()
        };
        inner.fill(!(takes | given), ANY);
        for n in (0..29).filter(|n| takes >> n & 1 != 0) {
            if s.frame.places[n] != NONE {
                inner.frame.places[n] = s.frame.places[n] - sp;
            }
        }
        let ends = match self.run(a, inner, depth + 1, search) {
            Err(_) if left => return Ok(unused()),
            ends => ends?,
        };

        // it may have changed what is known there
        rest.forget();
        let mut pad = rest.clone();
        for at in given_memory.keys() {
            rest.memory.remove(&(at + sp));
        }
        let with = |rest: &State, end: &State| {
            let mut s = rest.clone();
            for (at, b) in end.memory.range(0..) {
                s.memory.insert(at + sp, Byte { fresh: false, ..*b });
            }
            s.open |= end.open;
            if s.open {
                s.forget();
            }
            s
        };
        let mut after = ends.back.as_ref().map(|end| {
            let mut after = with(&rest, end);
            for n in (0..31).filter(|n| changed >> n & 1 != 0) {
                after.x[n] = end.x[n];
                if end.frame.places[n] != NONE {
                    after.frame.places[n] = end.frame.places[n] + sp;
                }
            }
            for (n, half) in (0..32).flat_map(|n| [(n, 0), (n, 1)]) {
                if changed >> (32 + 32 * half + n) & 1 != 0 {
                    after.v[n][half] = end.v[n][half];
                }
            }
            after.leave(loose & changed & !given, &s);
            if compiled {
                after.fill(changed & !(PASSED | BANK), ANY);
            }
            after
        });
        // an exception may leave the callee before it touches anything
        if let Some(end) = &ends.thrown {
            pad.meet(&with(&rest, end));
        }
        pad.fill(changed, ANY);
        // where nothing depends on it any more the callee was not followed on
        gone(&mut rest);
        if ends.clean {
            gone(&mut pad);
        }
        match &mut after {
            Some(s) if ends.clean => {
                s.meet(&rest);
            }
            _ => {}
        }
        Ok(Called {
            returns: returns && (after.is_some() || ends.clean),
            after: after.unwrap_or(rest),
            pad,
        })
    }

    // A call through a register.
    fn pointer(&self, s: &State, depth: usize, search: &Search) -> Result<Called, Why> {
        let what = match s.upper(ARGUMENTS & s.fresh) {
            true => "given to a function behind a pointer, bits 32 to 63 of an argument",
            false => "given to a function behind a pointer",
        };
        self.call(s, None, depth, search).map_err(|_| (0, what))
    }

    // Follows the code from an address to where its function ends.
    fn run(&self, first: u64, s: State, depth: usize, search: &Search) -> Result<Ends, Why> {
        // apart by what is known to be true or false, as the way with the value often differs from others by that
        let mut states: BTreeMap<(u64, Known), Box<State>> = BTreeMap::new();
        let mut due = BTreeSet::from([(first, s.known())]);
        states.insert((first, s.known()), Box::new(s));
        let mut ends = Ends::default();
        // whose saved registers count: those of the function that has the place
        let first_search = (depth == 0).then_some(search);
        while let Some((a, known)) = due.pop_first() {
            let left = search.left.get().checked_sub(1);
            search.left.set(left.ok_or((a, "too much code"))?);
            let mut s = State::clone(&states[&(a, known)]);
            let Some(i) = self.bin.word(a).and_then(arm::decode) else {
                continue;
            };
            let f = arm::facts(a, &i);
            let mut to: Vec<(u64, State)> = Vec::new();
            let mut leaves = None;
            let why = |what| (a, what);
            // a jump to another function: one of the runtime's, or code that goes on in this frame
            let jump = |t: u64, mut s: State| -> Result<Jump, Why> {
                if !(self.begins)(t) {
                    return Ok((Some((t, s)), None));
                }
                let callee = (self.callee)(a);
                if callee.as_ref().is_some_and(|c| c.code.is_none()) {
                    let r = self.call(&s, callee, depth, search).map_err(|e| (a, e.1))?;
                    return Ok((None, r.returns.then_some(r.after)));
                }
                if s.frame.places[31] == 0 {
                    // what it has from its own caller is that caller's business, what it made itself is not
                    let read = callee.map_or(0, |c| c.contract.inn);
                    s.fill(BANK & !read & s.frame.held, ANY);
                }
                Ok((Some((t, s)), None))
            };
            match f.flow {
                Flow::Next => {
                    // a choice is two ways, on which the rest of what is known differs too
                    let ways = match (i.opcode, i.operands[3]) {
                        (
                            Opcode::CSEL | Opcode::CSINC | Opcode::CSINV | Opcode::CSNEG,
                            Operand::ConditionCode(c),
                        ) if matches!(test(s.flags, c), Test::Either) => [true, false].map(|is| {
                            let mut s = s.clone();
                            s.assume(c, is);
                            Some(s)
                        }),
                        _ => [Some(s), None],
                    };
                    for mut s in ways.into_iter().flatten() {
                        self.step(&mut s, &i, &f, first_search).map_err(why)?;
                        to.push((a + 4, s));
                    }
                }
                Flow::Jump(t) => {
                    let (on, end) = jump(t, s)?;
                    to.extend(on);
                    leaves = end;
                }
                Flow::Branch(t) => {
                    let mut ways = [Some(s.clone()), Some(s.clone())];
                    match (i.opcode, i.operands[0], i.operands[1]) {
                        (Opcode::Bcc(c), ..) => match test(s.flags, c) {
                            Test::Loose => return Err((a, "in a branch")),
                            Test::Known(is) => ways[usize::from(is)] = None,
                            Test::Either => {
                                for (way, is) in ways.iter_mut().flatten().zip([true, false]) {
                                    way.assume(c, is);
                                }
                            }
                        },
                        (op @ (Opcode::CBZ | Opcode::CBNZ), r @ Operand::Register(_, n), _) => {
                            let v = s.read(&r);
                            let m = ones(wide(&r));
                            if v.one != 0 {
                                ways[usize::from(op == Opcode::CBZ) ^ 1] = None;
                            } else if v.known(64) == Some(0) {
                                ways[usize::from(op == Opcode::CBNZ) ^ 1] = None;
                            } else if v.loose != 0 {
                                return Err((a, "in a branch"));
                            } else {
                                let (zero, other) = match op {
                                    Opcode::CBZ => (0, 1),
                                    _ => (1, 0),
                                };
                                if let Some(w) = &mut ways[zero] {
                                    w.learn(n, m, 0);
                                }
                                if let Some(w) = &mut ways[other] {
                                    w.some(n, m);
                                }
                            }
                        }
                        (
                            op @ (Opcode::TBZ | Opcode::TBNZ),
                            r @ Operand::Register(_, n),
                            Operand::Imm16(k),
                        ) => {
                            let (v, bit) = (s.read(&r), 1u64 << k);
                            let taken = |is: bool| usize::from(is != (op == Opcode::TBNZ));
                            if v.loose & bit != 0 {
                                return Err((a, "in a branch"));
                            } else if (v.zero | v.one) & bit != 0 {
                                ways[taken(v.one & bit != 0) ^ 1] = None;
                            } else {
                                if let Some(w) = &mut ways[taken(true)] {
                                    w.learn(n, 0, bit);
                                }
                                if let Some(w) = &mut ways[taken(false)] {
                                    w.learn(n, bit, 0);
                                }
                            }
                        }
                        _ => {
                            if s.reads(&i, &f) {
                                return Err((a, "in a branch"));
                            }
                        }
                    }
                    let [there, on] = ways;
                    if let Some(s) = there {
                        let (on, end) = jump(t, s)?;
                        to.extend(on);
                        leaves = end;
                    }
                    to.extend(on.map(|s| (a + 4, s)));
                }
                Flow::Call(t) => {
                    if t.is_some_and(|t| self.bin.setjmp(t)) {
                        return Err((a, "in the registers setjmp keeps"));
                    }
                    if t.is_none() && s.reads(&i, &f) {
                        return Err((a, "in an address"));
                    }
                    let callee = t.and_then(|_| (self.callee)(a));
                    let throws = callee.as_ref().is_none_or(|c| c.throws);
                    let r = match t {
                        None => self.pointer(&s, depth, search),
                        // of code that is not known, which may take what was set long before
                        Some(_) if callee.is_none() => {
                            s.fresh = !0;
                            self.call(&s, None, depth, search)
                        }
                        Some(_) => self.call(&s, callee, depth, search),
                    };
                    let mut r = r.map_err(|e| if e.0 == 0 { (a, e.1) } else { e })?;
                    if throws {
                        match self.bin.pad(a) {
                            Some(pad) => to.push((pad, r.pad)),
                            None => match &mut ends.thrown {
                                Some(old) => {
                                    old.meet(&r.pad);
                                }
                                none => *none = Some(r.pad),
                            },
                        }
                    }
                    if r.returns {
                        self.kept(&mut r.after, first_search).map_err(why)?;
                        to.push((a + 4, r.after));
                    }
                }
                Flow::Ret => leaves = Some(s),
                Flow::Indirect => {
                    if s.reads(&i, &f) {
                        return Err((a, "in an address"));
                    }
                    match self.tables.get(&a) {
                        Some(table) => to.extend(table.iter().map(|&t| (t, s.clone()))),
                        None => {
                            let r = self.pointer(&s, depth, search).map_err(|e| (a, e.1))?;
                            leaves = Some(r.after);
                        }
                    }
                }
                Flow::Stop => {}
            }
            for (t, mut s) in to {
                if s.clean() {
                    ends.clean = true;
                    continue;
                }
                if s.rests() {
                    s.rest();
                }
                let mut to = (t, s.known());
                if !states.contains_key(&to) {
                    // too many: with one that is there
                    let there = (t, Known::default())..(t + 1, Known::default());
                    let mut there = states.range(there).map(|s| s.0.1);
                    if let Some(known) = there.nth(WAYS) {
                        to.1 = known;
                    }
                }
                let more = match states.get_mut(&to) {
                    Some(old) => old.meet(&s),
                    None => {
                        states.insert(to, Box::new(s));
                        true
                    }
                };
                if more {
                    due.insert(to);
                }
            }
            if let Some(s) = leaves {
                if s.clean() {
                    ends.clean = true;
                } else if let Some(old) = &mut ends.back {
                    old.meet(&s);
                } else {
                    ends.back = Some(s);
                }
            }
        }
        Ok(ends)
    }

    // Follows what registers hold from an address to where its function returns. What holds there, if something in a
    // register still depends on it.
    pub fn follow(&self, first: u64, s: State) -> Result<Option<State>, Why> {
        let search = Search {
            left: Cell::new(STEPS),
            trusted: RefCell::default(),
            restored: RefCell::default(),
        };
        let ends = self.run(first, s, 0, &search)?;
        let restored = search.restored.borrow();
        if (search.trusted.borrow().iter()).any(|at| restored.range(at - 7..=*at).next().is_none())
        {
            return Err((first, "saved where nothing restores it"));
        }
        let above = |s: &State| s.memory.range(0..).any(|b| b.1.bits.loose != 0);
        let out = [&ends.back, &ends.thrown].into_iter().flatten().any(above);
        if out {
            return Err((first, "in the caller's frame"));
        }
        Ok(ends.back)
    }
}
