// Whether a switch over the index of a jump table goes where the jump does: what the code before it makes of the registers,
// and the entries in the executable, say where the jump leads for each index there can be.
use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use yaxpeax_arm::armv8::a64::{Instruction, Opcode, Operand, ShiftStyle, SizeCode};

use crate::{
    arm::{self, Flow, NZCV},
    proof::rows::{self, BANK, FRAME, Row},
    text::Binary,
};

// The switch that begins at a row: the register it is over, and by index the number of the way it takes.
pub struct Switch {
    pub row: usize,
    pub index: u16,
    pub cases: Vec<(u64, usize)>,
}

// An entry loaded from the table at `base`. The register `index` still has the number it was loaded with, at most `last`.
#[derive(Clone, Copy, PartialEq)]
struct Entry {
    base: u64,
    index: u16,
    last: u32,
    size: u64,
    signed: Option<SizeCode>,
}

#[derive(Clone, Copy, PartialEq)]
enum Value {
    // the low half is at most this, or exactly; whether the high half is 0
    Number(u32, bool, bool),
    Entry(Entry),
    // a constant plus the extended and shifted entry
    Target(u64, Entry, ShiftStyle, u8),
}

use Value::{Number, Target};

const ANY: Value = Number(u32::MAX, false, false);

// Values with the same mark have the same low half: the row that gave it, and the bits taken of what had it there
type Mark = Option<(usize, u64)>;

// The most that numbers with a mark can be, also when no register holds them any more
type Known = BTreeMap<(usize, u64), u32>;

#[derive(Clone, PartialEq)]
struct State {
    x: [(Value, Mark); 31],
    // by x29 or sp and an offset, what a store has put there since when nothing else has stored
    slots: Vec<((u16, i32), (Value, Mark))>,
    // what was just compared with a number, and the register that was in all its 64 bits
    compared: Option<((usize, u64), Option<u16>, u32)>,
    known: Known,
}

fn exact(v: u64) -> Value {
    u32::try_from(v).map_or(ANY, |v| Number(v, true, true))
}

fn join(a: Value, b: Value) -> Value {
    match (a, b) {
        _ if a == b => a,
        (Number(m, _, c), Number(n, _, d)) => Number(m.max(n), false, c && d),
        _ => ANY,
    }
}

fn signed(v: u64, bytes: u64) -> u64 {
    let up = 64 - 8 * bytes as u32;
    ((v << up) as i64 >> up) as u64
}

impl Entry {
    fn at(&self, bin: &impl Binary, k: u64) -> Option<u64> {
        let bytes = bin.constant(self.base + k * self.size, self.size)?;
        let v = bytes.iter().rev().fold(0, |v, &b| v << 8 | u64::from(b));
        Some(match self.signed {
            Some(SizeCode::W) => signed(v, self.size) & 0xffff_ffff,
            Some(SizeCode::X) => signed(v, self.size),
            None => v,
        })
    }
}

fn target(
    bin: &impl Binary,
    k: u64,
    base: u64,
    e: &Entry,
    style: ShiftStyle,
    n: u8,
) -> Option<u64> {
    let v = e.at(bin, k)?;
    let v = match style {
        ShiftStyle::LSL => v,
        ShiftStyle::UXTB => v & 0xff,
        ShiftStyle::UXTH => v & 0xffff,
        ShiftStyle::UXTW => v & 0xffff_ffff,
        ShiftStyle::SXTB => signed(v, 1),
        ShiftStyle::SXTH => signed(v, 2),
        ShiftStyle::SXTW => signed(v, 4),
        _ => return None,
    };
    Some(base.wrapping_add(v << n))
}

impl State {
    fn read(&self, o: &Operand) -> Value {
        match *o {
            Operand::Register(_, 31) => exact(0),
            Operand::Register(size, n) | Operand::RegisterOrSP(size, n @ 0..31) => {
                match (size, self.x[usize::from(n)].0) {
                    (SizeCode::X, v) => v,
                    (SizeCode::W, Number(most, is, _)) => Number(most, is, true),
                    _ => Number(u32::MAX, false, true),
                }
            }
            Operand::Immediate(v) => exact(v.into()),
            Operand::Imm16(v) => exact(v.into()),
            Operand::Imm64(v) => exact(v),
            Operand::ImmShift(v, n) => exact(u64::from(v) << n),
            _ => ANY,
        }
    }

    // What an instruction puts into its first operand
    fn result(&self, a: u64, i: &Instruction) -> Value {
        use Opcode::*;
        use Operand::*;
        let o = &i.operands;
        let any = Number(
            u32::MAX,
            false,
            matches!(
                o[0],
                Register(SizeCode::W, _) | RegisterOrSP(SizeCode::W, _)
            ),
        );
        match (i.opcode, o[1], o[2]) {
            (ADRP, PCOffset(off), _) => exact((a & !0xfff).wrapping_add_signed(off)),
            (ADR, PCOffset(off), _) => exact(a.wrapping_add_signed(off)),
            (MOVZ, v, _) => self.read(&v),
            (ORR, Register(_, 31), RegShift(ShiftStyle::LSL, 0, size, m)) => {
                self.read(&Register(size, m))
            }
            (ADD, RegisterOrSP(SizeCode::X, _), Immediate(_) | ImmShift(..)) => {
                match (self.read(&o[1]), self.read(&o[2])) {
                    (Number(b, true, true), Number(v, ..)) => exact(u64::from(b) + u64::from(v)),
                    _ => any,
                }
            }
            (ADD, Register(..) | RegisterOrSP(..), RegShift(style, n, _, m @ 0..31)) => {
                match (any, self.read(&o[1]), self.x[usize::from(m)].0) {
                    (Number(.., false), Number(b, true, true), Value::Entry(e)) => {
                        Target(b.into(), e, style, n)
                    }
                    _ => any,
                }
            }
            (AND, _, Immediate(_) | Imm64(_)) => match self.read(&o[2]) {
                Number(v, true, true) => Number(v, false, true),
                _ => any,
            },
            (ORR, Register(..), Register(..) | RegShift(ShiftStyle::LSL, 0, ..)) => {
                let second = match o[2] {
                    RegShift(_, _, size, m) => Register(size, m),
                    o => o,
                };
                match (self.read(&o[1]), self.read(&second)) {
                    (Number(m, _, c), Number(n, _, d)) => {
                        Number(u32::MAX >> (m | n).leading_zeros().min(31), false, c && d)
                    }
                    _ => any,
                }
            }
            (UBFM, _, Immediate(from)) => match (self.read(&o[1]), o[3]) {
                (Number(most, ..), Immediate(top)) if top >= from && top - from < 32 => {
                    let field = u32::MAX >> (31 - (top - from));
                    Number(if from == 0 { most.min(field) } else { field }, false, true)
                }
                _ => any,
            },
            (CSEL, a, b) => join(self.read(&a), self.read(&b)),
            (CSINC, a, b) => match self.read(&b) {
                Number(v, is, clean) if v < u32::MAX => {
                    join(self.read(&a), Number(v + 1, is, clean))
                }
                _ => any,
            },
            (_, RegRegOffset(b, m @ 0..31, size, style, n), _) => {
                let (bytes, sign) = match (i.opcode, o[0]) {
                    (LDRB, _) => (1, None),
                    (LDRH, _) => (2, None),
                    (LDR, Register(SizeCode::W, _)) => (4, None),
                    (LDR, Register(SizeCode::X, _)) => (8, None),
                    (LDRSB, Register(size, _)) => (1, Some(size)),
                    (LDRSH, Register(size, _)) => (2, Some(size)),
                    (LDRSW, _) => (4, Some(SizeCode::X)),
                    _ => return any,
                };
                let most = match (self.x[usize::from(m)].0, size, style) {
                    (Number(most, _, true), SizeCode::X, ShiftStyle::LSL) => most,
                    (Number(most, ..), SizeCode::W, ShiftStyle::LSL | ShiftStyle::UXTW) => most,
                    (Number(most, ..), SizeCode::W, ShiftStyle::SXTW) if most >> 31 == 0 => most,
                    _ => return any,
                };
                match self.read(&RegisterOrSP(SizeCode::X, b)) {
                    Number(base, true, true) if 1 << n == bytes => Value::Entry(Entry {
                        base: base.into(),
                        index: m,
                        last: most,
                        size: bytes,
                        signed: sign,
                    }),
                    _ => any,
                }
            }
            _ => any,
        }
    }

    fn all(&mut self) -> impl Iterator<Item = &mut (Value, Mark)> {
        self.x
            .iter_mut()
            .chain(self.slots.iter_mut().map(|s| &mut s.1))
    }

    fn lose(&mut self, m: u128) {
        let lost = |n: u16| m >> n & 1 != 0;
        self.slots.retain(|s| !lost(s.0.0));
        for (n, x) in self.x.iter_mut().enumerate() {
            if lost(n as u16) {
                *x = (ANY, None);
            }
        }
        for (v, _) in self.all() {
            if matches!(v, Value::Entry(e) | Target(_, e, ..) if lost(e.index)) {
                *v = ANY;
            }
        }
        let whole = |n: Option<u16>| n.filter(|&n| !lost(n));
        let kept = self.compared.filter(|_| m & NZCV == 0);
        self.compared = kept.map(|(mark, n, k)| (mark, whole(n), k));
    }

    // The mark of a register, a new one of row k if it has none
    fn mark(&mut self, k: usize, n: u16) -> Mark {
        if self.x[usize::from(n)].1.is_none() {
            // what an earlier pass marked there is another value
            for (_, mark) in self.all() {
                *mark = mark.filter(|m| m.0 != k);
            }
            self.compared = self.compared.filter(|c| c.0.0 != k);
            self.known.retain(|m, _| m.0 != k);
            self.x[usize::from(n)].1 = Some((k, u64::MAX));
        }
        self.x[usize::from(n)].1
    }

    // Runs row k, the instruction i at a if it is the first of its line.
    fn step(&mut self, r: &Row, k: usize, a: u64, i: Option<&Instruction>) {
        use Opcode::*;
        use Operand::*;
        let written = r.load | r.sets | r.writes;
        // a line may stand for more than one instruction
        let Some(i) = i.filter(|i| arm::facts(a, i).writes | r.writes == r.writes) else {
            // a call, or a block written by hand
            if written != 0 || r.kind == rows::CALL || r.reads == !FRAME {
                self.slots.clear();
            }
            return self.lose(written);
        };
        let o = &i.operands;
        let mut value = (self.result(a, i), None);
        let mut slot = None;
        match (i.opcode, o) {
            (
                ORR,
                [
                    _,
                    Register(_, 31),
                    RegShift(ShiftStyle::LSL, 0, _, n @ 0..31),
                    _,
                ],
            ) => {
                value.1 = self.mark(k, *n);
            }
            (AND, [_, Register(_, n @ 0..31), m, _]) => {
                let mask = match self.read(m) {
                    Number(v, true, true) => Some(u64::from(v)),
                    _ => None,
                };
                let whole = self.mark(k, *n).filter(|m| m.1 == u64::MAX);
                value.1 = whole.zip(mask).map(|(m, mask)| (m.0, mask));
            }
            (LDR | LDUR, [Register(size, _), RegPreIndex(n, off, false), ..]) => {
                let there = self.slots.iter().find(|s| s.0 == (*n, *off));
                if let Some((_, (v, mark))) = there {
                    value = match (size, *v) {
                        (SizeCode::X, v) => (v, *mark),
                        (SizeCode::W, Number(most, is, _)) => (Number(most, is, true), *mark),
                        _ => value,
                    };
                }
            }
            (
                STR | STUR,
                [
                    Register(SizeCode::X, n @ 0..31),
                    RegPreIndex(m @ (29 | 31), off, false),
                    ..,
                ],
            ) => {
                let mark = self.mark(k, *n);
                slot = Some(((*m, *off), (self.x[usize::from(*n)].0, mark)));
            }
            (
                SUBS,
                [
                    _,
                    Register(size, n @ 0..31) | RegisterOrSP(size, n @ 0..31),
                    Immediate(v),
                    _,
                ],
            ) => {
                let mark = self.mark(k, *n);
                let whole = (*size == SizeCode::X && written >> n & 1 == 0).then_some(*n);
                self.lose(written);
                self.compared = mark.map(|m| (m, whole, *v));
                if let Register(_, d @ 0..31) = o[0] {
                    self.x[usize::from(d)] = value;
                }
                return;
            }
            _ => {}
        }
        if let (Some(n), Number(m, ..)) = (value.1.and_then(|m| self.known.get(&m)), &mut value.0) {
            *m = (*m).min(*n);
        }
        if arm::stores(i) || r.kind == rows::CALL {
            self.slots.clear();
        }
        self.lose(written);
        self.slots.extend(slot);
        if let Register(_, n @ 0..31) | RegisterOrSP(_, n @ 0..31) = o[0]
            && (r.sets & r.writes) >> n & 1 != 0
        {
            let own = matches!(value.0, Value::Entry(e) | Target(_, e, ..) if e.index == n);
            self.x[usize::from(n)] = if own { (ANY, None) } else { value };
        }
    }

    // What the way a conditional branch takes says of the value compared before it
    fn assume(&mut self, condition: u8, holds: bool) {
        let Some((mark, whole, k)) = self.compared else {
            return;
        };
        let most = match (condition, holds) {
            (8, false) | (9, true) => k,
            (2, false) | (3, true) if k > 0 => k - 1,
            _ => return,
        };
        if let Some(n) = whole
            && let Number(.., clean) = &mut self.x[usize::from(n)].0
        {
            *clean = true;
        }
        let most = self.known.get(&mark).map_or(most, |&n| most.min(n));
        self.known.insert(mark, most);
        for (v, _) in self.all().filter(|v| v.1 == Some(mark)) {
            if let Number(old, is, _) = v {
                (*is, *old) = (*is && *old <= most, most.min(*old));
            }
        }
    }

    // Keeps what holds in both, and with `grows` nothing of a value that differs; whether that is less than before.
    fn meet(&mut self, o: &State, grows: bool) -> bool {
        let before = self.clone();
        let both = |a: &mut (Value, Mark), b: (Value, Mark)| {
            let value = join(a.0, b.0);
            let value = if grows && value != a.0 { ANY } else { value };
            *a = (value, a.1.filter(|_| a.1 == b.1));
        };
        self.x.iter_mut().zip(o.x).for_each(|(a, b)| both(a, b));
        self.slots.retain_mut(|(at, v)| {
            let there = o.slots.iter().find(|s| s.0 == *at);
            there.map(|s| both(v, s.1)).is_some()
        });
        self.compared = self.compared.filter(|_| self.compared == o.compared);
        self.known.retain(|m, n| {
            let there = o.known.get(m);
            *n = there.map_or(*n, |o| (*n).max(*o));
            there.is_some() && !(grows && before.known[m] != *n)
        });
        *self != before
    }
}

fn states(bin: &impl Binary, rows: &[Row], at: &[u64]) -> Vec<Option<State>> {
    let mut states: Vec<Option<State>> = vec![None; rows.len()];
    let first = State {
        x: [(ANY, None); 31],
        slots: Vec::new(),
        compared: None,
        known: Known::new(),
    };
    let (mut due, mut next, mut seen) = (vec![false; rows.len()], 0, vec![0u8; rows.len()]);
    (states[0], due[0]) = (Some(first), true);
    // the instruction a row leads to
    let leads = |a: u64, mut k: u64| {
        for _ in 0..8 {
            match at.get(k as usize) {
                Some(b) if b & !1 == a => k = rows[k as usize].next,
                b => return b.map(|b| b & !1),
            }
        }
        None
    };
    while let Some(k) = crate::frame::sweep(&mut due, &mut next) {
        let (r, a) = (&rows[k], at[k] & !1);
        let i = bin.word(a).and_then(arm::decode);
        let mut s = states[k].clone().expect("a state");
        s.step(r, k, a, i.as_ref().filter(|_| at[k] == a));
        if r.kind == rows::CALL {
            s.lose(!BANK);
        }
        let ways = match r.kind {
            rows::FLOW | rows::CALL | rows::HANDLER => [r.next, r.other],
            _ => continue,
        };
        for to in ways.into_iter().filter(|&to| (to as usize) < rows.len()) {
            let mut s = s.clone();
            if let Some(i) = &i
                && let (Opcode::Bcc(c), Flow::Branch(t)) = (i.opcode, arm::facts(a, i).flow)
                && let Some(on) = leads(a, to).filter(|_| r.next != r.other && t != a + 4)
                && (on == t || on == a + 4)
            {
                s.assume(c, on == t);
            }
            due[to as usize] |= match &mut states[to as usize] {
                Some(old) => {
                    let n = &mut seen[to as usize];
                    *n = n.saturating_add(1);
                    old.meet(&s, *n > 64)
                }
                none => {
                    *none = Some(s);
                    true
                }
            };
        }
    }
    states
}

// `goes` says whether a way of a switch leads to an address.
pub fn check(
    bin: &impl Binary,
    rows: &[Row],
    at: &[u64],
    switches: &[Switch],
    goes: impl Fn(usize, u64) -> bool,
) -> Result<()> {
    if switches.is_empty() {
        return Ok(());
    }
    let states = states(bin, rows, at);
    for s in switches {
        let a = at[s.row] & !1;
        let jump = bin.word(a).and_then(arm::decode);
        let Some(Operand::Register(_, n @ 0..31)) = jump.map(|i| i.operands[0]) else {
            bail!("at {a:#x} a switch for no jump");
        };
        let state = states[s.row].as_ref();
        let Some(Target(base, entry, style, shift)) = state.map(|s| s.x[usize::from(n)].0) else {
            bail!("at {a:#x} a switch over an index of no known table");
        };
        ensure!(
            entry.index == s.index,
            "at {a:#x} a switch over x{}, the table's index is x{}",
            s.index,
            entry.index
        );
        let mut listed: Vec<u64> = s.cases.iter().map(|c| c.0).collect();
        listed.sort_unstable();
        ensure!(
            listed.iter().copied().eq(0..=u64::from(entry.last)),
            "at {a:#x} a switch over other cases than 0 to {}",
            entry.last
        );
        for &(k, way) in &s.cases {
            let to = target(bin, k, base, &entry, style, shift);
            let to = to.with_context(|| format!("at {a:#x} no entry {k}"))?;
            ensure!(goes(way, to), "at {a:#x} case {k} does not go to {to:#x}");
        }
    }
    Ok(())
}
