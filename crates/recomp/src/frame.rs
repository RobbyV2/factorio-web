// Which registers still hold what they did when a function was entered. Such a value is followed into the stack frame and
// back, at constant offsets from sp and its copies, on the assumption that no other store writes to where it was saved.
use yaxpeax_arm::armv8::a64::{
    Instruction, Opcode, Operand, SIMDSizeCode as Size, ShiftStyle, SizeCode,
};

const SP: u128 = 1 << 31;
pub const LINK: u128 = 1 << 30;
// x19-x29, sp and the low halves of v8-v15, which AAPCS64 makes a callee restore
pub const SAVED: u128 = 0xff00_bff8_0000;
pub const NONE: i32 = i32::MIN;
// what a caller finds again after a call, and where the call returns to
const KEPT: u128 = SAVED | LINK;

// The registers with their value from the entry, those that point into the frame as offsets from sp there, and where
// x19-x30 and d8-d15 are saved.
#[derive(Clone, Copy, PartialEq)]
pub struct State {
    pub held: u128,
    pub places: [i32; 32],
    saved: [i32; 20],
}

pub const ENTRY: State = {
    let mut places = [NONE; 32];
    places[31] = 0;
    State {
        held: !0,
        places,
        saved: [NONE; 20],
    }
};

fn slot(register: u128) -> Option<usize> {
    let n = (register & KEPT & !SP).trailing_zeros() as usize;
    match n {
        19..31 => Some(n - 19),
        40..48 => Some(n - 28),
        _ => None,
    }
}

// the register an operand is, or 0
fn register(o: &Operand) -> u128 {
    use Operand::*;
    match *o {
        Register(_, n @ 0..31) => 1 << n,
        SIMDRegister(_, n) => 1 << (32 + n),
        _ => 0,
    }
}

// the bytes a data operand takes in memory
fn size(op: Opcode, o: &Operand) -> i32 {
    use Opcode::*;
    use Operand::*;
    let bytes = |s: Size| match s {
        Size::B => 1,
        Size::H => 2,
        Size::S => 4,
        Size::D => 8,
        Size::Q => 16,
    };
    match (op, *o) {
        (STRB | STURB | LDRB | LDURB | LDRSB | LDURSB, _) => 1,
        (STRH | STURH | LDRH | LDURH | LDRSH | LDURSH, _) => 2,
        (LDRSW | LDURSW | LDPSW, _) => 4,
        (_, Register(SizeCode::X, _)) => 8,
        (_, Register(SizeCode::W, _)) => 4,
        (_, SIMDRegister(s, _)) => bytes(s),
        (_, SIMDRegisterGroup(s, .., k)) => bytes(s) * i32::from(k),
        (_, SIMDRegisterGroupLane(_, s, k, _)) => bytes(s) * i32::from(k),
        _ => 16,
    }
}

impl State {
    // Keeps what both states have; whether that is less than before.
    pub fn meet(&mut self, o: &State) -> bool {
        let before = *self;
        self.held &= o.held;
        let places = self.places.iter_mut().zip(o.places);
        for (a, b) in places.chain(self.saved.iter_mut().zip(o.saved)) {
            if *a != b {
                *a = NONE;
            }
        }
        *self != before
    }

    pub fn lose(&mut self, m: u128) {
        self.held &= !m;
        for (n, p) in self.places.iter_mut().enumerate() {
            if m >> n & 1 != 0 {
                *p = NONE;
            }
        }
    }

    // Runs an instruction that writes the registers `writes` and, with `stores`, memory. `site` hears of each data operand
    // at a known place in the frame: its register, that place, its size, and whether it saves the value from the entry or
    // loads it back.
    pub fn step(
        &mut self,
        i: &Instruction,
        writes: u128,
        stores: bool,
        mut site: impl FnMut(u128, i32, i32, bool),
    ) {
        use Operand::*;
        let o = &i.operands;
        let places = self.places;
        let place = |n: u16, more: i32| match places[usize::from(n)] {
            NONE => NONE,
            p => p + more,
        };
        // a register set to a place in the frame, and the registers loaded from where they were saved
        let (mut to, mut restored) = (None, 0);
        let memory =
            |o: &Operand| matches!(o, RegPreIndex(..) | RegPostIndex(..) | RegPostIndexReg(..));
        if let Some(k) = o.iter().position(memory) {
            let mut at = match o[k] {
                RegPreIndex(n, off, back) => {
                    to = back.then(|| (n, place(n, off)));
                    place(n, off)
                }
                RegPostIndex(n, off) => {
                    to = Some((n, place(n, off)));
                    place(n, 0)
                }
                RegPostIndexReg(n, _) => place(n, 0),
                _ => NONE,
            };
            use Opcode::*;
            let whole = matches!(i.opcode, LDR | LDUR | LDP | STR | STUR | STP);
            for r in if at == NONE { &[] } else { &o[..k] } {
                let (size, register) = (size(i.opcode, r), register(r) & KEPT);
                let own = slot(register).filter(|_| whole && size >= 8);
                // a second store of a register that still has its value from the entry is a spill
                let right = own.filter(|&s| match stores {
                    true => self.held & register != 0 && [NONE, at].contains(&self.saved[s]),
                    false => self.saved[s] == at,
                });
                site(register, at, size, right.is_some());
                if !stores {
                    if right.is_some() {
                        restored |= register;
                    }
                } else {
                    for s in self.saved.iter_mut().filter(|s| **s != NONE) {
                        if at < *s + 8 && *s < at + size {
                            *s = NONE;
                        }
                    }
                    if let Some(s) = right {
                        self.saved[s] = at;
                    }
                }
                at += size;
            }
        } else if let [RegisterOrSP(SizeCode::X, d), RegisterOrSP(_, n), more, _] = *o {
            let more = match more {
                Immediate(v) => i32::try_from(v).ok(),
                ImmShift(v, s) => i32::from(v).checked_shl(s.into()),
                _ => None,
            };
            to = match (i.opcode, more) {
                (Opcode::ADD, Some(v)) => Some((d, place(n, v))),
                (Opcode::SUB, Some(v)) => Some((d, place(n, -v))),
                _ => None,
            };
        } else if let (
            Opcode::ORR,
            [
                Register(SizeCode::X, d @ 0..31),
                Register(_, 31),
                RegShift(ShiftStyle::LSL, 0, SizeCode::X, n @ 0..31),
                _,
            ],
        ) = (i.opcode, *o)
        {
            to = Some((d, place(n, 0)));
        }
        self.lose(writes);
        self.held |= restored;
        if let Some((n, p)) = to {
            self.places[usize::from(n)] = p;
        }
        // without a frame nothing is saved in it, and a later one may save elsewhere
        if self.places[31] == 0 {
            self.held |= SP;
            self.saved = self.saved.map(|s| if s < 0 { NONE } else { s });
        }
    }
}
