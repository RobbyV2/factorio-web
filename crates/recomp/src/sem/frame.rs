use super::*;
use SizeCode::X;

const SP: u64 = 1 << 31;

// The prologue's exact inverse, built while the saved registers still have their entry values.
#[derive(Default)]
struct Frame {
    size: u64,
    end: u64,
    saved: u64,
    inverse: Vec<Instruction>,
}

impl Frame {
    fn save(&mut self, mut i: Instruction) -> Option<()> {
        let (slot, width, mask) = match (i.opcode, i.operands) {
            (SUB, [RegisterOrSP(X, 31), RegisterOrSP(X, 31), amount, _])
                if self.inverse.is_empty() =>
            {
                self.size = imm(&amount)?;
                i.opcode = ADD;
                self.inverse.push(i);
                return Some(());
            }
            (STP, [Register(X, x @ 19..=30), Register(X, y @ 19..=30), ..]) if x != y => {
                i.opcode = LDP;
                (2, 16, 1 << x | 1 << y)
            }
            (STR, [Register(X, x @ 19..=30), ..]) => {
                i.opcode = LDR;
                (1, 8, 1 << x)
            }
            _ => return None,
        };
        let offset = match i.operands[slot] {
            RegPreIndex(31, n, true) if self.inverse.is_empty() && n < 0 => {
                self.size = n.unsigned_abs() as u64;
                i.operands[slot] = RegPostIndex(31, -n);
                0
            }
            RegPreIndex(31, n, false) if n >= 0 => n as u64,
            _ => return None,
        };
        if offset < self.end || offset + width > self.size {
            return None;
        }
        self.end = offset + width;
        self.saved |= mask;
        self.inverse.push(i);
        Some(())
    }

    fn matches(&self, f: &F, mut t: u64) -> bool {
        for expected in self.inverse.iter().rev() {
            if f.insts.get(&t) != Some(&Some(*expected)) {
                return false;
            }
            t += 4;
        }
        matches!(
            f.insts.get(&t),
            Some(Some(Instruction {
                opcode: RET,
                operands: [Register(X, 30), ..],
            }))
        )
    }
}

// A branch to the inverse frame sequence can return in place. Keep all guest stores, even
// on that path. After the saves, stop at any other entry, write to Ctx or memory, or change to sp.
pub(super) fn exits(
    f: &F,
    entry: u64,
    index: &BTreeMap<u64, usize>,
    code: &[Site],
) -> BTreeMap<(usize, usize), u64> {
    let mut exits = BTreeMap::new();
    if !f.hot || !f.on.returns_without_epilogue {
        return exits;
    }
    let mut frame = Frame::default();
    let mut saving = true;
    for a in (entry..).step_by(4) {
        let Some(&Some(i)) = f.insts.get(&a) else {
            break;
        };
        let k = index[&a];
        if f.labels.contains(&a) || code[k].reader.is_some() {
            break;
        }
        if saving && frame.save(i).is_some() {
            continue;
        }
        saving = false;
        if frame.saved == 0 || code[k].defd & SP != 0 {
            break;
        }
        if let Flow::Branch(t) = flow(a, &i) {
            if t > a + 4 && frame.matches(f, t) {
                exits.insert((k, index[&t]), frame.saved | SP);
            }
        } else if !matches!(
            i.opcode,
            ADD | SUB | ADDS | SUBS | AND | ANDS | ORR | EOR | LDR | LDRB | LDRH | LDP
        ) {
            break;
        }
    }
    exits
}
