// The decisions of the checker in open.rs. A row is one step of a function in the emitted module: its kind, its first
// operand slot `base`, from which it drops the stack, the slot `out` of its result, and for a move the slot `src` it
// copies. A claim about a slot is one of the constants below. No operator short-circuits, so that every function is one
// path, which keeps its proof small.
#![expect(clippy::too_many_arguments)]

pub const EXACT: u64 = 0;
pub const MOVE: u64 = 1;
pub const BRANCH: u64 = 2;
pub const ARITH: u64 = 3;
pub const KEEP: u64 = 4;
pub const TEST: u64 = 5;
pub const EQZ: u64 = 6;

pub const NOTHING: u64 = 0;
pub const ZERO: u64 = 1;
pub const NONZERO: u64 = 2;
/// A NaN in a lane of 32 or 64 bits, and the format of a value that may differ in the bits of its NaNs
pub const NAN32: u64 = 3;
pub const NAN64: u64 = 4;

/// Whether a claim about slot `mark` before the row makes another about slot `mark2` true after it. `says`: the claim
/// that holds of the result if `from` does of an operand, up to slot `last`.
pub fn bears(
    kind: u64,
    base: u64,
    src: u64,
    out: u64,
    last: u64,
    from: u64,
    says: u64,
    claim: u64,
    mark: u64,
    claim2: u64,
    mark2: u64,
) -> bool {
    (claim2 == claim)
        & ((mark2 == mark) & (mark < base) & (mark != out)
            | (kind == MOVE) & (mark == src) & (mark2 == out))
        | (mark2 == out)
            & (base <= mark)
            & (mark <= last)
            & ((ARITH <= kind) & (kind != EQZ) & (claim == from) & (claim2 == says)
                | (kind == EQZ)
                    & ((claim == ZERO) & (claim2 == NONZERO)
                        | (claim == NONZERO) & (claim2 == ZERO)))
}

/// Whether the row sees the bits of a NaN of the given format in a slot.
pub fn reads(kind: u64, base: u64, from: u64, slot: u64, format: u64) -> bool {
    (base <= slot) & ((kind == EXACT) | (kind == BRANCH) | (kind != MOVE) & (format != from))
}

/// Whether a slot holds after the row what it held before.
pub fn stays(base: u64, out: u64, slot: u64) -> bool {
    (slot < base) & (slot != out)
}

/// Whether the row's result may be such a NaN because of the slot.
pub fn passes(kind: u64, base: u64, src: u64, slot: u64) -> bool {
    (kind == MOVE) & (slot == src) | (kind == KEEP) & (base <= slot)
}

/// Whether a claim keeps the row from going on to its next row (`taken` is 0) or to its other one (1).
pub fn bars(kind: u64, base: u64, claim: u64, mark: u64, taken: u64) -> bool {
    (kind == BRANCH)
        & (mark == base)
        & ((claim == ZERO) & (taken == 1) | (claim == NONZERO) & (taken == 0))
}
