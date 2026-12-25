prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

noncomputable def args (m d k : Nat) : List Val :=
  [scalarNatVal .i64 false m, scalarNatVal .i64 false d, u32Val k]

-- The two instructions, UMULH and LSR by k, on values of 64 bits
def umulh (x m : Nat) : Nat := x * m / 2^64
def lsr (x k : Nat) : Nat := x / 2^k

-- The guard checks a proposed divisor, regardless of how it was found. If it passes, the emitted `x / d` is what the pair gives.
-- sem/division.rs calls it with m and k from the executable's instructions and d from the emitted C.
def valid (m d k : Nat) (take : Bool) : Prop :=
  (take = true ↔ k < 64 ∧ 2^64 * 2^k ≤ m*d ∧ m*d ≤ 2^64 * 2^k + 2^k) ∧
  (take = true → 0 < d ∧ ∀ x : Nat, x < 2^64 → lsr (umulh x m) k = x / d)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∀ m d k : Nat, m < 2^64 → d < 2^64 → k < 2^32 →
        ∃ take, valid m d k take ∧
          Behavior (entryProgForBody program 0) { args := args m d k }
            (.returned ⟨.bool take, ⟨[]⟩⟩) }

end Spec
