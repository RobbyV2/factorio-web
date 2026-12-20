prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

noncomputable def word (n : BitVec 64) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 n⟩

-- The direct prefix and the buffered suffix form an exact partition of every request.
-- This also applies to the residual request after any short read or write.
def partition (bytes low direct : Nat) : Prop :=
  direct ≤ bytes ∧ ∀ k, low = Nat.pow 2 k - 1 →
    direct = Nat.pow 2 k * Nat.div bytes (Nat.pow 2 k) ∧
    direct + Nat.mod bytes (Nat.pow 2 k) = bytes ∧
    ∀ i, i < bytes →
      (i < direct ∧ ¬direct ≤ i) ∨
      (direct ≤ i ∧ i - direct < Nat.mod bytes (Nat.pow 2 k) ∧ direct + (i - direct) = i)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∀ n m : BitVec 64, ∃ d : BitVec 64,
        partition n.toNat m.toNat d.toNat ∧
        Behavior (entryProgForBody program 0)
          { args := [word n, word m] }
          (.returned ⟨word d, ⟨[]⟩⟩) }

end Spec
