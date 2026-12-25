prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64

noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- One check covers every byte in the run. The guest computes each address
-- modulo 2^64 from an arbitrary base (including any initial displacement).
-- The generated loads use a single reconstructed pointer and byte offsets.
-- The sampled page count remains a lower bound after memory growth.
def valid (last span pages : Nat) (take : Bool) : Prop :=
  (take = true ↔ span < last ∧ last < pages * 65536) ∧
  (take = true → ∀ base offset current : Nat,
    offset ≤ span → Nat.mod (base + span) (Nat.pow 2 64) = last → pages ≤ current →
    let address := last - span + offset
    address = Nat.mod (base + offset) (Nat.pow 2 64) ∧
    0 < address ∧ address < current * 65536)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∀ e s p : Word, ∃ take : Bool, valid e.toNat s.toNat p.toNat take ∧
        Behavior (entryProgForBody program 0)
          { args := [word e, word s, word p] }
          (.returned ⟨.bool take, ⟨[]⟩⟩) }

end Spec
