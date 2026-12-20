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

-- Each hop supplies a fresh base, including pointers loaded from guest memory.
-- A byte may be anywhere in the run. A pointer requires all eight bytes and
-- a naturally aligned offset. Rejected pointers must never feed later loads.
def atomic (aligned : Word → Bool) (last span pages : Nat) (take : Bool) : Prop :=
  take = true → ∀ base : Word, aligned base = true →
    (base.toNat + span) % 2^64 = last →
    ∀ offset width current : Nat, (width = 1 ∨ width = 8) →
      offset % width = 0 → offset + width ≤ span + 1 → pages ≤ current →
      let address := base.toNat + offset
      0 < address ∧ address % width = 0 ∧
      address + width ≤ 2^64 ∧ address + width ≤ current * 65536

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ aligned : Word → Bool,
      (∀ x : Word, ((aligned x = true) ↔ x.toNat % 8 = 0) ∧
        Behavior (entryProgForBody program 1) { args := [word x] }
          (.returned ⟨.bool (aligned x), ⟨[]⟩⟩)) ∧
      ∀ e s p : Word, ∃ take : Bool, valid e.toNat s.toNat p.toNat take ∧
        atomic aligned e.toNat s.toNat p.toNat take ∧
        Behavior (entryProgForBody program 0)
          { args := [word e, word s, word p] }
          (.returned ⟨.bool take, ⟨[]⟩⟩) }

end Spec
