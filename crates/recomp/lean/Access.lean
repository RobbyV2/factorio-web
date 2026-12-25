prelude
import Trusted.MirSemantics
import Rt

/- What the translator checks of every access in the C it writes, inserted C included: `folds` (proof/offset.rs) of the constant
in MEM(T, a, k). A theorem about that C stands beside it. -/
namespace Access
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64

noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- Where the guest's image starts. No guest memory lies below, so an access there ends the original program.
def first : Nat := 0x1000000

-- MEM(T, base, k): the guest adds modulo 2^64. Wasm takes the low bits of the base, adds k without wrapping and
-- traps past the end of its memory. Pointers have 32 bits, or 64 with Memory64.
def same (k : Nat) : Prop :=
  ∀ base width size : Nat, base < 2^64 → 0 < size → (width = 32 ∨ width = 64) →
    let address := (base + k) % 2^64
    first ≤ address → address + size ≤ 2^width →
    base % 2^width + k = address

-- the same of the definitions: they load and store where the guest does
def reads (k : Nat) : Prop :=
  ∀ (a : Word) (size : Nat), 0 < size →
    let address := (a.toNat + k) % 2^64
    first ≤ address → address + size ≤ (if Rt.wide then 2^64 else 2^32) →
    (Rt.at' a).toNat + k = address

-- The bound is the best one: a larger offset can wrap in the guest and not in Wasm.
def holds (program : Program) : Prop := ∀ k : Word, ∃ take : Bool,
  (take = true → same k.toNat ∧ reads k.toNat) ∧ (k.toNat < 2^32 → same k.toNat → take = true) ∧
  Behavior (entryProgForBody program 0) { args := [word k] }
    (.returned ⟨.bool take, ⟨[]⟩⟩)

noncomputable def specs (theorems : Prop) : Specs :=
  { safety := fun _ _ => True
    property := fun program => holds program ∧ theorems }

end Access
