prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Select := Nat → Nat → Nat → Bool → Nat
abbrev Seq := Nat → Nat
abbrev Tag := Nat → Nat → Nat

-- The shader reads bit 6. Preserve the low six flags and the high bit.
def flags (tag : Tag) : Prop :=
  ∀ f s, f < 256 → s < 2 →
    let out := tag f s
    out < 256 ∧ Nat.land out 63 = Nat.land f 63 ∧ Nat.land out 191 = Nat.land f 191 ∧
      (Nat.land out 64 ≠ 0 ↔ s = 1)

-- An explicit cut marks a state change or geometry gap. Every command
-- starts with one draw in slot 0. Its next slot is initially unoccupied.
def rule (select : Select) : Prop :=
  ∀ a b x cut, let r := select a b x cut;
    (r = 2 ↔ cut = true ∨ (x ≠ a ∧ a ≠ b ∧ x ≠ b)) ∧
    (r ≠ 2 → cut = false ∧
      ((r = 0 ∧ x = a) ∨ (r = 1 ∧ x ≠ a ∧ (a = b ∨ x = b))))

def total (count : Seq) (n : Nat) : Nat := Nat.rec 0 (fun k off => off + count k) n

-- At draw k the binding pair is (tex 0, second k), and start k is the
-- absolute quad index. Each noninitial draw must be accepted by select.
def command (select : Select) (tag : Tag) : Prop :=
  ∀ (tex start count state second pick : Seq) (cut : Nat → Bool) (n : Nat),
    second 0 = tex 0 → pick 0 = 0 →
    (∀ k, k < n → cut (k+1) = false →
      start (k+1) = start k + count k ∧ state (k+1) = state k) →
    (∀ k, k < n →
      let r := select (tex 0) (second k) (tex (k+1)) (cut (k+1))
      r ≠ 2 ∧ pick (k+1) = r ∧ second (k+1) = if r = 1 then tex (k+1) else second k) →
    ∀ i, i ≤ n →
      (i = 0 ∨ cut i = false) ∧ state i = state 0 ∧
      ((pick i = 0 ∧ tex i = tex 0) ∨ (pick i = 1 ∧ tex i = second n ∧ tex i ≠ tex 0)) ∧
      start i = start 0 + total count i ∧
      ∀ q, q < count i → total count i + q < total count (n+1) ∧
        start 0 + (total count i + q) = start i + q ∧
        ∀ f, f < 256 →
          (if Nat.land (tag f (pick i)) 64 = 0 then tex 0 else second n) = tex i

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun p =>
      ∃ select tag, rule select ∧ flags tag ∧ command select tag ∧
        (∀ f s, f < 256 → s < 256 →
          Behavior (entryProgForBody p 1) { args := [u8Val f,u8Val s] }
            (.returned ⟨u8Val (tag f s), ⟨[]⟩⟩)) ∧
        ∀ a b x : Nat, ∀ c : Bool, a < 2^32 → b < 2^32 → x < 2^32 →
          Behavior (entryProgForBody p 0) { args := [u32Val a,u32Val b,u32Val x,.bool c] }
            (.returned ⟨u32Val (select a b x c), ⟨[]⟩⟩) }

end Spec
