prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
abbrev Step := Word → Word → Word → Word
abbrev AppendEvent := Word → Word → Word

noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- Recompute from a blank state, oldest allocation event first.
def scan (push : AppendEvent) (events : Nat → Word) (start count : Nat) : Word :=
  Nat.rec (motive := fun _ => Word) 0 (fun k h => push h (events (start+k))) count

def slide (step : Step) (initial : Word) (events : Nat → Word) (n : Nat) : Word :=
  Nat.rec (motive := fun _ => Word) initial (fun k h => step h (events k) (events (k+32))) n

-- Rotate by five, then XOR in the event. No assumption that histories are unique.
def fifo (step : Step) : Prop :=
  ∃ push : AppendEvent,
    (∀ h event i, i < 64 → (push h event).toNat.testBit i =
      (h.toNat.testBit ((i+59)%64) != event.toNat.testBit i)) ∧
    ∀ events n, slide step (scan push events 0 32) events n = scan push events n 32

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ step : Step, fifo step ∧ ∀ h a b, Behavior (entryProgForBody program 0)
        { args := [word h, word a, word b] }
        (.returned ⟨word (step h a b), ⟨[]⟩⟩) }

end Spec
