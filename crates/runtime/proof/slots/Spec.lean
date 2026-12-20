prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Cell := Nat × Nat -- record, original byte offset
abbrev Byte := BitVec 8
abbrev Events := Nat → Cell × Option Byte

def live (c : Cell) : Prop :=
  c.1 < 4096 ∧ (c.2 < 256 ∨ (131072 ≤ c.2 ∧ c.2 < 131328))

def address (f : Nat → Nat) (c : Cell) := f c.1 + c.2

-- Inverse from the packed address, independent of the placement function.
def decode (a : Nat) : Cell :=
  let within := a % 262144
  let part := within % 131072
  (part / 256 + 512 * (a / 262144), part % 256 + 131072 * (within / 131072))

-- None reads and leaves the state untouched. Some b writes one byte.
def after {α : Type} [DecidableEq α] (key : Cell → α) (initial : α → Byte)
    (events : Events) (n : Nat) : α → Byte :=
  Nat.rec (motive := fun _ => α → Byte) initial
    (fun i mem k => match (events i).2 with
      | none => mem k
      | some b => if key (events i).1 = k then b else mem k) n

def layout (f inverse : Nat → Nat) : Prop :=
  (∀ i, i < 4096 → f i = 262144 * (i / 512) + 256 * (i % 512) ∧
    ∀ base, base % 16 = 0 → (base + f i) % 16 = 0) ∧
  (∀ c, live c → address f c < 2097152 ∧ decode (address f c) = c ∧ inverse (address f c) = c.1) ∧
  (∀ c d, live c → live d → address f c = address f d → c = d) ∧
  ∀ (initial : Cell → Byte) (events : Events) n,
    (∀ i, i < n → live (events i).1) → ∀ c, live c →
      after (address f) (fun a => initial (decode a)) events n (address f c) =
      after (fun x => x) initial events n c

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ f inverse, layout f inverse ∧ ∀ i, i < 2^32 →
        Behavior (entryProgForBody program 0) { args := [u32Val i] }
          (.returned ⟨u32Val (f i), ⟨[]⟩⟩) ∧
        Behavior (entryProgForBody program 1) { args := [u32Val i] }
          (.returned ⟨u32Val (inverse i), ⟨[]⟩⟩) }

end Spec
