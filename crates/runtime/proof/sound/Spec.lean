prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

abbrev valid (n size copied : Nat) :=
  0 < n ∧ n ≤ 16777216 ∧ 0 < size ∧ size ≤ 16777216 ∧ size % 8 = 0 ∧ copied = size

def accept (n size copied : Nat) := decide (valid n size copied)

abbrev Bytes := List UInt8
structure Entry where
  source : Bytes
  pcm : Bytes

structure Output where
  pcm : Bytes
  size : Nat
  innerCursor : Nat
  rangeCursor : Nat
  innerStatus : Nat
  rangeStatus : Nat

abbrev Index := Nat → Option Entry
abbrev Decoder := Nat → Bytes → Output

-- The pack is immutable and was produced by the same decoder. Only
-- complete reads may publish the two stream cursors and returned buffer.
def faithful (pack : Index) (decode : Decoder) : Prop :=
  ∀ n e, pack n = some e → ∀ base,
    decode base e.source =
      ⟨e.pcm,e.pcm.length,base + e.source.length,e.source.length,0,2⟩

def attempt (base : Nat) (input : Bytes) (pack : Index) (copied : Nat) :=
  match pack input.length with
  | none => none
  | some e =>
    let size := e.pcm.length
    if input.beq e.source && accept input.length size size && accept input.length size copied then
      some (Output.mk (e.pcm.take copied) size (base + input.length) input.length 0 2)
    else none

def handoff : Prop :=
  ∀ pack decode, faithful pack decode → ∀ base input copied,
    let hit := attempt base input pack copied
    hit.getD (decode base input) = decode base input ∧
    (hit.isSome = true ↔ ∃ e, pack input.length = some e ∧
      input = e.source ∧ valid input.length e.pcm.length copied)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program => handoff ∧
      ∀ x y z : Word,
        Behavior (entryProgForBody program 0) {args := [word x,word y,word z]}
          (.returned ⟨.bool (accept x.toNat y.toNat z.toNat), ⟨[]⟩⟩) }

end Spec
