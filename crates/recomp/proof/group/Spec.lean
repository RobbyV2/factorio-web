prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev ticketBits : Nat := 8
abbrev capacity : Nat := 2^ticketBits
abbrev Word := BitVec 64
abbrev Rule := Word → Word
noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- Only the tagged argument is displaced. Dispatch must restore the
-- calling thread's original Ctx before the destination accesses it.
def valid (width ctx : Nat) :=
  (width = 32 ∨ width = 64) ∧ ctx % capacity = 0 ∧ ctx + capacity ≤ 2^width

def roundTrip (block slot base : Rule) : Prop :=
  ∀ (r : Word) width ctx, valid width ctx →
    let off := (slot r).toNat
    let tagged := BitVec.ofNat 64 ((ctx + off) % 2^width)
    off < capacity ∧ (block r).toNat = r.toNat / capacity ∧
    ctx ≤ tagged.toNat ∧ tagged.toNat < ctx + capacity ∧
    (base tagged).toNat = ctx ∧ (slot tagged).toNat = off ∧
    capacity * (block r).toNat + (slot tagged).toNat = r.toNat

inductive Target where
  | direct (entry : Nat)
  | grouped (rank : Word)

-- The probe has already located an exact match or missed. Labels are
-- arbitrary, including wrappers, duplicates and a partial final group.
abbrev Cell := Fin (2^32-1)
abbrev Probe := Nat → Option Cell
abbrev Calls := Nat → Target
abbrev Label := Nat → Nat
abbrev Destination := Option (Nat × Nat)

def plain (probe : Probe) (table : Calls) (label : Label) (pc : Word) (ctx : Nat) : Destination :=
  if pc.toNat / 2^32 = 0 then
    match probe pc.toNat with
    | none => none
    | some i =>
      match table i.val with
      | .direct f => some (f,ctx)
      | .grouped r => some (label r.toNat,ctx)
  else if pc.toNat / 2^32 = 0xffffffff ∧ pc.toNat % 2^32 ≠ 0 then
    some (pc.toNat % 2^32,ctx)
  else none

def key (probe : Probe) (pc : Word) :=
  if pc.toNat / 2^32 = 0 then
    match probe pc.toNat with
    | none => 0
    | some i => i.val + 1
  else if pc.toNat / 2^32 = 0xffffffff ∧ pc.toNat % 2^32 ≠ 0 then pc.toNat else 0

def resolve (block slot base : Rule) (table : Calls) (label : Label) (k width ctx : Nat) : Destination :=
  if k = 0 then none
  else if k / 2^32 = 0 then
    match table (k-1) with
    | .direct f => some (f,ctx)
    | .grouped r =>
      let tagged := BitVec.ofNat 64 ((ctx + (slot r).toNat) % 2^width)
      some (label (capacity * (block r).toNat + (slot tagged).toNat), (base tagged).toNat)
  else some (k % 2^32,ctx)

def dispatch (block slot base : Rule) : Prop :=
  ∀ probe table label pc width ctx, valid width ctx →
    resolve block slot base table label (key probe pc) width ctx = plain probe table label pc ctx

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ block slot base, roundTrip block slot base ∧ dispatch block slot base ∧
        ∀ x, Behavior (entryProgForBody program 0) {args := [word x]}
            (.returned ⟨word (block x), ⟨[]⟩⟩) ∧
          Behavior (entryProgForBody program 1) {args := [word x]}
            (.returned ⟨word (slot x), ⟨[]⟩⟩) ∧
          Behavior (entryProgForBody program 2) {args := [word x]}
            (.returned ⟨word (base x), ⟨[]⟩⟩) }

end Spec
