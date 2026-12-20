prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Mask := BitVec 64
abbrev Bank := Nat → Nat

noncomputable def word (x : Mask) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def put (mask : Mask) (old fresh : Bank) : Bank :=
  fun i => if mask.toNat.testBit i then fresh i else old i

def agrees (mask : Mask) (a b : Bank) : Prop :=
  ∀ i, i < 64 → mask.toNat.testBit i = true → a i = b i

-- At the branch, the context still holds the entry bank. A normal return
-- reloads saved registers and reconstructs SP. The shortcut publishes locals
-- directly. Both paths retain the prefix's memory effects.
def preserves (written restored observed stores : Mask) : Prop :=
  ∀ entry locals reloaded : Bank,
    (∀ i, i < 64 → written.toNat.testBit i = false → locals i = entry i) →
    agrees restored reloaded entry →
    agrees observed (put stores entry locals) (put restored locals reloaded)

-- Every correct writeback mask for these facts must include every selected slot.
def minimal (w r o stores : Mask) : Prop :=
  preserves w r o stores ∧
  ∀ other, preserves w r o other →
    ∀ i, i < 64 → stores.toNat.testBit i = true → other.toNat.testBit i = true

-- Each STP contributes two consecutive word slots. Model the frame by
-- byte offset from the allocated SP. Addresses denote valid stack words.
structure Slot where
  offset : Nat
  reg : Nat

def replaceAt (a : Bank) (slot value : Nat) : Bank :=
  fun i => if i = slot then value else a i

def ordered : List Slot → Nat → Prop
  | [], _ => True
  | s :: ss, lo => lo ≤ s.offset ∧ ordered ss (s.offset + 8)

def saved : List Slot → Nat → Prop
  | [], _ => False
  | s :: ss, i => i = s.reg ∨ saved ss i

def spill (entry : Bank) : List Slot → Bank → Bank
  | [], mem => mem
  | s :: ss, mem => spill entry ss (replaceAt mem s.offset (entry s.reg))

-- Reverse order, using the post-spill memory unchanged by the prefix.
def reload (mem : Bank) : List Slot → Bank → Bank
  | [], locals => locals
  | s :: ss, locals => replaceAt (reload mem ss locals) s.reg (mem s.offset)

def frames (w r o stores : Mask) : Prop :=
  ∀ (ss : List Slot) (size : Nat) (entry locals mem : Bank),
    ordered ss 0 →
    (∀ i, i < 64 → (r.toNat.testBit i = true ↔ i = 31 ∨ saved ss i)) →
    (∀ i, i < 64 → w.toNat.testBit i = false → locals i = entry i) →
    size ≤ entry 31 → locals 31 = entry 31 - size →
    let ordinary := replaceAt (reload (spill entry ss mem) ss locals) 31 (locals 31 + size)
    agrees o (put stores entry locals) ordinary

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∀ w r o : Mask, ∃ stores : Mask, minimal w r o stores ∧ frames w r o stores ∧
        Behavior (entryProgForBody program 0)
          { args := [word w, word r, word o] }
          (.returned ⟨word stores, ⟨[]⟩⟩) }

end Spec
