prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
abbrev Fits := Nat → Nat → Nat → Bool
abbrev Cursor := Nat × Nat -- number of packs, bytes used in the last one
abbrev Trace := Nat → Nat
abbrev Plan := Nat → Cursor

noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- One entry per distinct file. A mandatory cut starts a new group.
-- A file exceeding the target is allowed in a fresh pack only.
def permitted (a b : Cursor) (size limit : Nat) (cut : Bool) : Prop :=
  b = (a.1+1, size) ∨
  (cut = false ∧ a.2 + size ≤ limit ∧ b = (a.1, a.2 + size))

def legal (p : Plan) (size limit : Trace) (cut : Nat → Bool) (n : Nat) :=
  p 0 = (0,0) ∧ ∀ k, k < n → permitted (p k) (p (k+1)) (size k) (limit k) (cut k)

def place (fits : Fits) (a : Cursor) (size limit : Nat) (cut : Bool) : Cursor :=
  if cut = false ∧ fits a.2 size limit = true then (a.1, a.2 + size)
  else (a.1+1, size)

def layout (fits : Fits) (size limit : Trace) (cut : Nat → Bool) (n : Nat) : Cursor :=
  Nat.rec (motive := fun _ => Cursor) (0,0) (fun i a => place fits a (size i) (limit i) (cut i)) n

-- Every earlier end is at or before the new file. Reading any byte at its
-- packed 64-bit position recovers the same pack number and byte offset.
def before (a b : Cursor) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

def exact (p : Plan) (size : Trace) (i : Nat) : Prop :=
  let b := p (i+1)
  let start := b.2 - size i
  let pos := Nat.lor (Nat.shiftLeft (b.1-1) 32) start
  (∀ j, j ≤ i → before (p j) (b.1,start)) ∧
  0 < b.1 ∧ start + size i = b.2 ∧ b.2 < 2^32 ∧
  pos < 2^64 ∧ pos/2^32 = b.1-1 ∧ pos%2^32 = start ∧
  ∀ t, t < size i → pos+t < 2^64 ∧ (pos+t)/2^32 = b.1-1 ∧ (pos+t)%2^32 = start+t

def optimal (fits : Fits) : Prop :=
  ∀ (size limit : Trace) (cut : Nat → Bool) (n : Nat),
    n ≤ 2^32 → cut 0 = true → (∀ i, i < n → size i < 2^32 ∧ limit i < 2^32) →
    let p := layout fits size limit cut
    legal p size limit cut n ∧ (∀ i, i < n → exact p size i) ∧
    ∀ q, legal q size limit cut n → ∀ k, k ≤ n → before (p k) (q k)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ fits : Fits, (∀ u s l, fits u s l = true ↔ u + s ≤ l) ∧ optimal fits ∧
        ∀ a b c : Word, Behavior (entryProgForBody program 0)
          { args := [word a, word b, word c] }
          (.returned ⟨.bool (fits a.toNat b.toNat c.toNat), ⟨[]⟩⟩) }

end Spec
