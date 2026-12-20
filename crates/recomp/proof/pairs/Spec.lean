prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

noncomputable def word (x : BitVec 64) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def eligible (i : Nat) : Bool :=
  (decide (i < 18) && decide (i % 2 = 0)) ||
  (decide (19 ≤ i) && decide (i < 30) && decide (i % 2 = 1))

def second (first : BitVec 64) : Nat → Bool
  | 0 => false
  | i + 1 => first.toNat.testBit i

-- Every requested slot is transferred exactly once, by its own scalar
-- transfer or one of the two lanes of an eligible 128-bit pair.
def covers (requested allowed first : BitVec 64) : Prop :=
  ∀ i : Nat, i < 64 →
    let needed := requested.toNat.testBit i
    let low := first.toNat.testBit i
    let high := second first i
    let single := needed && !(low || high)
    low = (needed && requested.toNat.testBit (i+1) && allowed.toNat.testBit i && allowed.toNat.testBit (i+1) && eligible i) ∧
    (low && high) = false ∧ (low || high || single) = needed

-- Ctx.x consists of 31 contiguous eight-byte words. The vector type used
-- by the emitter permits unaligned transfers, including pairs at odd slots.
def layout (first : BitVec 64) : Prop :=
  (∀ i, i < 64 → first.toNat.testBit i = true → i+1 < 31 ∧ i*8+16 ≤ 248) ∧
  (∀ i j, i < j → j < 64 → first.toNat.testBit i = true →
    first.toNat.testBit j = true → i*8+16 ≤ j*8)

abbrev Bank := Nat → Nat

def fits (bank : Bank) : Prop :=
  ∀ i, i < 31 → bank i < Nat.pow 2 64

-- Little-endian packing into a 128-bit transfer. The remaining slots
-- (SP and the SIMD registers) keep their scalar representations.
def pack (src : Bank) (i : Nat) :=
  Nat.mod (src i + Nat.pow 2 64 * src (i+1)) (Nat.pow 2 128)

def mixed (requested first : BitVec 64) (src dst : Bank) (i : Nat) :=
  if first.toNat.testBit i then Nat.mod (pack src i) (Nat.pow 2 64)
  else if second first i then Nat.div (pack src (i-1)) (Nat.pow 2 64)
  else if requested.toNat.testBit i then src i else dst i

-- Locals and the per-thread context are separate banks. Loading and storing
-- must both give the scalar result, including preservation of untouched slots.
def equivalent (requested first : BitVec 64) : Prop :=
  ∀ ctx locals, fits ctx → fits locals → ∀ i, i < 64 →
    mixed requested first ctx locals i = (if requested.toNat.testBit i then ctx i else locals i) ∧
    mixed requested first locals ctx i = (if requested.toNat.testBit i then locals i else ctx i)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∀ requested allowed : BitVec 64, ∃ first : BitVec 64,
        covers requested allowed first ∧ layout first ∧ equivalent requested first ∧
        Behavior (entryProgForBody program 0) { args := [word requested, word allowed] }
          (.returned ⟨word first, ⟨[]⟩⟩) }

end Spec
