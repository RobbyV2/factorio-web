prelude
import Trusted.MirSemantics
import Init.Data.Nat.Lemmas
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Basic

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 32
noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i32, true, bvZeroExtend 128 x⟩
noncomputable def signed (x : Word) : Int :=
  decodeScalar ⟨.i32, true, bvZeroExtend 128 x⟩

def guard (axis bound : Int) := decide (axis ≤ bound)

-- Units are ticks of 2^-32. After u32 -> f32 rounding and scaling by
-- 2^-32, the numerator lies in [0, 2^32], including wrap-adjacent 1.0.
-- The round-away transform is signed truncation toward zero, not floor.
def mag (z : Int) := if z < 0 then -z else z

def nearest (z : Int) :=
  if z > 0 then (z + 2147483648) / 4294967296
  else -((2147483648 - z) / 4294967296)

def source (z : Int) := 1073741824 - mag (z - 4294967296 * nearest z)
def folded (z : Int) := mag (mag z - 2147483648) - 1073741824

-- Round an unsigned integer to 24 significant bits. An exact halfway case
-- rounds to the even significand. The carried bit can produce exactly 2^32.
def rne (n d : Nat) :=
  let m := n/d
  let r := n%d
  if 2*r < d ∨ (2*r = d ∧ m%2 = 0) then m else m+1

def round32 (n : Nat) :=
  if n.log2 < 23 then n else
  let d := 2 ^ (n.log2-23)
  rne n d * d

-- A normal significand includes its implicit leading one. The exponent is
-- measured before applying the multiplier 2^-32.
def Normal (p n e m : Nat) :=
  2^p ≤ m ∧ m < 2^(p+1) ∧ m * 2^e = n * 2^p

-- For this format the two exponent biases are 127 and 127-32. The fraction
-- bits are identical. The equality relates the raw positive bit patterns.
def positive32 (bias e m : Nat) := (e+bias)*8388608 + (m-8388608)

def scaled (n : Nat) : Prop :=
    round32 n ≤ 2^32 ∧
    (round32 n = 0 ∨ ∃ e m, e ≤ 32 ∧ Normal 23 (round32 n) e m ∧
     positive32 127 e m < 2^31 ∧ positive32 95 e m ≥ 2^23 ∧
     positive32 127 e m - 32*2^23 = positive32 95 e m)

-- Exact binary64 encoding of z * 2^-32. The significand is normalized by a
-- left shift. Exact cancellation under nearest-even produces positive zero.
def bits64 (z : Int) :=
  if z = 0 then (0 : Nat) else
  let n := z.natAbs
  let e := n.log2
  let m := n * 2^(52-e)
  (if z < 0 then 2^63 else 0) + (e+991)*2^52 + (m-2^52)

def encoded (z : Int) : Prop :=
    bits64 z < 2^64 ∧
    (z = 0 ∧ bits64 z = 0 ∨ ∃ e m, 991 ≤ e ∧ e ≤ 1024 ∧
     Normal 52 z.natAbs (e-991) m ∧
     bits64 z = (if z < 0 then 2^63 else 0) + e*2^52 + (m-2^52))

-- The scalar path resumes immediately before 1/4 minus the distance to the
-- nearest integer. This includes all three axis boundaries and both ties.
def scalarY (n : Int) := 1073741824 - (2147483648 - mag (n-2147483648))


-- Include every intermediate of the two reductions in the representable set.
def intermediates (z : Int) :=
  [z, z + if z > 0 then 2147483648 else -2147483648,
   4294967296 * nearest z, z - 4294967296 * nearest z,
   mag (z - 4294967296 * nearest z), source z,
   mag z, mag z - 2147483648, mag (mag z - 2147483648), folded z]

-- visibleX consumes the reduced X bits and yields the signed final position.
-- An early reject skips the second target load and retains the previous Y
-- registers. Otherwise the original Y polynomial consumes these exact bits.
def observe (visibleX : Nat → Int) (edge : Int) (x y : Nat) :=
  let pos := visibleX x
  (pos, if guard edge pos then some y else none)

def phaseLaw : Prop :=
  ∀ angle : BitVec 32, let n := (round32 angle.toNat : Int)
    scaled angle.toNat ∧
    (∀ z, List.Mem z (intermediates (n-1073741824)) → encoded z) ∧
    (∀ z, List.Mem z (intermediates n) → encoded z) ∧
    encoded (n-2147483648) ∧ encoded (mag (n-2147483648)) ∧
    encoded (2147483648 - mag (n-2147483648)) ∧ encoded (scalarY n) ∧
    bits64 (source (n-1073741824)) = bits64 (folded (n-1073741824)) ∧
    bits64 (source n) = bits64 (scalarY n) ∧
    ∀ visibleX edge,
      observe visibleX edge (bits64 (source (n-1073741824))) (bits64 (source n)) =
      observe visibleX edge (bits64 (folded (n-1073741824))) (bits64 (scalarY n))

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      phaseLaw ∧ ∀ x r : Word, Behavior (entryProgForBody program 0)
        { args := [word x, word r] }
        (.returned ⟨.bool (guard (signed x) (signed r)), ⟨[]⟩⟩) }

end Spec
