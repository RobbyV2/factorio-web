prelude
import Trusted.MirSemantics
import Lists

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Mask := BitVec 64
abbrev Step := Mask → Mask → Mask → Mask
abbrev Bank := Nat → Nat

noncomputable def word (x : Mask) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def marked (mask : Mask) (i : Nat) := mask.toNat.testBit i = true

-- At a fixed width, FCMP and float-to-integer conversion treat every NaN
-- alike. Keep every bit of a number, including its zero sign.
def numeric (nan : Nat → Bool) (x y : Nat) : Prop :=
  (if nan x then none else some x) = (if nan y then none else some y)

def agree (nan : Nat → Bool) (exact : Prop) (x y : Nat) : Prop :=
  numeric nan x y ∧ (exact → x = y)

-- Any finite path. Inclusion permits unions at joins and extra strict bits
-- where registers are published. Writes kill a whole register. Flags and
-- integer results stay exact. A conversion may read loosely and write an
-- exact result, even in place.
def region (step : Step) : Prop :=
  ∀ (n : Nat) (read write need : Nat → Mask) (loose raw : Nat → Bool),
    (∀ k, k < n →
      (∀ i, i < 64 → marked (step (need (k+1)) (write k) (if loose k then 0 else read k)) i →
        marked (need k) i) ∧
      (raw k = true → ∀ i, i < 64 → marked (write k) i → ¬marked (need (k+1)) i)) →
    ∀ (nan : Nat → Bool) (f s : Nat → Bank) (a b : Nat → Nat),
      (∀ i, i < 64 → agree nan (marked (need 0) i) (f 0 i) (s 0 i)) →
      (∀ k, k < n →
        (∀ i, i < 64 → ¬marked (write k) i →
          f (k+1) i = f k i ∧ s (k+1) i = s k i) ∧
        ((∀ i, i < 64 → marked (read k) i → agree nan (loose k = false) (f k i) (s k i)) →
          a k = b k ∧ ∀ i, i < 64 → marked (write k) i →
            agree nan (raw k = false) (f (k+1) i) (s (k+1) i))) →
      (∀ k, k < n → a k = b k) ∧
      ∀ k, k ≤ n → ∀ i, i < 64 → agree nan (marked (need k) i) (f k i) (s k i)

-- Forward graph, with a fresh bit per result. A loose node cannot
-- discharge an earlier strict sink, even if it consumes that result.
def graph (step : Step) (inputs result pending : Nat → Mask) (strict : Nat → Bool) (n : Nat) : Prop :=
  n ≤ 64 ∧ pending 0 = 0 ∧ ∀ k, k < n →
    pending (k+1) = (if strict k then step (pending k) (inputs k) (result k) else pending k) ∧
    (∀ i, i < 64 → (marked (result k) i ↔ i = k)) ∧
    (∀ i, i < 64 → marked (inputs k) i → i < k ∧ (strict k = true → strict i = true))

def clean (mask : Mask) (bad : Nat → Bool) : Prop :=
  ∀ i, i < 64 → marked mask i → bad i = false

def propagates (inputs : Nat → Mask) (strict : Nat → Bool) (n : Nat) (bad : Nat → Bool) : Prop :=
  ∀ k, k < n → strict k = true → bad k = false → clean (inputs k) bad

def complete (inputs : Nat → Mask) (strict : Nat → Bool) (n : Nat) (guard : Mask) : Prop :=
  ∀ bad, propagates inputs strict n bad →
    (clean guard bad ↔ ∀ k, k < n → strict k = true → bad k = false)

def replay (inputs : Nat → Mask) (strict : Nat → Bool) (n : Nat) (guard : Mask) : Prop :=
  ∀ (fast slow : Bank) (nan : Nat → Bool),
    propagates inputs strict n (fun i => nan (fast i)) →
    (∀ k, k < n → (∀ i, i < 64 → marked (inputs k) i →
      agree nan (strict k = true) (fast i) (slow i)) →
      numeric nan (fast k) (slow k)) →
    ∀ pass : Bool, (pass = true ↔ clean guard (fun i => nan (fast i))) →
    ∀ commit : Bank → Nat,
      (∀ a b, (∀ i, i < n → agree nan (strict i = true) (a i) (b i)) → commit a = commit b) →
      (if pass then commit fast else commit slow) = commit slow

inductive FloatKind where
  | number | quiet | signaling
  deriving BEq

-- Model of FMAXNM/FMINNM in rt.h given comparison and NaN classification.
-- x, y and results are raw bits. q and sign are the quiet and sign masks.
def minmax (maximum : Bool) (q : Nat) (a b : FloatKind) (x y : Nat) (lt gt eq : Bool) : Nat :=
  if (if maximum then gt else lt) then x
  else if (if maximum then lt else gt) then y
  else if eq then (if maximum then Nat.land x y else Nat.lor x y)
  else if a == .signaling then Nat.lor x q
  else if b == .signaling then Nat.lor y q
  else if a != .number && b == .number then y else x

-- Equal numbers have identical bits except for opposite signed zeros.
def extrema : Prop :=
  ∀ (maximum : Bool) (x y sign q : Nat),
    let ordered := minmax maximum q .number .number
    let tie := fun u v => ordered u v false false true
    let unordered := fun a b => minmax maximum q a b x y false false false
    ordered x y true false false = (if maximum then y else x) ∧
    ordered x y false true false = (if maximum then x else y) ∧
    tie x x = x ∧ tie sign 0 = (if maximum then 0 else sign) ∧
    tie 0 sign = (if maximum then 0 else sign) ∧
    ∀ a b : FloatKind, match a, b with
      | .number, .number => True
      | .signaling, _ => unordered a b = Nat.lor x q
      | _, .signaling => unordered a b = Nat.lor y q
      | .quiet, .number => unordered a b = y
      | _, .quiet => unordered a b = x

-- `Lists.groups`, which the translator writes: each group of float instructions in the C of this build agrees with its list. A list says of
-- every result whether the group tests it, and `sinks` chose those tests.
noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      extrema ∧ Lists.groups ∧ Group.Alike Rt.Fmt.D 64 ∧ Group.Alike Rt.Fmt.S 32 ∧ ∃ step : Step,
        (∀ p a r, Behavior (entryProgForBody program 0)
          { args := [word p, word a, word r] }
          (.returned ⟨word (step p a r), ⟨[]⟩⟩)) ∧
        region step ∧ ∀ inputs result pending strict n, graph step inputs result pending strict n →
          complete inputs strict n (pending n) ∧
          (∀ other, complete inputs strict n other →
            ∀ i, i < 64 → marked (pending n) i → marked other i) ∧
          replay inputs strict n (pending n) }

end Spec
