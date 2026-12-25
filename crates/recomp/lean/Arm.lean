prelude
import Rt
/-
What the Arm Architecture Reference Manual says about the instructions behind the helpers of rt.h, after its pseudocode, with
FPCR = 0. A float is its bits, given as a number. Every finite value is a multiple of the smallest one, and `value` counts those.
-/
namespace Arm
open Rt

variable (f : Fmt)

/-! FPUnpack -/
def sign (x : Nat) : Bool := x / 2 ^ (f.man + f.exp) % 2 = 1
def exponent (x : Nat) : Nat := x / 2 ^ f.man % 2 ^ f.exp
def fraction (x : Nat) : Nat := x % 2 ^ f.man
def nan (x : Nat) : Bool := exponent f x = 2 ^ f.exp - 1 ∧ fraction f x ≠ 0
def quiet (x : Nat) : Bool := nan f x ∧ 2 ^ (f.man - 1) ≤ fraction f x
def signaling (x : Nat) : Bool := nan f x && !quiet f x
-- of an infinity: the same formula, which is above every finite value
def units (x : Nat) : Nat :=
  if exponent f x = 0 then fraction f x else (2 ^ f.man + fraction f x) * 2 ^ (exponent f x - 1)
def value (x : Nat) : Int := if sign f x then -units f x else units f x

def zero (s : Bool) : Nat := if s then 2 ^ (f.man + f.exp) else 0
def infinity (s : Bool) : Nat := zero f s + (2 ^ f.exp - 1) * 2 ^ f.man

-- FPProcessNaNs: the first signaling one made quiet, else the first quiet one
def process (a b : Nat) : Option Nat :=
  if signaling f a then some (a + 2 ^ (f.man - 1)) else if signaling f b then some (b + 2 ^ (f.man - 1))
  else if nan f a then some a else if nan f b then some b else none

def FPMax (a b : Nat) : Nat := (process f a b).getD
  (let r := if value f a > value f b then a else b
   if value f r = 0 then zero f (sign f a && sign f b) else r)
def FPMin (a b : Nat) : Nat := (process f a b).getD
  (let r := if value f a < value f b then a else b
   if value f r = 0 then zero f (sign f a || sign f b) else r)

-- a single quiet NaN counts as the infinity that loses
def FPMaxNum (a b : Nat) : Nat :=
  if quiet f a && !quiet f b then FPMax f (infinity f true) b
  else if !quiet f a && quiet f b then FPMax f a (infinity f true) else FPMax f a b
def FPMinNum (a b : Nat) : Nat :=
  if quiet f a && !quiet f b then FPMin f (infinity f false) b
  else if !quiet f a && quiet f b then FPMin f a (infinity f false) else FPMin f a b

-- FPToFixed toward zero, saturated to [lo, hi]. One is 2 ^ (2 ^ (exp - 1) + man - 2) units.
def FPToFixed (lo hi : Int) (a : Nat) : Int :=
  let v := if nan f a then 0 else value f a
  let one := 2 ^ (2 ^ (f.exp - 1) + f.man - 2)
  let down := v / one
  let r := if v % one ≠ 0 ∧ down < 0 then down + 1 else down
  if r > hi then hi else if r < lo then lo else r

/-! Flags: N, Z, C, V -/
structure Flags where
  (n z c v : Bool)
  deriving DecidableEq

def AddWithCarry {w : Nat} (x y : BitVec w) (carry : Bool) : Flags :=
  let unsigned := x.toNat + y.toNat + carry.toNat
  let signed := x.toInt + y.toInt + carry.toNat
  let r := BitVec.ofNat w unsigned
  ⟨r.msb, r = 0, r.toNat ≠ unsigned, r.toInt ≠ signed⟩

def FPCompare (a b : Nat) : Flags :=
  if nan f a || nan f b then ⟨false, false, true, true⟩
  else if value f a = value f b then ⟨false, true, true, false⟩
  else if value f a < value f b then ⟨true, false, false, false⟩
  else ⟨false, false, true, false⟩

def ConditionHolds (p : Flags) (k : Nat) : Bool :=
  let r := match k / 2 with
    | 0 => p.z | 1 => p.c | 2 => p.n | 3 => p.v | 4 => p.c && !p.z | 5 => p.n == p.v | 6 => p.n == p.v && !p.z | _ => true
  if k % 2 = 1 ∧ k ≠ 15 then !r else r

-- as rt.h keeps them
def pack (p : Flags) : U32 := Rt.flags p.n p.z p.c p.v

end Arm
