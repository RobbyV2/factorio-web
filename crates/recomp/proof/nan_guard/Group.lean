prelude
import Rt
/- Groups of FADD, FSUB, FMUL and FDIV of one width, as `chain` in sem/arithmetic.rs emits them: plain C operators, a test that some
results are numbers, and otherwise the operations of rt.h with Arm's NaN rules, or the plain ones where nothing sees the bits of a NaN. Only
the low lane; above it both sides write zeros. -/
noncomputable section
namespace Group
open Rt

inductive Op where | add | sub | mul | div

variable {w : Nat} (f : Fmt)

def Op.number (f : Fmt) : Op → Nat → Nat → Option Nat
  | .add => f.add? | .sub => f.sub? | .mul => f.mul? | .div => f.div?
def Op.index : Op → Nat | .add => 0 | .sub => 1 | .mul => 2 | .div => 3
-- the C operator, whose NaN the engine picks, and fadd, fsub, fmul, fdiv of rt.h, which are the instructions
def plain (op : Op) : BitVec w → BitVec w → BitVec w := lift2 fun a b => f.plain op.index (op.number f a b) a b
def exact (op : Op) : BitVec w → BitVec w → BitVec w := lift2 fun a b => Fmt.orNaN (op.number f a b) (f.nan a b b)

-- `tested`: the result is in the condition; `raw`: behind it the operator is the plain one too
structure Item where
  (op : Op) (d x y : Nat) (tested raw : Bool)

abbrev Regs (w : Nat) := Nat → BitVec w
def set {α : Type} (r : Nat → α) (d : Nat) (v : α) : Nat → α := fun i => bif i == d then v else r i

def run (g : Op → BitVec w → BitVec w → BitVec w) : List Item → Regs w → Regs w
  | [], r => r
  | i :: rest, r => run g rest (set r i.d (g i.op (r i.x) (r i.y)))

-- the operators, the operations of rt.h, and x == x, of one width
structure Fns (w : Nat) where
  (plain exact : Op → BitVec w → BitVec w → BitVec w) (same : BitVec w → Bool)
def fns : Fns w := ⟨plain f, exact f, fun v => f.eq v.toNat v.toNat⟩

-- every tested result equals itself; the conjunction as the C writes it, from the left
def passes (o : Fns w) : List Item → Regs w → Option Bool → Bool
  | [], _, b => b.getD true
  | i :: rest, r, b =>
    let v := o.plain i.op (r i.x) (r i.y)
    passes o rest (set r i.d v) (if i.tested then some (match b with | none => o.same v | some b => b && o.same v) else b)

-- what runs where a test fails
def slow (o : Fns w) : List Item → Regs w → Regs w
  | [], r => r
  | i :: rest, r => slow o rest (set r i.d ((if i.raw then o.plain else o.exact) i.op (r i.x) (r i.y)))

def text (o : Fns w) (l : List Item) (r : Regs w) : Regs w := if passes o l r none then run o.plain l r else slow o l r

-- whether a NaN in register d fails a test of l
def caught : List Item → Nat → Bool
  | [], _ => false
  | i :: rest, d => (i.x == d || i.y == d) && (i.tested || caught rest i.d) || i.d != d && caught rest d

-- no raw result fails a test
def allowed : List Item → Bool
  | [] => true
  | i :: rest => !(i.raw && (i.tested || caught rest i.d)) && allowed rest

-- the registers that may differ in the bits of a NaN after l, given those before it
def loose : List Item → (Nat → Bool) → Nat → Bool
  | [], s => s
  | i :: rest, s => loose rest (set s i.d (!((i.tested || caught rest i.d) && !s i.x && !s i.y)))

def Near (s : Bool) (x y : BitVec w) : Prop := x = y ∨ s = true ∧ f.isNaN x.toNat = true ∧ f.isNaN y.toNat = true

/-! The vector registers, of which a group reads and writes some -/
abbrev Bank := Nat → V128

-- the low lane of each, and registers ds written with a low lane and zeros above it
def low64 (c : Bank) : Regs 64 := fun i => lane 64 (c i) 0
def low32 (c : Bank) : Regs 32 := fun i => lane 32 (c i) 0
def put64 : List Nat → Regs 64 → Bank → Bank
  | [], _, c => c
  | d :: ds, g, c => put64 ds g (set c d (of64 (g d) 0#64))
def put32 : List Nat → Regs 32 → Bank → Bank
  | [], _, c => c
  | d :: ds, g, c => put32 ds g (set c d (of32 (g d) 0#32 0#32 0#32))

-- with the names the tool writes, which the ties below never open
def fns64 : Fns 64 where
  plain := fun | .add => plus64 | .sub => minus64 | .mul => times64 | .div => over64
  exact := fun | .add => fadd64 | .sub => fsub64 | .mul => fmul64 | .div => fdiv64
  same := fun v => feq64 v v
def fns32 : Fns 32 where
  plain := fun | .add => plus32 | .sub => minus32 | .mul => times32 | .div => over32
  exact := fun | .add => fadd32 | .sub => fsub32 | .mul => fmul32 | .div => fdiv32
  same := fun v => feq32 v v

-- registers l writes
def writes (l : List Item) (r : Nat) : Bool := l.any (·.d == r)

/- What a group does, c being the registers as the C has them and a the low lanes of the Arm registers. If they agree before it, but for the
bits of a NaN in the registers s, they agree after it, but for those in `loose l s`. A register it writes has zeros above its low lane, any
other stays. -/
def Agrees64 (group : Bank → Bank) (l : List Item) : Prop := ∀ (s : Nat → Bool) (c : Bank) (a : Regs 64),
  (∀ i, Near Fmt.D (s i) (low64 c i) (a i)) → ∀ i < 32,
    Near Fmt.D (loose l s i) (low64 (group c) i) (run (exact Fmt.D) l a i) ∧
    group c i = if writes l i then of64 (low64 (group c) i) 0#64 else c i
def Agrees32 (group : Bank → Bank) (l : List Item) : Prop := ∀ (s : Nat → Bool) (c : Bank) (a : Regs 32),
  (∀ i, Near Fmt.S (s i) (low32 c i) (a i)) → ∀ i < 32,
    Near Fmt.S (loose l s i) (low32 (group c) i) (run (exact Fmt.S) l a i) ∧
    group c i = if writes l i then of32 (low32 (group c) i) 0#32 0#32 0#32 else c i

/- What reads a register that is right only up to the bits of a NaN: comparisons, and conversions to an integer, also those with fraction bits,
which the C writes as a product with a power of two. They cannot tell one NaN from another. -/
def Alike (f : Fmt) (w : Nat) : Prop := ∀ (s t : Bool) (a a' b b' : BitVec w), Near f s a a' → Near f t b b' →
  (∀ k, cfcmp f a.toNat b.toNat k = cfcmp f a'.toNat b'.toNat k) ∧ ∀ lo hi, f.toInt lo hi a.toNat = f.toInt lo hi a'.toNat ∧
    ∀ k, f.toInt lo hi (plain f .mul a k).toNat = f.toInt lo hi (plain f .mul a' k).toNat

end Group
