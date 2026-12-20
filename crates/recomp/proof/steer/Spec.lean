prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def reject (t d : Nat) := decide (t ≤ d)
def ceiling := 16383 * 65536
def unitScale := 0x3f70000000000000

-- Integer magnitudes of the signed, wrapped i32 displacement lanes.
structure Axis where
  mag : Nat
  neg : Bool

def cap (a : Axis) : Nat := if a.neg then 32768 else 32767
def clip (a : Axis) := if a.mag < cap a then a.mag else cap a
def sq (v : Nat) := v * v
def dot (x y : Axis) := (sq (clip x) + sq (clip y)) % 4294967296

-- Express distances in units of 2^-16. Each coordinate is scaled exactly
-- by 2^-8. Keep both rounded products and the separately rounded sum.
structure Rounding where
  op : Nat → Nat
  exact : ∀ n, n ≤ 9007199254740992 → op n = n
  mono : ∀ a b, a ≤ b → op a ≤ op b

def norm (r : Rounding) (x y : Axis) :=
  r.op (r.op (sq x.mag) + r.op (sq y.mag))

-- The caller supplies t = ceil(squared radius * 65536).
def guardLaw : Prop :=
  ∀ r x y t, t ≤ ceiling →
    dot x y < 4294967296 ∧ reject t (dot x y) = reject t (norm r x y)

-- A sample contains the ordered reads after the last callback. Samples
-- can vary arbitrarily. Only validated reads disjoint from the private
-- register writes are supplied. A stop represents an unsafe address or
-- the sentinel. Its token includes the guest continuation and cursor.
structure Sample where
  node : Nat
  item : Nat
  x : Axis
  y : Axis
  sx : Nat
  sy : Nat

inductive Read where
  | stop (token : Nat)
  | slot (p : Sample)

-- Live projection of x24, v0 and v1. Other registers stay unchanged.
structure Registers where
  item : Nat
  distance : Nat
  sx : Nat
  sy : Nat

structure Held where
  item : Nat
  x : Axis
  y : Axis

def publish (r : Rounding) (p : Sample) : Registers :=
  ⟨p.item, norm r p.x p.y, p.sx, p.sy⟩

def flush (r : Rounding) (s : Registers) (h : Option Held) : Registers :=
  match h with
  | none => s
  | some a => ⟨a.item, norm r a.x a.y, unitScale, unitScale⟩

structure Result where
  reads : List Read
  bank : Registers
  resume : Option Read

def push (e : Read) (out : Result) : Result := ⟨e :: out.reads, out.bank, out.resume⟩
def stopAt (e : Read) (s : Registers) : Result := ⟨[e],s,some e⟩
def exactScale (p : Sample) :=
  decide (p.sx = unitScale) && decide (p.sy = unitScale)

-- On a scale mismatch or a pass, resume the strict calculation from the
-- current raw inputs with the preceding reject's register bank restored.
noncomputable def scalar (r : Rounding) (t : Nat) (xs : List Read) : Registers → Result :=
  List.rec (motive := fun _ => Registers → Result)
    (fun s => ⟨[],s,none⟩)
    (fun e _ more s => match e with
      | .stop _ => stopAt e s
      | .slot p =>
        if exactScale p && reject t (norm r p.x p.y)
        then push e (more (publish r p)) else stopAt e s) xs

noncomputable def batch (r : Rounding) (t : Nat) (s : Registers) (xs : List Read) : Option Held → Result :=
  List.rec (motive := fun _ => Option Held → Result)
    (fun h => ⟨[],flush r s h,none⟩)
    (fun e _ more h => match e with
      | .stop _ => stopAt e (flush r s h)
      | .slot p =>
        if exactScale p && reject t (dot p.x p.y)
        then push e (more (some ⟨p.item,p.x,p.y⟩)) else stopAt e (flush r s h)) xs

def runLaw : Prop :=
  ∀ r t s xs, t ≤ ceiling → batch r t s xs none = scalar r t xs s

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      (guardLaw ∧ runLaw) ∧ ∀ x y : Word, Behavior (entryProgForBody program 0)
        { args := [word x, word y] }
        (.returned ⟨.bool (reject x.toNat y.toNat), ⟨[]⟩⟩) }

end Spec
