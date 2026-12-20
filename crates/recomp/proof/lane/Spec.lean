prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, true, bvZeroExtend 128 x⟩
noncomputable def signed (x : Word) : Int :=
  decodeScalar ⟨.i64, true, bvZeroExtend 128 x⟩

def guard (axis bound : Int) := decide (axis ≤ bound)

abbrev N := 4294967296
abbrev M := 18446744073709551616
abbrev U32 := Fin N

-- Signed positions are biased by 2^31. Adding an unsigned delta and taking
-- the low word therefore gives the new biased position even on overflow.
def value (n : Nat) := Int.subNatNat n 2147483648
def bits (n : Nat) := (n + 2147483648) % N
def add (x d : Nat) := (x + d) % N

structure Input where
  base : Fin M
  head : U32
  cap : U32
  index : U32
  stop : U32
  bound : U32
  -- Each barrier/load observes its own snapshot. A failed read traps.
  read : Nat → Nat → Option U32

structure Live where
  x3 : Nat
  x11 : Nat
  x16 : Nat
  x17 : Nat
  x21 : Nat
  x22 : Nat

-- Every load, including the terminal or faulting load, appears in order.
structure Trace where
  reads : List Nat
  live : Option Live

def prepend (p : Nat) (t : Trace) : Trace := ⟨p :: t.reads, t.live⟩
def logical (w : Input) (n : Nat) := add w.index.val n
def raw (w : Input) (n : Nat) := add w.head.val (logical w n)
def physical (w : Input) (n : Nat) :=
  let r := raw w n
  r - (if r < w.cap.val then 0 else w.cap.val)
def address (w : Input) (n : Nat) := (w.base.val + 32 * physical w n) % M

-- Handoff is at the first failed position test, logical end, capacity
-- boundary, or 32-bit raw-index wrap.
def terminal (w : Input) (n y : Nat) : Prop :=
  y + 64 ≤ w.bound.val → add (logical w n) 1 = w.stop.val ∨
    raw w n + 1 = w.cap.val ∨ raw w n + 1 = N

-- Scalar execution from L_191aa70. A successful read must reach L_191aaec
-- directly. An internal transition must then take both original branches
-- back to the next slot. No register publication or memory store intervenes.
inductive Walk (w : Input) : Nat → Nat → Trace → Prop where
  | fault (n x : Nat) : w.read n (address w n) = none →
      Walk w n x ⟨[address w n],none⟩
  | done (n x : Nat) (d : U32) :
      w.read n (address w n) = some d → add x 64 ≤ w.bound.val →
      terminal w n (add x d.val) →
      Walk w n x ⟨[address w n],some ⟨d.val,bits x,physical w n,
        add (bits x) 64,logical w n,add (bits x) d.val⟩⟩
  | move (n x : Nat) (d : U32) (t : Trace) :
      w.read n (address w n) = some d → add x 64 ≤ w.bound.val →
      add x d.val ≤ w.bound.val → add (logical w n) 1 ≠ w.stop.val →
      Walk w (n+1) (add x d.val) t → Walk w n x (prepend (address w n) t)

-- Unsigned final offsets, including the full 2^32-slot run.
def first (w : Input) :=
  let r := add w.head.val w.index.val
  if r < w.cap.val then r else r - w.cap.val
def edge (w : Input) :=
  let r := add w.head.val w.index.val
  (if r < w.cap.val then w.cap.val else N) - (r+1)
def untilStop (w : Input) := (w.stop.val + (N - (w.index.val+1))) % N
def cutoff (w : Input) := if edge w < untilStop w then edge w else untilStop w

def beginPtr (w : Input) := (w.base.val + 32 * first w) % M
def lastPtr (w : Input) := (beginPtr w + 32 * cutoff w) % M
def distance (a b : Nat) := (a + (M-b)) % M
def recover (w : Input) (p x : Nat) (d : U32) : Live :=
  let k := distance p (beginPtr w) / 32
  ⟨d.val,bits x,add (first w) k,bits (add x 64),
    add w.index.val k,bits (add x d.val)⟩

-- k slots left in a four-slot group. The checked tail can never satisfy
-- the 128-byte test again. Even within a group the signed test is per load.
def group (w : Input) (p k : Nat) :=
  if k = 0 then (if 128 ≤ distance (lastPtr w) p then 4 else 0) else k
def slot (w : Input) (more : Nat → Nat → Nat → Nat → Option Trace)
    (n p x k : Nat) : Option Trace :=
  let g := group w p k
  match w.read n p with
  | none => some ⟨[p],none⟩
  | some d =>
    let y := add x d.val
    if y ≤ w.bound.val - 64 ∧ (g ≠ 0 ∨ p ≠ lastPtr w) then
      (more (n+1) ((p+32)%M) y (g-1)).map (prepend p)
    else some ⟨[p],some (recover w p x d)⟩

def batch (w : Input) (fuel : Nat) : Nat → Nat → Nat → Nat → Option Trace :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Option Trace)
    (fun _ _ _ _ => none) (fun _ more => slot w more) fuel

def runLaw : Prop :=
  ∀ w : Input, ∀ x : U32, guard (value x.val + 64) (value w.bound.val) = true →
    64 ≤ w.bound.val ∧ ∃ t, batch w (cutoff w+1) 0 (beginPtr w) x.val 0 = some t ∧
      Walk w 0 x.val t

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      runLaw ∧ ∀ x r : Word, Behavior (entryProgForBody program 0)
        { args := [word x, word r] }
        (.returned ⟨.bool (guard (signed x) (signed r)), ⟨[]⟩⟩) }

end Spec
