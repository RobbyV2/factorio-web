prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64

noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def pair (p a b c d : Word) := decide (p.toNat = 0 ∧ a.toNat = 0 ∧
  b.toNat = 0 ∧ c.toNat = 0 ∧ d.toNat = 0)

def insert (i o : Word) := decide (i.toNat = 0 ∧ o.toNat = 0)

-- One contiguous record range, disjoint from the private stack and Ctx.
-- No callbacks or observers between the entry and the scalar handoff.
-- The projection omits unchanged fields, including the last 8 bytes of
-- each record, Ctx.x8, and the bottom 8 bytes of the private call frame.
inductive Pass where
  | partition (pivotId : Word)
  | insertion

structure Input where
  pass : Pass
  lo : Nat
  hi : Nat
  lr : Nat
  fp : Nat
  saved19 : Nat

structure Payload where
  bits : Word
  owner : Word

def blank : Payload := ⟨0,0⟩
def itemId (a : Payload) := BitVec.ofNat 64 ((a.bits.toNat / 2^32) % 65536)

abbrev Memory := Nat → Payload
def put (m : Memory) (p : Nat) (v : Payload) : Memory :=
  fun q => if p = q then v else m q

-- Partition uses x23 and the exclusive right edge x22.
-- Insertion uses x22 and the remaining byte count x20.
structure Cursor where
  p : Nat
  r : Nat

def advance (c : Cursor) : Cursor := ⟨c.p+24,c.r-24⟩

-- The bounds check precedes loading even the first rejected candidate.
def readable (w : Input) (c : Cursor) : Prop :=
  match w.pass with
  | .partition _ => 48 ≤ c.r-c.p →
      w.lo ≤ c.p ∧ c.p + 24 ≤ c.r-24 ∧ c.r-24 + 16 ≤ w.hi
  | .insertion => 24 ≤ c.r → w.lo ≤ c.p ∧ c.p + 16 ≤ w.hi

-- At this budget the scan must reach a rejected record or the boundary.
def enough (w : Input) (c : Cursor) (n : Nat) : Prop :=
  match w.pass with
  | .partition _ => c.r-c.p < 48*(n+1)
  | .insertion => c.r < 24*(n+1)

def inside (w : Input) (c : Cursor) : Prop :=
  w.lo ≤ c.p ∧ match w.pass with
    | .partition _ => c.p ≤ c.r ∧ c.r ≤ w.hi
    | .insertion => c.p + c.r ≤ w.hi

-- Spill at offsets 8,16,24,32,40. Insertion also writes 48 and 56.
-- fa and fb determine NZCV by 64-bit subtraction in both loops.
structure Frame where
  scratch : Payload
  pad : Nat
  fp : Nat
  lr : Nat
  extra : Option (Nat × Nat)

inductive Registers where
  | swap (x0 x1 x8 x9 x27 x30 fa fb : Nat)
      (c0 c1 c9 c10 c11 c12 c13 c14 c15 c22 c23 c27 c30 : Nat)
  | insert (x0 x30 fa fb : Nat)
      (c0 c9 c10 c11 c20 c22 c30 : Nat) (exit : Bool)

structure State where
  cursor : Cursor
  mem : Memory
  frame : Frame
  regs : Registers

-- Scalar fragments are used only under Eligible. Nonempty or overlapping
-- pairs, nonzero insertion IDs and nonnull owners go to the original path.
def Eligible (w : Input) (s : State) : Prop :=
  match w.pass with
  | .partition pivot => s.cursor.p + 48 ≤ s.cursor.r ∧ pivot.toNat = 0 ∧
      s.mem s.cursor.p = blank ∧ s.mem (s.cursor.r-24) = blank
  | .insertion => 24 ≤ s.cursor.r ∧
      (itemId (s.mem s.cursor.p)).toNat = 0 ∧ (s.mem s.cursor.p).owner.toNat = 0

def scalar (w : Input) (s : State) : State :=
  let p := s.cursor.p
  let r := s.cursor.r
  let a := s.mem p
  let hole := put s.mem p blank
  match w.pass with
  | .partition pivot =>
    let q := r-24
    let moved := put (put hole p (hole q)) q (hole p)
    let tmp := moved q
    let id := (itemId a).toNat
    ⟨⟨p+24,q⟩,put moved q a,⟨tmp,0,w.fp,w.lr,none⟩,
      .swap p q pivot.toNat id p w.lr p q
        p q id id ((a.bits.toNat / 2^48) % 256) a.owner.toNat (a.bits.toNat / 2^56)
        (tmp.bits.toNat % 2^32) (tmp.bits.toNat / 2^32) q p p w.lr⟩
  | .insertion =>
    let tmp := hole p
    let exit := decide (r = 24)
    ⟨⟨p+24,r-24⟩,put hole p a,⟨tmp,0,w.fp,w.lr,some (r,w.saved19)⟩,
      .insert p w.lr r 24 tmp.owner.toNat ((tmp.bits.toNat / 2^48) % 256)
        (tmp.bits.toNat / 2^56) 0 (if exit then r-24 else r) (p+24) w.lr exit⟩

inductive Walk (w : Input) : Nat → State → State → Prop where
  | limit (s : State) : Walk w 0 s s
  | stop (s : State) (n : Nat) : readable w s.cursor → ¬ Eligible w s → Walk w (n+1) s s
  | move (s t : State) (n : Nat) : readable w s.cursor →
      Eligible w s → inside w (scalar w s).cursor →
      Walk w n (scalar w s) t → Walk w (n+1) s t

def take (w : Input) (m : Memory) (c : Cursor) :=
  match w.pass with
  | .partition pivot =>
    if 48 ≤ c.r-c.p then
      let a := m c.p
      let b := m (c.r-24)
      pair pivot a.bits a.owner b.bits b.owner
    else false
  | .insertion =>
    if 24 ≤ c.r then insert (itemId (m c.p)) (m c.p).owner else false

-- Only the cursors move during the scan. No step means no publication.
def scan (w : Input) (m : Memory) (fuel : Nat) : Cursor → Option Cursor :=
  Nat.rec (motive := fun _ => Cursor → Option Cursor) (fun _ => none)
    (fun _ more c =>
      if take w m c then (more (advance c)).or (some (advance c)) else none) fuel

def publish (w : Input) (m : Memory) (c : Cursor) : State :=
  let last := c.p-24
  match w.pass with
  | .partition _ =>
    ⟨c,m,⟨blank,0,w.fp,w.lr,none⟩,
      .swap last c.r 0 0 last w.lr last c.r
        last c.r 0 0 0 0 0 0 0 c.r last last w.lr⟩
  | .insertion =>
    let before := c.r+24
    ⟨c,m,⟨blank,0,w.fp,w.lr,some (before,w.saved19)⟩,
      .insert last w.lr before 24 0 0 0 0 (if c.r=0 then 0 else before)
        c.p w.lr (decide (c.r=0))⟩

def batch (w : Input) (s : State) (n : Nat) :=
  match scan w s.mem n s.cursor with
  | none => s
  | some out => publish w s.mem out

def runLaw : Prop :=
  ∀ w s n, inside w s.cursor →
    let out := batch w s n
    Walk w n s out ∧ out.mem = s.mem ∧ inside w out.cursor ∧
    (enough w s.cursor n → ¬ Eligible w out)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program => runLaw ∧
      (∀ p a b c d : Word, Behavior (entryProgForBody program 0)
        { args := [word p, word a, word b, word c, word d] }
        (.returned ⟨.bool (pair p a b c d), ⟨[]⟩⟩)) ∧
      (∀ i o : Word, Behavior (entryProgForBody program 1)
        { args := [word i, word o] }
        (.returned ⟨.bool (insert i o), ⟨[]⟩⟩)) }

end Spec
