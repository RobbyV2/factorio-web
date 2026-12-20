prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def step (x right : Nat) := decide (x < right) && decide (x % 32 < 31)

-- Coordinates x and right are ordered by flipping the sign bit of guest i32.
-- The getter uses a matching page tag and an unchanged y coordinate. Its
-- range check is constant within each 32-wide chunk. The query, page and
-- table ranges are readable and disjoint from private Ctx and stack data.
abbrev Id := Fin 65536

structure Mask where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

structure Input where
  page : Nat
  y : Nat
  left : Nat
  right : Nat
  -- Stable Ctx words used to save the getter's frame.
  x29 : Nat
  x30 : Nat
  x22 : Nat
  x21 : Nat
  x20 : Nat
  -- An independent snapshot for each x allows the reads to vary by step.
  tile : Nat → Nat → Id
  query : Nat → Mask
  table : Nat → Id → Mask

def addr (w : Input) (x : Nat) :=
  w.page + 32 + 3 * (w.y % 32) + 96 * (x % 32)

def raw (x : Nat) := Nat.xor x 0x80000000
def pos (w : Input) (x : Nat) := w.y * 2^32 + raw x

structure Sample where
  id : Id
  data : Mask
  lo : Nat
  hi : Nat

def combine (id : Id) (q t : Mask) : Sample :=
  ⟨id,t,Nat.lor (Nat.land q.a t.a) (Nat.land q.c t.c),
        Nat.lor (Nat.land q.b t.b) (Nat.land q.d t.d)⟩

def readTile (w : Input) (x p : Nat) : Sample :=
  let id := w.tile x p
  combine id (w.query x) (w.table x id)

def overlap (t : Sample) := Nat.lor t.lo t.hi

-- Projection at the branch before testing the final overlap. Other fields
-- are immutable across a hit. The previous clear result is still in Ctx.
structure State where
  x : Nat
  ptr : Nat
  current : Sample
  -- The getter writes three 16-byte pairs into the caller's private stack.
  stack16 : Nat × Nat
  stack32 : Nat × Nat
  stack48 : Nat × Nat
  x1 : Nat
  x8 : Nat
  x9 : Nat
  x10 : Nat
  x11 : Nat
  x19 : Nat
  x26 : Nat
  x28 : Id
  v0 : Nat
  v1 : Nat × Nat
  v23 : Mask

def scalar (w : Input) (s : State) : State :=
  let x := s.x + 1
  let base := addr w x
  let xy := pos w x
  ⟨x,base,readTile w x base,(w.x29,w.x30),(w.x22,w.x21),(w.x20,xy),
    xy,base - 32,3*(w.y%32),w.y%32,w.left + 2^32,xy,raw x,
    s.current.id,overlap s.current,(s.current.hi,s.current.lo),s.current.data⟩

-- Each move must precede both boundaries and follow a clear tile. The
-- conclusion identifies the first blocked tile or the last clear tile.
inductive Walk (w : Input) : State → State → Prop where
  | stop (s : State) :
      (overlap s.current = 0 → s.x+1 ≤ w.right → (s.x+1)/32 ≠ s.x/32) →
      Walk w s s
  | move (s out : State) :
      overlap s.current = 0 → s.x+1 ≤ w.right → (s.x+1)/32 = s.x/32 →
      (scalar w s).ptr + 2 ≤ w.page + 3104 →
      (scalar w s).current.id.val * 32 + 32 ≤ 2097152 →
      Walk w (scalar w s) out → Walk w s out

def publish (w : Input) (x p : Nat) (prev now : Sample) : State :=
  let xy := pos w x
  ⟨x,p,now,(w.x29,w.x30),(w.x22,w.x21),(w.x20,xy),
    xy,p - 32,3*(w.y%32),w.y%32,w.left + 2^32,xy,raw x,prev.id,0,(0,0),prev.data⟩

-- A run starts immediately after a clear tile. One hit is already legal.
-- Fuel bounds the executable model. Returning none is a failure.
def batch (w : Input) (n : Nat) : Nat → Nat → Sample → Option State :=
  Nat.rec (motive := fun _ => Nat → Nat → Sample → Option State)
    (fun _ _ _ => none) (fun _ more x p prev =>
      let now := readTile w (x+1) (p+96)
      if decide (overlap now = 0) && step (x+1) w.right then
        more (x+1) (p+96) now
      else some (publish w (x+1) (p+96) prev now)) n

def runLaw : Prop :=
  ∀ w, ∀ s : State, s.ptr = addr w s.x →
    overlap s.current = 0 → step s.x w.right = true →
    ∃ out, batch w 31 s.x s.ptr s.current = some out ∧ Walk w s out

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      runLaw ∧ ∀ x r : Word, Behavior (entryProgForBody program 0)
        { args := [word x, word r] }
        (.returned ⟨.bool (step x.toNat r.toNat), ⟨[]⟩⟩) }

end Spec
