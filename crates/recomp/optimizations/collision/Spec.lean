prelude
import Access
import Selection

open Rt Selection
noncomputable section
namespace CollisionSeed

def loaded (m : Mem) (p : U64) : Mask :=
  ⟨ld128 m (at' p), ld128 m (at' p + 16#64), (ld8 m (at' p + 32#64)).setWidth 32, p⟩

def row (table : U64) (i : U16) : U64 :=
  table + (40#32 * i.setWidth 32).setWidth 64

def Free (m : Mem) (q : Mask) (p : U64) : Prop :=
  ∀ {L R : Type} (k : Bool → Step L R), blocks m q p k = k false

def Valid (m : Mem) (q : Mask) (table clear : U64) : Prop :=
  ∀ i, row table i = clear → Free m q (row table i)

end CollisionSeed
open CollisionSeed

def Spec.same : Prop :=
  (∀ (m : Mem) (q : Mask) (base : U64) (rotated : Bool),
    (rotated = false → inside m q.address 32 1 ∧ loaded m q.address = q) →
    Valid m q base (firstClear q base rotated)) ∧
  (∀ (m : Mem) (q : Mask) (base p : U64),
    blocks m q p (fun b => if b then .trap else .more) = (Step.more : Step Unit Unit) →
    Valid m q base p) ∧
  (∀ (L R : Type) (m : Mem) (q : Mask) (base e clear : U64), Valid m q base clear →
    ∀ k : Bool → Step L R,
      maskRow m base e (fun p => if p == clear then k false else blocks m q p k) =
        maskRow m base e (fun p => blocks m q p k))

noncomputable def Spec.specs := Access.specs Spec.same
