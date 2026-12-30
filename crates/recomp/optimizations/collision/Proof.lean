prelude
import Expected
import Accessed
import Spec
open Rt Selection
noncomputable section
namespace CollisionSeed

theorem prefixRead {m : Mem} {p : U64} {off n suboff count : Nat}
    (safe : inside m p off n) (bound : suboff + count ≤ off + n) :
    inside m p suboff count = true := by
  simp only [inside, decide_eq_true_eq] at safe ⊢
  omega

theorem sentinel (base : U64) (i : U16) : row base i ≠ base - 1#64 := by
  intro h
  unfold row at h
  generalize (40#32 * i.setWidth 32) = offset at h
  have n := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_sub,
    show (1#64).toNat = 1 by decide] at n
  have a := base.isLt
  have b := offset.isLt
  omega

theorem repeated (m : Mem) (p : U64) (safe : inside m p 32 1)
    (off : (loaded m p).flags &&& 1#32 = 0#32) : Free m (loaded m p) p := by
  intro L R k
  have lo := prefixRead safe (suboff := 0) (count := 16) (by decide)
  have hi := prefixRead safe (suboff := 16) (count := 16) (by decide)
  simp only [loaded] at off
  simp [blocks, overlaps, loaded, pick, safe, lo, hi, off]

theorem initial (m : Mem) (q : Mask) (base : U64) (rotated : Bool)
    (live : rotated = false → inside m q.address 32 1 ∧ loaded m q.address = q) :
    Valid m q base (firstClear q base rotated) := by
  intro i eq
  cases rotated
  · by_cases h : q.flags &&& 1#32 = 0#32
    · have addr : row base i = q.address := by simpa [firstClear, h] using eq
      have ok := live rfl
      have bit : (loaded m q.address).flags &&& 1#32 = 0#32 := by rw [ok.2, h]
      rw [addr]
      simpa only [ok.2] using repeated m q.address ok.1 bit
    · exact False.elim (sentinel base i (by simpa [firstClear, h] using eq))
  · exact False.elim (sentinel base i (by simpa [firstClear] using eq))

theorem through {L R : Type} (m : Mem) (q : Mask) (p : U64)
    (f : Bool → Step Unit Unit) (g : Bool → Step L R)
    (rel : Step Unit Unit → Step L R → Prop)
    (htrap : rel .trap .trap) (ok : ∀ b, rel (f b) (g b)) :
    rel (blocks m q p f) (blocks m q p g) := by
  simp only [blocks, overlaps, pick]
  repeat' first | exact htrap | exact ok _ | contradiction | split

theorem remembered {m : Mem} {q : Mask} {base p : U64}
    (h : blocks m q p (fun b => if b then .trap else .more) = (Step.more : Step Unit Unit)) :
    Valid m q base p := by
  intro i eq L R k
  rw [eq]
  exact through m q p (fun b => if b then .trap else .more) k
    (fun x y => x = .more → y = k false)
    (by intro bad; contradiction) (by intro b; cases b <;> simp) h

theorem step {L R : Type} (m : Mem) (q : Mask) (base e clear : U64) (ok : Valid m q base clear)
    (k : Bool → Step L R) :
    maskRow m base e (fun p => if p == clear then k false else blocks m q p k) =
      maskRow m base e (fun p => blocks m q p k) := by
  simp only [maskRow]
  split
  · rfl
  split
  · rename_i h
    exact (ok (ld16 m (at' e + 108#64)) (beq_iff_eq.mp h) k).symm
  · rfl

end CollisionSeed

theorem Proof.same : Spec.same :=
  ⟨CollisionSeed.initial, @CollisionSeed.remembered, @CollisionSeed.step⟩

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
