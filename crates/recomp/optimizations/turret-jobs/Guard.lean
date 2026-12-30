prelude
import Twin
import Spec

noncomputable section
open Rt Jobs
namespace Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem fits_iff (m : Mem) (a n : U64) :
    fits m a n = true ↔ 0 < n.toNat ∧ 0 < a.toNat ∧ a.toNat + n.toNat ≤ m.size.toNat * 65536 := by
  have := (size_le m).2.1
  have ha := a.isLt
  have hn := n.isLt
  simp only [fits, Jobs.readable, Bool.and_eq_true, BitVec.ult, decide_eq_true_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_sub, show (1#64).toNat = 1 by rfl]
  omega

theorem range {m : Mem} {a n : U64} (h : fits m a n = true) (off len : Nat)
    (span : off + len ≤ n.toNat) (pos : 0 < len) : inside m a off len = true ∧ at' a = a := by
  obtain ⟨_, _, bound⟩ := (fits_iff m a n).mp h
  exact in_size (by omega) pos

theorem checked {m : Mem} {a n : U64} (h : ¬(!fits m a n) = true) (off len : Nat)
    (span : off + len ≤ n.toNat := by decide) (pos : 0 < len := by decide) :
    ¬(!inside m a off len) = true := by
  have ok : fits m a n = true := by simpa using h
  simpa using (range ok off len span pos).1

theorem readCode (c : Ctx) (m : Mem) :
    New.entry c m = select c m (Old.entry c m) (original c m) .trap := by rfl

private theorem test {p : Prop} [Decidable p] {r y n : Step L R} {b : Bool}
    (e : ¬p → r = if b then y else n) :
    (if p then n else r) = if (if p then false else b) then y else n := by
  by_cases h : p
  · simp [h]
  · simpa [h] using e h

private theorem load {p : Prop} [Decidable p] {r y n : Step L R} {b : Bool}
    (h : ¬p) (e : r = if b then y else n) :
    (if p then Step.trap else r) = if (if p then false else b) then y else n := by
  simpa [h] using e

theorem gate (c : Ctx) (m : Mem) :
    New.entry c m = if chosen c m then Old.entry c m else original c m := by
  rw [readCode]
  apply test; intro _
  apply test; intro pair
  apply load (checked pair 8 8)
  apply test; intro refs
  simp only [Bool.or_eq_true, not_or] at refs
  apply load (checked refs.1.2 0 8)
  apply load (checked refs.2 0 8)
  apply test; intro runner
  apply load (checked runner 24 4)
  apply test; intro context
  simp only [Bool.or_eq_true, not_or] at context
  apply load (checked context.2 576 8)
  apply load (checked runner 0 8)
  apply test; intro config
  apply load (checked config 11400 1)
  apply test; intro map
  simp only [Bool.or_eq_true, not_or] at map
  apply load (checked pair 0 8)
  apply test; intro list
  apply load (checked list 0 8)
  apply test; intro manager
  apply load (checked map.2 360 8)
  apply test; intro _
  apply load (checked manager 0 8)
  apply test; intro table
  apply load (checked table 0 8)
  apply test; intro _
  apply load (checked table 8 8)
  apply test; intro _
  apply load (checked table 16 8)
  apply test; intro _
  rfl

private theorem passed {p : Prop} [Decidable p] {b : Bool} (h : (if p then false else b) = true) :
    ¬p ∧ b = true := by split at h <;> simp_all

theorem valid (c : Ctx) (m : Mem) (h : chosen c m = true) :
    ld64 m (at' c.x1 + 8) = 1 ∧ automatic m ∧ turret c m := by
  obtain ⟨site, h⟩ := passed h
  obtain ⟨refs, h⟩ := passed (passed (passed h).2).2
  iterate 4 have h := (passed h).2
  obtain ⟨runner, h⟩ := passed h
  obtain ⟨config, h⟩ := passed (passed (passed h).2).2
  obtain ⟨setting, h⟩ := passed (passed h).2
  iterate 5 have h := (passed h).2
  obtain ⟨owner, h⟩ := passed h
  iterate 3 have h := (passed h).2
  obtain ⟨prepare, h⟩ := passed h
  obtain ⟨update, h⟩ := passed (passed h).2
  have finish := (passed (passed h).2).1
  simp only [Bool.or_eq_true, not_or] at refs runner setting
  exact ⟨by simpa using refs.1.1,
    ⟨by simpa using runner.2, by simpa using config, by simpa using setting.1⟩,
    ⟨by simpa using site, by simpa using runner.1, by simpa using owner,
     by simpa using prepare, by simpa using update, by simpa using finish⟩⟩

theorem selected (c : Ctx) (m : Mem) (h : chosen c m = true) :
    New.entry c m = Old.entry c m ∧ ld64 m (at' c.x1 + 8) = 1 :=
  ⟨by rw [gate, ite_eq_left h], (valid c m h).1⟩

theorem settings (c : Ctx) (m : Mem) (h : ¬automatic m) : New.entry c m = original c m := by
  rw [gate, ite_eq_right (fun t => h (valid c m t).2.1)]

theorem target (c : Ctx) (m : Mem) (h : chosen c m = true) : turret c m := (valid c m h).2.2

end Bounds
