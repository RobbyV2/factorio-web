/- Lanes of vectors that `lanes` made -/
prelude
import Run
noncomputable section
namespace Rt

theorem lanes_bit {w t : Nat} (g : Nat → BitVec w) (hw : 0 < w) (n b : Nat) :
    ((List.range n).foldl (fun r i => r ||| (g i).setWidth t <<< (w * i)) 0 : BitVec t).getLsbD b =
      (decide (b < t) && decide (b < w * n) && (g (b / w)).getLsbD (b % w)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have dm := Nat.div_add_mod b w
    have ml := Nat.mod_lt b hw
    by_cases ht : b < t
    · rcases Nat.lt_trichotomy (b / w) n with h | h | h
      · have h1 : b < w * n := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hw).mp h
        have h2 : b < w * (n + 1) := Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (Nat.le_succ n))
        simp [h1, h2, ht]
      · subst h
        have h1 : ¬ b < w * (b / w) := by omega
        have h2 : b < w * (b / w + 1) := by rw [Nat.mul_succ]; omega
        have h3 : b - w * (b / w) = b % w := by omega
        simp only [h1, h2, h3, ht, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, Bool.and_true]
        rw [decide_eq_true (show b % w < t by omega), Bool.true_and]
      · have h1 : w * (n + 1) ≤ b := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hw).mp h
        have h2 : ¬ b < w * n := by have : w * n ≤ w * (n + 1) := Nat.mul_le_mul_left w (by omega); omega
        have h3 : w ≤ b - w * n := by rw [Nat.mul_succ] at h1; omega
        simp [h2, Nat.not_lt.mpr h1, BitVec.getLsbD_of_ge _ _ h3]
    · simp [ht]

theorem lane_lanes {w t : Nat} (g : Nat → BitVec w) (i : Nat) (h : w * (i + 1) ≤ w * (t / w)) (hw : 0 < w := by decide) : lane w (lanes w t g) i = g i := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e1 : (w * i + b) / w = i := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hb, Nat.add_zero]
  have e2 : (w * i + b) % w = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have l := Nat.mul_div_le t w
  rw [Nat.mul_succ] at h
  rw [lane, BitVec.getLsbD_extractLsb', lanes, lanes_bit g hw, e1, e2, decide_eq_true hb, decide_eq_true (show w * i + b < t by omega),
    decide_eq_true (show w * i + b < w * (t / w) by omega)]
  simp

theorem lane_map2 {w t : Nat} (g : BitVec w → BitVec w → BitVec w) (a b : BitVec t) (i : Nat) (h : w * (i + 1) ≤ w * (t / w)) (hw : 0 < w := by decide) :
    lane w (map2 w g a b) i = g (lane w a i) (lane w b i) := lane_lanes _ i h hw
theorem lane_map1 {w t : Nat} (g : BitVec w → BitVec w) (a : BitVec t) (i : Nat) (h : w * (i + 1) ≤ w * (t / w)) (hw : 0 < w := by decide) :
    lane w (map1 w g a) i = g (lane w a i) := lane_lanes _ i h hw
theorem lane_convert {w z t s : Nat} (g : BitVec w → BitVec z) (a : BitVec s) (i : Nat) (h : z * (i + 1) ≤ z * (t / z)) (hz : 0 < z := by decide) :
    lane z (convert w z t g a) i = g (lane w a i) := lane_lanes _ i h hz
theorem lane_splat {w t : Nat} (x : BitVec w) (i : Nat) (h : w * (i + 1) ≤ w * (t / w)) (hw : 0 < w := by decide) : lane w (splat t x) i = x :=
  lane_lanes _ i h hw
section
variable (g : U64 → U64 → U64) (a b : V128) (x : U64)
theorem lane_map2_0 : lane 64 (map2 64 g a b) 0 = g (lane 64 a 0) (lane 64 b 0) := lane_map2 g a b 0 (by decide)
theorem lane_map2_1 : lane 64 (map2 64 g a b) 1 = g (lane 64 a 1) (lane 64 b 1) := lane_map2 g a b 1 (by decide)
theorem lane_splat_0 : lane 64 (splat 128 x) 0 = x := lane_splat x 0 (by decide)
theorem lane_splat_1 : lane 64 (splat 128 x) 1 = x := lane_splat x 1 (by decide)
theorem lane_setLane_0 : lane 64 (setLane a 1 x) 0 = lane 64 a 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane, setLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
  simp [hi, show i < 128 by omega]
theorem lane_setLane_1 : lane 64 (setLane a 1 x) 1 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane, setLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, Nat.mul_one, Nat.add_sub_cancel_left]
  simp [hi, show i < 128 by omega, show 64 + i < 128 by omega, show ¬ 64 + i < 64 by omega]
end

-- lanes of 16 bits by their bytes
theorem lane16 (v : V128) (i : Nat) (h : i < 8) : lane 16 v i = lane 8 v (2 * i + 1) ++ lane 8 v (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  split
  · rename_i l; rw [decide_eq_true l, Bool.true_and]; congr 1; omega
  · rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem lane8_ld128 (m : Mem) (a : U64) (i : Nat) (h : i < 16) : lane 8 (ld128 m a) i = m.byte (a + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [lane, ld128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  split
  · rename_i l; exact ld64_bit m a i b (by omega) hb
  · rw [show 8 * i + b - 64 = 8 * (i - 8) + b by omega, ld64_bit m (a + 8) (i - 8) b (by omega) hb]
    congr 2; bv_omega

theorem at_id {a : U64} (h : wide = false → a.toNat < 2 ^ 32) : at' a = a := by
  unfold at'
  cases e : wide
  · rw [ite_eq_right (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (h e)]
  · rw [ite_eq_left rfl]
end Rt
