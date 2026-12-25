/- Multiples of 2^-32 below 2^34 as doubles: their sums, differences and magnitudes are exact -/
prelude
import Arith
noncomputable section
namespace Rt.Fmt

theorem log2_shift {m : Nat} (h : m ≠ 0) (j : Nat) : (m * 2 ^ j).log2 = m.log2 + j := by
  have p := Nat.two_pow_pos j
  have n : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero h (by omega)
  refine (Nat.log2_eq_iff n).mpr ⟨?_, ?_⟩
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le h)
  · rw [show m.log2 + j + 1 = m.log2 + 1 + j by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self p

-- zeros at the end of the digits do not count
theorem round_shift {m : Nat} (hm : m < 2 ^ 53) (j : Nat) {e : Int} (h : -1074 ≤ e + j) : D.round false (m * 2 ^ j) e = D.round false m (e + j) := by
  by_cases z : m = 0
  · have r0 (e : Int) : D.round false 0 e = 0 := rfl
    subst z; rw [Nat.zero_mul, r0, r0]
  · have n : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero z (Nat.ne_of_gt (Nat.two_pow_pos j))
    have l : m.log2 < 53 := (Nat.log2_lt z).mpr hm
    unfold Fmt.round
    rw [ite_eq_right z, ite_eq_right n, log2_shift z]
    simp only [low_D, show D.man = 52 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul]
    rw [show e + ((m.log2 + j : Nat) : Int) - (52 : Nat) = e + j + (m.log2 : Nat) - (52 : Nat) by omega]
    generalize hq : Max.max (e + (j : Int) + (m.log2 : Nat) - (52 : Nat)) (-1074) = q
    have hq' : q ≤ e + j := by omega
    rw [ite_eq_left hq']
    by_cases c : q ≤ e
    · rw [ite_eq_left c, Nat.mul_assoc, ← Nat.pow_add, show j + (e - q).toNat = (e + j - q).toNat by omega]
    · have hd : (q - e).toNat + (e + j - q).toNat = j := by omega
      have dv : m * 2 ^ j = m * 2 ^ (e + j - q).toNat * 2 ^ (q - e).toNat := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm, hd]
      have p := Nat.two_pow_pos (q - e).toNat
      have p' := Nat.two_pow_pos ((q - e).toNat - 1)
      rw [ite_eq_right c, dv, Nat.mul_mod_left, Nat.mul_div_cancel _ p, ite_eq_right (by omega)]

def unit (m : Nat) : Nat := D.round false m (-32)
def enc (z : Int) : Nat := D.signed (decide (z < 0)) (unit z.natAbs)

theorem unit_val {m : Nat} (h : m < 2 ^ 35) : val (unit m) = m * 2 ^ 1042 ∧ unit m < top := round_exact (by omega) 1042 (by decide) (by decide)
theorem unit_ex {m : Nat} (h : m < 2 ^ 35) : D.ex (unit m) ≤ -32 := by
  obtain ⟨v, l⟩ := unit_val h
  have ms := mag_small (x := unit m) (by omega)
  rw [val_eq, ms] at v
  unfold Fmt.ex; rw [ms, low_D, Nat.shiftRight_eq_div_pow, show D.man = 52 from rfl]
  have p : (2 : Nat) ^ 1042 = 2 ^ 990 * 2 ^ 52 := by rw [← Nat.pow_add]
  split at v
  · omega
  · rename_i k
    generalize unit m / 2 ^ 52 = q at *
    by_cases c : q ≤ 1026
    · omega
    · exfalso
      have a : 2 ^ 52 * 2 ^ 1026 ≤ (unit m % 2 ^ 52 + 2 ^ 52) * 2 ^ (q - 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [v] at a
      have b : m * 2 ^ 1042 < 2 ^ 35 * 2 ^ 1042 := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at a b
      have : (2 : Nat) ^ (35 + 1042) ≤ 2 ^ (52 + 1026) := Nat.pow_le_pow_right (by decide) (by decide)
      omega
-- the digits over any smaller exponent
theorem unit_digits {m : Nat} (h : m < 2 ^ 35) {l : Int} (a : l ≤ D.ex (unit m)) (b : -1074 ≤ l) :
    D.sig (unit m) <<< (D.ex (unit m) - l).toNat = m * 2 ^ (-32 - l).toNat := by
  have v := (unit_val h).1
  have e := unit_ex h
  unfold val at v
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (l + 1074).toNat)
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, show (D.ex (unit m) - l).toNat + (l + 1074).toNat = (D.ex (unit m) + 1074).toNat by omega,
    show (-32 - l).toNat + (l + 1074).toNat = 1042 by omega]
  exact v

section
variable {z w : Int} (hz : z.natAbs < 2 ^ 34) (hw : w.natAbs < 2 ^ 34)
include hz
theorem enc_low : unit z.natAbs < top := (unit_val (by omega)).2
theorem enc_mag : D.mag (enc z) = unit z.natAbs := mag_signed _ (Nat.le_of_lt (enc_low hz))
theorem enc_neg : D.neg (enc z) = decide (z < 0) := neg_signed _ (Nat.le_of_lt (enc_low hz))
theorem enc_fin : fin (enc z) := by unfold fin; rw [enc_mag hz]; exact enc_low hz
theorem enc_lt : enc z < 2 ^ 64 := signed_lt _ (Nat.le_of_lt (enc_low hz))
theorem enc_parts : D.sig (enc z) = D.sig (unit z.natAbs) ∧ D.ex (enc z) = D.ex (unit z.natAbs) := by
  have := same_mag (x := enc z) (y := unit z.natAbs) (by rw [enc_mag hz, mag_small (by have := enc_low hz; omega)])
  exact ⟨this.1, this.2.1⟩
include hw
-- the sum with the second operand's sign given apart, for a difference
theorem sum_enc (t : Bool) (ht : w.natAbs ≠ 0 → t = decide (w < 0)) (h0 : z = 0 → w = 0 → (decide (z < 0) && t) = false) :
    D.sum (decide (z < 0)) (D.sig (unit z.natAbs)) (D.ex (unit z.natAbs)) t (D.sig (unit w.natAbs)) (D.ex (unit w.natAbs)) = enc (z + w) := by
  have ez := ex_ge (unit z.natAbs); have ew := ex_ge (unit w.natAbs)
  have lz := unit_ex (m := z.natAbs) (by omega); have lw := unit_ex (m := w.natAbs) (by omega)
  unfold Fmt.sum; dsimp only
  generalize hl : Min.min (D.ex (unit z.natAbs)) (D.ex (unit w.natAbs)) = l
  rw [unit_digits (by omega) (by omega) (by omega), unit_digits (by omega) (by omega) (by omega)]
  generalize hj : (-32 - l).toNat = j
  have p : (0 : Int) < 2 ^ j := by exact_mod_cast Nat.two_pow_pos j
  have r : ((if decide (z < 0) = true then -((z.natAbs * 2 ^ j : Nat) : Int) else ((z.natAbs * 2 ^ j : Nat) : Int)) +
      (if t = true then -((w.natAbs * 2 ^ j : Nat) : Int) else ((w.natAbs * 2 ^ j : Nat) : Int))) = (z + w) * 2 ^ j := by
    have a : (if decide (z < 0) = true then -((z.natAbs * 2 ^ j : Nat) : Int) else ((z.natAbs * 2 ^ j : Nat) : Int)) = z * 2 ^ j := by
      rw [Int.natCast_mul, Int.natCast_pow]
      split
      · rename_i c; rw [← Int.neg_mul, show -((z.natAbs : Nat) : Int) = z by simp at c; omega]; rfl
      · rename_i c; rw [show ((z.natAbs : Nat) : Int) = z by simp at c; omega]; rfl
    have b : (if t = true then -((w.natAbs * 2 ^ j : Nat) : Int) else ((w.natAbs * 2 ^ j : Nat) : Int)) = w * 2 ^ j := by
      by_cases c : w.natAbs = 0
      · have : w = 0 := by omega
        subst this; simp
      · rw [ht c, Int.natCast_mul, Int.natCast_pow]
        split
        · rename_i c; rw [← Int.neg_mul, show -((w.natAbs : Nat) : Int) = w by simp at c; omega]; rfl
        · rename_i c; rw [show ((w.natAbs : Nat) : Int) = w by simp at c; omega]; rfl
    rw [a, b, Int.add_mul]
  rw [r]
  by_cases c : z + w = 0
  · rw [c, Int.zero_mul, if_pos rfl]
    have : (decide (z < 0) && t) = false := by
      by_cases k : w.natAbs = 0
      · exact h0 (by omega) (by omega)
      · rw [ht k, Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; omega
    rw [this]; rfl
  · have ne : (z + w) * 2 ^ j ≠ 0 := Int.mul_ne_zero c (by omega)
    rw [if_neg ne]
    have s : decide ((z + w) * 2 ^ j < 0) = decide (z + w < 0) := by
      apply decide_eq_decide.mpr
      constructor
      · intro h; by_cases q : z + w < 0; · exact q
        exfalso; have := Int.mul_nonneg (show 0 ≤ z + w by omega) (Int.le_of_lt p); omega
      · intro h; exact Int.mul_neg_of_neg_of_pos h p
    have n : ((z + w) * 2 ^ j).natAbs = (z + w).natAbs * 2 ^ j := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [s, n, round_sign, round_shift (by omega) j (by omega), show l + (j : Int) = -32 by omega]; rfl

theorem add_enc : D.add? (enc z) (enc w) = some (enc (z + w)) := by
  unfold Fmt.add?
  rw [isNaN_fin (enc_fin hz), isNaN_fin (enc_fin hw), isInf_fin (enc_fin hz), isInf_fin (enc_fin hw)]
  simp only [Bool.or_self, Bool.false_eq_true, ite_false, enc_neg hz, enc_neg hw, (enc_parts hz).1, (enc_parts hz).2, (enc_parts hw).1, (enc_parts hw).2]
  rw [sum_enc hz hw _ (fun _ => rfl) (by intro a b; subst a; rfl)]
theorem sub_enc : D.sub? (enc z) (enc w) = some (enc (z - w)) := by
  unfold Fmt.sub? Fmt.add? Fmt.negate
  have lw := enc_low hw
  have x : enc w ^^^ D.sign = D.signed (!decide (w < 0)) (unit w.natAbs) := by
    unfold enc Fmt.signed; rw [sign_D]
    apply Nat.eq_of_testBit_eq; intro i
    generalize unit w.natAbs = u at *
    have h63 (j : Nat) (hj : 63 ≤ j) : u.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u < 2 ^ 63 by omega) (Nat.pow_le_pow_right (by decide) hj))
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases c : w < 0
    · simp only [c, decide_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases e : i = 63
      · subst e; rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]; simp
      · by_cases l : i < 63
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt l]; simp [show ¬63 = i by omega]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u + 2 ^ 63 < 2 ^ 64 by omega) (Nat.pow_le_pow_right (by decide) (show 64 ≤ i by omega))), h63 i (by omega)]
          simp [show ¬63 = i by omega]
    · simp only [c, decide_false, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      by_cases e : i = 63
      · subst e; rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]; simp
      · by_cases l : i < 63
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt l]; simp [show ¬63 = i by omega]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u + 2 ^ 63 < 2 ^ 64 by omega) (Nat.pow_le_pow_right (by decide) (show 64 ≤ i by omega))), h63 i (by omega)]
          simp [show ¬63 = i by omega]
  have m : D.mag (D.signed (!decide (w < 0)) (unit w.natAbs)) = unit w.natAbs := mag_signed _ (Nat.le_of_lt lw)
  have f : fin (D.signed (!decide (w < 0)) (unit w.natAbs)) := by unfold fin; rw [m]; exact lw
  have p := same_mag (x := D.signed (!decide (w < 0)) (unit w.natAbs)) (y := unit w.natAbs) (by rw [m, mag_small (by omega)])
  rw [x, isNaN_fin (enc_fin hw), isNaN_fin (enc_fin hz), isNaN_fin f, isInf_fin (enc_fin hz), isInf_fin f]
  simp only [Bool.or_self, Bool.false_eq_true, ite_false, enc_neg hz, neg_signed _ (Nat.le_of_lt lw), (enc_parts hz).1, (enc_parts hz).2, p.1, p.2.1]
  have a : (-w).natAbs = w.natAbs := Int.natAbs_neg w
  have s := sum_enc hz (w := -w) (by omega) (!decide (w < 0)) (by
    intro h; rw [a] at h; by_cases c : w < 0
    · rw [decide_eq_true c, decide_eq_false (show ¬-w < 0 by omega)]; rfl
    · rw [decide_eq_false c, decide_eq_true (show -w < 0 by omega)]; rfl) (by intro h _; rw [h]; rfl)
  rw [a] at s; rw [s, Int.sub_eq_add_neg]
end

theorem fabs_enc {z : Int} (hz : z.natAbs < 2 ^ 34) : D.mag (enc z) = enc (z.natAbs : Int) := by
  rw [enc_mag hz]; unfold enc; rw [decide_eq_false (by omega)]; rfl

-- the order of the numbers is that of the bits
theorem unit_lt {m n : Nat} (hm : m < 2 ^ 35) (hn : n < 2 ^ 35) : unit m < unit n ↔ m < n := by
  obtain ⟨a, b⟩ := unit_val hm; obtain ⟨c, d⟩ := unit_val hn
  constructor
  · intro h; have := val_lt h (by omega); rw [a, c] at this; exact Nat.lt_of_mul_lt_mul_right this
  · intro h
    by_cases q : unit m < unit n; · exact q
    have := val_mono (Nat.not_lt.mp q) (by omega)
    rw [a, c] at this
    exact absurd (Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos _)) (by omega)
theorem pos_enc {z : Int} (hz : z.natAbs < 2 ^ 34) : D.lt 0 (enc z) = decide (0 < z) := by
  have z0 : enc 0 = 0 := rfl
  unfold Fmt.lt
  have k0 : D.key 0 = 0 := by decide
  rw [isNaN_fin (enc_fin hz), k0, show D.isNaN 0 = false by decide]
  simp only [Bool.not_false, Bool.true_and]
  apply decide_eq_decide.mpr
  unfold Fmt.key; rw [enc_neg hz, enc_mag hz]
  have u0 : unit 0 = 0 := rfl
  have := unit_lt (m := 0) (n := z.natAbs) (by decide) (by omega); rw [u0] at this
  by_cases c : z < 0
  · rw [decide_eq_true c, if_pos rfl]; omega
  · rw [decide_eq_false c, if_neg (by decide)]; omega

-- toward zero to an integer, and back
theorem trunc_enc {z : Int} (hz : z.natAbs < 2 ^ 34) : D.toInt (-2 ^ 63) (2 ^ 63 - 1) (enc z) = z.tdiv (2 ^ 32) := by
  have f := enc_fin hz
  have v := (unit_val (m := z.natAbs) (by omega)).1
  have ge := ex_ge (unit z.natAbs); have le := unit_ex (m := z.natAbs) (by omega)
  unfold Fmt.toInt
  rw [isNaN_fin f, isInf_fin f, enc_neg hz, (enc_parts hz).1, (enc_parts hz).2]
  simp only [Bool.false_eq_true, ite_false]
  rw [if_neg (show ¬0 ≤ D.ex (unit z.natAbs) by omega), Nat.shiftRight_eq_div_pow]
  have k : D.sig (unit z.natAbs) / 2 ^ (-D.ex (unit z.natAbs)).toNat = z.natAbs / 2 ^ 32 := by
    unfold val at v
    have e1 : (-D.ex (unit z.natAbs)).toNat = 32 + (-32 - D.ex (unit z.natAbs)).toNat := by omega
    have e2 : (1042 : Nat) = (-32 - D.ex (unit z.natAbs)).toNat + (D.ex (unit z.natAbs) + 1074).toNat := by omega
    have s : D.sig (unit z.natAbs) = z.natAbs * 2 ^ (-32 - D.ex (unit z.natAbs)).toNat := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (D.ex (unit z.natAbs) + 1074).toNat)
      rw [v, Nat.mul_assoc, ← Nat.pow_add, ← e2]
    rw [e1, s, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  rw [k]
  have p : (2 : Int) ^ 32 = 4294967296 := rfl
  have h : ((z.natAbs / 2 ^ 32 : Nat) : Int) = (z.natAbs : Int) / 4294967296 := rfl
  by_cases c : z < 0
  · have e : z.tdiv (2 ^ 32) = -((z.natAbs : Int) / 4294967296) := by
      rw [show z = -(z.natAbs : Int) by omega, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natAbs_neg, Int.natAbs_natCast]; rfl
    simp only [c, decide_true, ite_true]; rw [e, h]; omega
  · have e : z.tdiv (2 ^ 32) = (z.natAbs : Int) / 4294967296 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega), show ((z.natAbs : Nat) : Int) = z by omega]; rfl
    simp only [c, decide_false, Bool.false_eq_true, ite_false]; rw [e, h]; omega
theorem ofInt_enc {k : Int} (hk : k.natAbs < 2 ^ 2) : D.ofInt k = enc (k * 2 ^ 32) := by
  have a : (k * 2 ^ 32).natAbs = k.natAbs * 2 ^ 32 := by rw [Int.natAbs_mul]; rfl
  have b : decide (k * 2 ^ 32 < 0) = decide (k < 0) := decide_eq_decide.mpr (by omega)
  have s := round_shift (m := k.natAbs) (by omega) 32 (e := -32) (by decide)
  unfold Fmt.ofInt enc unit
  rw [round_sign, a, b, s]; rfl
end Rt.Fmt
