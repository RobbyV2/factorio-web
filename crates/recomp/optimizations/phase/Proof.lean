prelude
import Expected
import Accessed
import Spec
import Twin
import Exact
import Near
import Phase
noncomputable section

/-! The reduction of the arm's angle to the nearest whole turn: with rounding, as the game does it, and with two folds -/
section
namespace Rt
open Fmt
set_option maxRecDepth 20000

def num (z : Int) : U64 := .ofNat 64 (enc z)
section
variable {z w : Int} (hz : z.natAbs < 2 ^ 34) (hw : w.natAbs < 2 ^ 34)
include hz
theorem num_nat : (num z).toNat = enc z := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (enc_lt hz)]
theorem fabs_num : fabs64 (num z) = num (z.natAbs : Int) := by unfold fabs64 lift1; rw [num_nat hz, fabs_enc hz]; rfl
theorem pos_num : cfcmp64 (num z) 0#64 12 = decide (0 < z) := by
  show (D.lt 0 (num z).toNat) = _; rw [num_nat hz, pos_enc hz]
theorem trunc_num : trunc_s_i64_f64 (num z) = BitVec.ofInt 64 (z.tdiv (2 ^ 32)) := by unfold trunc_s_i64_f64; rw [num_nat hz, trunc_enc hz]
include hw
theorem fadd_num : fadd64 (num z) (num w) = num (z + w) := by unfold fadd64 lift2 Fmt.add Fmt.orNaN; rw [num_nat hz, num_nat hw, add_enc hz hw]; rfl
theorem plus_num : plus64 (num z) (num w) = num (z + w) := by unfold plus64 lift2 Fmt.plain Fmt.orNaN; dsimp only; rw [num_nat hz, num_nat hw, add_enc hz hw]; rfl
theorem fsub_num : fsub64 (num z) (num w) = num (z - w) := by unfold fsub64 lift2 Fmt.sub Fmt.orNaN; rw [num_nat hz, num_nat hw, sub_enc hz hw]; rfl
theorem minus_num : minus64 (num z) (num w) = num (z - w) := by unfold minus64 lift2 Fmt.plain Fmt.orNaN; dsimp only; rw [num_nat hz, num_nat hw, sub_enc hz hw]; rfl
end
theorem whole_num {k : Int} (hk : k.natAbs < 2 ^ 2) : f64_s (BitVec.ofInt 64 k) = num (k * 2 ^ 32) := by
  unfold f64_s num; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega), ofInt_enc hk]

theorem quarter : 0x3fd0000000000000#64 = num (2 ^ 30) := by decide
theorem quarter' : 0xbfd0000000000000#64 = num (-2 ^ 30) := by decide
theorem half' : 0xbfe0000000000000#64 = num (-2 ^ 31) := by decide
theorem half_ : 0x3fe0000000000000#64 = num (2 ^ 31) := by decide

-- a quarter less the distance from the nearest whole turn, a quarter turn back
def roundX (u : U64) : U64 :=
  let t := fadd64 u 0xbfd0000000000000#64
  fsub64 0x3fd0000000000000#64 (fabs64 (fsub64 t (f64_s (trunc_s_i64_f64 (plus64 t (if cfcmp64 t 0#64 12 then 0x3fe0000000000000#64 else 0xbfe0000000000000#64))))))
def foldX (u : U64) : U64 :=
  minus64 (fabs64 (minus64 (fabs64 (minus64 u 0x3fd0000000000000#64)) 0x3fe0000000000000#64)) 0x3fd0000000000000#64
-- the distance itself, the sign taken from elsewhere
def roundY (u : U64) (p : Bool) : U64 :=
  fabs64 (fsub64 u (f64_s (trunc_s_i64_f64 (plus64 (if p then 0x3fe0000000000000#64 else 0xbfe0000000000000#64) u))))
def foldY (u : U64) : U64 := minus64 0x3fe0000000000000#64 (fabs64 (minus64 u 0x3fe0000000000000#64))

theorem down {a : Int} (h : 0 ≤ a) : a.tdiv (2 ^ 32) = a / 2 ^ 32 := Int.tdiv_eq_ediv_of_nonneg h
theorem up {a : Int} (h : 0 ≤ a) : (-a).tdiv (2 ^ 32) = -(a / 2 ^ 32) := by rw [Int.neg_tdiv, down h]

theorem same_x {n : Int} (l : 0 ≤ n) (h : n ≤ 2 ^ 32) : roundX (num n) = foldX (num n) := by
  unfold roundX foldX; dsimp only
  rw [quarter, quarter', half', half_, fadd_num (by omega) (by omega), pos_num (by omega), minus_num (by omega) (by omega), fabs_num (by omega),
    minus_num (by omega) (by omega), fabs_num (by omega), minus_num (by omega) (by omega)]
  by_cases p : 0 < n + -2 ^ 30
  · rw [decide_eq_true p, if_pos rfl, plus_num (by omega) (by omega), trunc_num (by omega), down (by omega)]
    rw [whole_num (by omega), fsub_num (by omega) (by omega), fabs_num (by omega), fsub_num (by omega) (by omega)]
    congr 1; omega
  · rw [decide_eq_false p, if_neg (by decide), plus_num (by omega) (by omega), trunc_num (by omega),
      show n + -2 ^ 30 + -2 ^ 31 = -(2 ^ 30 + 2 ^ 31 - n) by omega, up (by omega)]
    rw [whole_num (by omega), fsub_num (by omega) (by omega), fabs_num (by omega), fsub_num (by omega) (by omega)]
    congr 1; omega
theorem same_y {n : Int} (l : 0 ≤ n) (h : n ≤ 2 ^ 32) : roundY (num n) (decide (0 < n)) = foldY (num n) := by
  unfold roundY foldY
  rw [half', half_, minus_num (by omega) (by omega), fabs_num (by omega), minus_num (by omega) (by omega)]
  by_cases p : 0 < n
  · rw [decide_eq_true p, if_pos rfl, plus_num (by omega) (by omega), trunc_num (by omega), down (by omega)]
    rw [whole_num (by omega), fsub_num (by omega) (by omega), fabs_num (by omega)]
    congr 1; omega
  · obtain rfl : n = 0 := by omega
    decide

/-! The angle as a float: an integer below 2^32 rounded to 24 digits, times 2^-32 -/
theorem S_facts : S.man = 23 ∧ S.exp = 8 ∧ S.low = -149 ∧ S.inf = 255 * 2 ^ 23 ∧ S.sign = 2 ^ 31 := by decide
theorem S_mag {x : Nat} (h : x < 2 ^ 31) : S.mag x = x := by unfold Fmt.mag; rw [S_facts.2.2.2.2, Nat.mod_eq_of_lt h]
theorem S_neg {x : Nat} (h : x < 2 ^ 31) : S.neg x = false := by
  unfold Fmt.neg; rw [show S.man + S.exp = 31 from rfl]; exact Nat.testBit_lt_two_pow h
theorem S_fin {x : Nat} (h : x < 255 * 2 ^ 23) : S.isNaN x = false ∧ S.isInf x = false := by
  unfold Fmt.isNaN Fmt.isInf; rw [S_mag (by omega), S_facts.2.2.2.1]; constructor
  · exact decide_eq_false (by omega)
  · rw [beq_eq_false_iff_ne]; omega
theorem S_parts {k r : Nat} (hr : 2 ^ 23 ≤ r) (hr' : r < 2 ^ 24) (hk : k < 253) :
    S.sig (k * 2 ^ 23 + r) = r ∧ S.ex (k * 2 ^ 23 + r) = k - 149 := by
  have m := S_mag (x := k * 2 ^ 23 + r) (by omega)
  unfold Fmt.sig Fmt.ex; rw [m, S_facts.1, S_facts.2.2.1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have d : (k * 2 ^ 23 + r) / 2 ^ 23 = k + 1 := by omega
  rw [d, if_neg (by omega)]; constructor <;> omega

theorem whole_float {m : Nat} (h0 : m ≠ 0) (h : m < 2 ^ 32) : ∃ k r, S.round false m 0 = k * 2 ^ 23 + r ∧ 2 ^ 23 ≤ r ∧ r < 2 ^ 24 ∧
    126 ≤ k ∧ (k ≤ 157 ∨ (k = 158 ∧ r = 2 ^ 23)) ∧ (k < 149 → r = m * 2 ^ (149 - k)) := by
  have hl : m.log2 < 32 := (Nat.log2_lt h0).mpr h
  have lo := Nat.log2_self_le h0; have up := Nat.lt_log2_self (n := m)
  unfold Fmt.round
  rw [if_neg h0]; dsimp only
  rw [S_facts.1, S_facts.2.2.1, S_facts.2.2.2.1, show Max.max ((0 : Int) + (m.log2 : Nat) - (23 : Nat)) (-149) = (m.log2 : Int) - 23 by omega]
  by_cases c : m.log2 ≤ 23
  · refine ⟨m.log2 + 126, m * 2 ^ (23 - m.log2), ?_, ?_, ?_, by omega, by omega, ?_⟩
    · rw [if_pos (by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq, show ((m.log2 : Int) - 23 - -149).toNat = m.log2 + 126 by omega,
        show (0 - ((m.log2 : Int) - 23)).toNat = 23 - m.log2 by omega]
      have : m * 2 ^ (23 - m.log2) < 2 ^ (m.log2 + 1) * 2 ^ (23 - m.log2) := Nat.mul_lt_mul_of_pos_right up (Nat.two_pow_pos _)
      rw [← Nat.pow_add, show m.log2 + 1 + (23 - m.log2) = 24 by omega] at this
      show (if false = true then _ else _) = _
      rw [if_neg (by decide)]; omega
    · have := Nat.mul_le_mul_right (2 ^ (23 - m.log2)) lo
      rwa [← Nat.pow_add, show m.log2 + (23 - m.log2) = 23 by omega] at this
    · have : m * 2 ^ (23 - m.log2) < 2 ^ (m.log2 + 1) * 2 ^ (23 - m.log2) := Nat.mul_lt_mul_of_pos_right up (Nat.two_pow_pos _)
      rwa [← Nat.pow_add, show m.log2 + 1 + (23 - m.log2) = 24 by omega] at this
    · intro _; rw [show 149 - (m.log2 + 126) = 23 - m.log2 by omega]
  · rw [if_neg (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, show ((m.log2 : Int) - 23 - -149).toNat = m.log2 + 126 by omega,
      show ((m.log2 : Int) - 23 - 0).toNat = m.log2 - 23 by omega]
    have a : 2 ^ 23 ≤ m / 2 ^ (m.log2 - 23) := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr; rw [← Nat.pow_add, show 23 + (m.log2 - 23) = m.log2 by omega]; exact lo
    have b : m / 2 ^ (m.log2 - 23) < 2 ^ 24 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr; rw [← Nat.pow_add, show 24 + (m.log2 - 23) = m.log2 + 1 by omega]; exact up
    generalize m / 2 ^ (m.log2 - 23) = q at *
    have fin (r : Nat) (rr : r = q ∨ r = q + 1) : ∃ k r', S.signed false (Min.min (255 * 2 ^ 23) ((m.log2 + 126) * 2 ^ 23 + r)) = k * 2 ^ 23 + r' ∧ 2 ^ 23 ≤ r' ∧ r' < 2 ^ 24 ∧
        126 ≤ k ∧ (k ≤ 157 ∨ (k = 158 ∧ r' = 2 ^ 23)) ∧ (k < 149 → r' = m * 2 ^ (149 - k)) := by
      have s : S.signed false (Min.min (255 * 2 ^ 23) ((m.log2 + 126) * 2 ^ 23 + r)) = (m.log2 + 126) * 2 ^ 23 + r := by
        show (if false = true then _ else _) = _; rw [if_neg (by decide)]; omega
      rw [s]
      by_cases e : r = 2 ^ 24
      · exact ⟨m.log2 + 127, 2 ^ 23, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨m.log2 + 126, r, rfl, by omega, by omega, by omega, by omega, by omega⟩
    split
    · exact fin _ (.inr rfl)
    · exact fin _ (.inl rfl)

theorem scaled {k r : Nat} (hr : 2 ^ 23 ≤ r) (hr' : r < 2 ^ 24) (hk : 126 ≤ k) (hk' : k ≤ 158) :
    S.mul? (k * 2 ^ 23 + r) 0x2f800000 = some ((k - 32) * 2 ^ 23 + r) := by
  have f := S_fin (x := k * 2 ^ 23 + r) (by omega)
  have g := S_neg (x := k * 2 ^ 23 + r) (by omega)
  have p := S_parts (k := k) hr hr' (by omega)
  have c : S.isNaN 0x2f800000 = false ∧ S.isInf 0x2f800000 = false ∧ S.neg 0x2f800000 = false ∧ S.sig 0x2f800000 = 2 ^ 23 ∧ S.ex 0x2f800000 = -55 := by decide
  unfold Fmt.mul?; dsimp only
  rw [f.1, f.2, g, p.1, p.2, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2]
  simp only [Bool.or_self, Bool.false_eq_true, ite_false, bne_self_eq_false]
  have l : r.log2 = 23 := (Nat.log2_eq_iff (by omega)).mpr ⟨hr, hr'⟩
  unfold Fmt.round
  rw [if_neg (by omega), log2_shift (by omega), l, S_facts.1, S_facts.2.2.1, S_facts.2.2.2.1]; dsimp only
  rw [show Max.max ((k : Int) - 149 + -55 + ((23 + 23 : Nat) : Int) - (23 : Nat)) (-149) = (k : Int) - 181 by omega, if_neg (by omega),
    show ((k : Int) - 181 - ((k : Int) - 149 + -55)).toNat = 23 by omega, show ((k : Int) - 181 - -149).toNat = k - 32 by omega,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by decide), Nat.one_mul, Nat.mul_mod_left, if_neg (by omega)]
  show some (if false = true then _ else _) = _
  rw [if_neg (by decide)]; congr 1; omega

theorem widened {k r : Nat} (hr : 2 ^ 23 ≤ r) (hr' : r < 2 ^ 24) (hk : k ≤ 200) : widen (k * 2 ^ 23 + r) = D.round false r (k - 149) := by
  have f := S_fin (x := k * 2 ^ 23 + r) (by omega)
  have p := S_parts (k := k) hr hr' (by omega)
  unfold widen; rw [f.1, f.2, S_neg (by omega), p.1, p.2]; rfl

theorem angle (a : U32) : ∃ n : Int, 0 ≤ n ∧ n ≤ 2 ^ 32 ∧ f64_f32 (times32 (f32_u a) 0x2f800000#32) = num n ∧
    fmul32 (f32_u a) 0x2f800000#32 = times32 (f32_u a) 0x2f800000#32 ∧ cfcmp32 (times32 (f32_u a) 0x2f800000#32) 0#32 12 = decide (0 < n) := by
  by_cases z : a.toNat = 0
  · obtain rfl : a = 0#32 := BitVec.eq_of_toNat_eq z
    exact ⟨0, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨k, r, e, r1, r2, k1, k2, low⟩ := whole_float z a.isLt
  have fu : (f32_u a).toNat = k * 2 ^ 23 + r := by
    unfold f32_u Fmt.ofInt; rw [decide_eq_false (by omega), show ((a.toNat : Int)).natAbs = a.toNat from rfl, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have m := scaled r1 r2 k1 (by omega)
  have t : times32 (f32_u a) 0x2f800000#32 = .ofNat 32 ((k - 32) * 2 ^ 23 + r) := by
    unfold times32 lift2 Fmt.plain Fmt.orNaN; dsimp only; rw [fu, show (0x2f800000#32).toNat = 0x2f800000 from rfl, m]
  have t' : fmul32 (f32_u a) 0x2f800000#32 = .ofNat 32 ((k - 32) * 2 ^ 23 + r) := by
    unfold fmul32 lift2 Fmt.mul Fmt.orNaN; rw [fu, show (0x2f800000#32).toNat = 0x2f800000 from rfl, m]
  have tn : (BitVec.ofNat 32 ((k - 32) * 2 ^ 23 + r)).toNat = (k - 32) * 2 ^ 23 + r := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w := widened (k := k - 32) r1 r2 (by omega)
  have pos : cfcmp32 (BitVec.ofNat 32 ((k - 32) * 2 ^ 23 + r)) 0#32 12 = true := by
    show S.lt 0 (BitVec.ofNat 32 ((k - 32) * 2 ^ 23 + r)).toNat = true
    rw [tn]; unfold Fmt.lt Fmt.key
    rw [(S_fin (x := (k - 32) * 2 ^ 23 + r) (by omega)).1, S_neg (x := (k - 32) * 2 ^ 23 + r) (by omega), S_mag (x := (k - 32) * 2 ^ 23 + r) (by omega),
      show S.isNaN 0 = false by decide, show S.neg 0 = false by decide, show S.mag 0 = 0 by decide]
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]; omega
  have done (n : Nat) (h0 : 0 < n) (h : n ≤ 2 ^ 32) (q : D.round false r (((k - 32 : Nat) : Int) - 149) = unit n) : ∃ n : Int, 0 ≤ n ∧ n ≤ 2 ^ 32 ∧
      f64_f32 (times32 (f32_u a) 0x2f800000#32) = num n ∧ fmul32 (f32_u a) 0x2f800000#32 = times32 (f32_u a) 0x2f800000#32 ∧
      cfcmp32 (times32 (f32_u a) 0x2f800000#32) 0#32 12 = decide (0 < n) := by
    refine ⟨n, by omega, by omega, ?_, t'.trans t.symm, ?_⟩
    · rw [t]; unfold f64_f32 num; rw [tn, w, q]; unfold enc; rw [decide_eq_false (by omega)]; rfl
    · rw [t, pos, decide_eq_true (by omega)]
  by_cases c : k < 149
  · refine done a.toNat (by omega) (by have := a.isLt; omega) ?_
    rw [low c, round_shift (by have := a.isLt; omega) (149 - k) (by omega)]
    unfold unit; congr 1; omega
  · refine done (r * 2 ^ (k - 149)) (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) ?_ ?_
    · rcases k2 with k2 | ⟨rfl, rfl⟩
      · have := Nat.mul_le_mul (Nat.le_of_lt r2) (Nat.pow_le_pow_right (show 2 > 0 by decide) (show k - 149 ≤ 8 by omega)); omega
      · decide
    · unfold unit; rw [round_shift (by omega) (k - 149) (by omega)]; congr 1; omega
end Rt
end

open Rt Phase
namespace PhaseProof
attribute [local irreducible] add32 add64 times64 plus64 minus64 fmul64 fadd64 fsub64 fabs64 fneg64 f64_f32 times32 fmul32 f32_u trunc_s_i32_f64 trunc_s_i64_f64 f64_s
  feq64 cfcmp64 cfcmp32

section

@[simp] theorem narrow (x : U32) : (x.setWidth 64).setWidth 32 = x := by simp
@[simp] theorem lane32 (a b c d : U32) : lane 32 (of32 a b c d) 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane, of32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add, ite_true]
theorem half_mask (a : U64) : (a >>> 32) &&& 0xffffffff#64 = a >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-! The five constants, each by the address of the original and that of the new code -/
theorem fixed (m : Mem) (a : U64) (k : Nat) (b : U64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat = a.toNat + k) (hl : b.toNat < 2 ^ 32) :
    inside m b 0 8 = inside m a k 8 ∧ at' b = at' a + BitVec.ofNat 64 k := by
  have e (x : U64) (h : x.toNat < 2 ^ 32) : at' x = x := by
    unfold at'; split
    · rfl
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
  unfold inside; rw [e a ha, e b hl]
  refine ⟨by rw [hb]; first | done | rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq; rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

section
variable (s : St R)
def phase_ : U32 := times32 (f32_u (ld32 s.m (at' s.r.x19 + 0x248))) 0x2f800000#32
def turn : U64 := f64_f32 (phase_ s)
def q : U64 := foldX (turn s)
def k7 : U64 := ld64 s.m (at' 0x2053000#64 + 0x7a8)
def k5 : U64 := ld64 s.m (at' 0x2053000#64 + 0x608)
def k6 : U64 := ld64 s.m (at' 0x2052000#64 + 0xf98)
def k16 : U64 := ld64 s.m (at' 0x2052000#64 + 0x8f8)
def k17 : U64 := ld64 s.m (at' 0x2053000#64 + 0x468)
def q2 : U64 := fmul64 (q s) (q s)
def q4 : U64 := fmul64 (q2 s) (q2 s)
def q8 : U64 := fmul64 (q4 s) (q4 s)
def low : U64 := fadd64 (fmul64 (q2 s) (k5 s)) (k7 s)
def mid : U64 := fadd64 (fmul64 (q2 s) (k6 s)) (k16 s)
def poly : U64 := fadd64 (fmul64 (q8 s) (k17 s)) (fadd64 (mid s) (fmul64 (q4 s) (low s)))
def arm : U64 := ld64 s.m (at' s.r.x19 + 0x250)
def hand : U64 := fmul64 (arm s) (fmul64 (q s) (poly s))
def aim : U32 := (ld32 s.m (at' s.r.x19 + 0x50)) + trunc_s_i32_f64 (times64 (ld64 s.m (at' s.r.x19 + 0x290)) 0x4070000000000000#64)
def origin : U64 := ld64 s.m (at' s.r.x19 + 0x50)
def reach : U32 := trunc_s_i32_f64 (times64 (hand s) 0x4070000000000000#64) + (origin s).setWidth 32
def flagsAt : U64 := ((ld16 s.m (at' s.r.x19 + 0x1c4)).setWidth 32).setWidth 64

structure Early : Prop where
  angle : inside s.m s.r.x19 584 4 = true
  a80 : inside s.m s.r.x19 80 4 = true
  c7 : inside s.m 0x2053000#64 1960 8 = true
  b80 : inside s.m s.r.x19 80 8 = true
  c5 : inside s.m 0x2053000#64 1544 8 = true
  c6 : inside s.m 0x2052000#64 3992 8 = true
structure All : Prop extends Early s where
  c16 : inside s.m 0x2052000#64 2296 8 = true
  c17 : inside s.m 0x2053000#64 1128 8 = true
  aim : inside s.m s.r.x19 656 8 = true
  arm : inside s.m s.r.x19 592 8 = true

def one : St R := ⟨s.c, s.m, { s.r with
  v0 := of64 (turn s) 0, v1 := of32 (phase_ s) 0 0 0, v16 := of64 (q2 s) 0, v17 := of64 (fmul64 (q2 s) (k5 s)) 0, v18 := of64 (q s) 0, v19 := of64 (q4 s) 0
  v2 := of64 0xbfe0000000000000#64 0, v20 := of64 (fmul64 (q2 s) (k6 s)) 0, v3 := of64 0x3fe0000000000000#64 0, v4 := of64 0x3fd0000000000000#64 0
  v5 := of64 (k5 s) 0, v6 := of64 (k6 s) 0, v7 := of64 (k7 s) 0, x10 := 0x2053000#64, x11 := origin s, x12 := (ld32 s.m (at' s.r.x19 + 0x50)).setWidth 64
  x8 := flagsAt s, x9 := 0x2052000#64 }⟩
def two : St R := ⟨s.c, s.m, { (one s).r with
  v16 := of64 (k16 s) 0, v17 := of64 (low s) 0, v19 := of64 (fmul64 (q4 s) (low s)) 0, v20 := of64 (mid s) 0, v21 := of64 (q8 s) 0, x9 := 0x2053000#64 }⟩
def three : St R := ⟨s.c, s.m, { (two s).r with v17 := of64 (k17 s) 0, v19 := of64 (poly s) 0, v20 := of64 (fmul64 (q8 s) (k17 s)) 0 }⟩
-- both behind the test of x
def tested : St R := ⟨s.c, s.m, { s.r with
  v0 := of64 (turn s) 0, v1 := of32 (phase_ s) 0 0 0, v16 := of64 (k16 s) 0, v17 := of64 (k17 s) 0, v18 := of64 (arm s) 0, v19 := of64 (hand s) 0
  v2 := of64 0xbfe0000000000000#64 0, v20 := of64 (ld64 s.m (at' s.r.x19 + 0x290)) 0, v21 := of64 (q8 s) 0, v3 := of64 0x3fe0000000000000#64 0
  v4 := of64 0x3fd0000000000000#64 0, v5 := of64 (k5 s) 0, v6 := of64 (k6 s) 0, v7 := of64 (k7 s) 0, x10 := (reach s).setWidth 64, x11 := origin s
  x12 := (aim s - 0x99#32).setWidth 64, x8 := flagsAt s, x9 := (aim s).setWidth 64 }⟩
def ready : St R := ⟨s.c, s.m, { (tested s).r with x14 := origin s >>> 32, v0 := of64 (foldY (turn s)) 0 }⟩
end

variable {s : St R}
theorem fold_x : roundX (turn s) = q s := by
  unfold q turn phase_; obtain ⟨n, a, b, e, -, -⟩ := angle (ld32 s.m (at' s.r.x19 + 0x248)); rw [e]; exact same_x a b
theorem fold_y : roundY (turn s) (cfcmp32 (phase_ s) 0#32 12) = foldY (turn s) := by
  unfold turn phase_; obtain ⟨n, a, b, e, -, c⟩ := angle (ld32 s.m (at' s.r.x19 + 0x248)); rw [c, e]; exact same_y a b
theorem phase_eq : fmul32 (f32_u (ld32 s.m (at' s.r.x19 + 0x248))) 0x2f800000#32 = phase_ s := by
  obtain ⟨_, -, -, -, e, -⟩ := angle (ld32 s.m (at' s.r.x19 + 0x248)); exact e

-- the first group of products: with its test or without, it holds what the helpers compute
theorem group_1 {a b c : U64} (h : ((feq64 (times64 (times64 a a) b) (times64 (times64 a a) b) && feq64 (times64 (times64 a a) (times64 a a)) (times64 (times64 a a) (times64 a a))) &&
    feq64 (times64 (times64 a a) c) (times64 (times64 a a) c)) = true) : times64 a a = fmul64 a a ∧ times64 (times64 a a) b = fmul64 (fmul64 a a) b ∧
    times64 (times64 a a) (times64 a a) = fmul64 (fmul64 a a) (fmul64 a a) ∧ times64 (times64 a a) c = fmul64 (fmul64 a a) c := by
  simp only [Bool.and_eq_true] at h
  have x := mul_exact (number h.1.1); have y := mul_exact (number h.1.2); have z := mul_exact (number h.2)
  have w := (mul_exact x.2.1).1
  exact ⟨w, x.1.trans (by rw [w]), y.1.trans (by rw [w]), z.1.trans (by rw [w])⟩

theorem first (b : inside s.m s.r.x19 452 2 = true) (a : Early s) (g : ((((flagsAt s).setWidth 32 >>> 7) &&& 1#32) != 0#32) = false) : Old.L268 s = .goto .L268_1 (one s) := by
  delta Old.L268; dsimp only
  unfold flagsAt at g
  simp only [b, a.angle, a.a80, a.c7, a.b80, a.c5, a.c6, g, Bool.not_true, Bool.false_eq_true, ite_false, lane_of64_0, lane32,
    show (0x2f800000#64).setWidth 32 = 0x2f800000#32 from rfl, phase_eq, neg_quarter, neg_half]
  have x : fsub64 0x3fd0000000000000#64 (fabs64 (fsub64 (fadd64 (f64_f32 (phase_ s)) 0xbfd0000000000000#64) (f64_s (trunc_s_i64_f64 (plus64 (fadd64 (f64_f32 (phase_ s)) 0xbfd0000000000000#64)
      (if cfcmp64 (fadd64 (f64_f32 (phase_ s)) 0xbfd0000000000000#64) 0#64 12 then 0x3fe0000000000000#64 else 0xbfe0000000000000#64)))))) = q s := fold_x (s := s)
  simp only [x]
  split
  · rename_i h; obtain ⟨p1, p2, p3, p4⟩ := group_1 h
    rw [p2, p3, p4, p1]; rfl
  · rfl
theorem second (a : inside s.m 0x2052000#64 2296 8 = true) : Old.L268_1 (one s) = .goto .L268_1_1 (two s) := by
  delta Old.L268_1; dsimp only [one]
  simp only [a, Bool.not_true, Bool.false_eq_true, ite_false, lane_of64_0]
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    have x := mul_exact (number h.1.1); have y := add_exact (number h.1.2); have z := mul_exact (number h.2)
    have w := (add_exact z.2.2).1
    rw [z.1, w, x.1, y.1]; rfl
  · rfl
theorem third (a : inside s.m 0x2053000#64 1128 8 = true) : Old.L268_1_1 (two s) = .goto .L268_1_1_1 (three s) := by
  delta Old.L268_1_1; dsimp only [two]
  simp only [a, Bool.not_true, Bool.false_eq_true, ite_false, lane_of64_0]
  split
  · rename_i h
    have x := add_exact (number h)
    have y := mul_exact x.2.1; have z := add_exact x.2.2
    rw [x.1, y.1, z.1]; rfl
  · rfl

-- the plain product of the new code goes only into a conversion
theorem reached : trunc_s_i32_f64 (times64 (times64 (arm s) (times64 (q s) (plus64 (times64 (times64 (times64 (times64 (q s) (q s)) (times64 (q s) (q s))) (times64 (times64 (q s) (q s)) (times64 (q s) (q s)))) (k17 s))
    (plus64 (plus64 (times64 (times64 (q s) (q s)) (k6 s)) (k16 s)) (times64 (times64 (times64 (q s) (q s)) (times64 (q s) (q s))) (plus64 (times64 (times64 (q s) (q s)) (k5 s)) (k7 s))))))) 0x4070000000000000#64) =
    trunc_s_i32_f64 (times64 (hand s) 0x4070000000000000#64) := by
  apply Near.trunc; apply Near.times
  have r {a : U64} : Near a a := .inl rfl
  have n2 : Near (times64 (q s) (q s)) (q2 s) := r.mul r
  have n4 : Near _ (q4 s) := n2.mul n2
  have n8 : Near _ (q8 s) := n4.mul n4
  exact r.mul (r.mul ((n8.mul r).add (((n2.mul r).add r).add (n4.mul ((n2.mul r).add r)))))

theorem gt_12 (a b : U32) : csub32 a b 12 = BitVec.slt b a := rfl
-- the original's fourth block: turned down, or on through the text both share
theorem fourth (a1 : inside s.m s.r.x19 656 8 = true) (a2 : inside s.m s.r.x19 592 8 = true) : if BitVec.slt (reach s) (aim s - 0x99#32) = true then Old.L268_1_1_1 (three s) = .goto .L3c8 (tested s)
    else ∃ z, Old.L268_1_1_1 (three s) = .goto .L268_1_1_1_1 z ∧ New.phase_y (ready s) = .goto .phase_y_1 z := by
  have h1 : hand s = fmul64 (arm s) (fmul64 (q s) (poly s)) := rfl
  have h2 : ld64 s.m (at' s.r.x19 + 0x250) = arm s := rfl
  have e : Old.L268_1_1_1 (three s) = if BitVec.slt (reach s) (aim s - 0x99#32) = true then .goto .L3c8 (tested s) else Old.L268_1_1_1 (three s) := by
    split
    · rename_i g
      delta Old.L268_1_1_1; dsimp only [three, two, one]
      simp only [a1, a2, Bool.not_true, Bool.false_eq_true, ite_false, lane_of64_0, narrow, h2, ← h1, gt_12]
      rw [if_pos (by exact g)]; rfl
    · rfl
  split
  · rename_i g; rw [e, if_pos g]
  · rename_i g
    delta Old.L268_1_1_1 New.phase_y; dsimp only [three, two, one, ready, tested]
    have y : fabs64 (fsub64 (turn s) (f64_s (trunc_s_i64_f64 (plus64 (if cfcmp32 (phase_ s) 0#32 12 then 0x3fe0000000000000#64 else 0xbfe0000000000000#64) (turn s))))) = foldY (turn s) := fold_y
    simp only [a1, a2, Bool.not_true, Bool.false_eq_true, ite_false, lane_of64_0, narrow, h2, ← h1, gt_12, lane32, zero32, y, half_mask]
    rw [if_neg (by exact g)]
    split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩

theorem new_all (b : inside s.m s.r.x19 452 2 = true) (a : All s) (g : ((((flagsAt s).setWidth 32 >>> 7) &&& 1#32) != 0#32) = false) : New.L268 s =
    if BitVec.slt (reach s) (aim s - 0x99#32) = true then .goto .L3c8 (tested s) else .goto .phase_y (ready s) := by
  have f7 := fixed s.m 0x2053000#64 1960 0x20537a8#64 (by decide) (by decide) (by decide)
  have f5 := fixed s.m 0x2053000#64 1544 0x2053608#64 (by decide) (by decide) (by decide)
  have f6 := fixed s.m 0x2052000#64 3992 0x2052f98#64 (by decide) (by decide) (by decide)
  have f16 := fixed s.m 0x2052000#64 2296 0x20528f8#64 (by decide) (by decide) (by decide)
  have f17 := fixed s.m 0x2053000#64 1128 0x2053468#64 (by decide) (by decide) (by decide)
  have px : times32 (f32_u (ld32 s.m (at' s.r.x19 + 0x248))) 0x2f800000#32 = phase_ s := rfl
  have tx : f64_f32 (phase_ s) = turn s := rfl
  have qx : minus64 (fabs64 (minus64 (fabs64 (minus64 (turn s) 0x3fd0000000000000#64)) 0x3fe0000000000000#64)) 0x3fd0000000000000#64 = q s := rfl
  have yx : minus64 0x3fe0000000000000#64 (fabs64 (minus64 (turn s) 0x3fe0000000000000#64)) = foldY (turn s) := rfl
  have c7 : ld64 s.m (at' 0x2053000#64 + BitVec.ofNat 64 1960) = k7 s := rfl
  have c5 : ld64 s.m (at' 0x2053000#64 + BitVec.ofNat 64 1544) = k5 s := rfl
  have c6 : ld64 s.m (at' 0x2052000#64 + BitVec.ofNat 64 3992) = k6 s := rfl
  have c16 : ld64 s.m (at' 0x2052000#64 + BitVec.ofNat 64 2296) = k16 s := rfl
  have c17 : ld64 s.m (at' 0x2053000#64 + BitVec.ofNat 64 1128) = k17 s := rfl
  have ax : ld64 s.m (at' s.r.x19 + 0x250) = arm s := rfl
  have m2 : fmul64 (q s) (q s) = q2 s := rfl
  have m4 : fmul64 (q2 s) (q2 s) = q4 s := rfl
  have m8 : fmul64 (q4 s) (q4 s) = q8 s := rfl
  have lw : fadd64 (fmul64 (q2 s) (k5 s)) (k7 s) = low s := rfl
  have md : fadd64 (fmul64 (q2 s) (k6 s)) (k16 s) = mid s := rfl
  have pl : fadd64 (fmul64 (q8 s) (k17 s)) (fadd64 (mid s) (fmul64 (q4 s) (low s))) = poly s := rfl
  have hd : fmul64 (arm s) (fmul64 (q s) (poly s)) = hand s := rfl
  have am : ld32 s.m (at' s.r.x19 + 0x50) + trunc_s_i32_f64 (times64 (ld64 s.m (at' s.r.x19 + 0x290)) 0x4070000000000000#64) = aim s := rfl
  have og : ld64 s.m (at' s.r.x19 + 0x50) = origin s := rfl
  have rc : trunc_s_i32_f64 (times64 (hand s) 0x4070000000000000#64) + (origin s).setWidth 32 = reach s := rfl
  delta New.L268; dsimp only
  unfold flagsAt at g; simp only [narrow] at g
  simp only [f7.1, f7.2, f5.1, f5.2, f6.1, f6.2, f16.1, f16.2, f17.1, f17.2, b, a.angle, a.a80, a.c7, a.b80, a.c5, a.c6, a.c16, a.c17, a.aim, a.arm, g, Bool.not_true, Bool.false_eq_true,
    ite_false, lane_of64_0, lane32, narrow, neg_half, px, tx, qx, yx, c7, c5, c6, c16, c17, ax, m2, m4, m8, lw, md, pl, hd, am, og, reached, rc]
  rfl

-- an access outside the memory ends both
theorem trap_if {b : Bool} {t : Step L R} (h : b = true → t = .trap) : (if (!b) = true then .trap else t) = .trap := by
  cases b
  · rfl
  · exact h rfl
theorem new_trap (b : inside s.m s.r.x19 452 2 = true) (g : ((((flagsAt s).setWidth 32 >>> 7) &&& 1#32) != 0#32) = false) (no : ¬All s) : New.L268 s = .trap := by
  have f7 := fixed s.m 0x2053000#64 1960 0x20537a8#64 (by decide) (by decide) (by decide)
  have f5 := fixed s.m 0x2053000#64 1544 0x2053608#64 (by decide) (by decide) (by decide)
  have f6 := fixed s.m 0x2052000#64 3992 0x2052f98#64 (by decide) (by decide) (by decide)
  have f16 := fixed s.m 0x2052000#64 2296 0x20528f8#64 (by decide) (by decide) (by decide)
  have f17 := fixed s.m 0x2053000#64 1128 0x2053468#64 (by decide) (by decide) (by decide)
  delta New.L268; dsimp only
  unfold flagsAt at g
  rw [f7.1, f5.1, f6.1, f16.1, f17.1]
  simp only [b, g, Bool.not_true, Bool.false_eq_true, ite_false]
  exact trap_if fun h1 => trap_if fun h2 => trap_if fun h3 => trap_if fun h4 => trap_if fun h5 => trap_if fun h6 => trap_if fun h7 => trap_if fun h8 => trap_if fun h9 => trap_if fun h10 =>
    absurd ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩ no
theorem old_trap {σ : Type} (call : World σ) (w : σ) (b : inside s.m s.r.x19 452 2 = true) (g : ((((flagsAt s).setWidth 32 >>> 7) &&& 1#32) != 0#32) = false) (no : ¬All s) :
    Runs call Old.step (Old.L268 s) w .trap := by
  have now {t : Step L R} (h : t = .trap) : Runs call Old.step t w .trap := Runs.now (h ▸ rfl)
  by_cases e : Early s
  · refine Runs.eval (l := .L268_1) (by rw [first b e g]; rfl) ?_
    show Runs call Old.step (Old.L268_1 (one s)) w .trap
    cases c16 : inside s.m 0x2052000#64 2296 8
    · exact now (by delta Old.L268_1; dsimp only [one]; exact trap_if fun h => absurd (c16.symm.trans h) (by decide))
    refine Runs.eval (l := .L268_1_1) (by rw [second c16]; rfl) ?_
    show Runs call Old.step (Old.L268_1_1 (two s)) w .trap
    cases c17 : inside s.m 0x2053000#64 1128 8
    · exact now (by delta Old.L268_1_1; dsimp only [two]; exact trap_if fun h => absurd (c17.symm.trans h) (by decide))
    refine Runs.eval (l := .L268_1_1_1) (by rw [third c17]; rfl) ?_
    show Runs call Old.step (Old.L268_1_1_1 (three s)) w .trap
    exact now (by
      delta Old.L268_1_1_1; dsimp only [three, two, one]
      exact trap_if fun a1 => trap_if fun a2 => absurd ⟨e, c16, c17, a1, a2⟩ no)
  · exact now (by
      delta Old.L268; dsimp only
      unfold flagsAt at g
      simp only [b, g, Bool.not_true, Bool.false_eq_true, ite_false]
      exact trap_if fun h1 => trap_if fun h2 => trap_if fun h3 => trap_if fun h4 => trap_if fun h5 => trap_if fun h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ e)
end

section

variable {σ : Type} {call : World σ}
-- labels only one of the two has
def inner : L → Bool | .phase_y | .phase_y_1 | .L268_1 | .L268_1_1 | .L268_1_1_1 | .L268_1_1_1_1 => true | _ => false
abbrev I (l : L) (_ : St R) : Prop := inner l = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem keeps (w : σ) (l : L) (s : St R) (h : inner l = false) (n : l ≠ .L268) : Leads call (fun _ => I) (fun _ => True) (Old.step l s) w := by
  cases l <;> first | exact absurd rfl n | exact absurd h (by decide) | skip
  all_goals as_aux_lemma =>
    leads
    all_goals exact rfl
theorem keeps_last (w : σ) (s : St R) : Leads call (fun _ => I) (fun _ => True) (Old.step .L268_1_1_1_1 s) w := by
  leads
  all_goals exact rfl
theorem entry_keeps (c : Ctx) (m : Mem) (w : σ) : Leads call (fun _ => I) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact rfl

theorem shared (l : L) (s : St R) (h : inner l = false) (n : l ≠ .L268) : Old.step l s = New.step l s := by
  cases l <;> first | exact absurd rfl n | exact absurd h (by decide) | rfl
theorem meets (w : σ) (l : L) (s : St R) (h : I l s) : Meet call Old.step New.step I l s w := by
  by_cases el : l = .L268
  case neg => exact .same (shared l s h el) fun _ _ _ e => (keeps w l s h el).next e
  subst el
  cases b : inside s.m s.r.x19 452 2
  · have no {t : Step L R} : inside s.m s.r.x19 452 2 = true → t = .trap := fun h => absurd (b.symm.trans h) (by decide)
    have o : Old.L268 s = .trap := by delta Old.L268; dsimp only; exact trap_if no
    have n : New.L268 s = .trap := by delta New.L268; dsimp only; exact trap_if no
    exact .done (f := .trap) (Runs.now (by show (Old.L268 s).eval call w = _; rw [o]; rfl)) (Runs.now (by show (New.L268 s).eval call w = _; rw [n]; rfl))
  cases g : ((((flagsAt s).setWidth 32 >>> 7) &&& 1#32) != 0#32)
  · by_cases a : All s
    · have n := new_all b a g
      have o : Comes call Old.step 2 (Old.step .L268 s) w w .L268_1_1_1 (three s) :=
        ⟨w, .L268_1, one s, by show (Old.L268 s).eval call w = _; rw [first b a.toEarly g]; rfl, w, .L268_1_1, two s, by show (Old.L268_1 _).eval call w = _; rw [second a.c16]; rfl,
          by show (Old.L268_1_1 _).eval call w = _; rw [third a.c17]; rfl⟩
      have f := fourth a.aim a.arm
      by_cases t : BitVec.slt (reach s) (aim s - 0x99#32) = true
      · rw [if_pos t] at f n
        exact .again (o.goto (k := 0) (by show (Old.L268_1_1_1 _).eval call w = _; rw [f]; rfl)) (k := 0) (by show (New.L268 s).eval call w = _; rw [n]; rfl) rfl
      · rw [if_neg t] at f n
        obtain ⟨z, f1, f2⟩ := f
        exact meet_tail (lx := .L268_1_1_1_1) (ly := .phase_y_1) (o.goto (k := 0) (by show (Old.L268_1_1_1 _).eval call w = _; rw [f1]; rfl))
          (b := 1) ⟨w, .phase_y, ready s, by show (New.L268 s).eval call w = _; rw [n]; rfl, by show (New.phase_y _).eval call w = _; rw [f2]; rfl⟩ rfl (keeps_last w _)
    · exact .done (old_trap call w b g a) (Runs.now (by show (New.L268 s).eval call w = _; rw [new_trap b g a]; rfl))
  · have o : Old.L268 s = .goto .L3fc ⟨s.c, s.m, { s.r with x8 := flagsAt s }⟩ := by
      delta Old.L268; dsimp only; unfold flagsAt at g ⊢
      simp only [b, g, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    have n : New.L268 s = .goto .L3fc ⟨s.c, s.m, { s.r with x8 := flagsAt s }⟩ := by
      delta New.L268; dsimp only; unfold flagsAt at g ⊢
      simp only [b, g, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    exact .again (n := 0) (k := 0) (by show (Old.L268 s).eval call w = _; rw [o]; rfl) (by show (New.L268 s).eval call w = _; rw [n]; rfl) rfl

/- Inserter::update with the two folds does what it does without: for all registers, all memory and all that its callees do, one ends
exactly when the other does, in the same way (return, exception, trap), with the same Ctx, memory and calls. -/
theorem phase {σ : Type} (call : World σ) (w : σ) (c : Ctx) (m : Mem) (f : Final σ L R) :
    Runs call Old.step (Old.entry c m) w f ↔ Runs call New.step (New.entry c m) w f :=
  twins I (fun w l s h => meets w l s h) (fun _ _ _ e => (entry_keeps c m w).next e) f
end
end PhaseProof

theorem Proof.same : Spec.same := fun call w c m f => PhaseProof.phase call w c m f

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
