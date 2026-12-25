/- When the clipped integer distance reaches the bound, the rounded floating-point distance does not lie below it. -/
prelude
import Lanes
import Arith
noncomputable section
namespace Rt.Fmt

abbrev unit : U64 := 0x3f70000000000000#64

theorem unit_facts : fin unit.toNat ∧ val unit.toNat = 2 ^ 52 * 2 ^ 1014 ∧ D.ex unit.toNat = -60 ∧ D.neg unit.toNat = false := by
  have t : unit.toNat = 0x3f70000000000000 := rfl
  have m : D.mag 0x3f70000000000000 = 0x3f70000000000000 := by decide
  have e : D.ex 0x3f70000000000000 = -60 := by decide
  have s : D.sig 0x3f70000000000000 = 2 ^ 52 := by decide
  rw [t]
  exact ⟨by unfold fin; rw [m]; decide, by unfold val; rw [e, s, show ((-60 : Int) + 1074).toNat = 1014 by decide], e, by decide⟩

-- an integer of 32 bits as a double
theorem of_int (x : U32) : fin (f64_s x).toNat ∧ val (f64_s x).toNat = x.toInt.natAbs * 2 ^ 1074 ∧ (x.toInt.natAbs = 0 → D.sig (f64_s x).toNat = 0) := by
  have h : x.toInt.natAbs < 2 ^ 53 := by have := x.toInt_lt; have := x.le_toInt; omega
  have ⟨v, l⟩ := round_exact h (e := 0) 1074 (by omega) (by omega)
  have t : (f64_s x).toNat = D.signed (x.toInt < 0) (D.round false x.toInt.natAbs 0) := by
    unfold f64_s Fmt.ofInt
    rw [round_sign, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (signed_lt _ (Nat.le_of_lt l))]
  have m := mag_signed (decide (x.toInt < 0)) (Nat.le_of_lt l)
  have m' := (mag_small (x := D.round false x.toInt.natAbs 0) (by omega)).symm
  have ⟨s, _, w⟩ := same_mag (m.trans m')
  rw [t]
  refine ⟨by unfold fin; rw [m]; exact l, w.trans v, fun z => ?_⟩
  rw [s, z]; decide

theorem of_int_wide (x : U32) : f64_s (x.signExtend 64) = f64_s x := by
  unfold f64_s; rw [BitVec.toInt_signExtend_of_le (by decide)]

-- a lane of the displacement in tiles, squared
def far (x : U32) : U64 := fmul64 (f64_s x) unit
def sqr (x : U32) : U64 := fmul64 (far x) (far x)

theorem natAbs_le (x : U32) : x.toInt.natAbs ≤ 2 ^ 31 := by have := x.toInt_lt; have := x.le_toInt; omega

theorem far_val (x : U32) : times64 (f64_s x) unit = far x ∧ fin (far x).toNat ∧ val (far x).toNat = x.toInt.natAbs * 2 ^ 1066 ∧
    (x.toInt.natAbs = 0 → D.sig (far x).toNat = 0) := by
  have ⟨fx, vx, z⟩ := of_int x
  have ⟨fu, vu, eu, _⟩ := unit_facts
  have h : x.toInt.natAbs < 2 ^ 53 := by have := natAbs_le x; omega
  have ⟨v, l⟩ := round_exact h (e := -8) 1066 (by omega) (by omega)
  have he : D.sig (f64_s x).toNat = 0 ∨ -1074 ≤ D.ex (f64_s x).toNat + D.ex unit.toNat := by
    by_cases c : x.toInt.natAbs = 0
    · exact .inl (z c)
    · right
      have := ex_of_val (x := (f64_s x).toNat) (j := 1074) (by rw [vx]; exact Nat.le_mul_of_pos_left _ (by omega))
      rw [eu]; omega
  have ⟨p, r, R, t⟩ := mul_fin fx fu he (W := x.toInt.natAbs * 2 ^ 1066) (by
    rw [vx, vu, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add])
  have e := R.exact (Nat.le_of_lt l) v
  subst e
  have m := mag_signed (D.neg (f64_s x).toNat != D.neg unit.toNat) (Nat.le_of_lt l)
  have ⟨s, _, w⟩ := same_mag (m.trans (mag_small (x := D.round false x.toInt.natAbs (-8)) (by omega)).symm)
  refine ⟨p, ?_, ?_, fun c => ?_⟩ <;> show _ <;> unfold far <;> rw [t]
  · unfold fin; rw [m]; exact l
  · exact w.trans v
  · rw [s, c]; decide

-- 2 ^ j as a double, for bounds
theorem two_pow (j : Nat) (h : j ≤ 1990) : ∃ y, y < top ∧ val y = 2 ^ j := by
  have ⟨v, l⟩ := round_exact (m := 1) (by decide) (e := j - 1074) j (by omega) h
  exact ⟨_, l, by rw [v, Nat.one_mul]⟩

theorem sqr_val (x : U32) : times64 (far x) (far x) = sqr x ∧ (sqr x).toNat < top ∧ val (sqr x).toNat ≤ 2 ^ 1120 ∧
    ∀ k, k < 2 ^ 53 → k ≤ x.toInt.natAbs * x.toInt.natAbs → k * 2 ^ 1058 ≤ val (sqr x).toNat := by
  have ⟨_, f, v, z⟩ := far_val x
  have he : D.sig (far x).toNat = 0 ∨ -1074 ≤ D.ex (far x).toNat + D.ex (far x).toNat := by
    by_cases c : x.toInt.natAbs = 0
    · exact .inl (z c)
    · right
      have := ex_of_val (x := (far x).toNat) (j := 1066) (by rw [v]; exact Nat.le_mul_of_pos_left _ (by omega))
      omega
  have ⟨p, r, R, t⟩ := mul_fin f f he (W := x.toInt.natAbs * x.toInt.natAbs * 2 ^ 1058) (by
    rw [v, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_mul_mul_comm, ← Nat.pow_add])
  rw [bne_self_eq_false] at t
  have t : (sqr x).toNat = r := t
  obtain ⟨y, yl, yv⟩ := two_pow 1120 (by decide)
  have b : x.toInt.natAbs * x.toInt.natAbs * 2 ^ 1058 ≤ val y := by
    rw [yv, show (1120 : Nat) = 62 + 1058 by rfl, Nat.pow_add (m := 62)]
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.mul_le_mul (natAbs_le x) (natAbs_le x)
    rwa [← Nat.pow_add] at this
  have hi := R.high y (Nat.le_of_lt yl) b
  refine ⟨p, by rw [t]; omega, ?_, fun k k53 kk => ?_⟩
  · rw [t, ← yv]; exact val_mono hi (by omega)
  · have ⟨kv, kl⟩ := round_exact k53 (e := -16) 1058 (by omega) (by omega)
    rw [t, ← kv]
    exact val_mono (R.low _ (Nat.le_of_lt kl) (by rw [kv]; exact Nat.mul_le_mul_right _ kk)) (by have := R.le; omega)

theorem sum_val (x y : U32) : plus64 (sqr x) (sqr y) = fadd64 (sqr x) (sqr y) ∧ (fadd64 (sqr x) (sqr y)).toNat < top ∧
    ∀ b, b ≤ top → val b ≤ val (sqr x).toNat + val (sqr y).toNat → b ≤ (fadd64 (sqr x) (sqr y)).toNat := by
  have ⟨_, fx, hx, _⟩ := sqr_val x
  have ⟨_, fy, hy, _⟩ := sqr_val y
  have ⟨p, R⟩ := add_fin fx fy
  obtain ⟨t, tl, tv⟩ := two_pow 1121 (by decide)
  refine ⟨p, ?_, R.low⟩
  have := R.high t (Nat.le_of_lt tl) (by
    rw [tv, show (2 : Nat) ^ 1121 = 2 ^ 1120 + 2 ^ 1120 by rw [← Nat.two_mul, ← Nat.pow_succ']]; exact Nat.add_le_add hx hy)
  omega

/-! The bound as an integer -/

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

theorem to_int {c n : Nat} (hc : c < top) (v : val c = n * 2 ^ 1074) (hi : Nat) : D.toInt 0 hi c = (Min.min hi n : Nat) := by
  have f := fin_low hc
  have ng := neg_low (x := c) (by omega)
  have e := ex_ge c
  unfold Fmt.toInt
  simp only [isNaN_fin f, isInf_fin f, ng, Bool.false_eq_true, ite_false, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have k : (if 0 ≤ D.ex c then D.sig c * 2 ^ (D.ex c).toNat else D.sig c / 2 ^ (-D.ex c).toNat) = n := by
    unfold val at v
    split
    · rename_i h
      rw [show (D.ex c + 1074).toNat = (D.ex c).toNat + 1074 by omega, Nat.pow_add, ← Nat.mul_assoc] at v
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 1074) v
    · have w : (1074 : Nat) = (-D.ex c).toNat + (D.ex c + 1074).toNat := by omega
      rw [show n * 2 ^ 1074 = n * 2 ^ ((-D.ex c).toNat + (D.ex c + 1074).toNat) by rw [← w], Nat.pow_add, ← Nat.mul_assoc] at v
      rw [Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) v, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [k]; omega

-- rounding up to an integer
theorem ceil_val {t : Nat} (h : t < top) : ∃ n, D.integral 2 t < top ∧ val (D.integral 2 t) = n * 2 ^ 1074 ∧ val t ≤ n * 2 ^ 1074 := by
  have f := fin_low h
  have ng := neg_low (x := t) (by omega)
  have e := ex_ge t
  unfold Fmt.integral
  simp only [isNaN_fin f, isInf_fin f, ng, Bool.false_eq_true, ite_false, Bool.false_or, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul,
    Bool.not_false, Bool.true_and]
  split
  · rename_i c
    have : val t = D.sig t * 2 ^ (D.ex t).toNat * 2 ^ 1074 := by
      unfold val; rw [Nat.mul_assoc, ← Nat.pow_add, show (D.ex t).toNat + 1074 = (D.ex t + 1074).toNat by omega]
    exact ⟨_, h, this, Nat.le_of_eq this⟩
  · rename_i c
    have sl := sig_lt t
    generalize hd : (-D.ex t).toNat = d
    have d1 : 1 ≤ d := by omega
    have P := Nat.two_pow_pos d
    have dm := Nat.div_add_mod (D.sig t) (2 ^ d)
    have ml := Nat.mod_lt (D.sig t) P
    have small : D.sig t / 2 ^ d < 2 ^ 52 := by
      rw [Nat.div_lt_iff_lt_mul P]
      refine Nat.lt_of_lt_of_le sl ?_
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    generalize hn : (if D.sig t % 2 ^ d ≠ 0 then D.sig t / 2 ^ d + 1 else D.sig t / 2 ^ d) = n
    have hn' : n < 2 ^ 53 ∧ D.sig t ≤ n * 2 ^ d := by
      rw [← hn]; split
      · refine ⟨by omega, ?_⟩; rw [Nat.succ_mul, Nat.mul_comm]; omega
      · refine ⟨by omega, ?_⟩; rw [Nat.mul_comm]; omega
    have ⟨v, l⟩ := round_exact hn'.1 (e := 0) 1074 (by omega) (by omega)
    refine ⟨n, ?_, ?_, ?_⟩
    · exact l
    · exact v
    · unfold val
      rw [show (1074 : Nat) = d + (D.ex t + 1074).toNat by omega, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hn'.2

abbrev scale : U64 := 0x40f0000000000000#64

theorem ceil_le {b : U64} (h : b.toNat ≤ 0x40cfff8000000000) :
    val b.toNat ≤ (trunc_u_i32_f64 (fceil64 (times64 b scale))).toNat * 2 ^ 1058 ∨ (trunc_u_i32_f64 (fceil64 (times64 b scale))).toNat = 2 ^ 32 - 1 := by
  have hb : b.toNat < top := by omega
  have f := fin_low hb
  have ng := neg_low (x := b.toNat) (by omega)
  have sf : fin 0x40f0000000000000 := by unfold fin; decide
  have se : D.ex 0x40f0000000000000 = -36 := by decide
  have ss : D.sig 0x40f0000000000000 = 2 ^ 52 := by decide
  have sn : D.neg 0x40f0000000000000 = false := by decide
  have e0 := ex_ge b.toNat
  have e1 : D.ex b.toNat ≤ -39 := by
    unfold Fmt.ex; rw [mag_small (by omega), low_D, show D.man = 52 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have ⟨v, l⟩ := round_exact (sig_lt b.toNat) (e := D.ex b.toNat + 16) (D.ex b.toNat + 1090).toNat (by omega) (by omega)
  have t : (times64 b scale).toNat = D.round false (D.sig b.toNat) (D.ex b.toNat + 16) := by
    have q : D.mul? b.toNat 0x40f0000000000000 = some (D.round false (D.sig b.toNat) (D.ex b.toNat + 16)) := by
      unfold Fmt.mul?
      simp only [isNaN_fin f, isNaN_fin sf, isInf_fin f, isInf_fin sf, Bool.or_self, Bool.false_eq_true, ite_false, ng, sn, bne_self_eq_false, se, ss]
      rw [round_shift (sig_lt _) 52 (by omega), show D.ex b.toNat + -36 + ((52 : Nat) : Int) = D.ex b.toNat + 16 by omega]
    simp only [times64, lift2, show scale.toNat = 0x40f0000000000000 from rfl, Fmt.plain, Fmt.orNaN, q]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have vt : val (times64 b scale).toNat = val b.toNat * 2 ^ 16 := by
    rw [t, v]; unfold val
    rw [Nat.mul_assoc, ← Nat.pow_add, show (D.ex b.toNat + 1074).toNat + 16 = (D.ex b.toNat + 1090).toNat by omega]
  obtain ⟨n, cl, cv, ct⟩ := ceil_val (t := (times64 b scale).toNat) (by rw [t]; exact l)
  have c : (fceil64 (times64 b scale)).toNat = D.integral 2 (times64 b scale).toNat := by
    unfold fceil64 lift1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have r : (trunc_u_i32_f64 (fceil64 (times64 b scale))).toNat = Min.min (2 ^ 32 - 1) n := by
    unfold trunc_u_i32_f64
    rw [c, show (2 ^ 32 - 1 : Int) = ((2 ^ 32 - 1 : Nat) : Int) by decide, to_int cl cv, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [r]
  rcases Nat.lt_or_ge n (2 ^ 32 - 1) with g | g
  · left
    rw [Nat.min_eq_right (by omega)]
    rw [vt, show (1074 : Nat) = 1058 + 16 by rfl, Nat.pow_add, ← Nat.mul_assoc] at ct
    exact Nat.le_of_mul_le_mul_right ct (by decide)
  · right; omega

/-! The integer distance -/

def clip (x : U32) : Nat := (Max.max (-2 ^ 15) (Min.min (2 ^ 15 - 1) x.toInt)).natAbs
theorem clip_le (x : U32) : clip x ≤ x.toInt.natAbs ∧ clip x ≤ 2 ^ 15 := by unfold clip; omega

theorem sat_toInt (x : U32) : (sat_s 16 x).toInt = Max.max (-2 ^ 15) (Min.min (2 ^ 15 - 1) x.toInt) := by
  unfold sat_s
  rw [show (16 : Nat) - 1 = 15 by rfl]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem square_sat (x : U32) : (sat_s 16 x).signExtend 32 * (sat_s 16 x).signExtend 32 = BitVec.ofNat 32 (clip x * clip x) := by
  have t : ((sat_s 16 x).signExtend 32).toInt = Max.max (-2 ^ 15) (Min.min (2 ^ 15 - 1) x.toInt) := by
    rw [BitVec.toInt_signExtend_of_le (by decide), sat_toInt]
  have e : (sat_s 16 x).signExtend 32 = BitVec.ofInt 32 (Max.max (-2 ^ 15) (Min.min (2 ^ 15 - 1) x.toInt)) := by rw [← t, BitVec.ofInt_toInt]
  rw [e, ← BitVec.ofInt_mul, ← BitVec.ofInt_natCast]
  congr 1
  unfold clip
  rw [Int.natCast_mul, Int.natAbs_mul_self']

theorem dot_clip (d : V128) :
    (lane 32 (dot_s 16 32 (narrow_s 32 16 d d) (narrow_s 32 16 d d)) 0).toNat = clip (lane 32 d 0) * clip (lane 32 d 0) + clip (lane 32 d 1) * clip (lane 32 d 1) := by
  have n0 : lane 16 (narrow_s 32 16 d d) 0 = sat_s 16 (lane 32 d 0) := by unfold narrow_s; rw [lane_lanes _ 0 (by decide)]; rfl
  have n1 : lane 16 (narrow_s 32 16 d d) 1 = sat_s 16 (lane 32 d 1) := by unfold narrow_s; rw [lane_lanes _ 1 (by decide)]; rfl
  unfold dot_s
  rw [lane_lanes _ 0 (by decide)]
  simp only [Nat.mul_zero, Nat.zero_add, n0, n1, square_sat]
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have cx := clip_le (lane 32 d 0)
  have cy := clip_le (lane 32 d 1)
  have qx := Nat.mul_le_mul cx.2 cx.2
  have qy := Nat.mul_le_mul cy.2 cy.2
  omega

-- why the scan may pass an item
theorem reject {d : V128} {b : U64} (g : (fle64 (f64_s 0#32) b && fle64 b (f64_s 0x3fff#32)) = true)
    (h : BitVec.ule (trunc_u_i32_f64 (fceil64 (times64 b scale))) (lane 32 (dot_s 16 32 (narrow_s 32 16 d d) (narrow_s 32 16 d d)) 0) = true) :
    flt64 (fadd64 (sqr (lane 32 d 0)) (sqr (lane 32 d 1))) b = false := by
  rw [BitVec.ule, decide_eq_true_eq, dot_clip] at h
  generalize lane 32 d 0 = x at *
  generalize lane 32 d 1 = y at *
  have ⟨_, lt, above⟩ := sum_val x y
  have nS := neg_low (x := (fadd64 (sqr x) (sqr y)).toNat) (by omega)
  have mS := mag_small (x := (fadd64 (sqr x) (sqr y)).toNat) (by omega)
  have z : f64_s 0#32 = 0#64 := by decide
  have u : f64_s 0x3fff#32 = 0x40cfff8000000000#64 := by decide
  rw [z, u, Bool.and_eq_true] at g
  unfold fle64 Fmt.le at g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨-, g1⟩, ⟨-, g2⟩⟩ := g
  rw [show D.key (0#64 : U64).toNat = 0 by decide] at g1
  rw [show D.key (0x40cfff8000000000#64 : U64).toNat = 0x40cfff8000000000 by decide] at g2
  unfold flt64 Fmt.lt
  suffices ¬ D.key (fadd64 (sqr x) (sqr y)).toNat < D.key b.toNat by simp [this]
  have kS : D.key (fadd64 (sqr x) (sqr y)).toNat = (fadd64 (sqr x) (sqr y)).toNat := by unfold Fmt.key; rw [nS, mS]; rfl
  rw [kS]
  cases nb : D.neg b.toNat
  · have kb : D.key b.toNat = D.mag b.toNat := by unfold Fmt.key; rw [nb]; rfl
    have low : b.toNat < 2 ^ 63 := by
      unfold Fmt.neg at nb
      rw [show D.man + D.exp = 63 from rfl, Nat.testBit_eq_decide_div_mod_eq] at nb
      have := b.isLt
      simp at nb; omega
    rw [mag_small low] at kb
    rw [kb] at g2 ⊢
    have g3 : b.toNat ≤ 0x40cfff8000000000 := by omega
    have a := above b.toNat (by omega) (by
      have ⟨_, _, _, sx⟩ := sqr_val x
      have ⟨_, _, _, sy⟩ := sqr_val y
      have cx := clip_le x
      have cy := clip_le y
      have qx := Nat.mul_le_mul cx.2 cx.2
      have qy := Nat.mul_le_mul cy.2 cy.2
      have sx := sx (clip x * clip x) (by omega) (Nat.mul_le_mul cx.1 cx.1)
      have sy := sy (clip y * clip y) (by omega) (Nat.mul_le_mul cy.1 cy.1)
      rcases ceil_le g3 with c | c
      · refine Nat.le_trans c (Nat.le_trans (Nat.mul_le_mul_right _ h) ?_)
        rw [Nat.add_mul]; exact Nat.add_le_add sx sy
      · omega)
    omega
  · have : D.key b.toNat ≤ 0 := by unfold Fmt.key; rw [nb]; simp
    omega
end Rt.Fmt
