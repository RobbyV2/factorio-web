/- Doubles as exact numbers: `val x` is |x| in units of 2^-1074, and what `Fmt.round` keeps of the order. -/
prelude
import Rt
noncomputable section
namespace Rt.Fmt

theorem inf_D : D.inf = 2047 * 2 ^ 52 := by decide
theorem sign_D : D.sign = 2 ^ 63 := by decide
theorem low_D : D.low = -1074 := by decide

def val (x : Nat) : Nat := D.sig x * 2 ^ (D.ex x + 1074).toNat

theorem val_eq {x : Nat} : val x = if D.mag x / 2 ^ 52 = 0 then D.mag x else (D.mag x % 2 ^ 52 + 2 ^ 52) * 2 ^ (D.mag x / 2 ^ 52 - 1) := by
  unfold val Fmt.sig Fmt.ex
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, low_D, show D.man = 52 from rfl]
  split
  · rename_i h; rw [h]; simp
  · congr 2; omega

theorem mag_small {x : Nat} (h : x < 2 ^ 63) : D.mag x = x := by rw [Fmt.mag, sign_D, Nat.mod_eq_of_lt h]

theorem val_at {k r : Nat} (h : r ≤ 2 ^ 53) (g : k = 0 ∨ 2 ^ 52 ≤ r) (l : k * 2 ^ 52 + r < 2 ^ 63) : val (k * 2 ^ 52 + r) = r * 2 ^ k := by
  rw [val_eq, mag_small l]
  rcases Nat.lt_or_ge r (2 ^ 52) with a | a
  · have : k = 0 := by omega
    subst this
    rw [ite_eq_left (by omega)]; omega
  · rcases Nat.lt_or_ge r (2 ^ 53) with b | b
    · have e : (k * 2 ^ 52 + r) / 2 ^ 52 = k + 1 := by omega
      rw [ite_eq_right (by omega), e, show (k * 2 ^ 52 + r) % 2 ^ 52 + 2 ^ 52 = r by omega, Nat.add_sub_cancel]
    · have e : (k * 2 ^ 52 + r) / 2 ^ 52 = k + 2 := by omega
      rw [ite_eq_right (by omega), e, show (k * 2 ^ 52 + r) % 2 ^ 52 + 2 ^ 52 = 2 ^ 52 by omega, show k + 2 - 1 = k + 1 by omega,
        show (2 : Nat) ^ (k + 1) = 2 ^ k * 2 from Nat.pow_succ ..]
      have : r = 2 ^ 53 := by omega
      subst this; omega

-- every number is one of those
theorem val_split {x : Nat} (h : x < 2 ^ 63) : ∃ k r, x = k * 2 ^ 52 + r ∧ r < 2 ^ 53 ∧ (k = 0 ∨ 2 ^ 52 ≤ r) := by
  rcases Nat.lt_or_ge x (2 ^ 52) with a | a
  · exact ⟨0, x, by omega, by omega, .inl rfl⟩
  · exact ⟨x / 2 ^ 52 - 1, x % 2 ^ 52 + 2 ^ 52, by omega, by omega, .inr (by omega)⟩

theorem val_succ {x : Nat} (h : x + 1 < 2 ^ 63) : val x < val (x + 1) := by
  obtain ⟨k, r, e, l, g⟩ := val_split (x := x) (by omega)
  have h' : k * 2 ^ 52 + r ≤ 9223372036854775806 := by omega
  clear h; subst e
  have e1 := val_at (k := k) (r := r) (by omega) g (by omega)
  have e2 := val_at (k := k) (r := r + 1) (by omega) (by omega) (by omega)
  rw [Nat.add_assoc, e1, e2]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) (Nat.two_pow_pos k)

theorem val_mono {x y : Nat} (h : x ≤ y) (l : y < 2 ^ 63) : val x ≤ val y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (val_succ l))
theorem val_lt {x y : Nat} (h : x < y) (l : y < 2 ^ 63) : val x < val y :=
  Nat.lt_of_lt_of_le (val_succ (by omega)) (val_mono h l)
/- `round` in natural numbers: m * 2 ^ a in the units of `val` -/
def rnd (m a : Nat) : Nat :=
  let k := a + m.log2 - 52
  k * 2 ^ 52 + if k ≤ a then m * 2 ^ (a - k) else
    if 2 ^ (k - a - 1) < m % 2 ^ (k - a) ∨ 2 ^ (k - a - 1) = m % 2 ^ (k - a) ∧ m / 2 ^ (k - a) % 2 = 1 then m / 2 ^ (k - a) + 1 else m / 2 ^ (k - a)

theorem round_sign (s : Bool) (m : Nat) (e : Int) : D.round s m e = D.signed s (D.round false m e) := by
  unfold Fmt.round; split <;> rfl

theorem round_eq {m : Nat} (hm : m ≠ 0) {e : Int} (a : Nat) (h : e = a - 1074) : D.round false m e = Min.min (2047 * 2 ^ 52) (rnd m a) := by
  subst h
  unfold Fmt.round rnd
  rw [ite_eq_right hm]
  simp only [inf_D, low_D, Fmt.signed, show D.man = 52 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul, Bool.false_eq_true, ite_false]
  have q : Max.max ((a : Int) - 1074 + (m.log2 : Nat) - (52 : Nat)) (-1074) = ((a + m.log2 - 52 : Nat) : Int) - 1074 := by omega
  rw [q]
  generalize a + m.log2 - 52 = k
  rw [show (((k : Int) - 1074) - -1074).toNat = k by omega]
  by_cases c : k ≤ a
  · rw [ite_eq_left (show (k : Int) - 1074 ≤ a - 1074 by omega), ite_eq_left c, show ((a : Int) - 1074 - (k - 1074)).toNat = a - k by omega]
  · rw [ite_eq_right (show ¬ (k : Int) - 1074 ≤ a - 1074 by omega), ite_eq_right c, show ((k : Int) - 1074 - (a - 1074)).toNat = k - a by omega]

-- the kept digits
theorem rnd_floor {m : Nat} (hm : m ≠ 0) (a : Nat) : ∃ k r, r < 2 ^ 53 ∧ (k = 0 ∨ 2 ^ 52 ≤ r) ∧
    ((rnd m a = k * 2 ^ 52 + r ∧ r * 2 ^ k ≤ m * 2 ^ a ∧ m * 2 ^ a < (r + 1) * 2 ^ k) ∨
     (rnd m a = k * 2 ^ 52 + (r + 1) ∧ r * 2 ^ k < m * 2 ^ a ∧ m * 2 ^ a < (r + 1) * 2 ^ k)) ∧
    (m < 2 ^ 53 → rnd m a = k * 2 ^ 52 + r ∧ r * 2 ^ k = m * 2 ^ a) ∧ k = a + m.log2 - 52 := by
  have l1 := Nat.log2_self_le hm
  have l2 := @Nat.lt_log2_self m
  refine ⟨a + m.log2 - 52, if a + m.log2 - 52 ≤ a then m * 2 ^ (a - (a + m.log2 - 52)) else m / 2 ^ (a + m.log2 - 52 - a), ?_⟩
  unfold rnd
  by_cases c : a + m.log2 - 52 ≤ a
  · simp only [c, ite_true]
    have e : m * 2 ^ (a - (a + m.log2 - 52)) * 2 ^ (a + m.log2 - 52) = m * 2 ^ a := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel c]
    have p := Nat.two_pow_pos (a + m.log2 - 52)
    have big : m * 2 ^ (a - (a + m.log2 - 52)) < 2 ^ 53 := by
      refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)) ?_
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨big, ?_, .inl ⟨by trivial, Nat.le_of_eq e, ?_⟩, fun _ => ⟨by trivial, e⟩, by trivial⟩
    · rcases Nat.eq_zero_or_pos (a + m.log2 - 52) with z | z
      · exact .inl z
      · right
        refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ l1)
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [Nat.succ_mul, e]; omega
  · simp only [c, ite_false]
    have dp : 1 ≤ m.log2 - 52 := by omega
    rw [show a + m.log2 - 52 - a = m.log2 - 52 by omega]
    generalize hd : m.log2 - 52 = d at *
    rw [show a + m.log2 - 52 = d + a by omega]
    have P := Nat.two_pow_pos d
    have H := Nat.two_pow_pos (d - 1)
    have A := Nat.two_pow_pos a
    have dm := Nat.div_add_mod m (2 ^ d)
    have ml := Nat.mod_lt m P
    have low : 2 ^ 52 ≤ m / 2 ^ d := by
      rw [Nat.le_div_iff_mul_le P, ← Nat.pow_add, show 52 + d = m.log2 by omega]; exact l1
    have up : m / 2 ^ d < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul P, ← Nat.pow_add, show 53 + d = m.log2 + 1 by omega]; exact l2
    have lt : m * 2 ^ a < (m / 2 ^ d + 1) * 2 ^ (d + a) := by
      rw [Nat.pow_add, ← Nat.mul_assoc]
      refine Nat.mul_lt_mul_of_pos_right ?_ A
      rw [Nat.succ_mul, Nat.mul_comm]; omega
    refine ⟨up, .inr low, ?_, fun s => absurd (Nat.lt_of_le_of_lt l1 s) ?_, by trivial⟩
    · split
      · refine .inr ⟨rfl, ?_, lt⟩
        rw [Nat.pow_add, ← Nat.mul_assoc]
        refine Nat.mul_lt_mul_of_pos_right ?_ A
        rw [Nat.mul_comm]; omega
      · refine .inl ⟨rfl, ?_, lt⟩
        rw [Nat.pow_add, ← Nat.mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.mul_comm]; omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 53 ≤ m.log2 by omega)
      omega

-- rounding does not pass a number
theorem le_round {m : Nat} {e : Int} (a : Nat) (h : e = a - 1074) {y : Nat} (hy : y ≤ 2047 * 2 ^ 52) (v : val y ≤ m * 2 ^ a) : y ≤ D.round false m e := by
  by_cases hm : m = 0
  · subst hm
    rcases Nat.eq_zero_or_pos y with z | z
    · subst z; exact Nat.zero_le _
    · have := val_lt z (by omega); omega
  · rw [round_eq hm a h, Nat.le_min]
    refine ⟨hy, ?_⟩
    obtain ⟨k, r, rl, g, f, -, -⟩ := rnd_floor hm a
    rcases Nat.lt_or_ge (k * 2 ^ 52 + r) (2 ^ 63 - 1) with small | big
    · have : ¬ k * 2 ^ 52 + (r + 1) ≤ y := fun c => by
        have a1 := val_mono c (by omega)
        have a2 := val_at (k := k) (r := r + 1) (by omega) (by omega) (by omega)
        rw [a2] at a1
        rcases f with f | f <;> omega
      rcases f with f | f <;> omega
    · rcases f with f | f <;> omega
theorem round_le {m : Nat} {e : Int} (a : Nat) (h : e = a - 1074) {y : Nat} (hy : y ≤ 2047 * 2 ^ 52) (v : m * 2 ^ a ≤ val y) : D.round false m e ≤ y := by
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  · rw [round_eq hm a h]
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    obtain ⟨k, r, rl, g, f, -, -⟩ := rnd_floor hm a
    rcases Nat.lt_or_ge y (k * 2 ^ 52 + r) with c | c
    · exfalso
      rcases Nat.lt_or_ge (k * 2 ^ 52 + r) (2 ^ 63) with small | big
      · have a1 := val_lt c small
        rw [val_at (k := k) (r := r) (by omega) g small] at a1
        rcases f with f | f <;> omega
      · have a1 := val_mono hy (by omega)
        have a2 := val_at (k := 2046) (r := 2 ^ 52) (by omega) (by omega) (by omega)
        rw [show 2046 * 2 ^ 52 + 2 ^ 52 = 2047 * 2 ^ 52 by omega] at a2
        rw [a2] at a1
        have a3 : (2 : Nat) ^ 2046 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
        have a4 : 2 ^ 52 * 2 ^ k ≤ r * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        have a5 : 2 ^ 52 * 2 ^ 2046 < 2 ^ 52 * 2 ^ k := Nat.mul_lt_mul_of_pos_left a3 (by decide)
        have a6 : r * 2 ^ k ≤ m * 2 ^ a := by rcases f with f | f <;> omega
        exact absurd (Nat.lt_of_lt_of_le a5 (Nat.le_trans a4 (Nat.le_trans a6 (Nat.le_trans v a1)))) (Nat.lt_irrefl _)
    · rcases f with f | ⟨f1, f2, f3⟩
      · omega
      · rcases Nat.lt_or_ge y (k * 2 ^ 52 + (r + 1)) with c' | c'
        · have : y = k * 2 ^ 52 + r := by omega
          subst this
          rw [val_at (k := k) (r := r) (by omega) g (by omega)] at v; omega
        · omega

-- a number of 53 bits is kept
theorem round_exact {m : Nat} (hm : m < 2 ^ 53) {e : Int} (a : Nat) (h : e = a - 1074) (l : a ≤ 1990) :
    val (D.round false m e) = m * 2 ^ a ∧ D.round false m e < 2047 * 2 ^ 52 := by
  by_cases z : m = 0
  · subst z; rw [show D.round false 0 e = 0 from rfl, Nat.zero_mul]; decide
  · rw [round_eq z a h]
    obtain ⟨k, r, rl, g, -, f, ke⟩ := rnd_floor z a
    have ⟨f1, f2⟩ := f hm
    have : m.log2 < 53 := (Nat.log2_lt z).mpr hm
    rw [f1, Nat.min_eq_right (by omega), val_at (k := k) (r := r) (by omega) g (by omega), f2]
    exact ⟨rfl, by omega⟩

end Rt.Fmt
