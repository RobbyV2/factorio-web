prelude
import Arm
/- Rt computes FMAXNM, FMINNM and FCVTZS as Arm.lean says, for every bit pattern. -/
namespace Arm
open Rt
variable {f : Fmt}

theorem or_bit {x i : Nat} (h : x.testBit i = false) : x ||| 2 ^ i = x + 2 ^ i := by
  have h2 : x / 2 ^ i % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h; simp at h; omega
  have e : x = 2 ^ i * (x / 2 ^ i) + x % 2 ^ i := (Nat.div_add_mod x (2 ^ i)).symm
  have r : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have o : ∀ q, 2 ^ i * q + x % 2 ^ i = 2 ^ i * q ||| x % 2 ^ i := fun q => Nat.two_pow_add_eq_or_of_lt r q
  have s : x + 2 ^ i = 2 ^ i * (x / 2 ^ i + 1) + x % 2 ^ i := by rw [Nat.mul_add]; omega
  rw [s, o, ← Nat.div_add_mod (x / 2 ^ i) 2, h2, Nat.add_zero, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ,
    Nat.add_comm _ (2 ^ i), Nat.add_comm (2 ^ i)]
  have t : 2 ^ (i + 1) * (x / 2 ^ i / 2) + 2 ^ i = 2 ^ (i + 1) * (x / 2 ^ i / 2) ||| 2 ^ i :=
    Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_succ (by decide)) _
  rw [t, Nat.or_assoc, Nat.or_comm (2 ^ i), ← Nat.or_assoc]
  congr 1
  conv => lhs; rw [e, o]
  congr 1
  rw [Nat.pow_succ, Nat.mul_assoc]; congr 1; omega

-- what a format has to have
structure Good (f : Fmt) : Prop where
  man : 1 ≤ f.man
  exp : 1 ≤ f.exp

theorem pow_facts (g : Good f) : 2 ^ f.man = 2 * 2 ^ (f.man - 1) ∧ 0 < 2 ^ (f.man - 1) ∧ 2 ≤ 2 ^ f.exp ∧ f.sign = 2 ^ f.man * 2 ^ f.exp
    ∧ f.inf = (2 ^ f.exp - 1) * 2 ^ f.man ∧ f.quiet = 2 ^ (f.man - 1) := by
  obtain ⟨m, e⟩ := g
  refine ⟨?_, Nat.two_pow_pos _, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.pow_succ', Nat.succ_eq_add_one]; congr 1; omega
  · exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) e)
  · rw [Fmt.sign, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add]
  · rw [Fmt.inf, Nat.shiftLeft_eq]
  · rw [Fmt.quiet, Nat.shiftLeft_eq, Nat.one_mul]

theorem mag_eq (g : Good f) (x : Nat) : f.mag x = fraction f x + 2 ^ f.man * exponent f x := by
  rw [Fmt.mag, (pow_facts g).2.2.2.1, Nat.mod_mul]; rfl

theorem fraction_lt (x : Nat) : fraction f x < 2 ^ f.man := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem exponent_lt (x : Nat) : exponent f x < 2 ^ f.exp := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sign_eq (x : Nat) : f.neg x = sign f x := by
  rw [Fmt.neg, Nat.testBit_eq_decide_div_mod_eq]; rfl

-- the units of a magnitude
def scale (f : Fmt) (m : Nat) : Nat := if m / 2 ^ f.man = 0 then m % 2 ^ f.man else (2 ^ f.man + m % 2 ^ f.man) * 2 ^ (m / 2 ^ f.man - 1)

theorem units_eq (g : Good f) (x : Nat) : units f x = scale f (f.mag x) := by
  have p := Nat.two_pow_pos f.man
  have h1 : f.mag x / 2 ^ f.man = exponent f x := by
    rw [mag_eq g, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (fraction_lt x), Nat.zero_add]
  have h2 : f.mag x % 2 ^ f.man = fraction f x := by
    rw [mag_eq g, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fraction_lt x)]
  rw [units, scale, h1, h2]

theorem scale_mono {m n : Nat} (h : m < n) : scale f m < scale f n := by
  have p := Nat.two_pow_pos f.man
  have r := Nat.mod_lt m p
  have ds : m / 2 ^ f.man ≤ n / 2 ^ f.man := Nat.div_le_div_right (Nat.le_of_lt h)
  have em := Nat.div_add_mod m (2 ^ f.man)
  have en := Nat.div_add_mod n (2 ^ f.man)
  unfold scale
  revert ds em en r
  generalize m / 2 ^ f.man = qm, n / 2 ^ f.man = qn, m % 2 ^ f.man = rm, n % 2 ^ f.man = rn
  intro r ds em en
  rcases Nat.lt_or_eq_of_le ds with d | d
  · rw [if_neg (show qn ≠ 0 by omega)]
    have k : 2 ^ f.man * 2 ^ (qn - 1) ≤ (2 ^ f.man + rn) * 2 ^ (qn - 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    refine Nat.lt_of_lt_of_le ?_ k
    split
    · exact Nat.lt_of_lt_of_le r (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rename_i z
      calc (2 ^ f.man + rm) * 2 ^ (qm - 1)
          < (2 ^ f.man * 2) * 2 ^ (qm - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2 ^ f.man * 2 ^ (qm) := by
            rw [Nat.mul_assoc, ← Nat.pow_succ']; congr 2; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← d] at en ⊢
    have q : rm < rn := by omega
    split
    · exact q
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem scale_zero : scale f 0 = 0 := by simp [scale]

theorem scale_lt {m n : Nat} : scale f m < scale f n ↔ m < n := by
  refine ⟨fun h => ?_, scale_mono⟩
  rcases Nat.lt_trichotomy m n with l | e | l
  · exact l
  · subst e; exact absurd h (Nat.lt_irrefl _)
  · exact absurd (Nat.lt_trans h (scale_mono l)) (Nat.lt_irrefl _)

theorem scale_eq_zero {m : Nat} : scale f m = 0 ↔ m = 0 := by
  rcases Nat.eq_zero_or_pos m with e | l
  · subst e; simp [scale_zero]
  · have := scale_mono (f := f) l; rw [scale_zero] at this; omega

-- `key` of Rt orders as the value does
theorem value_lt (g : Good f) (a b : Nat) : value f a < value f b ↔ f.key a < f.key b := by
  have h1 := scale_lt (f := f) (m := f.mag a) (n := f.mag b)
  have h2 := scale_lt (f := f) (m := f.mag b) (n := f.mag a)
  have h3 := scale_eq_zero (f := f) (m := f.mag a)
  have h4 := scale_eq_zero (f := f) (m := f.mag b)
  simp only [value, Fmt.key, sign_eq, units_eq g]
  split <;> split <;> omega
theorem value_eq (g : Good f) (a b : Nat) : value f a = value f b ↔ f.key a = f.key b := by
  have h1 := value_lt g a b
  have h2 := value_lt g b a
  omega
theorem value_zero (g : Good f) (a : Nat) : value f a = 0 ↔ f.mag a = 0 := by
  have h3 := scale_eq_zero (f := f) (m := f.mag a)
  simp only [value, units_eq g]
  split <;> omega

theorem nan_eq (g : Good f) (x : Nat) : nan f x = f.isNaN x := by
  have ⟨_, _, e2, _, i, _⟩ := pow_facts g
  have l := exponent_lt (f := f) x
  have r := fraction_lt (f := f) x
  rw [nan, Fmt.isNaN, mag_eq g, i, Nat.mul_comm (2 ^ f.exp - 1)]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨e, z⟩; rw [e]; omega
  · intro h
    have : exponent f x = 2 ^ f.exp - 1 := by
      apply Decidable.byContradiction; intro c
      have : 2 ^ f.man * (exponent f x + 1) ≤ 2 ^ f.man * (2 ^ f.exp - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this; omega
    rw [this] at h ⊢
    exact ⟨rfl, by omega⟩

theorem quiet_bit (g : Good f) (x : Nat) : x.testBit (f.man - 1) = decide (2 ^ (f.man - 1) ≤ fraction f x) := by
  have ⟨m, p, _⟩ := pow_facts g
  rw [Nat.testBit_eq_decide_div_mod_eq, fraction, m, Nat.mul_comm, Nat.mod_mul]
  apply decide_eq_decide.mpr
  have := Nat.mod_lt x p
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ (f.man - 1))
  rcases this with h | h <;> rw [h] <;> omega

theorem snan_eq (g : Good f) (x : Nat) : signaling f x = f.snan x := by
  rw [Fmt.snan, quiet_bit g, signaling, quiet, nan_eq g]
  cases f.isNaN x <;> simp

theorem parts (g : Good f) {x : Nat} (h : x < 2 * f.sign) : x = f.mag x + zero f (sign f x) := by
  have ⟨_, _, _, s, _⟩ := pow_facts g
  have p : 0 < f.sign := by rw [s]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have e : 2 ^ (f.man + f.exp) = f.sign := by rw [s, Nat.pow_add]
  have q : x / f.sign < 2 := (Nat.div_lt_iff_lt_mul p).mpr h
  have d := Nat.div_add_mod x f.sign
  rw [zero, sign, e, Fmt.mag]
  have : x / f.sign = 0 ∨ x / f.sign = 1 := by
    revert q; generalize x / f.sign = q; intro q; omega
  rcases this with t | t <;> rw [t] at d ⊢ <;> simp <;> omega

/-! FMAXNM and FMINNM -/

theorem quiet_add (g : Good f) {x : Nat} (h : signaling f x = true) : x + 2 ^ (f.man - 1) = x ||| f.quiet := by
  rw [snan_eq g, Fmt.snan] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [(pow_facts g).2.2.2.2.2, or_bit h.2]

theorem infinity_facts (g : Good f) (s : Bool) : f.mag (infinity f s) = f.inf ∧ sign f (infinity f s) = s ∧ f.isNaN (infinity f s) = false := by
  have ⟨_, _, e2, si, i, _⟩ := pow_facts g
  have p : 0 < 2 ^ f.man := Nat.two_pow_pos _
  have l : f.inf < f.sign := by rw [i, si, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) p
  have z : zero f s = f.sign * (if s then 1 else 0) := by rw [zero, si, Nat.pow_add]; cases s <;> simp
  have m : f.mag (infinity f s) = f.inf := by
    rw [infinity, Fmt.mag, ← i, z, Nat.mul_add_mod, Nat.mod_eq_of_lt l]
  refine ⟨m, ?_, ?_⟩
  · rw [sign, Nat.pow_add, ← si, infinity, ← i, z, Nat.mul_add_div (by omega), Nat.div_eq_of_lt l]; cases s <;> rfl
  · rw [Fmt.isNaN, m]; simp

-- FMAXNM and FMINNM as Rt has them, on every pair of bit patterns
section
variable (g : Good f) {a b : Nat} (ha : a < 2 * f.sign) (hb : b < 2 * f.sign)
include g ha hb

theorem kinds (x : Nat) : signaling f x = (f.isNaN x && !quiet f x) ∧ (quiet f x = true → f.isNaN x = true) := by
  rw [signaling, nan_eq g]
  refine ⟨rfl, fun h => ?_⟩
  rw [quiet] at h; simp at h; rw [← nan_eq g]; exact h.1

theorem both_zero (z : f.mag a = 0) (y : f.mag b = 0) :
    a &&& b = zero f (sign f a && sign f b) ∧ a ||| b = zero f (sign f a || sign f b) := by
  have pa := parts g ha; have pb := parts g hb
  rw [z, Nat.zero_add] at pa; rw [y, Nat.zero_add] at pb
  rw [pa, pb]
  have sa : sign f a = sign f (zero f (sign f a)) := by rw [← pa]
  have sb : sign f b = sign f (zero f (sign f b)) := by rw [← pb]
  rw [← sa, ← sb]
  cases sign f a <;> cases sign f b <;> simp [zero]

theorem same_key (h : f.key a = f.key b) (z : f.mag a ≠ 0) : a = b := by
  have pa := parts g ha; have pb := parts g hb
  simp only [Fmt.key, sign_eq] at h
  have : sign f a = sign f b ∧ f.mag a = f.mag b := by
    revert h; cases sign f a <;> cases sign f b <;> simp <;> omega
  rw [pa, pb, this.1, this.2]

theorem max_eq (na : f.isNaN a = false) (nb : f.isNaN b = false) : FPMax f a b = f.maxnm a b ∧ FPMin f a b = f.minnm a b := by
  have pa := parts g ha; have pb := parts g hb
  have p : process f a b = none := by simp [process, snan_eq g, nan_eq g, Fmt.snan, na, nb]
  have vz := value_zero g; have vl := value_lt g; have ve := value_eq g
  have bz := both_zero g ha hb
  have sk := same_key g ha hb
  have kn : ∀ x, sign f x = false → f.mag x = 0 → 0 ≤ f.key x := by intro x _ z; simp [Fmt.key, z]
  have k0 : ∀ x, f.mag x = 0 → f.key x = 0 := by intro x z; simp [Fmt.key, z]
  have ks : ∀ x, f.key x < 0 → sign f x = true := by
    intro x h; rw [Fmt.key, sign_eq] at h; split at h
    · assumption
    · omega
  have kp : ∀ x, 0 < f.key x → sign f x = false := by
    intro x h; rw [Fmt.key, sign_eq] at h; split at h
    · omega
    · rename_i n; exact Bool.eq_false_iff.mpr n
  simp only [FPMax, FPMin, p, Option.getD_none, Fmt.maxnm, Fmt.minnm, Fmt.lt, Fmt.eq, na, nb, GT.gt, vl, vz, Bool.not_false,
    Bool.true_and, decide_eq_true_eq, beq_iff_eq]
  rcases Int.lt_trichotomy (f.key a) (f.key b) with h | h | h
  · have n : ¬ f.key b < f.key a := by omega
    simp only [h, n, ite_true, ite_false]
    constructor
    · split
      · rename_i z; rw [ks a (by rw [k0 b z] at h; exact h), Bool.true_and]; omega
      · rfl
    · split
      · rename_i z; rw [kp b (by rw [k0 a z] at h; exact h), Bool.or_false]; omega
      · rfl
  · rw [h]; simp only [Int.lt_irrefl, ite_false, ite_true]
    by_cases z : f.mag b = 0
    · have y : f.mag a = 0 := by
        have := k0 b z; rw [← vz, (ve a b).mpr h, vz]; exact z
      simp only [z, ite_true]; exact ⟨(bz y z).1.symm, (bz y z).2.symm⟩
    · have y : f.mag a ≠ 0 := by rw [Ne, ← vz, (ve a b).mpr h, vz]; exact z
      have e := sk h y
      simp only [z, ite_false]; subst e; exact ⟨(Nat.and_self a).symm, (Nat.or_self a).symm⟩
  · have n : ¬ f.key a < f.key b := by omega
    simp only [h, n, ite_true, ite_false]
    constructor
    · split
      · rename_i z; rw [ks b (by rw [k0 a z] at h; exact h), Bool.and_true]; omega
      · rfl
    · split
      · rename_i z; rw [kp a (by rw [k0 b z] at h; exact h), Bool.false_or]; omega
      · rfl
end

-- against the infinity that loses, the number wins
theorem against (g : Good f) {a : Nat} (ha : a < 2 * f.sign) (na : f.isNaN a = false) :
    FPMax f (infinity f true) a = a ∧ FPMax f a (infinity f true) = a ∧ FPMin f (infinity f false) a = a ∧ FPMin f a (infinity f false) = a := by
  have pa := parts g ha
  have ⟨m1, s1, n1⟩ := infinity_facts g true
  have ⟨m0, s0, n0⟩ := infinity_facts g false
  have le : f.mag a ≤ f.inf := by rw [Fmt.isNaN] at na; simpa using na
  have ⟨_, _, e2, _, i, _⟩ := pow_facts g
  have ip : 0 < f.inf := by rw [i]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have p1 : process f (infinity f true) a = none := by simp [process, snan_eq g, nan_eq g, Fmt.snan, na, n1]
  have p2 : process f a (infinity f true) = none := by simp [process, snan_eq g, nan_eq g, Fmt.snan, na, n1]
  have p3 : process f (infinity f false) a = none := by simp [process, snan_eq g, nan_eq g, Fmt.snan, na, n0]
  have p4 : process f a (infinity f false) = none := by simp [process, snan_eq g, nan_eq g, Fmt.snan, na, n0]
  have k1 : f.key (infinity f true) = -f.inf := by simp [Fmt.key, sign_eq, s1, m1]
  have k0 : f.key (infinity f false) = f.inf := by simp [Fmt.key, sign_eq, s0, m0]
  have ka : f.key a = if sign f a then -(f.mag a : Int) else f.mag a := by rw [Fmt.key, sign_eq]
  have full : ∀ s, sign f a = s → f.mag a = f.inf → infinity f s = a := by
    intro s h m; rw [pa, m, h, infinity, i, Nat.add_comm]
  simp only [FPMax, FPMin, p1, p2, p3, p4, Option.getD_none, GT.gt, value_lt g, value_zero g, k1, k0, s1, s0, Bool.true_and,
    Bool.and_true, Bool.false_or, Bool.or_false]
  have fin : (if f.mag a = 0 then zero f (sign f a) else a) = a := by split <;> omega
  have lo : ¬ f.key a < -f.inf ∧ ¬ f.key a > f.inf := by rw [ka]; split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [if_neg lo.1]; exact fin
  · by_cases h : -(f.inf : Int) < f.key a
    · simp only [h, ite_true]; exact fin
    · have : sign f a = true ∧ f.mag a = f.inf := by revert h; rw [ka]; cases sign f a <;> simp <;> omega
      simp only [h, ite_false]; rw [m1, if_neg (by omega)]; exact full _ this.1 this.2
  · rw [if_neg lo.2]; exact fin
  · by_cases h : f.key a < (f.inf : Int)
    · simp only [h, ite_true]; exact fin
    · have : sign f a = false ∧ f.mag a = f.inf := by revert h; rw [ka]; cases sign f a <;> simp <;> omega
      simp only [h, ite_false]; rw [m0, if_neg (by omega)]; exact full _ this.1 this.2

theorem maxnm_eq (g : Good f) {a b : Nat} (ha : a < 2 * f.sign) (hb : b < 2 * f.sign) :
    f.maxnm a b = FPMaxNum f a b ∧ f.minnm a b = FPMinNum f a b := by
  have ⟨ka, qa⟩ := kinds g ha hb a
  have ⟨kb, qb⟩ := kinds g ha hb b
  have ta := quiet_add g (x := a); have tb := quiet_add g (x := b)
  have inf1 : ∀ s, signaling f (infinity f s) = false ∧ nan f (infinity f s) = false := by
    intro s; rw [snan_eq g, nan_eq g, Fmt.snan, (infinity_facts g s).2.2]; simp
  have order : f.isNaN a = true ∨ f.isNaN b = true → f.maxnm a b = f.nannm a b ∧ f.minnm a b = f.nannm a b := by
    intro h; rcases h with h | h <;> simp [Fmt.maxnm, Fmt.minnm, Fmt.lt, Fmt.eq, h]
  by_cases na : f.isNaN a = true
  · rw [(order (.inl na)).1, (order (.inl na)).2]
    by_cases a1 : quiet f a = true
    · by_cases nb : f.isNaN b = true
      · by_cases b1 : quiet f b = true
        · simp [FPMaxNum, FPMinNum, Fmt.nannm, a1, b1, FPMax, FPMin, process, ka, kb, na, nb, ← snan_eq g, nan_eq g]
        · have s : signaling f b = true := by simp [kb, nb, b1]
          simp [FPMaxNum, FPMinNum, Fmt.nannm, a1, b1, FPMax, FPMin, process, ka, na, s, ← snan_eq g, inf1, tb s]
      · have nb : f.isNaN b = false := by simpa using nb
        have b1 : quiet f b = false := by cases h : quiet f b <;> simp_all
        have := against g hb nb
        simp [FPMaxNum, FPMinNum, Fmt.nannm, a1, b1, ka, kb, na, nb, ← snan_eq g, this]
    · have s : signaling f a = true := by simp [ka, na, a1]
      have a1 : quiet f a = false := by simpa using a1
      cases b1 : quiet f b <;>
        simp [FPMaxNum, FPMinNum, Fmt.nannm, a1, b1, FPMax, FPMin, process, s, ← snan_eq g, ta s]
  · have na : f.isNaN a = false := by simpa using na
    have a1 : quiet f a = false := by cases h : quiet f a <;> simp_all
    by_cases nb : f.isNaN b = true
    · rw [(order (.inr nb)).1, (order (.inr nb)).2]
      by_cases b1 : quiet f b = true
      · have := against g ha na
        simp [FPMaxNum, FPMinNum, Fmt.nannm, a1, b1, ka, kb, na, nb, ← snan_eq g, this]
      · have s : signaling f b = true := by simp [kb, nb, b1]
        have b1 : quiet f b = false := by simpa using b1
        simp [FPMaxNum, FPMinNum, Fmt.nannm, a1, b1, FPMax, FPMin, process, ka, na, s, ← snan_eq g, tb s]
    · have nb : f.isNaN b = false := by simpa using nb
      have b1 : quiet f b = false := by cases h : quiet f b <;> simp_all
      have := max_eq g ha hb na nb
      simp [FPMaxNum, FPMinNum, a1, b1, this]

/-! FCVTZS -/

-- rounding toward zero drops the units below one
theorem toward_zero (s : Bool) (u o : Nat) (p : 0 < o) :
    (let v : Int := if s then -(u : Int) else u
     let down := v / o
     if v % o ≠ 0 ∧ down < 0 then down + 1 else down) = if s then -((u / o : Nat) : Int) else (u / o : Nat) := by
  have d := Nat.div_add_mod u o
  have l := Nat.mod_lt u p
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    rw [if_neg]
    · rfl
    · intro h; exact absurd h.2 (by have : (0 : Int) ≤ (u : Int) / o := Int.ediv_nonneg (by omega) (by omega); omega)
  · simp only [ite_true]
    by_cases z : u % o = 0
    · have e : (u : Int) = o * ((u / o : Nat) : Int) := by rw [← Int.natCast_mul]; omega
      have m : (-(u : Int)) % o = 0 := by rw [e, ← Int.mul_neg]; exact Int.mul_emod_right _ _
      rw [if_neg (by simp [m]), e, ← Int.mul_neg, Int.mul_ediv_cancel_left _ (by omega)]
    · have e : -(u : Int) = (o - (u % o : Nat) : Int) + o * (-((u / o : Nat) : Int) - 1) := by
        have : (u : Int) = o * ((u / o : Nat) : Int) + (u % o : Nat) := by rw [← Int.natCast_mul]; omega
        rw [Int.mul_sub, Int.mul_neg]; omega
      have q : (-(u : Int)) / o = -((u / o : Nat) : Int) - 1 := by
        rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
      have r : (-(u : Int)) % o = o - (u % o : Nat) := by
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have n : (0 : Int) ≤ (u / o : Nat) := Int.natCast_nonneg _
      rw [q, r, if_pos ⟨by omega, by omega⟩]; omega

-- the whole part of a magnitude as Rt takes it
theorem whole (g : Good f) (a : Nat) :
    (if 0 ≤ f.ex a then f.sig a <<< (f.ex a).toNat else f.sig a >>> (-f.ex a).toNat) = units f a / 2 ^ (2 ^ (f.exp - 1) + f.man - 2) := by
  have e1 : 1 ≤ 2 ^ (f.exp - 1) := Nat.two_pow_pos _
  have m1 := g.man
  have low : f.low = -((2 ^ (f.exp - 1) + f.man - 2 : Nat) : Int) := by
    have c : ((2 ^ (f.exp - 1) : Nat) : Int) = (2 : Int) ^ (f.exp - 1) := by simp
    rw [Fmt.low, ← c]; omega
  rw [units_eq g, Fmt.ex, Fmt.sig, low, scale, Nat.shiftRight_eq_div_pow,
    show 1 <<< f.man = 2 ^ f.man by rw [Nat.shiftLeft_eq, Nat.one_mul]]
  generalize 2 ^ (f.exp - 1) + f.man - 2 = k
  have em := Nat.div_add_mod (f.mag a) (2 ^ f.man)
  by_cases z : f.mag a / 2 ^ f.man = 0
  · rw [z] at em ⊢
    simp only [ite_true]
    by_cases k0 : k = 0
    · subst k0; simp; omega
    · rw [if_neg (by omega), Nat.shiftRight_eq_div_pow]
      congr 1
      · omega
      · congr 1; omega
  · rw [if_neg z, if_neg z]
    have q1 : 0 < f.mag a / 2 ^ f.man := Nat.pos_of_ne_zero z
    revert q1; generalize f.mag a / 2 ^ f.man = q; intro q1
    rw [Nat.add_comm (f.mag a % 2 ^ f.man)]
    generalize 2 ^ f.man + f.mag a % 2 ^ f.man = s
    split
    · rw [Nat.shiftLeft_eq, show q - 1 = k + (q - 1 - k) by omega, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      congr 2; omega
    · rw [Nat.shiftRight_eq_div_pow, show k = (k - (q - 1)) + (q - 1) by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
      congr 2; omega

-- FCVTZS and FCVTZU as Rt has them, on every bit pattern
theorem toInt_eq (g : Good f) {lo hi : Int} (l : lo ≤ 0) (h : 0 ≤ hi) (l' : -2 ^ 2 ^ (f.exp - 1) ≤ lo) (h' : hi ≤ 2 ^ 2 ^ (f.exp - 1))
    (e : 2 ≤ f.exp) (a : Nat) : f.toInt lo hi a = FPToFixed f lo hi a := by
  rw [Fmt.toInt, FPToFixed, nan_eq g]
  cases f.isNaN a
  · have t := toward_zero (sign f a) (units f a) (2 ^ (2 ^ (f.exp - 1) + f.man - 2)) (Nat.two_pow_pos _)
    simp only [Bool.false_eq_true, ite_false, value]
    simp only at t; rw [show ((2 : Int) ^ (2 ^ (f.exp - 1) + f.man - 2)) = ((2 ^ (2 ^ (f.exp - 1) + f.man - 2) : Nat) : Int) by simp, t, sign_eq,
      ← whole g a]
    split
    · rename_i i
      have big : units f a / 2 ^ (2 ^ (f.exp - 1) + f.man - 2) = 2 ^ 2 ^ (f.exp - 1) := by
        have m : f.mag a = f.inf := by simpa [Fmt.isInf] using i
        have ⟨_, _, e2, _, inf, _⟩ := pow_facts g
        have p := Nat.two_pow_pos f.man
        have two : 2 ^ f.exp = 2 ^ (f.exp - 1) + 2 ^ (f.exp - 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
        have half : 2 ≤ 2 ^ (f.exp - 1) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega))
        have m1 := g.man
        rw [units_eq g, m, inf, scale, Nat.mul_div_cancel _ p, Nat.mul_mod_left, if_neg (by omega), Nat.add_zero, ← Nat.pow_add,
          Nat.pow_div (by omega) (by decide)]
        congr 1; omega
      rw [whole g a, big]
      have c : ((2 ^ 2 ^ (f.exp - 1) : Nat) : Int) = 2 ^ 2 ^ (f.exp - 1) := by simp
      rw [c]
      revert l' h'; generalize (2 : Int) ^ 2 ^ (f.exp - 1) = b; intro l' h'
      cases sign f a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> (try split) <;> omega
    · generalize (if 0 ≤ f.ex a then f.sig a <<< (f.ex a).toNat else f.sig a >>> (-f.ex a).toNat) = n
      cases sign f a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> (try split) <;> omega
  · simp only [ite_true]
    simp; omega

-- with bounds no kernel has to write out
theorem fixed_eq (g : Good f) (e : 7 ≤ f.exp) {lo hi : Int} (l : lo ≤ 0) (h : 0 ≤ hi) (l' : -2 ^ 64 ≤ lo) (h' : hi ≤ 2 ^ 64) (a : Nat) :
    f.toInt lo hi a = FPToFixed f lo hi a := by
  have p : (64 : Nat) ≤ 2 ^ (f.exp - 1) := Nat.pow_le_pow_right (n := 2) (i := 6) (by decide) (by omega)
  have b : ((2 ^ 64 : Nat) : Int) ≤ ((2 ^ 2 ^ (f.exp - 1) : Nat) : Int) := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) p)
  have c : ((2 ^ 2 ^ (f.exp - 1) : Nat) : Int) = 2 ^ 2 ^ (f.exp - 1) := by simp
  have d : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
  rw [c, d] at b
  exact toInt_eq g l h (Int.le_trans (Int.neg_le_neg b) l') (Int.le_trans h' b) (by omega) a

theorem goodD : Good Fmt.D := ⟨by decide, by decide⟩
theorem goodS : Good Fmt.S := ⟨by decide, by decide⟩
end Arm
