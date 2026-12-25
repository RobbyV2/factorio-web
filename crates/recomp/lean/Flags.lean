prelude
import Number
/- Rt sets and tests flags as Arm.lean says, for all operands. -/
namespace Arm
open Rt
variable {w : Nat}

theorem hold (p : Flags) (k : Nat) : Rt.cond p.n p.z p.c p.v k = ConditionHolds p k := by
  unfold Rt.cond ConditionHolds Rt.flip
  rw [Bool.and_comm (!p.z)]; rfl

-- the flags of a sum
theorem sum_flags (a b : BitVec w) (ci : Bool) :
    AddWithCarry a b ci = ⟨(a + b + BitVec.ofNat w ci.toNat).msb, a + b + BitVec.ofNat w ci.toNat == 0,
      decide (2 ^ w ≤ a.toNat + b.toNat + ci.toNat), decide ((a + b + BitVec.ofNat w ci.toNat).toInt ≠ a.toInt + b.toInt + ci.toNat)⟩ := by
  have e : BitVec.ofNat w (a.toNat + b.toNat + ci.toNat) = a + b + BitVec.ofNat w ci.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
  unfold AddWithCarry
  simp only [e]
  congr 1
  apply decide_eq_decide.mpr
  rw [← e, BitVec.toNat_ofNat]
  constructor
  · intro h; exact Nat.le_of_not_lt fun l => h (Nat.mod_eq_of_lt l)
  · intro h; have := Nat.mod_lt (a.toNat + b.toNat + ci.toNat) (Nat.two_pow_pos w); omega

theorem fits (p : 0 < w) (n : Int) : (BitVec.ofInt w n).toInt ≠ n ↔ n < -2 ^ (w - 1) ∨ 2 ^ (w - 1) ≤ n := by
  constructor
  · intro h; apply Decidable.byContradiction; intro c
    exact h (BitVec.toInt_ofInt_eq_self p (by omega) (by omega))
  · intro h e
    have l := BitVec.le_toInt (BitVec.ofInt w n); have u := BitVec.toInt_lt (x := BitVec.ofInt w n)
    rw [e] at l u; omega

section
variable (p : 0 < w) (a b : BitVec w)
include p

theorem cadd_eq (k : Nat) : cadd a b k = ConditionHolds (AddWithCarry a b false) k := by
  rw [← hold, sum_flags, cadd]
  have v : a.saddOverflow b = decide ((a + b).toInt ≠ a.toInt + b.toInt) := by
    have e : a + b = BitVec.ofInt w (a.toInt + b.toInt) := by simp [BitVec.ofInt_add]
    simp only [BitVec.saddOverflow, e, fits p]
    simp [Bool.or_comm, ge_iff_le]
  simp only [Bool.toNat_false, Nat.add_zero, BitVec.add_zero, BitVec.uaddOverflow, Int.natCast_zero, Int.add_zero, ge_iff_le,
    show BitVec.ofNat w 0 = 0#w from rfl, v]

theorem half : ((2 ^ w : Nat) : Int) = 2 * 2 ^ (w - 1) := by
  rw [show 2 ^ w = 2 * 2 ^ (w - 1) by rw [← Nat.pow_succ']; congr 1; omega]; simp

theorem sub_int : a - b = BitVec.ofInt w (a.toInt - b.toInt) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]; simp

theorem not_int : (~~~b).toInt = -b.toInt - 1 := by
  have l := b.isLt
  have e := half p
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
  split <;> split <;> omega

-- the flags of a difference, as comparisons
theorem sub_flags : AddWithCarry a (~~~b) true = ⟨(a - b).msb, a == b, b.ule a, BitVec.ssubOverflow a b⟩ := by
  have d : a + ~~~b + BitVec.ofNat w true.toNat = a - b := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl
  have l := b.isLt
  rw [sum_flags, d, not_int p]
  congr 1
  · rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor
    · intro h; have := BitVec.sub_add_cancel a b; rw [h] at this; simpa using this.symm
    · intro h; subst h; exact BitVec.sub_self a
  · rw [BitVec.ule, BitVec.toNat_not]; apply decide_eq_decide.mpr; simp only [Bool.toNat_true]; omega
  · have n : a.toInt + (-b.toInt - 1) + (true.toNat : Int) = a.toInt - b.toInt := by simp only [Bool.toNat_true]; omega
    simp only [n, sub_int p, fits p, BitVec.ssubOverflow]
    simp [Bool.or_comm, ge_iff_le]

theorem csub_eq (k : Nat) : csub a b k = ConditionHolds (AddWithCarry a (~~~b) true) k := by
  have lt : ∀ x y : BitVec w, x.slt y = decide (x.toInt < y.toInt) := fun _ _ => BitVec.slt_eq_decide
  have le : ∀ x y : BitVec w, x.sle y = decide (x.toInt ≤ y.toInt) := fun _ _ => BitVec.sle_eq_decide
  have hi : b.ult a = (b.ule a && !(a == b)) := by
    rw [Bool.eq_iff_iff]; simp only [BitVec.ult, BitVec.ule, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · intro h; exact ⟨by omega, fun e => by subst e; omega⟩
    · intro ⟨h, n⟩; exact Nat.lt_of_le_of_ne h fun e => n (BitVec.eq_of_toNat_eq e.symm)
  have ge : b.sle a = ((a - b).msb == BitVec.ssubOverflow a b) := by
    have la := a.isLt; have lb := b.isLt; have e := half p
    have s : b.toNat ≤ a.toNat ∧ (a - b).toNat = a.toNat - b.toNat ∨ a.toNat < b.toNat ∧ (a - b).toNat = 2 ^ w - (b.toNat - a.toNat) := by
      rcases Nat.lt_or_ge a.toNat b.toNat with h | h
      · exact .inr ⟨h, BitVec.toNat_sub_of_lt h⟩
      · exact .inl ⟨h, BitVec.toNat_sub_of_le h⟩
    have i : ∀ x : BitVec w, 2 * x.toNat < 2 ^ w ∧ x.toInt = x.toNat ∨ 2 ^ w ≤ 2 * x.toNat ∧ x.toInt = x.toNat - (2 ^ w : Nat) := by
      intro x; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have ia := i a; have ib := i b; have id := i (a - b)
    have key : b.toInt ≤ a.toInt ↔ ((a - b).toInt < 0 ↔ (2 ^ (w - 1) ≤ a.toInt - b.toInt ∨ a.toInt - b.toInt < -2 ^ (w - 1))) := by omega
    rw [le, BitVec.msb_eq_toInt, BitVec.ssubOverflow, ← Bool.decide_or, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, decide_eq_decide]
    exact key
  have gt : b.slt a = (b.sle a && !(a == b)) := by
    rw [lt, le, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · intro h; exact ⟨by omega, fun e => by subst e; omega⟩
    · intro ⟨h, n⟩; exact Decidable.byContradiction fun c => n (BitVec.eq_of_toInt_eq (by omega))
  rw [sub_flags p, csub, hi, gt, ge]; rfl
omit p in
theorem cand_eq (k : Nat) : cand a b k = ConditionHolds ⟨(a &&& b).msb, a &&& b == 0, false, false⟩ k := (hold _ k).symm ▸ rfl

omit p in
theorem cfcmp_eq {f : Fmt} (g : Good f) (a b k : Nat) : cfcmp f a b k = ConditionHolds (FPCompare f a b) k := by
  have l := value_lt g a b; have r := value_lt g b a; have e := value_eq g a b
  have : cfcmp f a b k = Rt.cond (FPCompare f a b).n (FPCompare f a b).z (FPCompare f a b).c (FPCompare f a b).v k := by
    unfold cfcmp Rt.cond FPCompare
    simp only [Fmt.eq, Fmt.lt, Fmt.le, nan_eq g, l, e]
    cases f.isNaN a <;> cases f.isNaN b <;>
      simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.or_true, Bool.false_eq_true,
        ite_true, ite_false, Bool.and_true]
    · rcases Int.lt_trichotomy (f.key a) (f.key b) with h | h | h
      · have h1 : f.key a ≠ f.key b := by omega
        have h2 : ¬ f.key b < f.key a := by omega
        have h3 : f.key a ≤ f.key b := by omega
        have h4 : ¬ f.key b ≤ f.key a := by omega
        simp only [h, h1, h2, h3, h4, ite_true, ite_false, decide_true, decide_false, beq_eq_false_iff_ne.mpr h1]; rfl
      · simp only [h, Int.lt_irrefl, Int.le_refl, ite_true, decide_true, decide_false, beq_self_eq_true]; rfl
      · have h1 : f.key a ≠ f.key b := by omega
        have h2 : ¬ f.key a < f.key b := by omega
        have h3 : f.key b ≤ f.key a := by omega
        have h4 : ¬ f.key a ≤ f.key b := by omega
        simp only [h, h1, h2, h3, h4, ite_true, ite_false, decide_true, decide_false, beq_eq_false_iff_ne.mpr h1]; rfl
    all_goals rfl
  rw [this, hold]

end

/-! Packed -/

theorem overflow_msb {w : Nat} (p : 0 < w) (a b : BitVec w) (ci : Bool) :
    ((a ^^^ (a + b + BitVec.ofNat w ci.toNat)) &&& (b ^^^ (a + b + BitVec.ofNat w ci.toNat))).msb =
      decide ((a + b + BitVec.ofNat w ci.toNat).toInt ≠ a.toInt + b.toInt + ci.toNat) := by
  have e : a + b + BitVec.ofNat w ci.toNat = BitVec.ofInt w (a.toInt + b.toInt + ci.toNat) := by
    simp [BitVec.ofInt_add]
  have la := BitVec.le_toInt a; have ua := BitVec.toInt_lt (x := a)
  have lb := BitVec.le_toInt b; have ub := BitVec.toInt_lt (x := b)
  have f := fits p (a.toInt + b.toInt + ci.toNat)
  rw [← e] at f
  have ls := BitVec.le_toInt (a + b + BitVec.ofNat w ci.toNat); have us := BitVec.toInt_lt (x := a + b + BitVec.ofNat w ci.toNat)
  have h := half p
  -- the sum differs from its bits by a multiple of 2 ^ w
  have m : ∃ q : Int, (a + b + BitVec.ofNat w ci.toNat).toInt = a.toInt + b.toInt + ci.toNat + (2 ^ w : Nat) * q := by
    rw [e, BitVec.toInt_ofInt]
    exact ⟨-(a.toInt + b.toInt + ci.toNat).bdiv (2 ^ w), by rw [Int.bmod_eq_self_sub_mul_bdiv, Int.mul_neg]; omega⟩
  obtain ⟨q, m⟩ := m
  have c : ci.toNat ≤ 1 := by cases ci <;> decide
  generalize a + b + BitVec.ofNat w ci.toNat = r at *
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt]
  generalize a.toInt = x at *; generalize b.toInt = y at *; generalize r.toInt = z at *; generalize ci.toNat = t at *
  generalize (2 : Int) ^ (w - 1) = H at *
  rw [h] at m
  have q1 : q = 0 ∨ q = 1 ∨ q = -1 := by
    rcases Int.lt_trichotomy q 0 with n | n | n
    · have : 2 * H * q ≤ 2 * H * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      by_cases o : q = -1
      · exact .inr (.inr o)
      · have : 2 * H * q ≤ 2 * H * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    · exact .inl n
    · by_cases o : q = 1
      · exact .inr (.inl o)
      · have : 2 * H * 2 ≤ 2 * H * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  rcases q1 with q1 | q1 | q1 <;> subst q1 <;>
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> by_cases hz : z < 0 <;> simp [hx, hy, hz] <;> omega

theorem add64_eq (a b : U64) (ci : Bool) : Rt.add64 a b (b2i 32 ci) = (a + b + BitVec.ofNat 64 ci.toNat, pack (AddWithCarry a b ci)) := by
  have s : (b2i 32 ci).setWidth 64 = BitVec.ofNat 64 ci.toNat := by cases ci <;> rfl
  unfold Rt.add64 addc
  simp only [s]
  rw [sum_flags, pack]
  simp only [overflow_msb (by decide : 0 < 64)]
  congr 2
  have la := a.isLt; have lb := b.isLt
  cases ci
  · simp only [BitVec.ult, Bool.toNat_false, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [if_pos (by rfl)]
    apply decide_eq_decide.mpr; omega
  · simp only [BitVec.ule, Bool.toNat_true, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [if_neg (by decide)]
    apply decide_eq_decide.mpr; omega

theorem add32_eq (a b : U32) (ci : Bool) : Rt.add32 a b (b2i 32 ci) = (a + b + BitVec.ofNat 32 ci.toNat, pack (AddWithCarry a b ci)) := by
  have la := a.isLt; have lb := b.isLt
  have c : ci.toNat ≤ 1 := by cases ci <;> decide
  have t : (b2i 32 ci).toNat = ci.toNat := by cases ci <;> rfl
  have w : (a.setWidth 64 + b.setWidth 64 + (b2i 32 ci).setWidth 64 : U64).toNat = a.toNat + b.toNat + ci.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, t]; omega
  have r : (a.setWidth 64 + b.setWidth 64 + (b2i 32 ci).setWidth 64 : U64).setWidth 32 = a + b + BitVec.ofNat 32 ci.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, w]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold Rt.add32
  simp only [r]
  rw [sum_flags, pack]
  simp only [overflow_msb (by decide : 0 < 32)]
  congr 2
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, w]
  apply decide_eq_decide.mpr; omega

theorem fcmp_cases {f : Fmt} (g : Good f) (a b : Nat) :
    (if f.eq a b then 0x60000000#32 else if f.lt a b then 0x80000000#32 else if f.lt b a then 0x20000000#32 else 0x30000000#32) =
      pack (FPCompare f a b) := by
  have l := value_lt g a b; have r := value_lt g b a; have e := value_eq g a b
  unfold FPCompare
  simp only [Fmt.eq, Fmt.lt, nan_eq g, l, e]
  rcases Bool.eq_false_or_eq_true (f.isNaN a) with na | na <;> rcases Bool.eq_false_or_eq_true (f.isNaN b) with nb | nb <;>
    simp only [na, nb, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false,
    Bool.or_true, Bool.or_false, Bool.false_eq_true, ite_true, ite_false, beq_iff_eq, decide_eq_true_eq]
  case inr.inr =>
    rcases Int.lt_trichotomy (f.key a) (f.key b) with h | h | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos h]; rfl
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; rfl
  all_goals rfl

/-! Each helper of rt.h that sets or tests flags, against the instruction, for all operands -/

theorem fcmp64_eq (a b : U64) : Rt.fcmp64 a b = pack (FPCompare Fmt.D a.toNat b.toNat) := fcmp_cases goodD _ _
theorem fcmp32_eq (a b : U32) : Rt.fcmp32 a b = pack (FPCompare Fmt.S a.toNat b.toNat) := fcmp_cases goodS _ _
end Arm
