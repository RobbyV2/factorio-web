prelude
import Helper
import Text
/- FCVTZS, FMAXNM and FMINNM: the text of rt.h returns what Arm.lean says, for every bit pattern. -/
open Rt Arm

-- FCVTZS to 32 bits, and FCVTNS, FCVTMS, FCVTPS, FCVTAS after their rounding
theorem fcvtzs_d (x : U64) : Text.trunc_s_i32_f64 x = BitVec.ofInt 32 (FPToFixed Fmt.D (-2 ^ 31) (2 ^ 31 - 1) x.toNat) := by
  rw [← fixed_eq goodD (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Text.trunc_s_i32_f64, low_lane, low_half, Rt.trunc_s_i32_f64]
theorem fcvtzs_s (x : U32) : Text.trunc_s_i32_f32 x = BitVec.ofInt 32 (FPToFixed Fmt.S (-2 ^ 31) (2 ^ 31 - 1) x.toNat) := by
  rw [← fixed_eq goodS (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Text.trunc_s_i32_f32, low_map, low_lane, Rt.trunc_s_i32_f32]

-- FMAXNM and FMINNM, with the two helpers they use for NaNs
theorem and_run (x n k : Nat) : x &&& ((2 ^ n - 1) * 2 ^ k) = x / 2 ^ k % 2 ^ n * 2 ^ k := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.add_sub_cancel' h]; exact Bool.and_comm _ _
  · simp [h]

-- the test of snan32 and snan64: exponent all ones, quiet bit 0, something below it
theorem snan_bits {f : Fmt} (g : Good f) (x k : Nat) :
    f.snan x = (x &&& (2 ^ (f.exp + 1) - 1) * 2 ^ (f.man - 1) == f.inf && (x * 2 ^ k) % (2 ^ k * 2 ^ f.man) != 0) := by
  have ⟨m, p, e2, _, i, _⟩ := pow_facts g
  have low : (x * 2 ^ k) % (2 ^ k * 2 ^ f.man) = 2 ^ k * fraction f x := by rw [Nat.mul_comm x, Nat.mul_mod_mul_left]; rfl
  have kp := Nat.two_pow_pos k
  have half : x / 2 ^ (f.man - 1) / 2 = x / 2 ^ f.man := by rw [Nat.div_div_eq_div_mul, m, Nat.mul_comm 2]
  have run : (x &&& (2 ^ (f.exp + 1) - 1) * 2 ^ (f.man - 1) = f.inf) ↔ x / 2 ^ (f.man - 1) % 2 = 0 ∧ exponent f x = 2 ^ f.exp - 1 := by
    rw [and_run, i, m, ← Nat.mul_assoc, Nat.pow_succ', Nat.mod_mul, half]
    show (_ + 2 * exponent f x) * _ = _ ↔ _
    constructor
    · intro h; have := Nat.eq_of_mul_eq_mul_right p h; omega
    · rintro ⟨a, b⟩; rw [a, b]; congr 1; omega
  rw [Fmt.snan, ← nan_eq g, nan, Nat.testBit_eq_decide_div_mod_eq, low, Bool.eq_iff_iff]
  have z : 2 ^ k * fraction f x = 0 ↔ fraction f x = 0 := by
    constructor
    · intro h; rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    · intro h; rw [h, Nat.mul_zero]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, z, run]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ (f.man - 1))
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨by omega, a⟩, b⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨b, c⟩, by omega⟩

theorem beq_nat {w : Nat} (a b : BitVec w) : (a == b) = (a.toNat == b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩

theorem snan_d (a : U64) : Text.snan64 a = b2i 32 (snan64 a) := by
  have e1 : (2 ^ (Fmt.D.exp + 1) - 1) * 2 ^ (Fmt.D.man - 1) = 0x7ff8000000000000 := by decide
  have e2 : Fmt.D.inf = 0x7ff0000000000000 := by decide
  have e3 : 2 ^ 12 * 2 ^ Fmt.D.man = 2 ^ 64 := by decide
  rw [snan64, snan_bits goodD _ 12, e1, e2, e3]
  simp only [Text.snan64, bne, beq_nat, BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.zero_mod]

theorem nannm_d (a b : U64) : Text.nannm64 a b = nannm64 a b := by
  have q : BitVec.ofNat 64 Fmt.D.quiet = 0x8000000000000#64 := by decide
  have e : ∀ x : U64, Fmt.D.isNaN x.toNat = !feq64 x x := by intro x; unfold feq64 Fmt.eq; cases Fmt.D.isNaN x.toNat <;> simp
  simp only [Text.nannm64]
  simp only [nannm64, lift2, Fmt.nannm, e, Bool.not_not]
  rw [apply_ite (BitVec.ofNat 64), apply_ite (BitVec.ofNat 64), apply_ite (BitVec.ofNat 64), BitVec.ofNat_or, BitVec.ofNat_or, back, back, q]
  rfl

theorem fmaxnm_d (a b : U64) : Text.fmaxnm64 a b = BitVec.ofNat 64 (FPMaxNum Fmt.D a.toNat b.toNat) := by
  rw [← (maxnm_eq goodD a.isLt b.isLt).1]
  simp only [Text.fmaxnm64]
  simp only [Fmt.maxnm, flt64, feq64, nannm64, lift2]
  rw [apply_ite (BitVec.ofNat 64), apply_ite (BitVec.ofNat 64), apply_ite (BitVec.ofNat 64), BitVec.ofNat_and, back, back]
  rfl

theorem fminnm_d (a b : U64) : Text.fminnm64 a b = BitVec.ofNat 64 (FPMinNum Fmt.D a.toNat b.toNat) := by
  rw [← (maxnm_eq goodD a.isLt b.isLt).2]
  simp only [Text.fminnm64]
  simp only [Fmt.minnm, flt64, feq64, nannm64, lift2]
  rw [apply_ite (BitVec.ofNat 64), apply_ite (BitVec.ofNat 64), apply_ite (BitVec.ofNat 64), BitVec.ofNat_or, back, back]
  rfl

theorem snan_s (a : U32) : Text.snan32 a = b2i 32 (snan32 a) := by
  have e1 : (2 ^ (Fmt.S.exp + 1) - 1) * 2 ^ (Fmt.S.man - 1) = 0x7fc00000 := by decide
  have e2 : Fmt.S.inf = 0x7f800000 := by decide
  have e3 : 2 ^ 9 * 2 ^ Fmt.S.man = 2 ^ 32 := by decide
  rw [snan32, snan_bits goodS _ 9, e1, e2, e3]
  simp only [Text.snan32, bne, beq_nat, BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.zero_mod]

theorem nannm_s (a b : U32) : Text.nannm32 a b = nannm32 a b := by
  have q : BitVec.ofNat 32 Fmt.S.quiet = 0x400000#32 := by decide
  have e : ∀ x : U32, Fmt.S.isNaN x.toNat = !feq32 x x := by intro x; unfold feq32 Fmt.eq; cases Fmt.S.isNaN x.toNat <;> simp
  simp only [Text.nannm32]
  simp only [nannm32, lift2, Fmt.nannm, e, Bool.not_not]
  rw [apply_ite (BitVec.ofNat 32), apply_ite (BitVec.ofNat 32), apply_ite (BitVec.ofNat 32), BitVec.ofNat_or, BitVec.ofNat_or, back, back, q]
  rfl

theorem fmaxnm_s (a b : U32) : Text.fmaxnm32 a b = BitVec.ofNat 32 (FPMaxNum Fmt.S a.toNat b.toNat) := by
  rw [← (maxnm_eq goodS a.isLt b.isLt).1]
  simp only [Text.fmaxnm32]
  simp only [Fmt.maxnm, flt32, feq32, nannm32, lift2]
  rw [apply_ite (BitVec.ofNat 32), apply_ite (BitVec.ofNat 32), apply_ite (BitVec.ofNat 32), BitVec.ofNat_and, back, back]
  rfl

theorem fminnm_s (a b : U32) : Text.fminnm32 a b = BitVec.ofNat 32 (FPMinNum Fmt.S a.toNat b.toNat) := by
  rw [← (maxnm_eq goodS a.isLt b.isLt).2]
  simp only [Text.fminnm32]
  simp only [Fmt.minnm, flt32, feq32, nannm32, lift2]
  rw [apply_ite (BitVec.ofNat 32), apply_ite (BitVec.ofNat 32), apply_ite (BitVec.ofNat 32), BitVec.ofNat_or, back, back]
  rfl
