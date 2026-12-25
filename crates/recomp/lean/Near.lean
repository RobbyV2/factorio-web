/- What a plain C operator and the helper of rt.h have in common: the same number, or a NaN each -/
prelude
import Rt
import Arith
noncomputable section
namespace Rt
open Fmt

abbrev nan64 (a : U64) : Bool := D.isNaN a.toNat
def Near (a b : U64) : Prop := a = b ∨ (nan64 a = true ∧ nan64 b = true)
theorem quiet_nan {x : Nat} (h : x < 2 ^ 64) (g : D.inf ≤ D.mag x) : nan64 (.ofNat 64 (x ||| D.quiet)) = true := by
  have q : D.quiet = 2 ^ 51 := by decide
  have l : x ||| D.quiet < 2 ^ 64 := Nat.or_lt_two_pow h (by rw [q]; decide)
  unfold nan64 Fmt.isNaN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]
  unfold Fmt.mag at *; rw [sign_D] at *; rw [inf_D] at *
  rw [show (2 : Nat) ^ 63 = 2 ^ 63 from rfl, Nat.or_mod_two_pow, q, show (2 ^ 51 : Nat) % 2 ^ 63 = 2 ^ 51 by decide]
  apply decide_eq_true
  -- the bit is not set in 2047 * 2 ^ 52
  have a := Nat.left_le_or (n := x % 2 ^ 63) (m := 2 ^ 51)
  by_cases e : x % 2 ^ 63 = 2047 * 2 ^ 52
  · rw [e]; decide
  · omega
theorem plain_nan (op a b : Nat) : nan64 (.ofNat 64 (engine op a b % (2 * D.sign) ||| D.default)) = true := by
  have e : D.default = D.inf ||| D.quiet := rfl
  rw [e, ← Nat.or_assoc]
  have h : engine op a b % (2 * D.sign) < 2 ^ 64 := by rw [sign_D]; exact Nat.mod_lt _ (by decide)
  apply quiet_nan
  · exact Nat.or_lt_two_pow h (by rw [inf_D]; decide)
  · unfold Fmt.mag; rw [sign_D, Nat.or_mod_two_pow, inf_D]
    exact Nat.le_trans (by decide) Nat.right_le_or
theorem helper_nan (a b : U64) : nan64 (.ofNat 64 (D.nan a.toNat b.toNat b.toNat)) = true := by
  have ha := a.isLt; have hb := b.isLt
  have n {x : Nat} (h : D.isNaN x = true) : D.inf ≤ D.mag x := by unfold Fmt.isNaN at h; have := of_decide_eq_true h; omega
  have s {x : Nat} (h : D.snan x = true) : D.isNaN x = true := by unfold Fmt.snan at h; rw [Bool.and_eq_true] at h; exact h.1
  unfold Fmt.nan
  repeat' split
  all_goals first
    | exact quiet_nan (by assumption) (n (s (by assumption)))
    | exact quiet_nan (by assumption) (n (by assumption))
    | exact quiet_nan (by rw [inf_D]; decide) (by decide)

section
variable (a b : U64)
theorem mul_cases : times64 a b = fmul64 a b ∨ (nan64 (times64 a b) = true ∧ nan64 (fmul64 a b) = true) := by
  unfold times64 fmul64 lift2 Fmt.plain Fmt.mul Fmt.orNaN; dsimp only
  cases D.mul? a.toNat b.toNat
  · exact .inr ⟨plain_nan .., helper_nan ..⟩
  · exact .inl rfl
theorem add_cases : plus64 a b = fadd64 a b ∨ (nan64 (plus64 a b) = true ∧ nan64 (fadd64 a b) = true) := by
  unfold plus64 fadd64 lift2 Fmt.plain Fmt.add Fmt.orNaN; dsimp only
  cases D.add? a.toNat b.toNat
  · exact .inr ⟨plain_nan .., helper_nan ..⟩
  · exact .inl rfl
variable {a b}
theorem mul_nan (h : nan64 a = true ∨ nan64 b = true) : nan64 (times64 a b) = true ∧ nan64 (fmul64 a b) = true := by
  have e : D.mul? a.toNat b.toNat = none := by
    unfold Fmt.mul?; dsimp only; rw [if_pos]; rcases h with h | h <;> simp only [nan64] at h <;> simp [h]
  unfold times64 fmul64 lift2 Fmt.plain Fmt.mul Fmt.orNaN; dsimp only; rw [e]; exact ⟨plain_nan .., helper_nan ..⟩
theorem add_nan (h : nan64 a = true ∨ nan64 b = true) : nan64 (plus64 a b) = true ∧ nan64 (fadd64 a b) = true := by
  have e : D.add? a.toNat b.toNat = none := by
    unfold Fmt.add?; rw [if_pos]; rcases h with h | h <;> simp only [nan64] at h <;> simp [h]
  unfold plus64 fadd64 lift2 Fmt.plain Fmt.add Fmt.orNaN; dsimp only; rw [e]; exact ⟨plain_nan .., helper_nan ..⟩
end

theorem Near.mul {a a' b b' : U64} : Near a a' → Near b b' → Near (times64 a b) (fmul64 a' b')
  | .inl e, .inl f => e ▸ f ▸ mul_cases a b
  | .inr e, _ => .inr ⟨(mul_nan (.inl e.1)).1, (mul_nan (.inl e.2)).2⟩
  | _, .inr e => .inr ⟨(mul_nan (.inr e.1)).1, (mul_nan (.inr e.2)).2⟩
theorem Near.add {a a' b b' : U64} : Near a a' → Near b b' → Near (plus64 a b) (fadd64 a' b')
  | .inl e, .inl f => e ▸ f ▸ add_cases a b
  | .inr e, _ => .inr ⟨(add_nan (.inl e.1)).1, (add_nan (.inl e.2)).2⟩
  | _, .inr e => .inr ⟨(add_nan (.inr e.1)).1, (add_nan (.inr e.2)).2⟩
theorem Near.times {a a' : U64} (b : U64) : Near a a' → Near (times64 a b) (times64 a' b)
  | .inl e => .inl (e ▸ rfl)
  | .inr e => .inr ⟨(mul_nan (.inl e.1)).1, (mul_nan (.inl e.2)).1⟩
-- a conversion takes every NaN to 0
theorem Near.trunc {a b : U64} : Near a b → trunc_s_i32_f64 a = trunc_s_i32_f64 b
  | .inl e => e ▸ rfl
  | .inr ⟨x, y⟩ => by unfold trunc_s_i32_f64 Fmt.toInt; simp only [nan64] at x y; rw [x, y]; rfl

-- the emitted test x == x
theorem number {a : U64} (h : feq64 a a = true) : nan64 a = false := by
  unfold feq64 Fmt.eq at h; simp only [nan64]; cases e : D.isNaN a.toNat <;> simp [e] at h ⊢
theorem mul_exact {a b : U64} (h : nan64 (times64 a b) = false) : times64 a b = fmul64 a b ∧ nan64 a = false ∧ nan64 b = false := by
  refine ⟨(mul_cases a b).resolve_right fun e => by rw [h] at e; exact absurd e.1 (by decide), ?_, ?_⟩
  · cases e : nan64 a; · rfl
    rw [(mul_nan (.inl e)).1] at h; exact absurd h (by decide)
  · cases e : nan64 b; · rfl
    rw [(mul_nan (.inr e)).1] at h; exact absurd h (by decide)
theorem add_exact {a b : U64} (h : nan64 (plus64 a b) = false) : plus64 a b = fadd64 a b ∧ nan64 a = false ∧ nan64 b = false := by
  refine ⟨(add_cases a b).resolve_right fun e => by rw [h] at e; exact absurd e.1 (by decide), ?_, ?_⟩
  · cases e : nan64 a; · rfl
    rw [(add_nan (.inl e)).1] at h; exact absurd h (by decide)
  · cases e : nan64 b; · rfl
    rw [(add_nan (.inr e)).1] at h; exact absurd h (by decide)
theorem neg_quarter : fneg64 0x3fd0000000000000#64 = 0xbfd0000000000000#64 := by decide
theorem neg_half : fneg64 0x3fe0000000000000#64 = 0xbfe0000000000000#64 := by decide
theorem zero32 : f32_f64 0x0#64 = 0#32 := by decide
end Rt
