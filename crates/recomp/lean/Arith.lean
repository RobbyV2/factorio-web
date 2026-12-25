/- Products and sums of doubles in terms of `val` -/
prelude
import Round
noncomputable section
namespace Rt.Fmt

-- infinity
notation "top" => (2047 * 2 ^ 52 : Nat)
def fin (x : Nat) : Prop := D.mag x < top

theorem mag_signed (s : Bool) {x : Nat} (h : x ≤ top) : D.mag (D.signed s x) = x := by
  unfold Fmt.mag Fmt.signed; rw [sign_D]; split <;> omega
theorem neg_signed (s : Bool) {x : Nat} (h : x ≤ top) : D.neg (D.signed s x) = s := by
  unfold Fmt.neg Fmt.signed
  rw [sign_D, show D.man + D.exp = 63 from rfl, Nat.testBit_eq_decide_div_mod_eq]
  cases s
  · rw [if_neg (by decide)]; simp; omega
  · rw [if_pos rfl]; simp; omega
theorem signed_lt (s : Bool) {x : Nat} (h : x ≤ top) : D.signed s x < 2 ^ 64 := by
  unfold Fmt.signed; rw [sign_D]; split <;> omega
theorem same_mag {x y : Nat} (h : D.mag x = D.mag y) : D.sig x = D.sig y ∧ D.ex x = D.ex y ∧ val x = val y := by
  have a : D.sig x = D.sig y := by unfold Fmt.sig; rw [h]
  have b : D.ex x = D.ex y := by unfold Fmt.ex; rw [h]
  exact ⟨a, b, by unfold val; rw [a, b]⟩

theorem isNaN_fin {x : Nat} (h : fin x) : D.isNaN x = false := by
  unfold fin at h; rw [Fmt.isNaN, inf_D]; exact decide_eq_false (by omega)
theorem isInf_fin {x : Nat} (h : fin x) : D.isInf x = false := by
  unfold fin at h; rw [Fmt.isInf, inf_D]; exact beq_eq_false_iff_ne.mpr (by omega)

theorem sig_lt (x : Nat) : D.sig x < 2 ^ 53 := by
  unfold Fmt.sig
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, show D.man = 52 from rfl]
  split <;> omega
theorem ex_ge (x : Nat) : -1074 ≤ D.ex x := by
  unfold Fmt.ex; rw [low_D]; omega
theorem ex_of_val {x j : Nat} (h : 2 ^ j ≤ val x) : (j : Int) < D.ex x + 1074 + 53 := by
  have e := ex_ge x
  have s := sig_lt x
  have : 2 ^ j < 2 ^ (53 + (D.ex x + 1074).toNat) := by
    rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right s (Nat.two_pow_pos _))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  omega

-- r is W rounded
structure Rounded (W r : Nat) : Prop where
  le : r ≤ top
  low : ∀ y, y ≤ top → val y ≤ W → y ≤ r
  high : ∀ y, y ≤ top → W ≤ val y → r ≤ y
theorem Rounded.exact {W r y : Nat} (h : Rounded W r) (hy : y ≤ top) (e : val y = W) : r = y :=
  Nat.le_antisymm (h.high y hy (Nat.le_of_eq e.symm)) (h.low y hy (Nat.le_of_eq e))

theorem rounded {m : Nat} {e : Int} (a : Nat) (h : e = a - 1074) : Rounded (m * 2 ^ a) (D.round false m e) where
  le := by
    by_cases z : m = 0
    · subst z; exact Nat.zero_le _
    · rw [round_eq z a h]; exact Nat.min_le_left _ _
  low _ hy v := le_round a h hy v
  high _ hy v := round_le a h hy v

-- the exact product and what both kinds of multiplication make of it
theorem mul_fin {a b : U64} (ha : fin a.toNat) (hb : fin b.toNat) (he : D.sig a.toNat = 0 ∨ -1074 ≤ D.ex a.toNat + D.ex b.toNat)
    {W : Nat} (hW : W * 2 ^ 1074 = val a.toNat * val b.toNat) :
    times64 a b = fmul64 a b ∧ ∃ r, Rounded W r ∧ (fmul64 a b).toNat = D.signed (D.neg a.toNat != D.neg b.toNat) r := by
  have e : D.mul? a.toNat b.toNat = some (D.signed (D.neg a.toNat != D.neg b.toNat) (D.round false (D.sig a.toNat * D.sig b.toNat) (D.ex a.toNat + D.ex b.toNat))) := by
    unfold Fmt.mul?
    simp only [isNaN_fin ha, isNaN_fin hb, isInf_fin ha, isInf_fin hb, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [round_sign]
  have R : Rounded W (D.round false (D.sig a.toNat * D.sig b.toNat) (D.ex a.toNat + D.ex b.toNat)) := by
    have P := Nat.two_pow_pos 1074
    rcases he with he | he
    · have z : val a.toNat = 0 := by unfold val; rw [he, Nat.zero_mul]
      have w0 : W = 0 := by
        rw [z, Nat.zero_mul] at hW
        rcases Nat.mul_eq_zero.mp hW with h | h
        · exact h
        · exact absurd h (Nat.ne_of_gt P)
      rw [he, Nat.zero_mul, w0]
      have := rounded (m := 0) (e := -1074) 0 (by omega)
      have r0 (e : Int) : D.round false 0 e = 0 := rfl
      rw [r0, Nat.zero_mul] at this
      rw [r0]; exact this
    · have := rounded (m := D.sig a.toNat * D.sig b.toNat) (e := D.ex a.toNat + D.ex b.toNat) (D.ex a.toNat + D.ex b.toNat + 1074).toNat (by omega)
      have k : D.sig a.toNat * D.sig b.toNat * 2 ^ (D.ex a.toNat + D.ex b.toNat + 1074).toNat = W := by
        refine Nat.eq_of_mul_eq_mul_right P ?_
        have ea := ex_ge a.toNat
        have eb := ex_ge b.toNat
        rw [hW, Nat.mul_assoc, ← Nat.pow_add, show (D.ex a.toNat + D.ex b.toNat + 1074).toNat + 1074 = (D.ex a.toNat + 1074).toNat + (D.ex b.toNat + 1074).toNat by omega,
          Nat.pow_add]
        unfold val; ac_rfl
      rwa [k] at this
  have t : fmul64 a b = .ofNat 64 (D.signed (D.neg a.toNat != D.neg b.toNat) (D.round false (D.sig a.toNat * D.sig b.toNat) (D.ex a.toNat + D.ex b.toNat))) := by
    unfold fmul64 lift2 Fmt.mul Fmt.orNaN; rw [e]
  refine ⟨?_, _, R, ?_⟩
  · rw [t]; simp only [times64, lift2, Fmt.plain, Fmt.orNaN, e]
  · rw [t, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (signed_lt _ R.le)]

theorem neg_low {x : Nat} (h : x < 2 ^ 63) : D.neg x = false := by
  unfold Fmt.neg; rw [show D.man + D.exp = 63 from rfl, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
theorem fin_low {x : Nat} (h : x < top) : fin x := by
  unfold fin; rw [mag_small (by omega)]; exact h

theorem add_fin {a b : U64} (ha : a.toNat < top) (hb : b.toNat < top) :
    plus64 a b = fadd64 a b ∧ Rounded (val a.toNat + val b.toNat) (fadd64 a b).toNat := by
  have na := neg_low (x := a.toNat) (by omega)
  have nb := neg_low (x := b.toNat) (by omega)
  have fa := fin_low ha
  have fb := fin_low hb
  have ea := ex_ge a.toNat
  have eb := ex_ge b.toNat
  generalize hl : Min.min (D.ex a.toNat) (D.ex b.toNat) = l
  have R := rounded (m := D.sig a.toNat * 2 ^ (D.ex a.toNat - l).toNat + D.sig b.toNat * 2 ^ (D.ex b.toNat - l).toNat) (e := l) (l + 1074).toNat (by omega)
  have k : (D.sig a.toNat * 2 ^ (D.ex a.toNat - l).toNat + D.sig b.toNat * 2 ^ (D.ex b.toNat - l).toNat) * 2 ^ (l + 1074).toNat = val a.toNat + val b.toNat := by
    unfold val
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      show (D.ex a.toNat - l).toNat + (l + 1074).toNat = (D.ex a.toNat + 1074).toNat by omega, show (D.ex b.toNat - l).toNat + (l + 1074).toNat = (D.ex b.toNat + 1074).toNat by omega]
  rw [k] at R
  have e : D.add? a.toNat b.toNat = some (D.round false (D.sig a.toNat * 2 ^ (D.ex a.toNat - l).toNat + D.sig b.toNat * 2 ^ (D.ex b.toNat - l).toNat) l) := by
    unfold Fmt.add? Fmt.sum
    simp only [isNaN_fin fa, isNaN_fin fb, isInf_fin fa, isInf_fin fb, Bool.or_self, Bool.false_eq_true, ite_false, na, nb, hl, Nat.shiftLeft_eq]
    generalize D.sig a.toNat * 2 ^ (D.ex a.toNat - l).toNat = x
    generalize D.sig b.toNat * 2 ^ (D.ex b.toNat - l).toNat = y
    split
    · rename_i h
      rw [show x + y = 0 by omega]; rfl
    · rw [decide_eq_false (by omega), show ((x : Int) + (y : Int)).natAbs = x + y by omega]
  have t : fadd64 a b = .ofNat 64 (D.round false (D.sig a.toNat * 2 ^ (D.ex a.toNat - l).toNat + D.sig b.toNat * 2 ^ (D.ex b.toNat - l).toNat) l) := by
    unfold fadd64 lift2 Fmt.add Fmt.orNaN; rw [e]
  refine ⟨?_, ?_⟩
  · rw [t]; simp only [plus64, lift2, Fmt.plain, Fmt.orNaN, e]
  · rw [t, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := R.le; omega)]; exact R

end Rt.Fmt
