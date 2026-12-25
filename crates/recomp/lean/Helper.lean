prelude
import Flags
/- Lanes and bits, for the helpers of rt.h -/
open Rt Arm

theorem back {w : Nat} (a : BitVec w) : BitVec.ofNat w a.toNat = a := by simp

theorem low_lane (a b c d : U32) : lane 32 (of32 a b c d) 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane, of32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  simp [hi]
theorem low_half (a b : U64) : lane 64 (of64 a b) 0 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane, of64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  simp [hi]
theorem low_map (g : U32 → U32) (v : V128) : lane 32 (map1 32 g v) 0 = g (lane 32 v 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [map1, lanes, show 128 / 32 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl, lane]
  simp [BitVec.getLsbD_extractLsb', hi, show i < 128 by omega, show i < 64 by omega, show i < 96 by omega]

theorem b2i_ne (b : Bool) : (b2i 32 b != 0#32) = b := by cases b <;> rfl
theorem b2i_eq (a b : Bool) : (b2i 32 a == b2i 32 b) = (a == b) := by cases a <;> cases b <;> rfl
theorem negative {w : Nat} (x : BitVec w) : BitVec.slt x 0#w = x.msb := by
  rw [BitVec.msb_eq_toInt, BitVec.slt_eq_decide]; simp
theorem isNaN_eq (f : Fmt) (a : Nat) : f.isNaN a = !f.eq a a := by unfold Fmt.eq; cases f.isNaN a <;> simp

theorem all_k {k : U32} (hk : k.toNat < 16) {p : U32 → Prop} (h : ∀ i : Fin 16, p (BitVec.ofNat 32 i)) : p k := by
  have := h ⟨k.toNat, hk⟩; simpa using this

-- the sign bit, moved down
theorem top {w : Nat} (h : 32 ≤ w) (x : BitVec w) : (x >>> (w - 1)).setWidth 32 = b2i 32 x.msb := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  rcases i with _ | i
  · cases x.getLsbD (w - 1) <;> simp [b2i]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    cases x.getLsbD (w - 1) <;> simp [b2i]
theorem top32 (x : U32) : x >>> 31 = b2i 32 x.msb := by
  have := top (by decide) x; rwa [BitVec.setWidth_eq] at this

theorem carry {q : U64} (l : q.toNat < 2 ^ 33) : (q >>> 32).setWidth 32 = b2i 32 (q.getLsbD 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have : q.toNat / 2 ^ 32 = 0 ∨ q.toNat / 2 ^ 32 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

theorem bit (mask j : U32) : ((mask >>> j) &&& 1#32 != 0#32) = mask.getLsbD j.toNat := by
  have e : mask >>> j = mask >>> j.toNat := rfl
  rw [e]
  have : (mask >>> j.toNat) &&& 1#32 = b2i 32 (mask.getLsbD j.toNat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    rcases i with _ | i
    · cases mask.getLsbD j.toNat <;> simp [b2i]
    · cases mask.getLsbD j.toNat <;> simp [b2i]
  rw [this, b2i_ne]

theorem flag_word (n z c v : Bool) : b2i 32 n <<< 31 ||| b2i 32 z <<< 30 ||| b2i 32 c <<< 29 ||| b2i 32 v <<< 28 = pack ⟨n, z, c, v⟩ := rfl
theorem flag_word2 (n z : Bool) : b2i 32 n <<< 31 ||| b2i 32 z <<< 30 = pack ⟨n, z, false, false⟩ := by cases n <;> cases z <;> decide
