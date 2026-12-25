prelude
import Helper
import Text
/- Flags: the text of rt.h packs them, and tests condition k of them, as Arm.lean says, for all operands. The tests take the operands of the
instruction in place of its flags. -/
open Rt Arm
-- a helper with a case for each pair of conditions
macro "sixteen" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (intro i
   obtain ⟨i, hi⟩ := i
   rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first
     | omega
     | (simp only [$ds,*]; simp [pick, csub, cfcmp, Rt.cond, Rt.flip, negative, b2i_ne, b2i_eq, isNaN_eq]; try rfl)))

-- cond is given truth values, as every caller of it does
theorem cond_text (p : Flags) (k : U32) (hk : k.toNat < 16) :
    Text.cond (b2i 32 p.n) (b2i 32 p.z) (b2i 32 p.c) (b2i 32 p.v) k = b2i 32 (ConditionHolds p k.toNat) := by
  rw [← hold]
  refine all_k hk (p := fun k => Text.cond _ _ _ _ k = b2i 32 (Rt.cond p.n p.z p.c p.v k.toNat)) ?_
  sixteen [Text.cond]

theorem cc_text (p : Flags) (k : U32) : Text.cc (pack p) k = b2i 32 (ConditionHolds p k.toNat) := by
    have h : ∀ n z c v : Bool, ((pack ⟨n, z, c, v⟩ >>> 31 &&& 1#32 != 0#32) = n) ∧ ((pack ⟨n, z, c, v⟩ >>> 30 &&& 1#32 != 0#32) = z) ∧
        ((pack ⟨n, z, c, v⟩ >>> 29 &&& 1#32 != 0#32) = c) ∧ ((pack ⟨n, z, c, v⟩ >>> 28 &&& 1#32 != 0#32) = v) := by decide
    obtain ⟨h1, h2, h3, h4⟩ := h p.n p.z p.c p.v
    simp only [Text.cc, h1, h2, h3, h4, hold]

section
variable (a b : U64) (k : U32)
theorem csub_d (hk : k.toNat < 16) : Text.csub64 a b k = b2i 32 (ConditionHolds (AddWithCarry a (~~~b) true) k.toNat) := by
  rw [← csub_eq (by decide)]
  refine all_k hk (p := fun k => Text.csub64 a b k = b2i 32 (csub a b k.toNat)) ?_
  sixteen [Text.csub64]
theorem cadd_d : Text.cadd64 a b k = b2i 32 (ConditionHolds (AddWithCarry a b false) k.toNat) := by simp only [Text.cadd64, negative, b2i_ne]; rw [← cadd_eq (by decide), cadd]; rfl
theorem cand_d : Text.cand64 a b k = b2i 32 (ConditionHolds ⟨(a &&& b).msb, a &&& b == 0, false, false⟩ k.toNat) := by simp only [Text.cand64, negative]; rw [← cand_eq, cand]; rfl
theorem cfcmp_d (hk : k.toNat < 16) : Text.cfcmp64 a b k = b2i 32 (ConditionHolds (FPCompare Fmt.D a.toNat b.toNat) k.toNat) := by
  rw [← cfcmp_eq goodD]
  refine all_k hk (p := fun k => Text.cfcmp64 a b k = b2i 32 (cfcmp Fmt.D a.toNat b.toNat k.toNat)) ?_
  sixteen [Text.cfcmp64, feq64, flt64, fle64]
end

section
variable (a b : U32) (k : U32)
theorem csub_s (hk : k.toNat < 16) : Text.csub32 a b k = b2i 32 (ConditionHolds (AddWithCarry a (~~~b) true) k.toNat) := by
  rw [← csub_eq (by decide)]
  refine all_k hk (p := fun k => Text.csub32 a b k = b2i 32 (csub a b k.toNat)) ?_
  sixteen [Text.csub32]
theorem cadd_s : Text.cadd32 a b k = b2i 32 (ConditionHolds (AddWithCarry a b false) k.toNat) := by simp only [Text.cadd32, negative, b2i_ne]; rw [← cadd_eq (by decide), cadd]; rfl
theorem cand_s : Text.cand32 a b k = b2i 32 (ConditionHolds ⟨(a &&& b).msb, a &&& b == 0, false, false⟩ k.toNat) := by simp only [Text.cand32, negative]; rw [← cand_eq, cand]; rfl
theorem cfcmp_s (hk : k.toNat < 16) : Text.cfcmp32 a b k = b2i 32 (ConditionHolds (FPCompare Fmt.S a.toNat b.toNat) k.toNat) := by
  rw [← cfcmp_eq goodS]
  refine all_k hk (p := fun k => Text.cfcmp32 a b k = b2i 32 (cfcmp Fmt.S a.toNat b.toNat k.toNat)) ?_
  sixteen [Text.cfcmp32, feq32, flt32, fle32]
end

theorem fcmp_d (a b : U64) : Text.fcmp64 a b = pack (FPCompare Fmt.D a.toNat b.toNat) := by rw [← fcmp64_eq]; rfl
theorem fcmp_s (a b : U32) : Text.fcmp32 a b = pack (FPCompare Fmt.S a.toNat b.toNat) := by rw [← fcmp32_eq]; rfl
theorem nz_d (a : U64) : Text.nz64 a = pack ⟨a.msb, a == 0#64, false, false⟩ := by simp only [Text.nz64]; rw [top (by decide) a, flag_word2]
theorem nz_s (a : U32) : Text.nz32 a = pack ⟨a.msb, a == 0#32, false, false⟩ := by simp only [Text.nz32]; rw [top32 a, flag_word2]

theorem add_d (a b : U64) (ci : Bool) (f : U32) : Text.add64 a b (b2i 32 ci) f = (pack (AddWithCarry a b ci), a + b + BitVec.ofNat 64 ci.toNat) := by
  have h := add64_eq a b ci
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [Rt.add64, addc] at h1 h2
  rw [← h1, ← h2]
  simp only [Text.add64]
  generalize a + b + (b2i 32 ci).setWidth 64 = r
  have e : (if b2i 32 ci != 0#32 then BitVec.ule r a else BitVec.ult r a) = (if b2i 32 ci == 0 then r.ult a else r.ule a) := by cases ci <;> rfl
  rw [top (by decide) r, top (by decide) ((a ^^^ r) &&& (b ^^^ r)), e, flag_word]; rfl
theorem add_s (a b : U32) (ci : Bool) (f : U32) : Text.add32 a b (b2i 32 ci) f = (pack (AddWithCarry a b ci), a + b + BitVec.ofNat 32 ci.toNat) := by
  have h := add32_eq a b ci
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [Rt.add32] at h1 h2
  rw [← h1, ← h2]
  simp only [Text.add32]
  have l : (a.setWidth 64 + b.setWidth 64 + (b2i 32 ci).setWidth 64).toNat < 2 ^ 33 := by
    have := a.isLt; have := b.isLt; have : (b2i 32 ci).toNat ≤ 1 := by cases ci <;> decide
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
  revert l; generalize a.setWidth 64 + b.setWidth 64 + (b2i 32 ci).setWidth 64 = q; intro l
  rw [carry l, top32 (q.setWidth 32), top32 ((a ^^^ q.setWidth 32) &&& (b ^^^ q.setWidth 32)), flag_word]; rfl

theorem packed_text (f tag : U32) (a b : U64) : Text.packed_flags f tag a b = packed_flags f tag a b := by
  by_cases h : tag = 0#32
  · subst h; rfl
  · have n : (tag == 0) = false := by simpa using h
    have n' : (tag != 0#32) = true := by simpa using h
    simp only [packed_flags, Text.packed_flags]
    simp only [n, n', Bool.not_true, Bool.false_eq_true, ite_false]
    rcases Bool.eq_false_or_eq_true (tag &&& 1#32 != 0#32) with s | s <;>
      rcases Bool.eq_false_or_eq_true (tag &&& 2#32 != 0#32) with t | t <;>
      simp only [s, t, show (tag &&& 1 != 0) = (tag &&& 1#32 != 0#32) from rfl, show (tag &&& 2 != 0) = (tag &&& 2#32 != 0#32) from rfl,
        ite_true, ite_false, Bool.false_eq_true] <;> rfl

theorem low15 (k : U32) : (k &&& 15#32).toNat < 16 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem chosen (g x : Bool) (p l : Flags) (k : Nat) (h : x = ConditionHolds p k) :
    (if ConditionHolds l k then !g || x else g && x) = ConditionHolds (if g then p else l) k := by
  subst h; cases g <;> cases h : ConditionHolds l k <;> simp [h]

theorem literal_csub64 (a b : U64) (k mask : U32) (g : Bool) (l : Flags) (h : ∀ j < 16, mask.getLsbD j = ConditionHolds l j) :
    Text.literal_csub64 mask (b2i 32 g) a b k = b2i 32 (ConditionHolds (if g then AddWithCarry a (~~~b) true else l) (k &&& 15#32).toNat) := by
  simp only [Text.literal_csub64, bit, b2i_ne, show ∀ j, csub64 a b j = _ from fun j => csub_eq (by decide) a b j, h _ (low15 k)]
  exact congrArg (b2i 32) (chosen g _ _ l _ rfl)

theorem literal_cadd64 (a b : U64) (k mask : U32) (g : Bool) (l : Flags) (h : ∀ j < 16, mask.getLsbD j = ConditionHolds l j) :
    Text.literal_cadd64 mask (b2i 32 g) a b k = b2i 32 (ConditionHolds (if g then AddWithCarry a b false else l) (k &&& 15#32).toNat) := by
  simp only [Text.literal_cadd64, bit, b2i_ne, show ∀ j, cadd64 a b j = _ from fun j => cadd_eq (by decide) a b j, h _ (low15 k)]
  exact congrArg (b2i 32) (chosen g _ _ l _ rfl)

theorem literal_cfcmp64 (a b : U64) (k mask : U32) (g : Bool) (l : Flags) (h : ∀ j < 16, mask.getLsbD j = ConditionHolds l j) :
    Text.literal_cfcmp64 mask (b2i 32 g) a b k = b2i 32 (ConditionHolds (if g then FPCompare Fmt.D a.toNat b.toNat else l) (k &&& 15#32).toNat) := by
  simp only [Text.literal_cfcmp64, bit, b2i_ne, show ∀ j, cfcmp64 a b j = _ from fun j => cfcmp_eq goodD a.toNat b.toNat j, h _ (low15 k)]
  exact congrArg (b2i 32) (chosen g _ _ l _ rfl)

theorem literal_csub32 (a b : U32) (k mask : U32) (g : Bool) (l : Flags) (h : ∀ j < 16, mask.getLsbD j = ConditionHolds l j) :
    Text.literal_csub32 mask (b2i 32 g) a b k = b2i 32 (ConditionHolds (if g then AddWithCarry a (~~~b) true else l) (k &&& 15#32).toNat) := by
  simp only [Text.literal_csub32, bit, b2i_ne, show ∀ j, csub32 a b j = _ from fun j => csub_eq (by decide) a b j, h _ (low15 k)]
  exact congrArg (b2i 32) (chosen g _ _ l _ rfl)

theorem literal_cadd32 (a b : U32) (k mask : U32) (g : Bool) (l : Flags) (h : ∀ j < 16, mask.getLsbD j = ConditionHolds l j) :
    Text.literal_cadd32 mask (b2i 32 g) a b k = b2i 32 (ConditionHolds (if g then AddWithCarry a b false else l) (k &&& 15#32).toNat) := by
  simp only [Text.literal_cadd32, bit, b2i_ne, show ∀ j, cadd32 a b j = _ from fun j => cadd_eq (by decide) a b j, h _ (low15 k)]
  exact congrArg (b2i 32) (chosen g _ _ l _ rfl)

theorem literal_cfcmp32 (a b : U32) (k mask : U32) (g : Bool) (l : Flags) (h : ∀ j < 16, mask.getLsbD j = ConditionHolds l j) :
    Text.literal_cfcmp32 mask (b2i 32 g) a b k = b2i 32 (ConditionHolds (if g then FPCompare Fmt.S a.toNat b.toNat else l) (k &&& 15#32).toNat) := by
  simp only [Text.literal_cfcmp32, bit, b2i_ne, show ∀ j, cfcmp32 a b j = _ from fun j => cfcmp_eq goodS a.toNat b.toNat j, h _ (low15 k)]
  exact congrArg (b2i 32) (chosen g _ _ l _ rfl)
