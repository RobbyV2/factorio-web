/- Lemmas for theorems about definitions written by `fw lean`: conditions, memory and runs -/
prelude
import Rt
noncomputable section
namespace Rt

/-! Conditions after a comparison -/

section
variable {w : Nat} (a b : BitVec w)
@[simp] theorem csub_0 : csub a b 0 = (a == b) := rfl
@[simp] theorem csub_1 : csub a b 1 = (a != b) := rfl
@[simp] theorem csub_2 : csub a b 2 = b.ule a := rfl
@[simp] theorem csub_3 : csub a b 3 = !b.ule a := rfl
@[simp] theorem csub_8 : csub a b 8 = b.ult a := rfl
@[simp] theorem csub_9 : csub a b 9 = !b.ult a := rfl
@[simp] theorem csub_10 : csub a b 10 = b.sle a := rfl
@[simp] theorem csub_11 : csub a b 11 = !b.sle a := rfl
@[simp] theorem csub_12 : csub a b 12 = b.slt a := rfl
@[simp] theorem csub_13 : csub a b 13 = !b.slt a := rfl
@[simp] theorem cand_0 : cand a b 0 = (a &&& b == 0) := rfl
@[simp] theorem cand_1 : cand a b 1 = !(a &&& b == 0) := rfl
end

@[simp] theorem lane_of64_0 (a b : U64) : lane 64 (of64 a b) 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane, of64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [ite_eq_left (by omega)]; simp
@[simp] theorem lane_of64_1 (a b : U64) : lane 64 (of64 a b) 1 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane, of64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [ite_eq_right (by omega)]; congr 1; omega

/-! Memory. `Apart b k a n`: the k bytes at b touch none of the n bytes at a. -/

def Apart (b : U64) (k : Nat) (a : U64) (n : Nat) : Prop := n ≤ (b - a).toNat ∧ (b - a).toNat + k ≤ 2 ^ 64
theorem Apart.mk {b a : U64} {k n : Nat} (h : n ≤ (b - a).toNat) (g : (b - a).toNat + k ≤ 2 ^ 64) : Apart b k a n := ⟨h, g⟩
-- two places at constant distances from one address
macro "apart" : tactic => `(tactic| exact Rt.Apart.mk (by bv_omega) (by bv_omega))

theorem Apart.at {b a : U64} {k n : Nat} (h : Apart b k a n) (i : U64) (hi : i.toNat < k) : n ≤ (b + i - a).toNat := by
  obtain ⟨h1, h2⟩ := h
  have : (b + i - a).toNat = (b - a).toNat + i.toNat := by
    rw [show b + i - a = (b - a) + i by bv_omega, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Apart.within {b a : U64} {k n : Nat} (h : Apart b k a n) (i : U64) (j : Nat) (hi : i.toNat + j ≤ k) (hj : 0 < j := by decide) :
    Apart (b + i) j a n := by
  obtain ⟨h1, h2⟩ := h
  have : (b + i - a).toNat = (b - a).toNat + i.toNat := by
    rw [show b + i - a = (b - a) + i by bv_omega, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

theorem byte_put_far {m : Mem} {a p : U64} {n w : Nat} {v : BitVec w} (h : n ≤ (p - a).toNat) :
    (put m a n v).byte p = m.byte p := by
  simp only [put]; rw [ite_eq_right (Nat.not_lt.mpr h)]

theorem byte_put {m : Mem} {a p : U64} {n w : Nat} {v : BitVec w} (h : (p - a).toNat < n) :
    (put m a n v).byte p = v.extractLsb' (8 * (p - a).toNat) 8 := by
  simp only [put]; rw [ite_eq_left h]

section
variable {m : Mem} {a b : U64} {n w : Nat} {v : BitVec w}
theorem ld8_far (h : Apart b 1 a n) : ld8 (put m a n v) b = ld8 m b := byte_put_far h.1
theorem ld16_far (h : Apart b 2 a n) : ld16 (put m a n v) b = ld16 m b := by
  simp only [ld16, byte_put_far (h.at 1 (by decide)), byte_put_far h.1]
theorem ld32_far (h : Apart b 4 a n) : ld32 (put m a n v) b = ld32 m b := by
  simp only [ld32, byte_put_far (h.at 1 (by decide)), byte_put_far (h.at 2 (by decide)), byte_put_far (h.at 3 (by decide)), byte_put_far h.1]
theorem ld64_far (h : Apart b 8 a n) : ld64 (put m a n v) b = ld64 m b := by
  simp only [ld64, byte_put_far (h.at 1 (by decide)), byte_put_far (h.at 2 (by decide)), byte_put_far (h.at 3 (by decide)),
    byte_put_far (h.at 4 (by decide)), byte_put_far (h.at 5 (by decide)), byte_put_far (h.at 6 (by decide)), byte_put_far (h.at 7 (by decide)), byte_put_far h.1]
end

-- memory that agrees outside n bytes at a
def Same (a : U64) (n : Nat) (m m' : Mem) : Prop := m.pages = m'.pages ∧ ∀ p : U64, n ≤ (p - a).toNat → m.byte p = m'.byte p

namespace Same
variable {a b : U64} {n k w : Nat} {m m' m'' : Mem} {v : BitVec w}
theorem refl : Same a n m m := ⟨rfl, fun _ _ => rfl⟩
theorem symm (h : Same a n m m') : Same a n m' m := ⟨h.1.symm, fun p hp => (h.2 p hp).symm⟩
theorem trans (h : Same a n m m') (h' : Same a n m' m'') : Same a n m m'' :=
  ⟨h.1.trans h'.1, fun p hp => (h.2 p hp).trans (h'.2 p hp)⟩
-- a store inside the bytes that may differ
theorem put (h : Same a n m m') (hi : (b - a).toNat + k ≤ n) : Same a n m (put m' b k v) := by
  refine ⟨h.1, fun p hp => (h.2 p hp).trans (byte_put_far ?_).symm⟩
  have := p.isLt; have := a.isLt; have := b.isLt
  bv_omega
theorem ld8 (h : Same a n m m') (hb : Apart b 1 a n) : ld8 m b = ld8 m' b := h.2 _ hb.1
theorem ld16 (h : Same a n m m') (hb : Apart b 2 a n) : ld16 m b = ld16 m' b := by
  simp only [Rt.ld16, h.2 _ (hb.at 1 (by decide)), h.2 _ hb.1]
theorem ld32 (h : Same a n m m') (hb : Apart b 4 a n) : ld32 m b = ld32 m' b := by
  simp only [Rt.ld32, h.2 _ (hb.at 1 (by decide)), h.2 _ (hb.at 2 (by decide)), h.2 _ (hb.at 3 (by decide)), h.2 _ hb.1]
theorem ld64 (h : Same a n m m') (hb : Apart b 8 a n) : ld64 m b = ld64 m' b := by
  simp only [Rt.ld64, h.2 _ (hb.at 1 (by decide)), h.2 _ (hb.at 2 (by decide)), h.2 _ (hb.at 3 (by decide)), h.2 _ (hb.at 4 (by decide)),
    h.2 _ (hb.at 5 (by decide)), h.2 _ (hb.at 6 (by decide)), h.2 _ (hb.at 7 (by decide)), h.2 _ hb.1]
theorem ld128 (h : Same a n m m') (hb : Apart b 16 a n) : ld128 m b = ld128 m' b := by
  have h8 : Apart (b + 8) 8 a n := by
    obtain ⟨h1, h2⟩ := hb
    constructor <;> bv_omega
  rw [Rt.ld128, Rt.ld128, h.ld64 h8, h.ld64 ⟨hb.1, by have := hb.2; omega⟩]
end Same

theorem ld128_far {m : Mem} {a b : U64} {n w : Nat} {v : BitVec w} (h : Apart b 16 a n) : ld128 (put m a n v) b = ld128 m b :=
  ((Same.refl (a := a) (n := n)).put (b := a) (by simp)).symm.ld128 h

-- what was stored is loaded
theorem ld64_bit (m : Mem) (a : U64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    (ld64 m a).getLsbD (8 * k + j) = (m.byte (a + BitVec.ofNat 64 k)).getLsbD j := by
  simp only [ld64, BitVec.getLsbD_append]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    try (congr 1; omega)

-- eight bytes out of a store of n
theorem ld64_put_at {m : Mem} {a b : U64} {n w : Nat} {v : BitVec w} (h : (b - a).toNat + 8 ≤ n) (hn : n < 2 ^ 64 := by decide) :
    ld64 (put m a n v) b = v.extractLsb' (8 * (b - a).toNat) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 8 < 8 := by omega
  have e : (b + BitVec.ofNat 64 (i / 8) - a).toNat = (b - a).toNat + i / 8 := by
    rw [show b + BitVec.ofNat 64 (i / 8) - a = (b - a) + BitVec.ofNat 64 (i / 8) by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i / 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [show i = 8 * (i / 8) + i % 8 by omega, ld64_bit _ _ _ _ hk (by omega), byte_put (by omega), e]
  simp only [BitVec.getLsbD_extractLsb']
  rw [decide_eq_true (show i % 8 < 8 by omega), decide_eq_true (show 8 * (i / 8) + i % 8 < 64 by omega)]
  congr 2; omega

theorem ld64_put {m : Mem} {a : U64} {v : U64} : ld64 (put m a 8 v) a = v := by
  rw [ld64_put_at (by simp)]
  simp

theorem ld128_put {m : Mem} {a : U64} {v : V128} : ld128 (put m a 16 v) a = v := by
  have h : (a + 8 - a).toNat = 8 := by rw [show a + 8 - a = 8 by bv_omega]; rfl
  rw [ld128, ld64_put_at (by rw [h]; decide), ld64_put_at (by simp), h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.sub_self]
  split
  · simp [*]
  · rw [decide_eq_true (by omega)]; simp; congr 1; omega

/-! Runs -/

section
variable {σ L R : Type} {call : World σ} {step : L → St R → Step L R}

theorem Runs.now {t : Step L R} {w : σ} {f : Final σ L R} (h : t.eval call w = .inr f) : Runs call step t w f :=
  ⟨1, by simp [run, h]⟩

/- The rule for one version: `I` holds at every label the run comes to, and `Q` where it ends.
A block has to lead from I to I or to Q, which `simp [Step.eval]` shows. -/
def Leads (call : World σ) (I : σ → L → St R → Prop) (Q : Final σ L R → Prop) (t : Step L R) (w : σ) : Prop :=
  match t.eval call w with
  | .inl (w, l, s) => I w l s
  | .inr f => Q f

theorem run_inv {I : σ → L → St R → Prop} {Q : Final σ L R → Prop} (h : ∀ w l s, I w l s → Leads call I Q (step l s) w) :
    ∀ {n t w f}, Leads call I Q t w → run call step n t w = some f → Q f := by
  intro n
  induction n with
  | zero => intro t w f _ hr; simp [run] at hr
  | succ n ih =>
    intro t w f ht hr
    unfold Leads at ht
    simp only [run] at hr
    split at hr <;> rename_i e <;> rw [e] at ht
    · simp only [Option.some.injEq] at hr; exact hr ▸ ht
    · exact ih (h _ _ _ ht) hr

theorem run_more {n k : Nat} {t : Step L R} {w : σ} {f : Final σ L R} (h : run call step n t w = some f) :
    run call step (n + k) t w = some f := by
  induction n generalizing t w with
  | zero => simp [run] at h
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [run] at h ⊢
    split <;> rename_i e <;> rw [e] at h
    · exact h
    · exact ih h

theorem Runs.inv {I : σ → L → St R → Prop} {Q : Final σ L R → Prop} {t : Step L R} {w : σ} {f : Final σ L R}
    (hr : Runs call step t w f) (h : ∀ w l s, I w l s → Leads call I Q (step l s) w) (ht : Leads call I Q t w) : Q f :=
  let ⟨_, hr⟩ := hr; run_inv h ht hr

section
variable {I : σ → L → St R → Prop} {Q : Final σ L R → Prop} {w : σ}
theorem leads_goto {l : L} {s : St R} (h : I w l s) : Leads call I Q (.goto l s) w := h
theorem leads_ret {c : Ctx} {m : Mem} {v : V128} (h : Q (.ret w c m v)) : Leads call I Q (.ret c m v) w := h
end

-- a call that returns takes no step of its own
theorem run_call {f c m p k w w' c' m' v} (h : call w f c m = .ret w' c' m' v) (n : Nat) :
    run call step n (.call f c m p k) w = run call step n (k c' m' v) w' := by
  cases n <;> simp only [run, Step.eval, h]

theorem run_goto {l s w} (n : Nat) : run call step (n + 1) (.goto l s) w = run call step n (step l s) w := by
  simp only [run, Step.eval]

theorem Runs.goto {l s w f} (h : Runs call step (step l s) w f) : Runs call step (.goto l s) w f :=
  let ⟨n, h⟩ := h; ⟨n + 1, (run_goto n).trans h⟩
end

theorem Runs.call {σ L R : Type} {call : World σ} {step : L → St R → Step L R} {g c m p k w w' c' m' v f} (h : call w g c m = .ret w' c' m' v)
    (r : Runs call step (k c' m' v) w' f) : Runs call step (.call g c m p k) w f :=
  let ⟨n, r⟩ := r; ⟨n, (run_call h n).trans r⟩

end Rt
