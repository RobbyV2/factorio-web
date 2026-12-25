prelude
import Captured
import Access
import Init.Omega
import Anneal.MirWp.Execution
import Anneal.InitLemmas

namespace Accessed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Access

private noncomputable def unsigned (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩

private noncomputable def folds (k : Word) := decide (unsigned k ≤ unsigned (BitVec.ofNat 64 0x1000000))

private theorem decode (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

private theorem folds_iff (k : Word) : folds k = true ↔ k.toNat ≤ first := by
  unfold folds
  rw [decode, decode, decide_eq_true_eq]
  exact Int.ofNat_le

private theorem covered (k : Nat) (h : k ≤ first) : same k := by
  intro base width size small some wide address low high
  have : first = 0x1000000 := rfl
  dsimp only [address] at *
  rcases wide with rfl | rfl <;> omega

private theorem defined (k : Nat) (h : same k) : reads k := by
  intro a size some address low high
  have a_lt := a.isLt
  unfold Rt.at'
  cases w : Rt.wide <;> simp only [w, Bool.false_eq_true, ite_false, ite_true] at high ⊢
  · have := h a.toNat 32 size a_lt some (.inl rfl) low high
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show 0xffffffff % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact this
  · have := h a.toNat 64 size a_lt some (.inr rfl) low high
    rwa [Nat.mod_eq_of_lt a_lt] at this

private theorem best (k : Nat) (small : k < 2^32) (h : same k) : k ≤ first := by
  apply Decidable.byContradiction
  intro over
  have := h (2^64 - k + first) 64 1 (by have : first = 0x1000000 := rfl; omega) (by decide) (.inr rfl)
  have : first = 0x1000000 := rfl
  dsimp only at *
  omega

private theorem run (k : Word) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [word k] 0 Captured.body_0.locals))
      (.bool (folds k)) := by
  let v := LocalSlot.immediate (some (word k))
  let b := LocalSlot.immediate (some (.bool (folds k)))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  refine .next (next := mkState 0 1 [u, v, u]) rfl ?_
  refine .next (next := mkState 0 2 [u, v, v]) (step_u64Use k rfl rfl) ?_
  refine .next (next := mkState 0 3 [b, v, u]) rfl ?_
  exact .next (next := mkState 0 4 [b, v, d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

theorem safe (safety : String → List Val → Prop) : ∀ (id : DefId) (body : Body),
    Trusted.MirSemantics.getElem? Captured.program.bodies id = some body → BodyVerified Captured.program id body (safety body.identity) := by
  intro id body found
  cases id with
  | succ _ => cases found
  | zero =>
    injection found with hb
    subst body
    refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
    change checkArgsMatch vs [.int .i64 false] = true at valid
    let ⟨x, xs, h, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
    subst h
    let ⟨a, h⟩ := as_word hx
    subst h
    rw [checkArgsMatch_nil_iff.mp tx]
    exact executes_safe (run a)

theorem holds : Access.holds Captured.program := by
  intro k
  refine ⟨folds k, fun h => ?_, fun s h => (folds_iff k).mpr (best _ s h),
    behavior_of_returns rfl rfl ?_ (executes_returns (run k))⟩
  · have := covered _ ((folds_iff k).mp h)
    exact ⟨this, defined _ this⟩
  · change checkArgsMatch [word k] [.int .i64 false] = true
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend k, rfl⟩

end Accessed
