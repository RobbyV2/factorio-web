prelude
import Expected
import Ties
import Anneal.MirWp.Execution
import Anneal.BitVecArith

noncomputable section
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Spec

private def sinks (p a r : Mask) :=
  Anneal.BitVec.or (Anneal.BitVec.and p (Anneal.BitVec.not a)) r

private theorem selected (p a r : Mask) (i : Nat) (hi : i < 64) :
    marked (sinks p a r) i ↔ (marked p i ∧ ¬marked a i) ∨ marked r i := by
  unfold sinks marked
  rw [Anneal.BitVec.testBit_or, Anneal.BitVec.testBit_and,
      Anneal.BitVec.testBit_not, decide_eq_true hi]
  cases p.toNat.testBit i <;> cases a.toNat.testBit i <;>
    cases r.toNat.testBit i <;> simp

private theorem not_word (x : BitVec 64) :
    (Val.scalar ⟨.i64, false, truncateBits .i64 (bvOfInt 128 (intNot
      (decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩)))⟩) = word (Anneal.BitVec.not x) := by
  apply congrArg (fun b => Val.scalar ⟨.i64, false, b⟩)
  apply bitVec_eq_of_toNat_eq
  change (truncateBits .i64 (bvOfInt 128 (.negSucc
    (truncateBits .i64 (bvZeroExtend 128 x)).toNat))).toNat = _
  have mod64 : Nat.mod x.toNat (intWidthModulus .i64) = x.toNat := Nat.mod_eq_of_lt x.isLt
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat,
      truncateBits_bvOfInt_negSucc_toNat, mod64, bvZeroExtend_128_toNat,
      Anneal.BitVecArith.toNat_not_eq_sub, Nat.sub_sub, Nat.add_comm 1]
  rfl

private theorem run (w r o : Mask) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [word w, word r, word o] 0 Captured.body_0.locals))
      (word (sinks w r o)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v w, v r, v o] ++ slots)
  let n := Anneal.BitVec.not r
  let a := Anneal.BitVec.and w n
  refine .next (next := state 1 [u,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,v w,d,d,d]) (step_u64Use w rfl rfl) ?_
  refine .next (next := state 4 [u,v w,u,d,d]) rfl ?_
  refine .next (next := state 5 [u,v w,u,u,d]) rfl ?_
  refine .next (next := state 6 [u,v w,u,v r,d]) (step_u64Use r rfl rfl) ?_
  refine .next (next := state 7 [u,v w,v n,u,d]) (step_eq_evalAssignWith rfl (not_word r) rfl) ?_
  refine .next (next := state 8 [u,v w,v n,d,d]) rfl ?_
  refine .next (next := state 9 [v a,u,u,d,d]) (step_u64And w n rfl rfl) ?_
  refine .next (next := state 10 [v a,u,d,d,d]) rfl ?_
  refine .next (next := state 11 [v a,d,d,d,d]) rfl ?_
  refine .next (next := state 12 [v a,d,d,d,u]) rfl ?_
  refine .next (next := state 13 [v a,d,d,d,v o]) (step_u64Use o rfl rfl) ?_
  let done := fun i slots => mkState 0 i ([v (sinks w r o), v w, v r, v o] ++ slots)
  refine .next (next := done 14 [u,d,d,d,u]) (step_u64Or a o rfl rfl) ?_
  refine .next (next := done 15 [u,d,d,d,d]) rfl ?_
  exact .next (next := done 16 [d,d,d,d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

private theorem backward : region sinks := by
  intro n read write need loose raw scan nan f s a b start run
  have advance : ∀ k, k < n →
      (∀ i, i < 64 → agree nan (marked (need k) i) (f k i) (s k i)) →
      a k = b k ∧ ∀ i, i < 64 → agree nan (marked (need (k+1)) i) (f (k+1) i) (s (k+1) i) := by
    intro k hk before
    let ⟨rule, dead⟩ := scan k hk
    let ⟨keep, execute⟩ := run k hk
    have inputs : ∀ i, i < 64 → marked (read k) i → agree nan (loose k = false) (f k i) (s k i) := by
      intro i hi used
      refine ⟨(before i hi).1, fun strict => (before i hi).2 ?_⟩
      apply rule i hi
      rw [strict, selected _ _ _ i hi]
      exact .inr used
    let ⟨effects, outputs⟩ := execute inputs
    refine ⟨effects, ?_⟩
    intro i hi
    cases bit : (write k).toNat.testBit i with
    | true =>
      let ⟨same, exactBit⟩ := outputs i hi bit
      refine ⟨same, fun live => exactBit ?_⟩
      cases eq : raw k with
      | true => exact False.elim (dead eq i hi bit live)
      | false => rfl
    | false =>
      have untouched : ¬marked (write k) i := by
        unfold marked; rw [bit]; intro h; cases h
      let ⟨left, right⟩ := keep i hi untouched
      rw [left, right]
      refine ⟨(before i hi).1, fun live => (before i hi).2 ?_⟩
      apply rule i hi
      rw [selected _ _ _ i hi]
      exact .inl ⟨live, untouched⟩
  have state : ∀ k, k ≤ n → ∀ i, i < 64 → agree nan (marked (need k) i) (f k i) (s k i) := by
    intro k bound
    induction k with
    | zero => exact start
    | succ k ih => exact (advance k bound (ih (Nat.le_of_succ_le bound))).2
  exact ⟨fun k hk => (advance k hk (state k (Nat.le_of_lt hk))).1,
    state⟩

variable {a r p : Nat → Mask} {q : Nat → Bool} {n : Nat}

private theorem update (h : graph sinks a r p q n) (k : Nat) (hk : k < n) (active : q k = true)
    (i : Nat) (hi : i < 64) :
    marked (p (k+1)) i ↔ (marked (p k) i ∧ ¬marked (a k) i) ∨ i = k := by
  let ⟨eq, fresh, _⟩ := h.2.2 k hk
  rw [eq, active]
  change marked (sinks _ _ _) i ↔ _
  rw [selected _ _ _ i hi, fresh i hi]

private theorem skip (h : graph sinks a r p q n) (k : Nat) (hk : k < n) (raw : q k = false) :
    p (k+1) = p k := by
  rw [(h.2.2 k hk).1, raw]
  rfl

private theorem sink (h : graph sinks a r p q n) (i : Nat) (hi : i < 64)
    (t : Nat) (ht : t ≤ n) (bit : marked (p t) i) :
    i < t ∧ q i = true ∧ ∀ k, k < t → q k = true → ¬marked (a k) i := by
  induction t with
  | zero =>
    unfold marked at bit
    rw [h.2.1] at bit
    change Nat.testBit 0 i = true at bit
    rw [zero_testBit] at bit
    cases bit
  | succ t ih =>
    have retain : (marked (p t) i ∧ (q t = true → ¬marked (a t) i)) ∨ (i = t ∧ q t = true) := by
      cases active : q t with
      | false =>
        rw [skip h t ht active] at bit
        exact .inl ⟨bit, by intro contra; cases contra⟩
      | true =>
        cases (update h t ht active i hi).mp bit with
        | inl live => exact .inl ⟨live.1, fun _ => live.2⟩
        | inr eq => exact .inr ⟨eq, rfl⟩
    cases retain with
    | inl retained =>
      let ⟨lt, strict, prior⟩ := ih (Nat.le_of_succ_le ht) retained.1
      refine ⟨Nat.lt_succ_of_lt lt, strict, ?_⟩
      intro k hk
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
      | inl before => exact prior k before
      | inr same => subst k; exact retained.2
    | inr fresh =>
      let ⟨eq, strict⟩ := fresh
      subst i
      refine ⟨Nat.lt_succ_self t, strict, ?_⟩
      intro k hk _ used
      have order := (h.2.2 k (Nat.lt_of_lt_of_le hk ht)).2.2 t hi used
      exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hk) order.1

private theorem coverage (h : graph sinks a r p q n) : complete a q n (p n) := by
  intro bad prop
  constructor
  · intro checked
    have back : ∀ t, t ≤ n → clean (p t) bad → ∀ i, i < t → q i = true → bad i = false := by
      intro t bound
      induction t with
      | zero => intro _ i lt; exact False.elim (Nat.not_lt_zero i lt)
      | succ t ih =>
        intro ok i lt strict
        have width := Nat.lt_of_lt_of_le bound h.1
        have last : q t = true → bad t = false :=
          fun on => ok t width ((update h t bound on t width).mpr (.inr rfl))
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
        | inr eq => subst i; exact last strict
        | inl earlier =>
          refine ih (Nat.le_of_succ_le bound) ?_ i earlier strict
          cases on : q t with
          | false => rw [skip h t bound on] at ok; exact ok
          | true =>
            intro j hj live
            cases used : (a t).toNat.testBit j with
            | true => exact prop t bound on (last on) j hj used
            | false =>
              refine ok j hj ((update h t bound on j hj).mpr (.inl ⟨live, ?_⟩))
              unfold marked; rw [used]; intro contra; cases contra
    exact back n (Nat.le_refl n) checked
  · intro all i hi live
    let ⟨lt, strict, _⟩ := sink h i hi n (Nat.le_refl n) live
    exact all i lt strict

private theorem necessary (h : graph sinks a r p q n) (other : Mask) (ok : complete a q n other)
    (i : Nat) (hi : i < 64) (live : marked (p n) i) : marked other i := by
  let ⟨lt, strict, unused⟩ := sink h i hi n (Nat.le_refl n) live
  let isolated := fun j : Nat => decide (j = i)
  have prop : propagates a q n isolated := by
    intro k hk on _ j _ used
    exact decide_eq_false (fun eq => unused k hk on (eq ▸ used))
  cases bit : other.toNat.testBit i with
  | true => exact bit
  | false =>
    have skip : clean other isolated := by
      intro j _ present
      apply decide_eq_false
      intro eq
      subst j
      unfold marked at present
      rw [bit] at present
      cases present
    have miss := (ok isolated prop).mp skip i lt strict
    simp [isolated] at miss

private theorem ordered {nan : Nat → Bool} {x y : Nat} (same : numeric nan x y)
    (ok : nan x = false) : x = y := by
  unfold numeric at same
  rw [ok] at same
  cases other : nan y <;> rw [other] at same
  · exact Option.some.inj same
  · cases same

private theorem equivalent (h : graph sinks a r p q n) : replay a q n (p n) := by
  intro fast slow nan prop same pass guard commit observe
  cases pass with
  | false => rfl
  | true =>
    have clear := (coverage h _ prop).mp (guard.mp rfl)
    have forward : ∀ t, t ≤ n → ∀ i, i < t → agree nan (q i = true) (fast i) (slow i) := by
      intro t ht
      induction t with
      | zero => intro i lt; exact False.elim (Nat.not_lt_zero i lt)
      | succ t ih =>
        intro i lt
        have prior := ih (Nat.le_of_succ_le ht)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
        | inl before => exact prior i before
        | inr eq =>
          subst i
          have eq := same t ht (fun j hj used =>
            let edge := (h.2.2 t ht).2.2 j hj used
            let input := prior j edge.1
            ⟨input.1, fun on => input.2 (edge.2 on)⟩)
          exact ⟨eq, fun on => ordered eq (clear t ht on)⟩
    exact observe fast slow (forward n (Nat.le_refl n))

private theorem exactExtrema : extrema := by
  intro maximum x y sign q
  have both : Nat.land x x = x ∧ Nat.lor x x = x := by
    constructor <;> apply eq_of_testBit_eq <;> intro i
    · rw [testBit_land]; cases x.testBit i <;> rfl
    · rw [testBit_lor]; cases x.testBit i <;> rfl
  cases maximum
  case' false => refine ⟨rfl, rfl, both.2, lor_zero_right sign, lor_zero_left sign, ?_⟩
  case' true => refine ⟨rfl, rfl, both.1, land_zero_right sign, land_zero_left sign, ?_⟩
  all_goals intro a b; cases a <;> cases b <;> first | rfl | exact True.intro

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i64 false, .int .i64 false, .int .i64 false] = true at valid
      let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
      let ⟨z, zs, h3, hz, tz⟩ := checkArgsMatch_cons_iff.mp ty
      subst h1; subst h2; subst h3
      let ⟨w, h4⟩ := as_word hx
      let ⟨r, h5⟩ := as_word hy
      let ⟨o, h6⟩ := as_word hz
      subst h4; subst h5; subst h6
      rw [checkArgsMatch_nil_iff.mp tz]
      exact executes_safe (run w r o)
  · refine ⟨exactExtrema, Lists.hold, Group.alike ⟨by decide, by decide⟩ (by decide), Group.alike ⟨by decide, by decide⟩ (by decide), sinks, ?_, backward, fun _ _ _ _ _ h => ⟨coverage h, necessary h, equivalent h⟩⟩
    intro w r o
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run w r o))
    change checkArgsMatch [word w, word r, word o] [.int .i64 false, .int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend w, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend r, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend o, rfl⟩

end Proof
