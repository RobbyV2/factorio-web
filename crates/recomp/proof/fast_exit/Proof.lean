prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.BitVecArith

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Spec

private def residual (w r o : Mask) :=
  Anneal.BitVec.and (Anneal.BitVec.and w (Anneal.BitVec.not r)) o

private theorem selected (w r o : Mask) (i : Nat) (hi : i < 64) :
    (residual w r o).toNat.testBit i =
      (w.toNat.testBit i && !(r.toNat.testBit i) && o.toNat.testBit i) := by
  change (Nat.land (Nat.land w.toNat (Anneal.BitVec.not r).toNat) o.toNat).testBit i = _
  rw [testBit_land, testBit_land, Anneal.BitVec.toNat_not, testBit_xor,
      testBit_two_pow_sub_one, decide_eq_true hi]
  cases r.toNat.testBit i <;> rfl

private theorem optimal (w r o : Mask) : minimal w r o (residual w r o) := by
  constructor
  · intro entry locals reloaded unchanged inverse i hi live
    unfold put
    rw [selected w r o i hi, live]
    cases hr : r.toNat.testBit i with
    | true =>
      rw [inverse i hi hr]
      cases w.toNat.testBit i <;> rfl
    | false =>
      cases hw : w.toNat.testBit i with
      | true => rfl
      | false => exact (unchanged i hi hw).symm
  · intro other sound i hi needed
    -- One witness suffices for all required stores. Every written value
    -- differs from its entry value, with an intact saved frame.
    let zero : Bank := fun _ => 0
    let changed : Bank := fun j => if w.toNat.testBit j then 1 else 0
    have unchanged : ∀ j, j < 64 → w.toNat.testBit j = false → changed j = zero j := by
      intro j _ h
      unfold changed
      rw [h]
      rfl
    have same := sound zero changed zero unchanged (fun _ _ _ => rfl) i hi
    rw [selected w r o i hi] at needed
    cases hw : w.toNat.testBit i <;> rw [hw] at needed
    · cases needed
    cases hr : r.toNat.testBit i <;> rw [hr] at needed
    · have eq := same needed
      unfold put changed at eq
      rw [hw, hr] at eq
      cases hm : other.toNat.testBit i with
      | true => rfl
      | false =>
        rw [hm] at eq
        cases eq
    · cases needed

private theorem intact (entry : Bank) (ss : List Slot) (mem : Bank) (lo i : Nat)
    (fits : ordered ss lo) (before : i < lo) : spill entry ss mem i = mem i := by
  induction ss generalizing lo mem with
  | nil => rfl
  | cons s ss ih =>
    have lt := Nat.lt_of_lt_of_le before fits.1
    unfold spill
    rw [ih _ _ fits.2 (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))]
    exact ite_eq_right (Nat.ne_of_lt lt)

private theorem inverse (entry locals mem : Bank) (ss : List Slot) (lo i : Nat)
    (fits : ordered ss lo) :
    let after := reload (spill entry ss mem) ss locals
    (saved ss i → after i = entry i) ∧ (¬saved ss i → after i = locals i) := by
  induction ss generalizing lo mem with
  | nil => exact ⟨fun h => False.elim h, fun _ => rfl⟩
  | cons s ss ih =>
    let next := replaceAt mem s.offset (entry s.reg)
    have tail := ih next _ fits.2
    dsimp only [spill, reload, replaceAt, saved]
    cases Nat.decEq i s.reg with
    | isTrue eq =>
      subst i
      have kept := intact entry ss next _ s.offset fits.2 (Nat.lt_add_of_pos_right (by decide))
      unfold next replaceAt at kept
      rw [ite_eq_left rfl] at kept
      rw [ite_eq_left rfl]
      exact ⟨fun _ => kept, fun h => False.elim (h (.inl rfl))⟩
    | isFalse neq =>
      rw [ite_eq_right neq]
      exact ⟨fun h => tail.1 (h.resolve_left neq), fun h => tail.2 (fun yes => h (.inr yes))⟩

private theorem shortcut (w r o m : Mask) (sound : preserves w r o m) : frames w r o m := by
  intro ss size entry locals mem fits mask unchanged room sp
  intro ordinary
  have original : agrees r ordinary entry := by
    intro i hi restored
    unfold ordinary replaceAt
    cases Nat.decEq i 31 with
    | isTrue eq => rw [eq, ite_eq_left rfl, sp, Nat.sub_add_cancel room]
    | isFalse neq =>
      rw [ite_eq_right neq]
      exact (inverse entry locals mem ss 0 i fits).1 (((mask i hi).mp restored).resolve_left neq)
  intro i hi live
  have value := sound entry locals ordinary unchanged original i hi live
  unfold put at value
  cases hr : r.toNat.testBit i with
  | true =>
    rw [hr] at value
    exact value
  | false =>
    have absent : ¬(i = 31 ∨ saved ss i) := by
      intro h
      have bad := (mask i hi).mpr h
      rw [hr] at bad
      cases bad
    rw [hr] at value
    have kept : ordinary i = locals i := by
      unfold ordinary replaceAt
      rw [ite_eq_right (fun eq => absent (.inl eq))]
      exact (inverse entry locals mem ss 0 i fits).2 (fun h => absent (.inr h))
    exact value.trans kept.symm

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
      (word (residual w r o)) := by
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
  let done := fun i slots => mkState 0 i ([v (residual w r o), v w, v r, v o] ++ slots)
  refine .next (next := done 14 [u,d,d,d,u]) (step_u64And a o rfl rfl) ?_
  refine .next (next := done 15 [u,d,d,d,d]) rfl ?_
  exact .next (next := done 16 [d,d,d,d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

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
  · intro w r o
    refine ⟨residual w r o, optimal w r o, shortcut w r o _ (optimal w r o).1,
      behavior_of_returns rfl rfl ?_ (executes_returns (run w r o))⟩
    change checkArgsMatch [word w, word r, word o] [.int .i64 false, .int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend w, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend r, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend o, rfl⟩

end Proof
