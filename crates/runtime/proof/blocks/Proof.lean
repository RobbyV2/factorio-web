prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.BitVecArith
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Spec

private def direct (n m : BitVec 64) := Anneal.BitVec.and n (Anneal.BitVec.not m)

private theorem split (n m : BitVec 64) :
    partition n.toNat m.toNat (direct n m).toNat := by
  refine ⟨land_le_left _ _, ?_⟩
  intro k mask
  let a := (direct n m).toNat
  let b := Nat.land n.toNat m.toNat
  have clear : Nat.land a b = 0 := by
    apply eq_of_testBit_eq
    intro i
    change (Nat.land (Nat.land n.toNat (Anneal.BitVec.not m).toNat) (Nat.land n.toNat m.toNat)).testBit i = _
    rw [testBit_land, testBit_land, testBit_land, zero_testBit, Anneal.BitVec.toNat_not,
        testBit_xor, testBit_two_pow_sub_one]
    cases Nat.lt_or_ge i 64 with
    | inl lt => rw [decide_eq_true lt]; cases n.toNat.testBit i <;> cases m.toNat.testBit i <;> rfl
    | inr ge => rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le n.isLt (Nat.pow_le_pow_right (by decide) ge))]; rfl
  have full : Nat.lor a b = n.toNat := by
    apply eq_of_testBit_eq
    intro i
    change (Nat.lor (Nat.land n.toNat (Anneal.BitVec.not m).toNat) (Nat.land n.toNat m.toNat)).testBit i = _
    rw [testBit_lor, testBit_land, testBit_land, Anneal.BitVec.toNat_not, testBit_xor, testBit_two_pow_sub_one]
    cases Nat.lt_or_ge i 64 with
    | inl lt => rw [decide_eq_true lt]; cases n.toNat.testBit i <;> cases m.toNat.testBit i <;> rfl
    | inr ge => rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le n.isLt (Nat.pow_le_pow_right (by decide) ge))]; rfl
  have sum := lor_add_land a b
  rw [clear, full, Nat.add_zero] at sum
  have suffix : b = Nat.mod n.toNat (Nat.pow 2 k) := by
    unfold b
    rw [mask, land_two_pow_sub_one_eq_mod]
  rw [suffix] at sum
  refine ⟨Nat.add_right_cancel (sum.symm.trans (Nat.div_add_mod n.toNat (Nat.pow 2 k)).symm), sum.symm, ?_⟩
  intro i h
  cases Nat.lt_or_ge i a with
  | inl lt => exact .inl ⟨lt, Nat.not_le_of_lt lt⟩
  | inr ge =>
    have offset := Nat.add_sub_of_le ge
    refine .inr ⟨ge, ?_, offset⟩
    apply Anneal.InitLemmas.nat_lt_of_add_lt_add_left (c := a)
    rw [offset, ← sum]
    exact h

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

private theorem run (n m : BitVec 64) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [word n, word m] 0 Captured.body_0.locals))
      (word (direct n m)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v n, v m] ++ slots)
  refine .next (next := state 1 [u,d,d]) rfl ?_
  refine .next (next := state 2 [v n,d,d]) (step_u64Use n rfl rfl) ?_
  refine .next (next := state 3 [v n,u,d]) rfl ?_
  refine .next (next := state 4 [v n,u,u]) rfl ?_
  refine .next (next := state 5 [v n,u,v m]) (step_u64Use m rfl rfl) ?_
  refine .next (next := state 6 [v n,v (Anneal.BitVec.not m),u]) (step_eq_evalAssignWith rfl (not_word m) rfl) ?_
  refine .next (next := state 7 [v n,v (Anneal.BitVec.not m),d]) rfl ?_
  let done := fun i slots => mkState 0 i ([v (direct n m), v n, v m] ++ slots)
  refine .next (next := done 8 [u,u,d]) (step_u64And n (Anneal.BitVec.not m) rfl rfl) ?_
  refine .next (next := done 9 [u,d,d]) rfl ?_
  exact .next (next := done 10 [d,d,d]) rfl (.ret rfl)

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
      change checkArgsMatch vs [.int .i64 false, .int .i64 false] = true at valid
      let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
      subst h1; subst h2
      let ⟨n, h3⟩ := as_word hx
      let ⟨m, h4⟩ := as_word hy
      subst h3; subst h4
      rw [checkArgsMatch_nil_iff.mp ty]
      exact executes_safe (run n m)
  · intro n m
    refine ⟨direct n m, split n m, behavior_of_returns rfl rfl ?_ (executes_returns (run n m))⟩
    change checkArgsMatch [word n, word m] [.int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend n, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend m, rfl⟩

end Proof
