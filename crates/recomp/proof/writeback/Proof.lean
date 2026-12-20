prelude
import Expected
import Anneal.MirWp.Execution

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Spec

private def invert (a : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.pow 2 64 - (a.toNat + 1))

private def union (a b : BitVec 64) : BitVec 64 :=
  .ofFin ⟨Nat.lor a.toNat b.toNat, lor_lt_two_pow a.isLt b.isLt⟩

private def stores (k a l : BitVec 64) : BitVec 64 :=
  .ofFin ⟨Nat.land k.toNat (union (invert a) l).toNat, land_lt_two_pow k.isLt (union (invert a) l).isLt⟩

private theorem complement (a : BitVec 64) (i : Nat) (hi : i < 64) :
    (invert a).toNat.testBit i = !(a.toNat.testBit i) := by
  let mask := Nat.pow 2 64 - 1
  let inv := Nat.xor a.toNat mask
  have clear : Nat.land a.toNat inv = 0 := by
    apply eq_of_testBit_eq
    intro j
    dsimp only [inv, mask]
    rw [testBit_land, testBit_xor, zero_testBit, testBit_two_pow_sub_one]
    cases Nat.lt_or_ge j 64 with
    | inl lt => rw [decide_eq_true lt]; cases a.toNat.testBit j <;> rfl
    | inr ge => rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) ge))]; rfl
  have full : Nat.lor a.toNat inv = mask := by
    apply eq_of_testBit_eq
    intro j
    dsimp only [inv, mask]
    rw [testBit_lor, testBit_xor, testBit_two_pow_sub_one]
    cases Nat.lt_or_ge j 64 with
    | inl lt => rw [decide_eq_true lt]; cases a.toNat.testBit j <;> rfl
    | inr ge => rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) ge)),
                      decide_eq_false (Nat.not_lt_of_ge ge)]; rfl
  have sum := lor_add_land a.toNat inv
  rw [clear, full, Nat.add_zero] at sum
  have bits : (invert a).toNat = inv := by
    change Nat.mod (Nat.pow 2 64 - (a.toNat + 1)) (Nat.pow 2 64) = inv
    rw [Nat.add_comm a.toNat 1, ← Nat.sub_sub]
    change Nat.mod (mask - a.toNat) (Nat.pow 2 64) = inv
    rw [sum, Nat.add_sub_cancel_left]
    exact Nat.mod_eq_of_lt (xor_lt_two_pow a.isLt (by decide))
  rw [bits]
  dsimp only [inv, mask]
  rw [testBit_xor, testBit_two_pow_sub_one, decide_eq_true hi]
  cases a.toNat.testBit i <;> rfl

private theorem observable (k a l : BitVec 64) : preserves k a l (stores k a l) := by
  intro i hi old fresh
  have projected : (stores k a l).toNat.testBit i =
      (k.toNat.testBit i && (!(a.toNat.testBit i) || l.toNat.testBit i)) := by
    change (Nat.land k.toNat (Nat.lor (invert a).toNat l.toNat)).testBit i = _
    rw [testBit_land, testBit_lor, complement a i hi]
  rw [projected]
  cases k.toNat.testBit i <;> cases a.toNat.testBit i <;>
    cases l.toNat.testBit i <;> simp [slot]

private theorem not_word (x : BitVec 64) :
    (Val.scalar ⟨.i64, false, truncateBits .i64 (bvOfInt 128 (intNot
      (decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩)))⟩) = word (invert x) := by
  apply congrArg (fun b => Val.scalar ⟨.i64, false, b⟩)
  apply bitVec_eq_of_toNat_eq
  change (truncateBits .i64 (bvOfInt 128 (.negSucc
    (truncateBits .i64 (bvZeroExtend 128 x)).toNat))).toNat = _
  have mod64 : Nat.mod x.toNat (intWidthModulus .i64) = x.toNat := Nat.mod_eq_of_lt x.isLt
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat,
      truncateBits_bvOfInt_negSucc_toNat, mod64, bvZeroExtend_128_toNat]
  exact (Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < Nat.pow 2 64)
    (Nat.zero_lt_succ x.toNat))).symm

private theorem run (k a l : BitVec 64) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [word k, word a, word l] 0 Captured.body_0.locals))
      (word (stores k a l)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v k, v a, v l] ++ slots)
  let n := invert a
  let m := union n l
  refine .next (next := state 1 [u,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [v k,d,d,d,d]) (step_u64Use k rfl rfl) ?_
  refine .next (next := state 3 [v k,u,d,d,d]) rfl ?_
  refine .next (next := state 4 [v k,u,u,d,d]) rfl ?_
  refine .next (next := state 5 [v k,u,u,u,d]) rfl ?_
  refine .next (next := state 6 [v k,u,u,v a,d]) (step_u64Use a rfl rfl) ?_
  refine .next (next := state 7 [v k,u,v n,u,d]) (step_eq_evalAssignWith rfl (not_word a) rfl) ?_
  refine .next (next := state 8 [v k,u,v n,d,d]) rfl ?_
  refine .next (next := state 9 [v k,u,v n,d,u]) rfl ?_
  refine .next (next := state 10 [v k,u,v n,d,v l]) (step_u64Use l rfl rfl) ?_
  refine .next (next := state 11 [v k,v m,u,d,u]) (step_u64Or n l rfl rfl) ?_
  refine .next (next := state 12 [v k,v m,u,d,d]) rfl ?_
  refine .next (next := state 13 [v k,v m,d,d,d]) rfl ?_
  let done := fun i slots => mkState 0 i ([v (stores k a l), v k, v a, v l] ++ slots)
  refine .next (next := done 14 [u,u,d,d,d]) (step_u64And k m rfl rfl) ?_
  refine .next (next := done 15 [u,d,d,d,d]) rfl ?_
  exact .next (next := done 16 [d,d,d,d,d]) rfl (.ret rfl)

private def both (a b : Mask) : Mask :=
  .ofFin ⟨Nat.land a.toNat b.toNat, land_lt_two_pow a.isLt b.isLt⟩

private def missing (r d s l : Mask) : Mask :=
  both (union r (both s (invert d))) (invert l)

private theorem exact_errors (r d s l : Mask) : detects r d s l (missing r d s l) := by
  intro i hi
  have bit : (missing r d s l).toNat.testBit i =
      ((r.toNat.testBit i || (s.toNat.testBit i && !(d.toNat.testBit i))) && !(l.toNat.testBit i)) := by
    change (Nat.land (Nat.lor r.toNat (Nat.land s.toNat (invert d).toNat))
      (invert l).toNat).testBit i = _
    rw [testBit_land, testBit_lor, testBit_land, complement d i hi, complement l i hi]
  rw [bit]
  cases r.toNat.testBit i <;> cases d.toNat.testBit i <;>
    cases s.toNat.testBit i <;> cases l.toNat.testBit i <;> simp

private theorem local_rule (r d s l : Mask) (i : Nat) (hi : i < 64)
    (ok : missing r d s l = 0) :
    (r.toNat.testBit i = true → l.toNat.testBit i = true) ∧
    (s.toNat.testBit i = true → d.toNat.testBit i = false → l.toNat.testBit i = true) := by
  have bit := exact_errors r d s l i hi
  rw [ok] at bit
  change (Nat.testBit 0 i = true ↔ _) at bit
  rw [zero_testBit] at bit
  cases hr : r.toNat.testBit i <;> cases hd : d.toNat.testBit i <;>
    cases hs : s.toNat.testBit i <;> cases hl : l.toNat.testBit i <;>
    simp [hr, hd, hs, hl] at bit ⊢

private theorem path_sound : paths stores missing := by
  intro r d l edge node valid p n i hi chain seen
  have first : (l (p 0)).toNat.testBit i = true := by
    induction n generalizing p with
    | zero => exact (local_rule _ _ _ _ i hi (node (p 0))).1 seen
    | succ n ih =>
      have tail := ih (fun j => p (j+1)) (fun j lt => chain (j+1) (Nat.succ_lt_succ lt)) seen
      let ⟨next, clear⟩ := chain 0 (Nat.zero_lt_succ n)
      exact (local_rule _ _ _ _ i hi (valid _ _ next)).2 tail clear
  refine ⟨first, ?_⟩
  intro k b old fresh
  exact (observable k b (l (p 0)) i hi old fresh).2.1 first

private theorem written_sound : written missing := by
  intro writes dirty edge valid p n i hi clean chain marked
  induction n with
  | zero => rw [clean] at marked; cases marked
  | succ n ih =>
    cases hw : (writes (p n)).toNat.testBit i with
    | true => exact ⟨n, Nat.lt_succ_self n, hw⟩
    | false =>
      have step := valid _ _ (chain n (Nat.lt_succ_self n))
      have prev := (local_rule _ _ _ _ i hi step).2 marked hw
      let ⟨j, lt, h⟩ := ih (fun j lt => chain j (Nat.lt_succ_of_lt lt)) prev
      exact ⟨j, Nat.lt_succ_of_lt lt, h⟩

private theorem delivered {a d k l next : Mask} {r f : Bank} (locals : Bank)
    (equal : agrees l r f) (ok : missing a 0 next l = 0)
    (keep : ∀ i, i < 64 → k.toNat.testBit i = (d.toNat.testBit i && l.toNat.testBit i)) :
    inputs a (put k r locals) = inputs a (put d f locals) := by
  apply funext
  intro i
  cases Nat.lt_or_ge i 64 with
  | inl hi =>
    cases ha : a.toNat.testBit i with
    | false => simp [inputs, hi, ha, slot]
    | true =>
      have need := (local_rule _ _ _ _ i hi ok).1 ha
      simp [inputs, hi, ha, put, keep i hi, need, equal i hi need]
  | inr ge => simp [inputs, Nat.not_lt_of_ge ge]

private theorem calls_sound : calls stores missing := by
  intro args dirty kept bypass live later changed slow fast locals callee n start step
  have all : ∀ t, t ≤ n → agrees (live t) (slow t) (fast t) := by
    intro t bound
    induction t with
    | zero => exact start
    | succ t ih =>
      have prior := ih (Nat.le_of_succ_le bound)
      let ⟨ok, post, mask, left, right⟩ := step t bound
      have same := delivered (locals t) prior ok mask
      intro i hi used
      rw [left i hi used, right i hi used, same]
      cases write : (changed t).toNat.testBit i with
      | true => simp [put, write, slot]
      | false =>
        have need := (local_rule _ _ _ _ i hi post).2 used write
        have liveIn := (local_rule _ _ _ _ i hi ok).2 need (zero_testBit i)
        have preserved := (observable (kept t) (bypass t) (later t) i hi
          (fast t i) (locals t i)).2.1 need
        simp [slot] at preserved
        simpa [put, write, prior i hi liveIn, slot] using preserved.symm
  refine ⟨all n (Nat.le_refl n), ?_⟩
  intro t ht
  exact delivered (locals t) (all t (Nat.le_of_lt ht)) (step t ht).1 (step t ht).2.2.1

private theorem run_check (r k s l : Mask) :
    Executes Captured.body_1
      (mkState 0 0 (initLocalsLoop Captured.body_1
        [word r, word k, word s, word l] 0 Captured.body_1.locals))
      (word (missing r k s l)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v r, v k, v s, v l] ++ slots)
  let n := invert k
  let a := both s n
  let m := union r a
  let h := invert l
  refine .next (next := state 1 [u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,v r,d,d,d,d,d,d]) (step_u64Use r rfl rfl) ?_
  refine .next (next := state 4 [u,v r,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 5 [u,v r,u,u,d,d,d,d]) rfl ?_
  refine .next (next := state 6 [u,v r,u,v s,d,d,d,d]) (step_u64Use s rfl rfl) ?_
  refine .next (next := state 7 [u,v r,u,v s,u,d,d,d]) rfl ?_
  refine .next (next := state 8 [u,v r,u,v s,u,u,d,d]) rfl ?_
  refine .next (next := state 9 [u,v r,u,v s,u,v k,d,d]) (step_u64Use k rfl rfl) ?_
  refine .next (next := state 10 [u,v r,u,v s,v n,u,d,d]) (step_eq_evalAssignWith rfl (not_word k) rfl) ?_
  refine .next (next := state 11 [u,v r,u,v s,v n,d,d,d]) rfl ?_
  refine .next (next := state 12 [u,v r,v a,u,u,d,d,d]) (step_u64And s n rfl rfl) ?_
  refine .next (next := state 13 [u,v r,v a,u,d,d,d,d]) rfl ?_
  refine .next (next := state 14 [u,v r,v a,d,d,d,d,d]) rfl ?_
  refine .next (next := state 15 [v m,u,u,d,d,d,d,d]) (step_u64Or r a rfl rfl) ?_
  refine .next (next := state 16 [v m,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 17 [v m,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 18 [v m,d,d,d,d,d,u,d]) rfl ?_
  refine .next (next := state 19 [v m,d,d,d,d,d,u,u]) rfl ?_
  refine .next (next := state 20 [v m,d,d,d,d,d,u,v l]) (step_u64Use l rfl rfl) ?_
  refine .next (next := state 21 [v m,d,d,d,d,d,v h,u]) (step_eq_evalAssignWith rfl (not_word l) rfl) ?_
  refine .next (next := state 22 [v m,d,d,d,d,d,v h,d]) rfl ?_
  let done := fun i slots => mkState 0 i ([v (missing r k s l), v r, v k, v s, v l] ++ slots)
  refine .next (next := done 23 [u,d,d,d,d,d,u,d]) (step_u64And m h rfl rfl) ?_
  refine .next (next := done 24 [u,d,d,d,d,d,d,d]) rfl ?_
  exact .next (next := done 25 [d,d,d,d,d,d,d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ n =>
      cases n with
      | succ _ => cases found
      | zero =>
        injection found with hb
        subst body
        refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
        change checkArgsMatch vs [.int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true at valid
        let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
        let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
        let ⟨z, zs, h3, hz, tz⟩ := checkArgsMatch_cons_iff.mp ty
        let ⟨w, ws, h4, hw, tw⟩ := checkArgsMatch_cons_iff.mp tz
        subst h1; subst h2; subst h3; subst h4
        let ⟨r, h5⟩ := as_word hx
        let ⟨d, h6⟩ := as_word hy
        let ⟨s, h7⟩ := as_word hz
        let ⟨l, h8⟩ := as_word hw
        subst h5; subst h6; subst h7; subst h8
        rw [checkArgsMatch_nil_iff.mp tw]
        exact executes_safe (run_check r d s l)
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i64 false, .int .i64 false, .int .i64 false] = true at valid
      let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
      let ⟨z, zs, h3, hz, tz⟩ := checkArgsMatch_cons_iff.mp ty
      subst h1; subst h2; subst h3
      let ⟨k, h4⟩ := as_word hx
      let ⟨a, h5⟩ := as_word hy
      let ⟨l, h6⟩ := as_word hz
      subst h4; subst h5; subst h6
      rw [checkArgsMatch_nil_iff.mp tz]
      exact executes_safe (run k a l)
  · refine ⟨stores, missing, ?_, ?_, path_sound, written_sound, calls_sound⟩
    · intro k a l
      refine ⟨observable k a l, behavior_of_returns rfl rfl ?_ (executes_returns (run k a l))⟩
      change checkArgsMatch [word k, word a, word l] [.int .i64 false, .int .i64 false, .int .i64 false] = true
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend k, ?_⟩
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend a, ?_⟩
      exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend l, rfl⟩
    · intro r d s l
      refine ⟨exact_errors r d s l, behavior_of_returns rfl rfl ?_ (executes_returns (run_check r d s l))⟩
      change checkArgsMatch [word r, word d, word s, word l]
        [.int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend r, ?_⟩
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend d, ?_⟩
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend s, ?_⟩
      exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend l, rfl⟩

end Proof
