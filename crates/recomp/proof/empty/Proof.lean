prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.InitLemmas
import Anneal.BitVec
import Init.Omega

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Spec

private theorem safe (w : Input) (c : Cursor) (bound : inside w c) : readable w c := by
  unfold inside at bound
  unfold readable
  cases h : w.pass <;> rw [h] at bound <;> dsimp only at * <;> omega

private theorem empty (a : Payload) :
    a = blank ↔ a.bits.toNat = 0 ∧ a.owner.toNat = 0 := by
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  · cases a with
    | mk bits owner =>
      intro h
      have lo : bits = 0 := Anneal.BitVec.eq_of_toNat_eq h.1
      have hi : owner = 0 := Anneal.BitVec.eq_of_toNat_eq h.2
      rw [lo,hi]
      rfl

private theorem test (w : Input) (s : Spec.State) :
    Spec.take w s.mem s.cursor = true ↔ Eligible w s := by
  unfold Spec.take Eligible
  cases w.pass with
  | partition pivot =>
    dsimp only
    split
    · unfold Spec.pair
      rw [decide_eq_true_eq,empty,empty]
      exact ⟨fun h => ⟨by omega,h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩,
        fun h => ⟨h.2.1,h.2.2.1.1,h.2.2.1.2,h.2.2.2⟩⟩
    · exact ⟨fun h => (by cases h),fun h => by have := h.1; omega⟩
  | insertion =>
    dsimp only
    split
    · unfold Spec.insert
      rw [decide_eq_true_eq]
      exact ⟨fun h => ⟨by assumption,h⟩,fun h => h.2⟩
    · rename_i short
      exact ⟨fun h => (by cases h),fun h => (short h.1).elim⟩

private theorem putBack (m : Memory) (p : Nat) (v : Payload) :
    put (put m p v) p (m p) = m := by
  funext k
  unfold put
  split
  · rename_i eq
    rw [eq]
  · rfl

private theorem same (m : Memory) (p : Nat) (h : m p = blank) : put m p blank = m := by
  funext k
  unfold put
  split
  · rename_i eq
    rw [← eq,h]
  · rfl

private theorem last (w : Input) (s : Spec.State) (ok : Eligible w s) :
    scalar w s = publish w s.mem (advance s.cursor) := by
  unfold Eligible at ok
  unfold scalar publish advance
  cases kind : w.pass with
  | partition pivot =>
    rw [kind] at ok
    let ⟨_,p,a,b⟩ := ok
    dsimp only
    rw [same _ _ a,b,same _ _ a,a,same _ _ b,b,same _ _ b,p,Nat.add_sub_cancel]
    rfl
  | insertion =>
    rw [kind] at ok
    have room := ok.1
    dsimp only
    have hole : put s.mem s.cursor.p blank s.cursor.p = blank := by
      unfold put
      rw [ite_eq_left rfl]
    rw [putBack,hole,Nat.add_sub_cancel,Nat.sub_add_cancel room]
    cases Decidable.em (s.cursor.r=24) with
    | inl end_ => rw [end_]; rfl
    | inr more =>
      have left : s.cursor.r-24 ≠ 0 := by omega
      rw [decide_eq_false more,decide_eq_false left,ite_eq_right left]
      rfl

private theorem valid (w : Input) (s : Spec.State) (ok : Eligible w s)
    (range : inside w s.cursor) : inside w (scalar w s).cursor := by
  unfold Eligible at ok
  unfold inside at range
  unfold inside scalar
  cases h : w.pass <;> rw [h] at range ok <;> dsimp only at * <;> omega

private theorem step (w : Input) (s : Spec.State) (n : Nat) (ok : Eligible w s) :
    batch w s (n+1) = batch w (scalar w s) n := by
  rw [last w s ok]
  unfold batch
  have eq : scan w s.mem (n+1) s.cursor =
      (scan w s.mem n (advance s.cursor)).or (some (advance s.cursor)) := by
    change (if Spec.take w s.mem s.cursor then _ else none) = _
    rw [ite_eq_left ((test w s).mpr ok)]
    rfl
  rw [eq]
  have mem : (publish w s.mem (advance s.cursor)).mem = s.mem := by
    unfold publish
    cases w.pass <;> rfl
  have ptr : (publish w s.mem (advance s.cursor)).cursor = advance s.cursor := by
    unfold publish
    cases w.pass <;> rfl
  rw [mem,ptr]
  cases scan w s.mem n (advance s.cursor) <;> rfl

private theorem walkRun (w : Input) (n : Nat) (s : Spec.State) (range : inside w s.cursor) :
    Walk w n s (batch w s n) := by
  induction n generalizing s with
  | zero => exact .limit s
  | succ n ih =>
    cases hit : Spec.take w s.mem s.cursor with
    | false =>
      have no : ¬ Eligible w s := fun h => by
        have yes := (test w s).mpr h
        rw [hit] at yes
        cases yes
      have skip : scan w s.mem (n+1) s.cursor = none := by
        change (if Spec.take w s.mem s.cursor then _ else none) = _
        rw [hit]
        rfl
      unfold batch
      rw [skip]
      exact .stop s n (safe w _ range) no
    | true =>
      have ok := (test w s).mp hit
      have next := valid w s ok range
      rw [step w s n ok]
      exact .move s _ n (safe w _ range) ok next (ih _ next)

private theorem runs : runLaw := by
  intro w s n range
  refine ⟨walkRun w n s range,?_⟩
  have all (k : Nat) (a b : Spec.State) (run : Walk w k a b) (valid : inside w a.cursor) :
      b.mem = a.mem ∧ inside w b.cursor ∧ (enough w a.cursor k → ¬ Eligible w b) := by
    induction run with
    | limit a =>
      refine ⟨rfl,valid,?_⟩
      unfold Eligible enough
      cases w.pass <;> dsimp only <;> omega
    | stop a k _ miss => exact ⟨rfl,valid,fun _ => miss⟩
    | move a b k _ ok next _ ih =>
      let ⟨mem,bounds,stop⟩ := ih next
      refine ⟨?_,bounds,?_⟩
      · rw [mem,last w a ok]
        unfold publish
        cases w.pass <;> rfl
      · intro size
        apply stop
        unfold enough at size
        unfold enough scalar
        cases h : w.pass <;> rw [h] at size <;> dsimp only at * <;> omega
  exact all n s _ (walkRun w n s range) range

-- Relate the two captured Rust guards to the predicates used in scan.
private theorem zeroBits (a b : Nat) :
    Nat.lor a b = 0 ↔ a = 0 ∧ b = 0 := by
  open Anneal.NatBitwise in
  constructor
  · intro h
    have bit (i : Nat) : a.testBit i = Nat.testBit 0 i ∧ b.testBit i = Nat.testBit 0 i := by
      have e := congrArg (fun x : Nat => x.testBit i) h
      rw [testBit_lor, zero_testBit] at e
      rw [zero_testBit]
      exact bool_or_eq_false e
    exact ⟨eq_of_testBit_eq (fun i => (bit i).1), eq_of_testBit_eq (fun i => (bit i).2)⟩
  · intro h
    rw [h.1,h.2]
    rfl

private noncomputable def zero (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩ == Int.ofNat 0

private theorem checkZero (x : Word) : zero x = true ↔ x.toNat = 0 := by
  unfold zero
  change (Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat == Int.ofNat 0) = true ↔ _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]
  exact ⟨fun h => Int.ofNat.inj (of_decide_eq_true h),
    fun h => decide_eq_true (congrArg Int.ofNat h)⟩

private theorem boolEq (a b : Bool) : (a = true ↔ b = true) → a = b := by
  cases a <;> cases b <;> decide

private theorem runPair (p a b c e : Word) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [word p, word a, word b, word c, word e] 0 Captured.body_0.locals))
      (.bool (Spec.pair p a b c e)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u,v p,v a,v b,v c,v e] ++ slots)
  let x := Anneal.BitVec.or p a
  let y := Anneal.BitVec.or x b
  let z := Anneal.BitVec.or y c
  let r := Anneal.BitVec.or z e
  have eq : zero r = Spec.pair p a b c e := by
    apply boolEq
    unfold Spec.pair
    rw [checkZero, decide_eq_true_eq]
    change Nat.lor (Nat.lor (Nat.lor (Nat.lor p.toNat a.toNat) b.toNat) c.toNat) e.toNat = 0 ↔ _
    rw [zeroBits,zeroBits,zeroBits,zeroBits]
    exact ⟨fun h => ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩,
      fun h => ⟨⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2.1⟩,h.2.2.2.2⟩⟩
  rw [← eq]
  let done := fun i s => mkState 0 i [.immediate (some (.bool (zero r))),v p,v a,v b,v c,v e,
    s,d,d,d,d,d,d,d,d]
  refine .next (next := state 1 [u,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,u,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 4 [u,u,u,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 5 [u,u,u,u,u,d,d,d,d]) rfl ?_
  refine .next (next := state 6 [u,u,u,u,v p,d,d,d,d]) (step_u64Use p rfl rfl) ?_
  refine .next (next := state 7 [u,u,u,u,v p,u,d,d,d]) rfl ?_
  refine .next (next := state 8 [u,u,u,u,v p,v a,d,d,d]) (step_u64Use a rfl rfl) ?_
  refine .next (next := state 9 [u,u,u,v x,u,u,d,d,d]) (step_u64Or p a rfl rfl) ?_
  refine .next (next := state 10 [u,u,u,v x,u,d,d,d,d]) rfl ?_
  refine .next (next := state 11 [u,u,u,v x,d,d,d,d,d]) rfl ?_
  refine .next (next := state 12 [u,u,u,v x,d,d,u,d,d]) rfl ?_
  refine .next (next := state 13 [u,u,u,v x,d,d,v b,d,d]) (step_u64Use b rfl rfl) ?_
  refine .next (next := state 14 [u,u,v y,u,d,d,u,d,d]) (step_u64Or x b rfl rfl) ?_
  refine .next (next := state 15 [u,u,v y,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 16 [u,u,v y,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 17 [u,u,v y,d,d,d,d,u,d]) rfl ?_
  refine .next (next := state 18 [u,u,v y,d,d,d,d,v c,d]) (step_u64Use c rfl rfl) ?_
  refine .next (next := state 19 [u,v z,u,d,d,d,d,u,d]) (step_u64Or y c rfl rfl) ?_
  refine .next (next := state 20 [u,v z,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 21 [u,v z,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 22 [u,v z,d,d,d,d,d,d,u]) rfl ?_
  refine .next (next := state 23 [u,v z,d,d,d,d,d,d,v e]) (step_u64Use e rfl rfl) ?_
  refine .next (next := state 24 [v r,u,d,d,d,d,d,d,u]) (step_u64Or z e rfl rfl) ?_
  refine .next (next := state 25 [v r,u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 26 [v r,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := done 27 u) rfl ?_
  exact .next (next := done 28 d) rfl (.ret rfl)

private theorem runInsert (i o : Word) :
    Executes Captured.body_1
      (mkState 0 0 (initLocalsLoop Captured.body_1
        [word i, word o] 0 Captured.body_1.locals))
      (.bool (Spec.insert i o)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun j slots => mkState 0 j ([u,v i,v o] ++ slots)
  let r := Anneal.BitVec.or i o
  have eq : zero r = Spec.insert i o := by
    apply boolEq
    unfold Spec.insert
    rw [checkZero, decide_eq_true_eq]
    exact zeroBits _ _
  rw [← eq]
  let done := fun j s => mkState 0 j [.immediate (some (.bool (zero r))),v i,v o,s,d,d]
  refine .next (next := state 1 [u,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d]) rfl ?_
  refine .next (next := state 3 [u,v i,d]) (step_u64Use i rfl rfl) ?_
  refine .next (next := state 4 [u,v i,u]) rfl ?_
  refine .next (next := state 5 [u,v i,v o]) (step_u64Use o rfl rfl) ?_
  refine .next (next := state 6 [v r,u,u]) (step_u64Or i o rfl rfl) ?_
  refine .next (next := state 7 [v r,u,d]) rfl ?_
  refine .next (next := state 8 [v r,d,d]) rfl ?_
  refine .next (next := done 9 u) rfl ?_
  exact .next (next := done 10 d) rfl (.ret rfl)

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
        change checkArgsMatch vs [.int .i64 false, .int .i64 false] = true at valid
        let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
        let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
        subst h1; subst h2
        let ⟨i, hi⟩ := as_word hx
        let ⟨o, ho⟩ := as_word hy
        subst hi; subst ho
        rw [checkArgsMatch_nil_iff.mp ty]
        exact executes_safe (runInsert i o)
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i64 false, .int .i64 false, .int .i64 false,
        .int .i64 false, .int .i64 false] = true at valid
      let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
      let ⟨z, zs, h3, hz, tz⟩ := checkArgsMatch_cons_iff.mp ty
      let ⟨m, ms, h4, hm, tm⟩ := checkArgsMatch_cons_iff.mp tz
      let ⟨n, ns, h5, hn, tn⟩ := checkArgsMatch_cons_iff.mp tm
      subst h1; subst h2; subst h3; subst h4; subst h5
      let ⟨p, hp⟩ := as_word hx
      let ⟨a, ha⟩ := as_word hy
      let ⟨b, hb⟩ := as_word hz
      let ⟨c, hc⟩ := as_word hm
      let ⟨e, he⟩ := as_word hn
      subst hp; subst ha; subst hb; subst hc; subst he
      rw [checkArgsMatch_nil_iff.mp tn]
      exact executes_safe (runPair p a b c e)
  · refine ⟨runs, ?_, ?_⟩
    · intro p a b c e
      refine behavior_of_returns rfl rfl ?_ (executes_returns (runPair p a b c e))
      change checkArgsMatch [word p, word a, word b, word c, word e]
        [.int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false] = true
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend p, ?_⟩
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend a, ?_⟩
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend b, ?_⟩
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend c, ?_⟩
      exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend e, rfl⟩
    · intro i o
      refine behavior_of_returns rfl rfl ?_ (executes_returns (runInsert i o))
      change checkArgsMatch [word i, word o] [.int .i64 false, .int .i64 false] = true
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend i, ?_⟩
      exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend o, rfl⟩

end Proof
