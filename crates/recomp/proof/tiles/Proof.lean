prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.InitLemmas
import Anneal.BitVec

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Spec

private noncomputable def unsigned (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩

private theorem decode (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

private def lane (x : Word) : Word := Anneal.BitVec.and x 31
private noncomputable def test (x r : Word) :=
  decide (unsigned x < unsigned r) && decide (unsigned (lane x) < unsigned 31)

private theorem guard (x r : Nat) :
    Spec.step x r = true ↔ x+1 ≤ r ∧ x % 32 < 31 := by
  unfold Spec.step
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

private theorem laneNext {x : Nat} (ok : x % 32 < 31) : (x+1) % 32 = x % 32 + 1 := by
  exact (nat_mod_add_mod x 1 32).symm.trans (Nat.mod_eq_of_lt (Nat.succ_lt_succ ok))

private theorem tagNext {x : Nat} (ok : x % 32 < 31) : (x+1)/32 = x/32 := by
  have eq : x+1 = x%32 + 1 + 32*(x/32) := by
    rw [Nat.add_right_comm, Nat.mod_add_div]
  rw [eq, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (Nat.succ_lt_succ ok), Nat.zero_add]

private theorem inside {x : Nat} (same : (x+1)/32 = x/32) : x % 32 < 31 := by
  have eq : (x+1)%32 = x%32 + 1 := by
    apply Nat.add_right_cancel (m := 32*(x/32))
    rw [Nat.add_right_comm (x%32) 1, Nat.mod_add_div x 32, ← same, Nat.mod_add_div]
  have below := Nat.mod_lt (x+1) (by decide : 0 < 32)
  rw [eq] at below
  exact Nat.lt_of_succ_lt_succ below

private theorem stride {x : Nat} (w : Input) (ok : x%32 < 31) :
    addr w (x+1) = addr w x + 96 := by
  unfold addr
  rw [laneNext ok, Nat.mul_succ, ← Nat.add_assoc]

private theorem inPage (w : Input) (x : Nat) : addr w x + 2 ≤ w.page + 3104 := by
  have le (n : Nat) : n % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have upper : addr w x + 2 ≤ w.page + 32 + 3*31 + 96*31 + 2 :=
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (le w.y)) _)
      (Nat.mul_le_mul_left 96 (le x))) _
  exact Nat.le_trans upper (Nat.add_le_add_left (by decide : 32 + 3*31 + 96*31 + 2 ≤ 3104) w.page)

private theorem clear {t : Sample} (zero : overlap t = 0) :
    t.lo = 0 ∧ t.hi = 0 := by
  open Anneal.NatBitwise in
  have bits (i : Nat) : t.lo.testBit i = Nat.testBit 0 i ∧ t.hi.testBit i = Nat.testBit 0 i := by
    have eq := congrArg (fun k : Nat => k.testBit i) zero
    change (Nat.lor t.lo t.hi).testBit i = Nat.testBit 0 i at eq
    rw [testBit_lor, zero_testBit] at eq
    rw [zero_testBit]
    exact bool_or_eq_false eq
  exact ⟨Anneal.NatBitwise.eq_of_testBit_eq (fun i => (bits i).1),
    Anneal.NatBitwise.eq_of_testBit_eq (fun i => (bits i).2)⟩

private theorem inTable (id : Spec.Id) : id.val * 32 + 32 ≤ 2097152 := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right 32 id.isLt

private theorem last (w : Input) (s : Spec.State) (zero : overlap s.current = 0) :
    publish w (s.x+1) (addr w (s.x+1)) s.current (readTile w (s.x+1) (addr w (s.x+1))) =
      scalar w s := by
  let ⟨lo,hi⟩ := clear zero
  unfold publish scalar
  rw [zero,lo,hi]

private theorem loop (w : Input) (fuel : Nat) :
    ∀ s : Spec.State, 31 ≤ s.x % 32 + fuel → s.ptr = addr w s.x →
      overlap s.current = 0 → Spec.step s.x w.right = true →
      ∃ out, batch w fuel s.x s.ptr s.current = some out ∧ Walk w s out := by
  induction fuel with
  | zero =>
    intro s room _ _ go
    exact (Nat.not_le_of_gt ((guard _ _).mp go).2 room).elim
  | succ n ih =>
    intro s room atPtr zero go
    let ⟨row,col⟩ := (guard _ _).mp go
    have ptr : s.ptr+96 = addr w (s.x+1) := by rw [atPtr, stride w col]
    have move := Walk.move (w := w) s
    let t := scalar w s
    have carry (out : Spec.State) (tail : Walk w t out) : Walk w s out :=
      move out zero row (tagNext col) (inPage w (s.x+1)) (inTable _) tail
    have full : 31 ≤ t.x%32 + n := by
      change 31 ≤ (s.x+1)%32 + n
      rw [laneNext col,Nat.add_right_comm]
      exact room
    change ∃ out, (if decide (overlap (readTile w (s.x+1) (s.ptr+96)) = 0)
        && Spec.step (s.x+1) w.right then
      batch w n (s.x+1) (s.ptr+96) (readTile w (s.x+1) (s.ptr+96))
      else some (publish w (s.x+1) (s.ptr+96) s.current
        (readTile w (s.x+1) (s.ptr+96)))) = some out ∧ Walk w s out
    rw [ptr,last w s zero]
    change ∃ out, (if decide (overlap t.current = 0) && Spec.step t.x w.right then
      batch w n t.x t.ptr t.current else some t) = some out ∧ Walk w s out
    cases Decidable.em ((decide (overlap t.current = 0) && Spec.step t.x w.right) = true) with
    | inl more =>
      rw [ite_eq_left more]
      rw [Bool.and_eq_true,decide_eq_true_eq] at more
      let ⟨out,run,tail⟩ := ih t full rfl more.1 more.2
      exact ⟨out,run,carry out tail⟩
    | inr halt =>
      refine ⟨t,ite_eq_right halt,carry t (.stop t ?_)⟩
      intro clean right same
      exact halt ((bool_and_iff _ _).mpr ⟨decide_eq_true clean,(guard _ _).mpr ⟨right,inside same⟩⟩)

private theorem runs : runLaw := by
  intro w s
  exact loop w 31 s (Nat.le_add_left _ _)

private theorem agree (x r : Word) : test x r = Spec.step x.toNat r.toNat := by
  have lo : (lane x).toNat = x.toNat % 32 :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod x.toNat 5
  have same (a b : Bool) : (a = true ↔ b = true) → a = b := by cases a <;> cases b <;> decide
  apply same
  unfold test Spec.step
  rw [Bool.and_eq_true, Bool.and_eq_true, decode, decode, decode, decode, lo,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      int_ofNat_lt_iff, int_ofNat_lt_iff]
  rfl

private theorem run (x r : Word) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [word x, word r] 0 Captured.body_0.locals))
      (.bool (test x r)) := by
  let v := fun n => LocalSlot.immediate (some (word n))
  let b := fun n => LocalSlot.immediate (some (.bool n))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun block i slots => mkState block i ([u, v x, v r] ++ slots)
  let done := fun block i result slots => mkState block i ([b result, v x, v r] ++ slots)
  let lo := decide (unsigned x < unsigned r)
  let hi := decide (unsigned (lane x) < unsigned 31)
  refine .next (next := state 0 1 [u,d,d,d,d]) rfl ?_
  refine .next (next := state 0 2 [u,u,d,d,d]) rfl ?_
  refine .next (next := state 0 3 [u,v x,d,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 0 4 [u,v x,u,d,d]) rfl ?_
  refine .next (next := state 0 5 [u,v x,v r,d,d]) (step_u64Use r rfl rfl) ?_
  refine .next (next := state 0 6 [b lo,u,u,d,d]) rfl ?_
  change Executes _ _ (.bool (lo && hi))
  cases lo with
  | false =>
    refine .next (next := state 2 0 [u,u,u,d,d]) rfl ?_
    refine .next (next := state 2 1 [u,u,d,d,d]) rfl ?_
    refine .next (next := state 2 2 [u,d,d,d,d]) rfl ?_
    refine .next (next := done 2 3 false [u,d,d,d,d]) rfl ?_
    refine .next (next := done 3 0 false [u,d,d,d,d]) rfl ?_
    exact .next (next := done 3 1 false [d,d,d,d,d]) rfl (.ret rfl)
  | true =>
    refine .next (next := state 1 0 [u,u,u,d,d]) rfl ?_
    refine .next (next := state 1 1 [u,u,d,d,d]) rfl ?_
    refine .next (next := state 1 2 [u,d,d,d,d]) rfl ?_
    refine .next (next := state 1 3 [u,d,d,u,d]) rfl ?_
    refine .next (next := state 1 4 [u,d,d,u,u]) rfl ?_
    refine .next (next := state 1 5 [u,d,d,u,v x]) (step_u64Use x rfl rfl) ?_
    refine .next (next := state 1 6 [u,d,d,v (lane x),u]) (step_u64And x 31 rfl rfl) ?_
    refine .next (next := state 1 7 [u,d,d,v (lane x),d]) rfl ?_
    refine .next (next := done 1 8 hi [u,d,d,u,d]) rfl ?_
    refine .next (next := done 1 9 hi [u,d,d,d,d]) rfl ?_
    refine .next (next := done 3 0 hi [u,d,d,d,d]) rfl ?_
    exact .next (next := done 3 1 hi [d,d,d,d,d]) rfl (.ret rfl)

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
      let ⟨a, h3⟩ := as_word hx
      let ⟨r, h4⟩ := as_word hy
      subst h3; subst h4
      rw [checkArgsMatch_nil_iff.mp ty]
      exact executes_safe (run a r)
  · refine ⟨runs,?_⟩
    intro x r
    rw [← agree x r]
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run x r))
    change checkArgsMatch [word x, word r] [.int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend r, rfl⟩

end Proof
