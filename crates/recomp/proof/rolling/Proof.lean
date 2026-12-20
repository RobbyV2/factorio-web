prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.BitVec

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Spec

private def rotate (x : Word) (k : Nat) :=
  Anneal.BitVec.or (Anneal.BitVec.shl x k) (Anneal.BitVec.ushr x (64-k))

private abbrev mix (a b : Word) := Anneal.BitVec.xor a b

private def push (h x : Word) := mix (rotate h 5) x

private def roll (h a b : Word) := mix (mix (rotate h 5) (rotate a 32)) b

private theorem lane (x : Word) (k i : Nat) (hk : k ≤ 64) (hi : i < 64) :
    (rotate x k).toNat.testBit i = x.toNat.testBit ((i+(64-k))%64) := by
  unfold rotate
  rw [Anneal.BitVec.testBit_or, Anneal.BitVec.testBit_shl, Anneal.BitVec.testBit_ushr,
      decide_eq_true hi, Bool.true_and]
  cases Nat.lt_or_ge i k with
  | inl lt =>
    have inRange := Nat.lt_of_lt_of_eq (Nat.add_lt_add_right lt (64-k)) (Nat.add_sub_of_le hk)
    rw [decide_eq_false (Nat.not_le_of_gt lt), Bool.false_and, Bool.false_or, Nat.mod_eq_of_lt inRange]
  | inr ge =>
    have wrap : i+(64-k) = i-k+64 := by
      rw [← Nat.sub_add_cancel ge, Nat.add_assoc, Nat.add_sub_of_le hk, Nat.add_sub_cancel]
    have far := Nat.le_trans (Nat.le_add_left 64 (i-k)) (Nat.le_of_eq wrap.symm)
    rw [decide_eq_true ge, Bool.true_and,
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) far)),
        Bool.or_false, wrap, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]

private theorem distribute (a b : Word) :
    rotate (mix a b) 5 = mix (rotate a 5) (rotate b 5) := by
  apply Anneal.BitVec.eq_of_testBit_eq
  intro i hi
  unfold mix
  rw [lane _ _ _ (by decide) hi, Anneal.BitVec.testBit_xor, Anneal.BitVec.testBit_xor,
      lane _ _ _ (by decide) hi, lane _ _ _ (by decide) hi]

private def age (x : Word) (n : Nat) :=
  Nat.rec (motive := fun _ => Word) x (fun _ y => rotate y 5) n

private theorem reduce (a b : Nat) : (a%64 + b)%64 = (a+b)%64 := by
  rw [← Nat.add_mul_mod_self_left (a%64+b) 64 (a/64), Nat.add_assoc, Nat.add_comm b,
      ← Nat.add_assoc, Nat.mod_add_div]

private theorem aged (x : Word) (n i : Nat) (hi : i < 64) :
    (age x n).toNat.testBit i = x.toNat.testBit ((i+59*n)%64) := by
  induction n generalizing i with
  | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hi]; rfl
  | succ n ih =>
    change (rotate (age x n) 5).toNat.testBit i = _
    rw [lane _ _ _ (by decide) hi, ih _ (Nat.mod_lt _ (by decide)), reduce, Nat.mul_succ,
        Nat.add_comm (59*n), Nat.add_assoc]

private theorem outgoing (x : Word) : age x 32 = rotate x 32 := by
  apply Anneal.BitVec.eq_of_testBit_eq
  intro i hi
  rw [aged x 32 i hi, lane x 32 i (by decide) hi]
  change x.toNat.testBit ((i+(32+64*29))%64) = _
  rw [← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem oldest (e : Nat → Word) (s n : Nat) :
    scan push e s (n+1) = mix (age (e s) n) (scan push e (s+1) n) := by
  induction n with
  | zero =>
    have zero : rotate (0 : Word) 5 = 0 := by
      apply Anneal.BitVec.eq_of_testBit_eq
      intro i hi
      rw [lane _ _ _ (by decide) hi]
      change Nat.testBit 0 _ = Nat.testBit 0 _
      rw [zero_testBit, zero_testBit]
    change mix (rotate 0 5) (e (s+0)) = mix (e s) 0
    rw [zero, Nat.add_zero]
    exact Anneal.BitVec.xor_comm _ _
  | succ n ih =>
    change mix (rotate (scan push e s (n+1)) 5) (e (s+(n+1))) =
      mix (rotate (age (e s) n) 5) (mix (rotate (scan push e (s+1) n) 5) (e (s+1+n)))
    rw [ih, distribute, Nat.add_assoc s 1 n, Nat.add_comm 1 n]
    exact Anneal.BitVec.xor_assoc _ _ _

private theorem shiftWindow (e : Nat → Word) (s : Nat) :
    roll (scan push e s 32) (e s) (e (s+32)) = scan push e (s+1) 32 := by
  change mix (mix (rotate (scan push e s (31+1)) 5) (rotate (e s) 32)) (e (s+32)) =
    mix (rotate (scan push e (s+1) 31) 5) (e (s+1+31))
  rw [oldest, distribute, ← outgoing]
  change mix (mix (mix (age (e s) 32) _) (age (e s) 32)) _ = _
  unfold mix
  rw [Anneal.BitVec.xor_comm (age (e s) 32), Anneal.BitVec.xor_assoc _ (age (e s) 32) (age (e s) 32),
      Anneal.BitVec.xor_self, Anneal.BitVec.xor_zero]

private theorem correct : fifo roll := by
  refine ⟨push, ?_, ?_⟩
  · intro h event i hi
    unfold push mix
    rw [Anneal.BitVec.testBit_xor, lane h 5 i (by decide) hi]
  · intro events n
    induction n with
    | zero => rfl
    | succ n ih =>
      change roll (slide _ _ _ n) _ _ = _
      rw [ih]
      exact shiftWindow events n

private theorem stepMix {body : Body} {s next : State} (x y : Word)
    (rhs : EvalAssignVal body s
      (.scalar ⟨.i64, false,
        truncateBits .i64 (bvXor (truncateBits .i64 (bvZeroExtend 128 x))
          (truncateBits .i64 (bvZeroExtend 128 y)))⟩))
    (out : EvalAssignWith body s (word (mix x y)) next) :
    evalStep (bodyProg body) 0 s = .step next := by
  refine step_eq_evalAssignWith (w := mix x y) rhs ?_ out
  unfold bvXor
  rw [truncateBits_i64_bvZeroExtend x, truncateBits_i64_bvZeroExtend y,
      bvZeroExtend_128_toNat x, bvZeroExtend_128_toNat y]
  exact congrArg (fun b => Val.scalar ⟨.i64, false, b⟩)
    (truncateBits_i64_ofNat_lt (xor_lt_two_pow x.isLt y.isLt))

private theorem run (h a b : Word) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [word h, word a, word b] 0 Captured.body_0.locals))
      (word (roll h a b)) := by
  let v := fun y => LocalSlot.immediate (some (word y))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v h, v a, v b] ++ slots)
  let done := fun i slots => mkState 0 i ([v (roll h a b), v h, v a, v b] ++ slots)
  let hl := Anneal.BitVec.shl h 5
  let hr := Anneal.BitVec.ushr h 59
  let al := Anneal.BitVec.shl a 32
  let ar := Anneal.BitVec.ushr a 32
  let x := rotate h 5
  let y := rotate a 32
  let z := mix x y
  refine .next (next := state 1 [u,d,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,u,u,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 4 [u,u,u,u,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 5 [u,u,u,v h,d,d,d,d,d,d,d,d]) (step_u64Use h rfl rfl) ?_
  refine .next (next := state 6 [u,u,v hl,u,d,d,d,d,d,d,d,d]) (step_u64Shl h 5 rfl rfl) ?_
  refine .next (next := state 7 [u,u,v hl,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 8 [u,u,v hl,d,u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 9 [u,u,v hl,d,u,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 10 [u,u,v hl,d,u,v h,d,d,d,d,d,d]) (step_u64Use h rfl rfl) ?_
  refine .next (next := state 11 [u,u,v hl,d,v hr,u,d,d,d,d,d,d]) (step_u64Shr h 59 rfl rfl) ?_
  refine .next (next := state 12 [u,u,v hl,d,v hr,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 13 [u,v x,u,d,u,d,d,d,d,d,d,d]) (step_u64Or hl hr rfl rfl) ?_
  refine .next (next := state 14 [u,v x,u,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 15 [u,v x,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 16 [u,v x,d,d,d,d,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 17 [u,v x,d,d,d,d,u,u,d,d,d,d]) rfl ?_
  refine .next (next := state 18 [u,v x,d,d,d,d,u,u,u,d,d,d]) rfl ?_
  refine .next (next := state 19 [u,v x,d,d,d,d,u,u,v a,d,d,d]) (step_u64Use a rfl rfl) ?_
  refine .next (next := state 20 [u,v x,d,d,d,d,u,v al,u,d,d,d]) (step_u64Shl a 32 rfl rfl) ?_
  refine .next (next := state 21 [u,v x,d,d,d,d,u,v al,d,d,d,d]) rfl ?_
  refine .next (next := state 22 [u,v x,d,d,d,d,u,v al,d,u,d,d]) rfl ?_
  refine .next (next := state 23 [u,v x,d,d,d,d,u,v al,d,u,u,d]) rfl ?_
  refine .next (next := state 24 [u,v x,d,d,d,d,u,v al,d,u,v a,d]) (step_u64Use a rfl rfl) ?_
  refine .next (next := state 25 [u,v x,d,d,d,d,u,v al,d,v ar,u,d]) (step_u64Shr a 32 rfl rfl) ?_
  refine .next (next := state 26 [u,v x,d,d,d,d,u,v al,d,v ar,d,d]) rfl ?_
  refine .next (next := state 27 [u,v x,d,d,d,d,v y,u,d,u,d,d]) (step_u64Or al ar rfl rfl) ?_
  refine .next (next := state 28 [u,v x,d,d,d,d,v y,u,d,d,d,d]) rfl ?_
  refine .next (next := state 29 [u,v x,d,d,d,d,v y,d,d,d,d,d]) rfl ?_
  refine .next (next := state 30 [v z,u,d,d,d,d,u,d,d,d,d,d]) (stepMix x y rfl rfl) ?_
  refine .next (next := state 31 [v z,u,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 32 [v z,d,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 33 [v z,d,d,d,d,d,d,d,d,d,d,u]) rfl ?_
  refine .next (next := state 34 [v z,d,d,d,d,d,d,d,d,d,d,v b]) (step_u64Use b rfl rfl) ?_
  refine .next (next := done 35 [u,d,d,d,d,d,d,d,d,d,d,u]) (stepMix z b rfl rfl) ?_
  refine .next (next := done 36 [u,d,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  exact .next (next := done 37 [d,d,d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, roll, correct, ?_⟩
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
      let ⟨e, h4⟩ := as_word hx
      let ⟨s, h5⟩ := as_word hy
      let ⟨p, h6⟩ := as_word hz
      subst h4; subst h5; subst h6
      rw [checkArgsMatch_nil_iff.mp tz]
      exact executes_safe (run e s p)
  · intro e s p
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run e s p))
    change checkArgsMatch [word e, word s, word p] [.int .i64 false, .int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend e, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend s, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend p, rfl⟩

end Proof
