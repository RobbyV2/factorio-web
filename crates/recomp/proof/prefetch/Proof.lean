prelude
import Expected
import Anneal.BitVec
import Init.Omega
import Anneal.MirWp.Execution
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Spec

private def page (e : Word) : Word :=
  .ofFin ⟨Nat.shiftRight e.toNat 16, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) e.isLt⟩

private noncomputable def unsigned (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩

private noncomputable def readable (e s p : Word) :=
  decide (unsigned s < unsigned e) && decide (unsigned (page e) < unsigned p)

private theorem decode (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

private theorem guarded (e s p : Word) :
    valid e.toNat s.toNat p.toNat (readable e s p) := by
  have exactRange : readable e s p = true ↔ s.toNat < e.toNat ∧ e.toNat < p.toNat * 65536 := by
    unfold readable
    rw [Bool.and_eq_true, decode, decode, decode, decode, decide_eq_true_eq, decide_eq_true_eq,
        int_ofNat_lt_iff, int_ofNat_lt_iff]
    change (s.toNat < e.toNat ∧ (e.toNat >>> 16) < p.toNat) ↔ _
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
  refine ⟨exactRange, ?_⟩
  intro take base offset current delta last growth address
  have ⟨nowrap, fits⟩ := exactRange.mp take
  have cancel := Nat.sub_add_cancel (Nat.le_of_lt nowrap)
  have upper : address ≤ e.toNat :=
    Nat.le_trans (Nat.add_le_add_left delta _) (Nat.le_of_eq cancel)
  let modulus := Nat.pow 2 64
  let q := Nat.div (base + s.toNat) modulus
  have decompose : base = modulus * q + (e.toNat - s.toNat) := by
    apply Nat.add_right_cancel (m := s.toNat)
    rw [Nat.add_assoc, cancel, ← last]
    exact (Nat.div_add_mod (base + s.toNat) modulus).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [decompose, Nat.add_assoc, nat_mul_add_mod_self_left]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt upper e.isLt)).symm
  · exact Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt nowrap) (Nat.le_add_right _ _)
  · exact Nat.lt_of_le_of_lt upper (Nat.lt_of_lt_of_le fits (Nat.mul_le_mul_right _ growth))

private def low (x : Word) := Anneal.BitVec.and x (BitVec.ofNat 64 7)
private noncomputable def aligned (x : Word) := unsigned (low x) == (0 : Int)

private theorem aligned_iff (x : Word) : aligned x = true ↔ x.toNat % 8 = 0 := by
  have rem : (low x).toNat = x.toNat % 8 := Anneal.NatBitwise.land_two_pow_sub_one_eq_mod x.toNat 3
  unfold aligned
  rw [decode, rem, beq_iff_eq]
  exact ⟨fun h => Int.ofNat.inj h, fun h => congrArg Int.ofNat h⟩

private theorem covered (e s p : Word) :
    atomic aligned e.toNat s.toNat p.toNat (readable e s p) := by
  intro take base ok last offset width current size multiple fits grow address
  have ⟨nowrap, bound⟩ := (guarded e s p).1.mp take
  have al := (aligned_iff base).mp ok
  have b := base.isLt
  have h := e.isLt
  have k := s.isLt
  dsimp only [address]
  rcases size with rfl | rfl <;> omega

private theorem runAligned (x : Word) :
    Executes Captured.body_1
      (mkState 0 0 (initLocalsLoop Captured.body_1 [word x] 0 Captured.body_1.locals))
      (.bool (aligned x)) := by
  let v := fun a => LocalSlot.immediate (some (word a))
  let b := LocalSlot.immediate (some (.bool (aligned x)))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  refine .next (next := mkState 0 1 [u,v x,u,d]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,u,u]) rfl ?_
  refine .next (next := mkState 0 3 [u,v x,u,v x]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 4 [u,v x,v (low x),u]) (step_u64And x (BitVec.ofNat 64 7) rfl rfl) ?_
  refine .next (next := mkState 0 5 [u,v x,v (low x),d]) rfl ?_
  refine .next (next := mkState 0 6 [b,v x,u,d]) rfl ?_
  exact .next (next := mkState 0 7 [b,v x,d,d]) rfl (.ret rfl)

private theorem run (e s p : Word) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [word e, word s, word p] 0 Captured.body_0.locals))
      (.bool (readable e s p)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let b := fun x => LocalSlot.immediate (some (.bool x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun block i slots => mkState block i ([u, v e, v s, v p] ++ slots)
  let done := fun block i result slots => mkState block i ([b result, v e, v s, v p] ++ slots)
  let lo := decide (unsigned s < unsigned e)
  let hi := decide (unsigned (page e) < unsigned p)
  refine .next (next := state 0 1 [u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 0 2 [u,u,d,d,d,d]) rfl ?_
  refine .next (next := state 0 3 [u,v s,d,d,d,d]) (step_u64Use s rfl rfl) ?_
  refine .next (next := state 0 4 [u,v s,u,d,d,d]) rfl ?_
  refine .next (next := state 0 5 [u,v s,v e,d,d,d]) (step_u64Use e rfl rfl) ?_
  refine .next (next := state 0 6 [b lo,u,u,d,d,d]) rfl ?_
  change Executes _ _ (.bool (lo && hi))
  cases lo with
  | false =>
    refine .next (next := state 2 0 [u,u,u,d,d,d]) rfl ?_
    refine .next (next := state 2 1 [u,u,d,d,d,d]) rfl ?_
    refine .next (next := state 2 2 [u,d,d,d,d,d]) rfl ?_
    refine .next (next := done 2 3 false [u,d,d,d,d,d]) rfl ?_
    refine .next (next := done 3 0 false [u,d,d,d,d,d]) rfl ?_
    exact .next (next := done 3 1 false [d,d,d,d,d,d]) rfl (.ret rfl)
  | true =>
    refine .next (next := state 1 0 [u,u,u,d,d,d]) rfl ?_
    refine .next (next := state 1 1 [u,u,d,d,d,d]) rfl ?_
    refine .next (next := state 1 2 [u,d,d,d,d,d]) rfl ?_
    refine .next (next := state 1 3 [u,d,d,u,d,d]) rfl ?_
    refine .next (next := state 1 4 [u,d,d,u,u,d]) rfl ?_
    refine .next (next := state 1 5 [u,d,d,u,v e,d]) (step_u64Use e rfl rfl) ?_
    refine .next (next := state 1 6 [u,d,d,v (page e),u,d]) (step_u64Shr e 16 rfl rfl) ?_
    refine .next (next := state 1 7 [u,d,d,v (page e),d,d]) rfl ?_
    refine .next (next := state 1 8 [u,d,d,v (page e),d,u]) rfl ?_
    refine .next (next := state 1 9 [u,d,d,v (page e),d,v p]) (step_u64Use p rfl rfl) ?_
    refine .next (next := done 1 10 hi [u,d,d,u,d,u]) rfl ?_
    refine .next (next := done 1 11 hi [u,d,d,u,d,d]) rfl ?_
    refine .next (next := done 1 12 hi [u,d,d,d,d,d]) rfl ?_
    refine .next (next := done 3 0 hi [u,d,d,d,d,d]) rfl ?_
    exact .next (next := done 3 1 hi [d,d,d,d,d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, aligned, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ n =>
      cases n with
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
        exact executes_safe (runAligned a)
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
  · intro x
    refine ⟨aligned_iff x, behavior_of_returns rfl rfl ?_ (executes_returns (runAligned x))⟩
    change checkArgsMatch [word x] [.int .i64 false] = true
    exact checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_u64_bvZeroExtend x,rfl⟩
  · intro e s p
    refine ⟨readable e s p, guarded e s p, covered e s p,
      behavior_of_returns rfl rfl ?_ (executes_returns (run e s p))⟩
    change checkArgsMatch [word e, word s, word p] [.int .i64 false, .int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend e, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend s, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend p, rfl⟩

end Proof
