prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Anneal.InitLemmas Spec

private def next (x : BitVec 64) : BitVec 64 :=
  .ofFin ⟨Nat.shiftRight x.toNat 1, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt⟩

private def both (x y : BitVec 64) : BitVec 64 :=
  .ofFin ⟨Nat.land x.toNat y.toNat, land_lt_two_pow x.isLt y.isLt⟩

private def mask := BitVec.ofNat 64 0x2aa95555

private def starts (x y : BitVec 64) := both (both (both (both x (next x)) y) (next y)) mask

private theorem ordinals : CheckRange 64 (fun i =>
    mask.toNat.testBit i = eligible i ∧ (eligible i && eligible (i+1)) = false ∧
    (eligible i = true → i+1 < 31 ∧ i*8+16 ≤ 248)) := by
  repeat (first | exact True.intro | refine And.intro ⟨rfl, rfl, by decide⟩ ?_)

private theorem bit (x y : BitVec 64) (i : Nat) (hi : i < 64) :
    (starts x y).toNat.testBit i = (x.toNat.testBit i && x.toNat.testBit (i+1) && y.toNat.testBit i && y.toNat.testBit (i+1) && eligible i) := by
  change (Nat.land (Nat.land (Nat.land (Nat.land x.toNat (Nat.shiftRight x.toNat 1)) y.toNat) (Nat.shiftRight y.toNat 1)) mask.toNat).testBit i = _
  rw [testBit_land, testBit_land, testBit_land, testBit_land, testBit_shiftRight, testBit_shiftRight, (checkRange_sound 64 _ ordinals i hi).1]

private theorem covered (x y : BitVec 64) : covers x y (starts x y) := by
  intro i hi
  refine ⟨bit x y i hi, ?_⟩
  rw [bit x y i hi]
  cases i with
  | zero =>
    cases x.toNat.testBit 0 <;> cases x.toNat.testBit (0+1) <;> cases y.toNat.testBit 0 <;> cases y.toNat.testBit (0+1) <;> exact ⟨rfl, rfl⟩
  | succ j =>
    have hj := Nat.lt_of_succ_lt hi
    have h := (checkRange_sound 64 _ ordinals j hj).2.1
    rw [second, bit x y j hj]
    cases h1 : eligible j <;> cases h2 : eligible (j+1) <;>
      simp [h1, h2] at h <;> cases x.toNat.testBit (j+1) <;>
      cases x.toNat.testBit j <;> cases x.toNat.testBit (j+2) <;>
      cases y.toNat.testBit j <;> cases y.toNat.testBit (j+1) <;> cases y.toNat.testBit (j+2) <;> exact ⟨rfl, rfl⟩

private theorem bounded (x y : BitVec 64) : layout (starts x y) := by
  constructor
  · intro i hi selected
    rw [bit x y i hi, Bool.and_eq_true] at selected
    exact (checkRange_sound 64 _ ordinals i hi).2.2 selected.2
  · intro i j before hj a b
    have gap : i+2 ≤ j := by
      cases Nat.eq_or_lt_of_le before with
      | inr lt => exact lt
      | inl eq =>
        have no := (covered x y j hj).2.1
        rw [b, ← eq, second, a] at no
        cases no
    rw [show i*8+16 = (i+2)*8 from (Nat.add_mul i 2 8).symm]
    exact Nat.mul_le_mul_right _ gap

private theorem unpack (src : Bank) (valid : fits src) (i : Nat) (hi : i+1 < 31) :
    Nat.mod (pack src i) (Nat.pow 2 64) = src i ∧
    Nat.div (pack src i) (Nat.pow 2 64) = src (i+1) := by
  let m := Nat.pow 2 64
  have low := valid i (Nat.lt_of_succ_lt hi)
  have high := valid (i+1) hi
  have size : src i + m * src (i+1) < Nat.pow 2 128 := by
    have upper : m * (src (i+1) + 1) ≤ m*m := Nat.mul_le_mul_left m high
    rw [Nat.mul_succ] at upper
    rw [Nat.add_comm, show Nat.pow 2 128 = m*m from nat_pow_add 2 64 64]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left low _) upper
  unfold pack
  rw [nat_mod_eq_of_lt size, nat_add_mul_mod_self_left, nat_mod_eq_of_lt low,
      nat_add_mul_div_left _ _ (by decide), nat_div_eq_of_lt low, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem transfer (x y : BitVec 64) (src dst : Bank) (valid : fits src) (i : Nat) (hi : i < 64) :
    mixed x (starts x y) src dst i = (if x.toNat.testBit i then src i else dst i) := by
  have needed := (covered x y i hi).2.2
  unfold mixed
  cases lo : (starts x y).toNat.testBit i with
  | true =>
    rw [lo] at needed
    rw [← needed]
    exact (unpack src valid i ((bounded x y).1 i hi lo).1).1
  | false =>
    cases high : second (starts x y) i with
    | false => rfl
    | true =>
      rw [lo, high] at needed
      rw [← needed]
      cases i with
      | zero => cases high
      | succ j =>
        exact (unpack src valid j ((bounded x y).1 j (Nat.lt_of_succ_lt hi) high).1).2

private theorem transfers (x y : BitVec 64) : equivalent x (starts x y) := by
  intro ctx locals hc hl i hi
  exact ⟨transfer x y ctx locals hc i hi, transfer x y locals ctx hl i hi⟩

private theorem run (x y : BitVec 64) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [word x, word y] 0 Captured.body_0.locals))
      (word (starts x y)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v x, v y] ++ slots)
  let adjacent := both x (next x)
  let chosen := both adjacent y
  let allowed := both chosen (next y)
  refine .next (next := state 1 [u,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,u,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 4 [u,u,u,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 5 [u,u,u,v x,d,d,d,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 6 [u,u,u,v x,u,d,d,d,d]) rfl ?_
  refine .next (next := state 7 [u,u,u,v x,u,u,d,d,d]) rfl ?_
  refine .next (next := state 8 [u,u,u,v x,u,v x,d,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 9 [u,u,u,v x,v (next x),u,d,d,d]) (step_u64Shr x 1 rfl rfl) ?_
  refine .next (next := state 10 [u,u,u,v x,v (next x),d,d,d,d]) rfl ?_
  refine .next (next := state 11 [u,u,v adjacent,u,u,d,d,d,d]) (step_u64And x (next x) rfl rfl) ?_
  refine .next (next := state 12 [u,u,v adjacent,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 13 [u,u,v adjacent,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 14 [u,u,v adjacent,d,d,d,u,d,d]) rfl ?_
  refine .next (next := state 15 [u,u,v adjacent,d,d,d,v y,d,d]) (step_u64Use y rfl rfl) ?_
  refine .next (next := state 16 [u,v chosen,u,d,d,d,u,d,d]) (step_u64And adjacent y rfl rfl) ?_
  refine .next (next := state 17 [u,v chosen,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 18 [u,v chosen,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 19 [u,v chosen,d,d,d,d,d,u,d]) rfl ?_
  refine .next (next := state 20 [u,v chosen,d,d,d,d,d,u,u]) rfl ?_
  refine .next (next := state 21 [u,v chosen,d,d,d,d,d,u,v y]) (step_u64Use y rfl rfl) ?_
  refine .next (next := state 22 [u,v chosen,d,d,d,d,d,v (next y),u]) (step_u64Shr y 1 rfl rfl) ?_
  refine .next (next := state 23 [u,v chosen,d,d,d,d,d,v (next y),d]) rfl ?_
  refine .next (next := state 24 [v allowed,u,d,d,d,d,d,u,d]) (step_u64And chosen (next y) rfl rfl) ?_
  refine .next (next := state 25 [v allowed,u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 26 [v allowed,d,d,d,d,d,d,d,d]) rfl ?_
  let done := fun i slot => mkState 0 i [v (starts x y), v x, v y, slot,d,d,d,d,d,d,d,d]
  refine .next (next := done 27 u) (step_u64And allowed mask rfl rfl) ?_
  exact .next (next := done 28 d) rfl (.ret rfl)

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
      let ⟨a, xs, h1, ha, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨b, ys, h2, hb, ty⟩ := checkArgsMatch_cons_iff.mp tx
      subst h1; subst h2
      let ⟨x, hx⟩ := as_word ha
      let ⟨y, hy⟩ := as_word hb
      rw [hx, hy, checkArgsMatch_nil_iff.mp ty]
      exact executes_safe (run x y)
  · intro x y
    refine ⟨starts x y, covered x y, bounded x y, transfers x y,
      behavior_of_returns rfl rfl ?_ (executes_returns (run x y))⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x,
      checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend y, rfl⟩⟩

end Proof
