prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.BitVec
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Anneal.InitLemmas Spec

private def high (x : Word) := Anneal.BitVec.ushr x ticketBits
private def low (x : Word) := Anneal.BitVec.and x (BitVec.ofNat 64 (capacity - 1))
private def align (x : Word) := Anneal.BitVec.shl (high x) ticketBits

private theorem quotient (x : Word) : (high x).toNat = x.toNat / capacity :=
  Nat.shiftRight_eq_div_pow x.toNat ticketBits

private theorem remainder (x : Word) : (low x).toNat = x.toNat % capacity :=
  land_two_pow_sub_one_eq_mod x.toNat ticketBits

private theorem cleared (x : Word) : (align x).toNat = capacity * (x.toNat / capacity) := by
  unfold align
  rw [Anneal.BitVec.toNat_shl, quotient]
  change ((x.toNat / capacity) <<< (ticketBits : Nat)) % 2^64 = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le x.toNat capacity) x.isLt)

private theorem restored : roundTrip high low align := by
  intro r w c ok
  have off : (low r).toNat < capacity := (Nat.lt_of_le_of_lt (Nat.le_of_eq (remainder r)) (Nat.mod_lt _ (by decide)))
  have narrow := Nat.add_lt_add_left off c
  have fit := Nat.lt_of_lt_of_le narrow ok.2.2
  have cap : 2^w ≤ 2^64 := Nat.pow_le_pow_right (by decide)
    (ok.1.elim (fun eq => eq ▸ (by decide : 32 ≤ 64)) (fun eq => Nat.le_of_eq eq))
  let t := BitVec.ofNat 64 ((c + (low r).toNat) % 2^w)
  have pos : t.toNat = c + (low r).toNat := by
    unfold t
    rw [Nat.mod_eq_of_lt fit]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fit cap)
  have aligned : capacity * (c/capacity) = c := by
    have eq := Nat.div_add_mod c capacity
    rw [ok.2.1,Nat.add_zero] at eq
    exact eq
  have original : (align t).toNat = c := by
    rw [cleared, pos, Nat.add_comm, ← aligned, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt off, Nat.zero_add]
  have selector : (low t).toNat = (low r).toNat := by
    rw [remainder, pos, Nat.add_comm, ← aligned, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt off]
  refine ⟨off, quotient r, ?_, ?_, original, selector, ?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq pos.symm)
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq pos) narrow
  · change capacity * (high r).toNat + (low t).toNat = _
    rw [selector, quotient, remainder, Nat.div_add_mod]

private theorem calls : dispatch high low align := by
  intro probe table label pc width ctx ok
  unfold plain key
  cases Nat.decEq (pc.toNat / 2^32) 0 with
  | isTrue yes =>
    rw [ite_eq_left yes, ite_eq_left yes]
    cases probe pc.toNat with
    | none => rfl
    | some i =>
      change resolve high low align table label (i.val+1) width ctx = _
      have fit : i.val+1 < 2^32 := Nat.succ_lt_succ i.isLt
      unfold resolve
      rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left (Nat.div_eq_of_lt fit), Nat.add_sub_cancel]
      dsimp only
      cases table i.val with
      | direct => rfl
      | grouped r =>
        let ⟨_,_,_,_,base,_,rank⟩ := restored r width ctx ok
        dsimp only
        rw [base,rank]
  | isFalse highWord =>
    rw [ite_eq_right highWord, ite_eq_right highWord]
    cases Decidable.em (pc.toNat / 2^32 = 0xffffffff ∧ pc.toNat % 2^32 ≠ 0) with
    | inr miss => rw [ite_eq_right miss,ite_eq_right miss]; rfl
    | inl valid =>
      have nz : pc.toNat ≠ 0 := by
        intro zero
        rw [zero,Nat.zero_div] at highWord
        exact highWord rfl
      rw [ite_eq_left valid,ite_eq_left valid]
      unfold resolve
      rw [ite_eq_right nz,ite_eq_right highWord]

private abbrev run (b : Body) (f : Rule) :=
  ∀ x : Word, Executes b (mkState 0 0 (initLocalsLoop b [word x] 0 b.locals)) (word (f x))

private noncomputable def v (x : Word) := LocalSlot.immediate (some (word x))
private def u := LocalSlot.immediate none
private def d := LocalSlot.dead

private theorem runBlock : run Captured.body_0 high := by
  intro x
  refine .next (next := mkState 0 1 [u,v x,u]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,v x]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 3 [v (high x),v x,u]) (step_u64Shr x ticketBits rfl rfl) ?_
  exact .next (next := mkState 0 4 [v (high x),v x,d]) rfl (.ret rfl)

private theorem runSlot : run Captured.body_1 low := by
  intro x
  refine .next (next := mkState 0 1 [u,v x,u]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,v x]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 3 [v (low x),v x,u]) (step_u64And x (BitVec.ofNat 64 (capacity - 1)) rfl rfl) ?_
  exact .next (next := mkState 0 4 [v (low x),v x,d]) rfl (.ret rfl)

private theorem runBase : run Captured.body_2 align := by
  intro x
  refine .next (next := mkState 0 1 [u,v x,u,d]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,u,u]) rfl ?_
  refine .next (next := mkState 0 3 [u,v x,u,v x]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 4 [u,v x,v (high x),u]) (step_u64Shr x ticketBits rfl rfl) ?_
  refine .next (next := mkState 0 5 [u,v x,v (high x),d]) rfl ?_
  refine .next (next := mkState 0 6 [v (align x),v x,u,d]) (step_u64Shl (high x) ticketBits rfl rfl) ?_
  exact .next (next := mkState 0 7 [v (align x),v x,d,d]) rfl (.ret rfl)

private theorem safe {b : Body} {f : Rule} (runs : run b f)
    (args : List Val) (ok : checkArgsMatch args [.int .i64 false] = true) : Safe b args := by
  let ⟨a,xs,h1,ha,tx⟩ := checkArgsMatch_cons_iff.mp ok
  subst h1
  rw [checkArgsMatch_nil_iff.mp tx]
  let ⟨bits,eq,ht⟩ := checkVal_int_iff.mp ha
  subst eq
  have h : Val.scalar ⟨.i64, false, bits⟩ = word (bvExtractLsb 63 0 bits) :=
    congrArg (fun n => Val.scalar ⟨.i64, false, n⟩) ht.symm
  rw [h]
  exact executes_safe (runs _)

theorem verify : Expected.claim := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,high,low,align,restored,calls,?_⟩
  · intro id b found
    cases id with
    | zero =>
      injection found with eq
      subst b
      exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe runBlock vs ok)
    | succ j =>
      cases j with
      | zero =>
        injection found with eq
        subst b
        exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe runSlot vs ok)
      | succ k =>
        cases k with
        | succ _ => cases found
        | zero =>
          injection found with eq
          subst b
          exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe runBase vs ok)
  · intro x
    have ok : checkArgsMatch [word x] [.int .i64 false] = true :=
      checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x, rfl⟩
    exact ⟨behavior_of_returns rfl rfl ok (executes_returns (runBlock x)),
      behavior_of_returns rfl rfl ok (executes_returns (runSlot x)),
      behavior_of_returns rfl rfl ok (executes_returns (runBase x))⟩

end Proof
