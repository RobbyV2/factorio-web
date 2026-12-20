prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.BitVec
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Anneal.InitLemmas Spec

private theorem complete (xs : Bytes) : xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    change head :: tail.take tail.length = _
    rw [ih]

private theorem equivalent : handoff := by
  intro pack decode faithful base input copied
  unfold attempt
  cases slot : pack input.length with
  | none =>
    refine ⟨rfl,⟨(fun h => by cases h),?_⟩⟩
    exact fun ⟨_,absent,_⟩ => by cases absent
  | some e =>
    have ready : (input.beq e.source && accept input.length e.pcm.length e.pcm.length &&
        accept input.length e.pcm.length copied) = true ↔
        input = e.source ∧ valid input.length e.pcm.length copied := by
      unfold accept
      rw [Bool.and_eq_true,Bool.and_eq_true,list_beq_iff,decide_eq_true_eq,decide_eq_true_eq]
      exact ⟨fun ⟨⟨same,_⟩,ok⟩ => ⟨same,ok⟩,fun ⟨same,ok⟩ =>
        ⟨⟨same,⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,rfl⟩⟩,ok⟩⟩
    dsimp only
    cases Decidable.em (input = e.source ∧ valid input.length e.pcm.length copied) with
    | inl yes =>
      rw [ite_eq_left (ready.mpr yes)]
      refine ⟨?_,⟨fun _ => ⟨e,rfl,yes⟩,fun _ => rfl⟩⟩
      rw [yes.2.2.2.2.2.2,complete,yes.1,faithful _ _ slot]
      rfl
    | inr no =>
      rw [ite_eq_right (fun h => no (ready.mp h))]
      refine ⟨rfl,⟨(fun h => by cases h),?_⟩⟩
      intro ⟨x,h,ok⟩
      cases h
      exact False.elim (no ok)

private noncomputable def unsigned (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩

private noncomputable def positive (x : Word) := decide (unsigned x > Int.ofNat 0)
private noncomputable def bounded (x : Word) := decide (unsigned x ≤ Int.ofNat 16777216)
private noncomputable def aligned (x : Word) :=
  unsigned (Anneal.BitVec.and x 7) == Int.ofNat 0

private noncomputable def ok (x y z : Word) :=
  positive x && bounded x && positive y && bounded y && aligned y && (unsigned z == unsigned y)

private theorem run (x y z : Word) :
    Executes Captured.body_0 (mkState 0 0 (initLocalsLoop Captured.body_0
      [word x,word y,word z] 0 Captured.body_0.locals)) (.bool (ok x y z)) := by
  repeat (first
    | refine .next rfl ?_
    | refine .next (step_u64Use x rfl rfl) ?_
    | refine .next (step_u64Use y rfl rfl) ?_
    | refine .next (step_u64Use z rfl rfl) ?_
    | refine .next (step_u64And y (BitVec.ofNat 64 7) rfl rfl) ?_)
  exact .ret rfl

private theorem decode (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

private theorem same (x y : Nat) : (Int.ofNat x == Int.ofNat y) = true ↔ x = y :=
  ⟨fun h => Int.ofNat.inj (of_decide_eq_true h),
   fun h => decide_eq_true (congrArg Int.ofNat h)⟩

private theorem guard (x y z : Word) : ok x y z = accept x.toNat y.toNat z.toNat := by
  have eq (a b : Bool) : (a = true ↔ b = true) → a = b := by cases a <;> cases b <;> decide
  apply eq
  unfold ok positive bounded aligned accept valid
  have low : (Anneal.BitVec.and y 7).toNat = y.toNat % 8 :=
    land_two_pow_sub_one_eq_mod y.toNat 3
  simp only [Bool.and_eq_true,decode,decide_eq_true_eq,int_ofNat_le_iff,low,same]
  change (((((Int.ofNat 0 < Int.ofNat x.toNat ∧ _) ∧ Int.ofNat 0 < Int.ofNat y.toNat) ∧ _) ∧ _) ∧ _) ↔ _
  rw [int_ofNat_lt_iff,int_ofNat_lt_iff]
  exact ⟨fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩⟩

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
      let ⟨e, h4⟩ := as_word hx
      let ⟨s, h5⟩ := as_word hy
      let ⟨p, h6⟩ := as_word hz
      subst h4; subst h5; subst h6
      rw [checkArgsMatch_nil_iff.mp tz]
      exact executes_safe (run e s p)
  · refine ⟨equivalent,?_⟩
    intro e s p
    rw [← guard]
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run e s p))
    change checkArgsMatch [word e, word s, word p] [.int .i64 false, .int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend e, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend s, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend p, rfl⟩

end Proof
