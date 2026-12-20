prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInv Anneal.NatBitwise Spec

private def choose (a b x : Nat) (cut : Bool) : Nat :=
  if cut then 2 else if x == a then 0 else if (a == b || x == b) then 1 else 2

private theorem check : rule choose := by
  intro a b x c
  cases c
  · unfold choose
    cases xa : x == a <;> cases ab : a == b <;> cases xb : x == b <;> simp_all
  · simp [choose]

private def bits (s : Nat) := Nat.shiftLeft s 6 % 256
private def tag (f s : Nat) := Nat.lor (Nat.land f 191) (bits s)

private theorem mask (f s m : Nat) :
    Nat.land (tag f s) m = Nat.lor (Nat.land f (Nat.land 191 m)) (Nat.land (bits s) m) := by
  unfold tag
  apply eq_of_testBit_eq
  intro i
  repeat (first | rw [testBit_land] | rw [testBit_lor])
  cases f.testBit i <;> cases m.testBit i <;> cases (bits s).testBit i <;>
    cases Nat.testBit 191 i <;> rfl

private theorem fits (f s : Nat) : tag f s < 256 :=
  lor_lt_two_pow (w := 8) (Nat.lt_of_le_of_lt (land_le_right _ _) (by decide))
    (Nat.mod_lt _ (by decide))

private theorem preserved : flags tag := by
  intro f s _ hs
  have slot : s = 0 ∨ s = 1 := by
    cases s with
    | zero => exact .inl rfl
    | succ n => exact .inr (congrArg Nat.succ (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hs))))
  have low : Nat.land (bits s) 63 = 0 := by cases slot with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
  have rest : Nat.land (bits s) 191 = 0 := by cases slot with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
  refine ⟨fits f s, ?_, ?_, ?_⟩
  · rw [mask, low, lor_zero_right]; rfl
  · rw [mask, rest, lor_zero_right]; rfl
  · rw [mask, show Nat.land 191 64 = 0 by rfl, land_zero_right, lor_zero_left]
    cases slot with | inl h => rw [h]; decide | inr h => rw [h]; decide

private theorem commands : command choose tag := by
  intro tex start count state second pick cut n empty first geometry plan
  have all : ∀ k, k ≤ n → ∀ i, i ≤ k →
      (i = 0 ∨ cut i = false) ∧ state i = state 0 ∧
      ((pick i = 0 ∧ tex i = tex 0) ∨ (pick i = 1 ∧ tex i = second k ∧ tex i ≠ tex 0)) ∧
      start i = start 0 + total count i ∧ start i + count i ≤ start 0 + total count (k+1) := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact ⟨.inl rfl,rfl,.inl ⟨first,rfl⟩,rfl,by change _ ≤ start 0 + (0 + count 0); rw [Nat.zero_add]; exact Nat.le_refl _⟩
    | succ k ih =>
      intro hk i hi
      let ⟨ok, chosen, update⟩ := plan k hk
      have ⟨keep, slot⟩ := (check (tex 0) (second k) (tex (k+1)) (cut (k+1))).2 ok
      have ⟨range, same⟩ := geometry k hk keep
      have prev := ih (Nat.le_of_succ_le hk)
      cases Nat.eq_or_lt_of_le hi with
      | inl last =>
        rw [last]
        have prior := prev k (Nat.le_refl k)
        have off : start (k+1) = start 0 + total count (k+1) := by
          change _ = start 0 + (total count k + count k)
          rw [range, prior.2.2.2.1, Nat.add_assoc]
        refine ⟨.inr keep,same.trans prior.2.1,?_,off,?_⟩
        · cases slot with
          | inl a => exact .inl ⟨chosen.trans a.1, a.2⟩
          | inr b =>
            rw [update, ite_eq_left b.1]
            exact .inr ⟨chosen.trans b.1,rfl,b.2.1⟩
        · rw [off,Nat.add_assoc]
          exact Nat.le_refl _
      | inr earlier =>
        have ⟨c,s,binding,off,bound⟩ := prev i (Nat.le_of_lt_succ earlier)
        refine ⟨c,s,?_,off, Nat.le_trans bound (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
        cases binding with
        | inl primary => exact .inl primary
        | inr other =>
          refine .inr ⟨other.1, ?_,other.2.2⟩
          rw [update]
          cases slot with
          | inl z => rw [z.1]; exact other.2.1
          | inr o =>
            rw [ite_eq_left o.1]
            cases o.2.2 with
            | inl vacant => exact False.elim (other.2.2 (other.2.1.trans vacant.symm))
            | inr full => exact other.2.1.trans full.symm
  intro i hi
  have ⟨c,s,binding,off,bound⟩ := all n (Nat.le_refl n) i hi
  refine ⟨c,s,binding,off,fun q hq => ⟨?_,?_,?_⟩⟩
  · rw [off,Nat.add_assoc] at bound
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_of_add_le_add_left bound)
  · rw [off,Nat.add_assoc]
  · intro f hf
    cases binding with
    | inl a =>
      have tag0 : Nat.land (tag f 0) 64 = 0 := by
        rw [mask, show Nat.land 191 64 = 0 by rfl, land_zero_right, lor_zero_left]; rfl
      rw [a.1, ite_eq_left tag0, a.2]
    | inr b =>
      have bit := (preserved f 1 hf (by decide)).2.2.2.mpr rfl
      rw [b.1, ite_eq_right bit, b.2.1]

private theorem eq32 {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    evalBinOp .eq (u32Val x) (u32Val y) = .ok (.bool (x == y)) := by
  unfold u32Val scalarNatVal
  rw [(evalBinOp_cmp_eq .i32 false _ _).1, decodeScalar_u32_ofNat hx, decodeScalar_u32_ofNat hy]
  have cmp : (Int.ofNat x == Int.ofNat y) = (x == y) := by
    change decide (Int.ofNat x = Int.ofNat y) = _
    cases h : x == y with
    | false => exact decide_eq_false (fun e => (Nat.ne_of_beq_eq_false h) (Int.ofNat.inj e))
    | true => exact decide_eq_true (congrArg Int.ofNat (Nat.eq_of_beq_eq_true h))
  rw [cmp]

private theorem assign {body : Body} {bb i : Nat} {ls ls' : List LocalSlot} (dst : Nat) (rv : Rvalue)
    (mid : List LocalSlot) {result : Val} {t : MirTy} (ok : checkVal result t = true)
    (shape : evalStep (bodyProg body) 0 (mkState bb i ls) =
      attachCallers [] (evalStatement body (frameAt bb i ls)
        entryMemory ⟨[]⟩ (.assign ⟨dst, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? body.locals dst = some t)
    (eval : evalRvalue body.locals ls entryMemory t rv =
      .ok (result,mid,entryMemory))
    (available : Trusted.MirSemantics.getElem? mid dst = some (.immediate none))
    (store : Trusted.MirSemantics.setElem? mid dst (.immediate (some result)) = some ls') :
    evalStep (bodyProg body) 0 (mkState bb i ls) =
      .step (mkState bb (i+1) ls') := by
  rw [shape]
  unfold evalStatement
  dsimp only [frameAt]
  rw [ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl, ty]
  dsimp only
  rw [eval]
  dsimp only
  unfold writePlace
  rw [ok, ite_bool_false (b := !true) rfl, available]
  dsimp only
  rw [store]
  rfl


private theorem run (a b x : Nat) (c : Bool) (ha : a < 2^32) (hb : b < 2^32) (hx : x < 2^32) :
    Executes Captured.body_0 (mkState 0 0 (initLocalsLoop Captured.body_0
      [u32Val a,u32Val b,u32Val x,.bool c] 0 Captured.body_0.locals)) (u32Val (choose a b x c)) := by
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let v := u32Slot
  let f := fun flag => LocalSlot.immediate (some (.bool flag))
  let ls := fun tail => [u,v a,v b,v x,f c] ++ tail
  let st := fun block i tail => mkState block i (ls tail)
  let done := fun block i value tail => mkState block i ([v value,v a,v b,v x,f c] ++ tail)
  unfold choose
  refine .next (next := st 0 1 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := st 0 2 [f c,d,d,d,d,d,d,d,d,d]) rfl ?_
  cases c with
  | true =>
    refine .next (next := st 1 0 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
    refine .next (next := done 1 1 2 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
    refine .next (next := done 12 0 2 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
    exact .next (next := done 12 1 2 [d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)
  | false =>
    refine .next (next := st 2 0 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
    refine .next (next := st 2 1 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
    refine .next (next := st 2 2 [u,u,u,d,d,d,d,d,d,d]) rfl ?_
    refine .next (next := st 2 3 [u,u,v x,d,d,d,d,d,d,d]) (assign 7 (.use (.copy ⟨3,[]⟩)) (ls [u,u,u,d,d,d,d,d,d,d]) (checkVal_u32Val hx) rfl rfl rfl rfl rfl) ?_
    refine .next (next := st 2 4 [u,u,v x,u,d,d,d,d,d,d]) rfl ?_
    refine .next (next := st 2 5 [u,u,v x,v a,d,d,d,d,d,d]) (assign 8 (.use (.copy ⟨1,[]⟩)) (ls [u,u,v x,u,d,d,d,d,d,d]) (checkVal_u32Val ha) rfl rfl rfl rfl rfl) ?_
    refine .next (next := st 2 6 [u,f (x == a),u,u,d,d,d,d,d,d]) (assign 6 (.binaryOp .eq (.move ⟨7,[]⟩) (.move ⟨8,[]⟩)) (ls [u,u,u,u,d,d,d,d,d,d]) (checkVal_bool_iff.mpr ⟨x == a,rfl⟩) rfl rfl (evalRvalue_binaryOp (ls₁ := ls [u,u,u,v a,d,d,d,d,d,d]) (m₁ := entryMemory) rfl rfl (eq32 hx ha)) rfl rfl) ?_
    cases x == a with
    | true =>
      refine .next (next := st 3 0 [u,u,u,u,d,d,d,d,d,d]) rfl ?_
      refine .next (next := st 3 1 [u,u,u,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := st 3 2 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := done 3 3 0 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := done 11 0 0 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := done 11 1 0 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := done 12 0 0 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
      exact .next (next := done 12 1 0 [d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)
    | false =>
      refine .next (next := st 4 0 [u,u,u,u,d,d,d,d,d,d]) rfl ?_
      refine .next (next := st 4 1 [u,u,u,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := st 4 2 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
      refine .next (next := st 4 3 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
      refine .next (next := st 4 4 [u,u,d,d,u,u,d,d,d,d]) rfl ?_
      refine .next (next := st 4 5 [u,u,d,d,u,v a,d,d,d,d]) (assign 10 (.use (.copy ⟨1,[]⟩)) (ls [u,u,d,d,u,u,d,d,d,d]) (checkVal_u32Val ha) rfl rfl rfl rfl rfl) ?_
      refine .next (next := st 4 6 [u,u,d,d,u,v a,u,d,d,d]) rfl ?_
      refine .next (next := st 4 7 [u,u,d,d,u,v a,v b,d,d,d]) (assign 11 (.use (.copy ⟨2,[]⟩)) (ls [u,u,d,d,u,v a,u,d,d,d]) (checkVal_u32Val hb) rfl rfl rfl rfl rfl) ?_
      refine .next (next := st 4 8 [u,u,d,d,f (a == b),u,u,d,d,d]) (assign 9 (.binaryOp .eq (.move ⟨10,[]⟩) (.move ⟨11,[]⟩)) (ls [u,u,d,d,u,u,u,d,d,d]) (checkVal_bool_iff.mpr ⟨a == b,rfl⟩) rfl rfl (evalRvalue_binaryOp (ls₁ := ls [u,u,d,d,u,u,v b,d,d,d]) (m₁ := entryMemory) rfl rfl (eq32 ha hb)) rfl rfl) ?_
      cases a == b with
      | true =>
        refine .next (next := st 5 0 [u,u,d,d,u,u,u,d,d,d]) rfl ?_
        refine .next (next := st 5 1 [u,u,d,d,u,u,d,d,d,d]) rfl ?_
        refine .next (next := st 5 2 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
        refine .next (next := st 8 0 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
        refine .next (next := done 8 1 1 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
        refine .next (next := done 10 0 1 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
        refine .next (next := done 10 1 1 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
        refine .next (next := done 10 2 1 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
        refine .next (next := done 11 0 1 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
        refine .next (next := done 11 1 1 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
        refine .next (next := done 12 0 1 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
        exact .next (next := done 12 1 1 [d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)
      | false =>
        refine .next (next := st 6 0 [u,u,d,d,u,u,u,d,d,d]) rfl ?_
        refine .next (next := st 6 1 [u,u,d,d,u,u,d,d,d,d]) rfl ?_
        refine .next (next := st 6 2 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
        refine .next (next := st 6 3 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
        refine .next (next := st 6 4 [u,u,d,d,u,d,d,u,u,d]) rfl ?_
        refine .next (next := st 6 5 [u,u,d,d,u,d,d,u,v x,d]) (assign 13 (.use (.copy ⟨3,[]⟩)) (ls [u,u,d,d,u,d,d,u,u,d]) (checkVal_u32Val hx) rfl rfl rfl rfl rfl) ?_
        refine .next (next := st 6 6 [u,u,d,d,u,d,d,u,v x,u]) rfl ?_
        refine .next (next := st 6 7 [u,u,d,d,u,d,d,u,v x,v b]) (assign 14 (.use (.copy ⟨2,[]⟩)) (ls [u,u,d,d,u,d,d,u,v x,u]) (checkVal_u32Val hb) rfl rfl rfl rfl rfl) ?_
        refine .next (next := st 6 8 [u,u,d,d,u,d,d,f (x == b),u,u]) (assign 12 (.binaryOp .eq (.move ⟨13,[]⟩) (.move ⟨14,[]⟩)) (ls [u,u,d,d,u,d,d,u,u,u]) (checkVal_bool_iff.mpr ⟨x == b,rfl⟩) rfl rfl (evalRvalue_binaryOp (ls₁ := ls [u,u,d,d,u,d,d,u,u,v b]) (m₁ := entryMemory) rfl rfl (eq32 hx hb)) rfl rfl) ?_
        cases x == b with
        | true =>
          refine .next (next := st 7 0 [u,u,d,d,u,d,d,u,u,u]) rfl ?_
          refine .next (next := st 7 1 [u,u,d,d,u,d,d,u,u,d]) rfl ?_
          refine .next (next := st 7 2 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := st 8 0 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := done 8 1 1 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := done 10 0 1 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := done 10 1 1 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
          refine .next (next := done 10 2 1 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
          refine .next (next := done 11 0 1 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
          refine .next (next := done 11 1 1 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
          refine .next (next := done 12 0 1 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
          exact .next (next := done 12 1 1 [d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)
        | false =>
          refine .next (next := st 9 0 [u,u,d,d,u,d,d,u,u,u]) rfl ?_
          refine .next (next := st 9 1 [u,u,d,d,u,d,d,u,u,d]) rfl ?_
          refine .next (next := st 9 2 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := done 9 3 2 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := done 10 0 2 [u,u,d,d,u,d,d,u,d,d]) rfl ?_
          refine .next (next := done 10 1 2 [u,u,d,d,u,d,d,d,d,d]) rfl ?_
          refine .next (next := done 10 2 2 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
          refine .next (next := done 11 0 2 [u,u,d,d,d,d,d,d,d,d]) rfl ?_
          refine .next (next := done 11 1 2 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
          refine .next (next := done 12 0 2 [u,d,d,d,d,d,d,d,d,d]) rfl ?_
          exact .next (next := done 12 1 2 [d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)

private theorem natural {x : Val} {w : IntWidth} (ok : checkVal x (.int w false) = true) :
    ∃ n : Nat, n < intWidthModulus w ∧ x = scalarNatVal w false n := by
  let ⟨bits, eq, canon⟩ := checkVal_int_iff.mp ok
  subst eq
  have bound := Nat.mod_lt bits.toNat (intWidth_modulus_pos w)
  change Nat.mod bits.toNat (intWidthModulus w) < _ at bound
  rw [← toNat_truncateBits, canon] at bound
  refine ⟨bits.toNat,bound,?_⟩
  exact congrArg (fun v => Val.scalar ⟨w, false, v⟩)
      (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt).symm)

private theorem byte {n : Nat} (h : n < 256) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .i8 :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private theorem checked {n : Nat} (h : n < 256) : checkVal (u8Val n) u8Ty = true :=
  checkVal_scalar_of_toNat_lt (byte h)

private theorem masked {f : Nat} (hf : f < 256) :
    evalBinOp .bitAnd (u8Val f) (u8Val 191) = .ok (u8Val (Nat.land f 191)) := by
  unfold u8Val scalarNatVal
  rw [evalBinOp_bitAnd_eq .i8 _ _ _ (byte hf) (by decide),
      toNat_ofNat_u32 (Nat.lt_trans hf (by decide)), toNat_ofNat_u32 (by decide : 191 < 2^32),
      truncateBits_of_toNat_lt (byte (Nat.lt_of_le_of_lt (land_le_left _ _) hf))]

private theorem shifted {s : Nat} (hs : s < 256) :
    evalBinOp .shl (u8Val s) (.scalar ⟨.i32, true, 6⟩) = .ok (u8Val (bits s)) := by
  unfold u8Val scalarNatVal
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i8 .i32 (byte hs) (by decide),
      toNat_ofNat_u32 (Nat.lt_trans hs (by decide))]
  rfl

private theorem combine (f s : Nat) : evalBinOp .bitOr (u8Val (Nat.land f 191))
    (u8Val (bits s)) = .ok (u8Val (tag f s)) := by
  have m : Nat.land f 191 < 256 := Nat.lt_of_le_of_lt (land_le_right _ _) (by decide)
  have b : bits s < 256 := Nat.mod_lt _ (by decide)
  unfold u8Val scalarNatVal
  rw [evalBinOp_bitOr_eq .i8 _ _ _ (byte m) (byte b),
      toNat_ofNat_u32 (Nat.lt_trans m (by decide)), toNat_ofNat_u32 (Nat.lt_trans b (by decide)),
      truncateBits_of_toNat_lt (byte (show Nat.lor (Nat.land f 191) (bits s) < 256 from fits f s))]
  rfl

private theorem writeTag (f s : Nat) (hf : f < 256) (hs : s < 256) :
    Executes Captured.body_1 (mkState 0 0 (initLocalsLoop Captured.body_1
      [u8Val f,u8Val s] 0 Captured.body_1.locals)) (u8Val (tag f s)) := by
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let v := fun n => LocalSlot.immediate (some (u8Val n))
  let m := Nat.land f 191
  let ls := fun tail => [u,v f,v s] ++ tail
  let st := fun i tail => mkState 0 i (ls tail)
  let done := fun i tail => mkState 0 i ([v (tag f s),v f,v s] ++ tail)
  refine .next (next := st 1 [u,d,d,d,d]) rfl ?_
  refine .next (next := st 2 [u,u,d,d,d]) rfl ?_
  refine .next (next := st 3 [u,v f,d,d,d])
    (assign 4 (.use (.copy ⟨1,[]⟩)) (ls [u,u,d,d,d]) (checked hf) rfl rfl rfl rfl rfl) ?_
  refine .next (next := st 4 [u,v f,u,d,d]) rfl ?_
  refine .next (next := st 5 [u,v f,v 191,d,d]) rfl ?_
  refine .next (next := st 6 [v m,u,u,d,d])
    (assign 3 (.binaryOp .bitAnd (.move ⟨4,[]⟩) (.move ⟨5,[]⟩)) (ls [u,u,u,d,d])
      (checked (Nat.lt_of_le_of_lt (land_le_left _ _) hf)) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,u,v 191,d,d]) (m₁ := entryMemory) rfl rfl (masked hf))
      rfl rfl) ?_
  refine .next (next := st 7 [v m,u,d,d,d]) rfl ?_
  refine .next (next := st 8 [v m,d,d,d,d]) rfl ?_
  refine .next (next := st 9 [v m,d,d,u,d]) rfl ?_
  refine .next (next := st 10 [v m,d,d,u,u]) rfl ?_
  refine .next (next := st 11 [v m,d,d,u,v s])
    (assign 7 (.use (.copy ⟨2,[]⟩)) (ls [v m,d,d,u,u]) (checked hs) rfl rfl rfl rfl rfl) ?_
  refine .next (next := st 12 [v m,d,d,v (bits s),u])
    (assign 6 (.binaryOp .shl (.move ⟨7,[]⟩) (.constant ⟨.int .i32 true, .scalar 6⟩))
      (ls [v m,d,d,u,u]) (checked (show bits s < 256 from Nat.mod_lt _ (by decide))) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [v m,d,d,u,u]) (m₁ := entryMemory) rfl rfl (shifted hs))
      rfl rfl) ?_
  refine .next (next := st 13 [v m,d,d,v (bits s),d]) rfl ?_
  refine .next (next := done 14 [u,d,d,u,d])
    (assign 0 (.binaryOp .bitOr (.move ⟨3,[]⟩) (.move ⟨6,[]⟩)) (ls [u,d,d,u,d])
      (checked (fits f s)) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,d,d,v (bits s),d]) (m₁ := entryMemory) rfl rfl (combine f s))
      rfl rfl) ?_
  refine .next (next := done 15 [u,d,d,d,d]) rfl ?_
  exact .next (next := done 16 [d,d,d,d,d]) rfl (.ret rfl)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, choose, tag, check, preserved, commands, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ id =>
      cases id with
      | succ _ => cases found
      | zero =>
        injection found with eq
        subst body
        refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
        change checkArgsMatch vs [u8Ty,u8Ty] = true at valid
        let ⟨x, xs, e1, cx, t1⟩ := checkArgsMatch_cons_iff.mp valid
        let ⟨y, ys, e2, cy, t2⟩ := checkArgsMatch_cons_iff.mp t1
        subst e1; subst e2
        let ⟨f, hf, h1⟩ := natural cx
        let ⟨s, hs, h2⟩ := natural cy
        subst h1; subst h2
        rw [checkArgsMatch_nil_iff.mp t2]
        exact executes_safe (writeTag f s hf hs)
    | zero =>
      injection found with eq
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [u32Ty,u32Ty,u32Ty,.bool] = true at valid
      let ⟨w,ws,e1,cw,t1⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y,ys,e2,cy,t2⟩ := checkArgsMatch_cons_iff.mp t1
      let ⟨z,zs,e3,cz,t3⟩ := checkArgsMatch_cons_iff.mp t2
      let ⟨v,rest,e4,cv,t4⟩ := checkArgsMatch_cons_iff.mp t3
      subst e1; subst e2; subst e3; subst e4
      let ⟨a,ha,f1⟩ := natural cw
      let ⟨b,hb,f2⟩ := natural cy
      let ⟨x,hx,f3⟩ := natural cz
      let ⟨c,f4⟩ := checkVal_bool_iff.mp cv
      subst f1; subst f2; subst f3; subst f4
      rw [checkArgsMatch_nil_iff.mp t4]
      exact executes_safe (run a b x c ha hb hx)
  · intro f s hf hs
    refine behavior_of_returns rfl rfl ?_ (executes_returns (writeTag f s hf hs))
    change checkArgsMatch [u8Val f,u8Val s] [u8Ty,u8Ty] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checked hf, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checked hs, rfl⟩
  · intro a b x c ha hb hx
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run a b x c ha hb hx))
    change checkArgsMatch [u32Val a,u32Val b,u32Val x,.bool c] [u32Ty,u32Ty,u32Ty,.bool] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u32Val ha, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u32Val hb, ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u32Val hx, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_bool_iff.mpr ⟨c,rfl⟩,rfl⟩

end Proof
