prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas
import Init.Omega

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInv Anneal.InitLemmas Spec

private theorem injective (w : Width) (_pos : ∀ p, 0 < w p) (p r p' r' : Nat)
    (same : address w p r = address w p' r') : p = p' ∧ r = r' := by
  have pool : p = p' := congrArg Prod.fst same
  subst p'
  have block : r / w p = r' / w p := congrArg (fun k : Key => k.2.1) same
  have lane : r % w p = r' % w p := congrArg (fun k : Key => k.2.2) same
  have a := Nat.div_add_mod r (w p)
  rw [block,lane,Nat.div_add_mod] at a
  exact ⟨rfl,a.symm⟩

private theorem cons (q k : Key) (xs : List Key) :
    count q (k::xs) = if k=q then count q xs + 1 else count q xs := by rfl

private theorem subset (q : Key) (p b n : Nat) (xs : List Key) (filled : Nat → Bool) :
    count q (Spec.insert p b xs n filled) =
      if q.1=p ∧ q.2.1=b ∧ q.2.2<n ∧ filled q.2.2 then count q xs + 1 else count q xs := by
  obtain ⟨i,j,k⟩ := q
  dsimp only
  induction n with
  | zero =>
    rw [ite_eq_right (by omega : ¬ (i=p ∧ j=b ∧ k<0 ∧ filled k))]
    rfl
  | succ n ih =>
    have unchanged (no : ¬ (i=p ∧ j=b ∧ k=n ∧ filled k)) :
        (i=p ∧ j=b ∧ k<n ∧ filled k) = (i=p ∧ j=b ∧ k<n+1 ∧ filled k) := by
      apply propext
      constructor
      · intro ⟨a,b,lt,yes⟩
        exact ⟨a,b,Nat.lt_succ_of_lt lt,yes⟩
      · intro ⟨a,b,lt,yes⟩
        have ne : k ≠ n := fun eq => no ⟨a,b,eq,yes⟩
        exact ⟨a,b,by omega,yes⟩
    let prev := Spec.insert p b xs n filled
    change count (i,j,k) (if filled n then (p,b,n)::prev else prev) = _
    unfold prev
    split
    · rename_i hit
      rw [cons, ih]
      cases Decidable.em ((p,b,n) = (i,j,k)) with
      | inl eq =>
        rw [ite_eq_left eq]
        injection eq with pi ee
        injection ee with bj nk
        subst i; subst j; subst k
        rw [ite_eq_left (And.intro rfl (And.intro rfl (And.intro (Nat.lt_succ_self n) hit)))]
        rw [ite_eq_right (by omega : ¬ (p=p ∧ b=b ∧ n<n ∧ filled n))]
      | inr ne =>
        rw [ite_eq_right ne]
        refine ite_congr (unchanged ?_) (fun _ => rfl) (fun _ => rfl)
        intro ⟨a,b,eq,_⟩
        subst i; subst j; subst k
        exact ne rfl
    · rename_i miss
      rw [ih]
      refine ite_congr (unchanged ?_) (fun _ => rfl) (fun _ => rfl)
      intro ⟨_,_,eq,yes⟩
      exact miss (eq ▸ yes)

private theorem fresh (s : Ledger) (safe : conservation s) (p b n : Nat) (filled : Nat → Bool) :
    conservation (populate s p b n filled) := by
  unfold populate
  split
  · exact safe
  · rename_i unused
    intro q
    dsimp only
    rw [subset]
    have ⟨bound,bal,prior⟩ := safe q
    cases Decidable.em (q.1=p ∧ q.2.1=b ∧ q.2.2<n ∧ filled q.2.2) with
    | inl yes =>
      rw [ite_eq_left yes, ite_eq_left yes, ite_eq_left (And.intro yes.1 yes.2.1)]
      have never : count q s.allocated ≠ 1 := by
        intro one
        apply unused
        rw [← yes.1, ← yes.2.1]
        exact prior one
      rw [show weight true = 1 by rfl]
      unfold weight at bal; split at bal <;> refine ⟨by omega,by omega,fun _ => rfl⟩
    | inr no =>
      rw [ite_eq_right no, ite_eq_right no]
      refine ⟨bound,bal,?_⟩
      intro was
      split
      · rfl
      · exact prior was

private theorem give (s : Ledger) (safe : conservation s) (k : Key) (ok : Bool) :
    conservation (obtainSlot s k ok) := by
  intro q
  have ⟨bound,bal,prior⟩ := safe q
  refine ⟨bound,?_,prior⟩
  unfold obtainSlot
  dsimp only
  cases Decidable.em (q = k) with
  | inr no =>
    rw [decide_eq_false no,Bool.and_false]
    change count q (if issue (s.reserved k) ok then k :: s.given else s.given) +
      weight (keep (s.reserved q) false) = _
    have id : keep (s.reserved q) false = s.reserved q := by cases s.reserved q <;> rfl
    rw [id]
    split
    · rw [cons,ite_eq_right (Ne.symm no)]
      exact bal
    · exact bal
  | inl eq =>
    subst q
    rw [decide_eq_true (Eq.refl k), Bool.and_true]
    cases active : s.reserved k <;> cases ok <;> rw [active] at bal
    · exact bal
    · exact bal
    · exact bal
    · change count k (k::s.given) + 0 = _
      rw [cons,ite_eq_left (Eq.refl k)]
      exact bal

private theorem always (w : Width) (actions : Nat → Action) (n : Nat) :
    conservation (history w actions n) := by
  induction n with
  | zero =>
    intro q
    exact ⟨Nat.zero_le 1,rfl,fun e => False.elim (Nat.zero_ne_add_one _ e)⟩
  | succ n ih =>
    change conservation (applyAction w (history w actions n) (actions n))
    cases actions n with
    | skip => exact ih
    | allocate p b filled => exact fresh _ ih p b (w p) filled
    | request p rank ok => exact give _ ih _ _

private theorem filtered (s : Ledger) (q : Key) (xs : List Key) :
    count q (cleanup s xs) = if s.reserved q then count q xs else 0 := by
  induction xs with
  | nil => split <;> rfl
  | cons k xs ih =>
    change count q (if s.reserved k then k :: cleanup s xs else cleanup s xs) = _
    rw [cons q k xs]
    cases Decidable.em (k=q) with
    | inl eq =>
      subst k
      rw [ite_eq_left (Eq.refl q)]
      cases hk : s.reserved q
      · rw [hk] at ih; exact ih
      · rw [hk] at ih
        change count q (q::cleanup s xs) = count q xs + 1
        rw [cons,ite_eq_left (Eq.refl q),ih]
        rfl
    | inr ne =>
      rw [ite_eq_right ne]
      split
      · rw [cons,ite_eq_right ne]
        exact ih
      · exact ih

private theorem sweep (s : Ledger) (safe : conservation s) (xs : List Key)
    (visit : ∀ q, count q s.allocated = 1 → count q xs = 1) : released s xs := by
  intro q
  have ⟨bound,bal,_⟩ := safe q
  have releasedOnce : count q (cleanup s xs) = weight (s.reserved q) := by
    rw [filtered]
    unfold weight
    split
    · rename_i active
      rw [active] at bal
      rw [show weight true = 1 by rfl] at bal
      exact visit q (by omega)
    · rfl
  exact ⟨releasedOnce, by rw [releasedOnce]; exact bal⟩

private theorem single : ownership := by
  refine ⟨injective,?_⟩
  intro w actions n s
  have safe : conservation s := always w actions n
  refine ⟨safe,sweep s safe s.allocated (fun _ e => e),sweep s safe,?_⟩
  intro k ok accepted t
  have active : s.reserved k = true ∧ ok = true := by
    unfold offer at accepted
    split at accepted
    · rename_i h
      exact Bool.and_eq_true_iff.mp h
    · cases accepted
  have ⟨bound,bal,_⟩ := safe k
  rw [active.1,show weight true = 1 by rfl] at bal
  have gone : t.reserved k = false := by
    change keep (s.reserved k) (ok && decide (k = k)) = false
    rw [active.2, decide_eq_true (Eq.refl k),active.1]
    rfl
  refine ⟨by omega,active.1,by omega,gone,?_,?_,?_⟩
  · have bal' := (give s safe k ok k).2.1
    change count k t.given + weight (t.reserved k) = count k s.allocated at bal'
    rw [gone,show weight false = 0 by rfl] at bal'
    omega
  · intro again
    unfold offer
    rw [gone]
    rfl
  · intro xs
    rw [filtered,gone]
    rfl

private theorem progress (w : Width) (s : Ledger) (a : Action) (k : Key) :
    count k s.given ≤ count k (applyAction w s a).given := by
  cases a with
  | skip => exact Nat.le_refl _
  | allocate p b filled =>
    change count k s.given ≤ count k (populate s p b (w p) filled).given
    unfold populate
    split <;> exact Nat.le_refl _
  | request p r ok =>
    change count k s.given ≤ count k (obtainSlot s (address w p r) ok).given
    unfold obtainSlot
    dsimp only
    split
    · rw [cons]; split <;> omega
    · exact Nat.le_refl _

private theorem lasting : permanent := by
  intro w actions n extra k owned later
  have growth : 1 ≤ count k (history w actions (n+extra)).given := by
    induction extra with
    | zero => exact Nat.le_of_eq owned.symm
    | succ e ih =>
      exact Nat.le_trans ih (progress w (history w actions (n+e)) (actions (n+e)) k)
  have safe : conservation later := always w actions (n+extra)
  have ⟨bound,bal,_⟩ := safe k
  change 1 ≤ count k later.given at growth
  have gone : later.reserved k = false := by
    cases active : later.reserved k
    · rfl
    · rw [active,show weight true = 1 by rfl] at bal
      omega
  refine ⟨by omega,gone,?_,?_⟩
  · intro ok
    unfold offer
    rw [gone]
    rfl
  · intro xs
    rw [filtered,gone]
    rfl

private theorem correct : slotSafety := by
  refine ⟨single,lasting,?_⟩
  intro w p rank total pos inside
  refine ⟨Nat.mod_lt rank pos,?_,Nat.div_add_mod rank (w p)⟩
  change rank / w p < (total+w p-1) / w p
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_comm]
  have exactSize := Nat.div_add_mod (total + w p - 1) (w p)
  have slack := Nat.mod_lt (total + w p - 1) pos
  omega

-- Byte accounting for pending reservations.
private theorem sum_head (cost : Cost) (k : Key) (xs : List Key) :
    total cost (k::xs) = cost k + total cost xs := by rfl

private theorem debit (cost : Cost) (k : Key) (xs : List Key) (present : count k xs ≠ 0) :
    total cost xs = cost k + total cost (removeOne k xs) := by
  induction xs with
  | nil => exact False.elim (present rfl)
  | cons q xs ih =>
    rw [cons] at present
    change total cost (q::xs) = cost k + total cost (if q=k then xs else q::removeOne k xs)
    cases Decidable.em (q=k) with
    | inl eq =>
      subst q
      rw [ite_eq_left (Eq.refl k)]
      rfl
    | inr ne =>
      rw [ite_eq_right ne] at present
      rw [ite_eq_right ne,sum_head,sum_head,ih present]
      omega

private theorem zero (cost : Cost) (xs : List Key) :
    drain cost xs (total cost xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    change drain cost xs (cost k + total cost xs - cost k) = 0
    rw [Nat.add_sub_cancel_left]
    exact ih

private theorem credit (cost : Cost) (cap : Nat) (s : Meter) (k : Key) (ok : within cost cap s) :
    within cost cap (reserve cost s k) := by
  obtain ⟨actual,low,hi,bal⟩ := ok
  unfold reserve gate
  split
  · rename_i accepted
    have fits := of_decide_eq_true accepted
    unfold within
    dsimp only
    rw [sum_head]
    split <;> omega
  · exact ⟨actual,low,hi,bal⟩

private theorem spend (cost : Cost) (cap : Nat) (s : Meter) (k : Key) (allowed : Bool)
    (ok : within cost cap s) : within cost cap (Spec.remove cost s k allowed) := by
  unfold Spec.remove issue
  split
  · rename_i passed
    have present := of_decide_eq_true (Bool.and_eq_true_iff.mp passed).1
    have exactCost := debit cost k s.pending present
    obtain ⟨actual,low,hi,bal⟩ := ok
    unfold within
    dsimp only
    omega
  · exact ok

private theorem safeMeter (cost : Cost) (cap : Nat) (ops : Nat → Change) (n : Nat) :
    within cost cap (meter cost cap ops n) := by
  induction n with
  | zero => exact ⟨rfl,Nat.le_refl _,Nat.zero_le _,rfl⟩
  | succ n ih =>
    change within cost cap (Spec.change cost (meter cost cap ops n) (ops n))
    cases ops n with
    | skip => exact ih
    | reserve k => exact credit cost cap _ k ih
    | release k => exact spend cost cap _ k true ih
    | request r k ok => exact spend cost cap _ k _ ih

private theorem retains (cost : Cost) (s : Meter) (k : Key) (ok : Bool) :
    (Spec.remove cost s k ok).tried = s.tried := by
  unfold Spec.remove
  split <;> rfl

private theorem sameRank (cost : Cost) (s : Meter)
    (op : Change) (r : Nat) (seen : s.tried r = true) :
    (Spec.change cost s op).tried r = true := by
  cases op with
  | skip => exact seen
  | reserve k =>
    change (reserve cost s k).tried r = true
    unfold reserve
    split <;> exact seen
  | release k =>
    change (Spec.remove cost s k true).tried r = true
    rw [retains, seen]
  | request j k valid =>
    change (if r=j then valid || s.tried r else s.tried r) = true
    rw [seen]
    split
    · cases valid <;> rfl
    · rfl

private theorem audit : bounded := by
  intro cost cap ops n s
  have ok : within cost cap s := safeMeter cost cap ops n
  refine ⟨ok,?_,?_,?_,?_⟩
  · intro xs eq
    rw [ok.1,← eq]
    exact zero cost xs
  · intro k h
    obtain ⟨actual,_,_,bal⟩ := ok
    rw [debit cost k s.pending h] at actual
    omega
  · intro k accepted
    have fits := of_decide_eq_true accepted
    obtain ⟨_,lo,hi,bal⟩ := ok
    omega
  · intro rank k taken extra later
    have seen : later.tried rank = true := by
      unfold later
      induction extra with
      | zero =>
        change (Spec.change cost s (ops n)).tried rank = true
        rw [taken]
        change (if rank=rank then true || s.tried rank else s.tried rank) = true
        rw [ite_eq_left (Eq.refl rank)]
        rfl
      | succ e ih =>
        exact sameRank cost _ (ops (n+1+e)) rank ih
    refine ⟨seen,?_⟩
    intro k' valid
    have nope : keep valid (later.tried rank) = false := by
      rw [seen]; cases valid <;> rfl
    have idle : Spec.remove cost later k' (keep valid (later.tried rank)) = later := by
      rw [nope]
      unfold Spec.remove issue
      rw [Bool.and_false]
      rfl
    change (Spec.remove cost later k' (keep valid (later.tried rank))).pending = _ ∧
      (Spec.remove cost later k' (keep valid (later.tried rank))).available = _
    rw [idle]
    exact ⟨rfl,rfl⟩

-- The bitset implements the per-rank attempt flag.
open Anneal.NatBitwise

private theorem bitPow (k i : Nat) : ((2 : Nat)^k).testBit i = decide (k=i) := testBit_two_pow k i

private theorem test (a k : Nat) : Nat.land a (2^k) = 0 ↔ a.testBit k = false := by
  constructor
  · intro h
    have eq := congrArg (fun z : Nat => z.testBit k) h
    rw [testBit_land,bitPow,decide_eq_true (Eq.refl k),Bool.and_true,zero_testBit] at eq
    exact eq
  · intro h
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land,bitPow,zero_testBit]
    cases Decidable.em (k=i) with
    | inl e => subst i; rw [h]; rfl
    | inr e => rw [decide_eq_false e,Bool.and_false]

private theorem attempts : bitGate := by
  intro w pos m fits r
  have small := Nat.mod_lt r pos
  have limit : 2^(r%w) < 2^w := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  refine ⟨?_,test _ _,?_⟩
  · intro row
    unfold mark
    split
    · exact lor_lt_two_pow (fits row) limit
    · exact fits row
  · intro q
    unfold wasTried mark
    cases Decidable.em (q=r) with
    | inl e =>
      subst q
      rw [ite_eq_left (Eq.refl (r/w)),testBit_lor,bitPow,decide_eq_true (Eq.refl (r%w)),
        Bool.or_true,ite_eq_left (Eq.refl r)]
    | inr ne =>
      rw [ite_eq_right ne]
      split
      · rename_i same
        have diff : r%w ≠ q%w := by
          intro eq
          apply ne
          have first := Nat.div_add_mod q w
          rw [same,← eq,Nat.div_add_mod] at first
          exact first.symm
        rw [testBit_lor,bitPow,decide_eq_false diff,Bool.or_false]
      · rfl
-- Connect the shared expressions to the captured Rust MIR.
private theorem fits {w : IntWidth} {n : Nat} (h : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus w := by
  rw [bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 w))]
  exact h

private theorem put {body : Body} {block i : Nat} {ls ls' : List LocalSlot} (dst : Nat) (rv : Rvalue)
    (mid : List LocalSlot) {w : IntWidth} {result : Nat} (ok : result < intWidthModulus w)
    (shape : evalStep (bodyProg body) 0 (mkState block i ls) =
      attachCallers [] (evalStatement body (frameAt block i ls)
        entryMemory ⟨[]⟩ (.assign ⟨dst, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? body.locals dst = some (.int w false))
    (eval : evalRvalue body.locals ls entryMemory (.int w false) rv =
      .ok (scalarNatVal w false result,mid,entryMemory))
    (available : Trusted.MirSemantics.getElem? mid dst = some (.immediate none))
    (store : Trusted.MirSemantics.setElem? mid dst (.immediate (some (scalarNatVal w false result))) = some ls') :
    evalStep (bodyProg body) 0 (mkState block i ls) =
      .step (mkState block (i+1) ls') := by
  rw [shape]
  unfold evalStatement
  dsimp only [frameAt]
  rw [ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl, ty]
  dsimp only
  rw [eval]
  dsimp only
  unfold writePlace scalarNatVal
  rw [checkVal_scalar_of_toNat_lt (s := false) (fits ok), ite_bool_false (b := !true) rfl, available]
  dsimp only
  unfold scalarNatVal at store
  rw [store]
  rfl

private theorem masked {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    evalBinOp .bitAnd (u32Val x) (u32Val y) = .ok (u32Val (Nat.land x y)) := by
  unfold u32Val scalarNatVal
  rw [evalBinOp_bitAnd_eq _ _ _ _ (toNat_ofNat_lt_u32 hx) (toNat_ofNat_lt_u32 hy),
      toNat_ofNat_u32 hx, toNat_ofNat_u32 hy,
      truncateBits_u32_ofNat (Nat.lt_of_le_of_lt (land_le_left x y) hx)]

private theorem unsigned {v : Val} {w : IntWidth} (h : checkVal v (.int w false) = true) :
    ∃ n, n < intWidthModulus w ∧ v = scalarNatVal w false n := by
  let ⟨bits,eq,canon⟩ := checkVal_int_iff.mp h
  subst eq
  have bound := Nat.mod_lt bits.toNat (intWidth_modulus_pos w)
  change Nat.mod bits.toNat (intWidthModulus w) < _ at bound
  rw [← toNat_truncateBits, canon] at bound
  exact ⟨bits.toNat,bound,congrArg (fun b => Val.scalar ⟨w,false,b⟩)
    (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt).symm)⟩

private theorem arg {vs : List Val} {rest : List MirTy}
    (ok : checkArgsMatch vs (u32Ty :: rest) = true) :
    ∃ n tail, n < 2^32 ∧ vs = u32Val n :: tail ∧ checkArgsMatch tail rest = true := by
  let ⟨x,tail,eq,h,more⟩ := checkArgsMatch_cons_iff.mp ok
  let ⟨n,hn,value⟩ := unsigned h
  subst eq; subst value
  exact ⟨n,tail,hn,rfl,more⟩

private theorem pushArg {vs : List Val} {rest : List MirTy} {x : Nat} (hx : x < 2^32)
    (ok : checkArgsMatch vs rest = true) :
    checkArgsMatch (u32Val x :: vs) (u32Ty :: rest) = true :=
  checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_u32Val hx,ok⟩

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

private theorem compare (x y : BitVec 64) :
    evalBinOp .le (word x) (word y) = .ok (.bool (gate x.toNat y.toNat)) := by
  have fit (k : BitVec 64) : (bvZeroExtend 128 k).toNat < intWidthModulus .i64 := by
    rw [bvZeroExtend_128_toNat]
    exact k.isLt
  unfold word gate
  rw [(evalBinOp_cmp_eq .i64 false _ _).2.2.2.1,
      decodeScalar_unsigned_of_lt (fit x), decodeScalar_unsigned_of_lt (fit y),
      bvZeroExtend_128_toNat,bvZeroExtend_128_toNat]
  exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_decide.mpr Int.ofNat_le)

private theorem assignBool {body : Body} {i : Nat} {ls ls' : List LocalSlot} {result : Bool} (rv : Rvalue)
    (mid : List LocalSlot)
    (shape : evalStep (bodyProg body) 0 (mkState 0 i ls) =
      attachCallers [] (evalStatement body (frameAt 0 i ls)
        entryMemory ⟨[]⟩ (.assign ⟨0, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? body.locals 0 = some .bool)
    (ev : evalRvalue body.locals ls entryMemory .bool rv =
      .ok (.bool result,mid,entryMemory))
    (done : writePlace mid entryMemory 0 .bool (.bool result) =
      .ok (ls',entryMemory)) :
    evalStep (bodyProg body) 0 (mkState 0 i ls) =
      .step (mkState 0 (i+1) ls') := by
  rw [shape]
  unfold evalStatement
  dsimp only [frameAt]
  rw [ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl]
  rw [ty]
  dsimp only
  rw [ev]
  dsimp only
  rw [done]
  rfl

private theorem runAdmit (x y : BitVec 64) :
    Executes Captured.body_2
      (mkState 0 0 (initLocalsLoop Captured.body_2
        [word x,word y] 0 Captured.body_2.locals))
      (.bool (gate x.toNat y.toNat)) := by
  let v := fun x => LocalSlot.immediate (some (word x))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let z := LocalSlot.immediate (some (.bool (gate x.toNat y.toNat)))
  let ls := fun slots => [u,v x,v y] ++ slots
  let state := fun i slots => mkState 0 i (ls slots)
  let done := fun i slots => mkState 0 i ([z,v x,v y] ++ slots)
  refine .next (next := state 1 [u,d]) rfl ?_
  refine .next (next := state 2 [v x,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 3 [v x,u]) rfl ?_
  refine .next (next := state 4 [v x,v y]) (step_u64Use y rfl rfl) ?_
  refine .next (next := done 5 [u,u])
    (assignBool (result := gate x.toNat y.toNat) (.binaryOp .le (.move ⟨3,[]⟩) (.move ⟨4,[]⟩))
      (ls [u,u]) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,v y]) (m₁ := entryMemory) rfl rfl (compare x y)) rfl) ?_
  refine .next (next := done 6 [u,d]) rfl ?_
  exact .next (next := done 7 [d,d]) rfl (.ret rfl)

private theorem singleBit (k : Nat) : 2^(k%32) < 2^32 := by
  have low := Nat.mod_lt k (by decide : 0 < 32)
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) low)
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

private theorem shiftOne {k : Nat} (hk : k < 2^32) :
    evalBinOp .shl (u32Val 1) (u32Val k) = .ok (u32Val (2^(k%32))) := by
  unfold u32Val scalarNatVal
  rw [evalBinOp_shl_unsigned_eq .i32 .i32 (toNat_ofNat_lt_u32 (by decide)) (toNat_ofNat_lt_u32 hk),
      toNat_ofNat_u32 (by decide : 1 < 2^32),toNat_ofNat_u32 hk]
  change Except.ok (Val.scalar ⟨.i32,false,BitVec.ofNat 128 ((1 <<< (k%32)) % 2^32)⟩) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (singleBit k)]

private theorem joined {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    evalBinOp .bitOr (u32Val x) (u32Val y) = .ok (u32Val (Nat.lor x y)) := by
  unfold u32Val scalarNatVal
  rw [evalBinOp_bitOr_eq _ _ _ _ (toNat_ofNat_lt_u32 hx) (toNat_ofNat_lt_u32 hy),
      toNat_ofNat_u32 hx, toNat_ofNat_u32 hy, truncateBits_u32_ofNat (lor_lt_two_pow hx hy)]

private theorem checkBit {x : Nat} (hx : x < 2^32) (k : Nat) :
    evalBinOp .ne (u32Val (Nat.land x (2^k))) (u32Val 0) = .ok (.bool (x.testBit k)) := by
  have bound := Nat.lt_of_le_of_lt (land_le_left x (2^k)) hx
  unfold u32Val scalarNatVal
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.1,
    decodeScalar_unsigned_of_lt (toNat_ofNat_lt_u32 bound),
    decodeScalar_unsigned_of_lt (toNat_ofNat_lt_u32 (by decide)),
    toNat_ofNat_u32 bound,toNat_ofNat_u32 (by decide : 0 < 2^32)]
  apply congrArg (fun val => Except.ok (Val.bool val))
  cases h : x.testBit k with
  | false => exact bne_eq_false_iff_eq.mpr (Int.ofNat_inj.mpr ((test x k).mpr h))
  | true =>
    apply bne_iff_ne.mpr
    intro eq
    have clear := (test x k).mp (Int.ofNat_inj.mp eq)
    rw [h] at clear
    cases clear

private theorem runAttempt {m k : Nat} (hm : m < 2^32) (hk : k < 2^32) :
    Executes Captured.body_0 (mkState 0 0 (initLocalsLoop Captured.body_0
      [u32Val m,u32Val k] 0 Captured.body_0.locals)) (.bool (m.testBit (k%32))) := by
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let v := u32Slot
  let bit := 2^(k%32)
  let value := Nat.land m bit
  let ls := fun tail => [u,v m,v k] ++ tail
  let state := fun i tail => mkState 0 i (ls tail)
  let result := LocalSlot.immediate (some (.bool (m.testBit (k%32))))
  let done := fun i tail => mkState 0 i ([result,v m,v k] ++ tail)
  refine .next (next := state 1 [u,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,v m,d,d,d])
    (put (w := .i32) 4 (.use (.copy ⟨1,[]⟩)) (ls [u,u,d,d,d]) hm rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 4 [u,v m,u,d,d]) rfl ?_
  refine .next (next := state 5 [u,v m,u,u,d]) rfl ?_
  refine .next (next := state 6 [u,v m,u,v 1,d]) rfl ?_
  refine .next (next := state 7 [u,v m,u,v 1,u]) rfl ?_
  refine .next (next := state 8 [u,v m,u,v 1,v k])
    (put (w := .i32) 7 (.use (.copy ⟨2,[]⟩)) (ls [u,v m,u,v 1,u]) hk rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 9 [u,v m,v bit,u,u])
    (put (w := .i32) 5 (.binaryOp .shl (.move ⟨6,[]⟩) (.move ⟨7,[]⟩))
      (ls [u,v m,u,u,u]) (singleBit k) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,v m,u,u,v k]) (m₁ := entryMemory)
        rfl rfl (shiftOne hk)) rfl rfl) ?_
  refine .next (next := state 10 [u,v m,v bit,u,d]) rfl ?_
  refine .next (next := state 11 [u,v m,v bit,d,d]) rfl ?_
  refine .next (next := state 12 [v value,u,u,d,d])
    (put (w := .i32) 3 (.binaryOp .bitAnd (.move ⟨4,[]⟩) (.move ⟨5,[]⟩))
      (ls [u,u,u,d,d]) (Nat.lt_of_le_of_lt (land_le_left m bit) hm) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,u,v bit,d,d]) (m₁ := entryMemory)
        rfl rfl (masked hm (singleBit k))) rfl rfl) ?_
  refine .next (next := state 13 [v value,u,d,d,d]) rfl ?_
  refine .next (next := state 14 [v value,d,d,d,d]) rfl ?_
  refine .next (next := done 15 [u,d,d,d,d])
    (assignBool (result := m.testBit (k%32))
      (.binaryOp .ne (.move ⟨3,[]⟩) (.constant ⟨u32Ty,.scalar (BitVec.ofNat 128 0)⟩))
      (ls [u,d,d,d,d]) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,d,d,d,d]) (m₁ := entryMemory)
        rfl rfl (checkBit hm (k%32))) rfl) ?_
  exact .next (next := done 16 [d,d,d,d,d]) rfl (.ret rfl)

private theorem runMark {m k : Nat} (hm : m < 2^32) (hk : k < 2^32) :
    Executes Captured.body_1 (mkState 0 0 (initLocalsLoop Captured.body_1
      [u32Val m,u32Val k] 0 Captured.body_1.locals)) (u32Val (Nat.lor m (2^(k%32)))) := by
  let d := LocalSlot.dead
  let u := LocalSlot.immediate none
  let v := u32Slot
  let bit := 2^(k%32)
  let ls := fun tail => [u,v m,v k] ++ tail
  let state := fun i tail => mkState 0 i (ls tail)
  let done := fun i tail => mkState 0 i ([v (Nat.lor m bit),v m,v k] ++ tail)
  refine .next (next := state 1 [u,d,d,d]) rfl ?_
  refine .next (next := state 2 [v m,d,d,d])
    (put (w := .i32) 3 (.use (.copy ⟨1,[]⟩)) (ls [u,d,d,d]) hm rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 3 [v m,u,d,d]) rfl ?_
  refine .next (next := state 4 [v m,u,u,d]) rfl ?_
  refine .next (next := state 5 [v m,u,v 1,d]) rfl ?_
  refine .next (next := state 6 [v m,u,v 1,u]) rfl ?_
  refine .next (next := state 7 [v m,u,v 1,v k])
    (put (w := .i32) 6 (.use (.copy ⟨2,[]⟩)) (ls [v m,u,v 1,u]) hk rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 8 [v m,v bit,u,u])
    (put (w := .i32) 4 (.binaryOp .shl (.move ⟨5,[]⟩) (.move ⟨6,[]⟩))
      (ls [v m,u,u,u]) (singleBit k) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [v m,u,u,v k]) (m₁ := entryMemory)
        rfl rfl (shiftOne hk)) rfl rfl) ?_
  refine .next (next := state 9 [v m,v bit,u,d]) rfl ?_
  refine .next (next := state 10 [v m,v bit,d,d]) rfl ?_
  refine .next (next := done 11 [u,u,d,d])
    (put (w := .i32) 0 (.binaryOp .bitOr (.move ⟨3,[]⟩) (.move ⟨4,[]⟩))
      (ls [u,u,d,d]) (lor_lt_two_pow hm (singleBit k)) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,v bit,d,d]) (m₁ := entryMemory)
        rfl rfl (joined hm (singleBit k))) rfl rfl) ?_
  refine .next (next := done 12 [u,d,d,d]) rfl ?_
  exact .next (next := done 13 [d,d,d,d]) rfl (.ret rfl)

private theorem arguments (vs : List Val) (valid : checkArgsMatch vs [u32Ty,u32Ty] = true) :
    ∃ m k, m < 2^32 ∧ k < 2^32 ∧ vs = [u32Val m,u32Val k] := by
  let ⟨m,tail,hm,eq,more⟩ := arg valid
  let ⟨k,rest,hk,eq',last⟩ := arg more
  rw [eq,eq',checkArgsMatch_nil_iff.mp last]
  exact ⟨_,_,hm,hk,rfl⟩

theorem verify : Expected.claim := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,correct,audit,attempts,?_,?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      let ⟨m,k,hm,hk,eq⟩ := arguments vs valid
      rw [eq]
      exact executes_safe (runAttempt hm hk)
    | succ i =>
      cases i with
      | zero =>
        injection found with hb
        subst body
        refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
        let ⟨m,k,hm,hk,eq⟩ := arguments vs valid
        rw [eq]
        exact executes_safe (runMark hm hk)
      | succ j =>
        cases j with
        | succ _ => cases found
        | zero =>
          injection found with hb
          subst body
          refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
          change checkArgsMatch vs [.int .i64 false,.int .i64 false] = true at valid
          let ⟨x,xs,hx,ax,tx⟩ := checkArgsMatch_cons_iff.mp valid
          let ⟨y,ys,hy,ay,ty⟩ := checkArgsMatch_cons_iff.mp tx
          subst hx; subst hy
          let ⟨a,ea⟩ := as_word ax
          let ⟨b,eb⟩ := as_word ay
          subst ea; subst eb
          rw [checkArgsMatch_nil_iff.mp ty]
          exact executes_safe (runAdmit a b)
  · intro m k hm hk
    have argOk : k < 2^32 := Nat.lt_trans hk (by decide)
    have valid : checkArgsMatch [u32Val m,u32Val k] [u32Ty,u32Ty] = true :=
      pushArg hm (pushArg argOk rfl)
    have read := runAttempt hm argOk
    have write := runMark hm argOk
    rw [Nat.mod_eq_of_lt hk] at read write
    exact ⟨behavior_of_returns rfl rfl valid (executes_returns read),
      behavior_of_returns rfl rfl valid (executes_returns write)⟩
  · intro a b
    refine behavior_of_returns rfl rfl ?_ (executes_returns (runAdmit a b))
    change checkArgsMatch [word a,word b] [.int .i64 false,.int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_u64_bvZeroExtend a,?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_u64_bvZeroExtend b,rfl⟩

end Proof
