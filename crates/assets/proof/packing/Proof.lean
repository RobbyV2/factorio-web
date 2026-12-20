prelude
import Expected
import Anneal.LoopInv
import Anneal.MirWp.Execution
import Anneal.InitLemmas
import Anneal.NatBitwise

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Anneal.NatBitwise Spec

private def fits (u s l : Nat) := decide (u + s ≤ l)

private theorem advance {a b b' : Cursor} {s l : Nat} {c : Bool}
    (h : before a b) (alt : permitted b b' s l c) :
    before (place fits a s l c) b' := by
  unfold place fits
  refine Decidable.byCases (p := c = false ∧ decide (a.2 + s ≤ l) = true) (fun can => ?_) (fun can => ?_)
  · rw [ite_eq_left can]
    cases alt with
    | inl fresh =>
      rw [fresh]
      exact .inl (Nat.lt_succ_of_le (Or.elim h Nat.le_of_lt (fun eq => Nat.le_of_eq eq.1)))
    | inr append =>
      rw [append.2.2]
      exact Or.imp (fun lt => lt) (fun eq => ⟨eq.1, Nat.add_le_add_right eq.2 _⟩) h
  · rw [ite_eq_right can]
    cases alt with
    | inl fresh =>
      rw [fresh]
      exact Or.imp Nat.succ_lt_succ (fun eq => ⟨congrArg Nat.succ eq.1, Nat.le_refl _⟩) h
    | inr append =>
      rw [append.2.2]
      have lt : a.1 < b.1 := Or.elim h (fun lt => lt) (fun eq =>
        False.elim (can ⟨append.1, decide_eq_true
          (Nat.le_trans (Nat.add_le_add_right eq.2 s) append.2.1)⟩))
      exact Or.elim (Nat.eq_or_lt_of_le lt)
        (fun eq => .inr ⟨eq, Nat.le_add_left s _⟩) Or.inl

private theorem trans {a b c : Cursor} (h : before a b) (g : before b c) : before a c := by
  cases h with
  | inl lt => exact .inl (Nat.lt_of_lt_of_le lt (Or.elim g Nat.le_of_lt (fun eq => Nat.le_of_eq eq.1)))
  | inr eq =>
    cases g with
    | inl lt => exact .inl (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.1) lt)
    | inr e => exact .inr ⟨eq.1.trans e.1, Nat.le_trans eq.2 e.2⟩

private theorem encode (p x : Nat) (fitsOffset : x < 2^32) :
    Nat.lor (Nat.shiftLeft p 32) x = 2^32 * p + x := by
  have disjoint : Nat.land (Nat.shiftLeft p 32) x = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, testBit_shiftLeft, zero_testBit]
    cases Nat.lt_or_ge i 32 with
    | inl low => rw [decide_eq_false (Nat.not_le_of_gt low)]; rfl
    | inr high =>
      rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le fitsOffset (Nat.pow_le_pow_right (by decide) high)),
          Bool.and_false]
  have sum := lor_add_land (Nat.shiftLeft p 32) x
  rw [disjoint, Nat.add_zero] at sum
  rw [sum]
  change (p <<< 32) + x = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm p]

private theorem address {p x : Nat} (pack : p ≤ 2^32) (off : x < 2^32) :
    2^32 * (p-1) + x < 2^64 ∧ (2^32 * (p-1) + x)/2^32 = p-1 ∧
      (2^32 * (p-1) + x)%2^32 = x := by
  have lo : p-1 < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.sub_le_sub_right pack 1) (by decide)
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt off, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt off]
  refine ⟨?_, rfl, rfl⟩
  change x + 2^32 * (p-1) < 2^32 * 2^32
  rw [← Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt off, Nat.zero_add]
  exact lo

private theorem extent {p : Plan} {sizes : Trace} {i : Nat}
    (pos : 0 < (p (i+1)).1) (pack : (p (i+1)).1 ≤ 2^32) (off : (p (i+1)).2 < 2^32) (lo : sizes i ≤ (p (i+1)).2)
    (earlier : ∀ j, j ≤ i → before (p j) ((p (i+1)).1, (p (i+1)).2 - sizes i)) :
    exact p sizes i := by
  have finish := Nat.sub_add_cancel lo
  have start := Nat.lt_of_le_of_lt (Nat.sub_le (p (i+1)).2 (sizes i)) off
  have atStart := address pack start
  unfold exact
  dsimp only
  rw [encode _ _ start]
  refine ⟨earlier, pos, finish, off, atStart.1, atStart.2.1, atStart.2.2, ?_⟩
  intro t ht
  rw [Nat.add_assoc]
  exact address pack (Nat.lt_trans (Nat.add_lt_add_left ht _) (Nat.lt_of_le_of_lt (Nat.le_of_eq finish) off))

private theorem best : optimal fits := by
  intro sizes limits cuts n count first bounds p
  have legalP : legal p sizes limits cuts n := by
    refine ⟨rfl, fun i _ => ?_⟩
    change permitted _ (place fits (p i) (sizes i) (limits i) (cuts i)) _ _ _
    unfold place fits
    refine Decidable.byCases (p := cuts i = false ∧ decide ((p i).2 + sizes i ≤ limits i) = true) (fun take => ?_) (fun take => ?_)
    · rw [ite_eq_left take]
      exact .inr ⟨take.1, of_decide_eq_true take.2, rfl⟩
    · rw [ite_eq_right take]
      exact .inl rfl
  refine ⟨legalP, ?_, ?_⟩
  · have past : ∀ k, k ≤ n → (p k).1 ≤ k ∧ ∀ j, j ≤ k → before (p j) (p k) := by
      intro k
      induction k with
      | zero =>
        refine fun _ => ⟨Nat.le_refl 0, fun j hj => ?_⟩
        rw [Nat.eq_zero_of_le_zero hj]
        exact .inr ⟨rfl, Nat.le_refl _⟩
      | succ k ih =>
        intro h
        have ⟨le, ends⟩ := ih (Nat.le_of_succ_le h)
        have step : (p (k+1)).1 ≤ k+1 ∧ before (p k) (p (k+1)) := by
          cases legalP.2 k h with
          | inl fresh =>
            rw [fresh]
            exact ⟨Nat.succ_le_succ le, .inl (Nat.lt_succ_self _)⟩
          | inr append =>
            rw [append.2.2]
            exact ⟨Nat.le_succ_of_le le, .inr ⟨rfl, Nat.le_add_right _ _⟩⟩
        refine ⟨step.1, fun j hj => ?_⟩
        cases Nat.eq_or_lt_of_le hj with
        | inl eq => rw [eq]; exact .inr ⟨rfl, Nat.le_refl _⟩
        | inr lt => exact trans (ends j (Nat.le_of_lt_succ lt)) step.2
    intro i hi
    have one : (p 1).1 = 1 := by
      change (place fits (0,0) (sizes 0) (limits 0) (cuts 0)).1 = 1
      rw [first]
      rfl
    have h := (past (i+1) hi).2 1 (Nat.succ_le_succ (Nat.zero_le i))
    have positive : 0 < (p (i+1)).1 := by
      change 1 ≤ _
      apply Nat.le_trans (Nat.le_of_eq one.symm)
      exact Or.elim h Nat.le_of_lt (fun eq => Nat.le_of_eq eq.1)
    apply extent positive (Nat.le_trans (past (i+1) hi).1 (Nat.le_trans hi count))
    · cases legalP.2 i hi with
      | inl fresh => rw [fresh]; exact (bounds i hi).1
      | inr append => rw [append.2.2]; exact Nat.lt_of_le_of_lt append.2.1 (bounds i hi).2
    · cases legalP.2 i hi with
      | inl fresh => rw [fresh]; exact Nat.le_refl _
      | inr append => rw [append.2.2]; exact Nat.le_add_left _ _
    · intro j hj
      apply trans ((past i (Nat.le_of_lt hi)).2 j hj)
      cases legalP.2 i hi with
      | inl fresh => rw [fresh]; exact .inl (Nat.lt_succ_self _)
      | inr append =>
        rw [append.2.2]
        exact .inr ⟨rfl, Nat.le_of_eq (Nat.add_sub_cancel _ _).symm⟩
  · intro q alt k
    induction k with
    | zero => intro _; rw [alt.1]; exact .inr ⟨rfl, Nat.le_refl _⟩
    | succ k ih => intro h; exact advance (ih (Nat.le_of_succ_le h)) (alt.2 k h)

private noncomputable def unsigned (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩

private theorem decode (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

private def rest (l x : Word) : Word :=
  .ofFin ⟨l.toNat - x.toNat, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩

private theorem sub (l x : Word) (h : x.toNat ≤ l.toNat) :
    evalBinOp .sub (word l) (word x) = .ok (word (rest l x)) := by
  unfold word
  rw [Anneal.LoopInv.evalBinOp_unsigned_sub]
  apply congrArg (fun bits => Except.ok (Val.scalar ⟨.i64, false, bits⟩))
  apply bitVec_eq_of_toNat_eq
  change (truncateBits .i64 (bvOfInt 128 (unsigned l - unsigned x))).toNat = _
  rw [decode, decode, int_ofNat_sub_of_le h, truncateBits_bvOfInt_ofNat_toNat, bvZeroExtend_128_toNat]
  exact Nat.mod_eq_of_lt (rest l x).isLt

private theorem same {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  cases b : decide p with
  | true => exact (decide_eq_true (h.mp (of_decide_eq_true b))).symm
  | false => exact (decide_eq_false (fun a => of_decide_eq_false b (h.mpr a))).symm

private theorem run (x s l : Word) :
    Executes Captured.body_0 (mkState 0 0
      (initLocalsLoop Captured.body_0 [word x, word s, word l] 0 Captured.body_0.locals))
      (.bool (fits x.toNat s.toNat l.toNat)) := by
  let v := fun y => LocalSlot.immediate (some (word y))
  let b := fun y => LocalSlot.immediate (some (.bool y))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun block i slots => mkState block i ([u, v x, v s, v l] ++ slots)
  let done := fun block i result slots => mkState block i ([b result, v x, v s, v l] ++ slots)
  let test := decide (unsigned x ≤ unsigned l)
  refine .next (next := state 0 1 [u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 0 2 [u,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 0 3 [u,v x,d,d,d,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 0 4 [u,v x,u,d,d,d,d]) rfl ?_
  refine .next (next := state 0 5 [u,v x,v l,d,d,d,d]) (step_u64Use l rfl rfl) ?_
  refine .next (next := state 0 6 [b test,u,u,d,d,d,d]) rfl ?_
  have threshold : test = true ↔ x.toNat ≤ l.toNat := by
    unfold test
    rw [decide_eq_true_eq, decode, decode, int_ofNat_le_iff]
  cases branch : test with
  | false =>
    have no : ¬x.toNat + s.toNat ≤ l.toNat := by
      intro le
      cases branch.symm.trans (threshold.mpr (Nat.le_trans (Nat.le_add_right _ _) le))
    unfold fits
    rw [decide_eq_false no]
    refine .next (next := state 2 0 [u,u,u,d,d,d,d]) rfl ?_
    refine .next (next := state 2 1 [u,u,d,d,d,d,d]) rfl ?_
    refine .next (next := state 2 2 [u,d,d,d,d,d,d]) rfl ?_
    refine .next (next := done 2 3 false [u,d,d,d,d,d,d]) rfl ?_
    refine .next (next := done 3 0 false [u,d,d,d,d,d,d]) rfl ?_
    exact .next (next := done 3 1 false [d,d,d,d,d,d,d]) rfl (.ret rfl)
  | true =>
    have le := threshold.mp branch
    let r := rest l x
    let ok := decide (unsigned s ≤ unsigned r)
    have answer : fits x.toNat s.toNat l.toNat = ok := by
      unfold fits ok
      apply same
      rw [decode, decode, int_ofNat_le_iff]
      change _ ↔ s.toNat ≤ l.toNat - x.toNat
      refine ⟨fun fit => Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact fit), fun fit => ?_⟩
      exact Nat.le_trans (Nat.add_le_add_left fit _) (Nat.le_of_eq (Nat.add_sub_of_le le))
    rw [answer]
    refine .next (next := state 1 0 [u,u,u,d,d,d,d]) rfl ?_
    refine .next (next := state 1 1 [u,u,d,d,d,d,d]) rfl ?_
    refine .next (next := state 1 2 [u,d,d,d,d,d,d]) rfl ?_
    refine .next (next := state 1 3 [u,d,d,u,d,d,d]) rfl ?_
    refine .next (next := state 1 4 [u,d,d,v s,d,d,d]) (step_u64Use s rfl rfl) ?_
    refine .next (next := state 1 5 [u,d,d,v s,u,d,d]) rfl ?_
    refine .next (next := state 1 6 [u,d,d,v s,u,u,d]) rfl ?_
    refine .next (next := state 1 7 [u,d,d,v s,u,v l,d]) (step_u64Use l rfl rfl) ?_
    refine .next (next := state 1 8 [u,d,d,v s,u,v l,u]) rfl ?_
    refine .next (next := state 1 9 [u,d,d,v s,u,v l,v x]) (step_u64Use x rfl rfl) ?_
    have rhs : evalRvalue Captured.body_0.locals ([u,v x,v s,v l] ++ [u,d,d,v s,u,v l,v x])
        entryMemory (.int .i64 false)
        (.binaryOp .sub (.move ⟨9, []⟩) (.move ⟨10, []⟩)) =
        .ok (word r,[u,v x,v s,v l,u,d,d,v s,u,u,u],entryMemory) := by
      change (match evalBinOp .sub (word l) (word x) with
        | .error k => Except.error k
        | .ok y => .ok (y,[u,v x,v s,v l,u,d,d,v s,u,u,u],entryMemory)) = _
      rw [sub l x le]
    dsimp only [Captured.body_0] at rhs
    refine .next (next := state 1 10 [u,d,d,v s,v r,u,u]) ?_ ?_
    · apply step_u64Use r
      · dsimp only [EvalAssignVal, state, mkState, Captured.body_0, Trusted.MirSemantics.getElem?]
        rw [rhs]
        exact rfl
      · dsimp only [EvalAssignWith, state, mkState, Captured.body_0, Trusted.MirSemantics.getElem?]
        rw [rhs]
        exact rfl
    refine .next (next := state 1 11 [u,d,d,v s,v r,u,d]) rfl ?_
    refine .next (next := state 1 12 [u,d,d,v s,v r,d,d]) rfl ?_
    refine .next (next := done 1 13 ok [u,d,d,u,u,d,d]) rfl ?_
    refine .next (next := done 1 14 ok [u,d,d,u,d,d,d]) rfl ?_
    refine .next (next := done 1 15 ok [u,d,d,d,d,d,d]) rfl ?_
    refine .next (next := done 3 0 ok [u,d,d,d,d,d,d]) rfl ?_
    exact .next (next := done 3 1 ok [d,d,d,d,d,d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fits, fun _ _ _ => ⟨of_decide_eq_true, decide_eq_true⟩, best, ?_⟩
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
