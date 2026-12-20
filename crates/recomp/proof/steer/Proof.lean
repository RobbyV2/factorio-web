prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Anneal.LoopInv Spec

private theorem sqMono {a b : Nat} (h : a ≤ b) : sq a ≤ sq b :=
  Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ h)

private theorem caps (a : Axis) : 32767 ≤ cap a ∧ cap a ≤ 32768 := by
  unfold cap
  cases a.neg <;> decide

private theorem small (a : Axis) (h : a.mag < 32767) : clip a = a.mag := by
  unfold clip
  rw [ite_eq_left (Nat.lt_of_lt_of_le h (caps a).1)]

private theorem large (a : Axis) (h : 32767 ≤ a.mag) : 32767 ≤ clip a := by
  unfold clip
  cases Nat.lt_or_ge a.mag (cap a) with
  | inl lt => rw [ite_eq_left lt]; exact h
  | inr ge => rw [ite_eq_right (Nat.not_lt_of_ge ge)]; exact (caps a).1

private theorem bounded (a : Axis) : clip a ≤ 32768 := by
  unfold clip
  cases Nat.lt_or_ge a.mag (cap a) with
  | inl lt => rw [ite_eq_left lt]; exact Nat.le_trans (Nat.le_of_lt lt) (caps a).2
  | inr ge => rw [ite_eq_right (Nat.not_lt_of_ge ge)]; exact (caps a).2

private theorem sat (r : Rounding) {a b : Nat} (h : a ≤ ceiling) (big : a ≤ b) :
    a ≤ r.op b := by
  have fixed := r.exact a (Nat.le_trans h (by decide))
  exact fixed ▸ r.mono _ _ big

private theorem distances : guardLaw := by
  intro r x y t ht
  have safe : sq (clip x) + sq (clip y) < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (sqMono (bounded x)) (sqMono (bounded y))) (by decide)
  unfold dot
  rw [Nat.mod_eq_of_lt safe]
  refine ⟨safe,?_⟩
  have edge : t ≤ sq 32767 := Nat.le_trans ht (by decide)
  unfold reject norm
  cases Nat.lt_or_ge x.mag 32767 with
  | inr big =>
    have a := Nat.le_trans edge (sqMono (large x big))
    have b := sat r ht (Nat.le_trans edge (sqMono big))
    rw [decide_eq_true (Nat.le_trans a (Nat.le_add_right _ _)),
      decide_eq_true (sat r ht (Nat.le_trans b (Nat.le_add_right _ _)))]
  | inl low =>
    cases Nat.lt_or_ge y.mag 32767 with
    | inr big =>
      have a := Nat.le_trans edge (sqMono (large y big))
      have b := sat r ht (Nat.le_trans edge (sqMono big))
      rw [decide_eq_true (Nat.le_trans a (Nat.le_add_left _ _)),
        decide_eq_true (sat r ht (Nat.le_trans b (Nat.le_add_left _ _)))]
    | inl shy =>
      have a := sqMono (Nat.le_of_lt low)
      have b := sqMono (Nat.le_of_lt shy)
      rw [small x low,small y shy,r.exact _ (Nat.le_trans a (by decide)),
        r.exact _ (Nat.le_trans b (by decide)),
        r.exact _ (Nat.le_trans (Nat.add_le_add a b) (by decide))]

private theorem restored (r : Rounding) (s : Registers) (p : Sample)
    (h : exactScale p = true) :
    flush r s (some ⟨p.item,p.x,p.y⟩) = publish r p := by
  unfold exactScale at h
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  unfold publish
  rw [h.1,h.2]
  rfl

private theorem steps (r : Rounding) (s : Registers) (t : Nat) (ok : t ≤ ceiling)
    (xs : List Read) : ∀ h, batch r t s xs h = scalar r t xs (flush r s h) := by
  induction xs with
  | nil => intro h; rfl
  | cons e tail ih =>
    intro h
    cases e with
    | stop _ => rfl
    | slot p =>
      let q := Read.slot p
      let z := stopAt q (flush r s h)
      change (if exactScale p && reject t (dot p.x p.y)
        then push q (batch r t s tail (some ⟨p.item,p.x,p.y⟩)) else z) =
        (if exactScale p && reject t (norm r p.x p.y)
        then push q (scalar r t tail (publish r p)) else z)
      rw [(distances r p.x p.y t ok).2]
      cases Decidable.em ((exactScale p && reject t (norm r p.x p.y)) = true) with
      | inl go =>
        rw [ite_eq_left go,ite_eq_left go,ih,restored r s p ((bool_and_iff _ _).mp go).1]
      | inr no => rw [ite_eq_right no,ite_eq_right no]

private theorem runs : guardLaw ∧ runLaw := by
  exact ⟨distances,fun r t s xs ok => steps r s t ok xs none⟩

private noncomputable def unsigned (x : Word) :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩
private theorem decode (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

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

private theorem valid (x : Word) : checkVal (word x) (.int .i64 false) = true := by
  apply checkVal_scalar_of_toNat_lt
  rw [bvZeroExtend_128_toNat]
  exact x.isLt

private theorem cmp (x y : Word) :
    evalBinOp .le (word x) (word y) = .ok (.bool (reject x.toNat y.toNat)) := by
  have eq : decide (unsigned x ≤ unsigned y) = reject x.toNat y.toNat := by
    have same (a b : Bool) : (a = true ↔ b = true) → a = b := by cases a <;> cases b <;> decide
    apply same
    unfold reject
    rw [decode,decode,decide_eq_true_eq,decide_eq_true_eq,int_ofNat_le_iff]
  rw [← eq]
  unfold word unsigned
  exact (evalBinOp_cmp_eq .i64 false (bvZeroExtend 128 x) (bvZeroExtend 128 y)).2.2.2.1

private theorem run (x y : Word) :
    Executes Captured.body_0 (mkState 0 0 (initLocalsLoop Captured.body_0
      [word x,word y] 0 Captured.body_0.locals)) (.bool (reject x.toNat y.toNat)) := by
  let d := LocalSlot.dead
  let u := LocalSlot.immediate none
  let w := fun n => LocalSlot.immediate (some (word n))
  let z := LocalSlot.immediate (some (.bool (reject x.toNat y.toNat)))
  let ls := fun tail => [u,w x,w y] ++ tail
  let state := fun i tail => mkState 0 i (ls tail)
  let done := fun i tail => mkState 0 i ([z,w x,w y] ++ tail)
  refine .next (next := state 1 [u,d]) rfl ?_
  refine .next (next := state 2 [w x,d])
    (assign 3 (.use (.copy ⟨1,[]⟩)) (ls [u,d]) (valid x) rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 3 [w x,u]) rfl ?_
  refine .next (next := state 4 [w x,w y])
    (assign 4 (.use (.copy ⟨2,[]⟩)) (ls [w x,u]) (valid y) rfl rfl rfl rfl rfl) ?_
  refine .next (next := done 5 [u,u])
    (assign 0 (.binaryOp .le (.move ⟨3,[]⟩) (.move ⟨4,[]⟩))
      (ls [u,u]) (checkVal_bool_iff.mpr ⟨reject x.toNat y.toNat,rfl⟩) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,w y]) (m₁ := entryMemory) rfl rfl
        (cmp x y)) rfl rfl) ?_
  refine .next (next := done 6 [u,d]) rfl ?_
  exact .next (next := done 7 [d,d]) rfl (.ret rfl)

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
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run x r))
    change checkArgsMatch [word x, word r] [.int .i64 false, .int .i64 false] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, valid x, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, valid r, rfl⟩

end Proof
