prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas
import Anneal.LinearArith

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Anneal.LoopInv Spec

private theorem guard {x b : Nat} (h : Spec.guard (value x + 64) (value b) = true) :
    x + 64 ≤ b := by
  open Anneal.LinearArith in
  have cmp := (intBalance_le
    (intBalance_add (Anneal.LinearArith.intBalance_subNatNat x 2147483648)
      (Anneal.LinearArith.intBalance_ofNat 64))
    (Anneal.LinearArith.intBalance_subNatNat b 2147483648)).mp (of_decide_eq_true h)
  exact Nat.le_of_add_le_add_right cmp

private theorem bias (x d : Nat) : bits (add x d) = add (bits x) d := by
  unfold bits add
  rw [nat_hmod_add_mod, nat_hmod_add_mod, Nat.add_right_comm]

private theorem undo {a n m : Nat} (ha : a ≤ m) (hn : n < m) :
    ((a+n)%m + (m-a)) % m = n := by
  rw [nat_hmod_add_mod,Nat.add_right_comm,Nat.add_sub_of_le ha,
      Nat.add_mod_left,Nat.mod_eq_of_lt hn]

private theorem bounds (w : Input) :
    cutoff w ≤ edge w ∧ cutoff w ≤ untilStop w ∧ cutoff w < N := by
  have h : untilStop w < N := Nat.mod_lt _ (by decide)
  unfold cutoff
  cases Nat.lt_or_ge (edge w) (untilStop w) with
  | inl lt => rw [ite_eq_left lt]; exact ⟨Nat.le_refl _,Nat.le_of_lt lt,Nat.lt_trans lt h⟩
  | inr le => rw [ite_eq_right (Nat.not_lt_of_ge le)]; exact ⟨le,Nat.le_refl _,h⟩

private theorem before {w : Input} {n : Nat} (h : n < cutoff w) :
    add (logical w n) 1 ≠ w.stop.val := by
  intro eq
  have lt := Nat.lt_of_lt_of_le h (bounds w).2.1
  apply Nat.ne_of_gt lt
  unfold untilStop
  unfold logical add at eq
  rw [nat_hmod_add_mod,Nat.add_right_comm] at eq
  rw [← eq,undo w.index.isLt (Nat.lt_trans h (bounds w).2.2)]

private theorem finalSlot (w : Input) (y : Nat) : terminal w (cutoff w) y := by
  intro _
  unfold cutoff
  cases Nat.lt_or_ge (edge w) (untilStop w) with
  | inl lt =>
    rw [ite_eq_left lt]
    let r := add w.head.val w.index.val
    let z := if r < w.cap.val then w.cap.val else N
    have bound : r < z ∧ z ≤ N ∧ (z = w.cap.val ∨ z = N) := by
      unfold z
      cases Nat.lt_or_ge r w.cap.val with
      | inl lt =>
        rw [ite_eq_left lt]
        exact ⟨lt,Nat.le_of_lt w.cap.isLt,.inl rfl⟩
      | inr le =>
        rw [ite_eq_right (Nat.not_lt_of_ge le)]
        exact ⟨Nat.mod_lt _ (by decide),Nat.le_refl _,.inr rfl⟩
    have endAt : r + edge w + 1 = z := by
      rw [Nat.add_right_comm]
      exact Nat.add_sub_of_le bound.1
    have fit : r + edge w < N := Nat.le_trans (Nat.le_of_eq endAt) bound.2.1
    right
    unfold raw logical add
    rw [nat_add_hmod_mod,← Nat.add_assoc,← nat_hmod_add_mod]
    change (r+edge w)%N + 1 = w.cap.val ∨ (r+edge w)%N + 1 = N
    rw [Nat.mod_eq_of_lt fit,endAt]
    exact bound.2.2
  | inr le =>
    rw [ite_eq_right (Nat.not_lt_of_ge le)]
    left
    unfold logical add untilStop
    rw [nat_hmod_add_mod,Nat.add_right_comm w.index.val,
      nat_add_hmod_mod,Nat.add_left_comm,Nat.add_sub_of_le w.index.isLt,
      Nat.add_mod_right,Nat.mod_eq_of_lt w.stop.isLt]

private theorem contiguous (w : Input) (n : Nat) (h : n ≤ cutoff w) :
    physical w n = first w + n ∧ first w + n < N := by
  let r := add w.head.val w.index.val
  have off : n ≤ (if r < w.cap.val then w.cap.val else N) - (r+1) :=
    Nat.le_trans h (bounds w).1
  have space : r+n < (if r < w.cap.val then w.cap.val else N) := by
    have fit : r+1 ≤ (if r < w.cap.val then w.cap.val else N) := by
      cases Nat.lt_or_ge r w.cap.val with
      | inl lt => rw [ite_eq_left lt]; exact lt
      | inr le => rw [ite_eq_right (Nat.not_lt_of_ge le)]; exact Nat.mod_lt _ (by decide)
    have room := Nat.add_le_add_left off (r+1)
    rw [Nat.add_sub_of_le fit,Nat.add_right_comm] at room
    exact room
  have upper : r+n < N := by
    cases Nat.lt_or_ge r w.cap.val with
    | inl lt => rw [ite_eq_left lt] at space; exact Nat.lt_trans space w.cap.isLt
    | inr le => rw [ite_eq_right (Nat.not_lt_of_ge le)] at space; exact space
  have coord : raw w n = r+n := by
    unfold raw logical add
    rw [nat_add_hmod_mod,← Nat.add_assoc,← nat_hmod_add_mod]
    exact Nat.mod_eq_of_lt upper
  unfold physical first
  rw [coord]
  change (r+n) - (if r+n < w.cap.val then 0 else w.cap.val) =
    (if r < w.cap.val then r else r-w.cap.val) + n ∧
    (if r < w.cap.val then r else r-w.cap.val) + n < N
  cases Nat.lt_or_ge r w.cap.val with
  | inl lt =>
    rw [ite_eq_left lt] at space
    rw [ite_eq_left lt,ite_eq_left space]
    exact ⟨rfl,upper⟩
  | inr le =>
    rw [ite_eq_right (Nat.not_lt_of_ge le),
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_add_right r n))),
      Nat.add_comm r n,Nat.add_sub_assoc le,Nat.add_comm n]
    exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ _) _) upper⟩

private def cursor (w : Input) (n : Nat) := (beginPtr w + 32*n) % M
private theorem addressEq {w : Input} {n : Nat} (h : n ≤ cutoff w) :
    cursor w n = address w n := by
  unfold cursor beginPtr address
  rw [nat_hmod_add_mod, (contiguous w n h).1, Nat.mul_add, Nat.add_assoc]

private theorem shift (w : Input) (n : Nat) : (cursor w n + 32)%M = cursor w (n+1) := by
  unfold cursor
  rw [nat_hmod_add_mod,Nat.mul_succ,Nat.add_assoc]

private theorem stride {w : Input} {n : Nat} (h : n ≤ cutoff w) :
    32*n < M := Nat.lt_trans
  (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h (bounds w).2.2) (by decide))
  (by decide : 32*N < M)

private theorem offset {w : Input} {n : Nat} (h : n ≤ cutoff w) :
    distance (cursor w n) (beginPtr w) / 32 = n := by
  unfold distance cursor
  rw [undo (Nat.le_of_lt (show beginPtr w < M from Nat.mod_lt _ (by decide))) (stride h),
      Nat.mul_div_cancel_left _ (by decide)]

private theorem restored {w : Input} {n : Nat} (h : n ≤ cutoff w) (x : Nat) (d : U32) :
    recover w (cursor w n) x d = ⟨d.val,bits x,physical w n,add (bits x) 64,
      logical w n,add (bits x) d.val⟩ := by
  unfold recover
  rw [offset h]
  dsimp only
  rw [(contiguous w n h).1,bias,bias]
  exact congrArg (fun k => Live.mk d.val (bits x) k (add (bits x) 64) (logical w n)
    (add (bits x) d.val)) (Nat.mod_eq_of_lt (contiguous w n h).2)

private theorem groupFits {w : Input} {n k : Nat} (h : n+k ≤ cutoff w) :
    n + group w (cursor w n) k ≤ cutoff w := by
  unfold group
  cases Nat.decEq k 0 with
  | isFalse ne => rw [ite_eq_right ne]; exact h
  | isTrue zero =>
    rw [ite_eq_left zero]
    subst k
    change n ≤ cutoff w at h
    let m := cutoff w - n
    have span : (cursor w n + 32*m)%M = lastPtr w := by
      unfold cursor lastPtr
      rw [nat_hmod_add_mod,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le h]
    have small : 32*m < M := stride (w := w) (Nat.sub_le _ _)
    have d : distance (lastPtr w) (cursor w n) = 32*m := by
      unfold distance
      rw [← span,undo (Nat.le_of_lt (show cursor w n < M from Nat.mod_lt _ (by decide))) small]
    rw [d]
    cases Nat.lt_or_ge (32*m) 128 with
    | inl lt => rw [ite_eq_right (Nat.not_le_of_gt lt)]; exact h
    | inr ge =>
      rw [ite_eq_left ge]
      have four : 4 ≤ m := Nat.le_of_not_gt
        (fun lt => Nat.not_lt_of_ge ge (Nat.mul_lt_mul_of_pos_left lt (by decide)))
      have room := Nat.add_le_add_left four n
      rw [show n+m = cutoff w from Nat.add_sub_of_le h] at room
      exact room

private theorem loop (w : Input) (fuel : Nat) :
    ∀ n x k, n+k ≤ cutoff w → cutoff w < n+fuel → x+64 ≤ w.bound.val →
      ∃ t, batch w fuel n (cursor w n) x k = some t ∧ Walk w n x t := by
  induction fuel with
  | zero =>
    intro n x k room fuel _
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) room) fuel).elim
  | succ f ih =>
    intro n x k room fuel fits
    have pos := Nat.le_trans (Nat.le_add_right n k) room
    have ok : add x 64 ≤ w.bound.val := Nat.le_trans (Nat.mod_le _ _) fits
    let p := cursor w n
    let g := group w p k
    have here : p = address w n := addressEq pos
    change ∃ t, slot w (batch w f) n p x k = some t ∧ Walk w n x t
    unfold slot
    cases read : w.read n p with
    | none =>
      refine ⟨⟨[p],none⟩,rfl,?_⟩
      rw [here] at read ⊢
      exact .fault n x read
    | some d =>
      have scalar : w.read n (address w n) = some d := by rw [← here]; exact read
      let y := add x d.val
      change ∃ t, (if y ≤ w.bound.val - 64 ∧ (g ≠ 0 ∨ p ≠ lastPtr w) then
          (batch w f (n+1) ((p+32)%M) y (g-1)).map (prepend p)
        else some ⟨[p],some (recover w p x d)⟩) = some t ∧ Walk w n x t
      cases Decidable.em (y ≤ w.bound.val - 64 ∧ (g ≠ 0 ∨ p ≠ lastPtr w)) with
      | inr halt =>
        have endAt : terminal w n y := by
          intro fit
          have last : p = lastPtr w := Decidable.byContradiction
            (fun ne => halt ⟨Nat.le_sub_of_add_le fit,.inr ne⟩)
          have same : n = cutoff w := by
            have a := offset pos
            rw [show cursor w n = cursor w (cutoff w) from last, offset (Nat.le_refl _)] at a
            exact a.symm
          rw [same]
          exact finalSlot w y fit
        rw [ite_eq_right halt,restored pos]
        rw [here]
        exact ⟨_,rfl,.done n x d scalar ok endAt⟩
      | inl more =>
        have free : n + g ≤ cutoff w := groupFits room
        have step : n < cutoff w := by
          cases more.2 with
          | inl remaining =>
            exact Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left (Nat.pos_of_ne_zero remaining) n) free
          | inr apart =>
            exact Nat.lt_of_le_of_ne pos
              (fun eq => apart (congrArg (cursor w) eq))
        have safe : n+1+(g-1) ≤ cutoff w := by
          cases Nat.decEq g 0 with
          | isTrue zero => rw [zero]; exact step
          | isFalse ne =>
            rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.pos_of_ne_zero ne)]
            exact free
        have le : y+64 ≤ w.bound.val := by
          have h := Nat.add_le_add_right more.1 64
          rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 64 x) fits)] at h
          exact h
        rw [← Nat.add_assoc, Nat.add_right_comm n f 1] at fuel
        let ⟨t,run,walk⟩ := ih (n+1) y (g-1) safe fuel le
        rw [ite_eq_left more,shift w n,run,here]
        exact ⟨_,rfl,.move n x d t scalar ok (Nat.le_trans (Nat.le_add_right _ _) le)
          (before step) walk⟩

private theorem runs : runLaw := by
  intro w x h
  have ok := guard h
  have atStart : cursor w 0 = beginPtr w :=
    Nat.mod_eq_of_lt (show beginPtr w < M from Nat.mod_lt _ (by decide))
  have fuel : cutoff w < 0 + (cutoff w+1) := by rw [Nat.zero_add]; exact Nat.lt_succ_self _
  have run := loop w (cutoff w+1) 0 x.val 0 (Nat.zero_le _) fuel ok
  rw [atStart] at run
  exact ⟨Nat.le_trans (Nat.le_add_left 64 x.val) ok, run⟩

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

private theorem valid (x : Word) : checkVal (word x) (.int .i64 true) = true := by
  apply checkVal_scalar_of_toNat_lt
  rw [bvZeroExtend_128_toNat]
  exact x.isLt

private theorem cmp (x y : Word) :
    evalBinOp .le (word x) (word y) = .ok (.bool (Spec.guard (signed x) (signed y))) := by
  unfold word Spec.guard signed
  exact (evalBinOp_cmp_eq .i64 true (bvZeroExtend 128 x) (bvZeroExtend 128 y)).2.2.2.1

private theorem run (x y : Word) :
    Executes Captured.body_0 (mkState 0 0 (initLocalsLoop Captured.body_0
      [word x,word y] 0 Captured.body_0.locals)) (.bool (Spec.guard (signed x) (signed y))) := by
  let d := LocalSlot.dead
  let u := LocalSlot.immediate none
  let w := fun n => LocalSlot.immediate (some (word n))
  let z := LocalSlot.immediate (some (.bool (Spec.guard (signed x) (signed y))))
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
      (ls [u,u]) (checkVal_bool_iff.mpr ⟨Spec.guard (signed x) (signed y),rfl⟩) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,w y]) (m₁ := entryMemory) rfl rfl
        (cmp x y)) rfl rfl) ?_
  refine .next (next := done 6 [u,d]) rfl ?_
  exact .next (next := done 7 [d,d]) rfl (.ret rfl)

private theorem as_word {v : Val} (h : checkVal v (.int .i64 true) = true) :
    ∃ x : BitVec 64, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, true, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i64 true, .int .i64 true] = true at valid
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
    change checkArgsMatch [word x, word r] [.int .i64 true, .int .i64 true] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, valid x, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, valid r, rfl⟩

end Proof
