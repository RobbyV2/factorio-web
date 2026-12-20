prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas
import Init.Omega
import Init.Data.List.Lemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Anneal.LoopInv Spec

theorem fold (z : Int) (lo : -1073741824 ≤ z) (hi : z ≤ 4294967296) :
    source z = folded z := by
  unfold source folded nearest mag
  split <;> split <;> split <;> split <;> omega

theorem both (n : Int) (lo : 0 ≤ n) (hi : n ≤ 4294967296) :
    (source (n-1073741824), source n) =
      (folded (n-1073741824), mag (n-2147483648) - 1073741824) := by
  rw [fold _ (by omega) (by omega), fold n (by omega) hi]
  have h : mag n = n := by unfold mag; split <;> omega
  unfold folded
  rw [h]

theorem shift {p n : Nat} (pos : n ≠ 0) (h : n.log2 ≤ p) :
    Normal p n n.log2 (n * 2^(p - n.log2)) := by
  have low := Nat.mul_le_mul_right (2^(p-n.log2)) (Nat.log2_self_le pos)
  have high := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos (p-n.log2))
  rw [← Nat.pow_add, Nat.add_sub_of_le h] at low
  rw [← Nat.pow_add, Nat.add_right_comm, Nat.add_sub_of_le h] at high
  refine ⟨low,high,?_⟩
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel h]

theorem converted (n : Nat) (pos : n ≠ 0) (limit : n < 2^32) :
    ∃ e m, e ≤ 32 ∧ Normal 23 (round32 n) e m := by
  have h := (Nat.log2_lt pos).mpr limit
  unfold round32
  split
  · next small => exact ⟨_,_,by omega,shift pos (Nat.le_of_lt small)⟩
  · next big =>
    have k : 23 ≤ n.log2 := by omega
    let d := 2^(n.log2 - 23)
    let r := rne n d
    have dp : 0 < d := Nat.two_pow_pos _
    have lo : 2^23 ≤ n/d := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      unfold d
      rw [← Nat.pow_add, Nat.add_sub_of_le k]
      exact Nat.log2_self_le pos
    have hi : n/d < 2^24 := by
      apply (Nat.div_lt_iff_lt_mul dp).mpr
      unfold d
      rw [← Nat.pow_add, show 24 + (n.log2 - 23) = n.log2 + 1 by omega]
      exact Nat.lt_log2_self
    have rr : 2^23 ≤ r ∧ r ≤ 2^24 := by
      unfold r rne; dsimp only; split <;> omega
    have eq : r * d * 2^23 = r * 2^n.log2 := by
      unfold d
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel k]
    by_cases carry : r = 2^24
    · refine ⟨n.log2+1,2^23,by omega,by decide,by decide,?_⟩
      change 2^23 * 2^(n.log2+1) = r * d * 2^23
      rw [eq,carry,← Nat.pow_add,← Nat.pow_add,show 23+(n.log2+1) = 24+n.log2 by omega]
    · exact ⟨n.log2,r,by omega,rr.1,by omega,eq.symm⟩

theorem scale (n : Nat) (limit : n < 2^32) : scaled n := by
  by_cases zero : n = 0
  · subst n; exact ⟨by decide,.inl (by decide)⟩
  obtain ⟨e,m,le,ok⟩ := converted n zero limit
  have bounded : round32 n ≤ 2^32 := by
    have k := (Nat.log2_lt zero).mpr limit
    unfold round32
    split
    · omega
    · next big =>
      have valid : 23 ≤ n.log2 := by omega
      let d := 2^(n.log2-23)
      have hi : n/d < 2^24 := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        rw [← Nat.pow_add, show 24 + (n.log2-23) = n.log2+1 by omega]
        exact Nat.lt_log2_self
      have mm : rne n d ≤ 2^24 := by unfold rne; dsimp only; split <;> omega
      exact Nat.le_trans (Nat.mul_le_mul_right d mm)
        (Nat.le_trans (Nat.mul_le_mul_left (2^24) (Nat.pow_le_pow_right (by decide : 2 > 0)
        (by omega : n.log2 - 23 ≤ 8))) (by decide))
  refine ⟨bounded,.inr ⟨e,m,le,ok,?_⟩⟩
  unfold positive32
  have lower := ok.1
  have upper := ok.2.1
  omega

theorem exact64 (z : Int) (lo : -8589934592 ≤ z) (hi : z ≤ 8589934592) : encoded z := by
  by_cases zero : z = 0
  · subst z; exact ⟨by decide,.inl ⟨rfl,by decide⟩⟩
  have pos : z.natAbs ≠ 0 := by omega
  have k : z.natAbs.log2 < 34 := (Nat.log2_lt pos).mpr (by omega)
  have ok := shift (p := 52) pos (by omega)
  unfold encoded bits64
  rw [ite_eq_right zero]
  refine ⟨?_, .inr ⟨z.natAbs.log2+991,_,by omega,by omega,?_,rfl⟩⟩
  · have upper := ok.2.1
    dsimp only; split <;> omega
  · rw [Nat.add_sub_cancel]
    exact ok


private theorem allExact (z : Int) (lo : -1073741824 ≤ z) (hi : z ≤ 4294967296) :
    ∀ x, List.Mem x (intermediates z) → encoded x := by
  intro x hx
  change x ∈ intermediates z at hx
  have h : -8589934592 ≤ x ∧ x ≤ 8589934592 := by
    simp only [intermediates,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold source folded mag nearest at hx
    split at hx <;> split at hx <;> split at hx <;> split at hx <;> omega
  exact exact64 x h.1 h.2

private theorem phase : phaseLaw := by
  intro angle
  let n := (round32 angle.toNat : Int)
  have r := scale angle.toNat angle.isLt
  have lo : 0 ≤ n := by unfold n; omega
  have hi : n ≤ 4294967296 := by unfold n; have h := r.1; omega
  have eq := both n lo hi
  rw [Prod.mk.injEq] at eq
  have y : source n = scalarY n := by rw [eq.2]; unfold scalarY; omega
  have m : 0 ≤ mag (n - 2147483648) ∧ mag (n - 2147483648) ≤ 2147483648 := by
    unfold mag; split <;> omega
  refine ⟨r, allExact (n-1073741824) (by omega) (by omega), allExact n (by omega) hi,
    exact64 (n-2147483648) (by omega) (by omega),
    exact64 (mag (n-2147483648)) (by omega) (by omega),
    exact64 (2147483648 - mag (n-2147483648)) (by omega) (by omega),
    exact64 (scalarY n) (by unfold scalarY; omega) (by unfold scalarY; omega),
    congrArg bits64 eq.1, congrArg bits64 y,?_⟩
  intro visibleX edge
  rw [eq.1,y]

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

private theorem valid (x : Word) : checkVal (word x) (.int .i32 true) = true := by
  apply checkVal_scalar_of_toNat_lt
  have fit : (bvZeroExtend 128 x).toNat = x.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
  rw [fit]
  exact x.isLt

private theorem cmp (x y : Word) :
    evalBinOp .le (word x) (word y) = .ok (.bool (Spec.guard (signed x) (signed y))) := by
  unfold word Spec.guard signed
  exact (evalBinOp_cmp_eq .i32 true (bvZeroExtend 128 x) (bvZeroExtend 128 y)).2.2.2.1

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

private theorem as_word {v : Val} (h : checkVal v (.int .i32 true) = true) :
    ∃ x : BitVec 32, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 31 0 b, congrArg (fun bits => Val.scalar ⟨.i32, true, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i32 true, .int .i32 true] = true at valid
      let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
      subst h1; subst h2
      let ⟨a, h3⟩ := as_word hx
      let ⟨r, h4⟩ := as_word hy
      subst h3; subst h4
      rw [checkArgsMatch_nil_iff.mp ty]
      exact executes_safe (run a r)
  · refine ⟨phase,?_⟩
    intro x r
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run x r))
    change checkArgsMatch [word x, word r] [.int .i32 true, .int .i32 true] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, valid x, ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, valid r, rfl⟩

end Proof
