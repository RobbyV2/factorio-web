prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInv Anneal.InitLemmas Spec

-- Multiply through by d. For every x, the excess x*(m*d - scale)
-- is strictly below scale, hence too small to cross the next integer.
private theorem quotient {m d u : Nat} (hu : 0 < u)
    (lo : 2^64*u ≤ m*d) (hi : m*d ≤ 2^64*u + u) :
    0 < d ∧ ∀ x : Nat, x < 2^64 → x*m / 2^64 / u = x/d := by
  let scale := 2^64*u
  have hp : 0 < scale := Nat.mul_pos (by decide) hu
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at lo
    exact Nat.not_le_of_gt hp lo
  refine ⟨hd,fun x hx => ?_⟩
  rw [Nat.div_div_eq_div_mul]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have lt : x < (x/d + 1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have upper : x*m*d < (x/d+1)*scale*d := by
      rw [Nat.mul_assoc, Nat.mul_assoc _ scale, Nat.mul_comm scale, ← Nat.mul_assoc _ d scale]
      have err := Nat.mul_lt_mul_of_pos_right hx hu
      have step : x*(scale+u) < (x+1)*scale := by
        rw [Nat.mul_add, Nat.succ_mul]
        exact Nat.add_lt_add_left err _
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x hi)
        (Nat.lt_of_lt_of_le step (Nat.mul_le_mul_right scale lt))
    apply Nat.lt_of_not_le
    intro h
    exact Nat.not_le_of_gt upper (Nat.mul_le_mul_right d h)
  · apply (Nat.le_div_iff_mul_le hp).mpr
    have h := Nat.mul_le_mul_left (x/d) lo
    rw [Nat.mul_comm m, ← Nat.mul_assoc _ d m] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right m (Nat.div_mul_le_self x d))

private theorem fits {w : IntWidth} {n : Nat} (h : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus w := by
  rw [bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 w))]
  exact h

private theorem mul {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : x*y < 2^128 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
    (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 2^64))

private theorem bound {k : Nat} (hk : k < 64) :
    2^64 * 2^k + 2^k < 2^128 := by
  have h : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hk)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ h) h) (by decide)

private noncomputable def wide (x : Nat) := scalarNatVal .i128 false x

private theorem shift {k : Nat} (hk : k < 64) :
    evalBinOp .shl (wide 1) (u32Val k) = .ok (wide (2^k)) := by
  have hk32 : k < 2^32 := Nat.lt_trans hk (by decide)
  have u : 2^k < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (bound hk)
  unfold wide u32Val scalarNatVal
  rw [evalBinOp_shl_unsigned_eq _ _ (fits (by decide : 1 < intWidthModulus .i128))
      (toNat_ofNat_lt_u32 hk32), toNat_ofNat_u32 hk32, bv_toNat_ofNat_of_lt (by decide : 1 < 2^128)]
  have mod : Nat.mod k IntWidth.i128.bitWidth = k :=
    Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))
  have eq : Nat.shiftLeft 1 k = 2^k := (Nat.shiftLeft_eq 1 k).trans (Nat.one_mul _)
  rw [mod,eq]
  exact congrArg (fun r => Except.ok (Val.scalar ⟨.i128,false,BitVec.ofNat 128 r⟩))
    (Nat.mod_eq_of_lt u)

private theorem times {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    evalBinOp .mul (wide x) (wide y) = .ok (wide (x*y)) := by
  have a : x < 2^128 := Nat.lt_trans hx (by decide)
  have b : y < 2^128 := Nat.lt_trans hy (by decide)
  unfold wide scalarNatVal
  rw [evalBinOp_mul_unsigned_eq _ (fits a) (fits b), bv_toNat_ofNat_of_lt a, bv_toNat_ofNat_of_lt b]
  exact congrArg (fun r => Except.ok (Val.scalar ⟨.i128,false,BitVec.ofNat 128 r⟩))
    (Nat.mod_eq_of_lt (mul hx hy))

private theorem plus {x y : Nat} (h : x+y < 2^128) :
    evalBinOp .add (wide x) (wide y) = .ok (wide (x+y)) := by
  have a := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have b := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  unfold wide scalarNatVal
  rw [evalBinOp_add_unsigned_eq _ (fits a) (fits b), bv_toNat_ofNat_of_lt a, bv_toNat_ofNat_of_lt b]
  exact congrArg (fun r => Except.ok (Val.scalar ⟨.i128,false,BitVec.ofNat 128 r⟩))
    (Nat.mod_eq_of_lt h)

private theorem scale {k : Nat} (hk : k < 64) :
    evalBinOp .shl (wide (2^k)) (.scalar ⟨.i32,true,BitVec.ofNat 128 64⟩) =
      .ok (wide (2^64 * 2^k)) := by
  have u := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (bound hk)
  have l := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bound hk)
  unfold wide scalarNatVal
  rw [evalBinOp_shl_unsigned_signed_rhs_eq _ _ (fits u)
      (by decide : (BitVec.ofNat 128 64).toNat < intWidthHalfModulus .i32),
      bv_toNat_ofNat_of_lt u]
  have eq : Nat.shiftLeft (2^k) 64 = 2^64 * 2^k :=
    (Nat.shiftLeft_eq _ _).trans (Nat.mul_comm _ _)
  have e : Nat.mod (BitVec.ofNat 128 64).toNat IntWidth.i128.bitWidth = 64 := rfl
  rw [e,eq]
  exact congrArg (fun r => Except.ok (Val.scalar ⟨.i128,false,BitVec.ofNat 128 r⟩))
    (Nat.mod_eq_of_lt l)

private noncomputable def integer (w : IntWidth) (n : Nat) :=
  decodeScalar ⟨w,false,BitVec.ofNat 128 n⟩

private theorem decode {w : IntWidth} {n : Nat} (h : n < intWidthModulus w) :
    integer w n = Int.ofNat n := by
  unfold integer
  rw [decodeScalar_unsigned_of_lt (fits h),
      bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 w))]

private noncomputable def reject (k : Nat) := decide (integer .i32 k ≥ integer .i32 64)
private noncomputable def cmp (x y : Nat) := decide (integer .i128 x ≤ integer .i128 y)
private noncomputable def test (m d k : Nat) :=
  if reject k then false else
    cmp (2^64 * 2^k) (m*d) && cmp (m*d) (2^64 * 2^k + 2^k)

private theorem correct {m d k : Nat} (hm : m < 2^64) (hd : d < 2^64) (hk : k < 2^32) :
    valid m d k (test m d k) := by
  have bad : reject k = true ↔ 64 ≤ k := by
    unfold reject
    rw [decode hk, decode (by decide : 64 < intWidthModulus .i32), decide_eq_true_eq,
        ge_iff_le, int_ofNat_le_iff]
  have eq : test m d k = true ↔ k < 64 ∧ 2^64 * 2^k ≤ m*d ∧ m*d ≤ 2^64 * 2^k + 2^k := by
    unfold test
    cases Nat.lt_or_ge k 64 with
    | inl lt =>
      rw [ite_eq_right (fun yes => Nat.not_le_of_gt lt (bad.mp yes))]
      have l := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bound lt)
      unfold cmp
      rw [Bool.and_eq_true,decode l,decode (mul hm hd),decode (bound lt),
          decide_eq_true_eq,decide_eq_true_eq,int_ofNat_le_iff,int_ofNat_le_iff]
      exact ⟨fun h => ⟨lt,h⟩,And.right⟩
    | inr ge =>
      rw [ite_eq_left (bad.mpr ge)]
      exact ⟨fun h => (by cases h), fun h => False.elim (Nat.not_le_of_gt h.1 ge)⟩
  refine ⟨eq, fun take => ?_⟩
  have ⟨_,lo,hi⟩ := eq.mp take
  exact quotient (Nat.pow_pos (by decide)) lo hi

private theorem put {block i : Nat} {ls ls' : List LocalSlot} (dst : Nat) (rv : Rvalue)
    (mid : List LocalSlot) {w : IntWidth} {result : Nat} (ok : result < intWidthModulus w)
    (shape : evalStep (bodyProg Captured.body_0) 0 (mkState block i ls) =
      attachCallers [] (evalStatement Captured.body_0 (frameAt block i ls)
        entryMemory ⟨[]⟩ (.assign ⟨dst, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? Captured.body_0.locals dst = some (.int w false))
    (eval : evalRvalue Captured.body_0.locals ls entryMemory (.int w false) rv =
      .ok (scalarNatVal w false result,mid,entryMemory))
    (available : Trusted.MirSemantics.getElem? mid dst = some (.immediate none))
    (store : Trusted.MirSemantics.setElem? mid dst (.immediate (some (scalarNatVal w false result))) = some ls') :
    evalStep (bodyProg Captured.body_0) 0 (mkState block i ls) =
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

private theorem widen {ls ls' : List LocalSlot} (src : Nat) {n : Nat}
    (hn : n < 2^64)
    (read : evalOperandToSlot Captured.body_0.locals ls entryMemory isIntLikeTy
      (.move ⟨src,[]⟩) =
      .ok (.int .i64 false,some (scalarNatVal .i64 false n),ls',entryMemory)) :
    evalRvalue Captured.body_0.locals ls entryMemory (.int .i128 false)
      (.cast .intToInt (.move ⟨src,[]⟩) (.int .i128 false)) =
      .ok (wide n,ls',entryMemory) := by
  dsimp only [evalRvalue]
  rw [read]
  dsimp only
  rw [ite_bool_false (b := !isIntLikeTy (.int .i64 false)) rfl]
  unfold scalarNatVal
  rw [evalIntToIntCast_unsigned]
  have h := Nat.lt_trans hn (by decide : 2^64 < 2^128)
  have m : Nat.mod n (intWidthModulus .i64) = n := Nat.mod_eq_of_lt hn
  have k : Nat.mod n (intWidthModulus .i128) = n := Nat.mod_eq_of_lt h
  rw [bv_toNat_ofNat_of_lt h,m,k]
  rfl

private theorem run {m d k : Nat} (hm : m < 2^64) (hd : d < 2^64) (hk : k < 2^32) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 (args m d k) 0 Captured.body_0.locals))
      (.bool (test m d k)) := by
  let j := LocalSlot.immediate (some .unit)
  let z := LocalSlot.dead
  let u := LocalSlot.immediate none
  let v := fun x => LocalSlot.immediate (some (wide x))
  let w := fun x => LocalSlot.immediate (some (scalarNatVal .i64 false x))
  let b := fun x => LocalSlot.immediate (some (.bool x))
  let ls := fun (xs : List LocalSlot) =>
    [u,w m,w d,u32Slot k] ++ xs ++ List.replicate (20-xs.length) z
  let state := fun block i xs => mkState block i (ls xs)
  let done := fun block i a (xs : List LocalSlot) =>
    mkState block i ([b a,w m,w d,u32Slot k] ++ xs ++ List.replicate (20-xs.length) z)
  let unit := 2^k
  let base := 2^64*unit
  let prod := m*d
  let lo := cmp base prod
  let hi := cmp prod (base+unit)
  refine .next (next := state 0 1 [j,z,z,u]) rfl ?_
  refine .next (next := state 0 2 [j,u,z,u]) rfl ?_
  refine .next (next := state 0 3 [j,u,u,u]) rfl ?_
  refine .next (next := state 0 4 [j,u,u32Slot k,u])
    (put (w := .i32) 6 (.use (.copy ⟨3,[]⟩)) (ls [j,u,u,u])
      hk rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 0 5 [j,b (reject k),u,u]) rfl ?_
  unfold test
  cases e : reject k with
  | true =>
    refine .next (next := state 1 0 [j,u,u,u]) rfl ?_
    refine .next (next := state 1 1 [j,u,z,u]) rfl ?_
    refine .next (next := done 1 2 false [j,u,z,u]) rfl ?_
    refine .next (next := done 1 3 false [j,z,z,u]) rfl ?_
    refine .next (next := done 1 4 false [z,z,z,u]) rfl ?_
    exact .next (next := done 6 0 false [z,z,z,u]) rfl (.ret rfl)
  | false =>
    have small : k < 64 := by
      apply Nat.lt_of_not_le
      intro le
      have yes : reject k = true := by
        unfold reject
        rw [decode hk, decode (by decide : 64 < intWidthModulus .i32),
            decide_eq_true_eq, ge_iff_le, int_ofNat_le_iff]
        exact le
      rw [yes] at e
      cases e
    have total := bound small
    have a := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) total
    have c := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) total
    have t := mul hm hd
    refine .next (next := state 2 0 [j,u,u,u]) rfl ?_
    refine .next (next := state 2 1 [j,u,z,u]) rfl ?_
    refine .next (next := state 2 2 [j,u,z,u]) rfl ?_
    refine .next (next := state 2 3 [j,z,z,u]) rfl ?_
    refine .next (next := state 2 4 [z,z,z,u]) rfl ?_
    refine .next (next := state 2 5 [z,z,z,u,u]) rfl ?_
    refine .next (next := state 2 6 [z,z,z,u,u,u]) rfl ?_
    refine .next (next := state 2 7 [z,z,z,u,u,u32Slot k])
      (put (w := .i32) 9 (.use (.copy ⟨3,[]⟩)) (ls [z,z,z,u,u,u])
        hk rfl rfl rfl rfl rfl) ?_
    refine .next (next := state 2 8 [z,z,z,u,v unit,u])
      (put (w := .i128) 8 (.binaryOp .shl (.constant ⟨.int .i128 false,.scalar (BitVec.ofNat 128 1)⟩) (.move ⟨9,[]⟩))
        (ls [z,z,z,u,u,u]) a rfl rfl
        (evalRvalue_binaryOp (ls₁ := ls [z,z,z,u,u,u32Slot k]) (m₁ := entryMemory)
          rfl rfl (shift small)) rfl rfl) ?_
    refine .next (next := state 2 9 [z,z,z,u,v unit]) rfl ?_
    refine .next (next := state 2 10 [z,z,z,u,v unit,z,u]) rfl ?_
    refine .next (next := state 2 11 [z,z,z,u,v unit,z,u,u]) rfl ?_
    refine .next (next := state 2 12 [z,z,z,u,v unit,z,u,v unit])
      (put (w := .i128) 11 (.use (.copy ⟨8,[]⟩)) (ls [z,z,z,u,v unit,z,u,u])
        a rfl rfl rfl rfl rfl) ?_
    refine .next (next := state 2 13 [z,z,z,u,v unit,z,v base,u])
      (put (w := .i128) 10 (.binaryOp .shl (.move ⟨11,[]⟩) (.constant ⟨.int .i32 true,.scalar (BitVec.ofNat 128 64)⟩))
        (ls [z,z,z,u,v unit,z,u,u]) c rfl rfl
        (evalRvalue_binaryOp (ls₁ := ls [z,z,z,u,v unit,z,u,u]) (m₁ := entryMemory)
          rfl rfl (scale small)) rfl rfl) ?_
    refine .next (next := state 2 14 [z,z,z,u,v unit,z,v base]) rfl ?_
    refine .next (next := state 2 15 [z,z,z,u,v unit,z,v base,z,u]) rfl ?_
    refine .next (next := state 2 16 [z,z,z,u,v unit,z,v base,z,u,u]) rfl ?_
    refine .next (next := state 2 17 [z,z,z,u,v unit,z,v base,z,u,u,u]) rfl ?_
    refine .next (next := state 2 18 [z,z,z,u,v unit,z,v base,z,u,u,w m])
      (put (w := .i64) 14 (.use (.copy ⟨1,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,u,u,u])
        hm rfl rfl rfl rfl rfl) ?_
    refine .next (next := state 2 19 [z,z,z,u,v unit,z,v base,z,u,v m,u])
      (put (w := .i128) 13 (.cast .intToInt (.move ⟨14,[]⟩) (.int .i128 false))
        (ls [z,z,z,u,v unit,z,v base,z,u,u,u]) (Nat.lt_trans hm (by decide)) rfl rfl (widen 14 hm rfl) rfl rfl) ?_
    refine .next (next := state 2 20 [z,z,z,u,v unit,z,v base,z,u,v m]) rfl ?_
    refine .next (next := state 2 21 [z,z,z,u,v unit,z,v base,z,u,v m,z,u]) rfl ?_
    refine .next (next := state 2 22 [z,z,z,u,v unit,z,v base,z,u,v m,z,u,u]) rfl ?_
    refine .next (next := state 2 23 [z,z,z,u,v unit,z,v base,z,u,v m,z,u,w d])
      (put (w := .i64) 16 (.use (.copy ⟨2,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,u,v m,z,u,u])
        hd rfl rfl rfl rfl rfl) ?_
    refine .next (next := state 2 24 [z,z,z,u,v unit,z,v base,z,u,v m,z,v d,u])
      (put (w := .i128) 15 (.cast .intToInt (.move ⟨16,[]⟩) (.int .i128 false))
        (ls [z,z,z,u,v unit,z,v base,z,u,v m,z,u,u]) (Nat.lt_trans hd (by decide)) rfl rfl (widen 16 hd rfl) rfl rfl) ?_
    refine .next (next := state 2 25 [z,z,z,u,v unit,z,v base,z,u,v m,z,v d]) rfl ?_
    refine .next (next := state 2 26 [z,z,z,u,v unit,z,v base,z,v prod,u,z,u])
      (put (w := .i128) 12 (.binaryOp .mul (.move ⟨13,[]⟩) (.move ⟨15,[]⟩))
        (ls [z,z,z,u,v unit,z,v base,z,u,u,z,u]) t rfl rfl
        (evalRvalue_binaryOp (ls₁ := ls [z,z,z,u,v unit,z,v base,z,u,u,z,v d]) (m₁ := entryMemory)
          rfl rfl (times hm hd)) rfl rfl) ?_
    refine .next (next := state 2 27 [z,z,z,u,v unit,z,v base,z,v prod,u]) rfl ?_
    refine .next (next := state 2 28 [z,z,z,u,v unit,z,v base,z,v prod]) rfl ?_
    refine .next (next := state 2 29 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
    refine .next (next := state 2 30 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,u]) rfl ?_
    refine .next (next := state 2 31 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,v base])
      (put (w := .i128) 18 (.use (.copy ⟨10,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,u])
        c rfl rfl rfl rfl rfl) ?_
    refine .next (next := state 2 32 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,v base,u]) rfl ?_
    refine .next (next := state 2 33 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,v base,v prod])
      (put (w := .i128) 19 (.use (.copy ⟨12,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,v base,u])
        t rfl rfl rfl rfl rfl) ?_
    refine .next (next := state 2 34 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,b lo,u,u]) rfl ?_
    change Executes _ _ (.bool (lo && hi))
    cases lo with
    | true =>
      refine .next (next := state 3 0 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,u,u]) rfl ?_
      refine .next (next := state 3 1 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,u]) rfl ?_
      refine .next (next := state 3 2 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
      refine .next (next := state 3 3 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,u]) rfl ?_
      refine .next (next := state 3 4 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod])
        (put (w := .i128) 20 (.use (.copy ⟨12,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,u])
          t rfl rfl rfl rfl rfl) ?_
      refine .next (next := state 3 5 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u]) rfl ?_
      refine .next (next := state 3 6 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,u]) rfl ?_
      refine .next (next := state 3 7 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,v base])
        (put (w := .i128) 22 (.use (.copy ⟨10,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,u])
          c rfl rfl rfl rfl rfl) ?_
      refine .next (next := state 3 8 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,v base,u]) rfl ?_
      refine .next (next := state 3 9 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,v base,v unit])
        (put (w := .i128) 23 (.use (.copy ⟨8,[]⟩)) (ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,v base,u])
          a rfl rfl rfl rfl rfl) ?_
      refine .next (next := state 3 10 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,v (base+unit),u,u])
        (put (w := .i128) 21 (.binaryOp .add (.move ⟨22,[]⟩) (.move ⟨23,[]⟩))
          (ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,u,u]) total rfl rfl
          (evalRvalue_binaryOp (ls₁ := ls [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,u,u,v unit]) (m₁ := entryMemory)
            rfl rfl (plus total)) rfl rfl) ?_
      refine .next (next := state 3 11 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,v (base+unit),u]) rfl ?_
      refine .next (next := state 3 12 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,v prod,v (base+unit)]) rfl ?_
      refine .next (next := done 3 13 hi [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,u,u]) rfl ?_
      refine .next (next := done 3 14 hi [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,z,z,u]) rfl ?_
      refine .next (next := done 3 15 hi [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
      refine .next (next := done 5 0 hi [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
      refine .next (next := done 5 1 hi [z,z,z,u,v unit,z,v base,z,v prod]) rfl ?_
      refine .next (next := done 5 2 hi [z,z,z,u,v unit,z,v base]) rfl ?_
      refine .next (next := done 5 3 hi [z,z,z,u,v unit]) rfl ?_
      refine .next (next := done 5 4 hi [z,z,z,u]) rfl ?_
      exact .next (next := done 6 0 hi [z,z,z,u]) rfl (.ret rfl)
    | false =>
      refine .next (next := state 4 0 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,u,u]) rfl ?_
      refine .next (next := state 4 1 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u,u]) rfl ?_
      refine .next (next := state 4 2 [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
      refine .next (next := done 4 3 false [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
      refine .next (next := done 5 0 false [z,z,z,u,v unit,z,v base,z,v prod,z,z,z,z,u]) rfl ?_
      refine .next (next := done 5 1 false [z,z,z,u,v unit,z,v base,z,v prod]) rfl ?_
      refine .next (next := done 5 2 false [z,z,z,u,v unit,z,v base]) rfl ?_
      refine .next (next := done 5 3 false [z,z,z,u,v unit]) rfl ?_
      refine .next (next := done 5 4 false [z,z,z,u]) rfl ?_
      exact .next (next := done 6 0 false [z,z,z,u]) rfl (.ret rfl)

private theorem unsigned {v : Val} {w : IntWidth} (h : checkVal v (.int w false) = true) :
    ∃ n, n < intWidthModulus w ∧ v = scalarNatVal w false n := by
  let ⟨bits,eq,canon⟩ := checkVal_int_iff.mp h
  subst eq
  have bound := Nat.mod_lt bits.toNat (intWidth_modulus_pos w)
  change Nat.mod bits.toNat (intWidthModulus w) < _ at bound
  rw [← toNat_truncateBits, canon] at bound
  exact ⟨bits.toNat,bound,congrArg (fun b => Val.scalar ⟨w,false,b⟩)
    (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt).symm)⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with eq
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs ok _ => ?_)
      change checkArgsMatch vs [.int .i64 false,.int .i64 false,u32Ty] = true at ok
      let ⟨x,xs,hx,h1,tx⟩ := checkArgsMatch_cons_iff.mp ok
      let ⟨y,ys,hy,h2,ty⟩ := checkArgsMatch_cons_iff.mp tx
      let ⟨z,zs,hz,h3,tz⟩ := checkArgsMatch_cons_iff.mp ty
      subst hx; subst hy; subst hz
      let ⟨m,hm,e1⟩ := unsigned h1
      let ⟨d,hd,e2⟩ := unsigned h2
      let ⟨k,hk,e3⟩ := unsigned h3
      subst e1; subst e2; subst e3
      rw [checkArgsMatch_nil_iff.mp tz]
      exact executes_safe (run hm hd hk)
  · intro m d k hm hd hk
    refine ⟨test m d k,correct hm hd hk,behavior_of_returns rfl rfl ?_
      (executes_returns (run hm hd hk))⟩
    change checkArgsMatch (args m d k) [.int .i64 false,.int .i64 false,u32Ty] = true
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_scalar_of_toNat_lt (fits hm), ?_⟩
    refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_scalar_of_toNat_lt (fits hd), ?_⟩
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u32Val hk, rfl⟩

end Proof
