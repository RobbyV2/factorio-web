prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Anneal.LoopInv Spec

private def shift (n k : Nat) := (n <<< k) % (2^32)
private def offset (i : Nat) := Nat.lor (shift (i/512) 18) (shift (i%512) 8)

private def index (a : Nat) := Nat.lor (shift (a/262144) 9) ((a%131072)/256)

private theorem disjoint {k : Nat} (q r : Nat) (hr : r < 2^k) :
    Nat.lor (q <<< k) r = 2^k * q + r := by
  have clear : Nat.land (q <<< k) r = 0 := by
    apply eq_of_testBit_eq
    intro bit
    change (Nat.land (Nat.shiftLeft q k) r).testBit bit = _
    rw [testBit_land, testBit_shiftLeft, zero_testBit]
    cases Nat.lt_or_ge bit k with
    | inl h => rw [decide_eq_false (Nat.not_le_of_gt h)]; rfl
    | inr h =>
      rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) h)),
          Bool.and_false]
  have sum := lor_add_land (q <<< k) r
  rw [clear, Nat.add_zero] at sum
  rw [sum, Nat.shiftLeft_eq, Nat.mul_comm q]

private theorem placement {i : Nat} (hi : i < 4096) :
    offset i = 262144 * (i / 512) + 256 * (i % 512) := by
  have slab : i / 512 < 8 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have upper : ((i / 512) <<< 18) < 2^32 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left slab (by decide : 0 < 2^18)) (by decide)
  have lower : ((i % 512) <<< 8) < 2^18 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i (by decide : 0 < 512))
      (by decide : 0 < 2^8)) (by decide)
  unfold offset shift
  rw [Nat.mod_eq_of_lt upper, Nat.mod_eq_of_lt (Nat.lt_trans lower (by decide : 2^18 < 2^32)), disjoint _ _ lower,
      Nat.shiftLeft_eq, Nat.mul_comm (i%512)]

private theorem pair {x y stride count : Nat} (hx : x < stride) (hy : y < count) :
    x + stride*y < stride*count ∧
    (x + stride*y) / stride = y ∧ (x + stride*y) % stride = x := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.mul_comm stride count, ← Nat.div_lt_iff_lt_mul pos,
      Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hx, Nat.zero_add]
  exact ⟨hy, rfl, rfl⟩

private theorem locate {i s t : Nat} (hi : i < 4096) (hs : s < 2) (ht : t < 256) :
    let a := address offset (i,t + 131072*s)
    a < 2097152 ∧ decode a = (i,t + 131072*s) := by
  have row := pair ht (Nat.mod_lt (i) (by decide : 0 < 512))
  have half := pair row.1 hs
  have slab := pair half.1 (show i/512 < 8 from (Nat.div_lt_iff_lt_mul (by decide)).mpr hi)
  have split : address offset (i,t+131072*s) =
      t + 256*(i%512) + 131072*s + 262144*(i/512) := by
    change offset i + _ = _
    rw [placement hi, Nat.add_assoc, Nat.add_comm (262144 * _), Nat.add_left_comm (256 * _),
        Nat.add_assoc t (256 * _)]
  rw [split]
  refine ⟨slab.1, ?_⟩
  change decode (t + 256*(i%512) + 131072*s + 262144*(i/512)) = _
  unfold decode
  dsimp only
  rw [slab.2.2, slab.2.1, half.2.2, half.2.1, row.2.2, row.2.1, Nat.mod_add_div]

private theorem recover {c : Cell} (hc : live c) :
    address offset c < 2097152 ∧ decode (address offset c) = c := by
  cases c with
  | mk i r =>
    cases hc.2 with
    | inl low => exact locate hc.1 (by decide : 0 < 2) low
    | inr high =>
      have end_ : r - 131072 < 256 := by
        apply Anneal.InitLemmas.nat_lt_of_add_lt_add_left (c := 131072)
        rw [Nat.add_sub_of_le high.1]
        exact high.2
      have found := locate hc.1 (by decide : 1 < 2) end_
      have lower : 131072 ≤ r := high.1
      rw [Nat.mul_one, Nat.sub_add_cancel lower] at found
      exact found

private theorem unique {x y : Cell} (hx : live x) (hy : live y)
    (alias : address offset x = address offset y) : x = y :=
  (recover hx).2.symm.trans ((congrArg decode alias).trans (recover hy).2)

private theorem release {a : Nat} (ha : a < 2097152) : index a = (decode a).1 := by
  have upper : ((a/262144) <<< 9) < 2^32 := by
    have slab : a/262144 < 8 := (Nat.div_lt_iff_lt_mul (by decide)).mpr ha
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left slab (by decide : 0 < 2^9)) (by decide)
  have low : a%131072/256 < 2^9 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mod_lt _ (by decide : 0 < 131072))
  have wrap : (a%262144)%131072 = a%131072 := by
    rw [← Nat.add_mul_mod_self_left (a%262144) 131072 (2*(a/262144)), ← Nat.mul_assoc]
    change (a%262144 + 262144*(a/262144))%131072 = _
    rw [Nat.mod_add_div]
  unfold index shift decode
  dsimp only
  rw [Nat.mod_eq_of_lt upper, disjoint _ _ low, wrap, Nat.add_comm]

private theorem correct : layout offset index := by
  refine ⟨fun i hi => ⟨placement hi, ?_⟩, ?_, fun _ _ => unique, ?_⟩
  · intro base hb
    rw [placement hi, ← Nat.add_assoc]
    change ((base + (16*16384)*(i/512)) + (16*16)*(i%512)) % 16 = 0
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hb]
  · intro c hc
    have ⟨bound, invert⟩ := recover hc
    exact ⟨bound, invert, (release bound).trans (congrArg Prod.fst invert)⟩
  · intro initial events n
    induction n with
    | zero =>
      intro _ c hc
      exact congrArg initial (recover hc).2
    | succ n ih =>
      intro valid c hc
      have same := ih (fun k hk => valid k (Nat.lt_succ_of_lt hk)) c hc
      unfold after at same
      unfold after
      dsimp only
      cases h : (events n).2 with
      | none => exact same
      | some b =>
        cases Decidable.em ((events n).1 = c) with
        | inl eq =>
          rw [eq]
          dsimp only
          rw [ite_eq_left rfl, ite_eq_left rfl]
        | inr ne =>
          have distinct := fun alias => ne (unique (valid n (Nat.lt_succ_self n)) hc alias)
          dsimp only
          rw [ite_eq_right distinct, ite_eq_right ne]
          exact same

private theorem assign {body : Body} {i : Nat} {ls ls' : List LocalSlot} (dst : Nat) (rv : Rvalue)
    (mid : List LocalSlot) {result : Nat} (ok : result < 2^32)
    (shape : evalStep (bodyProg body) 0 (mkState 0 i ls) =
      attachCallers [] (evalStatement body (frameAt 0 i ls)
        entryMemory ⟨[]⟩ (.assign ⟨dst, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? body.locals dst = some u32Ty)
    (eval : evalRvalue body.locals ls entryMemory u32Ty rv =
      .ok (u32Val result,mid,entryMemory))
    (available : Trusted.MirSemantics.getElem? mid dst = some (.immediate none))
    (store : Trusted.MirSemantics.setElem? mid dst (u32Slot result) = some ls') :
    evalStep (bodyProg body) 0 (mkState 0 i ls) =
      .step (mkState 0 (i+1) ls') := by
  rw [shape]
  unfold evalStatement
  dsimp only [frameAt]
  rw [ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl, ty]
  dsimp only
  rw [eval]
  dsimp only
  unfold writePlace
  rw [checkVal_u32Val ok, ite_bool_false (b := !true) rfl, available]
  dsimp only
  change Trusted.MirSemantics.setElem? mid dst (.immediate (some (u32Val result))) = _ at store
  rw [store]
  rfl

private theorem below (x k : Nat) : shift x k < 2^32 := Nat.mod_lt _ (by decide)

private theorem masked {x k : Nat} (hx : x < 2^32) (hk : k < 32) :
    evalBinOp .bitAnd (u32Val x) (u32Val (2^k-1)) = .ok (u32Val (x%2^k)) := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hk)
  have mask : 2^k - 1 < 2^32 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) le
  have rem := Nat.lt_of_le_of_lt (Nat.mod_le x (2^k)) hx
  unfold u32Val scalarNatVal
  rw [evalBinOp_bitAnd_eq _ _ _ _ (toNat_ofNat_lt_u32 hx) (toNat_ofNat_lt_u32 mask),
      toNat_ofNat_u32 hx, toNat_ofNat_u32 mask]
  have low : Nat.land x (2^k - 1) = x % (2^k) := land_two_pow_sub_one_eq_mod x k
  rw [low, truncateBits_u32_ofNat rem]

private theorem joined {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    evalBinOp .bitOr (u32Val x) (u32Val y) = .ok (u32Val (Nat.lor x y)) := by
  unfold u32Val scalarNatVal
  rw [evalBinOp_bitOr_eq _ _ _ _ (toNat_ofNat_lt_u32 hx) (toNat_ofNat_lt_u32 hy),
      toNat_ofNat_u32 hx, toNat_ofNat_u32 hy, truncateBits_u32_ofNat (lor_lt_two_pow hx hy)]

private def literal (k : Nat) : Operand :=
  .constant ⟨.int .i32 true, .scalar (BitVec.ofNat 128 k)⟩

private def amount (k : Nat) : Val := .scalar ⟨.i32, true, BitVec.ofNat 128 k⟩

private theorem right {x k : Nat} (hx : x < 2^32) (hk : k < 32) :
    evalBinOp .shr (u32Val x) (amount k) = .ok (u32Val (x/2^k)) := by
  have small : k < 2^32 := Nat.lt_trans hk (by decide)
  have fits : (BitVec.ofNat 128 k).toNat < intWidthHalfModulus .i32 := by
    rw [toNat_ofNat_u32 small]
    exact Nat.lt_trans hk (by decide)
  unfold u32Val scalarNatVal amount
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .i32 .i32 (toNat_ofNat_lt_u32 hx) fits,
      toNat_ofNat_u32 hx, toNat_ofNat_u32 small]
  have mod : Nat.mod k IntWidth.i32.bitWidth = k := Nat.mod_eq_of_lt hk
  have high : Nat.shiftRight x k = x / 2^k := Nat.shiftRight_eq_div_pow x k
  rw [mod,high]

private theorem left {x k : Nat} (hx : x < 2^32) (hk : k < 32) :
    evalBinOp .shl (u32Val x) (amount k) = .ok (u32Val (shift x k)) := by
  have small : k < 2^32 := Nat.lt_trans hk (by decide)
  have fits : (BitVec.ofNat 128 k).toNat < intWidthHalfModulus .i32 := by
    rw [toNat_ofNat_u32 small]
    exact Nat.lt_trans hk (by decide)
  unfold u32Val scalarNatVal amount
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i32 .i32 (toNat_ofNat_lt_u32 hx) fits,
      toNat_ofNat_u32 hx, toNat_ofNat_u32 small]
  have mod : Nat.mod k IntWidth.i32.bitWidth = k := Nat.mod_eq_of_lt hk
  rw [mod]
  rfl

-- The placement and inverse share a straight-line MIR shape.
private def code (inv : Bool) := if inv then Captured.body_1 else Captured.body_0
private def result (inv : Bool) := if inv then index else offset

private theorem run (inv : Bool) (i : Nat) (hi : i < 2^32) :
    Executes (code inv)
      (mkState 0 0 (initLocalsLoop (code inv) [u32Val i] 0 (code inv).locals))
      (u32Val (result inv i)) := by
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let v := u32Slot
  let k := if inv then 18 else 9
  let n := if inv then 9 else 18
  let m := if inv then 17 else 9
  let tail := if inv then BinOp.shr else BinOp.shl
  let q := i/2^k
  let r := i%2^m
  let a := shift q n
  let b := if inv then r/2^8 else shift r 8
  have qOk : q < 2^32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi
  have rOk : r < 2^32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  have bOk : b < 2^32 := by
    unfold b
    cases inv
    · exact below _ _
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) rOk
  have packed : result inv i = Nat.lor a b := by cases inv <;> rfl
  let ls := fun slots => [u, v i] ++ slots
  let state := fun j slots => mkState 0 j (ls slots)
  let done := fun j slots => mkState 0 j ([v (Nat.lor a b), v i] ++ slots)
  let copy := Rvalue.use (.copy ⟨1,[]⟩)
  rw [packed]
  refine .next (next := state 1 [u,d,d,d,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 2 [u,u,d,d,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 3 [u,u,u,d,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 4 [u,u,v i,d,d,d])
    (assign 4 copy (ls [u,u,u,d,d,d]) hi (by cases inv <;> rfl)
      (by cases inv <;> rfl) (by cases inv <;> rfl) rfl rfl) ?_
  refine .next (next := state 5 [u,v q,u,d,d,d])
    (assign 3 (.binaryOp .shr (.move ⟨4,[]⟩) (literal k)) (ls [u,u,u,d,d,d])
      qOk (by cases inv <;> rfl) (by cases inv <;> rfl)
      (evalRvalue_binaryOp (ls₁ := ls [u,u,u,d,d,d]) (m₁ := entryMemory)
        (by cases inv <;> rfl) (by cases inv <;> rfl) (right hi (by cases inv <;> decide))) rfl rfl) ?_
  refine .next (next := state 6 [u,v q,d,d,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 7 [v a,u,d,d,d,d])
    (assign 2 (.binaryOp .shl (.move ⟨3,[]⟩) (literal n)) (ls [u,u,d,d,d,d])
      (below _ n) (by cases inv <;> rfl) (by cases inv <;> rfl)
      (evalRvalue_binaryOp (ls₁ := ls [u,u,d,d,d,d]) (m₁ := entryMemory)
        (by cases inv <;> rfl) (by cases inv <;> rfl) (left qOk (by cases inv <;> decide))) rfl rfl) ?_
  refine .next (next := state 8 [v a,d,d,d,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 9 [v a,d,d,u,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 10 [v a,d,d,u,u,d]) (by cases inv <;> rfl) ?_
  refine .next (next := state 11 [v a,d,d,u,u,u]) (by cases inv <;> rfl) ?_
  refine .next (next := state 12 [v a,d,d,u,u,v i])
    (assign 7 copy (ls [v a,d,d,u,u,u]) hi (by cases inv <;> rfl)
      (by cases inv <;> rfl) (by cases inv <;> rfl) rfl rfl) ?_
  refine .next (next := state 13 [v a,d,d,u,v r,u])
    (assign 6 (.binaryOp .bitAnd (.move ⟨7,[]⟩)
      (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 (2^m-1))⟩)) (ls [v a,d,d,u,u,u]) rOk
      (by cases inv <;> rfl) (by cases inv <;> rfl)
      (evalRvalue_binaryOp (ls₁ := ls [v a,d,d,u,u,u]) (m₁ := entryMemory)
        (by cases inv <;> rfl) (by cases inv <;> rfl) (masked hi (by cases inv <;> decide))) rfl rfl) ?_
  refine .next (next := state 14 [v a,d,d,u,v r,d]) (by cases inv <;> rfl) ?_
  have last : evalBinOp tail (u32Val r) (amount 8) = .ok (u32Val b) := by
    cases inv
    · exact left rOk (by decide)
    · exact right rOk (by decide)
  refine .next (next := state 15 [v a,d,d,v b,u,d])
    (assign 5 (.binaryOp tail (.move ⟨6,[]⟩) (literal 8)) (ls [v a,d,d,u,u,d])
      bOk (by cases inv <;> rfl) (by cases inv <;> rfl)
      (evalRvalue_binaryOp (ls₁ := ls [v a,d,d,u,u,d]) (m₁ := entryMemory)
        (by cases inv <;> rfl) (by cases inv <;> rfl) last) rfl rfl) ?_
  refine .next (next := state 16 [v a,d,d,v b,d,d]) (by cases inv <;> rfl) ?_
  refine .next (next := done 17 [u,d,d,u,d,d])
    (assign 0 (.binaryOp .bitOr (.move ⟨2,[]⟩) (.move ⟨5,[]⟩)) (ls [u,d,d,u,d,d])
      (lor_lt_two_pow (below q n) bOk) (by cases inv <;> rfl) (by cases inv <;> rfl)
      (evalRvalue_binaryOp (ls₁ := ls [u,d,d,v b,d,d]) (m₁ := entryMemory)
        (by cases inv <;> rfl) (by cases inv <;> rfl) (joined (below q n) bOk)) rfl rfl) ?_
  refine .next (next := done 18 [u,d,d,d,d,d]) (by cases inv <;> rfl) ?_
  exact .next (next := done 19 [d,d,d,d,d,d]) (by cases inv <;> rfl) (by cases inv <;> exact .ret rfl)

private theorem safe (inv : Bool) (args : List Val)
    (valid : checkArgsMatch args [u32Ty] = true) : Safe (code inv) args := by
  let ⟨x, xs, eq, ok, rest⟩ := checkArgsMatch_cons_iff.mp valid
  subst eq
  rw [checkArgsMatch_nil_iff.mp rest]
  let ⟨bits, eq, canon⟩ := checkVal_int_iff.mp ok
  subst eq
  have bound := Nat.mod_lt bits.toNat (intWidth_modulus_pos .i32)
  change Nat.mod bits.toNat (intWidthModulus .i32) < _ at bound
  rw [← toNat_truncateBits, canon] at bound
  have asWord : Val.scalar ⟨.i32, false, bits⟩ = u32Val bits.toNat :=
    congrArg (fun v => Val.scalar ⟨.i32, false, v⟩)
      (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt).symm)
  rw [asWord]
  exact executes_safe (run inv bits.toNat bound)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, offset, index, correct, ?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with eq
      subst body
      exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe false vs ok)
    | succ n =>
      cases n with
      | succ _ => cases found
      | zero =>
        injection found with eq
        subst body
        exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe true vs ok)
  · intro i hi
    have valid : checkArgsMatch [u32Val i] [u32Ty] = true :=
      checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u32Val hi, rfl⟩
    exact ⟨behavior_of_returns rfl rfl valid (executes_returns (run false i hi)),
           behavior_of_returns rfl rfl valid (executes_returns (run true i hi))⟩

end Proof
