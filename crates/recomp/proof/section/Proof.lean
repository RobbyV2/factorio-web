prelude
import Expected
import Anneal.MirWp.Execution
import Anneal.BitVec
import Anneal.InitLemmas

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Anneal.InitLemmas Spec

private def byte (v : Nat) := if v < 128 then v else 128 + v % 128
private def rest (v : Nat) := v / 128

private theorem fits (v : Nat) : byte v < 256 := by
  unfold byte
  cases Nat.decLt v 128 with
  | isTrue small => rw [ite_eq_left small]; exact Nat.lt_trans small (by decide)
  | isFalse big => rw [ite_eq_right big]; exact Nat.add_lt_add_left (Nat.mod_lt v (by decide)) 128

private theorem append_assoc {α : Type} (xs ys zs : List α) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private theorem read (n : Nat) : ∀ v bs, v < 128^(n+1) →
    decode (n+1) (encode byte rest (n+1) v ++ bs) = some (v, bs) := by
  induction n with
  | zero =>
    intro v bs small
    have small : v < 128 := small
    have same : byte v = v := ite_eq_left small
    change decode 1 ((byte v :: if byte v < 128 then [] else _) ++ bs) = _
    rw [same, ite_eq_left small]
    exact ite_eq_left small
  | succ n ih =>
    intro v bs bound
    cases Nat.lt_or_ge v 128 with
    | inl small =>
      have same : byte v = v := ite_eq_left small
      change decode (n+2) ((byte v :: if byte v < 128 then [] else _) ++ bs) = _
      rw [same, ite_eq_left small]
      exact ite_eq_left small
    | inr big =>
      have same : byte v = 128 + v % 128 := ite_eq_right (Nat.not_lt_of_ge big)
      have more : ¬ byte v < 128 := by
        rw [same]
        exact Nat.not_lt_of_ge (Nat.le_add_right 128 _)
      have less : rest v < 128^(n+1) :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
      change decode (n+2) ((byte v :: if byte v < 128 then [] else encode byte rest (n+1) (rest v)) ++ bs) = _
      rw [ite_eq_right more]
      change (if byte v < 128 then some (byte v, _) else
        match decode (n+1) (encode byte rest (n+1) (rest v) ++ bs) with
        | none => none
        | some (high, bs) => some (byte v - 128 + 128 * high, bs)) = _
      rw [ite_eq_right more, ih _ bs less, same]
      change some (128 + v % 128 - 128 + 128 * (v / 128), bs) = _
      rw [Nat.add_sub_cancel_left, Nat.mod_add_div]

private theorem take (body bs : Bytes) : split body.length (body ++ bs) = some (body, bs) := by
  induction body with
  | nil => rfl
  | cons b body ih =>
    change (match split body.length (body ++ bs) with
      | none => none
      | some (xs, bs) => some (b :: xs, bs)) = _
    rw [ih]

private theorem decode_more : ∀ n bs v after more, decode n bs = some (v, after) →
    decode n (bs ++ more) = some (v, after ++ more) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro bs v after more h
    cases bs with
    | nil => cases h
    | cons b bs =>
      change (if b < 128 then some (b, bs) else
        match decode n bs with
        | none => none
        | some (high, bs) => some (b - 128 + 128 * high, bs)) = _ at h
      change (if b < 128 then some (b, bs ++ more) else
        match decode n (bs ++ more) with
        | none => none
        | some (high, bs) => some (b - 128 + 128 * high, bs)) = _
      cases Nat.decLt b 128 with
      | isTrue last =>
        rw [ite_eq_left last] at h
        rw [ite_eq_left last]
        cases h
        rfl
      | isFalse next =>
        rw [ite_eq_right next] at h
        rw [ite_eq_right next]
        cases found : decode n bs with
        | none => rw [found] at h; cases h
        | some r =>
          rw [found] at h
          rw [ih bs r.1 r.2 more found]
          cases h
          rfl

private theorem split_more : ∀ k bs xs after more, split k bs = some (xs, after) →
    split k (bs ++ more) = some (xs, after ++ more) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; cases h; rfl
  | succ k ih =>
    intro bs xs after more h
    cases bs with
    | nil => cases h
    | cons b bs =>
      change (match split k bs with
        | none => none
        | some (xs, bs) => some (b :: xs, bs)) = _ at h
      change (match split k (bs ++ more) with
        | none => none
        | some (xs, bs) => some (b :: xs, bs)) = _
      cases found : split k bs with
      | none => rw [found] at h; cases h
      | some r =>
        rw [found] at h
        rw [ih bs r.1 r.2 more found]
        cases h
        rfl

private theorem join {before after : Bytes} {xs ys : List (Nat × Bytes)}
    (first : Module before xs) (second : Module after ys) : Module (before ++ after) (xs ++ ys) := by
  induction first with
  | done => exact second
  | next size body _ ih =>
    exact .next (decode_more _ _ _ _ after size) (split_more _ _ _ _ after body) ih

private theorem ignored (body : Bytes) (xs ys : List (Nat × Bytes)) :
    meaning (xs ++ ((0, body) :: ys)) = meaning (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk id contents =>
      cases id with
      | zero => exact ih
      | succ id => exact congrArg ((id + 1, contents) :: ·) ih

private theorem correct : inserted byte rest := by
  intro before after body xs ys first second size
  refine ⟨join first second, join first ?_, ignored body xs ys⟩
  change Module (0 :: ((encode byte rest 5 body.length ++ body) ++ after)) _
  refine .next (after := body ++ after) (size := body.length) ?_ (take body after) second
  rw [append_assoc]
  exact read 4 _ _ (Nat.lt_trans size (by decide))

private noncomputable def low (x : Word) := Anneal.BitVec.and x (BitVec.ofNat 64 127)
private noncomputable def marked (x : Word) := Anneal.BitVec.or (low x) (BitVec.ofNat 64 128)
private noncomputable def shifted (x : Word) := Anneal.BitVec.ushr x 7

private noncomputable def unsigned (x : Word) := decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩
private noncomputable def last (x : Word) := decide (unsigned x < unsigned (BitVec.ofNat 64 128))
private noncomputable def output (x : Word) : Word := match last x with
  | true => x
  | false => marked x

private theorem value (x : Word) : unsigned x = Int.ofNat x.toNat := by
  change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 x)).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat]

private theorem last_iff (x : Word) : last x = true ↔ x.toNat < 128 := by
  unfold last
  rw [decide_eq_true_eq, value, value, int_ofNat_lt_iff]
  exact Iff.rfl

private theorem marked_nat (x : Word) : (marked x).toNat = 128 + x.toNat % 128 := by
  have small : (low x).toNat = x.toNat % 128 := land_two_pow_sub_one_eq_mod x.toNat 7
  change Nat.lor (low x).toNat 128 = _
  rw [small]
  have clear : Nat.land (x.toNat % 128) 128 = 0 := by
    apply eq_of_testBit_eq
    intro bit
    rw [testBit_land, zero_testBit]
    cases Nat.lt_or_ge bit 7 with
    | inl low =>
      have none : Nat.testBit 128 bit = false := by
        change Nat.testBit (Nat.pow 2 7) bit = false
        rw [testBit_two_pow]
        exact decide_eq_false (Nat.ne_of_gt low)
      rw [none, Bool.and_false]
    | inr high =>
      rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt x.toNat (by decide : 0 < 128))
        (Nat.pow_le_pow_right (by decide : 0 < 2) high)), Bool.false_and]
  have sum := lor_add_land (x.toNat % 128) 128
  rw [clear, Nat.add_zero] at sum
  rw [sum, Nat.add_comm]

private theorem output_nat (x : Word) : (output x).toNat = byte x.toNat := by
  unfold output byte
  cases h : last x with
  | true => rw [ite_eq_left ((last_iff x).mp h)]
  | false =>
    rw [ite_eq_right (fun small => by rw [(last_iff x).mpr small] at h; cases h)]
    exact marked_nat x

private theorem shifted_nat (x : Word) : (shifted x).toNat = rest x.toNat :=
  Nat.shiftRight_eq_div_pow x.toNat 7

private abbrev run (b : Body) (f : Word → Word) :=
  ∀ x : Word, Executes b (mkState 0 0 (initLocalsLoop b [word x] 0 b.locals)) (word (f x))

private noncomputable def v (x : Word) := LocalSlot.immediate (some (word x))
private def b (t : Bool) := LocalSlot.immediate (some (.bool t))
private def u := LocalSlot.immediate none
private def d := LocalSlot.dead

set_option maxRecDepth 4096 in
private theorem runByte : run Captured.body_0 output := by
  intro x
  refine .next (next := mkState 0 1 [u,v x,u,d,d,d]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,u,u,d,d]) rfl ?_
  refine .next (next := mkState 0 3 [u,v x,u,v x,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 4 [u,v x,b (last x),u,d,d]) rfl ?_
  unfold output
  cases last x with
  | true =>
    refine .next (next := mkState 1 0 [u,v x,u,u,d,d]) rfl ?_
    refine .next (next := mkState 1 1 [u,v x,u,d,d,d]) rfl ?_
    refine .next (next := mkState 1 2 [v x,v x,u,d,d,d]) (step_u64Use x rfl rfl) ?_
    refine .next (next := mkState 3 0 [v x,v x,u,d,d,d]) rfl ?_
    exact .next (next := mkState 3 1 [v x,v x,d,d,d,d]) rfl (.ret rfl)
  | false =>
    refine .next (next := mkState 2 0 [u,v x,u,u,d,d]) rfl ?_
    refine .next (next := mkState 2 1 [u,v x,u,d,d,d]) rfl ?_
    refine .next (next := mkState 2 2 [u,v x,u,d,u,d]) rfl ?_
    refine .next (next := mkState 2 3 [u,v x,u,d,u,u]) rfl ?_
    refine .next (next := mkState 2 4 [u,v x,u,d,u,v x]) (step_u64Use x rfl rfl) ?_
    refine .next (next := mkState 2 5 [u,v x,u,d,v (low x),u]) (step_u64And x (BitVec.ofNat 64 127) rfl rfl) ?_
    refine .next (next := mkState 2 6 [u,v x,u,d,v (low x),d]) rfl ?_
    refine .next (next := mkState 2 7 [v (marked x),v x,u,d,u,d]) (step_u64Or (low x) (BitVec.ofNat 64 128) rfl rfl) ?_
    refine .next (next := mkState 2 8 [v (marked x),v x,u,d,d,d]) rfl ?_
    refine .next (next := mkState 3 0 [v (marked x),v x,u,d,d,d]) rfl ?_
    exact .next (next := mkState 3 1 [v (marked x),v x,d,d,d,d]) rfl (.ret rfl)

private theorem runRest : run Captured.body_1 shifted := by
  intro x
  refine .next (next := mkState 0 1 [u,v x,u]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,v x]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 3 [v (shifted x),v x,u]) (step_u64Shr x 7 rfl rfl) ?_
  exact .next (next := mkState 0 4 [v (shifted x),v x,d]) rfl (.ret rfl)

private theorem safe {b : Body} {f : Word → Word} (runs : run b f)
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
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,byte,rest,fits,correct,?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with eq
      subst body
      exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe runByte vs ok)
    | succ j =>
      cases j with
      | succ _ => cases found
      | zero =>
        injection found with eq
        subst body
        exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safe runRest vs ok)
  · intro x
    have ok : checkArgsMatch [word x] [.int .i64 false] = true :=
      checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x, rfl⟩
    exact ⟨⟨output x,output_nat x,behavior_of_returns rfl rfl ok (executes_returns (runByte x))⟩,
      ⟨shifted x,shifted_nat x,behavior_of_returns rfl rfl ok (executes_returns (runRest x))⟩⟩

end Proof
