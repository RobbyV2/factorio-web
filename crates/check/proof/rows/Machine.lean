prelude
import Table
import Expected
import Anneal.MirSymExec.V2
import Anneal.InitLemmas

namespace Proof
open Spec

section Evaluation
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp

variable {args : List Val} {base : MemoryState}

abbrev Ev (args : List Val) (base : MemoryState) (s : SymValV2) (v : Val) : Prop := s.evalFrom args base = some v

theorem trunc_mask (x : BitVec 128) : truncateBits .i128 x = x :=
  truncateBits_of_toNat_lt x.isLt

theorem ev_arg {k : Nat} {v : Val} (h : Trusted.MirSemantics.getElem? args k = some v) : Ev args base (.arg k) v := by
  unfold Ev; rw [SymValV2.evalFrom_arg]; exact h

theorem ev_field {s : SymValV2} {k : Nat} {vs : List Val} {v : Val} (h : Ev args base s (.tuple vs))
    (e : Trusted.MirSemantics.getElem? vs k = some v) : Ev args base (.projField k s) v := by
  unfold Ev at *; rw [SymValV2.evalFrom_projField, h]; exact e

theorem ev_and {s t : SymValV2} {a b : Mask} (h : Ev args base s (mask a)) (g : Ev args base t (mask b)) :
    Ev args base (.binOp .bitAnd s t) (mask (a &&& b)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_binOp, h, g]
  unfold mask
  dsimp only
  unfold valBinOp?
  rw [evalBinOp_bitAnd_eq .i128 false a b a.isLt b.isLt, trunc_mask]
  refine congrArg (fun x => some (Val.scalar ⟨.i128, false, x⟩)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ b.isLt)

theorem ev_or {s t : SymValV2} {a b : Mask} (h : Ev args base s (mask a)) (g : Ev args base t (mask b)) :
    Ev args base (.binOp .bitOr s t) (mask (a ||| b)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_binOp, h, g]
  unfold mask
  dsimp only
  unfold valBinOp?
  rw [evalBinOp_bitOr_eq .i128 false a b a.isLt b.isLt, trunc_mask]
  refine congrArg (fun x => some (Val.scalar ⟨.i128, false, x⟩)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_or]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)

theorem dec_mask (x : BitVec 128) : decodeScalar ⟨.i128, false, x⟩ = Int.ofNat x.toNat :=
  decodeScalar_unsigned_of_lt x.isLt

theorem ev_eqm {s t : SymValV2} {a b : Mask} (h : Ev args base s (mask a)) (g : Ev args base t (mask b)) :
    Ev args base (.binOp .eq s t) (.bool (a == b)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_binOp, h, g]
  unfold mask
  dsimp only
  unfold valBinOp?
  rw [(evalBinOp_cmp_eq .i128 false a b).1, dec_mask, dec_mask]
  refine congrArg (fun x => some (Val.bool x)) ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e; exact BitVec.eq_of_toNat_eq (Int.ofNat.inj e)
  · intro e; rw [e]

theorem ev_not {s : SymValV2} {a : Mask} (h : Ev args base s (mask a)) : Ev args base (.unOp .not s) (mask (~~~a)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_unOp, h]
  show valUnOp? .not (mask a) = _
  unfold valUnOp? evalUnOp mask
  dsimp only
  rw [dec_mask]
  show (match (match truncateScalar .i128 false (.negSucc a.toNat) with
    | .ok (res, _) => Except.ok (Val.scalar res)
    | .error k => .error k) with
    | .ok res => some res
    | .error _ => none) = _
  rw [truncateScalar_unsigned_eq]
  apply congrArg (fun x => some (Val.scalar ⟨.i128, false, x⟩))
  apply BitVec.eq_of_toNat_eq
  rw [truncateBits_bvOfInt_negSucc_toNat, BitVec.toNat_not]
  show 340282366920938463463374607431768211456 - (a.toNat % 340282366920938463463374607431768211456 + 1) =
    340282366920938463463374607431768211456 - 1 - a.toNat
  have := a.isLt
  omega
end Evaluation

section Calculate
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp

variable {args : List Val} {base : MemoryState}

-- Values of the expressions in `check` once its rows and contracts are loaded: unsigned words and truth values.
inductive Num where
  | s (w : IntWidth) (x : BitVec 128)
  | b (x : Bool)

def Num.val : Num → Val
  | .s w x => .scalar ⟨w, false, x⟩
  | .b x => .bool x

def low (x : BitVec 128) : Nat := x.toNat % 18446744073709551616

def binary (op : BinOp) : Num → Num → Option Num
  | .s .i128 a, .s .i128 b => match op with
    | .bitAnd => some (.s .i128 (a &&& b))
    | .bitOr => some (.s .i128 (a ||| b))
    | .eq => some (.b (a == b))
    | _ => none
  | .s .i64 a, .s .i64 b => match op with
    | .eq => some (.b (low a == low b))
    | .ne => some (.b (!(low a == low b)))
    | .le => some (.b (Nat.ble (low a) (low b)))
    | .lt => some (.b (Nat.blt (low a) (low b)))
    | .ge => some (.b (Nat.ble (low b) (low a)))
    | _ => none
  | .s .isize a, .s .isize b => match op with
    | .eq => some (.b (low a == low b))
    | .lt => some (.b (Nat.blt (low a) (low b)))
    | _ => none
  | .b a, .b b => match op with
    | .bitAnd => some (.b (a && b))
    | .bitOr => some (.b (a || b))
    | _ => none
  | _, _ => none

theorem decode_low {w : IntWidth} (h : intWidthModulus w = 18446744073709551616) (x : BitVec 128) :
    decodeScalar ⟨w, false, x⟩ = Int.ofNat (low x) := by
  show Int.ofNat (truncateBits w x).toNat = _
  rw [toNat_truncateBits, h]; rfl

theorem binary_ok {op : BinOp} {x y z : Num} (h : binary op x y = some z) : valBinOp? op x.val y.val = some z.val := by
  have words : ∀ (w : IntWidth) (a b : BitVec 128), intWidthModulus w = 18446744073709551616 →
      evalBinOp .eq (.scalar ⟨w, false, a⟩) (.scalar ⟨w, false, b⟩) = .ok (.bool (low a == low b)) ∧
      evalBinOp .ne (.scalar ⟨w, false, a⟩) (.scalar ⟨w, false, b⟩) = .ok (.bool (!(low a == low b))) ∧
      evalBinOp .lt (.scalar ⟨w, false, a⟩) (.scalar ⟨w, false, b⟩) = .ok (.bool (Nat.blt (low a) (low b))) ∧
      evalBinOp .le (.scalar ⟨w, false, a⟩) (.scalar ⟨w, false, b⟩) = .ok (.bool (Nat.ble (low a) (low b))) ∧
      evalBinOp .ge (.scalar ⟨w, false, a⟩) (.scalar ⟨w, false, b⟩) = .ok (.bool (Nat.ble (low b) (low a))) := by
    intro w a b m
    obtain ⟨e, ne, lt, le, _, ge⟩ := evalBinOp_cmp_eq w false a b
    rw [decode_low m, decode_low m] at e ne lt le ge
    have same : (Int.ofNat (low a) == Int.ofNat (low b)) = (low a == low b) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Int.ofNat.inj, congrArg _⟩
    refine ⟨by rw [e, same], by rw [ne, bne, same], ?_, ?_, ?_⟩
    · rw [lt]; apply congrArg (fun x => Except.ok (Val.bool x))
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]; exact Int.ofNat_lt
    · rw [le]; apply congrArg (fun x => Except.ok (Val.bool x))
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Int.ofNat_le
    · rw [ge]; apply congrArg (fun x => Except.ok (Val.bool x))
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Int.ofNat_le
  unfold binary at h
  split at h
  · rename_i a b
    split at h <;> first | cases h | skip
    · have := ev_and (args := []) (base := entryMemory) (s := .conc (mask a)) (t := .conc (mask b)) rfl rfl
      unfold Ev at this; rw [SymValV2.evalFrom_binOp] at this; exact this
    · have := ev_or (args := []) (base := entryMemory) (s := .conc (mask a)) (t := .conc (mask b)) rfl rfl
      unfold Ev at this; rw [SymValV2.evalFrom_binOp] at this; exact this
    · have := ev_eqm (args := []) (base := entryMemory) (s := .conc (mask a)) (t := .conc (mask b)) rfl rfl
      unfold Ev at this; rw [SymValV2.evalFrom_binOp] at this; exact this
  · rename_i a b
    obtain ⟨e, ne, lt, le, ge⟩ := words .i64 a b rfl
    split at h <;> first | cases h | skip
    · unfold valBinOp? Num.val; dsimp only; rw [e]
    · unfold valBinOp? Num.val; dsimp only; rw [ne]
    · unfold valBinOp? Num.val; dsimp only; rw [le]
    · unfold valBinOp? Num.val; dsimp only; rw [lt]
    · unfold valBinOp? Num.val; dsimp only; rw [ge]
  · rename_i a b
    obtain ⟨e, _, lt, le, ge⟩ := words .isize a b rfl
    split at h <;> first | cases h | skip
    · unfold valBinOp? Num.val; dsimp only; rw [e]
    · unfold valBinOp? Num.val; dsimp only; rw [lt]
  · split at h <;> first | cases h | skip
    · rfl
    · rfl
  · cases h

-- Arithmetic on words.
theorem word_ok {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    valBinOp? .bitAnd (word a) (word b) = some (word (a &&& b)) ∧ valBinOp? .bitOr (word a) (word b) = some (word (a ||| b)) ∧
      valBinOp? .add (word a) (word b) = some (word ((a + b) % 18446744073709551616)) ∧
      valBinOp? .shr (word a) (word b) = some (word (a >>> (b % 64))) := by
  have na : (BitVec.ofNat 128 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  have nb : (BitVec.ofNat 128 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
  have la : (BitVec.ofNat 128 a).toNat < intWidthModulus .i64 := by rw [na]; exact ha
  have lb : (BitVec.ofNat 128 b).toNat < intWidthModulus .i64 := by rw [nb]; exact hb
  have cut : ∀ n, n < 18446744073709551616 → truncateBits .i64 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := fun n l =>
    truncateBits_of_toNat_lt (by rw [BitVec.toNat_ofNat]; show n % 2 ^ 128 < 18446744073709551616; omega)
  unfold valBinOp? word
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [evalBinOp_bitAnd_eq .i64 false _ _ la lb, na, nb, show a.land b = a &&& b from rfl, cut _ (and_lt hb)]
  · rw [evalBinOp_bitOr_eq .i64 false _ _ la lb, na, nb, show a.lor b = a ||| b from rfl, cut _ (or_lt ha hb)]
  · rw [evalBinOp_add_unsigned_eq .i64 la lb, na, nb]; rfl
  · rw [evalBinOp_shr_unsigned_eq .i64 .i64 la lb, na, nb]; rfl

theorem ev_flip {s : SymValV2} {a : Nat} (l : a < 18446744073709551616) (h : Ev args base s (word a)) : Ev args base (.unOp .not s) (word (nt a)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_unOp, h]
  show valUnOp? .not (word a) = _
  unfold valUnOp? evalUnOp word
  dsimp only
  have na : (BitVec.ofNat 128 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  rw [decodeScalar_unsigned_of_lt (show (BitVec.ofNat 128 a).toNat < intWidthModulus .i64 by rw [na]; exact l), na]
  show (match (match truncateScalar .i64 false (.negSucc a) with
    | .ok (res, _) => Except.ok (Val.scalar res)
    | .error k => .error k) with
    | .ok res => some res
    | .error _ => none) = _
  rw [truncateScalar_unsigned_eq]
  apply congrArg (fun x => some (Val.scalar ⟨.i64, false, x⟩))
  apply BitVec.eq_of_toNat_eq
  rw [truncateBits_bvOfInt_negSucc_toNat, BitVec.toNat_ofNat]
  unfold nt
  show 18446744073709551616 - (a % 18446744073709551616 + 1) = _
  omega

theorem ev_wide {i : SymValV2} {x : Nat} (l : x < 18446744073709551616) (h : Ev args base i (word x)) :
    Ev args base (.intCast (.int .i128 false) i) (mask (wide x)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_intCast, h]
  show valIntCast? _ _ = _
  unfold valIntCast? word
  rw [evalIntToIntCast_unsigned .i64 .i128 false _]
  refine congrArg (fun x => some (Val.scalar ⟨.i128, false, x⟩)) ?_
  apply BitVec.eq_of_toNat_eq
  unfold wide
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show x % 2 ^ 128 % 18446744073709551616 % 340282366920938463463374607431768211456 % 2 ^ 128 = _
  omega

theorem ev_narrow {i : SymValV2} {x : Mask} (h : Ev args base i (mask x)) : Ev args base (.intCast (.int .i64 false) i) (word (word64 x)) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_intCast, h]
  show valIntCast? _ _ = _
  unfold valIntCast? mask
  rw [evalIntToIntCast_unsigned .i128 .i64 false _]
  refine congrArg (fun x => some (Val.scalar ⟨.i64, false, x⟩)) ?_
  apply BitVec.eq_of_toNat_eq
  unfold word64
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show x.toNat % 340282366920938463463374607431768211456 % 18446744073709551616 % 2 ^ 128 = _
  have := x.isLt
  omega
end Calculate

section Slices
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.MirWp.V2Memory.Internal

theorem validate_get {ty : MirTy} {bs : List AllocByte} {size : Nat} :
    ∀ {n off : Nat}, validateSliceElemsV2 ty bs size off n = .ok () → ∀ k, k < n →
      ∃ v, decodeValV2 profileV2TargetEndian ty ((bs.drop (off + k * size)).take size) = .ok (some v) := by
  intro n
  induction n with
  | zero => intro off _ k l; omega
  | succ n ih =>
    intro off h k l
    unfold validateSliceElemsV2 at h
    dsimp only at h
    cases e : decodeValV2 profileV2TargetEndian ty ((bs.drop off).take size) with
    | error x => rw [e] at h; cases h
    | ok x =>
      cases x with
      | none => rw [e] at h; cases h
      | some v =>
        rw [e] at h
        cases k with
        | zero => exact ⟨v, by rw [Nat.zero_mul, Nat.add_zero]; exact e⟩
        | succ k =>
          obtain ⟨v', h'⟩ := ih h k (by omega)
          refine ⟨v', ?_⟩
          rw [show off + (k + 1) * size = off + size + k * size by rw [Nat.succ_mul]; omega]
          exact h'

theorem found_small {aid : AllocId} {a : Allocation} :
    ∀ {l : List Allocation} {seen : List AllocId}, allocIdsValid seen l = true → findAllocation aid l = some a →
      a.bytes.length < 9223372036854775808 := by
  intro l
  induction l with
  | nil => intro _ _ h; unfold findAllocation at h; cases h
  | cons x xs ih =>
    intro seen v h
    unfold allocIdsValid at v
    simp only [Bool.and_eq_true] at v
    unfold findAllocation at h
    split at h
    · cases h; exact Nat.blt_eq.mp v.1.1.2
    · exact ih v.2 h

-- What a valid shared slice of plain structs provides for each element: its address and its value.
theorem slice_get {m : MemoryState} {ty : MirTy} {size al : Nat} {p : PtrVal} {len : UInt64}
    (small : ∀ aid a, findAllocation aid m.allocations = some a → a.bytes.length < 9223372036854775808)
    (lay : layoutOfTyV2 ty = some ⟨size, al⟩) (pos : size ≠ 0) (plain : v2IsIntMirTy ty = false)
    (sized : (!isSizedNoRefV2Ty ty && !isOwnedDataTyV2 ty) = false) (cell : tyContainsUnsafeCellOrAtomic ty = false)
    (step : size % 2 ^ al = 0)
    (valid : refValidInMem m .shared (.slice ty) (.slicePtr p len) = .ok ()) {k : Nat} (l : k < len.toNat) :
    ∃ a v, p.allocId = some a ∧ p.offsetBytes.toNat + k * size < 18446744073709551616 ∧
      loadIndirectV2 m ty ⟨a, p.offsetBytes.toNat + k * size⟩ = .ok (some v) ∧
      sliceElemAddrV2 m ty p len.toNat [.constantIndex k (k + 1) false] =
        .ok (ty, a, p.offsetBytes.toNat + k * size) := by
  rw [refValidInMem_slice_nonint_eq m .shared ty p len plain, sized, lay] at valid
  have valid : sliceNonIntBody m false ty ⟨size, al⟩ p len = .ok () := valid
  unfold sliceNonIntBody at valid
  split at valid
  · cases valid
  · split at valid
    · cases valid
    · rename_i _ optAlloc raw
      have some' : (Nat.beq len.toNat 0 || Nat.beq size 0) = false := by
        rw [Bool.or_eq_false_iff]
        constructor
        · cases h : Nat.beq len.toNat 0 with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true h; omega
        · cases h : Nat.beq size 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) pos
      rw [some'] at valid
      cases optAlloc with
      | none => cases valid
      | some a =>
        have valid : (if tyContainsUnsafeCellOrAtomic ty = true then _ else _) = Except.ok () := valid
        rw [cell] at valid
        have valid : (match validateSliceElemsV2 ty a.bytes size p.offsetBytes.toNat len.toNat with
          | .error k => .error k
          | .ok () => _) = Except.ok () := valid
        cases elems : validateSliceElemsV2 ty a.bytes size p.offsetBytes.toNat len.toNat with
        | error e => rw [elems] at valid; cases valid
        | ok u =>
          obtain ⟨v, dec⟩ := validate_get elems k l
          unfold sliceRefRawCheck at raw
          dsimp only at raw
          split at raw
          · cases raw
          · cases id : p.allocId with
            | none =>
              rw [id] at raw
              dsimp only at raw
              split at raw
              · cases raw
              · split at raw <;> cases raw
            | some aid =>
              rw [id] at raw
              dsimp only at raw
              cases found : findAllocation aid m.allocations with
              | none => rw [found] at raw; cases raw
              | some b =>
                rw [found] at raw
                dsimp only at raw
                split at raw
                · cases raw
                · rename_i good
                  split at raw
                  · cases raw
                  · have same : b = a := by injection raw with x; injection x
                    subst same
                    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at good
                    obtain ⟨⟨live, bounds⟩, align⟩ := good
                    unfold isInBounds at bounds
                    have bounds := Nat.le_of_ble_eq_true bounds
                    unfold isAligned at align
                    rw [Bool.and_eq_true] at align
                    obtain ⟨al1, al2⟩ := align
                    have al2 := Nat.eq_of_beq_eq_true al2
                    have small := small aid b found
                    have inside : k * size + size ≤ len.toNat * size := by
                      have := Nat.mul_le_mul_right size (show k + 1 ≤ len.toNat from l)
                      rw [Nat.succ_mul] at this; exact this
                    have bounds' : isInBounds b (p.offsetBytes.toNat + k * size) size = true := by
                      unfold isInBounds; exact Nat.ble_eq.mpr (by omega)
                    have align' : isAligned b (p.offsetBytes.toNat + k * size) al = true := by
                      unfold isAligned
                      rw [Bool.and_eq_true]
                      refine ⟨al1, ?_⟩
                      have : (p.offsetBytes.toNat + k * size) % 2 ^ al = 0 := by
                        rw [Nat.add_mod, Nat.mul_mod, step, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
                        exact al2
                      exact Nat.beq_eq.mpr this
                    refine ⟨aid, v, rfl, by omega, ?_, ?_⟩
                    · unfold loadIndirectV2 readBytes
                      rw [lay]
                      dsimp only
                      rw [found]
                      dsimp only
                      have z : Nat.beq size 0 = false := by
                        cases h : Nat.beq size 0 with
                        | false => rfl
                        | true => exact absurd (Nat.eq_of_beq_eq_true h) pos
                      rw [z, live, bounds', align']
                      exact dec
                    · unfold sliceElemAddrV2 constantIndexOffset
                      rw [lay]
                      dsimp only
                      have c1 : Nat.ble (k + 1) len.toNat = true := Nat.ble_eq.mpr l
                      have c2 : Nat.blt k len.toNat = true := Nat.blt_eq.mpr l
                      rw [c1, c2]
                      rw [show projectMemoryLayoutV2 ty [] = .ok (ty, 0) by unfold projectMemoryLayoutV2; rfl, id]
                      dsimp only
                      rw [found]
                      simp [live, bounds', align']
end Slices

section Decoding
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp

theorem decode_int {w : IntWidth} {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int w false) bs = .ok (some v)) :
    ∃ b : BitVec 128, v = .scalar ⟨w, false, b⟩ ∧ b.toNat < intWidthModulus w := by
  unfold decodeValV2 decodeVal at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · rename_i v' e
          unfold evalConstLit at e
          cases e
        · cases h
      · split at h
        · cases h
        · split at h
          · rename_i v' e
            injection h with h
            injection h with h
            subst h
            unfold evalConstLit at e
            dsimp only at e
            split at e
            · cases e
            · injection e with e
              refine ⟨_, e.symm, ?_⟩
              rw [toNat_truncateBits]
              exact Nat.mod_lt _ (intWidth_modulus_pos w)
          · cases h

theorem fields_cons {bs : List AllocByte} {o : Nat} {os : List Nat} {w : IntWidth} {ts : List MirTy} {vs : List Val}
    (h : decodeStructFieldsV2 profileV2TargetEndian bs (o :: os) (.int w false :: ts) = .ok (some vs)) :
    ∃ (b : BitVec 128) (rest : List Val), vs = .scalar ⟨w, false, b⟩ :: rest ∧ b.toNat < intWidthModulus w ∧
      decodeStructFieldsV2 profileV2TargetEndian bs os ts = .ok (some rest) := by
  unfold decodeStructFieldsV2 at h
  split at h
  · cases h
  · split at h
    all_goals first
      | (rename_i v vs' d r
         injection h with h
         injection h with h
         obtain ⟨b, e, l⟩ := decode_int d
         subst e
         exact ⟨b, vs', h.symm, l, r⟩)
      | cases h

theorem fields_nil {bs : List AllocByte} {vs : List Val}
    (h : decodeStructFieldsV2 profileV2TargetEndian bs [] [] = .ok (some vs)) : vs = [] := by
  unfold decodeStructFieldsV2 at h
  injection h with h
  injection h with h
  exact h.symm

theorem word_of (b : BitVec 128) : Val.scalar ⟨.i64, false, b⟩ = word b.toNat := by
  unfold word; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

structure Row.Small (r : Row) : Prop where
  kind : r.kind < 18446744073709551616
  next : r.next < 18446744073709551616
  other : r.other < 18446744073709551616
  callee : r.callee < 18446744073709551616
  owner : r.owner < 18446744073709551616
  address : r.address < 18446744073709551616
  base : r.base < 18446744073709551616
  made : r.made < 18446744073709551616
  low : r.low < 18446744073709551616
  high : r.high < 18446744073709551616
  moves : r.moves < 18446744073709551616
  a : r.a < 18446744073709551616
  b : r.b < 18446744073709551616
  c : r.c < 18446744073709551616
  d : r.d < 18446744073709551616
  bank : r.bank < 18446744073709551616

structure Contract.Small (c : Contract) : Prop where
  entry : c.entry < 18446744073709551616
  kind : c.kind < 18446744073709551616
  never : c.never < 18446744073709551616
  early : c.early < 18446744073709551616
  undef : c.undef < 18446744073709551616
  saves : c.saves < 18446744073709551616
  part : c.part < 18446744073709551616
  lands : c.lands < 18446744073709551616
  quiet : c.quiet < 18446744073709551616
  home : ∀ j, c.home j < 18446744073709551616

theorem decode_row {bs : List AllocByte} {vs : List Val} {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 o28 o29 o30 : Nat}
    (h : decodeStructFieldsV2 profileV2TargetEndian bs [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30]
      ([.int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false]) = .ok (some vs)) : ∃ r : Row, Row.Small r ∧ Val.tuple vs = rowVal r := by
  obtain ⟨b0, t0, e0, l0, h⟩ := fields_cons h
  obtain ⟨b1, t1, e1, l1, h⟩ := fields_cons h
  obtain ⟨b2, t2, e2, l2, h⟩ := fields_cons h
  obtain ⟨b3, t3, e3, l3, h⟩ := fields_cons h
  obtain ⟨b4, t4, e4, l4, h⟩ := fields_cons h
  obtain ⟨b5, t5, e5, l5, h⟩ := fields_cons h
  obtain ⟨b6, t6, e6, l6, h⟩ := fields_cons h
  obtain ⟨b7, t7, e7, l7, h⟩ := fields_cons h
  obtain ⟨b8, t8, e8, l8, h⟩ := fields_cons h
  obtain ⟨b9, t9, e9, l9, h⟩ := fields_cons h
  obtain ⟨b10, t10, e10, l10, h⟩ := fields_cons h
  obtain ⟨b11, t11, e11, l11, h⟩ := fields_cons h
  obtain ⟨b12, t12, e12, l12, h⟩ := fields_cons h
  obtain ⟨b13, t13, e13, l13, h⟩ := fields_cons h
  obtain ⟨b14, t14, e14, l14, h⟩ := fields_cons h
  obtain ⟨b15, t15, e15, l15, h⟩ := fields_cons h
  obtain ⟨b16, t16, e16, l16, h⟩ := fields_cons h
  obtain ⟨b17, t17, e17, l17, h⟩ := fields_cons h
  obtain ⟨b18, t18, e18, l18, h⟩ := fields_cons h
  obtain ⟨b19, t19, e19, l19, h⟩ := fields_cons h
  obtain ⟨b20, t20, e20, l20, h⟩ := fields_cons h
  obtain ⟨b21, t21, e21, l21, h⟩ := fields_cons h
  obtain ⟨b22, t22, e22, l22, h⟩ := fields_cons h
  obtain ⟨b23, t23, e23, l23, h⟩ := fields_cons h
  obtain ⟨b24, t24, e24, l24, h⟩ := fields_cons h
  obtain ⟨b25, t25, e25, l25, h⟩ := fields_cons h
  obtain ⟨b26, t26, e26, l26, h⟩ := fields_cons h
  obtain ⟨b27, t27, e27, l27, h⟩ := fields_cons h
  obtain ⟨b28, t28, e28, l28, h⟩ := fields_cons h
  obtain ⟨b29, t29, e29, l29, h⟩ := fields_cons h
  obtain ⟨b30, t30, e30, l30, h⟩ := fields_cons h
  have last := fields_nil h
  refine ⟨⟨b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21.toNat, b22.toNat, b23.toNat, b24.toNat, b25.toNat, b26.toNat, b27.toNat, b28.toNat, b29.toNat, b30.toNat⟩, ⟨l0, l1, l2, l3, l4, l5, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30⟩, ?_⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, last]
  unfold rowVal mask
  dsimp only
  rw [← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of, ← word_of]

theorem decode_contract {bs : List AllocByte} {vs : List Val} {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 o28 o29 o30 o31 o32 : Nat}
    (h : decodeStructFieldsV2 profileV2TargetEndian bs [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32]
      ([.int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i128 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false, .int .i64 false]) = .ok (some vs)) : ∃ r : Contract, Contract.Small r ∧ Val.tuple vs = contractVal r := by
  obtain ⟨b0, t0, e0, l0, h⟩ := fields_cons h
  obtain ⟨b1, t1, e1, l1, h⟩ := fields_cons h
  obtain ⟨b2, t2, e2, l2, h⟩ := fields_cons h
  obtain ⟨b3, t3, e3, l3, h⟩ := fields_cons h
  obtain ⟨b4, t4, e4, l4, h⟩ := fields_cons h
  obtain ⟨b5, t5, e5, l5, h⟩ := fields_cons h
  obtain ⟨b6, t6, e6, l6, h⟩ := fields_cons h
  obtain ⟨b7, t7, e7, l7, h⟩ := fields_cons h
  obtain ⟨b8, t8, e8, l8, h⟩ := fields_cons h
  obtain ⟨b9, t9, e9, l9, h⟩ := fields_cons h
  obtain ⟨b10, t10, e10, l10, h⟩ := fields_cons h
  obtain ⟨b11, t11, e11, l11, h⟩ := fields_cons h
  obtain ⟨b12, t12, e12, l12, h⟩ := fields_cons h
  obtain ⟨b13, t13, e13, l13, h⟩ := fields_cons h
  obtain ⟨b14, t14, e14, l14, h⟩ := fields_cons h
  obtain ⟨b15, t15, e15, l15, h⟩ := fields_cons h
  obtain ⟨b16, t16, e16, l16, h⟩ := fields_cons h
  obtain ⟨b17, t17, e17, l17, h⟩ := fields_cons h
  obtain ⟨b18, t18, e18, l18, h⟩ := fields_cons h
  obtain ⟨b19, t19, e19, l19, h⟩ := fields_cons h
  obtain ⟨b20, t20, e20, l20, h⟩ := fields_cons h
  obtain ⟨b21, t21, e21, l21, h⟩ := fields_cons h
  obtain ⟨b22, t22, e22, l22, h⟩ := fields_cons h
  obtain ⟨b23, t23, e23, l23, h⟩ := fields_cons h
  obtain ⟨b24, t24, e24, l24, h⟩ := fields_cons h
  obtain ⟨b25, t25, e25, l25, h⟩ := fields_cons h
  obtain ⟨b26, t26, e26, l26, h⟩ := fields_cons h
  obtain ⟨b27, t27, e27, l27, h⟩ := fields_cons h
  obtain ⟨b28, t28, e28, l28, h⟩ := fields_cons h
  obtain ⟨b29, t29, e29, l29, h⟩ := fields_cons h
  obtain ⟨b30, t30, e30, l30, h⟩ := fields_cons h
  obtain ⟨b31, t31, e31, l31, h⟩ := fields_cons h
  obtain ⟨b32, t32, e32, l32, h⟩ := fields_cons h
  have last := fields_nil h
  refine ⟨⟨b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4, b5, b6, b7, b8, b9, b10.toNat, b11.toNat, b12.toNat, b13.toNat, b14.toNat, fun j => match j with | 19 => b15.toNat | 20 => b16.toNat | 21 => b17.toNat | 22 => b18.toNat | 23 => b19.toNat | 24 => b20.toNat | 25 => b21.toNat | 26 => b22.toNat | 27 => b23.toNat | 28 => b24.toNat | 40 => b25.toNat | 41 => b26.toNat | 42 => b27.toNat | 43 => b28.toNat | 44 => b29.toNat | 45 => b30.toNat | 46 => b31.toNat | 47 => b32.toNat | _ => 0⟩, ⟨l0, l1, l2, l3, l10, l11, l12, l13, l14, fun j => by dsimp only; split <;> first | assumption | decide⟩, ?_⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, last]
  rw [word_of b0, word_of b1, word_of b2, word_of b3, word_of b10, word_of b11, word_of b12, word_of b13, word_of b14, word_of b15, word_of b16, word_of b17, word_of b18, word_of b19, word_of b20, word_of b21, word_of b22, word_of b23, word_of b24, word_of b25, word_of b26, word_of b27, word_of b28, word_of b29, word_of b30, word_of b31, word_of b32]
  rfl

theorem struct_fields {l : StructLayout} {fs : List MirTy} {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.struct_ l fs) bs = .ok (some v)) :
    ∃ vs, v = .tuple vs ∧ decodeStructFieldsV2 profileV2TargetEndian bs l.fieldOffsets fs = .ok (some vs) := by
  unfold decodeValV2 at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · rename_i vs e
        injection h with h
        injection h with h
        exact ⟨vs, h.symm, e⟩

theorem loaded_value {m : MemoryState} {ty : MirTy} {a : MemPlace} {v : Val} (h : loadIndirectV2 m ty a = .ok (some v)) :
    ∃ bs, decodeValV2 profileV2TargetEndian ty bs = .ok (some v) := by
  unfold loadIndirectV2 at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact ⟨_, h⟩

theorem row_value {bs : List AllocByte} {v : Val} (h : decodeValV2 profileV2TargetEndian Captured.ty_0 bs = .ok (some v)) :
    ∃ r : Row, Row.Small r ∧ v = rowVal r := by
  obtain ⟨vs, e, h⟩ := struct_fields h
  obtain ⟨r, s, g⟩ := decode_row h
  exact ⟨r, s, e.trans g⟩

theorem contract_value {bs : List AllocByte} {v : Val} (h : decodeValV2 profileV2TargetEndian Captured.ty_1 bs = .ok (some v)) :
    ∃ c : Contract, Contract.Small c ∧ v = contractVal c := by
  obtain ⟨vs, e, h⟩ := struct_fields h
  obtain ⟨r, s, g⟩ := decode_contract h
  exact ⟨r, s, e.trans g⟩
end Decoding

section Walk
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.SccSharding Anneal.LoopInvV2

theorem set_same {α : Type} : ∀ {l l' : List α} {k : Nat} {a : α}, Trusted.MirSemantics.getElem? l k = some a →
    Trusted.MirSemantics.setElem? l k a = some l' → l' = l
  | [], _, _, _, h, _ => by cases h
  | x :: xs, l', 0, a, h, g => by cases h; cases g; rfl
  | x :: xs, l', k + 1, a, h, g => by
    dsimp only [Trusted.MirSemantics.getElem?] at h
    dsimp only [Trusted.MirSemantics.setElem?] at g
    cases e : Trusted.MirSemantics.setElem? xs k a with
    | none => rw [e] at g; cases g
    | some r => rw [e] at g; cases g; rw [set_same h e]

-- Execution from the frame f ends well.
def Good (p : Program) (cm : CallerMemory) (args : List Val) (post : TerminalOut → Prop) (f : SymFrameV2) : Prop :=
  ∀ ls, BinChunkTree.wf f.locals = true → concretizeLocalsV2From args (entryMemoryWithCaller cm) f.locals = some ls →
    RunsV2 p post (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) cm (entryMemoryWithCaller cm))

theorem drop_cons {α : Type} : ∀ {l : List α} {k : Nat} {a : α} {r : List α}, l.drop k = a :: r →
    Trusted.MirSemantics.getElem? l k = some a ∧ l.drop (k + 1) = r ∧ k + 1 ≤ l.length
  | [], k, _, _, h => by rw [List.drop_nil] at h; cases h
  | x :: l, 0, _, _, h => by cases h; exact ⟨rfl, rfl, Nat.succ_le_succ (Nat.zero_le _)⟩
  | x :: l, k + 1, _, _, h => by
    obtain ⟨a, b, c⟩ := drop_cons (l := l) (k := k) h
    exact ⟨a, b, Nat.succ_le_succ c⟩

theorem drop_end {α : Type} : ∀ {l : List α} {k : Nat}, l.drop k = [] → k ≤ l.length →
    Trusted.MirSemantics.getElem? l k = none ∧ Nat.beq k l.length = true
  | [], 0, _, _ => ⟨rfl, rfl⟩
  | [], k + 1, _, h => absurd h (Nat.not_succ_le_zero k)
  | x :: l, 0, h, _ => by cases h
  | x :: l, k + 1, h, u => drop_end (l := l) (k := k) h (Nat.le_of_succ_le_succ u)

end Walk

section Loads
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.MirWp.V2Memory.Internal

-- An element read from a slice: everything the run asks of it.
structure Reads (args : List Val) (base : MemoryState) (ty : MirTy) (arg k : Nat) (v : Val) : Prop where
  value : ∀ x : BitVec 128, x.toNat = k → ∀ i, Ev args base i (.scalar ⟨.isize, false, x⟩) →
    Ev args base (.load .entry (.sliceDynElemPtr .entry ty (.arg arg) i) ty) v
  inside : ∀ x : BitVec 128, x.toNat = k → ∀ i, Ev args base i (.scalar ⟨.isize, false, x⟩) →
    symObligationHoldsV2From args base (.sliceDynElemValid .entry ty (.arg arg) i)
  readable : ∀ x : BitVec 128, x.toNat = k → ∀ i, Ev args base i (.scalar ⟨.isize, false, x⟩) →
    symObligationHoldsV2From args base (.readable .entry (.sliceDynElemPtr .entry ty (.arg arg) i) ty)
  typed : checkValV2 v ty = true
  flat : refsValidInMem base ty v = true

theorem reads_of {args : List Val} {base : MemoryState} {ty : MirTy} {arg k : Nat} {v : Val} {p : PtrVal} {len : UInt64}
    {size al a : Nat} (given : Ev args base (.arg arg) (.slicePtr p len)) (lay : layoutOfTyV2 ty = some ⟨size, al⟩)
    (sized : isUnsizedTy ty = false) (plain : isRefTy ty = false) (id : p.allocId = some a)
    (fits : p.offsetBytes.toNat + k * size < 18446744073709551616)
    (load : loadIndirectV2 base ty ⟨a, p.offsetBytes.toNat + k * size⟩ = .ok (some v))
    (addr : sliceElemAddrV2 base ty p len.toNat [.constantIndex k (k + 1) false] = .ok (ty, a, p.offsetBytes.toNat + k * size))
    (typed : checkValV2 v ty = true) (flat : refsValidInMem base ty v = true) : Reads args base ty arg k v := by
  have two : Nat.blt (p.offsetBytes.toNat + k * size) (Nat.pow 2 64) = true := Nat.blt_eq.mpr fits
  have ptr : ∀ x : BitVec 128, x.toNat = k → ∀ i, Ev args base i (.scalar ⟨.isize, false, x⟩) →
      Ev args base (.sliceDynElemPtr .entry ty (.arg arg) i) (.ptr ⟨some a, UInt64.ofNat (p.offsetBytes.toNat + k * size), .isize⟩) := by
    intro x e i h
    subst e
    unfold Ev at *
    rw [SymValV2.evalFrom_sliceDynElemPtr, given, h]
    show valSliceConstElemPtr? base ty (.slicePtr p len) x.toNat (x.toNat + 1) false = _
    unfold valSliceConstElemPtr?
    dsimp only
    rw [addr]
    dsimp only
    rw [two]
    rfl
  have offset : (UInt64.ofNat (p.offsetBytes.toNat + k * size)).toNat = p.offsetBytes.toNat + k * size :=
    symU64_ofNat_toNat_of_blt two
  have read : readMemPtrV2 base ty ⟨some a, UInt64.ofNat (p.offsetBytes.toNat + k * size), .isize⟩ = .ok v := by
    unfold readMemPtrV2
    rw [sized, lay]
    dsimp only
    rw [offset, load, plain]
    rfl
  refine ⟨?_, ?_, ?_, typed, flat⟩
  · intro x e i h
    have q := ptr x e i h
    unfold Ev at *
    rw [SymValV2.evalFrom_load, q]
    show valLoadMem? base ty (.ptr _) = _
    unfold valLoadMem?
    dsimp only
    rw [read]
  · intro x e i h
    refine ⟨base, p, len, ⟨.isize, false, x⟩, a, p.offsetBytes.toNat + k * size, rfl, given, h, rfl, rfl, ?_, two⟩
    subst e
    exact addr
  · intro x e i h
    exact ⟨base, _, v, rfl, ptr x e i h, read⟩

theorem ev_cast {args : List Val} {base : MemoryState} {w v : IntWidth} {i : SymValV2} {x : BitVec 128}
    (big : intWidthModulus w = 18446744073709551616) (big' : intWidthModulus v = 18446744073709551616)
    (h : Ev args base i (.scalar ⟨v, false, x⟩)) (l : x.toNat < 18446744073709551616) :
    Ev args base (.intCast (.int w false) i) (.scalar ⟨w, false, x⟩) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_intCast, h]
  show valIntCast? _ _ = _
  unfold valIntCast?
  rw [evalIntToIntCast_unsigned v w false x, big, big']
  refine congrArg (fun x => some (Val.scalar ⟨w, false, x⟩)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  show x.toNat % 18446744073709551616 % 18446744073709551616 % 2 ^ 128 = _
  omega

theorem ev_add {args : List Val} {base : MemoryState} {i j : SymValV2} {x y : BitVec 128}
    (h : Ev args base i (.scalar ⟨.isize, false, x⟩)) (g : Ev args base j (.scalar ⟨.isize, false, y⟩))
    (l : x.toNat + y.toNat < 18446744073709551616) :
    Ev args base (.binOp .add i j) (.scalar ⟨.isize, false, x + y⟩) := by
  unfold Ev at *
  rw [SymValV2.evalFrom_binOp, h, g]
  dsimp only
  unfold valBinOp?
  rw [evalBinOp_add_unsigned_eq .isize (show x.toNat < 18446744073709551616 by omega) (show y.toNat < 18446744073709551616 by omega)]
  refine congrArg (fun x => some (Val.scalar ⟨.isize, false, x⟩)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_add]
  show (x.toNat + y.toNat) % 18446744073709551616 % 2 ^ 128 = _
  omega

theorem ev_len {args : List Val} {base : MemoryState} {arg n : Nat} {p : PtrVal} {len : UInt64}
    (given : Ev args base (.arg arg) (.slicePtr p len)) (e : len.toNat = n) :
    Ev args base (.sliceLen (.arg arg)) (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) := by
  subst e
  unfold Ev at *
  rw [SymValV2.evalFrom_sliceLen, given]
  show some (Val.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩) = _
  have l : (BitVec.ofNat 128 len.toNat).toNat < 18446744073709551616 := by
    rw [BitVec.toNat_ofNat]; have : len.toNat < 18446744073709551616 := len.toBitVec.isLt; omega
  have : truncateBits .isize (BitVec.ofNat 128 len.toNat) = BitVec.ofNat 128 len.toNat := truncateBits_of_toNat_lt l
  rw [this]

-- Every element of a valid slice, given what one decodes to.
theorem collect {α : Type} {P : Nat → α → Prop} : ∀ {n : Nat}, (∀ k, k < n → ∃ r, P k r) →
    ∃ l : List α, l.length = n ∧ ∀ (k : Nat) (r : α), l[k]? = some r → P k r
  | 0, _ => ⟨[], rfl, fun k r h => by simp at h⟩
  | n + 1, h => by
    obtain ⟨l, len, all⟩ := collect (n := n) (fun k u => h k (Nat.lt_succ_of_lt u))
    obtain ⟨r, last⟩ := h n (Nat.lt_succ_self n)
    refine ⟨l ++ [r], by rw [List.length_append, len]; rfl, ?_⟩
    intro k s g
    by_cases u : k < l.length
    · rw [List.getElem?_append_left u] at g; exact all k s g
    · rw [List.getElem?_append_right (Nat.le_of_not_lt u)] at g
      have z : k - l.length = 0 := by
        cases e : k - l.length with
        | zero => rfl
        | succ m => rw [e] at g; simp at g
      rw [z] at g
      have : k = n := by omega
      subst this
      injection g with g
      subst g
      exact last
end Loads

section Values
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp

-- What a value in a run of `check` is, and which kind it is of. An environment lists such values; the evaluator below only
-- sees their kinds, so that the kernel can compute with it.
inductive D where
  | word (w : IntWidth) (n : Nat)
  | mask (x : Mask)
  | truth (b : Bool)
  | nothing
  | row (r : Row)
  | contract (c : Contract)
  | list (rows : Bool) (p : PtrVal) (n : UInt64)

inductive K where
  | word (w : IntWidth) | mask | truth | nothing | row | contract | list (rows : Bool)

noncomputable def D.val : D → Val
  | .word w n => .scalar ⟨w, false, BitVec.ofNat 128 n⟩
  | .mask x => Spec.mask x
  | .truth b => .bool b
  | .nothing => .unit
  | .row r => rowVal r
  | .contract c => contractVal c
  | .list _ p n => .slicePtr p n

def D.kind : D → K
  | .word w _ => .word w
  | .mask _ => .mask
  | .truth _ => .truth
  | .nothing => .nothing
  | .row _ => .row
  | .contract _ => .contract
  | .list b _ _ => .list b

def D.fields : D → List D
  | .row r => [.word .i64 r.kind, .word .i64 r.next, .word .i64 r.other, .word .i64 r.callee, .word .i64 r.owner, .word .i64 r.address,
      .mask r.names, .mask r.sets, .mask r.reads, .mask r.writes, .mask r.load, .mask r.store, .mask r.spoil, .mask r.direct,
      .mask r.toLocal, .mask r.toSlot, .mask r.loc, .mask r.slot, .mask r.kept, .mask r.old, .mask r.unset, .word .i64 r.base, .word .i64 r.made,
      .word .i64 r.low, .word .i64 r.high, .word .i64 r.moves, .word .i64 r.a, .word .i64 r.b, .word .i64 r.c, .word .i64 r.d, .word .i64 r.bank]
  | .contract c => [.word .i64 c.entry, .word .i64 c.kind, .word .i64 c.never, .word .i64 c.early, .mask c.inn, .mask c.out,
      .mask c.args, .mask c.ret, .mask c.keeps, .mask c.unset, .word .i64 c.undef, .word .i64 c.saves, .word .i64 c.part, .word .i64 c.lands, .word .i64 c.quiet,
      .word .i64 (c.home 19), .word .i64 (c.home 20), .word .i64 (c.home 21), .word .i64 (c.home 22), .word .i64 (c.home 23), .word .i64 (c.home 24), .word .i64 (c.home 25),
      .word .i64 (c.home 26), .word .i64 (c.home 27), .word .i64 (c.home 28), .word .i64 (c.home 40), .word .i64 (c.home 41), .word .i64 (c.home 42),
      .word .i64 (c.home 43), .word .i64 (c.home 44), .word .i64 (c.home 45), .word .i64 (c.home 46), .word .i64 (c.home 47)]
  | _ => []

def K.fields : K → List K
  | .row => List.replicate 6 (.word .i64) ++ List.replicate 15 .mask ++ List.replicate 10 (.word .i64)
  | .contract => List.replicate 4 (.word .i64) ++ List.replicate 6 .mask ++ List.replicate 23 (.word .i64)
  | _ => []

def half : IntWidth → Bool
  | .i64 => true
  | .isize => true
  | _ => false

def limit : Nat := 18446744073709551616

def elemOf : Bool → MirTy
  | true => Captured.ty_0
  | false => Captured.ty_1

def D.Fits (base : MemoryState) : D → Prop
  | .word w n => half w = true ∧ n < limit
  | .row r => Row.Small r
  | .contract c => Contract.Small c
  | .list b p n => refValidInMem base .shared (.slice (elemOf b)) (.slicePtr p n) = .ok () ∧
      checkValV2 (.slicePtr p n) (.ref .shared (.slice (elemOf b))) = true
  | _ => True

def at? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, k + 1 => at? l k

def eqW : IntWidth → IntWidth → Bool
  | .i64, .i64 => true
  | .isize, .isize => true
  | .i128, .i128 => true
  | _, _ => false

theorem eqW_ok {a b : IntWidth} (h : eqW a b = true) : a = b := by unfold eqW at h; split at h <;> first | rfl | cases h

-- The value of an expression, and its kind.
def binD : BinOp → D → D → Option D
  | .bitAnd, .mask a, .mask b => some (.mask (a &&& b))
  | .bitOr, .mask a, .mask b => some (.mask (a ||| b))
  | .eq, .mask a, .mask b => some (.truth (a == b))
  | .bitAnd, .truth a, .truth b => some (.truth (a && b))
  | .bitOr, .truth a, .truth b => some (.truth (a || b))
  | .bitAnd, .word .i64 a, .word .i64 b => some (.word .i64 (a &&& b))
  | .bitOr, .word .i64 a, .word .i64 b => some (.word .i64 (a ||| b))
  | .add, .word .i64 a, .word .i64 b => some (.word .i64 ((a + b) % 18446744073709551616))
  | .shr, .word .i64 a, .word .i64 b => some (.word .i64 (a >>> (b % 64)))
  | .eq, .word .i64 a, .word .i64 b => some (.truth (a == b))
  | .ne, .word .i64 a, .word .i64 b => some (.truth (!(a == b)))
  | .le, .word .i64 a, .word .i64 b => some (.truth (Nat.ble a b))
  | .lt, .word .i64 a, .word .i64 b => some (.truth (Nat.blt a b))
  | .ge, .word .i64 a, .word .i64 b => some (.truth (Nat.ble b a))
  | .eq, .word .isize a, .word .isize b => some (.truth (a == b))
  | .lt, .word .isize a, .word .isize b => some (.truth (Nat.blt a b))
  | _, _, _ => none

def binK : BinOp → K → K → Option K
  | .bitAnd, .mask, .mask => some .mask
  | .bitOr, .mask, .mask => some .mask
  | .eq, .mask, .mask => some .truth
  | .bitAnd, .truth, .truth => some .truth
  | .bitOr, .truth, .truth => some .truth
  | .bitAnd, .word .i64, .word .i64 => some (.word .i64)
  | .bitOr, .word .i64, .word .i64 => some (.word .i64)
  | .add, .word .i64, .word .i64 => some (.word .i64)
  | .shr, .word .i64, .word .i64 => some (.word .i64)
  | .eq, .word .i64, .word .i64 => some .truth
  | .ne, .word .i64, .word .i64 => some .truth
  | .le, .word .i64, .word .i64 => some .truth
  | .lt, .word .i64, .word .i64 => some .truth
  | .ge, .word .i64, .word .i64 => some .truth
  | .eq, .word .isize, .word .isize => some .truth
  | .lt, .word .isize, .word .isize => some .truth
  | _, _, _ => none

def litD : Val → Option D
  | .scalar ⟨.i128, false, x⟩ => some (.mask x)
  | .scalar ⟨.i64, false, x⟩ => if Nat.blt x.toNat limit then some (.word .i64 x.toNat) else none
  | .scalar ⟨.isize, false, x⟩ => if Nat.blt x.toNat limit then some (.word .isize x.toNat) else none
  | .bool b => some (.truth b)
  | .unit => some .nothing
  | _ => none

def den (env : List D) : Nat → SymValV2 → Option D
  | 0, _ => none
  | n + 1, e => match e with
    | .arg k => at? env k
    | .conc v => litD v
    | .sliceLen (.arg k) => match at? env k with
      | some (.list _ _ m) => some (.word .isize m.toNat)
      | _ => none
    | .projField k a => match den env n a with
      | some d => at? d.fields k
      | none => none
    | .unOp .not a => match den env n a with
      | some (.mask x) => some (.mask (~~~x))
      | some (.word .i64 x) => some (.word .i64 (nt x))
      | _ => none
    | .boolNot a => match den env n a with
      | some (.truth b) => some (.truth (!b))
      | _ => none
    | .intCast (.int w false) a => match den env n a with
      | some (.word v x) => if half w && half v then some (.word w x) else if eqW w .i128 && eqW v .i64 then some (.mask (wide x)) else none
      | some (.mask x) => if eqW w .i64 then some (.word .i64 (word64 x)) else none
      | _ => none
    | .binOp op a b => match den env n a, den env n b with
      | some x, some y => binD op x y
      | _, _ => none
    | _ => none

def kind (ks : List K) : Nat → SymValV2 → Option K
  | 0, _ => none
  | n + 1, e => match e with
    | .arg k => at? ks k
    | .conc v => (litD v).map D.kind
    | .sliceLen (.arg k) => match at? ks k with
      | some (.list _) => some (.word .isize)
      | _ => none
    | .projField k a => match kind ks n a with
      | some d => at? d.fields k
      | none => none
    | .unOp .not a => match kind ks n a with
      | some .mask => some .mask
      | some (.word .i64) => some (.word .i64)
      | _ => none
    | .boolNot a => match kind ks n a with
      | some .truth => some .truth
      | _ => none
    | .intCast (.int w false) a => match kind ks n a with
      | some (.word v) => if half w && half v then some (.word w) else if eqW w .i128 && eqW v .i64 then some .mask else none
      | some .mask => if eqW w .i64 then some (.word .i64) else none
      | _ => none
    | .binOp op a b => match kind ks n a, kind ks n b with
      | some x, some y => binK op x y
      | _, _ => none
    | _ => none

theorem at_map {α β : Type} (f : α → β) : ∀ (l : List α) (k : Nat), at? (l.map f) k = (at? l k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => at_map f l k

theorem at_mem {α : Type} : ∀ {l : List α} {k : Nat} {x : α}, at? l k = some x → x ∈ l
  | _ :: _, 0, _, h => by cases h; exact .head _
  | _ :: _, _ + 1, _, h => .tail _ (at_mem h)

theorem at_get {α : Type} : ∀ (l : List α) (k : Nat), at? l k = Trusted.MirSemantics.getElem? l k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => at_get l k

theorem fields_kind (d : D) : d.kind.fields = d.fields.map D.kind := by cases d <;> rfl

theorem bin_kind (op : BinOp) (x y : D) : binK op x.kind y.kind = (binD op x y).map D.kind := by
  have right : ∀ x : D, (∀ w n, x = .word w n → False) → binK op x.kind y.kind = (binD op x y).map D.kind := by
    intro x h
    cases x with
    | word w n => exact (h w n rfl).elim
    | _ => cases y with
      | word v m => cases v <;> cases op <;> rfl
      | _ => cases op <;> rfl
  cases x with
  | word w n => cases w <;> cases y with
    | word v m => cases v <;> cases op <;> rfl
    | _ => cases op <;> rfl
  | _ => exact right _ (fun _ _ h => by cases h)

-- The kind says what sort of value there is.
theorem kind_den {env : List D} : ∀ (n : Nat) (e : SymValV2), kind (env.map D.kind) n e = (den env n e).map D.kind
  | 0, _ => rfl
  | n + 1, e => by
    unfold kind den
    split
    · exact at_map _ _ _
    · rfl
    · rw [at_map]; rename_i k; cases at? env k with
      | none => rfl
      | some d => cases d <;> rfl
    · rw [kind_den n]; rename_i k a; cases den env n a with
      | none => rfl
      | some d => show at? d.kind.fields k = _; rw [fields_kind]; exact at_map _ _ _
    · rw [kind_den n]; rename_i a; cases den env n a with
      | none => rfl
      | some d => cases d <;> first | rfl | (rename_i w _; cases w <;> rfl)
    · rw [kind_den n]; rename_i a; cases den env n a with
      | none => rfl
      | some d => cases d <;> rfl
    · rw [kind_den n]; rename_i w a; cases den env n a with
      | none => rfl
      | some d => cases d <;> first | rfl | (dsimp only [Option.map, D.kind]; split <;> first | rfl | (split <;> rfl))
    · rw [kind_den n, kind_den n]; rename_i op a b; cases den env n a with
      | none => rfl
      | some x => cases den env n b with
        | none => rfl
        | some y => exact bin_kind op x y
    · rfl

variable {base : MemoryState}

theorem word_fits {w : IntWidth} {n : Nat} (h : (D.word w n).Fits base) : (BitVec.ofNat 128 n).toNat = n := by
  have : n < 18446744073709551616 := h.2
  rw [BitVec.toNat_ofNat]; omega

theorem half_modulus {w : IntWidth} (h : half w = true) : intWidthModulus w = limit := by
  cases w <;> first | rfl | cases h

theorem low_fits {w : IntWidth} {n : Nat} (h : (D.word w n).Fits base) : low (BitVec.ofNat 128 n) = n := by
  have : n < 18446744073709551616 := h.2
  unfold low; rw [word_fits h]; omega

theorem lit_ok {v : Val} {d : D} (h : litD v = some d) : v = d.val ∧ d.Fits base := by
  have back : ∀ x : BitVec 128, BitVec.ofNat 128 x.toNat = x := fun x => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold litD at h
  split at h
  · cases h; exact ⟨rfl, trivial⟩
  · split at h
    · rename_i l; cases h; exact ⟨congrArg (fun y => Val.scalar ⟨_, false, y⟩) (back _).symm, rfl, Nat.blt_eq.mp l⟩
    · cases h
  · split at h
    · rename_i l; cases h; exact ⟨congrArg (fun y => Val.scalar ⟨_, false, y⟩) (back _).symm, rfl, Nat.blt_eq.mp l⟩
    · cases h
  · cases h; exact ⟨rfl, trivial⟩
  · cases h; exact ⟨rfl, trivial⟩
  · cases h

theorem bin_ok {op : BinOp} {x y z : D} (hx : x.Fits base) (hy : y.Fits base) (h : binD op x y = some z) :
    valBinOp? op x.val y.val = some z.val ∧ z.Fits base := by
  have words : ∀ (w : IntWidth) (a b : Nat) (o : BinOp) (c : Bool), (D.word w a).Fits base → (D.word w b).Fits base →
      (binary o (.s w (BitVec.ofNat 128 a)) (.s w (BitVec.ofNat 128 b)) = some (.b c)) →
      valBinOp? o (D.word w a).val (D.word w b).val = some (D.truth c).val := fun w a b o c _ _ e => binary_ok e
  unfold binD at h
  split at h
  · cases h; exact ⟨binary_ok (x := .s .i128 _) (y := .s .i128 _) (z := .s .i128 _) rfl, trivial⟩
  · cases h; exact ⟨binary_ok (x := .s .i128 _) (y := .s .i128 _) (z := .s .i128 _) rfl, trivial⟩
  · cases h; exact ⟨binary_ok (x := .s .i128 _) (y := .s .i128 _) (z := .b _) rfl, trivial⟩
  · cases h; exact ⟨binary_ok (x := .b _) (y := .b _) (z := .b _) rfl, trivial⟩
  · cases h; exact ⟨binary_ok (x := .b _) (y := .b _) (z := .b _) rfl, trivial⟩
  · cases h; exact ⟨(word_ok hx.2 hy.2).1, rfl, and_lt hy.2⟩
  · cases h; exact ⟨(word_ok hx.2 hy.2).2.1, rfl, or_lt hx.2 hy.2⟩
  · cases h; exact ⟨(word_ok hx.2 hy.2).2.2.1, rfl, Nat.mod_lt _ (by decide)⟩
  · cases h; exact ⟨(word_ok hx.2 hy.2).2.2.2, rfl, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx.2⟩
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (low _ == low _)) = _; rw [low_fits hx, low_fits hy]
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (!(low _ == low _))) = _; rw [low_fits hx, low_fits hy]
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (Nat.ble (low _) (low _))) = _; rw [low_fits hx, low_fits hy]
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (Nat.blt (low _) (low _))) = _; rw [low_fits hx, low_fits hy]
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (Nat.ble (low _) (low _))) = _; rw [low_fits hx, low_fits hy]
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (low _ == low _)) = _; rw [low_fits hx, low_fits hy]
  · cases h; refine ⟨words _ _ _ _ _ hx hy ?_, trivial⟩
    show some (Num.b (Nat.blt (low _) (low _))) = _; rw [low_fits hx, low_fits hy]
  · cases h

theorem field_ok {d f : D} {k : Nat} (h : at? d.fields k = some f) (fits : d.Fits base) :
    f.Fits base ∧ ∃ vs, d.val = .tuple vs ∧ Trusted.MirSemantics.getElem? vs k = some f.val := by
  have get : ∀ (vs : List Val), vs = d.fields.map D.val → Trusted.MirSemantics.getElem? vs k = some f.val := by
    intro vs e; rw [e, ← at_get, at_map, h]; rfl
  cases d with
  | row r =>
    refine ⟨?_, _, rfl, get _ rfl⟩
    have s : Row.Small r := fits
    have m := at_mem h
    simp only [D.fields, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m <;> subst m <;>
      first | trivial | exact ⟨rfl, s.kind⟩ | exact ⟨rfl, s.next⟩ | exact ⟨rfl, s.other⟩ | exact ⟨rfl, s.callee⟩ | exact ⟨rfl, s.owner⟩ | exact ⟨rfl, s.address⟩ | exact ⟨rfl, s.base⟩ | exact ⟨rfl, s.made⟩ | exact ⟨rfl, s.low⟩ | exact ⟨rfl, s.high⟩ | exact ⟨rfl, s.moves⟩ | exact ⟨rfl, s.a⟩ | exact ⟨rfl, s.b⟩ | exact ⟨rfl, s.c⟩ | exact ⟨rfl, s.d⟩ | exact ⟨rfl, s.bank⟩
  | contract c =>
    refine ⟨?_, _, rfl, get _ rfl⟩
    have s : Contract.Small c := fits
    have m := at_mem h
    simp only [D.fields, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m | m <;> subst m <;>
      first | trivial | exact ⟨rfl, s.entry⟩ | exact ⟨rfl, s.kind⟩ | exact ⟨rfl, s.never⟩ | exact ⟨rfl, s.early⟩ | exact ⟨rfl, s.undef⟩ | exact ⟨rfl, s.saves⟩ | exact ⟨rfl, s.part⟩ | exact ⟨rfl, s.lands⟩ | exact ⟨rfl, s.quiet⟩ | exact ⟨rfl, s.home _⟩
  | _ => cases h

-- An expression evaluates to what `den` says.
theorem den_ok {env : List D} (fits : ∀ d ∈ env, d.Fits base) : ∀ (n : Nat) (e : SymValV2) (d : D), den env n e = some d →
    Ev (env.map D.val) base e d.val ∧ d.Fits base
  | 0, _, _, h => by cases h
  | n + 1, e, d, h => by
    unfold den at h
    split at h
    · exact ⟨ev_arg (by rw [← at_get, at_map, h]; rfl), fits d (at_mem h)⟩
    · obtain ⟨e, f⟩ := lit_ok (base := base) h
      subst e; exact ⟨rfl, f⟩
    · split at h
      · rename_i k _ b p m g
        have ev : Ev (env.map D.val) base (.arg k) (.slicePtr p m) := ev_arg (by rw [← at_get, at_map, g]; rfl)
        cases h
        have l : m.toNat < 18446744073709551616 := m.toBitVec.isLt
        exact ⟨ev_len ev rfl, rfl, l⟩
      · cases h
    · split at h
      · rename_i k a d' g
        obtain ⟨ev, f⟩ := den_ok fits n _ _ g
        obtain ⟨ff, vs, e, get⟩ := field_ok h f
        rw [e] at ev
        exact ⟨ev_field ev get, ff⟩
      · cases h
    · split at h
      · rename_i a x g
        obtain ⟨ev, _⟩ := den_ok fits n _ _ g
        cases h; exact ⟨ev_not ev, trivial⟩
      · rename_i a x g
        obtain ⟨ev, f⟩ := den_ok fits n _ _ g
        cases h; exact ⟨ev_flip f.2 ev, rfl, nt_lt _⟩
      · cases h
    · split at h
      · rename_i a b g
        obtain ⟨ev, _⟩ := den_ok fits n _ _ g
        cases h
        refine ⟨?_, trivial⟩
        unfold Ev at *; rw [SymValV2.evalFrom_boolNot, ev]; rfl
      · cases h
    · split at h
      · rename_i w a v x g
        obtain ⟨ev, f⟩ := den_ok fits n _ _ g
        split at h
        · rename_i hh
          rw [Bool.and_eq_true] at hh
          cases h
          exact ⟨ev_cast (half_modulus hh.1) (half_modulus hh.2) ev (by rw [word_fits f]; exact f.2), hh.1, f.2⟩
        · split at h
          · rename_i hh
            rw [Bool.and_eq_true] at hh
            cases eqW_ok hh.1; cases eqW_ok hh.2
            cases h
            exact ⟨ev_wide f.2 ev, trivial⟩
          · cases h
      · rename_i w a x g
        obtain ⟨ev, _⟩ := den_ok fits n _ _ g
        split at h
        · rename_i hh
          cases eqW_ok hh
          cases h
          exact ⟨ev_narrow ev, rfl, word_lt _⟩
        · cases h
      · cases h
    · split at h
      · rename_i op a b x y ga gb
        obtain ⟨ea, fa⟩ := den_ok fits n _ _ ga
        obtain ⟨eb, fb⟩ := den_ok fits n _ _ gb
        obtain ⟨e, f⟩ := bin_ok fa fb h
        refine ⟨?_, f⟩
        unfold Ev at *
        rw [SymValV2.evalFrom_binOp, ea, eb]; exact e
      · cases h
    · cases h
end Values

section Running
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.SccSharding Anneal.LoopInvV2

-- Equality on the forms of expressions the run meets.
def eqO : BinOp → BinOp → Bool
  | .bitAnd, .bitAnd => true
  | .bitOr, .bitOr => true
  | .add, .add => true
  | .shr, .shr => true
  | .eq, .eq => true
  | .ne, .ne => true
  | .lt, .lt => true
  | .le, .le => true
  | .ge, .ge => true
  | _, _ => false

def eqV : Val → Val → Bool
  | .scalar ⟨w, false, x⟩, .scalar ⟨v, false, y⟩ => eqW w v && x == y
  | .bool a, .bool b => a == b
  | .unit, .unit => true
  | _, _ => false

def eqE : Nat → SymValV2 → SymValV2 → Bool
  | 0, _, _ => false
  | n + 1, a, b => match a, b with
    | .arg i, .arg j => Nat.beq i j
    | .conc v, .conc w => eqV v w
    | .sliceLen a, .sliceLen b => eqE n a b
    | .projField i a, .projField j b => Nat.beq i j && eqE n a b
    | .unOp .not a, .unOp .not b => eqE n a b
    | .boolNot a, .boolNot b => eqE n a b
    | .intCast (.int w false) a, .intCast (.int v false) b => eqW w v && eqE n a b
    | .binOp o a b, .binOp o' a' b' => eqO o o' && (eqE n a a' && eqE n b b')
    | _, _ => false

theorem eqO_ok {a b : BinOp} (h : eqO a b = true) : a = b := by unfold eqO at h; split at h <;> first | rfl | cases h

theorem eqV_ok {a b : Val} (h : eqV a b = true) : a = b := by
  unfold eqV at h
  split at h
  · rw [Bool.and_eq_true] at h; rw [eqW_ok h.1, beq_iff_eq.mp h.2]
  · rw [beq_iff_eq.mp h]
  · rfl
  · cases h

theorem eqE_ok : ∀ {n : Nat} {a b : SymValV2}, eqE n a b = true → a = b
  | 0, _, _, h => by cases h
  | n + 1, a, b, h => by
    unfold eqE at h
    split at h
    · rw [Nat.eq_of_beq_eq_true h]
    · rw [eqV_ok h]
    · rw [eqE_ok h]
    · rw [Bool.and_eq_true] at h; rw [Nat.eq_of_beq_eq_true h.1, eqE_ok h.2]
    · rw [eqE_ok h]
    · rw [eqE_ok h]
    · rw [Bool.and_eq_true] at h; rw [eqW_ok h.1, eqE_ok h.2]
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h; rw [eqO_ok h.1, eqE_ok h.2.1, eqE_ok h.2.2]
    · cases h

-- The locals with storage statements as the bits of a number: one pass over the body instead of one for each local.
def marks : List StatementKind → Nat → Nat
  | [], m => m
  | s :: rest, m => marks rest (match s with
    | .storageLive id | .storageDead id => m ||| 2 ^ id
    | _ => m)

def marked : List BasicBlock → Nat → Nat
  | [], m => m
  | b :: rest, m => marked rest (marks b.statements m)

-- Locals that hold a value or, with none, have storage only.
abbrev Live (α : Type) := List (Nat × Option α)

section
variable (used : Nat)

-- A local that is not live is dead or, without storage statements, was never assigned. The list is in order of the locals.
def slotsOf : Live SymValV2 → Nat → List MirTy → List SymSlotV2
  | _, _, [] => []
  | [], x, ty :: tys => (match used.testBit x with
      | true => .dead
      | false => .uninit ty) :: slotsOf [] (x + 1) tys
  | (y, v) :: l, x, ty :: tys => match Nat.beq x y with
    | true => (match v with
      | some e => .val e
      | none => .uninit ty) :: slotsOf l (x + 1) tys
    | false => (match used.testBit x with
      | true => .dead
      | false => .uninit ty) :: slotsOf ((y, v) :: l) (x + 1) tys

noncomputable def cellsOf : Live D → Nat → List MirTy → List LocalSlot
  | _, _, [] => []
  | [], x, ty :: tys => (match used.testBit x with
      | true => .dead
      | false => liveUninitSlot ty) :: cellsOf [] (x + 1) tys
  | (y, v) :: l, x, ty :: tys => match Nat.beq x y with
    | true => (match v with
      | some d => .immediate (some d.val)
      | none => liveUninitSlot ty) :: cellsOf l (x + 1) tys
    | false => (match used.testBit x with
      | true => .dead
      | false => liveUninitSlot ty) :: cellsOf ((y, v) :: l) (x + 1) tys

-- The live locals among the slots from local x on.
noncomputable def strip : Nat → List MirTy → List SymSlotV2 → Option (Live SymValV2)
  | _, [], [] => some []
  | x, ty :: tys, s :: ss => match strip (x + 1) tys ss with
    | none => none
    | some l => match s with
      | .val e => some ((x, some e) :: l)
      | .dead => match used.testBit x with
        | true => some l
        | false => none
      | .uninit ty' => match symMirTyEq ty' ty with
        | true => match used.testBit x with
          | true => some ((x, none) :: l)
          | false => some l
        | false => none
      | _ => none
  | _, _, _ => none

theorem slots_here {l : Live SymValV2} {x : Nat} {v : Option SymValV2} {ty : MirTy} {tys : List MirTy} :
    slotsOf used ((x, v) :: l) x (ty :: tys) = (match v with
      | some e => .val e
      | none => .uninit ty) :: slotsOf used l (x + 1) tys := by
  show (match Nat.beq x x with
    | true => _
    | false => _) = _
  rw [Nat.beq_refl]

-- A local before the first of the list.
theorem slots_skip {l : Live SymValV2} {x : Nat} {ty : MirTy} {tys : List MirTy} (h : ∀ p ∈ l, x < p.1) :
    slotsOf used l x (ty :: tys) = (match used.testBit x with
      | true => .dead
      | false => .uninit ty) :: slotsOf used l (x + 1) tys := by
  cases l with
  | nil => rfl
  | cons p l =>
    obtain ⟨y, v⟩ := p
    show (match Nat.beq x y with
      | true => _
      | false => _) = _
    cases e : Nat.beq x y with
    | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_lt (h _ (.head _)))
    | false => rfl

theorem strip_ok : ∀ {x : Nat} {tys : List MirTy} {ss : List SymSlotV2} {l : Live SymValV2}, strip used x tys ss = some l →
    slotsOf used l x tys = ss ∧ ∀ p ∈ l, x ≤ p.1
  | _, [], [], l, h => by cases h; exact ⟨rfl, fun _ m => nomatch m⟩
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | x, ty :: tys, s :: ss, l, h => by
    unfold strip at h
    split at h
    · cases h
    rename_i l' e
    obtain ⟨same, above⟩ := strip_ok e
    have later : ∀ p ∈ l', x ≤ p.1 := fun p m => Nat.le_of_succ_le (above p m)
    have more : ∀ v, ∀ p ∈ (x, v) :: l', x ≤ p.1 := fun v p m => by
      cases m with
      | head => exact Nat.le_refl x
      | tail _ m => exact later p m
    split at h
    · cases h; exact ⟨by rw [slots_here, same], more _⟩
    · split at h
      · rename_i u; cases h
        exact ⟨by rw [slots_skip used above, same, u], later⟩
      · cases h
    · split at h
      · rename_i ty' t
        have t := symMirTyEq_sound t
        subst t
        split at h
        · cases h; exact ⟨by rw [slots_here, same], more _⟩
        · rename_i u; cases h
          exact ⟨by rw [slots_skip used above, same, u], later⟩
      · cases h
    · cases h

def shown (env : List D) (l : Live SymValV2) : Live D := l.map (fun p => (p.1, p.2.bind (den env 64)))

def known (ks : List K) (l : Live SymValV2) : Bool := l.all (fun p => match p.2 with
  | none => true
  | some e => (kind ks 64 e).isSome)

theorem cells_ok {env : List D} {base : MemoryState} (fits : ∀ d ∈ env, d.Fits base) : ∀ (tys : List MirTy) (l : Live SymValV2) (x : Nat),
    known (env.map D.kind) l = true → listMapOpt (SymSlotV2.concretizeFrom (env.map D.val) base) (slotsOf used l x tys) = some (cellsOf used (shown env l) x tys)
  | [], _, _, _ => rfl
  | ty :: tys, l, x, s => by
    -- one slot and the rest
    have cons : ∀ {a : SymSlotV2} {as : List SymSlotV2} {c : LocalSlot} {cs : List LocalSlot}, SymSlotV2.concretizeFrom (env.map D.val) base a = some c →
        listMapOpt (SymSlotV2.concretizeFrom (env.map D.val) base) as = some cs → listMapOpt (SymSlotV2.concretizeFrom (env.map D.val) base) (a :: as) = some (c :: cs) := by
      intro a as c cs h g
      unfold listMapOpt at g ⊢
      rw [List.foldr_cons, h, g]
    have idle : SymSlotV2.concretizeFrom (env.map D.val) base (match used.testBit x with
        | true => .dead
        | false => .uninit ty) = some (match used.testBit x with
        | true => .dead
        | false => liveUninitSlot ty) := by cases used.testBit x <;> rfl
    cases l with
    | nil => exact cons idle (cells_ok fits tys [] (x + 1) s)
    | cons p l =>
      obtain ⟨y, v⟩ := p
      have s' := s
      unfold known at s'
      rw [List.all_cons, Bool.and_eq_true] at s'
      show listMapOpt _ (match Nat.beq x y with
        | true => _
        | false => _) = some (match Nat.beq x y with
        | true => _
        | false => _)
      cases Nat.beq x y with
      | false => exact cons idle (cells_ok fits tys _ (x + 1) s)
      | true =>
        refine cons ?_ (cells_ok fits tys l (x + 1) s'.2)
        cases v with
        | none => rfl
        | some e =>
          have k := s'.1
          dsimp only at k
          rw [kind_den] at k
          cases d : den env 64 e with
          | none => rw [d] at k; cases k
          | some d' =>
            have ev := (den_ok fits 64 e d' d).1
            unfold Ev at ev
            unfold SymSlotV2.concretizeFrom
            dsimp only [Option.bind]
            rw [ev, d]
end

-- What a run from a cut comes to: another cut, a test, an element read from a slice as value n of the environment, the
-- number after i as value n, the end.
inductive Out where
  | stop (b i : Nat) (l : Live SymValV2)
  | test (e : SymValV2) (no yes : Out)
  | want (e : SymValV2) (x : Bool) (o : Out)
  | fetch (a : Nat) (b : Bool) (i : SymValV2) (n : Nat) (o : Out)
  | next (i : SymValV2) (n : Nat) (o : Out)
  | ret (e : SymValV2)
  | fail

noncomputable def fitsTy : K → MirTy → Bool
  | .word w, .int v false => eqW w v
  | .mask, .int .i128 false => true
  | .truth, .bool => true
  | .nothing, .unit => true
  | .list b, .ref .shared (.slice ty) => symMirTyEq ty (elemOf b)
  | _, _ => false

-- Obligations that follow from the kinds.
noncomputable def clear (ks : List K) : SymObligationV2 → Bool
  | .checkVal e ty => match kind ks 64 e with
    | some k => fitsTy k ty
    | none => false
  | .reborrowValid .entry .shared (.slice ty) (.arg a) => match at? ks a with
    | some (.list b) => symMirTyEq ty (elemOf b)
    | _ => false
  | _ => false

noncomputable def isElem (ty : MirTy) (a : Nat) (i : SymValV2) : SymValV2 → Bool
  | .sliceDynElemPtr .entry ty' (.arg a') i' => symMirTyEq ty' ty && (Nat.beq a' a && eqE 64 i' i)
  | _ => false

noncomputable def isLoad (ty : MirTy) (a : Nat) (i : SymValV2) : SymValV2 → Bool
  | .load .entry p ty' => symMirTyEq ty' ty && isElem ty a i p
  | _ => false

-- Those that follow for the element i of slice a.
noncomputable def covered (ty : MirTy) (a : Nat) (i : SymValV2) : SymObligationV2 → Bool
  | .sliceDynElemValid .entry ty' (.arg a') i' => symMirTyEq ty' ty && (Nat.beq a' a && eqE 64 i' i)
  | .readable .entry p ty' => symMirTyEq ty' ty && isElem ty a i p
  | .checkVal e ty' => symMirTyEq ty' ty && isLoad ty a i e
  | .refsValid e ty' .entry => symMirTyEq ty' ty && isLoad ty a i e
  | _ => false

noncomputable def counted (i : SymValV2) : SymObligationV2 → Bool
  | .checkVal (.binOp .add i' (.conc (.scalar ⟨.isize, false, x⟩))) (.int .isize false) => eqE 64 i' i && x == 1#128
  | _ => false

section
variable (used : Nat) (lt : BinTree MirTy) (body : Body) (ks : List K) (cut : Nat → Nat → Bool)

noncomputable def stopAt (b i : Nat) (l : BinTree SymSlotV2) : Out := match strip used 0 body.locals (BinChunkTree.toList l) with
  | some l => match known ks l with
    | true => .stop b i l
    | false => .fail
  | none => .fail

-- What becomes of the value just assigned: it stays an expression, or gets the next number of the plan.
noncomputable def name (s : StatementKind) (l : BinTree SymSlotV2) (os : List SymObligationV2) (plan : List Nat)
    (K : List Nat → BinTree SymSlotV2 → Out) : Out := match s with
  | .assign ⟨x, []⟩ _ => match binTreeGet? l x with
    | some (.val e) => match kind ks 64 e with
      | some _ => match os.all (clear ks) with
        | true => K plan l
        | false => .fail
      | none => match plan with
        | [] => .fail
        | n :: plan => match binTreeSet? l x (.val (.arg n)) with
          | none => .fail
          | some l => match e with
            | .load .entry (.sliceDynElemPtr .entry ty (.arg a) i) ty' => match at? ks a, at? ks n with
              | some (.list b), some k => match symMirTyEq ty (elemOf b) && (symMirTyEq ty' (elemOf b) && os.all (covered (elemOf b) a i)) with
                | true => match b, k with
                  | true, .row => .fetch a b i n (K plan l)
                  | false, .contract => .fetch a b i n (K plan l)
                  | _, _ => .fail
                | false => .fail
              | _, _ => .fail
            | .binOp .add i (.conc (.scalar ⟨.isize, false, one⟩)) => match one == 1#128 && os.all (counted i) with
              | true => .next i n (K plan l)
              | false => .fail
            | _ => .fail
    | _ => .fail
  | _ => match os with
    | [] => K plan l
    | _ => .fail

noncomputable def ahead (l : BinTree SymSlotV2) (K : Nat → BinTree SymSlotV2 → Out) : TerminatorKind → Bool → Out
  | .goto t, _ => K t l
  | .switchInt op ts, _ => match symEvalOperandWithTreesV2 lt l .entry op with
    | some (.bool, e, l, []) => match kind ks 64 e, evalBoolSwitchBranches false ts.otherwise ts.branches, evalBoolSwitchBranches true ts.otherwise ts.branches with
      | some .truth, .ok a, .ok b => .test e (K a l) (K b l)
      | _, _, _ => .fail
    | _ => .fail
  | .assert op want _ t _, _ => match symEvalOperandWithTreesV2 lt l .entry op with
    | some (.bool, e, l, []) => .want e want (K t l)
    | _ => .fail
  | .return_, false => match binTreeGet? lt 0, binTreeGet? l 0 with
    | some .bool, some (.val e) => match kind ks 64 e with
      | some .truth => .ret e
      | _ => .fail
    | _, _ => .fail
  | _, _ => .fail

noncomputable def exec : Nat → List Nat → List StatementKind → BasicBlock → Nat → Nat → BinTree SymSlotV2 → Out
  | 0, _, _, _, _, _, _ => .fail
  | n + 1, plan, s :: ss, bb, b, i, l => match symStepStmtWithTreesV2 lt ⟨0, b, i, l, .entry⟩ s with
    | .ok (⟨_, _, _, l, .entry⟩, os) => name ks s l os plan (fun plan l => match cut b (i + 1) with
        | true => stopAt used body ks b (i + 1) l
        | false => exec n plan ss bb b (i + 1) l)
    | _ => .fail
  | n + 1, plan, [], bb, _, _, l => ahead lt ks l (fun b l => match cut b 0 with
      | true => stopAt used body ks b 0 l
      | false => match Trusted.MirSemantics.getElem? body.basicBlocks b with
        | some next => exec n plan next.statements next b 0 l
        | none => .fail) bb.terminator bb.cleanup
end

section
variable (p : Program) (body : Body) (cm : CallerMemory) (post : TerminalOut → Prop) (used : Nat) (env : List D)

-- Execution from statement i of block b with live locals l ends well.
def At (l : Live D) (b i : Nat) : Prop :=
  RunsV2 p post (stateV2 (frameV2 0 b i (cellsOf used l 0 body.locals)) cm (entryMemoryWithCaller cm))

-- What the caller shows of an outcome.
def Out.holds : Out → Prop
  | .stop b i l => At p body cm post used (shown env l) b i
  | .test e no yes => ∀ x, den env 64 e = some (.truth x) → (x = false → no.holds) ∧ (x = true → yes.holds)
  | .want e x o => den env 64 e = some (.truth x) ∧ o.holds
  | .fetch a b i n o => ∃ k v, den env 64 i = some (.word .isize k) ∧ at? env n = some v ∧
      Reads (env.map D.val) (entryMemoryWithCaller cm) (elemOf b) a k v.val ∧ o.holds
  | .next i n o => ∃ k, den env 64 i = some (.word .isize k) ∧ k + 1 < limit ∧ at? env n = some (.word .isize (k + 1)) ∧ o.holds
  | .ret e => ∀ x, den env 64 e = some (.truth x) → post (.returned ⟨.bool x, cm⟩)
  | .fail => False

variable {p body cm post used env} (fits : ∀ d ∈ env, d.Fits (entryMemoryWithCaller cm))

abbrev Fine (p : Program) (cm : CallerMemory) (post : TerminalOut → Prop) (env : List D) (b i : Nat) (l : BinTree SymSlotV2) : Prop :=
  Good p cm (env.map D.val) post ⟨0, b, i, l, .entry⟩

include fits in
theorem stop_ok {b i : Nat} {l : BinTree SymSlotV2} (h : (stopAt used body (env.map D.kind) b i l).holds p body cm post used env) :
    Fine p cm post env b i l := by
  intro ls _ conc
  unfold stopAt at h
  split at h
  · rename_i l' e
    split at h
    · rename_i k
      have same := (strip_ok used e).1
      unfold concretizeLocalsV2From at conc
      rw [binTreeToListMapOpt_eq_listMapOpt] at conc
      change listMapOpt _ (BinChunkTree.toList l) = _ at conc
      rw [← same, cells_ok used fits body.locals _ 0 k] at conc
      cases conc
      exact h
    · exact h.elim
  · exact h.elim

theorem all_hold {args : List Val} {base : MemoryState} : ∀ (os : List SymObligationV2), (∀ o ∈ os, symObligationHoldsV2From args base o) →
    symObligationsHoldV2From args base os
  | [], _ => trivial
  | _ :: os, h => ⟨h _ (.head _), all_hold os (fun o m => h o (.tail _ m))⟩

theorem all_mem {q : SymObligationV2 → Bool} {os : List SymObligationV2} (h : os.all q = true) : ∀ o ∈ os, q o = true :=
  List.all_eq_true.mp h

theorem ty_fits {base : MemoryState} {d : D} {ty : MirTy} (f : d.Fits base) (h : fitsTy d.kind ty = true) : checkValV2 d.val ty = true := by
  cases d with
  | word w n =>
    cases ty with
    | int v s => cases s with
      | false =>
        have e := eqW_ok h
        subst e
        refine checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_of_toNat_lt ?_⟩
        rw [word_fits f, half_modulus f.1]; exact f.2
      | true => cases h
    | _ => cases h
  | mask x =>
    cases ty with
    | int v s => cases s <;> cases v <;> first | exact checkValV2_int_iff.mpr ⟨x, rfl, trunc_mask x⟩ | cases h
    | _ => cases h
  | truth b => cases ty <;> first | rfl | cases h
  | nothing => cases ty <;> first | rfl | cases h
  | list b p n =>
    cases ty with
    | ref mu pt => cases mu with
      | shared => cases pt with
        | slice t => rw [symMirTyEq_sound (show symMirTyEq t (elemOf b) = true from h)]; exact f.2
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

include fits in
theorem clear_ok {o : SymObligationV2} (h : clear (env.map D.kind) o = true) :
    symObligationHoldsV2From (env.map D.val) (entryMemoryWithCaller cm) o := by
  unfold clear at h
  split at h
  · split at h
    · rename_i e ty _ k g
      rw [kind_den] at g
      cases d : den env 64 e with
      | none => rw [d] at g; cases g
      | some v =>
        rw [d] at g; cases g
        obtain ⟨ev, f⟩ := den_ok fits 64 e v d
        exact ⟨v.val, ev, ty_fits f h⟩
    · cases h
  · split at h
    · rename_i ty a _ b g
      rw [at_map] at g
      cases d : at? env a with
      | none => rw [d] at g; cases g
      | some v =>
        rw [d] at g
        cases v with
        | list b' q n =>
          cases g
          have e := symMirTyEq_sound h
          subst e
          exact ⟨_, _, rfl, ev_arg (by rw [← at_get, at_map, d]; rfl), (fits _ (at_mem d)).1⟩
        | _ => cases g
    · cases h
  · cases h

theorem elem_ok {ty : MirTy} {a : Nat} {i q : SymValV2} (h : isElem ty a i q = true) : q = .sliceDynElemPtr .entry ty (.arg a) i := by
  unfold isElem at h
  split at h
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [symMirTyEq_sound h.1, Nat.eq_of_beq_eq_true h.2.1, eqE_ok h.2.2]
  · cases h

theorem load_ok {ty : MirTy} {a : Nat} {i q : SymValV2} (h : isLoad ty a i q = true) :
    q = .load .entry (.sliceDynElemPtr .entry ty (.arg a) i) ty := by
  unfold isLoad at h
  split at h
  · rw [Bool.and_eq_true] at h
    rw [symMirTyEq_sound h.1, elem_ok h.2]
  · cases h

theorem covered_ok {args : List Val} {base : MemoryState} {ty : MirTy} {a k : Nat} {i : SymValV2} {v : Val} {o : SymObligationV2}
    (r : Reads args base ty a k v) (small : k < limit) (ev : Ev args base i (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩))
    (h : covered ty a i o = true) : symObligationHoldsV2From args base o := by
  have e : (BitVec.ofNat 128 k).toNat = k := word_fits (base := base) (w := .isize) ⟨rfl, small⟩
  unfold covered at h
  split at h
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [symMirTyEq_sound h.1, Nat.eq_of_beq_eq_true h.2.1, eqE_ok h.2.2]
    exact r.inside _ e _ ev
  · rw [Bool.and_eq_true] at h
    rw [symMirTyEq_sound h.1, elem_ok h.2]
    exact r.readable _ e _ ev
  · rw [Bool.and_eq_true] at h
    rw [symMirTyEq_sound h.1, load_ok h.2]
    exact ⟨_, r.value _ e _ ev, r.typed⟩
  · rw [Bool.and_eq_true] at h
    rw [symMirTyEq_sound h.1, load_ok h.2]
    exact ⟨_, _, rfl, r.value _ e _ ev, r.flat⟩
  · cases h

include fits in
theorem name_ok {b i : Nat} {s : StatementKind} {l : BinTree SymSlotV2} {os : List SymObligationV2} {K : List Nat → BinTree SymSlotV2 → Out}
    (more : ∀ plan l, (K plan l).holds p body cm post used env → Fine p cm post env b i l) {plan : List Nat}
    (h : (name (env.map D.kind) s l os plan K).holds p body cm post used env) :
    symObligationsHoldV2From (env.map D.val) (entryMemoryWithCaller cm) os ∧ Fine p cm post env b i l := by
  -- a value replaced by the number that stands for it
  have put : ∀ {x n : Nat} {e : SymValV2} {v : D} {l' : BinTree SymSlotV2}, binTreeGet? l x = some (.val e) →
      binTreeSet? l x (.val (.arg n)) = some l' → at? env n = some v → Ev (env.map D.val) (entryMemoryWithCaller cm) e v.val →
      Fine p cm post env b i l' → Fine p cm post env b i l := by
    intro x n e v l' get set here ev good ls wf conc
    have at' : Ev (env.map D.val) (entryMemoryWithCaller cm) (.arg n) v.val := ev_arg (by rw [← at_get, at_map, here]; rfl)
    obtain ⟨c, hc, idx⟩ := binTreeToListMapOpt_get? wf conc get
    have hc : SymSlotV2.concretizeFrom (env.map D.val) (entryMemoryWithCaller cm) (.val (.arg n)) = some c := by
      rw [← hc]; unfold SymSlotV2.concretizeFrom; dsimp only; unfold Ev at ev at'; rw [ev, at']
    obtain ⟨ls', hs, hl, hw⟩ := binTreeToListMapOpt_set? wf conc set hc
    rw [set_same idx hs] at hl
    exact good ls hw hl
  unfold name at h
  split at h
  · split at h
    · rename_i x _ _ e get
      split at h
      · split at h
        · rename_i c
          exact ⟨all_hold _ (fun o m => clear_ok fits (all_mem c o m)), more _ _ h⟩
        · exact h.elim
      · split at h
        · exact h.elim
        · rename_i n plan
          split at h
          · exact h.elim
          · rename_i l' set
            split at h
            · split at h
              · rename_i ty a i' ty' _ _ _ b' k ha hn
                split at h
                · rename_i c
                  rw [Bool.and_eq_true, Bool.and_eq_true] at c
                  have t1 := symMirTyEq_sound c.1
                  have t2 := symMirTyEq_sound c.2.1
                  subst t1; subst t2
                  have go : (Out.fetch a b' i' n (K plan l')).holds p body cm post used env →
                      symObligationsHoldV2From (env.map D.val) (entryMemoryWithCaller cm) os ∧ Fine p cm post env b i l := by
                    rintro ⟨k, v, hi, hv, r, rest⟩
                    obtain ⟨ev, f⟩ := den_ok fits 64 _ _ hi
                    exact ⟨all_hold _ (fun o m => covered_ok r f.2 ev (all_mem c.2.2 o m)),
                      put get set hv (r.value _ (word_fits f) _ ev) (more _ _ rest)⟩
                  split at h
                  · exact go h
                  · exact go h
                  · exact h.elim
                · exact h.elim
              · exact h.elim
            · rename_i i' one _
              split at h
              · rename_i c
                rw [Bool.and_eq_true, beq_iff_eq] at c
                obtain ⟨k, hi, small, hv, rest⟩ := h
                obtain ⟨ev, f⟩ := den_ok fits 64 _ _ hi
                obtain ⟨one', c⟩ := c
                subst one'
                have sum : Ev (env.map D.val) (entryMemoryWithCaller cm) (.binOp .add i' (.conc (.scalar ⟨.isize, false, 1#128⟩))) (D.word .isize (k + 1)).val := by
                  have one : Ev (env.map D.val) (entryMemoryWithCaller cm) (.conc (.scalar ⟨.isize, false, 1#128⟩)) (.scalar ⟨.isize, false, 1#128⟩) := rfl
                  have := ev_add (x := BitVec.ofNat 128 k) (y := 1#128) ev one (by
                    rw [word_fits f]; exact small)
                  rw [show BitVec.ofNat 128 k + 1#128 = BitVec.ofNat 128 (k + 1) by
                    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega] at this
                  exact this
                refine ⟨all_hold _ (fun o m => ?_), put get set hv sum (more _ _ rest)⟩
                have q := all_mem c o m
                unfold counted at q
                split at q
                · rw [Bool.and_eq_true, beq_iff_eq] at q
                  rw [eqE_ok q.1, q.2]
                  exact ⟨_, sum, ty_fits (base := entryMemoryWithCaller cm) (d := .word .isize (k + 1)) ⟨rfl, small⟩ rfl⟩
                · cases q
              · exact h.elim
            · exact h.elim
    · exact h.elim
  · split at h
    · exact ⟨trivial, more _ _ h⟩
    · exact h.elim

variable (hb : Trusted.MirSemantics.getElem? p.bodies 0 = some body) (valid : validCallerMemory cm = true)
  {lt : BinTree MirTy} (types : lt = binTreeOfList body.locals) {cut : Nat → Nat → Bool}

include fits hb valid types in
theorem exec_ok : ∀ (n : Nat) (plan : List Nat) (ss : List StatementKind) (bb : BasicBlock) (b i : Nat) (l : BinTree SymSlotV2),
    Trusted.MirSemantics.getElem? body.basicBlocks b = some bb → bb.statements.drop i = ss → i ≤ bb.statements.length →
    (exec used lt body (env.map D.kind) cut n plan ss bb b i l).holds p body cm post used env → Fine p cm post env b i l := by
  subst types
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro plan ss bb b i l hbb hd hl h
    cases ss with
    | cons s ss =>
      obtain ⟨hs, hd, hl⟩ := drop_cons hd
      unfold exec at h
      split at h
      · rename_i d' b' i' l' os step
        intro ls wf conc
        obtain ⟨need, h⟩ := name_ok (b := b) (i := i + 1) fits (fun plan l h => by
          split at h
          · exact stop_ok fits h
          · exact ih _ _ _ _ _ _ hbb hd hl h) h
        obtain ⟨m, ls', em, wf', conc', sd, sb, si, run⟩ :=
          symStepStmtWithTreesV2_sound (cm := cm) (f := ⟨0, b, i, l, .entry⟩) hb hbb hs rfl wf conc step need
        have em : some (entryMemoryWithCaller cm) = some m := em
        injection em with em
        subst em
        refine runsV2_step run ?_
        have sd' : d' = 0 := sd
        have sb' : b' = b := sb
        have si' : i' = i + 1 := si
        clear sd sb si
        subst sd'; subst sb'; subst si'
        exact h _ wf' conc'
      · exact h.elim
    | nil =>
      obtain ⟨hs, hend⟩ := drop_end hd hl
      unfold exec at h
      intro ls wf conc
      have next : ∀ (b : Nat) (t : BinTree SymSlotV2), (match cut b 0 with
          | true => stopAt used body (env.map D.kind) b 0 t
          | false => match Trusted.MirSemantics.getElem? body.basicBlocks b with
            | some next => exec used (binTreeOfList body.locals) body (env.map D.kind) cut n plan next.statements next b 0 t
            | none => .fail).holds p body cm post used env → Fine p cm post env b 0 t := by
        intro b t h
        split at h
        · exact stop_ok fits h
        · split at h
          · rename_i bb' hbb'
            exact ih _ _ _ _ _ _ hbb' rfl (Nat.zero_le _) h
          · exact h.elim
      -- a truth value of the kind the kernel saw
      have truth : ∀ e, kind (env.map D.kind) 64 e = some .truth → ∃ x, den env 64 e = some (.truth x) ∧
          Ev (env.map D.val) (entryMemoryWithCaller cm) e (.bool x) := by
        intro e k
        rw [kind_den] at k
        cases d : den env 64 e with
        | none => rw [d] at k; cases k
        | some v =>
          rw [d] at k
          cases v with
          | truth x => exact ⟨x, rfl, (den_ok fits 64 e _ d).1⟩
          | _ => cases k
      generalize ht : bb.terminator = last at h
      generalize hc : bb.cleanup = cleanup at h
      unfold ahead at h
      split at h
      · rename_i t _
        exact runsV2_step (evalStepV2_goto hb hbb hs hend ht) (next _ _ h _ wf conc)
      · rename_i op ts _
        split at h
        · rename_i e l' hop
          split at h
          · rename_i a b k ha hb'
            obtain ⟨x, d, ev⟩ := truth e k
            obtain ⟨ls1, wf1, conc1, slot⟩ := symEvalOperandWithTreesV2_sound rfl wf conc hop trivial ev
            have prim := evalPrimitiveOperandV2_of_slot slot
            have h := h x d
            cases x with
            | false => exact runsV2_step (evalStepV2_switchInt_bool hb hbb hs hend ht prim ha) (next _ _ (h.1 rfl) _ wf1 conc1)
            | true => exact runsV2_step (evalStepV2_switchInt_bool hb hbb hs hend ht prim hb') (next _ _ (h.2 rfl) _ wf1 conc1)
          · exact h.elim
        · exact h.elim
      · rename_i op want _ t _ _
        split at h
        · rename_i e l' hop
          obtain ⟨d, h⟩ := h
          obtain ⟨ls1, wf1, conc1, slot⟩ := symEvalOperandWithTreesV2_sound rfl wf conc hop trivial (den_ok fits 64 e _ d).1
          exact runsV2_step (evalStepV2_assert_bool_ok hb hbb hs hend ht (evalPrimitiveOperandV2_of_slot slot)) (next _ _ h _ wf1 conc1)
        · exact h.elim
      · split at h
        · rename_i e hty get
          split at h
          · rename_i k
            obtain ⟨x, d, ev⟩ := truth e k
            obtain ⟨c, hcc, hls⟩ := binTreeToListMapOpt_get? wf conc get
            dsimp only [SymSlotV2.concretizeFrom] at hcc
            unfold Ev at ev
            rw [ev] at hcc
            cases hcc
            rw [binTreeGet?_ofList] at hty
            exact runsV2_done (evalStepV2_return_entry_any valid hb hbb hs hend ht hc hty hls rfl rfl) (h x d)
          · exact h.elim
        · exact h.elim
      · exact h.elim

-- From a statement to wherever the kernel's evaluation says.
include fits hb valid types in
theorem block_ok {n b i : Nat} {plan : List Nat} {bb : BasicBlock} {l : Live SymValV2}
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb) (k : known (env.map D.kind) l = true) (at' : i ≤ bb.statements.length)
    (h : (exec used lt body (env.map D.kind) cut n plan (bb.statements.drop i) bb b i
      (binTreeOfList (slotsOf used l 0 body.locals))).holds p body cm post used env) : At p body cm post used (shown env l) b i := by
  refine exec_ok fits hb valid types n plan _ bb b i _ hbb rfl at' h _ (binTreeOfList_wf _) ?_
  unfold concretizeLocalsV2From
  rw [binTreeToListMapOpt_ofList]
  exact cells_ok used fits body.locals _ 0 k
end
end Running

end Proof
