prelude
import Expected
import Anneal.MirWp.Execution

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec

private def vertex (x : BitVec 64) : BitVec 64 :=
  .ofFin ⟨x.toNat / 6, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt⟩

private theorem aligned (g : Nat) (fits : g * 24 < 2^64) :
    (vertex (BitVec.ofNat 64 (g * 24))).toNat = g * 4 := by
  change (g * 24) % (2^64) / 6 = _
  rw [Nat.mod_eq_of_lt fits, show g * 24 = g * 4 * 6 from (Nat.mul_assoc g 4 6).symm]
  exact Nat.mul_div_cancel _ (by decide)

private theorem advance (lo hi v : Nat) (a : lo ≤ v) (b : hi ≤ v) :
    includeIndex (lo, hi) v = (lo, v) := by
  dsimp only [includeIndex]
  rw [ite_eq_left a, ite_eq_right (Nat.not_lt_of_ge b)]

private theorem group (lo hi v : Nat) (a : lo ≤ v) (b : hi ≤ v) :
    List.foldl includeIndex (lo, hi) (indices v) = (lo, v+3) := by
  have l1 := Nat.le_trans a (Nat.le_add_right v 1)
  have l2 := Nat.le_trans a (Nat.le_add_right v 2)
  have l3 := Nat.le_trans a (Nat.le_add_right v 3)
  have back : includeIndex (lo, v+2) (v+1) = (lo, v+2) := by
    dsimp only [includeIndex]
    rw [ite_eq_left l1, ite_eq_left (Nat.lt_succ_self (v+1))]
  dsimp only [indices, List.foldl]
  rw [advance lo hi v a b, advance lo v (v+1) l1 (Nat.le_succ _),
      advance lo _ (v+2) l2 (Nat.le_succ _), advance lo _ (v+2) l2 (Nat.le_refl _),
      back, advance lo _ (v+3) l3 (Nat.le_succ _)]

private theorem scanned (first extra : Nat) :
    scan first extra = (first * 4, (first + extra) * 4 + 3) := by
  induction extra with
  | zero =>
    change List.foldl includeIndex (first*4,first*4) (indices (first*4)) = (first*4,first*4+3)
    exact group (first * 4) (first * 4) (first * 4) (Nat.le_refl _) (Nat.le_refl _)
  | succ n ih =>
    change List.foldl includeIndex (scan first n) (indices ((first+n+1)*4)) = _
    rw [ih]
    apply group
    · exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    · rw [Nat.succ_mul]
      exact Nat.le_succ _

private theorem range_correct : exactRange vertex := by
  intro first extra width hw bytes indicesFit
  let stop := first+extra+1
  have fits : stop * 24 < 2^64 := Nat.lt_of_lt_of_le bytes (Nat.pow_le_pow_right (by decide) hw)
  have le : first ≤ stop := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  have firstFits := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 24 le) fits
  have endFits : stop * 4 < 2^width := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left stop (by decide : 4 ≤ 24)) bytes
  have finish : (first+extra) * 4 + 3 + 1 = stop * 4 := (Nat.succ_mul (first+extra) 4).symm
  dsimp only
  rw [scanned, aligned first firstFits, aligned stop fits]
  dsimp only
  rw [finish]
  exact ⟨rfl, rfl, Nat.lt_of_succ_le (Nat.le_trans (Nat.le_of_eq finish) indicesFit), endFits⟩

private def coherent (s : Run) : Prop :=
  s.saved = none ∨ (s.saved = some s.gl.inputs ∧ s.gl.ready = true ∧
    s.gl.sampler s.gl.inputs.unit ≠ 0)

private theorem lookup {b : Boundary} (exact : exactRange b) (s : Run)
    (ok : coherent s) (d : Draw) : cached b s d = reference s.gl d := by
  have reuse : s.saved.or (fresh s.gl) = fresh s.gl := by
    cases ok with
    | inl empty => rw [empty]; rfl
    | inr live => rw [live.1, fresh, ite_eq_left live.2]; rfl
  let ⟨lo,hi,_,_⟩ := exact d.first d.extra d.width d.host d.bytes d.fits
  unfold cached reference
  rw [reuse, fresh]
  dsimp only
  cases Decidable.em (s.gl.ready = true ∧ s.gl.sampler s.gl.inputs.unit ≠ 0) with
  | inl ready =>
    rw [ite_eq_left ready, ite_eq_left ready]
    dsimp only
    change (b (BitVec.ofNat 64 (stop d))).toNat = _ at hi
    rw [lo,hi]
  | inr bad => rw [ite_eq_right bad, ite_eq_right bad]

private theorem advance_ok {b : Boundary} (exact : exactRange b) (s : Run)
    (ok : coherent s) (e : Event) :
    coherent (advanceRun b s e) ∧
    (advanceRun b s e).saved.isSome = pending s.gl s.saved.isSome e := by
  cases e with
  | active u => exact ⟨ok,rfl⟩
  | flush | invalidate _ | before _ => exact ⟨.inl rfl,rfl⟩
  | sampler u v =>
    dsimp only [advanceRun,pending]
    cases Decidable.em (s.gl.sampler u = v) with
    | inl same => rw [ite_eq_left same, ite_eq_left same]; exact ⟨ok,rfl⟩
    | inr diff => rw [ite_eq_right diff, ite_eq_right diff]; exact ⟨.inl rfl,rfl⟩
  | bind two t =>
    cases two with
    | false => exact ⟨.inl rfl,rfl⟩
    | true =>
      dsimp only [advanceRun,pending,coherent]
      cases ok with
      | inl empty =>
        rw [empty, ite_eq_right (show ¬(t ≠ 0 ∧ (none : Option Inputs).map Inputs.unit =
          some s.gl.active) from fun x => by cases x.2)]
        cases Decidable.em (true = true ∧ t ≠ 0 ∧ s.gl.inputs.unit = s.gl.active) with
        | inl keep => rw [ite_eq_left keep]; exact ⟨.inl rfl,rfl⟩
        | inr cut => rw [ite_eq_right cut]; exact ⟨.inl rfl,rfl⟩
      | inr live =>
        rw [live.1]
        cases Decidable.em (t ≠ 0 ∧ s.gl.inputs.unit = s.gl.active) with
        | inl keep =>
          rw [ite_eq_left (show t ≠ 0 ∧ (some s.gl.inputs).map Inputs.unit = some s.gl.active
            from ⟨keep.1,congrArg some keep.2⟩),
            ite_eq_left (show true = true ∧ _ from ⟨rfl,keep⟩)]
          exact ⟨.inr ⟨rfl,live.2⟩,rfl⟩
        | inr cut =>
          rw [ite_eq_right (show ¬(t ≠ 0 ∧ (some s.gl.inputs).map Inputs.unit = some s.gl.active)
            from fun x => cut ⟨x.1,Option.some.inj x.2⟩),
            ite_eq_right (show ¬(true = true ∧ t ≠ 0 ∧ s.gl.inputs.unit = s.gl.active)
              from fun x => cut x.2)]
          exact ⟨.inl rfl,rfl⟩
  | draw d scratch push retry =>
    dsimp only [advanceRun,pending]
    rw [lookup exact s ok d]
    dsimp only [reference]
    cases Decidable.em (s.gl.ready = true ∧ s.gl.sampler s.gl.inputs.unit ≠ 0) with
    | inr bad => rw [ite_eq_right bad]; exact ⟨.inl rfl,rfl⟩
    | inl ready =>
      rw [ite_eq_left ready]
      let t := s.gl.texture s.gl.inputs.unit
      cases Decidable.em (t ≠ 0 ∧ s.gl.target t = false ∧ stop d ≤ s.gl.inputs.verified ∧
          (scan d.first d.extra).2+1 ≤ s.gl.inputs.vertices) with
      | inr bad => rw [ite_eq_right bad]; exact ⟨.inl rfl,rfl⟩
      | inl hit =>
        rw [ite_eq_left hit]
        dsimp only
        cases Decidable.em ((scratch && (push || retry)) = true) with
        | inl yes => rw [ite_eq_left yes]; exact ⟨.inr ⟨rfl,ready⟩,yes.symm⟩
        | inr no =>
          rw [ite_eq_right no]
          refine ⟨.inl rfl,?_⟩
          change false = (scratch && (push || retry))
          cases eq : scratch && (push || retry) with
          | false => rfl
          | true => exact (no eq).elim

private theorem history {b : Boundary} (exact : exactRange b) (events : List Event) :
    ∀ s, coherent s → coherent (List.foldl (advanceRun b) s events) := by
  induction events with
  | nil => exact fun _ ok => ok
  | cons e es ih => exact fun s ok => ih _ (advance_ok exact s ok e).1

private theorem reject (g : GL) (d : Draw)
    (bad : stop d ≤ g.inputs.verified → (scan d.first d.extra).2+1 ≤ g.inputs.vertices → False) :
    reference g d = none := by
  dsimp only [reference]
  cases Decidable.em (g.ready = true ∧ g.sampler g.inputs.unit ≠ 0) with
  | inr no => exact ite_eq_right no
  | inl yes =>
    rw [ite_eq_left yes]
    exact ite_eq_right (fun h => bad h.2.2.1 h.2.2.2)

private theorem cache_correct {b : Boundary} (exact : exactRange b) : cacheLaw b := by
  intro g events d
  let s := List.foldl (advanceRun b) ⟨g,none⟩ events
  have ok : coherent s := history exact events _ (.inl rfl)
  refine ⟨lookup exact s ok d, fun e => (advance_ok exact s ok e).2, ?_, ?_⟩
  · intro k changed
    rw [lookup exact _ (advance_ok exact s ok (.invalidate k)).1]
    apply reject
    intro bytes _
    change stop d ≤ min s.gl.inputs.verified k at bytes
    rw [Nat.min_def] at bytes
    cases Decidable.em (s.gl.inputs.verified ≤ k) with
    | inl le => rw [ite_eq_left le] at bytes; exact Nat.not_le_of_lt changed (Nat.le_trans bytes le)
    | inr gt => rw [ite_eq_right gt] at bytes; exact Nat.not_le_of_lt changed bytes
  · intro short
    rw [lookup exact s ok d]
    exact reject _ _ (fun _ => Nat.not_le_of_lt short)

private theorem quotient (x : BitVec 64) :
    (Val.scalar ⟨.i64, false, truncateBits .i64 (bvOfInt 128
      (intTdiv (decodeScalar ⟨.i64, false, bvZeroExtend 128 x⟩) (.ofNat 6)))⟩) = word (vertex x) := by
  apply congrArg (fun b => Val.scalar ⟨.i64, false, b⟩)
  apply bitVec_eq_of_toNat_eq
  change (truncateBits .i64 (bvOfInt 128 (.ofNat
    (Nat.div (truncateBits .i64 (bvZeroExtend 128 x)).toNat 6)))).toNat = _
  rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat,
      truncateBits_bvOfInt_ofNat_toNat, bvZeroExtend_128_toNat]
  exact Nat.mod_eq_of_lt (vertex x).isLt

private theorem divide (x : BitVec 64) :
    evalBinOp .div (word x) (word 6) = .ok (word (vertex x)) := by
  dsimp only [word, evalBinOp]
  rw [ite_bool_false (b := BinOp.div.isShift) rfl,
      ite_bool_false (b := (!(IntWidth.beq .i64 .i64 && (false == false)))) rfl]
  dsimp only [evalArithOp]
  have six : decodeScalar ⟨.i64,false,bvZeroExtend 128 (6 : BitVec 64)⟩ = .ofNat 6 := rfl
  rw [six, ite_bool_false (b := (true && (Int.ofNat 6 == 0))) rfl,
      ite_bool_false (b := (false && true && _)) (Bool.false_and _),
      truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.div.isOverflowing) rfl]
  exact congrArg Except.ok (quotient x)

private theorem run (x : BitVec 64) :
    Executes Captured.body_0 (mkState 0 0
      (initLocalsLoop Captured.body_0 [word x] 0 Captured.body_0.locals)) (word (vertex x)) := by
  let v := fun y => LocalSlot.immediate (some (word y))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let f := LocalSlot.immediate (some (.bool false))
  refine .next (next := mkState 0 1 [u,v x,u,u]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,v x,u]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 3 [u,v x,v x,f]) rfl ?_
  refine .next (next := mkState 1 0 [u,v x,v x,u]) rfl ?_
  have rhs : evalRvalue Captured.body_0.locals [u,v x,v x,u] entryMemory (.int .i64 false)
      (.binaryOp .div (.move ⟨2, []⟩) (.constant ⟨.int .i64 false, .scalar (BitVec.ofNat 128 6)⟩)) =
      .ok (word (vertex x),[u,v x,u,u],entryMemory) := by
    change (match evalBinOp .div (word x) (word 6) with
      | .error k => Except.error k
      | .ok y => .ok (y,[u,v x,u,u],entryMemory)) = _
    rw [divide]
  dsimp only [Captured.body_0] at rhs
  refine .next (next := mkState 1 1 [v (vertex x),v x,u,u]) ?_ ?_
  · apply step_u64Use (vertex x)
    · dsimp only [EvalAssignVal, mkState, Captured.body_0, Trusted.MirSemantics.getElem?]
      rw [rhs]
      exact rfl
    · dsimp only [EvalAssignWith, mkState, Captured.body_0, Trusted.MirSemantics.getElem?]
      rw [rhs]
      exact rfl
  exact .next (next := mkState 1 2 [v (vertex x),v x,d,u]) rfl (.ret rfl)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, vertex, range_correct, cache_correct range_correct, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i64 false] = true at valid
      let ⟨x, xs, h, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      subst h
      rw [checkArgsMatch_nil_iff.mp tx]
      let ⟨b, eq, ht⟩ := checkVal_int_iff.mp hx
      subst eq
      rw [← ht]
      exact executes_safe (run (bvExtractLsb 63 0 b))
  · intro x
    refine behavior_of_returns rfl rfl ?_ (executes_returns (run x))
    change checkArgsMatch [word x] [.int .i64 false] = true
    exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x, rfl⟩

end Proof
