prelude
import Witness
import Passes

namespace Proof
open Spec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.MirWp.V2Memory.Internal Anneal.SccSharding Anneal.LoopInvV2

-- The generated `clone` of a plain struct returns the struct its reference points to.
theorem clone_runs {ty : MirTy} {body : Body} {id size al : Nat} {q : Query}
    (here : Trusted.MirSemantics.getElem? Captured.program.bodies id = some body)
    (admitted : BodyStaticAdmittedV2 Captured.program body = true)
    (params : (body.locals.drop 1).take body.argumentCount = [.ref .shared ty]) (one : body.argumentCount = 1)
    (raw : tyListHasRawPtrV2 [.ref .shared ty] = false)
    (tree : symExecTreeV2 body SymCutConfigV2.empty 9 (initSymFrameV2 id body) [] =
      .ok (.ret ty (.load .entry (.arg 0) ty) [.readable .entry (.arg 0) ty, .checkVal (.load .entry (.arg 0) ty) ty] .entry))
    (lay : layoutOfTyV2 ty = some ⟨size, al⟩) (pos : Nat.beq size 0 = false) (more : Nat.blt 0 size = true)
    (known : (!isSupportedV2PointeeTy ty && !isOwnedDataTyV2 ty) = false) (cell : tyContainsUnsafeCellOrAtomic ty = false)
    (plain : isRefTy ty = false) (sized : isUnsizedTy ty = false)
    (body_eq : ∀ m p, refValidInMem m .shared ty (.ptr p) = refPtrBody m .shared ty p)
    (only : ∀ v, checkValV2 v (.ref .shared ty) = true → ∃ p, v = .ptr p)
    (ref : ∀ m v, refsValidInMem m (.ref .shared ty) v = true → refValidInMem m .shared ty v = .ok ())
    (good : ∀ bs v, decodeValV2 profileV2TargetEndian ty bs = .ok (some v) → checkValV2 v ty = true ∧
      (∀ m, refsValidInMem m ty v = true) ∧ ∀ m, spansPairwiseDisjoint (valueAccessSpans m ty v) = true)
    (h : ValidEntryArgsV2 body q) : WellFormedV2 (entryProgForBody Captured.program id) q := by
  have memory := h.1
  have types := h.2.1
  have refs := h.2.2.1
  rw [params] at types refs
  obtain ⟨v, args, typed⟩ := checkArgsMatchV2_singleton_inv types
  obtain ⟨p, rfl⟩ := only v typed
  rw [args] at refs
  have refs : (refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared ty) (.ptr p) && true) = true := refs
  rw [Bool.and_true] at refs
  have valid := ref _ _ refs
  rw [body_eq] at valid
  obtain ⟨v, bs, read, dec⟩ := ptr_load lay pos more known cell plain sized valid
  obtain ⟨fits, flat, apart⟩ := good bs v dec
  have arg : Ev q.args (entryMemoryWithCaller q.callerMem) (.arg 0) (.ptr p) := by rw [args]; exact ev_arg rfl
  have load : Ev q.args (entryMemoryWithCaller q.callerMem) (.load .entry (.arg 0) ty) v := by
    unfold Ev at *
    rw [SymValV2.evalFrom_load, arg]
    show valLoadMem? _ ty (.ptr p) = _
    unfold valLoadMem?
    dsimp only
    rw [read]
  exact (symExecV2_exact_of_tree (out := .returned ⟨v, q.callerMem⟩) (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    here admitted h (by rw [params]; exact raw)
    (fun k l => by
      rw [one] at l
      match k with
      | 0 => rw [args]; exact ⟨_, rfl⟩
      | k + 1 => omega)
    tree (fun _ _ _ x => x.elim) (fun _ _ _ _ _ _ x => x.elim)
    (SymTreeHoldsV2.ret_entry ⟨⟨_, p, v, rfl, arg, read⟩, ⟨v, load, fits⟩, trivial⟩ memory load (flat _) (apart _) rfl)).1

theorem row_ref : ∀ v, checkValV2 v (.ref .shared Captured.ty_0) = true → ∃ p, v = .ptr p := by
  intro v g
  cases v <;> first
    | exact ⟨_, rfl⟩
    | exact absurd (show false = true from g) absent
    | (rename_i a; cases a <;> exact absurd (show false = true from g) absent)
    | (rename_i a _; cases a <;> exact absurd (show false = true from g) absent)

theorem contract_ref : ∀ v, checkValV2 v (.ref .shared Captured.ty_1) = true → ∃ p, v = .ptr p := by
  intro v g
  cases v <;> first
    | exact ⟨_, rfl⟩
    | exact absurd (show false = true from g) absent
    | (rename_i a; cases a <;> exact absurd (show false = true from g) absent)
    | (rename_i a _; cases a <;> exact absurd (show false = true from g) absent)

theorem ref_ok {m : MemoryState} {ty : MirTy} {v : Val} (g : refsValidInMem m (.ref .shared ty) v = true) :
    refValidInMem m .shared ty v = .ok () := by
  unfold refsValidInMem at g
  split at g <;> first | assumption | cases g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, accept, fun t => sound, ⟨by decide, by decide⟩, ⟨Witness.table, Witness.accepted, Witness.met⟩, 0, Captured.body_0, ⟨rfl, rfl⟩, ?_⟩
  · intro id body here
    match id with
    | 0 =>
      cases here
      refine ⟨rfl, admitted, fun q h _ => ?_⟩
      obtain ⟨_, _, wf, _⟩ := check_runs h
      exact wf
    | 1 =>
      cases here
      exact ⟨rfl, rfl, fun q h _ => clone_runs (ty := Captured.ty_0) (size := 352) (al := 4) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ => rfl) row_ref (fun _ _ => ref_ok) (fun bs v dec => by
          obtain ⟨r, s, rfl⟩ := row_value dec
          exact ⟨row_typed s, fun _ => rfl, fun _ => rfl⟩) h⟩
    | 2 =>
      cases here
      exact ⟨rfl, rfl, fun q h _ => clone_runs (ty := Captured.ty_1) (size := 304) (al := 4) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ => rfl) contract_ref (fun _ _ => ref_ok) (fun bs v dec => by
          obtain ⟨r, s, rfl⟩ := contract_value dec
          exact ⟨contract_typed s, fun _ => rfl, fun _ => rfl⟩) h⟩
    | k + 3 => cases here
  · intro q h
    obtain ⟨t, holds, _, runs⟩ := check_runs h
    exact ⟨t, holds, runs⟩

end Proof
