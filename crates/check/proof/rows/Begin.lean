prelude
import Rules

namespace Proof
open Spec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.MirWp.V2Memory.Internal Anneal.SccSharding Anneal.LoopInvV2

theorem marks_ok (k : Nat) : ∀ (l : List StatementKind) (m : Nat),
    (marks l m).testBit k = (m.testBit k || l.any (stmtHasStorageMarker k))
  | [], m => (Bool.or_false _).symm
  | s :: rest, m => by
    have same (a : Nat) : Nat.beq a k = decide (a = k) := by
      by_cases h : a = k
      · subst h; rw [decide_eq_true rfl]; exact Nat.beq_refl a
      · rw [decide_eq_false h]
        cases e : Nat.beq a k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e) h
    unfold marks
    rw [marks_ok k rest, List.any_cons, ← Bool.or_assoc]
    cases s <;> first
      | exact congrArg (· || _) (by
          show (m ||| 2 ^ _).testBit k = (m.testBit k || Nat.beq _ k)
          rw [Nat.testBit_or, Nat.testBit_two_pow, same])
      | exact congrArg (· || _) (Bool.or_false _).symm

theorem marked_ok (k : Nat) : ∀ (l : List BasicBlock) (m : Nat),
    (marked l m).testBit k = (m.testBit k || l.any fun b => b.statements.any (stmtHasStorageMarker k))
  | [], m => (Bool.or_false _).symm
  | b :: rest, m => by
    unfold marked
    rw [marked_ok k rest, marks_ok, List.any_cons, Bool.or_assoc]

-- The locals at the entry.
def slots (count : Nat) : Nat → List MirTy → List SymSlotV2
  | _, [] => []
  | i, ty :: rest => (if Nat.beq i 0 then .uninit ty else if Nat.ble i count then .val (.arg (i - 1))
      else if used.testBit i then .dead else .uninit ty) :: slots count (i + 1) rest

set_option maxRecDepth 100000 in
theorem slots_ok : ∀ (tys : List MirTy) (i : Nat),
    initSymLocalsLoopV2 Captured.body_0 i tys = slots Captured.body_0.argumentCount i tys
  | [], _ => rfl
  | ty :: rest, i => by
    have mark : hasStorageAnnotation Captured.body_0 i = used.testBit i := by
      unfold used; rw [marked_ok, Nat.zero_testBit, Bool.false_or]; rfl
    show (if Nat.beq i 0 then SymSlotV2.uninit ty else if Nat.ble i Captured.body_0.argumentCount then .val (.arg (i - 1))
      else if hasStorageAnnotation Captured.body_0 i then .dead else .uninit ty) :: initSymLocalsLoopV2 Captured.body_0 (i + 1) rest = _
    rw [slots_ok rest (i + 1), mark]; rfl

-- Whether the way from the entry to block 2 leaves nothing to show and ends with the locals of `entry`.
noncomputable def begun : Except SymErrV2 SymTreeV2 → Bool
  | .ok (.cutBlock 2 ⟨0, 2, 0, l, .entry⟩ os) => os.all (clear [.list true, .list false]) &&
      match strip used 0 Captured.body_0.locals (BinChunkTree.toList l) with
      | some l => known [.list true, .list false] l && eqL l entry
      | none => false
  | _ => false

set_option maxRecDepth 100000 in
theorem begun_ok : begun (symExecTreeV2 Captured.body_0 ⟨[2], [], []⟩ 40 (initSymFrameV2 0 Captured.body_0) []) = true := by
  show begun (symExecTreeV2 Captured.body_0 ⟨[2], [], []⟩ 40
    ⟨0, 0, 0, binTreeOfList (initSymLocalsLoopV2 Captured.body_0 0 Captured.body_0.locals), .entry⟩ []) = true
  rw [slots_ok]
  decide +kernel



set_option maxRecDepth 100000 in
theorem admitted : BodyStaticAdmittedV2 Captured.program Captured.body_0 = true := by decide +kernel

end Proof
