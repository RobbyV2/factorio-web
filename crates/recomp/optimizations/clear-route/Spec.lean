prelude
import Access
import Route
import Gate
open Rt

def Spec.gate {σ : Type} (call : World σ) : Prop := Is call 0x29499b0 Gate.Old.step Gate.Old.entry
def Spec.same : Prop :=
  (Gate.Old.entry = Gate.New.entry ∧ Gate.Old.step = Gate.New.step) ∧
  (∃ call : World Unit, Spec.gate call) ∧
  ∀ {σ : Type} (call : World σ), Spec.gate call →
    Twins call Route.Old.step Route.New.step Route.Old.entry Route.New.entry

noncomputable def Spec.specs := Access.specs Spec.same
