prelude
import Access
import Demand
open Rt

def Spec.same : Prop := ∀ {σ : Type} (call : World σ),
  Twins call Demand.Old.step Demand.New.step Demand.Old.entry Demand.New.entry

noncomputable def Spec.specs := Access.specs Spec.same
