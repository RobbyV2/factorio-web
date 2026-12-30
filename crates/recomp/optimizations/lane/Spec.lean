prelude
import Access
import Lane
open Rt

-- TransportLine::tryToInsert with the scan does what it does without.
def Spec.same : Prop := ∀ {σ : Type} (call : World σ),
  Twins call Lane.Old.step Lane.New.step Lane.Old.entry Lane.New.entry

noncomputable def Spec.specs := Access.specs Spec.same
