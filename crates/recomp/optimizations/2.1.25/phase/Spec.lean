prelude
import Access
import Phase
open Rt

-- Inserter::update with the two folds does what it does without.
def Spec.same : Prop := ∀ {σ : Type} (call : World σ),
  Twins call Phase.Old.step Phase.New.step Phase.Old.entry Phase.New.entry

noncomputable def Spec.specs := Access.specs Spec.same
