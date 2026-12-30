prelude
import Access
import Absorption
open Rt

/- Surface::update: the C without and with the rule comes from both labels of the original loop and every state to the same end: at the
same label with the same registers in Ctx, memory and locals, or both at a trap. `R.out` clears the locals that exist only inside the
scan. -/
def Spec.same : Prop := ∀ {σ : Type} (call : World σ) (w : σ) (l : Absorption.L) (s : St Absorption.R),
  l = .L2e6c ∨ l = .L2e84 → ∃ f,
    Runs call Absorption.Old.step (Absorption.Old.step l { s with r := s.r.out }) w f ∧
    Runs call Absorption.New.step (Absorption.New.step l { s with r := s.r.out }) w f

noncomputable def Spec.specs := Access.specs Spec.same
