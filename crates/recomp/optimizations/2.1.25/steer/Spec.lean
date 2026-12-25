prelude
import Access
import Steer
open Rt

/- Steering::calcSeparation: the C without and with the rule has from both labels of the original loop and every state the same ends: the
same label, registers in Ctx, memory and locals, or a trap, and one runs for ever if the other does. `R.out` clears the locals that exist
only inside the scan. -/
def Spec.ends : Prop := ∀ {σ : Type} (call : World σ) (w : σ) (l : Steer.L) (s : St Steer.R),
  l = .L410 ∨ l = .L414 → ∀ f,
    (Runs call Steer.Old.step (Steer.Old.step l { s with r := s.r.out }) w f ↔
     Runs call Steer.New.step (Steer.New.step l { s with r := s.r.out }) w f)

/- The definitions keep guest memory apart from Ctx, and while the scan runs its stores of v0 and v1 wait. In every pass it neither
leaves the memory nor looks at the 112 bytes from 192 on, which hold their slots: with anything else in them it does the same. -/
def Spec.over (m : Mem) : Step Steer.L Steer.R → Step Steer.L Steer.R
  | .goto l s => .goto l ⟨s.c, m, s.r⟩
  | s => s
def Spec.elsewhere (a : U64) (n : Nat) (m m' : Mem) : Prop := m.pages = m'.pages ∧ ∀ p, n ≤ (p - a).toNat → m.byte p = m'.byte p
def Spec.blind : Prop := ∃ scans : St Steer.R → Prop,
  (∀ s t, Steer.New.steer_norm s = .goto .steer_norm_4 t → scans t) ∧
  ∀ t, scans t → t.c.self.toNat + 1024 ≤ 2 ^ 64 → ∀ m', Spec.elsewhere (t.c.self + 0xc0#64) 112 t.m m' →
    Steer.New.steer_norm_4 t ≠ .trap ∧ Steer.New.steer_norm_4 ⟨t.c, m', t.r⟩ = Spec.over m' (Steer.New.steer_norm_4 t) ∧
    ∀ t', Steer.New.steer_norm_4 t = .goto .steer_norm_4 t' → scans t'
def Spec.same : Prop := Spec.ends ∧ Spec.blind

noncomputable def Spec.specs := Access.specs Spec.same
