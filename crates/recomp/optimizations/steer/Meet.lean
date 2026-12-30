/- Two programs that meet again and again, each after a step of its own, have the same ends, and one runs forever if the other does. -/
prelude
import Twin
noncomputable section
namespace Rt
section
variable {σ L R : Type} {call : World σ} {old new : L → St R → Step L R} {w : σ}

-- one or more jumps lead from the first to the second
inductive Far (step : L → St R → Step L R) : Step L R → Step L R → Prop
  | one (l : L) (s : St R) : Far step (.goto l s) (step l s)
  | more {l : L} {s : St R} {t : Step L R} : Far step (step l s) t → Far step (.goto l s) t

theorem Far.trans {step : L → St R → Step L R} {a b c : Step L R} (h : Far step a b) (g : Far step b c) : Far step a c := by
  induction h with
  | one l s => exact .more g
  | more _ ih => exact .more (ih g)
theorem Far.runs {step : L → St R → Step L R} {a b : Step L R} (h : Far step a b) {f : Final σ L R} (g : Runs call step b w f) : Runs call step a w f := by
  induction h with
  | one l s => exact g.goto
  | more _ ih => exact (ih g).goto
theorem Far.less {step : L → St R → Step L R} {a b : Step L R} (h : Far step a b) {f : Final σ L R} : ∀ {n}, run call step n a w = some f → ∃ k, k < n ∧ run call step k b w = some f := by
  induction h with
  | one l s =>
    intro n g
    cases n with
    | zero => simp [run] at g
    | succ n => exact ⟨n, Nat.lt_succ_self n, (run_goto n).symm.trans g⟩
  | more _ ih =>
    intro n g
    cases n with
    | zero => simp [run] at g
    | succ n => obtain ⟨k, hk, h⟩ := ih ((run_goto n).symm.trans g); exact ⟨k, Nat.lt_succ_of_lt hk, h⟩

def Meets (call : World σ) (w : σ) (old new : L → St R → Step L R) (J : Step L R → Step L R → Prop) (o n : Step L R) : Prop :=
  (∃ f, Runs call old o w f ∧ Runs call new n w f) ∨ ∃ o' n', J o' n' ∧ Far old o o' ∧ Far new n n'

variable {J : Step L R → Step L R → Prop}
theorem Meets.first {o o' n : Step L R} (h : Far old o o') (g : Meets call w old new J o' n) : Meets call w old new J o n := by
  rcases g with ⟨f, a, b⟩ | ⟨p, q, j, a, b⟩
  · exact .inl ⟨f, h.runs a, b⟩
  · exact .inr ⟨p, q, j, h.trans a, b⟩
theorem Meets.second {o n n' : Step L R} (h : Far new n n') (g : Meets call w old new J o n') : Meets call w old new J o n := by
  rcases g with ⟨f, a, b⟩ | ⟨p, q, j, a, b⟩
  · exact .inl ⟨f, a, h.runs b⟩
  · exact .inr ⟨p, q, j, a, h.trans b⟩

theorem meets (h : ∀ o n, J o n → Meets call w old new J o n) {o n : Step L R} (j : J o n) (f : Final σ L R) : Runs call old o w f ↔ Runs call new n w f := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing o n with
    | ind k ih =>
      rcases h o n j with ⟨g, a, b⟩ | ⟨o', n', j', a, b⟩
      · exact Runs.unique ⟨k, hk⟩ a ▸ b
      · obtain ⟨i, hi, r⟩ := a.less hk
        exact b.runs (ih i hi j' r)
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing o n with
    | ind k ih =>
      rcases h o n j with ⟨g, a, b⟩ | ⟨o', n', j', a, b⟩
      · exact Runs.unique ⟨k, hk⟩ b ▸ a
      · obtain ⟨i, hi, r⟩ := b.less hk
        exact a.runs (ih i hi j' r)
end
end Rt
