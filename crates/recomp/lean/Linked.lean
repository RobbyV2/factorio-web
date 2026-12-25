/- The hypothesis `Is call a step entry` can be met by every function without an exit: there is a world in which a call of a is the
function's definition, its own calls of a included, and every other call traps. -/
prelude
import Twin
noncomputable section
namespace Rt
section
variable {L R : Type} (a : U64) (step : L → St R → Step L R) (entry : Ctx → Mem → Step L R)

inductive Big : Step L R → Final Unit L R → Prop
  | goto {l s f} : Big (step l s) f → Big (.goto l s) f
  | exit {l s} : Big (.exit l s) (.exit () l s)
  | ret {c m v} : Big (.ret c m v) (.ret () c m v)
  | throw {c m} : Big (.throw c m) (.throw () c m)
  | trap : Big .trap .trap
  | more : Big .more .more
  | tail {c m c' m' v} : Big (entry c m) (.ret () c' m' v) → Big (.tail (.guest a) c m) (.ret () c' m' v)
  | tail_throw {c m c' m'} : Big (entry c m) (.throw () c' m') → Big (.tail (.guest a) c m) (.throw () c' m')
  | call {c m pad k c' m' v f} : Big (entry c m) (.ret () c' m' v) → Big (k c' m' v) f → Big (.call (.guest a) c m pad k) f
  | call_throw {c m pad k c' m' f} : Big (entry c m) (.throw () c' m') → Big (pad c' m') f → Big (.call (.guest a) c m pad k) f

theorem Big.unique {t : Step L R} {f g : Final Unit L R} (x : Big a step entry t f) : Big a step entry t g → f = g := by
  induction x generalizing g with
  | goto _ ih => intro y; cases y with | goto y => exact ih y
  | exit => intro y; cases y; rfl
  | ret => intro y; cases y; rfl
  | throw => intro y; cases y; rfl
  | trap => intro y; cases y; rfl
  | more => intro y; cases y; rfl
  | tail _ ih => intro y; cases y with | tail y => exact ih y | tail_throw y => exact absurd (ih y) (by simp)
  | tail_throw _ ih => intro y; cases y with | tail y => exact absurd (ih y) (by simp) | tail_throw y => exact ih y
  | call _ _ i1 i2 => intro y; cases y with
    | call y1 y2 => have e := i1 y1; simp only [Final.ret.injEq] at e; obtain ⟨-, rfl, rfl, rfl⟩ := e; exact i2 y2
    | call_throw y1 _ => exact absurd (i1 y1) (by simp)
  | call_throw _ _ i1 i2 => intro y; cases y with
    | call y1 _ => exact absurd (i1 y1) (by simp)
    | call_throw y1 y2 => have e := i1 y1; simp only [Final.throw.injEq] at e; obtain ⟨-, rfl, rfl⟩ := e; exact i2 y2

def told : Final Unit L R → Answer Unit
  | .ret w c m v => .ret w c m v
  | .throw w c m => .throw w c m
  | _ => .trap
open Classical in
noncomputable def world : World Unit := fun _ f c m => if h : f = .guest a ∧ ∃ r, Big a step entry (entry c m) r then told h.2.choose else .trap

variable {a step entry}
theorem world_of {w c m r} (h : Big a step entry (entry c m) r) : world a step entry w (.guest a) c m = told r := by
  have g : (Callee.guest a) = .guest a ∧ ∃ r, Big a step entry (entry c m) r := ⟨rfl, _, h⟩
  unfold world; rw [dif_pos g, Big.unique a step entry g.2.choose_spec h]
theorem world_ret {w c m c' m' v} (h : Big a step entry (entry c m) (.ret () c' m' v)) : world a step entry w (.guest a) c m = .ret () c' m' v := world_of h
theorem world_throw {w c m c' m'} (h : Big a step entry (entry c m) (.throw () c' m')) : world a step entry w (.guest a) c m = .throw () c' m' := world_of h
-- what a call of the world answers has a derivation, unless it is a trap
theorem world_big {w f c m} : (∃ c' m' v, f = .guest a ∧ world a step entry w f c m = .ret () c' m' v ∧ Big a step entry (entry c m) (.ret () c' m' v)) ∨
    (∃ c' m', f = .guest a ∧ world a step entry w f c m = .throw () c' m' ∧ Big a step entry (entry c m) (.throw () c' m')) ∨ world a step entry w f c m = .trap := by
  by_cases x : f = .guest a ∧ ∃ r, Big a step entry (entry c m) r
  · obtain ⟨rfl, r, h⟩ := x
    match r, h with
    | .ret _ c' m' v, h => exact .inl ⟨c', m', v, rfl, world_ret h, h⟩
    | .throw _ c' m', h => exact .inr (.inl ⟨c', m', rfl, world_throw h, h⟩)
    | .trap, h => exact .inr (.inr (world_of h))
    | .exit _ _ _, h => exact .inr (.inr (world_of h))
    | .more, h => exact .inr (.inr (world_of h))
  · right; right; unfold world; rw [dif_neg x]

theorem big_eval (t : Step L R) : (∀ l s f, t.eval (world a step entry) () = .inl ((), l, s) → Big a step entry (step l s) f → Big a step entry t f) ∧
    (∀ f, t.eval (world a step entry) () = .inr f → f ≠ .trap → Big a step entry t f) := by
  induction t with
  | goto l s => exact ⟨fun _ _ _ e h => by simp only [Step.eval, Sum.inl.injEq, Prod.mk.injEq, true_and] at e; obtain ⟨rfl, rfl⟩ := e; exact .goto h, fun _ e => by simp [Step.eval] at e⟩
  | exit l s => exact ⟨fun _ _ _ e => by simp [Step.eval] at e, fun _ e _ => by simp only [Step.eval, Sum.inr.injEq] at e; subst e; exact .exit⟩
  | ret c m v => exact ⟨fun _ _ _ e => by simp [Step.eval] at e, fun _ e _ => by simp only [Step.eval, Sum.inr.injEq] at e; subst e; exact .ret⟩
  | throw c m => exact ⟨fun _ _ _ e => by simp [Step.eval] at e, fun _ e _ => by simp only [Step.eval, Sum.inr.injEq] at e; subst e; exact .throw⟩
  | trap => exact ⟨fun _ _ _ e => by simp [Step.eval] at e, fun _ e n => by simp only [Step.eval, Sum.inr.injEq] at e; exact absurd e.symm n⟩
  | more => exact ⟨fun _ _ _ e => by simp [Step.eval] at e, fun _ e _ => by simp only [Step.eval, Sum.inr.injEq] at e; subst e; exact .more⟩
  | tail f c m =>
    refine ⟨fun _ _ _ e => by simp [Step.eval] at e, fun g e n => ?_⟩
    simp only [Step.eval, Sum.inr.injEq] at e
    rcases world_big (a := a) (step := step) (entry := entry) (w := ()) (f := f) (c := c) (m := m) with ⟨c', m', v, rfl, x, b⟩ | ⟨c', m', rfl, x, b⟩ | x
    · rw [x] at e; subst e; exact .tail b
    · rw [x] at e; subst e; exact .tail_throw b
    · rw [x] at e; exact absurd e.symm n
  | call f c m pad k ip ik =>
    rcases world_big (a := a) (step := step) (entry := entry) (w := ()) (f := f) (c := c) (m := m) with ⟨c', m', v, rfl, x, b⟩ | ⟨c', m', rfl, x, b⟩ | x
    · exact ⟨fun l s g e h => .call b ((ik c' m' v).1 l s g (by simpa only [Step.eval, x] using e) h), fun g e n => .call b ((ik c' m' v).2 g (by simpa only [Step.eval, x] using e) n)⟩
    · exact ⟨fun l s g e h => .call_throw b ((ip c' m').1 l s g (by simpa only [Step.eval, x] using e) h), fun g e n => .call_throw b ((ip c' m').2 g (by simpa only [Step.eval, x] using e) n)⟩
    · exact ⟨fun l s g e => by simp [Step.eval, x] at e, fun g e n => by simp only [Step.eval, x, Sum.inr.injEq] at e; exact absurd e.symm n⟩
theorem big_runs (n : Nat) : ∀ {t f}, run (world a step entry) step n t () = some f → f ≠ .trap → Big a step entry t f := by
  induction n with
  | zero => intro t f h; simp [run] at h
  | succ n ih =>
    intro t f h ne
    simp only [run] at h
    split at h
    · rename_i g e; simp only [Option.some.injEq] at h; subst h; exact (big_eval t).2 _ e ne
    · rename_i w l s e; exact (big_eval t).1 l s f e (ih h ne)
theorem Runs.same_eval {σ : Type} {call : World σ} {t t' : Step L R} {w w' : σ} {f} (e : t.eval call w = t'.eval call w') : Runs call step t' w' f → Runs call step t w f
  | ⟨0, h⟩ => by simp [run] at h
  | ⟨n + 1, h⟩ => ⟨n + 1, by simp only [run] at h ⊢; rw [e]; exact h⟩
theorem runs_big {t : Step L R} {f} (h : Big a step entry t f) : Runs (world a step entry) step t () f := by
  induction h with
  | goto _ ih => exact Runs.eval rfl ih
  | exit | ret | throw | trap | more => exact Runs.now rfl
  | tail b _ => exact Runs.now (by simp only [Step.eval, world_ret b]; rfl)
  | tail_throw b _ => exact Runs.now (by simp only [Step.eval, world_throw b]; rfl)
  | call b _ _ ih => exact Runs.same_eval (by simp only [Step.eval, world_ret b]) ih
  | call_throw b _ _ ih => exact Runs.same_eval (by simp only [Step.eval, world_throw b]) ih

-- a function that ends as one: at no label, and with the rounds it was given
abbrev NoExit {σ : Type} : Final σ L R → Prop := fun f => (∀ w l s, f ≠ .exit w l s) ∧ f ≠ .more
theorem no_ret {σ : Type} {w : σ} {c m v} : NoExit (.ret w c m v : Final σ L R) := ⟨fun _ _ _ h => (by cases h), fun h => (by cases h)⟩
theorem no_throw {σ : Type} {w : σ} {c m} : NoExit (.throw w c m : Final σ L R) := ⟨fun _ _ _ h => (by cases h), fun h => (by cases h)⟩
theorem no_trap {σ : Type} : NoExit (.trap : Final σ L R) := ⟨fun _ _ _ h => (by cases h), fun h => (by cases h)⟩

theorem linked (x : ∀ c m f, Runs (world a step entry) step (entry c m) () f → NoExit f) : ∃ call : World Unit, Is call a step entry := by
  refine ⟨world a step entry, fun w c m f r => ?_⟩
  simp only [Step.eval, Sum.inr.injEq]
  by_cases t : f = .trap
  · subst t
    rcases world_big (a := a) (step := step) (entry := entry) (w := w) (f := .guest a) (c := c) (m := m) with ⟨c', m', v, -, _, b⟩ | ⟨c', m', -, _, b⟩ | e
    · exact absurd (Runs.unique (runs_big b) r) (by simp)
    · exact absurd (Runs.unique (runs_big b) r) (by simp)
    · rw [e]; rfl
  · obtain ⟨n, h⟩ := r
    have b := big_runs n h t
    cases f with
    | ret _ c' m' v => rw [world_ret b]; rfl
    | throw _ c' m' => rw [world_throw b]; rfl
    | exit w' l s => exact absurd rfl ((x c m _ ⟨n, h⟩).1 w' l s)
    | more => exact absurd rfl (x c m _ ⟨n, h⟩).2
    | trap => exact absurd rfl t

theorem stays_tail {f c m w} {call : World Unit} : Leads call (fun _ _ _ => True) NoExit (.tail f c m : Step L R) w := by
  show NoExit (call w f c m).final; cases call w f c m
  · exact no_ret
  · exact no_throw
  · exact no_trap
theorem stays_throw {c m w} {call : World Unit} : Leads call (fun _ _ _ => True) NoExit (.throw c m : Step L R) w := no_throw
theorem met (hs : ∀ (call : World Unit) l s, Leads call (fun _ _ _ => True) NoExit (step l s) ()) (he : ∀ (call : World Unit) c m, Leads call (fun _ _ _ => True) NoExit (entry c m) ()) :
    ∃ call : World Unit, Is call a step entry :=
  linked fun c m _ r => r.inv (Q := NoExit) (fun _ l s _ => hs _ l s) (he _ c m)
end
macro "stays_step" : tactic => `(tactic| first
  | refine leads_ite (fun _ => ?_) (fun _ => ?_)
  | exact leads_goto trivial
  | refine leads_any (fun _ _ _ _ => ?_) (fun _ _ _ => ?_) no_trap
  | exact leads_ret no_ret | exact leads_trap no_trap | exact stays_throw | exact stays_tail)
macro "stays" : tactic => `(tactic| (stays_step <;> repeat' with_reducible stays_step))
end Rt
