prelude
import Expected
import Accessed
import Spec
import Twin
import Linked
noncomputable section
set_option maxRecDepth 100000
open Rt

theorem back32 (a : U32) : (a.setWidth 64).setWidth 32 = a := by simp
namespace ClockProof
open Clock
syntax "bools" (" at " ident)? : tactic
macro_rules
  | `(tactic| bools) => `(tactic| simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false])
  | `(tactic| bools at $h) => `(tactic| simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at $h:ident)
variable {σ : Type} {call : World σ} {w : σ} {c : Ctx} {m : Mem}

theorem down (x : U64) : x - 0x20#64 = x + 0xffffffffffffffe0#64 := by bv_omega
theorem seen_eq : Spec.seen c m = st128 m (at' (c.sp + 0xffffffffffffffe0#64)) (of64 c.x29 c.x30) := by rw [Spec.seen, down]
-- the call of the runtime
def asked (c : Ctx) : Ctx := { c with x0 := 0#64, x1 := c.sp + 0xffffffffffffffe0#64 + 0x10#64, x29 := c.sp + 0xffffffffffffffe0#64 + 0#64, x30 := 0x23fba38#64, sp := c.sp + 0xffffffffffffffe0#64 }
def locals (c : Ctx) : R := { sp := c.sp + 0xffffffffffffffe0#64, x0 := 0#64, x1 := c.sp + 0xffffffffffffffe0#64 + 0x10#64, x2 := 0#64, x29 := c.sp + 0xffffffffffffffe0#64 + 0#64, x30 := c.x30 }
def finish (s : St R) : Step L R :=
  let r := s.r
  if !inside s.m r.sp 0 16 then .trap else
  let t := ld128 s.m (at' r.sp)
  .ret { s.c with x0 := r.x1 + r.x2 * 1000000000#64, x1 := r.x1, x2 := r.x2, x29 := lane 64 t 0, x30 := lane 64 t 1, sp := r.sp + 0x20#64 } s.m 0

theorem old_shape : Old.entry c m = if !inside m (c.sp + 0xffffffffffffffe0#64) 0 16 then .trap else
    .call (.host "imp_clock_gettime") (asked c) (Spec.seen c m) (fun c m => .throw c m) fun c1 m1 _ =>
      if !inside m1 (c.sp + 0xffffffffffffffe0#64) 16 8 then .trap else if !inside m1 (c.sp + 0xffffffffffffffe0#64) 24 8 then .trap else
      finish ⟨c1, m1, { locals c with x1 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x18), x2 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x10) }⟩ := by rw [seen_eq]; rfl
theorem new_shape : New.entry_1 ⟨c, Spec.seen c m, locals c⟩ =
    .call (.host "imp_clock_gettime") (asked c) (Spec.seen c m) (fun c m => .throw c m) fun c1 m1 _ =>
      if !inside m1 (c.sp + 0xffffffffffffffe0#64) 16 8 then .trap else if !inside m1 (c.sp + 0xffffffffffffffe0#64) 24 8 then .trap else
      .goto .now_end ⟨c1, m1, { locals c with x0 := 1000000000#64, x30 := 0x23fba38#64, x1 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x18), x2 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x10) }⟩ := rfl
theorem last_ends (s : St R) : ∃ f, Runs call New.step (New.now_end {s with r := { s.r with x0 := 1000000000#64, x30 := 0x23fba38#64 }}) w f ∧
    Runs call Old.step (finish s) w f := by
  unfold New.now_end finish; dsimp only
  split; · exact ⟨_, Runs.now rfl, Runs.now rfl⟩
  exact ⟨_, Runs.goto (Runs.now rfl), Runs.now rfl⟩

-- where the block does nothing both versions end alike
theorem passes (h : inside m (c.sp + 0xffffffffffffffe0#64) 0 16 = true → New.entry c m = .goto .entry_1 ⟨c, Spec.seen c m, locals c⟩)
    (g : inside m (c.sp + 0xffffffffffffffe0#64) 0 16 = false → New.entry c m = .trap) :
    ∃ f, Runs call Old.step (Old.entry c m) w f ∧ Runs call New.step (New.entry c m) w f := by
  rw [old_shape]
  cases i : inside m (c.sp + 0xffffffffffffffe0#64) 0 16
  · rw [g i]; exact ⟨.trap, Runs.now rfl, Runs.now rfl⟩
  rw [h i]; bools
  suffices ∃ f, Runs call Old.step _ w f ∧ Runs call New.step (New.entry_1 ⟨c, Spec.seen c m, locals c⟩) w f from
    this.elim fun f p => ⟨f, p.1, Runs.goto p.2⟩
  rw [new_shape]
  cases a : call w (.host "imp_clock_gettime") (asked c) (Spec.seen c m) with
  | trap => exact ⟨.trap, Runs.now (by simp only [Step.eval, a]), Runs.now (by simp only [Step.eval, a])⟩
  | throw w1 c1 m1 => exact ⟨.throw w1 c1 m1, Runs.now (by simp only [Step.eval, a]), Runs.now (by simp only [Step.eval, a])⟩
  | ret w1 c1 m1 v =>
    suffices ∃ f, Runs call Old.step _ w1 f ∧ Runs call New.step _ w1 f from this.elim fun f p => ⟨f, Runs.call a p.1, Runs.call a p.2⟩
    dsimp only
    split; · exact ⟨.trap, Runs.now rfl, Runs.now rfl⟩
    split; · exact ⟨.trap, Runs.now rfl, Runs.now rfl⟩
    obtain ⟨f, p, q⟩ := last_ends (call := call) (w := w1) ⟨c1, m1, { locals c with x1 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x18), x2 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x10) }⟩
    exact ⟨f, q, Runs.goto p⟩

theorem unedited (d : Spec.closing c.x30 = false) (i : inside m (c.sp + 0xffffffffffffffe0#64) 0 16 = true) :
    New.entry c m = .goto .entry_1 ⟨c, Spec.seen c m, locals c⟩ := by
  unfold Spec.closing Spec.draw at d
  unfold New.entry; dsimp only [pick]; rw [i, seen_eq]; bools
  simp only [Bool.or_eq_false_iff] at d
  rw [d.1, d.2]; rfl

theorem others : Spec.others := by
  intro σ call w c m h f
  obtain ⟨g, p, q⟩ := passes (call := call) (w := w) (c := c) (m := m) (unedited h)
    (fun i => by unfold New.entry; dsimp only; rw [i]; rfl)
  exact ⟨fun r => Runs.unique p r ▸ q, fun r => Runs.unique q r ▸ p⟩

-- the block's test, once a draw calls: its reads lie in the memory
theorem test (i : inside m (c.sp + 0xffffffffffffffe0#64) 0 16 = true) (h : Spec.closing c.x30 = true) (t : Spec.there (Spec.seen c m) = true) :
    New.entry c m = if Spec.never (Spec.seen c m) then
      .goto .now_end ⟨c,
        st64 (Spec.seen c m) (at' (Spec.statistics (Spec.seen c m)) + 0x98) 0xa000000000000000#64, { locals c with x1 := 1#64, x2 := 0#64 }⟩
      else .goto .entry_1 ⟨c, Spec.seen c m, locals c⟩ := by
  unfold Spec.closing Spec.draw at h
  simp only [Spec.there, Bool.and_eq_true] at t
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
  have t6 : inside (Spec.seen c m) (ld64 (Spec.seen c m) (at' Spec.global)) 472 8 = true := by
    simp only [inside, decide_eq_true_eq] at t2 ⊢; omega
  rw [seen_eq] at *
  unfold New.entry; dsimp only [pick]
  rw [i]; bools
  rw [h]; bools
  generalize st128 m _ _ = m1 at *
  unfold Spec.never Spec.settings Spec.statistics Spec.global at *
  rw [t1, t2]; bools
  generalize ld64 m1 (at' (ld64 m1 (at' 0x4f0ac00#64)) + 0x208) = st at *
  cases z : st == 0#64
  · rw [z, Bool.false_or] at t3
    have t5 : inside m1 st 1752 1 = true := by simp only [inside, decide_eq_true_eq] at t3 ⊢; omega
    rw [show (st != 0#64) = true by simp only [bne, z]; rfl, t3, t4, t5, t6]; bools
    cases (BitVec.setWidth 32 (ld8 m1 (at' st + 0x6d8)) == 3#32) <;> cases (BitVec.setWidth 32 (ld8 m1 (at' st + 0x818)) == 3#32) <;> rfl
  · rw [show (st != 0#64) = false by simp only [bne, z]; rfl]; rfl

theorem skips : Spec.skips := by
  intro σ call w c m h i t n ap
  rw [down] at i ap
  rw [test i h t, if_pos n]
  refine Runs.goto ?_
  show Runs call New.step (New.now_end _) w _
  have back : ld128 (st64 (Spec.seen c m) (at' (Spec.statistics (Spec.seen c m)) + 0x98) 0xa000000000000000#64) (at' (c.sp + 0xffffffffffffffe0#64)) = of64 c.x29 c.x30 := by
    rw [st64, ld128_far ap, seen_eq, st128, ld128_put]
  unfold New.now_end; dsimp only [locals]
  rw [back, show inside (st64 (Spec.seen c m) (at' (Spec.statistics (Spec.seen c m)) + 0x98) 0xa000000000000000#64) (c.sp + 0xffffffffffffffe0#64) 0 16 = true from i]
  bools
  refine Runs.goto (Runs.now ?_)
  simp only [New.step, New.now_return, Step.eval, lane_of64_0, lane_of64_1, show c.sp + 0xffffffffffffffe0#64 + 0x20#64 = c.sp by bv_omega]
  rfl

theorem old_stops {call : World σ} : ∃ f, (Old.entry c m).eval call w = .inr f := by
  rw [old_shape]
  split; · exact ⟨_, rfl⟩
  simp only [Step.eval]
  cases call w (.host "imp_clock_gettime") (asked c) (Spec.seen c m) with
  | trap => exact ⟨_, rfl⟩
  | throw => exact ⟨_, rfl⟩
  | ret w1 c1 m1 v =>
    dsimp only
    split; · exact ⟨_, rfl⟩
    split; · exact ⟨_, rfl⟩
    unfold finish; dsimp only
    split <;> exact ⟨_, rfl⟩
theorem final_inj {L R : Type} : ∀ {a b : Answer σ}, a.final (L := L) (R := R) = b.final → a = b
  | .ret .., .ret .., h => by simp only [Answer.final, Final.ret.injEq] at h; simp only [h]
  | .throw .., .throw .., h => by simp only [Answer.final, Final.throw.injEq] at h; simp only [h]
  | .trap, .trap, _ => rfl

theorem same (on : Spec.closing c.x30 = false ∨ (Spec.there (Spec.seen c m) && !Spec.never (Spec.seen c m)) = true) :
    ∃ f, Runs call Old.step (Old.entry c m) w f ∧ Runs call New.step (New.entry c m) w f := by
  refine passes ?_ (fun i => by unfold New.entry; dsimp only; rw [i]; rfl)
  intro i
  cases d : Spec.closing c.x30
  · exact unedited d i
  · have h := on.resolve_left (by rw [d]; decide)
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [test i d h.1, h.2]; rfl

variable {w' : σ} {c' : Ctx} {m' : Mem} {v : V128}
theorem ordinary (h : Runs call Old.step (Old.entry c m) w (.ret w' c' m' v)) :
    c'.x0 = c'.x1 + c'.x2 * 1000000000#64 := by
  obtain ⟨f,e⟩ := old_stops (call := call) (w := w) (c := c) (m := m)
  rw [Runs.unique (Runs.now e) h] at e
  rw [old_shape] at e
  split at e; · cases e
  simp only [Step.eval] at e
  cases z : call w (.host "imp_clock_gettime") (asked c) (Spec.seen c m) <;> rw [z] at e
  · dsimp only at e
    split at e; · cases e
    split at e; · cases e
    unfold finish at e; dsimp only at e
    split at e; · cases e
    cases e; rfl
  · cases e
  · cases e

theorem normal (on : Spec.closing c.x30 = false ∨ (Spec.there (Spec.seen c m) && !Spec.never (Spec.seen c m)) = true)
    (h : Runs call New.step (New.entry c m) w (.ret w' c' m' v)) :
    c'.x0 = c'.x1 + c'.x2 * 1000000000#64 := by
  obtain ⟨_, p, q⟩ := same (call := call) (w := w) on
  exact ordinary (Runs.unique q h ▸ p)

variable {plain : σ → Callee → Ctx → Mem → Bool} {old new : World σ}
theorem matching (ws : Spec.Worlds plain old new)
    (on : Spec.closing c.x30 = false ∨ (Spec.there (Spec.seen c m) && !Spec.never (Spec.seen c m)) = true) :
    new w (.guest Spec.now) c m = old w (.guest Spec.now) c m := by
  obtain ⟨f, e⟩ := old_stops (call := old) (w := w) (c := c) (m := m)
  have e' : (Old.entry c m).eval new w = .inr f := by
    rw [← e, old_shape]
    split; · rfl
    simp only [Step.eval, ws.rest w (.host "imp_clock_gettime") _ _ (ws.time _ _ _) nofun]
    split
    · split; · rfl
      split; · rfl
      unfold finish; dsimp only
      split <;> rfl
    · rfl
    · rfl
  obtain ⟨g, p, q⟩ := same (call := new) (w := w) on
  cases Runs.unique p (Runs.now e')
  have a := ws.fast w c m f q; have b := ws.slow w c m f (Runs.now e)
  simp only [Step.eval, Sum.inr.injEq] at a b
  exact final_inj (a.trans b.symm)

theorem calls_eq (ws : Spec.Worlds plain old new) (h : (Spec.there (Spec.seen c m) && !Spec.never (Spec.seen c m)) = true) :
    new w (.guest Spec.now) c m = old w (.guest Spec.now) c m := matching ws (.inr h)

theorem opening (ws : Spec.Worlds plain old new) (h : c.x30 = Spec.draw + 0x34#64) :
    new w (.guest Spec.now) c m = old w (.guest Spec.now) c m := matching ws (.inl (by rw [h]; decide))
theorem seconds : Spec.seconds := by
  rintro σ call w w' c c' m m' v (h | ⟨on,h⟩)
  · exact ordinary h
  · exact normal on h
end ClockProof

namespace DrawProof
open Draw
variable {σ : Type}
-- a world that only traps where another one answers leads to no end of its own but the trap
theorem loose {L R : Type} {step : L → St R → Step L R} {a b : World σ} (h : ∀ w f c m, a w f c m = .trap ∨ a w f c m = b w f c m) (t : Step L R) :
    ∀ w, t.eval a w = .inr .trap ∨ t.eval a w = t.eval b w := by
  induction t with
  | call f c m pad k ip ik =>
    intro w
    simp only [Step.eval]
    rcases h w f c m with e | e
    · rw [e]; exact .inl rfl
    · rw [← e]
      cases a w f c m with
      | ret w1 c1 m1 v => exact ik c1 m1 v w1
      | throw w1 c1 m1 => exact ip c1 m1 w1
      | trap => exact .inr rfl
  | tail f c m =>
    intro w; simp only [Step.eval]
    rcases h w f c m with e | e
    · rw [e]; exact .inl rfl
    · rw [e]; exact .inr rfl
  | _ => intro w; exact .inr rfl
theorem runs_loose {L R : Type} {step : L → St R → Step L R} {a b : World σ} (h : ∀ w f c m, a w f c m = .trap ∨ a w f c m = b w f c m) {t : Step L R}
    {w : σ} {f : Final σ L R} (ne : f ≠ .trap) : Runs a step t w f → Runs b step t w f := by
  rintro ⟨n, r⟩
  refine ⟨n, ?_⟩
  induction n generalizing t w with
  | zero => simp [run] at r
  | succ n ih =>
    simp only [run] at r ⊢
    rcases DrawProof.loose (step := step) h t w with e | e
    · rw [e] at r; simp only [Option.some.injEq] at r; exact absurd r.symm ne
    · rw [← e]
      split at r
      · exact r
      · exact ih r

theorem entry_eq : New.entry = Old.entry := rfl
theorem timing_le (plain : σ → Callee → Ctx → Mem → Bool) (call : World σ) (w : σ) (f : Callee) (c : Ctx) (m : Mem) :
    Spec.timing plain call w f c m = .trap ∨ Spec.timing plain call w f c m = call w f c m := by
  have one {p : Prop} [Decidable p] {a : Answer σ} : (if p then a else .trap) = .trap ∨ (if p then a else .trap) = a := by
    split
    · exact .inr rfl
    · exact .inl rfl
  unfold Spec.timing; split <;> exact one
theorem timing_eq {plain : σ → Callee → Ctx → Mem → Bool} {old new : World σ} (ws : Spec.Worlds plain old new) : Spec.timing plain old = Spec.timing plain new := by
  funext w f c m
  unfold Spec.timing; split
  · rename_i a
    by_cases e : a = Spec.now
    · subst e
      simp only [beq_self_eq_true, ite_true]
      cases g : Spec.there (Spec.seen c m) && !Spec.never (Spec.seen c m)
      · rfl
      · simp only [ite_true]; exact (ClockProof.calls_eq ws g).symm
    · simp only [show (a == Spec.now) = false from beq_false_of_ne e, Bool.false_eq_true, ite_false]
      split
      · rename_i p; exact (ws.rest w _ c m p fun q => e (Callee.guest.inj q)).symm
      · rfl
  · rename_i h
    split
    · rename_i p; exact (ws.rest w _ c m p (h _)).symm
    · rfl
/-! Both settings at "never": the two runs go side by side -/
open Spec (Near Clear Side Kept Thrown Args Asks Alike Ends)

section
variable {B F : U64} {m m' m'' : Mem}
theorem near_refl : Near B F m m := ⟨rfl, fun _ _ _ => rfl⟩
theorem near_symm (h : Near B F m m') : Near B F m' m := ⟨h.1.symm, fun p a b => (h.2 p a b).symm⟩
theorem near_trans (h : Near B F m m') (g : Near B F m' m'') : Near B F m m'' := ⟨h.1.trans g.1, fun p a b => (h.2 p a b).trans (g.2 p a b)⟩
theorem near_dead {a : U64} {n : Nat} (h : Same a n m m') (i : (a - (B - 65536#64)).toNat + n ≤ 65536) : Near B F m m' :=
  ⟨h.1, fun p x _ => h.2 p (by bv_omega)⟩
theorem near_field (h : Same F 8 m m') : Near B F m m' := ⟨h.1, fun p _ b => h.2 p b⟩
theorem near_put (h : Near B F m m') {a : U64} {n w : Nat} {v : BitVec w} : Near B F (put m a n v) (put m' a n v) := by
  refine ⟨h.1, fun p x y => ?_⟩
  simp only [put]; split
  · rfl
  · exact h.2 p x y
theorem near_ld32 (h : Near B F m m') {a : U64} (c : Clear B F a 4) : ld32 m' a = ld32 m a := by
  obtain ⟨c1, c2⟩ : Rt.Apart a 4 (B - 65536#64) 65536 ∧ Rt.Apart a 4 F 8 := c
  simp only [ld32, h.2 _ (c1.at 1 (by decide)) (c2.at 1 (by decide)), h.2 _ (c1.at 2 (by decide)) (c2.at 2 (by decide)),
    h.2 _ (c1.at 3 (by decide)) (c2.at 3 (by decide)), h.2 _ c1.1 c2.1]
theorem near_ld64 (h : Near B F m m') {a : U64} (c : Clear B F a 8) : ld64 m' a = ld64 m a := by
  obtain ⟨c1, c2⟩ : Rt.Apart a 8 (B - 65536#64) 65536 ∧ Rt.Apart a 8 F 8 := c
  simp only [ld64, h.2 _ (c1.at 1 (by decide)) (c2.at 1 (by decide)), h.2 _ (c1.at 2 (by decide)) (c2.at 2 (by decide)),
    h.2 _ (c1.at 3 (by decide)) (c2.at 3 (by decide)), h.2 _ (c1.at 4 (by decide)) (c2.at 4 (by decide)),
    h.2 _ (c1.at 5 (by decide)) (c2.at 5 (by decide)), h.2 _ (c1.at 6 (by decide)) (c2.at 6 (by decide)),
    h.2 _ (c1.at 7 (by decide)) (c2.at 7 (by decide)), h.2 _ c1.1 c2.1]
theorem near_ld128 (h : Near B F m m') {a : U64} (c : Clear B F a 16) : ld128 m' a = ld128 m a := by
  obtain ⟨c1, c2⟩ : Rt.Apart a 16 (B - 65536#64) 65536 ∧ Rt.Apart a 16 F 8 := c
  rw [ld128, ld128, near_ld64 h ⟨c1.within 8 8 (by decide), c2.within 8 8 (by decide)⟩, near_ld64 h ⟨⟨c1.1, by have := c1.2; omega⟩, ⟨c2.1, by have := c2.2; omega⟩⟩]
theorem near_in (h : Near B F m m') (a : U64) (k n : Nat) : inside m' a k n = inside m a k n := by rw [inside, inside, h.1]
end

theorem side_kept {a b a' b' : Ctx} (h : Side a b) (k : Kept a a') (g : Kept b b') : Side a' b' :=
  ⟨k.x19.trans (h.x19.trans g.x19.symm), k.x20.trans (h.x20.trans g.x20.symm), k.x21.trans (h.x21.trans g.x21.symm), k.x22.trans (h.x22.trans g.x22.symm),
    k.x23.trans (h.x23.trans g.x23.symm), k.x24.trans (h.x24.trans g.x24.symm), k.x25.trans (h.x25.trans g.x25.symm),
    k.x26.trans (h.x26.trans g.x26.symm), k.x27.trans (h.x27.trans g.x27.symm), k.x28.trans (h.x28.trans g.x28.symm),
    k.x29.trans (h.x29.trans g.x29.symm), k.sp.trans (h.sp.trans g.sp.symm), k.v8.trans (h.v8.trans g.v8.symm),
    k.v9.trans (h.v9.trans g.v9.symm), k.v10.trans (h.v10.trans g.v10.symm), k.v11.trans (h.v11.trans g.v11.symm),
    k.v12.trans (h.v12.trans g.v12.symm), k.v13.trans (h.v13.trans g.v13.symm), k.v14.trans (h.v14.trans g.v14.symm),
    k.v15.trans (h.v15.trans g.v15.symm)⟩

section
variable {old new : World σ} {Rel : σ → L → St R → St R → Prop} {Q : Final σ L R → Final σ L R → Prop}
-- The two elapsed-time labels take one extra block before the same exit.
def Meets (old new : World σ) (Rel : σ → L → St R → St R → Prop) (Q : Final σ L R → Final σ L R → Prop) (a b : Step L R) (w : σ) : Prop :=
  (∃ i j u l s t, Comes old Old.step i a w u l s ∧ Comes new New.step j b w u l t ∧ Rel u l s t) ∨
  (∃ f g, Runs old Old.step a w f ∧ Runs new New.step b w g ∧ Q f g)

theorem lock (h : ∀ w l s t, Rel w l s t → Meets old new Rel Q (Old.step l s) (New.step l t) w) (n : Nat) :
    ∀ {a b : Step L R} {w : σ}, Meets old new Rel Q a b w →
    (∀ f, run old Old.step n a w = some f → ∃ g, Runs new New.step b w g ∧ Q f g) ∧
    (∀ g, run new New.step n b w = some g → ∃ f, Runs old Old.step a w f ∧ Q f g) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b w m
    rcases m with ⟨i,j,u,l,s,t,x,y,r⟩ | ⟨f,g,x,y,r⟩
    · constructor
      · intro f p
        have := x.short p
        obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i+1), by omega⟩
        rw [x.run k] at p
        obtain ⟨g,q,z⟩ := (ih k (by omega) (h u l s t r)).1 f p
        exact ⟨g,y.runs q,z⟩
      · intro g p
        have := y.short p
        obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - (j+1), by omega⟩
        rw [y.run k] at p
        obtain ⟨f,q,z⟩ := (ih k (by omega) (h u l s t r)).2 g p
        exact ⟨f,x.runs q,z⟩
    · exact ⟨fun _ p => ⟨g,y,Runs.unique x ⟨n,p⟩ ▸ r⟩, fun _ p => ⟨f,x,Runs.unique y ⟨n,p⟩ ▸ r⟩⟩

variable {a b a' b' : Step L R} {w w' : σ}
theorem ends {f g : Final σ L R} (r : Q f g) (x : a.eval old w = .inr f := by rfl) (y : b.eval new w = .inr g := by rfl) :
    Meets old new Rel Q a b w := .inr ⟨f,g,Runs.now x,Runs.now y,r⟩
theorem run_same {X : L → St R → Step L R} {f : Final σ L R}
    (e : a.eval old w = a'.eval old w') (r : Runs old X a' w' f) : Runs old X a w f := by
  obtain ⟨n,r⟩ := r
  cases n
  · cases r
  · rename_i n; exact ⟨n+1, by simpa only [run,e] using r⟩
theorem across (x : a.eval old w = a'.eval old w') (y : b.eval new w = b'.eval new w')
    (h : Meets old new Rel Q a' b' w') : Meets old new Rel Q a b w := by
  rcases h with ⟨i,j,u,l,s,t,p,q,r⟩ | ⟨f,g,p,q,r⟩
  · exact .inl ⟨i,j,u,l,s,t,Comes.of_eval x p,Comes.of_eval y q,r⟩
  · exact .inr ⟨_,_,run_same x p,run_same y q,r⟩
theorem more {l : L} {s : St R} (h : Meets old new Rel Q a (New.step l s) w) :
    Meets old new Rel Q a (.goto l s) w := by
  rcases h with ⟨i,j,u,l',s',t,p,q,r⟩ | ⟨f,g,p,q,r⟩
  · exact .inl ⟨i,j+1,u,l',s',t,p,⟨w,l,s,rfl,q⟩,r⟩
  · exact .inr ⟨_,_,p,Runs.goto q,r⟩
theorem meets_call {f f' : Callee} {c c' : Ctx} {m m' : Mem} {pad pad' : Ctx → Mem → Step L R} {k k' : Ctx → Mem → V128 → Step L R} {w : σ}
    (h : match old w f c m, new w f' c' m' with
      | .ret w1 c1 m1 v1, .ret w2 c2 m2 v2 => w1 = w2 ∧ Meets old new Rel Q (k c1 m1 v1) (k' c2 m2 v2) w1
      | .throw w1 c1 m1, .throw w2 c2 m2 => w1 = w2 ∧ Meets old new Rel Q (pad c1 m1) (pad' c2 m2) w1
      | .trap, .trap => Q .trap .trap
      | _, _ => False) : Meets old new Rel Q (.call f c m pad k) (.call f' c' m' pad' k') w := by
  split at h
  · rename_i e1 e2; obtain ⟨rfl,h⟩ := h
    exact across (by simp only [Step.eval,e1]) (by simp only [Step.eval,e2]) h
  · rename_i e1 e2; obtain ⟨rfl,h⟩ := h
    exact across (by simp only [Step.eval,e1]) (by simp only [Step.eval,e2]) h
  · rename_i e1 e2; exact ends h (by simp only [Step.eval,e1]) (by simp only [Step.eval,e2])
  · exact h.elim
end

-- A real return never takes the branch reserved for a skipped clock.
theorem even (x y : U64) : ((x + y * 1000000000#64) ^^^ x) &&& 1#64 = 0#64 := by
  have e := BitVec.and_setWidth_allOnes 63 1 ((x + y * 1000000000#64) ^^^ x)
  rw [BitVec.setWidth_xor, BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_mul _ _ (by decide),
    show (1000000000#64).setWidth 1 = 0#1 by decide, BitVec.mul_zero, BitVec.add_zero, BitVec.xor_self] at e
  exact e

section
variable {plain : σ → Callee → Ctx → Mem → Bool} {old new : World σ} {call : World σ} {w : σ}
theorem real (ws : Spec.Worlds plain old new) {c m w' c' m' v}
    (e : Spec.timing plain old w (.guest Spec.now) c m = .ret w' c' m' v) :
    ((c'.x0 ^^^ c'.x1) &&& 1#64) = 0#64 := by
  rcases timing_le plain old w (.guest Spec.now) c m with t | t
  · rw [t] at e; cases e
  rw [t] at e
  obtain ⟨f,h⟩ := ClockProof.old_stops (call := old) (w := w) (c := c) (m := m)
  have p := ws.slow w c m f (Runs.now h)
  simp only [Step.eval, e, Answer.final, Sum.inr.injEq] at p
  subst f
  rw [ClockProof.ordinary (Runs.now h)]
  exact even _ _

def common : L → Prop
  | .draw_elapsed | .unwind_elapsed => False
  | _ => True
def Identical (_ : σ) (l : L) (s t : St R) : Prop := common l ∧ s = t
local notation "Pair" => Meets call call Identical Eq
theorem same_step {t : Step L R} (h : Leads call (fun _ l _ => common l) (fun _ => True) t w) : Pair t t w := by
  cases e : t.eval call w with
  | inl p =>
    obtain ⟨u,l,s⟩ := p
    exact .inl ⟨0,0,u,l,s,s,e,e,h.next e,rfl⟩
  | inr f => exact .inr ⟨f,f,Runs.now e,Runs.now e,rfl⟩

theorem together {f c m pad} {k k' : Ctx → Mem → V128 → Step L R}
    (ok : ∀ w' c' m' v, call w f c m = .ret w' c' m' v → Pair (k c' m' v) (k' c' m' v) w')
    (ex : ∀ w' c' m', Pair (pad c' m') (pad c' m') w') :
    Pair (.call f c m pad k) (.call f c m pad k') w := by
  refine meets_call ?_
  cases e : call w f c m with
  | ret => exact ⟨rfl,ok _ _ _ _ e⟩
  | throw => exact ⟨rfl,ex _ _ _⟩
  | trap => rfl

theorem pair_guard {p : Bool} {a b : Step L R} (h : Pair a b w) : Pair (if !p then .trap else a) (if !p then .trap else b) w := by
  cases p
  · exact .inr ⟨.trap,.trap,Runs.now rfl,Runs.now rfl,rfl⟩
  · exact h

variable (ws : Spec.Worlds plain old new)
local notation "Timed" => Spec.timing plain old
include ws in
theorem timed_steps (w : σ) (l : L) (s t : St R) (h : Identical w l s t) :
    Meets Timed Timed Identical Eq (Old.step l s) (New.step l t) w := by
  obtain ⟨valid,rfl⟩ := h
  cases l
  case draw_elapsed | unwind_elapsed => exact valid.elim
  case L130 =>
    dsimp only [Old.step, New.step, Old.L130, New.L130]
    refine together ?_ (fun _ _ _ => same_step (by leads))
    intro u c m v e
    rw [real ws e]
    refine more ?_
    dsimp only [New.step, New.unwind_elapsed]
    refine same_step ?_
    leads <;> trivial
  case Lc8 =>
    dsimp only [Old.step, New.step, Old.Lc8, New.Lc8]
    refine pair_guard (pair_guard (together ?_ (fun _ _ _ => same_step (by leads <;> trivial))))
    intro u c m v _
    refine pair_guard (pair_guard (together ?_ (fun _ _ _ => same_step (by leads))))
    intro u' c' m' v' e
    rw [real ws e]
    refine more ?_
    dsimp only [New.step, New.draw_elapsed]
    refine same_step ?_
    leads <;> trivial
  all_goals
    refine same_step ?_
    dsimp only [Old.step, Old.L124, Old.L128, Old.L12c, Old.L84, Old.Lac, Old.Lb0, Old.Lc0, Old.R128, Old.R12c, Old.R130, Old.unwind_, Old.unwind__1]
    leads <;> trivial
end

theorem shown : Spec.shown := by
  intro σ plain old new ws w c m f ne r
  rw [entry_eq, ← timing_eq ws] at r
  rw [entry_eq]
  have start : Meets (Spec.timing plain old) (Spec.timing plain old) Identical Eq (Old.entry c m) (Old.entry c m) w := by
    refine same_step ?_
    unfold Old.entry; dsimp only
    leads <;> trivial
  have h := fun n => lock (timed_steps ws) n start
  suffices Runs (Spec.timing plain old) Old.step (Old.entry c m) w f ∧ Runs (Spec.timing plain old) New.step (Old.entry c m) w f from
    ⟨runs_loose (timing_le plain old) ne this.1, runs_loose (timing_le plain new) ne (timing_eq ws ▸ this.2)⟩
  rcases r with ⟨n,p⟩ | ⟨n,p⟩
  · obtain ⟨g,q,rfl⟩ := (h n).1 f p; exact ⟨⟨n,p⟩,q⟩
  · obtain ⟨g,q,rfl⟩ := (h n).2 f p; exact ⟨q,⟨n,p⟩⟩

-- addresses a little below the stack pointer
theorem at_down {x : U64} (k : U64) (h : 65536 ≤ (at' x).toNat) (hk : k.toNat ≤ 65536) : at' (x - k) = at' x - k := by
  unfold at' at *
  cases u : wide <;> simp only [u, Bool.false_eq_true, ite_true, ite_false] at *
  have e (y : U64) : (y &&& 0xffffffff#64).toNat = y.toNat % 4294967296 := by
    rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e] at h
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_sub, e, e, BitVec.toNat_sub]; omega
theorem at_const : at' 0x4f0a000#64 + 0xc00 = at' Spec.global := by unfold at' Spec.global; cases wide <;> rfl
theorem const_in {m : Mem} (h : inside m Spec.global 0 8 = true) : inside m 0x4f0a000#64 3072 8 = true := by
  have a : (at' 0x4f0a000#64).toNat = 0x4f0a000 := by unfold at'; cases wide <;> rfl
  have b : (at' Spec.global).toNat = 0x4f0ac00 := by unfold at' Spec.global; cases wide <;> rfl
  simp only [inside, decide_eq_true_eq, a, b] at h ⊢; omega

variable {plain : σ → Callee → Ctx → Mem → Bool} {Good : σ → Mem → Prop} {Bound : σ → Prop} {Flies : U64 → Prop} {gl binds verts buf count start S E G sp : U64} {old new : World σ} {w : σ} {c c' : Ctx} {m m' : Mem}

section
variable (g : Spec.Game old plain Good Bound Flies gl binds verts buf count start S E G sp) (ws : Spec.Worlds plain old new)
include g
theorem stack_in (h : Good w m) (k j n : Nat) (l : k ≤ 65536) (i : j + n ≤ k) : inside m (sp - BitVec.ofNat 64 k) j n = true := by
  have s := g.stack w m h; have r := g.room
  rw [inside, at_down _ r (by rw [BitVec.toNat_ofNat]; omega), decide_eq_true_eq]
  bv_omega
theorem seen_near (csp : c.sp = sp) : Near (at' sp) (at' G + 0x98) m (Spec.seen c m) := by
  have r := g.room
  refine near_dead (a := at' sp - 0x20#64) (n := 16) ?_ (by bv_omega)
  rw [Spec.seen, csp, at_down _ r (by decide)]
  exact Same.refl.put (by simp)

-- the clock, asked in both worlds, leaves its frame and the field behind
include ws
theorem clock_old (h : Good w m) (csp : c.sp = sp) : ∃ c1 m1, old w (.guest Spec.now) c m = .ret w c1 m1 0 ∧ Kept c c1 ∧ Near (at' sp) (at' G + 0x98) m m1 := by
  have r := g.room
  have n1 := seen_near (m := m) g csp
  have i (j n : Nat) (l : j + n ≤ 32 := by decide) : inside m (c.sp + 0xffffffffffffffe0#64) j n = true := by
    rw [← ClockProof.down, csp]; exact stack_in g h 32 j n (by decide) l
  have at0 : at' (c.sp + 0xffffffffffffffe0#64) = at' sp - 0x20#64 := by rw [← ClockProof.down, csp]; exact at_down _ r (by decide)
  have at1 : at' (ClockProof.asked c).x1 = at' sp - 0x10#64 := by
    show at' (c.sp + 0xffffffffffffffe0#64 + 0x10#64) = _
    rw [show c.sp + 0xffffffffffffffe0#64 + 0x10#64 = sp - 0x10#64 by rw [csp]; bv_omega]; exact at_down _ r (by decide)
  have p : inside (Spec.seen c m) (ClockProof.asked c).x1 0 16 = true := by
    show inside m (c.sp + 0xffffffffffffffe0#64 + 0x10#64) 0 16 = true
    rw [show c.sp + 0xffffffffffffffe0#64 + 0x10#64 = sp - 0x10#64 by rw [csp]; bv_omega]; exact stack_in g h 16 0 16 (by decide) (by decide)
  obtain ⟨c1, m1, v, e, k, t⟩ := g.time w (ClockProof.asked c) (Spec.seen c m) rfl p
  rw [at1] at t
  have t : Rt.Same _ _ _ _ := t
  have j (a n : Nat) (l : a + n ≤ 32 := by decide) : inside m1 (c.sp + 0xffffffffffffffe0#64) a n = true := by
    rw [inside, ← t.1]; exact i a n l
  have back : ld128 m1 (at' (c.sp + 0xffffffffffffffe0#64)) = of64 c.x29 c.x30 := by
    rw [← t.ld128 (by rw [at0]; constructor <;> bv_omega), ClockProof.seen_eq, st128, ld128_put]
  have q : Runs old Clock.Old.step (Clock.Old.entry c m) w (.ret w
      { c1 with
        x0 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x18) + ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x10) * ((0xca00#64 &&& 0xffffffff0000ffff#64) ||| 0x3b9a0000#64)
        x1 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x18), x2 := ld64 m1 (at' (c.sp + 0xffffffffffffffe0#64) + 0x10)
        x29 := lane 64 (of64 c.x29 c.x30) 0, x30 := lane 64 (of64 c.x29 c.x30) 1, sp := c.sp + 0xffffffffffffffe0#64 + 0x20#64 } m1 0) := by
    rw [ClockProof.old_shape, i 0 16]; bools
    refine Runs.call e ?_
    rw [j 16 8, j 24 8]; bools
    unfold ClockProof.finish; dsimp only [ClockProof.locals]
    rw [j 0 16, back]; bools
    exact Runs.now rfl
  have q := ws.slow _ _ _ _ q
  simp only [Step.eval, Sum.inr.injEq] at q
  refine ⟨_, _, ClockProof.final_inj (L := Clock.L) (R := Clock.R) q, ⟨k.x19, k.x20, k.x21, k.x22, k.x23, k.x24, k.x25, k.x26, k.x27, k.x28,
    by simp only [lane_of64_0], by show c.sp + 0xffffffffffffffe0#64 + 0x20#64 = c.sp; bv_omega, k.v8, k.v9, k.v10, k.v11, k.v12, k.v13, k.v14, k.v15⟩, ?_⟩
  exact near_trans n1 (near_dead t (by bv_omega))
theorem clock_new (h : Good w m) (csp : c.sp = sp) (d : Spec.closing c.x30 = true) :
    ∃ c1 m1, new w (.guest Spec.now) c m = .ret w c1 m1 0 ∧ Kept c c1 ∧ c1.x0 = 0 ∧ c1.x1 = 1 ∧ Near (at' sp) (at' G + 0x98) m m1 := by
  have n1 := seen_near (m := m) g csp
  have g1 := g.near _ _ _ h n1
  obtain ⟨a, b, e⟩ := g.never w _ g1
  have r := g.room
  have i : inside m (c.sp - 0x20#64) 0 16 = true := csp ▸ stack_in g h 32 0 16 (by decide) (by decide)
  have q := ClockProof.skips new w c m d i a b (by
    rw [e, csp, at_down _ r (by decide)]
    have := g.field; obtain ⟨x, y⟩ := this
    constructor <;> bv_omega)
  have q := ws.fast _ _ _ _ q
  simp only [Step.eval, Sum.inr.injEq] at q
  refine ⟨_, _, ClockProof.final_inj (L := Clock.L) (R := Clock.R) q, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  rw [e]
  exact near_trans n1 (near_field (Same.refl.put (by simp)))
end

-- what holds of the two states at a label
structure In (Good : Mem → Prop) (sp F : U64) (s t : St R) : Prop where
  r : t.r = { s.r with x8 := t.r.x8, x9 := t.r.x9 }
  rsp : s.r.sp = sp
  side : Side s.c t.c
  mem : Near (at' sp) F s.m t.m
  good : Good s.m
  good' : Good t.m
def Rel (Good : σ → Mem → Prop) (Bound : σ → Prop) (Flies : U64 → Prop) (gl buf count start S sp F : U64) (w : σ) (l : L) (s t : St R) : Prop :=
  In (Good w) sp F s t ∧ match l with
  | .L84 => s.c.sp = sp ∧ s.r.x20 = gl ∧ s.r.x23 = buf ∧ s.r.x25 = S ∧ s.r.x21 = (count.setWidth 32).setWidth 64 ∧ s.r.x22 = (start.setWidth 32).setWidth 64
  | .Lc0 | .Lc8 => s.c.sp = sp ∧ s.r.x20 = gl ∧ s.r.x23 = buf ∧ s.r.x25 = S ∧ s.r.x21 = (count.setWidth 32).setWidth 64 ∧
      s.r.x22 = (start.setWidth 32).setWidth 64 ∧ Bound w
  | .L128 | .L12c | .L130 => s.c.sp = sp ∧ Flies s.r.x0
  | .R128 | .R12c | .R130 => s.c.sp = sp ∧ Thrown s.c t.c ∧ Flies s.c.x0
  | .unwind_ | .unwind__1 => Thrown s.c t.c ∧ Flies s.c.x0
  | .Lac | .Lb0 | .L124 | .draw_elapsed | .unwind_elapsed => False

section
variable (g : Spec.Game old plain Good Bound Flies gl binds verts buf count start S E G sp) (ws : Spec.Worlds plain old new)
local notation "F" => at' G + 0x98
local notation "Go" => Meets old new (Rel Good Bound Flies gl buf count start S sp F) (Ends sp F)
include g ws
theorem both {a : U64} {n : Nat} {pad pad' : Ctx → Mem → Step L R} {k k' : Ctx → Mem → V128 → Step L R} (side : Side c c') (csp : c.sp = sp)
    (lr : c.x30 = c'.x30) (near : Near (at' sp) F m m') (good : Good w m) (good' : Good w m') (q : Asks Bound Flies gl binds verts buf count start S w a n c m)
    (q' : Asks Bound Flies gl binds verts buf count start S w a n c' m') (args : Args n c c')
    (kr : ∀ w1 c1 c1' m1 m1' v v', old w (.guest a) c m = .ret w1 c1 m1 v → Side c1 c1' → c1.sp = sp →
      Near (at' sp) F m1 m1' → Good w1 m1 → Good w1 m1' → Go (k c1 m1 v) (k' c1' m1' v') w1)
    (kt : ∀ w1 c1 c1' m1 m1', Side c1 c1' → Thrown c1 c1' ∧ Flies c1.x0 → Near (at' sp) F m1 m1' → Good w1 m1 → Good w1 m1' → Go (pad c1 m1) (pad' c1' m1') w1) :
    Go (.call (.guest a) c m pad k) (.call (.guest a) c' m' pad' k') w := by
  refine meets_call ?_
  obtain ⟨ne, pl⟩ := g.asks w _ _ _ _ good' q'
  rw [ws.rest w (.guest a) c' m' pl (fun e => ne (Callee.guest.inj e))]
  have b := g.blind w a n c c' m m' q q' args side csp lr near good good'
  generalize e1 : old w (.guest a) c m = a1 at b ⊢
  generalize old w (.guest a) c' m' = a2 at b ⊢
  cases b with
  | ret s csp n g1 g2 => exact ⟨rfl, kr _ _ _ _ _ _ _ e1 s csp n g1 g2⟩
  | throw s t f n g1 g2 => exact ⟨rfl, kt _ _ _ _ _ s ⟨t, f⟩ n g1 g2⟩
  | trap => trivial
-- a call of the clock in both: they answer on their own, and the runs go on with near memories
theorem clocks {pad pad' : Ctx → Mem → Step L R} {k k' : Ctx → Mem → V128 → Step L R} (side : Side c c') (csp : c.sp = sp)
    (d : Spec.closing c'.x30 = true) (near : Near (at' sp) F m m') (good : Good w m) (good' : Good w m')
    (h : ∀ c1 c1' m1 m1', c1'.x0 = 0 → c1'.x1 = 1 → Side c1 c1' → c1.sp = sp → Near (at' sp) F m1 m1' → Good w m1 → Good w m1' → Go (k c1 m1 0) (k' c1' m1' 0) w) :
    Go (.call (.guest Spec.now) c m pad k) (.call (.guest Spec.now) c' m' pad' k') w := by
  obtain ⟨c1, m1, e1, k1, n1⟩ := clock_old (w := w) (c := c) g ws good csp
  obtain ⟨c2, m2, e2, k2, z, o, n2⟩ := clock_new (w := w) (c := c') g ws good' (side.sp ▸ csp) d
  refine meets_call ?_
  rw [e1, e2]
  exact ⟨rfl, h _ _ _ _ z o (side_kept side k1 k2) (k1.sp.trans csp) (near_trans (near_symm n1) (near_trans near n2)) (g.near _ _ _ good n1) (g.near _ _ _ good' n2)⟩
theorem opening_call {pad : Ctx → Mem → Step L R} {k : Ctx → Mem → V128 → Step L R} (csp : c.sp = sp)
    (d : c.x30 = Spec.draw + 0x34#64) (good : Good w m)
    (h : ∀ c1 m1, Side c1 c1 → c1.sp = sp → Near (at' sp) F m1 m1 → Good w m1 → Good w m1 → Go (k c1 m1 0) (k c1 m1 0) w) :
    Go (.call (.guest Spec.now) c m pad k) (.call (.guest Spec.now) c m pad k) w := by
  obtain ⟨c1,m1,e,k1,n⟩ := clock_old (w := w) (c := c) g ws good csp
  have good1 := g.near _ _ _ good n
  refine meets_call ?_
  rw [ClockProof.opening ws d, e]
  exact ⟨rfl,h _ _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (k1.sp.trans csp) near_refl good1 good1⟩
-- the addition in both, of different times
theorem adds {pad pad' : Ctx → Mem → Step L R} {k k' : Ctx → Mem → V128 → Step L R} {d d' : U64} (side : Side c c') (csp : c.sp = sp)
    (near : Near (at' sp) F m m') (good : Good w m) (good' : Good w m')
    (h : ∀ c1 c1' m1 m1' v v', Side c1 c1' → c1.sp = sp → Near (at' sp) F m1 m1' → Good w m1 → Good w m1' → Go (k c1 m1 v) (k' c1' m1' v') w) :
    Go (.call (.leaf 0x24b1130 [d, G + 0x98] []) c m pad k) (.call (.leaf 0x24b1130 [d', G + 0x98] []) c' m' pad' k') w := by
  obtain ⟨c1, m1, v1, e1, k1, n1⟩ := g.add w c m d good
  obtain ⟨c2, m2, v2, e2, k2, n2⟩ := g.add w c' m' d' good'
  refine meets_call ?_
  rw [ws.rest w _ c' m' (g.adds _ _ _ d') (fun e => by cases e), e1, e2]
  have n1 : Near (at' sp) F m m1 := near_field n1
  have n2 : Near (at' sp) F m' m2 := near_field n2
  exact ⟨rfl, h _ _ _ _ _ _ (side_kept side k1 k2) (k1.sp.trans csp) (near_trans (near_symm n1) (near_trans near n2)) (g.near _ _ _ good n1) (g.near _ _ _ good' n2)⟩

omit g ws in
theorem args1 (a : c.x0 = c'.x0) : Args 1 c c' := ⟨fun _ => a, fun x => absurd x (by decide), fun x => absurd x (by decide), fun x => absurd x (by decide)⟩
omit g ws in
theorem args2 (a : c.x0 = c'.x0) (b : c.x1 = c'.x1) : Args 2 c c' := ⟨fun _ => a, fun _ => b, fun x => absurd x (by decide), fun x => absurd x (by decide)⟩
omit g ws in
theorem trap : Go .trap .trap w := ends (f := .trap) (g := .trap) trivial
omit g ws in
theorem guard {p : Bool} {a b : Step L R} (h : Go a b w) : Go (if !p then .trap else a) (if !p then .trap else b) w := by
  cases p
  · exact trap
  · exact h
omit g ws in
theorem branch {p : Prop} [Decidable p] {a b a' b' : Step L R} (x : Go a a' w) (y : Go b b' w) : Go (if p then a else b) (if p then a' else b') w := by
  split <;> assumption
omit g ws in
theorem to {l : L} {s t : St R} (h : Rel Good Bound Flies gl buf count start S sp F w l s t) : Go (.goto l s) (.goto l t) w := .inl ⟨0,0,w,l,s,t,rfl,rfl,h⟩

theorem bc0 {s t : St R} (h : Rel Good Bound Flies gl buf count start S sp F w .Lc0 s t) : Go (Old.Lc0 s) (Old.Lc0 t) w := by
  obtain ⟨c, m, r⟩ := s; obtain ⟨c', m', r'⟩ := t
  obtain ⟨⟨e, rsp, side, mem, good, good'⟩, csp, rfl, rfl, rfl, p21, p22, bd⟩ := h
  dsimp only at *
  generalize r'.x8 = y at e; generalize r'.x9 = z at e; subst e
  subst rsp
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := g.clear
  unfold Old.Lc0; dsimp only
  rw [near_in mem, near_in mem, near_ld64 mem c7]
  refine guard ?_
  refine guard ?_
  exact to ⟨⟨rfl, rfl, side, near_put mem, g.bound _ _ good bd, near_ld64 mem c7 ▸ g.bound _ _ good' bd⟩, csp, rfl, rfl, rfl, p21, p22, bd⟩
theorem b84 {s t : St R} (h : Rel Good Bound Flies gl buf count start S sp F w .L84 s t) : Go (Old.L84 s) (Old.L84 t) w := by
  obtain ⟨c, m, r⟩ := s; obtain ⟨c', m', r'⟩ := t
  obtain ⟨⟨e, rsp, side, mem, good, good'⟩, csp, rfl, rfl, rfl, p21, p22⟩ := h
  dsimp only at *
  generalize r'.x8 = y at e; generalize r'.x9 = z at e; subst e
  subst rsp
  obtain ⟨-, -, -, -, -, c6, -, c8, c9, c10, -⟩ := g.clear
  unfold Old.L84; dsimp only
  rw [near_in mem, near_in mem, near_in mem, near_ld64 mem c6, near_ld32 mem c8, near_ld64 mem c10, g.owner _ _ good]
  refine guard ?_
  refine guard ?_
  refine guard ?_
  refine both g ws (by constructor <;> first | rfl | exact side.x29 | exact side.sp) csp rfl mem good good' (.buffer rfl rfl rfl)
    (near_ld64 mem c10 ▸ .buffer rfl (by dsimp only; rw [near_ld32 mem c8]) rfl) (args2 rfl rfl) ?_ ?_
  · intro w1 c1 c1' m1 m1' v _ e1 si csp1 n g1 g2
    have bd : Bound w1 := g.fixes _ _ _ _ _ _ _ good rfl rfl e1
    try dsimp only
    rw [near_in n, near_ld64 n c9, near_in n]
    refine guard ?_
    split
    · exact to ⟨⟨rfl, rfl, si, n, g1, g2⟩, csp1, rfl, rfl, rfl, p21, p22, bd⟩
    · rename_i z
      have z : ld64 m1 (at' E + 0x498) ≠ 0#64 := fun e => z (by rw [e]; rfl)
      refine guard ?_
      refine to ⟨⟨rfl, rfl, si, near_put n, g.unbound _ _ g1 z, ?_⟩, csp1, rfl, rfl, rfl, p21, p22, bd⟩
      have := g.unbound _ _ g2; rw [near_ld64 n c9] at this; exact this z
  · intro w1 c1 c1' m1 m1' si th n g1 g2
    exact to ⟨⟨rfl, rfl, si, n, g1, g2⟩, th⟩

-- the field's address, as the draw loads it after a call of the clock
omit ws in
theorem place (h : Good w m) : ld64 m (at' (ld64 m (at' 0x4f0a000#64 + 0xc00)) + 0x1d8) = G ∧ inside m 0x4f0a000#64 3072 8 = true ∧
    inside m (ld64 m (at' 0x4f0a000#64 + 0xc00)) 472 8 = true := by
  obtain ⟨t, -, e⟩ := g.never w m h
  simp only [Spec.there, Bool.and_eq_true] at t
  rw [at_const]
  refine ⟨e, const_in t.1.1.1, ?_⟩
  have := t.1.1.2
  simp only [inside, decide_eq_true_eq] at this ⊢; omega
omit ws in
theorem frame_clear (k : U64) (n : Nat) (h : k.toNat + n ≤ 80) (hn : 0 < n) : Clear (at' sp) F (at' sp + k) n := by
  have := g.room
  exact ⟨by constructor <;> bv_omega, (show Rt.Apart (at' sp) 80 F 8 from g.frame).within k n h hn⟩

theorem b130 {s t : St R} (h : Rel Good Bound Flies gl buf count start S sp F w .L130 s t) : Go (Old.L130 s) (New.L130 t) w := by
  obtain ⟨c, m, r⟩ := s; obtain ⟨c', m', r'⟩ := t
  obtain ⟨⟨e, rsp, side, mem, good, good'⟩, csp, f⟩ := h
  dsimp only at *
  generalize r'.x8 = y at e; generalize r'.x9 = z at e; subst e
  unfold Old.L130 New.L130; dsimp only
  refine clocks g ws { side with } csp (by dsimp only; decide) mem good good' ?_
  intro c1 c1' m1 m1' z0 z1 si csp1 n g1 g2
  rw [z0, z1]
  refine more ?_
  dsimp only [New.step, New.unwind_elapsed]
  obtain ⟨p1, i1, j1⟩ := place g g1; obtain ⟨p2, i2, j2⟩ := place g g2
  try dsimp only
  rw [p1, p2, i1, i2, j1, j2]; bools
  refine adds (d' := 0#64) g ws { si with } csp1 n g1 g2 ?_
  intro c2 c2' m2 m2' v v' si csp2 n g1 g2
  have f : Flies (0#64 ||| (0#64 ||| r.x0)) := by simpa only [BitVec.zero_or] using f
  refine both g ws (by constructor <;> first | rfl | exact si.x29 | exact si.sp) csp2 rfl n g1 g2 (.resume f rfl) (.resume f rfl) (args1 rfl) ?_ ?_
  · intro w1 c1 c1' m1 m1' v v' e
    exact absurd e (g.noreturn _ _ _ _ _ _ _ g1 f rfl)
  · intro w1 c1 c1' m1 m1' si th n g1 g2
    refine ends ?_ rfl rfl
    exact ⟨rfl, si, th.1, n⟩

theorem bc8 {s t : St R} (h : Rel Good Bound Flies gl buf count start S sp F w .Lc8 s t) : Go (Old.Lc8 s) (New.Lc8 t) w := by
  obtain ⟨c, m, r⟩ := s; obtain ⟨c', m', r'⟩ := t
  obtain ⟨⟨e, rsp, side, mem, good, good'⟩, csp, rfl, rfl, rfl, p21, p22, bd⟩ := h
  dsimp only at *
  generalize r'.x8 = y at e; generalize r'.x9 = z at e; subst e
  subst rsp
  obtain ⟨-, c2, -, c4, -, -, -, -, -, -, c11⟩ := g.clear
  unfold Old.Lc8 New.Lc8; dsimp only
  rw [near_in mem, near_in mem, near_ld32 mem c4, near_ld64 mem c11]
  refine guard ?_
  refine guard ?_
  refine both g ws (by constructor <;> first | rfl | exact side.x29 | exact side.sp) csp rfl mem good good' (.elements bd rfl (by dsimp only; rw [p21, back32, BitVec.zero_or]) rfl (by dsimp only; rw [p22]) rfl)
    (near_ld64 mem c11 ▸ .elements bd (by dsimp only; rw [near_ld32 mem c4]) (by dsimp only; rw [p21, back32, BitVec.zero_or]) rfl (by dsimp only; rw [p22]) rfl) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ ?_ ?_
  · intro w1 c1 c1' m1 m1' v _ _ si csp1 n g1 g2
    try dsimp only
    rw [near_in n, near_ld64 n c2]
    refine guard ?_
    refine guard ?_
    refine clocks g ws ?_ ?_ ?_ (near_put n) (g.counted _ _ g1) (near_ld64 n c2 ▸ g.counted _ _ g2) ?_
    · exact { si with }
    · exact csp1
    · show Spec.closing 0x453ebc4#64 = true; decide
    intro c1 c1' m1 m1' z0 z1 si csp1 n g1 g2
    rw [z0, z1]
    refine more ?_
    dsimp only [New.step, New.draw_elapsed]
    obtain ⟨p1, i1, j1⟩ := place g g1; obtain ⟨p2, i2, j2⟩ := place g g2
    try dsimp only
    rw [p1, p2, i1, i2, j1, j2]; bools
    refine adds (d' := 0#64) g ws { si with } csp1 n g1 g2 ?_
    intro c2 c2' m2 m2' v v' si csp2 n g1 g2
    have f0 : Clear (at' r.sp) F (at' r.sp) 16 := by simpa using frame_clear g 0 16 (by decide) (by decide)
    try dsimp only
    rw [near_in n, near_ld128 n f0]
    refine guard ?_
    refine ends ?_ rfl rfl
    exact ⟨rfl, rfl, { si with x29 := rfl, sp := rfl }, rfl, n⟩
  · intro w1 c1 c1' m1 m1' si th n g1 g2
    exact to ⟨⟨rfl, rfl, si, n, g1, g2⟩, th⟩

theorem bunwind {s t : St R} (h : Rel Good Bound Flies gl buf count start S sp F w .unwind_ s t) : Go (Old.unwind_ s) (Old.unwind_ t) w := by
  obtain ⟨⟨e, rsp, side, mem, good, good'⟩, th⟩ := h
  have e2 : t.r.sp = s.r.sp := by rw [e]
  unfold Old.unwind_; dsimp only
  rw [← th.1.x30, ← side.sp, e2, rsp]
  have i : In (Good w) sp F s t := ⟨e, rsp, side, mem, good, good'⟩
  repeat' split
  all_goals first
    | exact to ⟨i, eq_of_beq (by assumption), th⟩
    | exact to ⟨i, th⟩

theorem blocks (w : σ) (l : L) (s t : St R) (h : Rel Good Bound Flies gl buf count start S sp F w l s t) : Go (Old.step l s) (New.step l t) w := by
  have land (l : L) (i : In (Good w) sp F s t) (csp : s.c.sp = sp) (th : Thrown s.c t.c)
      (fl : Flies s.c.x0) (up : ∀ s' t', In (Good w) sp F s' t' → s'.c.sp = sp → Flies s'.r.x0 → Rel Good Bound Flies gl buf count start S sp F w l s' t') : Rel Good Bound Flies gl buf count start S sp F w l
      ⟨s.c, s.m, { s.r with sp := s.c.sp, x0 := s.c.x0, x8 := s.c.x8, x9 := s.c.x9 }⟩ ⟨t.c, t.m, { t.r with sp := t.c.sp, x0 := t.c.x0, x8 := t.c.x8, x9 := t.c.x9 }⟩ :=
    up _ _ ⟨by dsimp only; rw [th.x0, i.side.sp]; conv => lhs; rw [i.r], csp, i.side, i.mem, i.good, i.good'⟩ csp fl
  cases l
  case L84 => exact b84 g ws h
  case Lac => exact h.2.elim
  case Lb0 => exact h.2.elim
  case Lc0 => exact bc0 g ws h
  case Lc8 => exact bc8 g ws h
  case L124 => exact h.2.elim
  case L130 => exact b130 g ws h
  case L128 => exact to ⟨h.1, h.2⟩
  case L12c => exact to ⟨h.1, h.2⟩
  case R128 => exact to (land _ h.1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ a b f => ⟨a, b, f⟩)
  case R12c => exact to (land _ h.1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ a b f => ⟨a, b, f⟩)
  case R130 => exact to (land _ h.1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ a b f => ⟨a, b, f⟩)
  case unwind_ => exact bunwind g ws h
  case unwind__1 =>
    refine ends ?_ rfl rfl
    exact ⟨rfl, h.1.side, h.2.1, h.1.mem⟩
  case draw_elapsed => exact h.2.elim
  case unwind_elapsed => exact h.2.elim

omit g in
theorem enters (g : Spec.Game old plain Good Bound Flies c.x0 c.x1 c.x2 c.x3 c.x4 c.x5 S E G (c.sp - 0x50#64)) (gM : Good w (Spec.pushed c m)) :
    Meets old new (Rel Good Bound Flies c.x0 c.x3 c.x4 c.x5 S (c.sp - 0x50#64) F) (Ends (c.sp - 0x50#64) F) (Old.entry c m) (Old.entry c m) w := by
  unfold Old.entry; dsimp only
  rw [show c.sp + 0xffffffffffffffb0#64 = c.sp - 0x50#64 by bv_omega]
  simp only [BitVec.zero_or, lane_of64_0, lane_of64_1]
  refine guard ?_
  unfold Spec.pushed at gM
  generalize c.sp - 0x50#64 = sp at g gM ⊢
  refine opening_call g ws ?_ ?_ gM ?_
  · rfl
  · rfl
  intro c1 m1 si csp1 n g1 g2
  refine both g ws (by constructor <;> rfl) csp1 rfl n g1 g2 (.bind rfl rfl rfl) (.bind rfl rfl rfl) (args2 rfl rfl) ?_ ?_
  · intro w1 c2 c2' m2 m2' v _ _ si csp2 n g1 g2
    obtain ⟨-, -, a3, -, a5, -, a7, -⟩ := g.clear
    rw [near_in n, g.state _ _ g1, g.state _ _ g2]
    refine guard ?_
    refine both g ws (by constructor <;> first | rfl | exact si.x19 | exact si.x20 | exact si.x29 | exact si.sp) csp2 rfl n g1 g2 (.attach rfl rfl rfl) (.attach rfl rfl rfl) (args2 rfl rfl) ?_ ?_
    · intro w1 c3' c3'' m3 m3' v _ _ si csp3 n g1 g2
      rw [near_in n, near_in n, near_in n, near_ld64 n a3, near_ld64 n a7, near_ld32 n a5]
      refine guard (guard ?_)
      rw [g.kind _ _ g1]
      split
      · rename_i e
        exact to ⟨⟨rfl, rfl, { si with }, n, g1, g2⟩, csp3, rfl, rfl, rfl, rfl, rfl, g.held _ _ g1 (eq_of_beq e)⟩
      · refine guard ?_
        exact to (l := .L84) ⟨⟨rfl, rfl, si, n, g1, g2⟩, csp3, rfl, rfl, rfl, rfl, rfl⟩
    · intro w1 c1 c1' m1 m1' si th n g1 g2
      exact to ⟨⟨rfl, rfl, si, n, g1, g2⟩, th⟩
  · intro w1 c1 c1' m1 m1' si th n g1 g2
    exact to ⟨⟨rfl, rfl, si, n, g1, g2⟩, th⟩
end

theorem hidden : Spec.hidden := by
  intro σ plain old new ws Good Bound Flies S E G w c m g good
  rw [entry_eq]
  have l := fun n => lock (blocks g ws) n (enters (w := w) ws g good)
  exact ⟨fun f ⟨n, r⟩ => let ⟨f', r', q⟩ := (l n).1 f r; ⟨f', r', q⟩, fun f ⟨n, r⟩ => let ⟨f', r', q⟩ := (l n).2 f r; ⟨f', r', q⟩⟩
end DrawProof

theorem inside_low {m : Mem} {x : U64} {k n j i : Nat} (h : inside m x k n = true) (l : j + i ≤ k + n := by decide) : inside m x j i = true := by
  simp only [inside, decide_eq_true_eq] at h ⊢; omega

namespace OverlayProof
theorem waits : Spec.waits := by
  funext l s
  cases l <;> first | rfl | skip
  show Overlay.New.L1d00 s = _
  unfold Overlay.New.L1d00 Spec.overlay Overlay.Old.step Overlay.Old.L1d00 Spec.timed Spec.newest Spec.count Spec.marked
  dsimp only [pick]
  simp only [back32]
  generalize ld64 s.m (at' s.r.x9 + 0x1d8) = x
  cases a : inside s.m s.r.x9 472 8 <;> bools
  cases b : inside s.m x 16 4 <;> bools
  have b1 := inside_low (j := 8) (i := 4) b
  have b2 := inside_low (j := 12) (i := 4) b
  have b3 := inside_low (j := 0) (i := 8) b
  rw [b1, b2, b3]
  bools
  generalize ld32 s.m (at' x + 0x10) = n
  generalize ld64 s.m (at' x) + _ = e
  generalize (ld64 s.m (at' e + 0x80) >>> 62 == 2#64) = t
  by_cases z : n = 0#32
  · subst z; rfl
  · have z' : (n != 0#32) = true := by simpa using z
    rw [z', if_neg z]
    cases inside s.m e 128 8 <;> cases t <;> rfl
end OverlayProof

namespace FrameProof
open Frame
-- where both versions are: at no label of the block's own, whose local is clear
def I (l : L) (s : St R) : Prop := l ≠ .L304_1 ∧ l ≠ .frame_counted ∧ s.r.count_ = 0#32
variable {σ : Type} {call : World σ}
theorem keeps (w : σ) (l : L) (s : St R) (h : I l s) : Leads call (fun _ => I) (fun _ => True) (Old.step l s) w := by
  obtain ⟨a, b, h⟩ := h
  cases l <;> first | exact absurd rfl a | exact absurd rfl b | skip
  all_goals as_aux_lemma =>
    leads
    all_goals exact ⟨nofun, nofun, h⟩
theorem entry_keeps (c : Ctx) (m : Mem) (w : σ) : Leads call (fun _ => I) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact ⟨nofun, nofun, rfl⟩
-- the second version makes the first one's step after n of its own
theorem meet_late {X Y : L → St R → Step L R} {l ly : L} {s z : St R} {b : Nat} {w : σ} (y : Comes call Y b (Y l s) w w ly z) (e : X l s = Y ly z)
    (k : Leads call (fun _ => I) (fun _ => True) (X l s) w) : Meet call X Y I l s w := by
  cases h : (X l s).eval call w with
  | inr f => exact .done (Runs.now h) (y.runs (Runs.now (e ▸ h)))
  | inl q => obtain ⟨w', l', s'⟩ := q; exact .again (n := 0) h (y.goto (k := 0) (e ▸ h)) (k.next h)
-- the rest of the block at .L304, once its object is known to lie in the memory
theorem rest (c : Ctx) (m : Mem) (r : R) (h : r.count_ = 0#32) (a : inside m r.x19 16 4 = true) (b : inside m r.x19 20 4 = true) :
    Old.L304 ⟨c, m, r⟩ = New.frame_counted ⟨c, m, { r with x8 := (ld32 m (at' r.x19 + 0x10)).setWidth 64, x9 := (ld32 m (at' r.x19 + 0x14)).setWidth 64, count_ := 0 }⟩ := by
  cases r; dsimp only at h a b; subst h
  unfold Old.L304 New.frame_counted; dsimp only
  rw [a, b]; bools; rfl

-- the second version comes to the same place, with its memory and count
theorem late {c : Ctx} {m m' : Mem} {r : R} {w : σ} {n : Nat} {x8 : U64} (e : Spec.frame .L304 ⟨c, m, r⟩ = Old.L304 ⟨c, m', r⟩) (h : r.count_ = 0#32)
    (a : inside m' r.x19 16 4 = true) (b : inside m' r.x19 20 4 = true) (k8 : x8 = (ld32 m' (at' r.x19 + 0x10)).setWidth 64)
    (y : Comes call New.step n (New.step .L304 ⟨c, m, r⟩) w w .frame_counted ⟨c, m', { r with x8 := x8, x9 := (ld32 m' (at' r.x19 + 0x14)).setWidth 64, count_ := 0 }⟩) :
    Meet call Spec.frame New.step I .L304 ⟨c, m, r⟩ w := by
  subst k8
  exact meet_late y (e.trans (rest c m' r h a b)) (e ▸ keeps w .L304 ⟨c, m', r⟩ ⟨nofun, nofun, h⟩)

theorem ld32_put {m : Mem} {a : U64} {v : U32} : ld32 (put m a 4 v) a = v := by
  have b (i : Nat) (hi : i < 4) : (put m a 4 v).byte (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    have e : (a + BitVec.ofNat 64 i - a).toNat = i := by rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]; omega
    rw [byte_put (by omega), e]
  have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide); have b3 := b 3 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at b0
  rw [ld32, b0, show a + 1 = a + BitVec.ofNat 64 1 from rfl, show a + 2 = a + BitVec.ofNat 64 2 from rfl, show a + 3 = a + BitVec.ofNat 64 3 from rfl, b1, b2, b3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

section
variable {c : Ctx} {m : Mem} {r : R}
theorem new_outside (a : inside m r.x19 152 8 = false) : New.L304 ⟨c, m, r⟩ = .trap := by
  unfold New.L304; dsimp only; rw [a]; bools
  simp only [ite_self]
variable (a : inside m r.x19 152 8 = true)
include a
-- the block from its test on
theorem new_test : New.L304 ⟨c, m, r⟩ =
    let go := fun (t : Bool) => if t then
        (if Spec.marked (ld64 m (at' r.x19 + 0x98)) then
          if !inside m r.x19 952 8 then .trap else .goto .L304_1 ⟨c, st64 m (at' r.x19 + 0x3b8) 0#64, { r with count_ := Spec.count m r.x19 }⟩
        else .goto .L304_1 ⟨c, st32 (st32 m (at' r.x19 + 0xc) 0#32) (at' r.x19 + 0x10) 0#32, { r with count_ := 0#32 }⟩)
      else .goto .frame_counted ⟨c, m, { r with x8 := (Spec.count m r.x19).setWidth 64, x9 := (ld32 m (at' r.x19 + 0x14)).setWidth 64, count_ := 0 }⟩
    if Spec.marked (ld64 m (at' r.x19 + 0x98)) then go true
    else if Spec.count m r.x19 = 0#32 then go false
    else if !inside m (Spec.newest m r.x19) 128 8 then .trap else go (!Spec.timed m r.x19) := by
  have a1 := inside_low (j := 8) (i := 4) a
  have a2 := inside_low (j := 12) (i := 4) a
  have a3 := inside_low (j := 16) (i := 4) a
  have a4 := inside_low (j := 20) (i := 4) a
  have a0 := inside_low (j := 0) (i := 8) a
  have a5 (v : U32) : inside (st32 m (at' r.x19 + 0xc) v) r.x19 16 4 = true := a3
  unfold New.L304 Spec.timed Spec.newest Spec.count Spec.marked; dsimp only [pick]
  rw [a, a0, a1, a2, a3, a4]; bools
  rw [a5]
  generalize ld64 m (at' r.x19) + _ = e
  generalize ld32 m (at' r.x19 + 0x10) = n
  generalize (ld64 m (at' r.x19 + 0x98) >>> 62 == 2#64) = t
  generalize (ld64 m (at' e + 0x80) >>> 62 == 2#64) = q
  have t1 : (b2i 32 true != 0#32) = true := by decide
  have t0 : (b2i 32 false != 0#32) = false := by decide
  by_cases z : n = 0#32
  · subst z; cases t
    · simp only [t0]; bools; rfl
    · simp only [t1]; bools
  · have z' : (n != 0#32) = true := by simpa using z
    simp only [z', if_neg z]
    cases inside m e 128 8 <;> cases t <;> cases q <;> simp only [t0, t1] <;> bools
end

-- both versions end alike where an access would leave the memory
theorem meet_trap {s : St R} {w : σ} (e : Spec.frame .L304 s = .trap) (g : New.L304 s = .trap) : Meet call Spec.frame New.step I .L304 s w :=
  .done (Runs.now (f := .trap) (by rw [e]; rfl)) (Runs.now (by show (New.L304 s).eval call w = _; rw [g]; rfl))
theorem limit {m : Mem} {x : U64} (k : inside m x 152 8 = true) : inside m x 16 4 = true ∧ inside m x 20 4 = true := ⟨inside_low k, inside_low k⟩
theorem far {b k j : U64} {n i : Nat} (h : n ≤ (j - k).toNat ∧ (j - k).toNat + i ≤ 2 ^ 64) : Apart (b + j) i (b + k) n := by
  rw [Apart, show b + j - (b + k) = j - k by bv_omega]; exact h

section
variable {c : Ctx} {m : Mem} {r : R}
-- what the claim says of the block, case by case
theorem says : Spec.frame .L304 ⟨c, m, r⟩ =
    if !inside m r.x19 152 8 then .trap
    else if Spec.marked (ld64 m (at' r.x19 + 0x98)) then
      if !inside m r.x19 952 8 then .trap else Old.L304 ⟨c, st64 m (at' r.x19 + 0x3b8) 0#64, r⟩
    else if Spec.count m r.x19 = 0#32 then Old.L304 ⟨c, m, r⟩
    else if !inside m (Spec.newest m r.x19) 128 8 then .trap
    else if Spec.timed m r.x19 then Old.L304 ⟨c, m, r⟩
    else Old.L304 ⟨c, st32 (st32 m (at' r.x19 + 0xc) 0#32) (at' r.x19 + 0x10) 0#32, r⟩ := rfl
theorem comes_0 {w : σ} {z : St R} (e : New.L304 ⟨c, m, r⟩ = .goto .frame_counted z) : Comes call New.step 0 (New.step .L304 ⟨c, m, r⟩) w w .frame_counted z := by
  show (New.L304 _).eval call w = _; rw [e]; rfl
theorem second (a4 : inside m r.x19 20 4 = true) : New.L304_1 ⟨c, m, r⟩ =
    .goto .frame_counted ⟨c, m, { r with x8 := r.count_.setWidth 64, x9 := (ld32 m (at' r.x19 + 0x14)).setWidth 64, count_ := 0 }⟩ := by
  unfold New.L304_1; dsimp only; rw [a4]; bools
theorem comes_1 {w : σ} {z z' : St R} (e : New.L304 ⟨c, m, r⟩ = .goto .L304_1 z) (g : New.L304_1 z = .goto .frame_counted z') :
    Comes call New.step 1 (New.step .L304 ⟨c, m, r⟩) w w .frame_counted z' :=
  ⟨w, .L304_1, z, by show (New.L304 _).eval call w = _; rw [e]; rfl, by show (New.L304_1 _).eval call w = _; rw [g]; rfl⟩
end

theorem block {s : St R} {w : σ} (h : I .L304 s) : Meet call Spec.frame New.step I .L304 s w := by
  obtain ⟨c, m, r⟩ := s
  have h0 : r.count_ = 0#32 := h.2.2
  have p := says (c := c) (m := m) (r := r)
  cases a : inside m r.x19 152 8
  · rw [a] at p; exact meet_trap p (new_outside a)
  have e := new_test (c := c) a
  obtain ⟨a3, a4⟩ := limit a
  rw [a] at p; bools at p
  cases t : Spec.marked (ld64 m (at' r.x19 + 0x98)) <;> rw [t] at e p <;> dsimp only at e <;> bools at e <;> bools at p
  · by_cases z : Spec.count m r.x19 = 0#32
    · rw [if_pos z] at e p
      exact late p h0 a3 a4 rfl (comes_0 e)
    · rw [if_neg z] at e p
      cases i : inside m (Spec.newest m r.x19) 128 8 <;> rw [i] at e p <;> bools at e <;> bools at p
      · exact meet_trap p e
      · cases q : Spec.timed m r.x19 <;> rw [q] at e p <;> bools at e <;> bools at p
        · exact late p h0 a3 a4 (by rw [st32, ld32_put]) (comes_1 e (second a4))
        · exact late p h0 a3 a4 rfl (comes_0 e)
  · cases i : inside m r.x19 952 8 <;> rw [i] at e p <;> bools at e <;> bools at p
    · exact meet_trap p e
    · exact late p h0 a3 a4 (by rw [st64, ld32_far (far (by decide))]; rfl) (comes_1 e (second a4))

theorem frames : Spec.frames := by
  intro σ call w c m f
  refine twins I (fun w l s h => ?_) (fun _ _ _ e => (entry_keeps c m w).next e) f
  by_cases l3 : l = .L304
  · exact l3 ▸ block (l3 ▸ h)
  · have e : Spec.frame l s = Old.step l s := by cases l <;> first | rfl | exact absurd rfl l3
    refine .same ?_ fun _ _ _ g => (keeps w l s h).next (e ▸ g)
    rw [e]; obtain ⟨a, b, -⟩ := h
    cases l <;> first | rfl | exact absurd rfl a | exact absurd rfl b | exact absurd rfl l3
end FrameProof

namespace LargestProof
open Frame
-- a mark is less than every sum of times
theorem less {t v : U64} (m : Spec.marked t = true) (p : v.msb = false) : csub64 t v 13 = true := by
  have h : t.msb = true := by
    unfold Spec.marked at m
    have := congrArg BitVec.toNat (eq_of_beq m)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
    have : t.toNat / 2 ^ 62 = 2 := this
    show 2 ^ 63 ≤ t.toNat; omega
  show (!BitVec.slt v t) = true
  rw [Bool.not_eq_true', BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, h, p]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  have := t.isLt; omega
def field (o : U64) : Prop := 8 ≤ o.toNat ∧ o.toNat ≤ 184 ∧ o.toNat % 8 = 0
-- the state in the loop at the entry i of the list, m0 being the memory at its start
structure At (m0 : Mem) (x a : U64) (n i : Nat) (s : St R) : Prop where
  x15 : s.r.x15 = x + 0x18#64
  x10 : s.r.x10 = x + 0x1a8#64
  x11 : s.r.x11 = x + 0x338#64
  x8 : s.r.x8 = a + BitVec.ofNat 64 (48 * i)
  x9 : s.r.x9 = a + BitVec.ofNat 64 (48 * n)
  lt : i < n
  list : ∀ i, i < n → ld64 s.m (at' (a + BitVec.ofNat 64 (48 * i))) = ld64 m0 (at' (a + BitVec.ofNat 64 (48 * i)))
  max : ld64 s.m (at' x + 0x228) = ld64 m0 (at' x + 0x228)
  own : ld64 s.m (at' x + 0x98) = ld64 m0 (at' x + 0x98)
def Good (m0 : Mem) (x a : U64) (n : Nat) : L → St R → Prop
  | .Le0, s | .Ld4, s => ∃ i, At m0 x a n i s
  | .L104, s | .Lc8, s => (∃ i, At m0 x a n i s) ∧ field s.r.x12
  | .L120, s => ld64 s.m (at' x + 0x228) = ld64 m0 (at' x + 0x228) ∧ ld64 s.m (at' x + 0x98) = ld64 m0 (at' x + 0x98)
  | _, _ => False
def End {σ : Type} (m0 : Mem) (x : U64) : Final σ L R → Prop
  | .exit _ _ z => ld64 z.m (at' x + 0x228) = ld64 m0 (at' x + 0x228) ∧ ld64 z.m (at' x + 0x98) = ld64 m0 (at' x + 0x98)
  | _ => True

section
variable {m0 : Mem} {x a : U64} {n : Nat} {σ : Type} {call : World σ} {w : σ} {s : St R}
  (wrap : ∀ j : U64, j.toNat < 1032 → at' (x + j) = at' x + j)
  (list : ∀ i, i < n → Apart (at' (a + BitVec.ofNat 64 (48 * i))) 8 (at' x) 1032 ∧ field (ld64 m0 (at' (a + BitVec.ofNat 64 (48 * i)))))
  (mark : Spec.marked (ld64 m0 (at' x + 0x98)) = true) (pos : (ld64 m0 (at' x + 0x228)).msb = false)
include wrap
theorem addr {b : U64} {o : U64} (h : field o) (hb : b.toNat ≤ 0x338) : at' (x + b + o) = at' x + (b + o) := by
  obtain ⟨-, h, -⟩ := h
  rw [BitVec.add_assoc]; exact wrap _ (by rw [BitVec.toNat_add]; omega)
include list
-- a store to an extreme of another field
theorem stored {i : Nat} (h : At m0 x a n i s) {o v : U64} (f : field o) {b : U64} (hb : b = 0x1a8#64 ∧ o ≠ 0x80#64 ∨ b = 0x338#64) :
    At m0 x a n i { s with m := st64 s.m (at' (x + b + o)) v } := by
  have f' := f; obtain ⟨f1, f2, f3⟩ := f'
  have hb' : b.toNat ≤ 0x338 := by rcases hb with h | h <;> simp [h]
  rw [addr wrap f hb']
  have n1 (k : U64) (hk : k = 0x228#64 ∨ k = 0x98#64) : Apart (at' x + k) 8 (at' x + (b + o)) 8 := by
    have ne : o.toNat ≠ 128 ∨ b = 0x338#64 := by
      rcases hb with h | h
      · exact .inl fun e => h.2 (BitVec.eq_of_toNat_eq e)
      · exact .inr h
    rw [Apart, show at' x + k - (at' x + (b + o)) = k - (b + o) by bv_omega]
    rcases hb with ⟨h, -⟩ | h <;> rcases hk with e | e <;> subst h e <;> bv_omega
  refine { h with list := fun j hj => ?_, max := ?_, own := ?_ }
  · refine Eq.trans ?_ (h.list j hj)
    have := (list j hj).1
    refine ld64_far ?_
    obtain ⟨p, q⟩ := this
    rcases hb with ⟨h, -⟩ | h <;> subst h <;> constructor <;> bv_omega
  · exact (ld64_far (n1 _ (.inl rfl))).trans h.max
  · exact (ld64_far (n1 _ (.inr rfl))).trans h.own

omit wrap list in
theorem fail (Q : Final σ L R → Prop) (h : Q .trap) (I : σ → L → St R → Prop) {p : Bool} {t : Step L R} (k : Leads call I Q t w) :
    Leads call I Q (if !p then .trap else t) w := by
  cases p
  · exact leads_trap h
  · exact k
include mark pos
theorem step (l : L) (h : Good m0 x a n l s) : Leads call (fun _ => Good m0 x a n) (End m0 x) (Spec.loop l s) w := by
  cases l <;> try exact h.elim
  case L120 => exact h
  case Ld4 =>
    obtain ⟨i, h⟩ := h
    show Leads call _ _ (Old.Ld4 s) w
    unfold Old.Ld4; dsimp only
    refine leads_ite (fun _ => leads_goto ⟨h.max, h.own⟩) fun e => leads_goto ⟨i + 1, { h with x8 := ?_, lt := ?_ }⟩
    · show s.r.x8 + 0x30#64 = _
      rw [h.x8, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
    · have := h.lt
      refine Classical.byContradiction fun c => e ?_
      have : n = i + 1 := by omega
      show (s.r.x8 + 0x30#64 == s.r.x9) = true
      rw [beq_iff_eq, h.x8, h.x9, this, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
  case Lc8 =>
    obtain ⟨⟨i, h⟩, f⟩ := h
    show Leads call _ _ (Old.Lc8 s) w
    unfold Old.Lc8; dsimp only
    refine fail _ trivial _ (fail _ trivial _ (fail _ trivial _ (leads_goto ⟨i, ?_⟩)))
    have := stored wrap list h (v := ld64 s.m (at' (s.r.x15 + s.r.x12))) f (.inr rfl)
    rw [← h.x11] at this; exact { this with }
  case L104 =>
    obtain ⟨⟨i, h⟩, f⟩ := h
    show Leads call _ _ (Old.L104 s) w
    unfold Old.L104; dsimp only
    refine fail _ trivial _ (leads_ite (fun _ => leads_goto ⟨⟨i, { h with }⟩, f⟩) fun _ => fail _ trivial _ (fail _ trivial _
      (leads_ite (fun _ => leads_goto ⟨⟨i, { h with }⟩, f⟩) fun _ => leads_goto ⟨i, { h with }⟩)))
  case Le0 =>
    obtain ⟨i, h⟩ := h
    show Leads call _ _ (Old.Le0 s) w
    obtain ⟨ap, f⟩ := list i h.lt
    have o : ld64 s.m (at' s.r.x8) = ld64 m0 (at' (a + BitVec.ofNat 64 (48 * i))) := by rw [h.x8]; exact h.list i h.lt
    unfold Old.Le0; dsimp only
    rw [o]
    refine fail _ trivial _ (fail _ trivial _ (fail _ trivial _ (leads_ite (fun _ => leads_goto ⟨⟨i, { h with }⟩, f⟩) fun e => ?_)))
    have ne : ld64 m0 (at' (a + BitVec.ofNat 64 (48 * i))) ≠ 0x80#64 := by
      intro z
      rw [z] at e
      refine e ?_
      have a1 : at' (s.r.x15 + 0x80#64) = at' x + 0x98 := by
        rw [h.x15, addr wrap ⟨by decide, by decide, by decide⟩ (by decide)]; rfl
      have a2 : at' (s.r.x10 + 0x80#64) = at' x + 0x228 := by
        rw [h.x10, addr wrap ⟨by decide, by decide, by decide⟩ (by decide)]; rfl
      rw [a1, a2, h.own, h.max]
      exact less mark pos
    have := stored wrap list h (v := ld64 s.m (at' (s.r.x15 + ld64 m0 (at' (a + BitVec.ofNat 64 (48 * i)))))) f (.inl ⟨rfl, ne⟩)
    rw [← h.x10] at this
    refine fail _ trivial _ (fail _ trivial _ (fail _ trivial _ (fail _ trivial _ (leads_goto ⟨⟨i, { this with }⟩, ?_⟩))))
    have q (M : Mem) (O : U64) (e : ld64 M (at' (a + BitVec.ofNat 64 (48 * i))) = O) : ld64 M (at' s.r.x8) = O := by rw [h.x8]; exact e
    exact Eq.mp (congrArg field (q _ _ (this.list i h.lt)).symm) f
end

theorem largest : Spec.largest := by
  intro σ call w w' n s z
  dsimp only
  generalize hx : s.r.x19 = x
  intro n0 h15 h10 h11 wrap h9 list mark pos r
  have list (i : Nat) (h : i < n) : Apart (at' (s.r.x8 + BitVec.ofNat 64 (48 * i))) 8 (at' x) 1032 ∧
      field (ld64 s.m (at' (s.r.x8 + BitVec.ofNat 64 (48 * i)))) := ⟨(list i h).1, (list i h).2.1, (list i h).2.2.1, (list i h).2.2.2⟩
  have start : At s.m x s.r.x8 n 0 s :=
    { x15 := h15, x10 := h10, x11 := h11, x8 := by simp, x9 := h9, lt := n0, list := fun _ _ => rfl, max := rfl, own := rfl }
  have key := fun w l (s' : St R) (h : Good s.m x s.r.x8 n l s') => step (call := call) (w := w) wrap list mark pos l h
  have e : End s.m x (.exit w' .L120 z) := r.inv key (key w .Le0 s ⟨0, start⟩)
  exact e
end LargestProof

/-! The assumptions can be met: a world whose runtime answers at once and whose other functions trap, and a memory with every object of a
draw in a place of its own -/
namespace Met
open Classical
def host : World Unit := fun w f c m => match f with | .guest _ => .trap | _ => .ret w c m 0
section
variable {L R : Type} (step : L → St R → Step L R) (entry : Ctx → Mem → Step L R)
def calls : World Unit := fun w f c m =>
  if f = .guest Spec.now then (if h : ∃ f, Runs host step (entry c m) () f then told h.choose else .trap) else host w f c m
-- a block that calls nothing of the game
def plain : Step L R → Prop
  | .call f _ _ pad k => (∀ a, f ≠ .guest a) ∧ (∀ c m, plain (pad c m)) ∧ ∀ c m v, plain (k c m v)
  | .tail .. => False
  | _ => True
variable {step entry}
theorem plain_ite {p : Prop} [Decidable p] {a b : Step L R} (x : plain a) (y : plain b) : plain (if p then a else b) := by split <;> assumption
theorem plain_goto {l : L} {s : St R} : plain (.goto l s) := trivial
theorem plain_ret {c m v} : plain (.ret c m v : Step L R) := trivial
theorem plain_throw {c m} : plain (.throw c m : Step L R) := trivial
theorem plain_trap : plain (.trap : Step L R) := trivial
theorem plain_host {n x c m pad} {k : Ctx → Mem → V128 → Step L R} (a : ∀ c m, plain (pad c m)) (b : ∀ c m v, plain (k c m v)) : plain (.call (.host n x) c m pad k) :=
  ⟨nofun, a, b⟩
theorem eval_eq (t : Step L R) : plain t → ∀ w, t.eval (calls step entry) w = t.eval host w := by
  induction t with
  | call f c m pad k ip ik =>
    intro ⟨a, b, d⟩ w
    simp only [Step.eval]
    rw [show calls step entry w f c m = host w f c m by unfold calls; exact if_neg (a _)]
    cases host w f c m with
    | ret w c m v => exact ik c m v (d c m v) w
    | throw w c m => exact ip c m (b c m) w
    | trap => rfl
  | tail => intro h; exact h.elim
  | _ => intro _ _; rfl
theorem run_eq (hs : ∀ l s, plain (step l s)) (n : Nat) : ∀ {t : Step L R} {w : Unit}, plain t → run (calls step entry) step n t w = run host step n t w := by
  induction n with
  | zero => intro t w _; rfl
  | succ n ih =>
    intro t w h
    simp only [run, eval_eq t h]
    split
    · rfl
    · exact ih (hs _ _)
theorem is (hs : ∀ l s, plain (step l s)) (he : ∀ c m, plain (entry c m)) (ns : ∀ l s, Leads host (fun _ _ _ => True) NoExit (step l s) ())
    (ne : ∀ c m, Leads host (fun _ _ _ => True) NoExit (entry c m) ()) : Is (calls step entry) Spec.now step entry := by
  intro w c m f ⟨n, r⟩
  rw [run_eq hs n (he c m)] at r
  have g : ∃ f, Runs host step (entry c m) () f := ⟨f, n, r⟩
  have q := Runs.unique g.choose_spec ⟨n, r⟩
  have x : NoExit f := Runs.inv (I := fun _ _ _ => True) (Q := NoExit) ⟨n, r⟩ (fun _ l s _ => ns l s) (ne c m)
  simp only [Step.eval, calls, if_pos, dif_pos g, q]
  cases f with
  | exit w l s => exact absurd rfl (x.1 w l s)
  | more => exact absurd rfl x.2
  | _ => rfl
end
macro "plains" : tactic => `(tactic| repeat' with_reducible first
  | exact plain_goto | exact plain_ret | exact plain_throw | exact plain_trap | refine plain_ite ?_ ?_ | refine plain_host (fun _ _ => ?_) (fun _ _ _ => ?_))
theorem slow : Is (calls Clock.Old.step Clock.Old.entry) Spec.now Clock.Old.step Clock.Old.entry :=
  is (fun l _ => by cases l <;> exact plain_trap) (fun _ _ => by unfold Clock.Old.entry; dsimp only; plains) (fun l _ => by cases l <;> stays) (fun _ _ => by stays)
theorem fast : Is (calls Clock.New.step Clock.New.entry) Spec.now Clock.New.step Clock.New.entry :=
  is (fun l _ => by cases l <;> (dsimp only [Clock.New.step]; first | (unfold Clock.New.entry_1; dsimp only; plains) | (unfold Clock.New.now_end; dsimp only; plains) | (unfold Clock.New.now_return; dsimp only; plains)))
    (fun _ _ => by unfold Clock.New.entry; dsimp only [pick]; plains) (fun l _ => by cases l <;> stays) (fun _ _ => by unfold Clock.New.entry; dsimp only [pick]; stays)

-- places of the objects, 64 KiB apart, and what the draw finds there
def keys : List (U64 × U64) := [(0x4f0ac00#64, 0x10070000#64), (0x10070208#64, 0x10060000#64), (0x100701d8#64, 0x10050000#64), (0x100606d8#64, 3#64),
  (0x10060818#64, 3#64), (0x10000498#64, 0x10020000#64), (0x10010028#64, 0x10030000#64), (0x10030498#64, 0x10040000#64), (0x512f868#64, 0#64), (0x512f7b8#64, 0#64), (0x1001000c#64, 1#64)]
def Good (m : Mem) : Prop := m.pages = 0x10000#64 ∧ ∀ q ∈ keys, ld64 m q.1 = q.2
def memory : Mem :=
  ⟨fun p => ((keys.find? fun q => decide ((p - q.1).toNat < 8)).map fun q => q.2.extractLsb' (8 * (p - q.1).toNat) 8).getD 0#8, 0x10000#64⟩
theorem good : Good memory := ⟨rfl, by decide⟩
theorem stays {m m' : Mem} (h : Good m) (p : m.pages = m'.pages) (e : ∀ q ∈ keys, ld64 m q.1 = ld64 m' q.1) : Good m' :=
  ⟨p ▸ h.1, fun q hq => (e q hq).symm.trans (h.2 q hq)⟩
theorem far {m : Mem} (h : Good m) (a v : U64) (c : ∀ q ∈ keys, 8 ≤ (q.1 - a).toNat ∧ (q.1 - a).toNat + 8 ≤ 2 ^ 64) : Good (st64 m a v) :=
  stays h rfl fun q hq => (ld64_far (c q hq)).symm
theorem at_low {a : U64} (h : a.toNat < 2 ^ 32 := by decide) : at' a = a := by
  unfold at'; split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
theorem low (m : Mem) (a : U64) : ld8 m a = (ld64 m a).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := ld64_bit m a 0 i (by decide) hi
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
  rw [BitVec.getLsbD_setWidth, this]; simp [hi, ld8]
theorem low32 (m : Mem) (a : U64) : ld32 m a = (ld64 m a).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ld32, ld64, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  repeat' split
  all_goals first | rfl | omega
theorem same (c : Ctx) : Spec.Kept c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable {m : Mem} (h : Good m)
include h
theorem at_global : ld64 m 0x4f0ac00#64 = 0x10070000#64 := h.2 (0x4f0ac00#64, 0x10070000#64) (by decide)
theorem settings : Spec.settings m = 0x10060000#64 := by
  unfold Spec.settings Spec.global
  rw [at_low (a := 0x4f0ac00#64), at_global h, at_low (a := 0x10070000#64)]; exact h.2 (0x10070208#64, 0x10060000#64) (by decide)
theorem statistics : Spec.statistics m = 0x10050000#64 := by
  unfold Spec.statistics Spec.global
  rw [at_low (a := 0x4f0ac00#64), at_global h, at_low (a := 0x10070000#64)]; exact h.2 (0x100701d8#64, 0x10050000#64) (by decide)
theorem isIn (a : U64) (k n : Nat) (l : a.toNat < 2 ^ 32 ∧ a.toNat + k + n ≤ 2 ^ 32) : inside m a k n = true := by
  rw [inside, at_low l.1, h.1, decide_eq_true_eq]; exact l.2
theorem ready : Spec.there m = true ∧ Spec.never m = true ∧ Spec.statistics m = 0x10050000#64 := by
  refine ⟨?_, ?_, statistics h⟩
  · unfold Spec.there
    rw [settings h, statistics h, Spec.global, at_low (a := 0x4f0ac00#64), at_global h, isIn h _ _ _ (by decide), isIn h _ _ _ (by decide),
      isIn h _ _ _ (by decide), isIn h _ _ _ (by decide)]; rfl
  · unfold Spec.never
    rw [settings h, at_low (a := 0x10060000#64), low, low, show ld64 m (0x10060000#64 + 0x6d8) = 3#64 from h.2 (0x100606d8#64, 3#64) (by decide),
      show ld64 m (0x10060000#64 + 0x818) = 3#64 from h.2 (0x10060818#64, 3#64) (by decide)]; rfl
end
theorem clears : ∀ q ∈ keys, Spec.Clear 0x20000000#64 (0x10050000#64 + 0x98) q.1 8 := by simp only [Spec.Clear, Spec.Apart]; decide

theorem game : Spec.Game (calls Clock.Old.step Clock.Old.entry) (fun _ _ _ _ => true) (fun _ => Good) (fun _ => True) (fun _ => True) 0x10000000#64 0#64 0#64 0x10010000#64 0#64 0#64 0x10020000#64 0x10030000#64
    0x10050000#64 0x20000000#64 := by
  have e0 : at' 0x20000000#64 = 0x20000000#64 := at_low
  have e1 : at' 0x10050000#64 = 0x10050000#64 := at_low
  have e2 : at' 0x10000000#64 = 0x10000000#64 := at_low
  have e3 : at' 0x10010000#64 = 0x10010000#64 := at_low
  have e4 : at' 0x10020000#64 = 0x10020000#64 := at_low
  have e5 : at' 0x10030000#64 = 0x10030000#64 := at_low
  have e6 : at' 0x512f000#64 = 0x512f000#64 := at_low
  have e7 : at' 0x10040000#64 = 0x10040000#64 := at_low
  have other {a : U64} (w c m) (h : a ≠ Spec.now) : calls Clock.Old.step Clock.Old.entry w (.guest a) c m = .trap := by
    unfold calls; rw [if_neg (fun e => h (Callee.guest.inj e))]; rfl
  have p1 {m : Mem} (h : Good m) : ld64 m (at' 0x512f000#64 + 0x868) = 0#64 := by rw [e6]; exact h.2 (0x512f868#64, 0#64) (by decide)
  have p2 {m : Mem} (h : Good m) : ld64 m (at' 0x512f000#64 + 0x7b8) = 0#64 := by rw [e6]; exact h.2 (0x512f7b8#64, 0#64) (by decide)
  have asks {w a n c m} (h : Good m) (q : Spec.Asks (σ := Unit) (fun _ => True) (fun _ => True) 0x10000000#64 0#64 0#64 0x10010000#64 0#64 0#64 0x10020000#64 w a n c m) : a ≠ Spec.now := by
    cases q
    case buffer => rw [p1 h]; decide
    case elements => rw [p2 h]; decide
    all_goals decide
  constructor
  case time => intro w c m _ _; exact ⟨c, m, 0, by unfold calls; rw [if_neg nofun]; rfl, same c, Same.refl⟩
  case add => intro w c m d _; exact ⟨c, m, 0, by unfold calls; rw [if_neg nofun]; rfl, same c, Same.refl⟩
  case adds => exact fun _ _ _ _ => rfl
  case blind => intro w a n c c' m m' q q' _ _ _ _ _ h h'; rw [other w c m (asks h q), other w c' m' (asks h' q')]; exact .trap
  case asks => exact fun _ a n c m h q => ⟨asks h q, rfl⟩
  case noreturn => intro w c m w' c' m' v _ _ _; rw [other w c m (by decide)]; exact nofun
  case never => exact fun _ m h => ready h
  case state => intro _ m h; rw [e2]; exact h.2 (0x10000498#64, 0x10020000#64) (by decide)
  case owner => intro _ m h; rw [e3]; exact h.2 (0x10010028#64, 0x10030000#64) (by decide)
  case near => intro _ m m' h n; rw [e0, e1] at n; exact stays h n.1 fun q hq => (DrawProof.near_ld64 n (clears q hq)).symm
  case kind => intro _ m h; rw [e3, low32]; exact congrArg (BitVec.setWidth 32) (h.2 (0x1001000c#64, 1#64) (by decide))
  case held => exact fun _ _ _ _ => trivial
  case fixes => exact fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  case bound => intro _ m h _; rw [e4]; exact far h _ _ (by decide)
  case unbound =>
    intro _ m h _
    rw [e5, show ld64 m (0x10030000#64 + 0x498) = 0x10040000#64 from h.2 (0x10030498#64, 0x10040000#64) (by decide), e7]; exact far h _ _ (by decide)
  case counted => intro _ m h; rw [e2]; exact far h _ _ (by decide)
  case room => rw [e0]; decide
  case stack => intro _ m h; rw [e0, h.1]; decide
  case clear => rw [e0, e1, e2, e3, e4, e5, e6]; simp only [Spec.Clear, Spec.Apart]; decide
  case field => rw [e0, e1]; simp only [Spec.Apart]; decide
  case frame => rw [e0, e1]; simp only [Spec.Apart]; decide
  all_goals decide

theorem worlds : Spec.Worlds (fun _ _ _ _ => true) (calls Clock.Old.step Clock.Old.entry) (calls Clock.New.step Clock.New.entry) :=
  ⟨slow, fast, fun _ _ _ => rfl, fun w f c m _ h => by unfold calls; rw [if_neg h, if_neg h]⟩
end Met

theorem Proof.same : Spec.same :=
  ⟨ClockProof.others, ClockProof.skips, DrawProof.shown, DrawProof.hidden, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Met.worlds, Met.game, Met.good⟩,
    FrameProof.frames, LargestProof.largest, OverlayProof.waits, ClockProof.seconds⟩

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
