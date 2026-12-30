prelude
import Run
import Route
import Gate
open Rt
noncomputable section
namespace Route

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def frame (c : Ctx) : U64 := at' (c.sp + 0xffffffffffffffa0#64)
def save (c : Ctx) (m : Mem) := put m (frame c) 16 (of64 c.x29 c.x30)

def empty (c : Ctx) (m : Mem) : Prop :=
  ld32 m (at' c.x0) = 0 ∧ ∀ {σ : Type} (call : World σ) (w : σ),
  run call Gate.Old.step 3 (Gate.Old.entry c m) w =
    some (.ret w { c with x0 := 0, x8 := 0 } (save c m) 0)

inductive Align : Step L R → Step L R → Prop where
  | trap : Align .trap .trap
  | gate {c m m' p k} (same : Gate.Old.entry c m = Gate.New.entry c m') :
    Align (.call (.guest 0x29499b0) c m p k) (.call (.guest 0x29499b0) c m' p k)
  | scan {l s a} (rest : Align a (New.step l s)) : Align a (.goto l s)
  | skip {c m p k s b} (zero : empty c m)
      (go : k { c with x0 := 0, x8 := 0 } (save c m) 0 = .goto .L60 s)
      (rest : Align (Old.L60 s) b) : Align (.call (.guest 0x29499b0) c m p k) b

theorem same_gate : Gate.Old.entry = Gate.New.entry ∧ Gate.Old.step = Gate.New.step := ⟨rfl, rfl⟩

theorem gate_empty {c : Ctx} {m : Mem}
    (hs : inside m (c.sp + 0xffffffffffffffa0#64) 0 16 = true)
    (hg : inside m c.x0 0 4 = true)
    (apart : Apart (at' c.x0) 4 (frame c) 16)
    (zero : ld32 m (at' c.x0) = 0#32) : empty c m := by
  refine ⟨zero, ?_⟩
  intro σ call w
  have hg' : inside (save c m) c.x0 0 4 = true := hg
  have hs' : inside (save c m) (c.sp + 0xffffffffffffffa0#64) 0 16 = true := hs
  unfold save frame at hg' hs' ⊢
  unfold frame at apart
  have sp : c.sp + 0xffffffffffffffa0#64 + 0x60#64 = c.sp := by bv_omega
  simp only [Gate.Old.entry, st128, hs, hg', hs', ld32_far apart, zero, run, Step.eval,
    Gate.Old.step, Gate.Old.La0, Gate.Old.La4, ld128_put, lane_of64_0, lane_of64_1, sp,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, show (((0#32).setWidth 64).setWidth 32 != 0#32) = false from rfl]
  rfl

theorem save_same (c d : Ctx) (m : Mem) (hf : frame c = frame d) :
    save c (save d m) = save c m := by
  unfold save
  rw [hf]
  unfold put
  congr 1
  funext x
  by_cases h : (x - frame d).toNat < 16 <;> simp only [h, ite_true, ite_false]

theorem gate_saved (c d : Ctx) (m : Mem) (hf : frame c = frame d) :
    Gate.New.entry c (save d m) = Gate.New.entry c m := by
  have h : inside (save d m) (c.sp + 0xffffffffffffffa0#64) 0 16 =
      inside m (c.sp + 0xffffffffffffffa0#64) 0 16 := rfl
  have e := save_same c d m hf
  unfold Gate.New.entry
  dsimp only
  rw [h]
  unfold save frame at e
  simp only [st128, save, frame, e]
  rfl

theorem ordinary (s : St R) : Align (New.L60_1 s) (New.L60_1 s) := by
  unfold New.L60_1
  dsimp only
  split
  · exact .trap
  · exact .gate rfl

theorem original (s : St R) (h : inside s.m (s.r.x8 + s.r.x22) 0 8 = true) :
    Old.L60 s = New.L60_1 ⟨s.c, s.m, {s.r with x23 := ld64 s.m (at' (s.r.x8 + s.r.x22))}⟩ := by
  unfold Old.L60
  dsimp only
  rw [h]
  rfl

end Route
