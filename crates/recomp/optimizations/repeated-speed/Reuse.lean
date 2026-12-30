import Speed

open Rt Groups F24278b0.Checked
noncomputable section
namespace CraftingSpeed

structure Inputs where
  modifier : U64
  base : U64
  scale : U64

def proto (c : Ctx) (m : Mem) := ld64 m (at' c.x0 + 72)
def slot (c : Ctx) (m : Mem) :=
  let q := ((ld8 m (at' c.x0 + 145)).setWidth 32).setWidth 64
  ld64 m (at' (proto c m) + 5136) + (q <<< 3)

def inputs (c : Ctx) (m : Mem) : Inputs :=
  ⟨f64_s (((ld32 m (at' c.x0 + 540)).setWidth 64).setWidth 32),
   ld64 m (at' (proto c m) + 1816), ld64 m (at' (slot c m))⟩

def valid (c : Ctx) (m : Mem) : Prop :=
  inside m c.x0 540 4 ∧ inside m c.x0 72 8 ∧ inside m c.x0 145 1 ∧
  inside m (proto c m) 5136 8 ∧ inside m (proto c m) 1816 8 ∧ inside m (slot c m) 0 8

def values (k : Inputs) : U64 × U64 :=
  let m := fdiv64 k.modifier 0x40c3880000000000
  let b := times64 k.base k.scale
  let s := times64 b (plus64 m 0x3ff0000000000000)
  if feq64 s s then (s, b) else
    let b := fmul64 k.base k.scale
    (fmul64 b (fadd64 m 0x3ff0000000000000), b)

def restore (c : Ctx) (k : Inputs) (saved : U64 × U64) : Ctx :=
  { c with v0 := of64 saved.1 0, v1 := of64 0x3ff0000000000000 0,
           v2 := of64 saved.2 0, v3 := of64 k.scale 0 }

theorem captured (c : Ctx) (m : Mem) (h : valid c m) :
    ∃ t, walk (plan at') 1 (start at' c) m =
      some ⟨t, (restore c (inputs c m) (values (inputs c m)), 0), m⟩ ∧ replay t m = some m := by
  simp only [valid, slot, proto, inside, decide_eq_true_eq] at h
  obtain ⟨a,b,d,e,f,g⟩ := h
  simp only [walk, start, Block.record, Width.load, Record.prepend, a, b, d,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  erw [e, f, g]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some, Record.prepend, Option.bind_some]
  refine ⟨_, rfl, ?_⟩
  simp only [replay, Width.load, a, b, d, ↓reduceIte]
  erw [ite_eq_left (of_decide_eq_true e), ite_eq_left (of_decide_eq_true f), ite_eq_left (of_decide_eq_true g)]
  repeat' first | exact rfl | apply Eq.trans (ite_eq_left (Eq.refl _))

theorem repeat_result {σ : Type} (world : World σ) (w : σ) (c : Ctx) (m : Mem) (h : valid c m)
    (old : Inputs) (hit : old = inputs c m) :
    serial world w [(update, c)] m [(restore c (inputs c m) (values old), 0)] m := by
  obtain ⟨t, logged, play⟩ := captured c m h
  subst old
  have log : record 1 (plans [(update, c)]) m =
      some ⟨t, [(restore c (inputs c m) (values (inputs c m)), 0)], m⟩ := by
    change record 1 [(plan at', c)] m = _
    have entry : (plan at').start c = start at' c := rfl
    simp only [record, entry, logged, Option.bind_some, List.append_nil]
  exact skip world w log play

theorem two_machines {σ : Type} (world : World σ) (w : σ) (c d : Ctx) (m : Mem)
    (hc : valid c m) (hd : valid d m) (hit : inputs c m = inputs d m) :
    let saved := values (inputs c m)
    serial world w (batch c d) m [(restore c (inputs c m) saved, 0), (restore d (inputs d m) saved, 0)] m := by
  obtain ⟨mid, first, last⟩ := repeat_result world w c m hc _ rfl
  change mid = m at last
  subst mid
  exact ⟨m, first, repeat_result world w d m hd _ hit⟩

#print axioms two_machines
end CraftingSpeed
