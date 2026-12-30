/- Surface::update: the old and the new loop over the 32 rows of a chunk end alike, from every state: the same way out, registers in Ctx,
memory and locals. The definitions are read from the C of the build. -/
prelude
import Expected
import Accessed
import Spec
import Lanes
import Near
import Twin
import Absorption
noncomputable section
open Rt
namespace Absorption

variable {σ : Type} {call : World σ}

/-! The old loop -/

-- what each pass writes before it reads it
def clean (r : R) : R := { r with
  fa_ := 0, fb_ := 0, nzcv := 0, v0 := 0, v1 := 0, v2 := 0, v3 := 0, v4 := 0, v5 := 0, v6 := 0, v7 := 0, v16 := 0, v17 := 0, v18 := 0, v19 := 0,
  v20 := 0, v21 := 0, v22 := 0, v23 := 0, x13 := 0, x14 := 0, x15 := 0, x16 := 0, x17 := 0, x18 := 0 }
theorem forget (c : Ctx) (m : Mem) (r : R) : Old.L2e84 ⟨c, m, r⟩ = Old.L2e84 ⟨c, m, clean r⟩ := rfl

def Shape (s : St R) : Step L R → Prop
  | .goto l t => l = .L2e84 ∧ s.r.x12 ≠ 1 ∧ t.r.x12 = s.r.x12 - 1
  | .exit _ _ | .trap => True
  | _ => False

theorem guard {P : Step L R → Prop} {b : Bool} {k : Step L R} (t : P .trap) (h : P k) : P (if b = true then .trap else k) := by
  cases b <;> assumption

theorem dec (x : U64) : (add64 x 0xfffffffffffffffe#64 1#32).1 = x - 1 := by
  simp only [add64, addc]; bv_omega

theorem shape (s : St R) : Shape s (Old.L2e84 s) := by
  unfold Old.L2e84
  dsimp only
  repeat refine guard trivial ?_
  split
  · rename_i h
    exact ⟨rfl, by simpa using h, dec _⟩
  · exact guard trivial trivial

-- both loops are the same from here on, and they end
theorem tail (w : σ) (n : Nat) : ∀ s : St R, (s.r.x12 - 1).toNat = n →
    ∃ f, Runs call Old.step (Old.step .L2e84 s) w f ∧ Runs call New.step (New.step .L2e84 s) w f := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hn
    have g := shape s
    show ∃ f, Runs call Old.step (Old.L2e84 s) w f ∧ Runs call New.step (Old.L2e84 s) w f
    generalize Old.L2e84 s = t at g
    cases t with
    | goto l t =>
      obtain ⟨rfl, h1, h2⟩ := g
      obtain ⟨f, a, b⟩ := ih _ (by rw [h2]; bv_omega) t rfl
      exact ⟨f, a.goto, b.goto⟩
    | exit l t => exact ⟨_, Runs.now rfl, Runs.now rfl⟩
    | trap => exact ⟨_, Runs.now rfl, Runs.now rfl⟩
    | _ => exact g.elim

/-! A row of equal IDs -/

-- the 95 bytes that hold the row's IDs lie inside the memory, x11 being 39 bytes into them
structure Row (m : Mem) (x11 : U64) : Prop where
  low : 39 ≤ x11.toNat
  size : x11.toNat + 56 ≤ m.pages.toNat * 65536
  last : x11.toNat + 56 ≤ 2 ^ 64
  narrow : wide = false → x11.toNat + 56 ≤ 2 ^ 32

def Equal (m : Mem) (x11 : U64) (id : U16) : Prop := ∀ k : U64, (k + 39).toNat ≤ 93 ∧ (k + 39).toNat % 3 = 0 → ld16 m (x11 + k) = id

-- the reads behind the ID, and the converted coefficient
def proto (m : Mem) (r : R) (id : U16) : U64 := ld64 m (at' (r.x9 + id.setWidth 64 <<< 3))
def table (m : Mem) (r : R) (id : U16) : U64 := ld64 m (at' (proto m r id) + 0x1c68)
def once (m : Mem) (r : R) (id : U16) : U64 := trunc_s_i64_f64 (times64 (ld64 m (at' (table m r id + r.x10))) 0x41f0000000000000#64)

-- the conversion does not see which NaN the product is
theorem trunc_mul (a b : U64) : trunc_s_i64_f64 (fmul64 a b) = trunc_s_i64_f64 (times64 a b) := by
  rcases mul_cases (a := a) (b := b) with e | ⟨h, g⟩
  · rw [e]
  · unfold nan64 at h g; simp only [trunc_s_i64_f64, Fmt.toInt, h, g, ite_true]

-- the constant as the C spreads it
theorem spread : plus64 0#64 0x41f0000000000000#64 = 0x41f0000000000000#64 := by decide +kernel
theorem zero_0 : lane 64 0#128 0 = 0#64 := by decide
theorem zero_1 : lane 64 0#128 1 = 0#64 := by decide

theorem widen_id (id : U16) : (id.setWidth 32).setWidth 64 = id.setWidth 64 := by simp

section
variable {c : Ctx} {m : Mem} {r : R} {id : U16} (h : Row m r.x11) (e : Equal m r.x11 id)
include h

theorem at_0 : at' r.x11 = r.x11 := at_id fun n => by have := h.narrow n; omega
theorem at_neg (k : U64) (hk : 2 ^ 64 - 39 ≤ k.toNat) : at' (r.x11 + k) = r.x11 + k := at_id fun n => by
  have := h.narrow n; have := h.low; have := h.last; bv_omega
theorem in_pos (k : Nat) (hk : k ≤ 54) : inside m r.x11 k 2 = true := by
  rw [inside, at_0 h, decide_eq_true_eq]; have := h.size; omega
theorem in_neg (k : U64) (hk : 2 ^ 64 - 39 ≤ k.toNat) : inside m (r.x11 + k) 0 2 = true := by
  rw [inside, at_neg h k hk, decide_eq_true_eq]; have := h.size; have := h.low; have := h.last
  have : (r.x11 + k).toNat ≤ r.x11.toNat := by bv_omega
  omega

include e
set_option maxHeartbeats 4000000 in
theorem row_trap (b : (inside m (r.x9 + id.setWidth 64 <<< 3) 0 8 && inside m (proto m r id) 7272 8 && inside m (table m r id + r.x10) 0 8) = false) :
    Old.L2e84 ⟨c, m, r⟩ = .trap := by
  have e0 : ld16 m r.x11 = id := by have := e 0 (by decide); rwa [show r.x11 + 0 = r.x11 by simp] at this
  unfold Equal at e
  unfold Old.L2e84
  unfold proto table proto at b
  cases b1 : inside m (r.x9 + id.setWidth 64 <<< 3) 0 8 <;> simp only [b1, Bool.true_and, Bool.false_and] at b
  · simp (config := { decide := true }) only [at_0 h, at_neg h, in_pos h, in_neg h, e, e0, widen_id, b1, Bool.not_true, Bool.not_false, ite_true, ite_false]
  · cases b2 : inside m (ld64 m (at' (r.x9 + id.setWidth 64 <<< 3))) 7272 8 <;> simp only [b2, Bool.true_and, Bool.false_and] at b
    · simp (config := { decide := true }) only [at_0 h, at_neg h, in_pos h, in_neg h, e, e0, widen_id, b1, b2, Bool.not_true, Bool.not_false, ite_true, ite_false]
    · simp (config := { decide := true }) only [at_0 h, at_neg h, in_pos h, in_neg h, e, e0, widen_id, b1, b2, b, Bool.not_true, Bool.not_false, ite_true, ite_false]

set_option maxHeartbeats 4000000 in
theorem row (n : r.x12 ≠ 1) (b1 : inside m (r.x9 + id.setWidth 64 <<< 3) 0 8 = true) (b2 : inside m (proto m r id) 7272 8 = true)
    (b3 : inside m (table m r id + r.x10) 0 8 = true) :
    ∃ r', Old.L2e84 ⟨c, m, r⟩ = .goto .L2e84 ⟨c, m, r'⟩ ∧ clean r' = clean { r with x8 := r.x8 + once m r id <<< 5, x11 := r.x11 + 0x60#64, x12 := r.x12 - 1#64 } := by
  have e0 : ld16 m r.x11 = id := by have := e 0 (by decide); rwa [show r.x11 + 0 = r.x11 by simp] at this
  unfold Equal at e
  have hc : csub64 r.x12 1#64 1 = true := by simpa using n
  unfold proto at b2; unfold table proto at b3
  have eq : ∃ r', Old.L2e84 ⟨c, m, r⟩ = .goto .L2e84 ⟨c, m, r'⟩ ∧ r'.x8 = r.x8 + once m r id <<< 5 ∧ r'.x11 = r.x11 + 0x60#64 ∧ r'.x12 = r.x12 - 1#64 ∧
      clean { r' with x8 := 0, x11 := 0, x12 := 0 } = clean { r with x8 := 0, x11 := 0, x12 := 0 } := by
    unfold Old.L2e84
    simp (config := { decide := true }) only [at_0 h, at_neg h, in_pos h, in_neg h, e, e0, widen_id, b1, b2, b3, hc, Bool.not_true, ite_true, ite_false,
      lane_of64_0, lane_of64_1, lane_map2_0, lane_map2_1, lane_splat_0, lane_splat_1, lane_setLane_0, lane_setLane_1, trunc_mul, zero_0, zero_1, spread]
    refine ⟨_, rfl, ?_, rfl, dec _, rfl⟩
    show _ = r.x8 + trunc_s_i64_f64 (times64 (ld64 m (at' (ld64 m (at' (ld64 m (at' (r.x9 + id.setWidth 64 <<< 3))) + 0x1c68) + r.x10))) 0x41f0000000000000#64) <<< 5
    generalize trunc_s_i64_f64 _ = t
    generalize r.x8 = x
    bv_omega
  obtain ⟨r', h1, h2, h3, h4, h5⟩ := eq
  refine ⟨r', h1, ?_⟩
  have := congrArg (fun q : R => { q with x8 := r'.x8, x11 := r'.x11, x12 := r'.x12 }) h5
  rw [h2, h3, h4] at this
  calc clean r' = { clean { r' with x8 := 0, x11 := 0, x12 := 0 } with x8 := r'.x8, x11 := r'.x11, x12 := r'.x12 } := rfl
    _ = _ := by rw [h2, h3, h4]; exact this
end

/-! The scan -/

-- the two ID bytes of eight records, against one ID
def differ (m : Mem) (a : U64) (id : U16) : V128 :=
  shuffle 8 128 (ld128 m a) (ld128 m (a + 0x7)) [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 24, 25, 27, 28, 30, 31] ^^^ splat 128 id

theorem differ_zero {m : Mem} {a : U64} {id : U16} (h : differ m a id = 0) (j : Nat) (hj : j < 8) : ld16 m (a + BitVec.ofNat 64 (3 * j)) = id := by
  have e := congrArg (fun v => lane 16 v j) (BitVec.xor_eq_zero_iff.mp h)
  rw [lane_splat id j (by omega), lane16 _ _ hj] at e
  rw [← e]
  have b (i : Nat) (hi : i < 16) := lane8_ld128 m a i hi
  have b' (i : Nat) (hi : i < 16) := lane8_ld128 m (a + 0x7) i hi
  unfold shuffle ofList
  rw [lane_lanes _ _ (by omega), lane_lanes _ _ (by omega)]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [List.map, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceLT, Nat.reduceSub, ite_true, ite_false]
    first
      | rw [b _ (by decide), b _ (by decide)]
      | rw [b' _ (by decide), b' _ (by decide)]
    unfold ld16
    congr 2 <;> bv_omega

def all (m : Mem) (a : U64) (id : U16) : V128 :=
  0#128 ||| differ m a id ||| differ m (a + 0x18#64) id ||| differ m (a + 0x30#64) id ||| differ m (a + 0x48#64) id

theorem all_zero {m : Mem} {x : U64} {id : U16} (h : all m (x - 0x27#64) id = 0) : Equal m x id := by
  have h : _ = 0#128 := h
  unfold all at h
  simp only [BitVec.or_eq_zero_iff] at h
  obtain ⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, h3⟩ := h
  intro k hk
  have at_ (g : Nat) (hg : g < 4) (hd : differ m (x - 0x27#64 + BitVec.ofNat 64 (24 * g)) id = 0) (he : (k + 39).toNat / 24 = g) : ld16 m (x + k) = id := by
    have := differ_zero hd ((k + 39).toNat % 24 / 3) (by omega)
    rwa [show x - 0x27#64 + BitVec.ofNat 64 (24 * g) + BitVec.ofNat 64 (3 * ((k + 39).toNat % 24 / 3)) = x + k by
      apply BitVec.eq_of_toNat_eq
      have : 24 * g + 3 * ((k + 39).toNat % 24 / 3) = (k + 39).toNat := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega] at this
  have : (k + 39).toNat / 24 < 4 := by omega
  match hg : (k + 39).toNat / 24, this with
  | 0, _ => exact at_ 0 (by decide) (by simpa using h0) hg
  | 1, _ => exact at_ 1 (by decide) h1 hg
  | 2, _ => exact at_ 2 (by decide) h2 hg
  | 3, _ => exact at_ 3 (by decide) h3 hg

section
variable {c : Ctx} {m : Mem} {r : R} {id : U16}

theorem scan_at (h : Row m r.x11) (k : U64) (hk : k.toNat ≤ 72) : at' (r.x11 - 0x27#64 + k) = r.x11 - 0x27#64 + k ∧
    inside m (r.x11 - 0x27#64 + k) 0 16 = true ∧ inside m (r.x11 - 0x27#64 + k) 7 16 = true := by
  have a := h.low; have b := h.size; have t := h.last
  have e : (r.x11 - 0x27#64 + k).toNat = r.x11.toNat - 39 + k.toNat := by bv_omega
  have i : at' (r.x11 - 0x27#64 + k) = r.x11 - 0x27#64 + k := at_id fun n => by have := h.narrow n; omega
  refine ⟨i, ?_, ?_⟩ <;> rw [inside, i, e, decide_eq_true_eq] <;> omega

def seen (r : R) (id : U16) (g : U32) (k : V128) : R := { r with first := r.x11 - 0x27#64, id := id, group := g, mask := k }

theorem scan_one (h : Row m r.x11) (id : U16) (g : U32) (o : U64) (k : V128) (hg : BitVec.ult g 4#32 = true) (ho : (g * 0x18#32).setWidth 64 = o) (hk : o.toNat ≤ 72) :
    New.L2e6c_3_1 ⟨c, m, seen r id g k⟩ = .goto .L2e6c_3_1 ⟨c, m, seen r id (g + 1#32) (k ||| differ m (r.x11 - 0x27#64 + o) id)⟩ := by
  obtain ⟨a, i, i'⟩ := scan_at h o hk
  unfold New.L2e6c_3_1 seen
  simp only [hg, ho, a, i, i', ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

-- one row: the way through the scan, up to its test
theorem scan (h : Row m r.x11) (hx : BitVec.ult 1#64 r.x12 = true) {w : σ} {f : Final σ L R}
    (go : Runs call New.step (New.L2e6c_3_1 ⟨c, m, seen r (ld16 m (r.x11 - 0x27#64)) 4#32 (all m (r.x11 - 0x27#64) (ld16 m (r.x11 - 0x27#64)))⟩) w f) :
    Runs call New.step (New.L2e6c_3 ⟨c, m, r⟩) w f := by
  obtain ⟨a, i, -⟩ := scan_at h 0 (by decide)
  rw [show r.x11 - 0x27#64 + 0 = r.x11 - 0x27#64 by simp] at a i
  have i2 : inside m (r.x11 - 0x27#64) 0 2 = true := by
    rw [inside, decide_eq_true_eq] at i ⊢; omega
  unfold New.L2e6c_3
  simp only [hx, a, i2, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  refine Runs.goto ?_
  show Runs call New.step (New.L2e6c_3_1 ⟨c, m, seen r (ld16 m (r.x11 - 0x27#64)) 0#32 (ofList 16 128 [0#16])⟩) w f
  rw [show ofList 16 128 [0#16] = 0#128 by decide]
  rw [scan_one h _ 0#32 0#64 _ (by decide) (by decide) (by decide)]; refine Runs.goto ?_
  show Runs call New.step (New.L2e6c_3_1 _) w f
  rw [scan_one h _ _ 0x18#64 _ (by decide) (by decide) (by decide)]; refine Runs.goto ?_
  show Runs call New.step (New.L2e6c_3_1 _) w f
  rw [scan_one h _ _ 0x30#64 _ (by decide) (by decide) (by decide)]; refine Runs.goto ?_
  show Runs call New.step (New.L2e6c_3_1 _) w f
  rw [scan_one h _ _ 0x48#64 _ (by decide) (by decide) (by decide)]; refine Runs.goto ?_
  rw [BitVec.add_zero]
  exact go

-- behind the test: the row is worked out from one conversion, or a read of it traps
theorem skip (o : r.out = r) : New.L2e6c_3_1 ⟨c, m, seen r id 4#32 0⟩ =
    if (inside m (r.x9 + id.setWidth 64 <<< 3) 0 8 && inside m (proto m r id) 7272 8 && inside m (table m r id + r.x10) 0 8) = true then
      .goto .L2e6c_3 ⟨c, m, { r with x8 := r.x8 + once m r id <<< 5, x11 := r.x11 + 0x60#64, x12 := r.x12 - 1#64 }⟩ else .trap := by
  have t1 : BitVec.ult 4#32 4#32 = false := by decide
  have t2 : ((0 : V128) != 0#128) = false := by decide
  have p {x : U64} : { r with x8 := x, x11 := r.x11 + 0x60#64, x12 := r.x12 - 1#64 } =
      { r.out with x8 := x, x11 := r.x11 + 0x60#64, x12 := r.x12 - 1#64 } := by rw [o]
  rw [p]
  unfold New.L2e6c_3_1 seen once table proto
  cases b1 : inside m (r.x9 + id.setWidth 64 <<< 3) 0 8 <;> simp only [t1, t2, b1, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
  cases b2 : inside m (ld64 m (at' (r.x9 + id.setWidth 64 <<< 3))) 7272 8 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
  cases b3 : inside m (ld64 m (at' (ld64 m (at' (r.x9 + id.setWidth 64 <<< 3))) + 0x1c68) + r.x10) 0 8 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  rfl
end

/-! Both together -/

-- `z` bytes of memory hold all rows but the last
structure In (z : Nat) (s : St R) : Prop where
  low : 1 < s.r.x12.toNat → 39 ≤ s.r.x11.toNat
  rows : 1 < s.r.x12.toNat → s.r.x11.toNat - 39 + 96 * (s.r.x12.toNat - 1) ≤ z + 1
  size : z ≤ s.m.pages.toNat * 65536
  last : z ≤ 2 ^ 64
  narrow : wide = false → z ≤ 2 ^ 32
  out : s.r.out = s.r

theorem scans (w : σ) (z n : Nat) : ∀ s : St R, s.r.x12.toNat = n → In z s →
    ∃ f, Runs call Old.step (Old.step .L2e84 s) w f ∧ Runs call New.step (New.step .L2e6c_3 s) w f := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hn i
    obtain ⟨c, m, r⟩ := s
    obtain ⟨f, old, new⟩ := tail (call := call) w _ ⟨c, m, r⟩ rfl
    have o : r.out = r := i.out
    by_cases hx : BitVec.ult 1#64 r.x12 = true
    · have hx' : 1 < r.x12.toNat := by simpa [BitVec.ult] using hx
      have hr : Row m r.x11 := by
        have a := i.low hx'; have b := i.rows hx'; have s := i.size; have t := i.last
        dsimp only at a b s hn
        exact ⟨a, by omega, by omega, fun n => by have := i.narrow n; omega⟩
      by_cases hz : all m (r.x11 - 0x27#64) (ld16 m (r.x11 - 0x27#64)) = 0
      · -- a row of equal IDs
        have e := all_zero hz
        have go {f : Final σ L R} := scan (call := call) (c := c) (w := w) (f := f) hr hx
        rw [hz] at go
        generalize ld16 m (r.x11 - 0x27#64) = id at e go
        have skip := skip (c := c) (m := m) (id := id) o
        cases b : (inside m (r.x9 + id.setWidth 64 <<< 3) 0 8 && inside m (proto m r id) 7272 8 && inside m (table m r id + r.x10) 0 8)
        · refine ⟨.trap, ?_, go ?_⟩
          · show Runs call Old.step (Old.L2e84 ⟨c, m, r⟩) w _
            rw [row_trap hr e b]; exact Runs.now rfl
          · rw [skip, b]; exact Runs.now rfl
        · simp only [Bool.and_eq_true] at b
          have n1 : r.x12 ≠ 1 := by intro h; rw [h] at hx'; exact absurd hx' (by decide)
          obtain ⟨r', h1, h2⟩ := row (c := c) hr e n1 b.1.1 b.1.2 b.2
          obtain ⟨f, old, new⟩ := ih (r.x12 - 1#64).toNat (by dsimp only at hn; bv_omega)
            ⟨c, m, { r with x8 := r.x8 + once m r id <<< 5, x11 := r.x11 + 0x60#64, x12 := r.x12 - 1#64 }⟩ rfl
            ⟨fun l => by have a := i.rows hx'; have b := i.low hx'; have t := i.last; dsimp only at a b t l ⊢; bv_omega,
             fun l => by
              have a := i.rows hx'; have b := i.low hx'; have t := i.last; dsimp only at a b t l ⊢
              have e1 : (r.x12 - 1#64).toNat = r.x12.toNat - 1 := by bv_omega
              have e2 : (r.x11 + 0x60#64).toNat ≤ r.x11.toNat + 96 := by bv_omega
              have e3 : (r.x11 + 0x60#64).toNat = r.x11.toNat + 96 := by bv_omega
              omega,
             i.size, i.last, i.narrow, by
              show R.out _ = _
              rw [← o]; rfl⟩
          refine ⟨f, ?_, go ?_⟩
          · show Runs call Old.step (Old.L2e84 ⟨c, m, r⟩) w _
            rw [h1]; refine Runs.goto ?_
            show Runs call Old.step (Old.L2e84 ⟨c, m, r'⟩) w _
            rw [forget, h2, ← forget]; exact old
          · rw [skip, ite_eq_left (by simp only [b.1.1, b.1.2, b.2, Bool.and_self])]; exact new.goto
      · -- the rest is the old loop's
        refine ⟨f, old, scan hr hx ?_⟩
        have : New.L2e6c_3_1 ⟨c, m, seen r (ld16 m (r.x11 - 0x27#64)) 4#32 (all m (r.x11 - 0x27#64) (ld16 m (r.x11 - 0x27#64)))⟩ = .goto .L2e6c_2 ⟨c, m, r⟩ := by
          have t1 : BitVec.ult 4#32 4#32 = false := by decide
          have t2 : (all m (r.x11 - 0x27#64) (ld16 m (r.x11 - 0x27#64)) != 0#128) = true := bne_iff_ne.mpr hz
          unfold New.L2e6c_3_1 seen
          simp only [t1, t2, Bool.false_eq_true, ite_true, ite_false]
          show Step.goto L.L2e6c_2 ⟨c, m, r.out⟩ = _
          rw [o]
        rw [this]
        exact (Runs.goto (step := New.step) (l := .L2e84) new).goto
    · refine ⟨f, old, ?_⟩
      show Runs call New.step (New.L2e6c_3 ⟨c, m, r⟩) w f
      unfold New.L2e6c_3
      simp only [hx, ite_false]
      exact (Runs.goto (step := New.step) (l := .L2e84) new).goto

/- From every label of the original and every state, the C without and with the rule comes to the same end: at the same label with the same
registers in Ctx, the same memory and the same locals, or both at a trap. `R.out` clears the locals that exist only inside the scan. -/
theorem same (w : σ) (l : L) (s : St R) (hl : l = .L2e6c ∨ l = .L2e84) :
    ∃ f, Runs call Old.step (Old.step l { s with r := s.r.out }) w f ∧ Runs call New.step (New.step l { s with r := s.r.out }) w f := by
  rcases hl with rfl | rfl
  rotate_left
  · exact tail w _ _ rfl
  obtain ⟨c, m, r⟩ := s
  show ∃ f, Runs call Old.step (Old.L2e6c ⟨c, m, r.out⟩) w f ∧ Runs call New.step (New.L2e6c ⟨c, m, r.out⟩) w f
  unfold Old.L2e6c New.L2e6c
  dsimp only
  cases inside m 0x4f13000#64 2752 8
  · exact ⟨.trap, Runs.now rfl, Runs.now rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    generalize hr : ({ r.out with x10 := _, x11 := _, x12 := _, x8 := _, x9 := _ } : R) = q
    split
    · obtain ⟨f, a, b⟩ := tail (call := call) w _ ⟨c, m, q⟩ rfl
      exact ⟨f, a.goto, b.goto⟩
    · rename_i g
      have hq : q.x11 = r.out.x20 + 0x37#64 ∧ q.x12 = 0x20#64 ∧ q.out = q := by subst hr; exact ⟨rfl, rfl, rfl⟩
      rw [← hq.1] at g
      have hs := size_le m
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at g
      have c1 : (0xb9e#64 : U64).toNat = 2974 := rfl
      have c2 : 40 ≤ q.x11.toNat ∧ (q.x11 + 0xb77#64).toNat = q.x11.toNat + 2935 := by have := g.1; bv_omega
      have c3 : (0x20#64 : U64).toNat = 32 := rfl
      have g2 := g.2
      rw [c2.2] at g2
      have c4 := (q.x11 + 0xb77#64).isLt
      obtain ⟨f, a, b⟩ := scans (call := call) w (q.x11.toNat + 2936) _ ⟨c, m, q⟩ rfl
        ⟨fun _ => by dsimp only; omega, fun _ => by dsimp only; rw [hq.2.1, c3]; omega, by dsimp only; omega, by omega, fun n => by have := hs.2.2 n; omega, hq.2.2⟩
      exact ⟨f, a.goto, b.goto⟩

-- The new path is taken: over a memory of zeros the scan passes its first row.
theorem used (c : Ctx) : ∃ s s' : St R, s.r.x12 = 32 ∧ s'.r.x12 = 31 ∧ ∀ (w : σ) f,
    Runs call New.step (New.step .L2e6c_3 s') w f → Runs call New.step (New.step .L2e6c_3 s) w f := by
  let m : Mem := ⟨fun _ => 0, 1#64⟩
  let r : R := { x11 := 100, x12 := 32 }
  have z (a : U64) : ld64 m a = 0 := by simp [ld64, m]
  have i (a : U64) (k n : Nat) (h : a.toNat + k + n ≤ 65536) : inside m a k n = true := by
    have p : m.pages.toNat = 1 := rfl
    rw [inside, at_id fun _ => by omega, decide_eq_true_eq]; omega
  have hr : Row m r.x11 := ⟨by decide, by decide, by decide, fun _ => by decide⟩
  have ha : all m (r.x11 - 0x27#64) (ld16 m (r.x11 - 0x27#64)) = 0 := by decide +kernel
  have h0 : ld16 m (r.x11 - 0x27#64) = 0 := by decide +kernel
  refine ⟨⟨c, m, r⟩, ⟨c, m, { r with x8 := r.x8 + once m r 0 <<< 5, x11 := r.x11 + 0x60#64, x12 := r.x12 - 1#64 }⟩,
    rfl, (by decide : (32 - 1#64 : U64) = 31), fun w f h => scan hr (by decide) ?_⟩
  rw [ha, h0, skip rfl]
  unfold table proto
  rw [z, z, i _ _ _ (by decide), i _ _ _ (by decide), i _ _ _ (by decide)]
  exact h.goto
end Absorption

theorem Proof.same : Spec.same := fun _ w l s h => Absorption.same w l s h

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
