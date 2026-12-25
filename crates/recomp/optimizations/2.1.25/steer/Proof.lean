/- Steering::calcSeparation: the loop that skips far units with an integer test ends as the original does, from every state: the same way out,
registers in Ctx, memory and locals, or neither ends. The definitions are read from the C of the build. -/
prelude
import Expected
import Accessed
import Spec
import Meet
import Reject
import Steer
noncomputable section
open Rt Rt.Fmt
namespace Steer
variable {σ : Type} {call : World σ}

/-! The original pass in three parts: the way to the unit, its reads, the test -/

def pre (k : St R → Step L R) (s : St R) : Step L R :=
  let c := s.c; let m := s.m; let r := s.r
  if csub64 r.x28 r.x21 0 then .exit .L3bc ⟨c, m, { r with fa_ := r.x28, fb_ := r.x21, nzcv := (add64 r.x28 (~~~r.x21) 1#32).2 }⟩
  else if !inside m r.x28 16 8 then .trap
  else if cfcmp64 (lane 64 r.v11 0) (lane 64 r.v12 0) 9 then
    .exit .L454 ⟨c, m, { r with fa_ := lane 64 r.v11 0, fb_ := lane 64 r.v12 0, nzcv := fcmp64 (lane 64 r.v11 0) (lane 64 r.v12 0), x24 := ld64 m (at' r.x28 + 0x10) }⟩
  else k ⟨c, m, { r with fa_ := lane 64 r.v11 0, fb_ := lane 64 r.v12 0, nzcv := fcmp64 (lane 64 r.v11 0) (lane 64 r.v12 0), x24 := ld64 m (at' r.x28 + 0x10) }⟩

def apart (m : Mem) (r : R) : V128 := map2 32 (· - ·) (of64 (ld64 m (at' r.x22)) 0#64) (of64 (ld64 m (at' r.x24 + 0x50)) 0#64)
def load (k : St R → Step L R) (s : St R) : Step L R :=
  if !inside s.m s.r.x22 0 8 then .trap else if !inside s.m s.r.x24 80 8 then .trap else if !inside s.m s.r.sp 96 16 then .trap
  else k ⟨s.c, s.m, { s.r with v0 := setLane (apart s.m s.r) 1 0#64, v1 := ld128 s.m (at' s.r.sp + 0x60) }⟩

def num (v0 v1 : V128) : V128 :=
  let v0 := map1 64 (· <<< 0) (convert 32 64 128 (·.signExtend 64) (shuffle 32 64 v0 v0 [0, 1]))
  let v0 := of64 (f64_s (lane 64 v0 0)) (f64_s (lane 64 v0 1))
  let v0 := map2 64 fmul64 v0 v1
  let v0 := map2 64 fmul64 v0 v0
  of64 (fadd64 (lane 64 v0 0) (lane 64 v0 1)) 0#64

-- the locals behind the comparison, and Ctx once the pass is written back
def tested (r : R) : R := { r with
  v0 := num r.v0 r.v1, fa_ := lane 64 (num r.v0 r.v1) 0, fb_ := lane 64 r.v12 0, nzcv := fcmp64 (lane 64 (num r.v0 r.v1) 0) (lane 64 r.v12 0) }
def post (s : St R) : Step L R :=
  if cfcmp64 (lane 64 (num s.r.v0 s.r.v1) 0) (lane 64 s.r.v12 0) 5 then .goto .L410 ⟨{ s.c with v0 := num s.r.v0 s.r.v1, v1 := s.r.v1 }, s.m, tested s.r⟩
  else .exit .L454 ⟨{ s.c with v0 := num s.r.v0 s.r.v1, v1 := s.r.v1 }, s.m, tested s.r⟩

theorem old_414 (s : St R) : Old.L414 s = pre (load post) s := rfl
theorem new_414 (s : St R) : New.L414 s = pre (fun t => .goto .steer_position t) s := rfl
theorem new_position (s : St R) : New.steer_position s = load (fun t => .goto .steer_norm t) s := rfl

/-! What no pass reads -/

def er (r : R) : R := { r with fa_ := 0, fb_ := 0, nzcv := 0 }
theorem old_er (c : Ctx) (m : Mem) (r : R) : Old.L414 ⟨c, m, r⟩ = Old.L414 ⟨c, m, er r⟩ := rfl
theorem new_er (c : Ctx) (m : Mem) (r : R) : New.steer_norm ⟨c, m, r⟩ = New.steer_norm ⟨c, m, er r⟩ := rfl
theorem old_same {c : Ctx} {m : Mem} {r r' : R} (h : er r = er r') : Old.L414 ⟨c, m, r⟩ = Old.L414 ⟨c, m, r'⟩ := by rw [old_er, h, ← old_er]

/-! The scan -/

def near (s : St R) : U64 := lane 64 s.r.v12 0
def Bounded (b : U64) : Prop := (fle64 (f64_s 0#32) b && fle64 b (f64_s 0x3fff#32)) = true
def Going (r : R) : Prop := cfcmp64 (lane 64 r.v11 0) (lane 64 r.v12 0) 9 = false
abbrev units : V128 := of64 unit unit

structure Scan (t : St R) : Prop where
  unit : t.r.unit_ = units
  bound : t.r.bound2_ = trunc_u_i32_f64 (fceil64 (times64 (lane 64 t.r.v12 0) scale))
  guard : Bounded (lane 64 t.r.v12 0)
  going : Going t.r
  resume : t.r.resume_ = 0

-- what the original holds where the scan stands
def held (r : R) : R := if r.pending_ != 0#32 then { r.out with v0 := num r.last_ units, v1 := units } else r.out
def back (t : St R) : Ctx := { t.c with v0 := (held t.r).v0, v1 := (held t.r).v1 }

inductive J : Step L R → Step L R → Prop
  | same (l : L) (s : St R) (h : l = .L410 ∨ l = .L414) (o : s.r.out = s.r) : J (Old.step l s) (New.step l s)
  | scan (t s : St R) (h : Scan t) (c : s.c = back t) (m : s.m = t.m) (r : er s.r = er (held t.r)) : J (Old.L410 s) (New.steer_norm_4 t)

abbrev M (call : World σ) (w : σ) := Meets call w Old.step New.step J

theorem both {w : σ} {t : Step L R} {f : Final σ L R} (h : t.eval call w = .inr f) : M call w t t := .inl ⟨f, Runs.now h, Runs.now h⟩

-- the state the scan starts in, and its condition as emitted
def begin_ (s : St R) : St R := ⟨s.c, s.m, { tested s.r with
  bound2_ := trunc_u_i32_f64 (fceil64 (times64 (lane 64 s.r.v12 0) scale)), lo_ := s.c.self + 0x130#64, pending_ := 0#32, resume_ := 0#32,
  span_ := (s.m.size <<< 16) - (s.c.self + 0x130#64), unit_ := units }⟩
theorem new_norm (s : St R) : New.steer_norm s =
    if !(flt64 (lane 64 (num s.r.v0 s.r.v1) 0) (lane 64 s.r.v12 0)) then
      if ((((!(fle64 (f64_s 0#32) (lane 64 s.r.v12 0) && fle64 (lane 64 s.r.v12 0) (f64_s 0x3fff#32))) || (BitVec.ult (s.m.size <<< 16) (s.c.self + 0x130#64 + 0x70#64))) ||
          (BitVec.ult ((s.m.size <<< 16) - (s.c.self + 0x130#64) - 0x18#64) (s.r.x28 - (s.c.self + 0x130#64)))) ||
          (BitVec.ult ((s.m.size <<< 16) - (s.c.self + 0x130#64) - 8#64) (s.r.x22 - (s.c.self + 0x130#64)))) ||
          (BitVec.ult ((s.m.size <<< 16) - (s.c.self + 0x130#64) - 0x70#64) (s.r.sp - (s.c.self + 0x130#64)))
      then .goto .steer_norm_1 ⟨s.c, s.m, { tested s.r with lo_ := 0 }⟩ else .goto .steer_norm_4 (begin_ s)
    else .goto .steer_norm_1 ⟨s.c, s.m, tested s.r⟩ := rfl
theorem new_norm_1 (s : St R) : New.steer_norm_1 ⟨s.c, s.m, tested s.r⟩ = post s := rfl

theorem at_norm (w : σ) (s : St R) (g : Going s.r) (o : s.r.out = s.r) : M call w (post s) (New.steer_norm s) := by
  have ot : (tested s.r).out = tested s.r := by
    show tested s.r.out = _
    rw [o]
  have plain : M call w (post s) (.goto .steer_norm_1 ⟨s.c, s.m, tested s.r⟩) := by
    refine Meets.second (.one _ _) ?_
    show M call w (post s) (New.steer_norm_1 _)
    rw [new_norm_1]
    unfold post
    split
    · exact .inr ⟨_, _, .same .L410 _ (.inl rfl) ot, .one _ _, .one _ _⟩
    · exact both rfl
  rw [new_norm]
  split
  · rename_i far
    split
    · have z : ({ tested s.r with lo_ := 0 } : R) = tested s.r := by
        calc ({ tested s.r with lo_ := 0 } : R) = { (tested s.r).out with lo_ := 0 } := by rw [ot]
          _ = (tested s.r).out := rfl
          _ = _ := ot
      rw [z]; exact plain
    · rename_i pass
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at pass
      have c5 : cfcmp64 (lane 64 (num s.r.v0 s.r.v1) 0) (lane 64 s.r.v12 0) 5 = true := far
      unfold post
      rw [ite_eq_left c5]
      refine .inr ⟨_, _, .scan (begin_ s) ⟨{ s.c with v0 := num s.r.v0 s.r.v1, v1 := s.r.v1 }, s.m, tested s.r⟩
        ⟨rfl, rfl, pass.1.1.1.1, g, rfl⟩ rfl rfl ?_, .one _ _, .one _ _⟩
      show er (tested s.r) = er (tested s.r).out
      rw [ot]
  · exact plain

theorem at_position (w : σ) (s : St R) (g : Going s.r) (o : s.r.out = s.r) : M call w (load post s) (New.steer_position s) := by
  rw [new_position]
  unfold load
  split
  · exact both rfl
  · split
    · exact both rfl
    · split
      · exact both rfl
      · refine Meets.second (.one _ _) (at_norm w _ g ?_)
        show ({ s.r.out with v0 := _, v1 := _ } : R) = _
        rw [o]

theorem at_same (w : σ) (l : L) (s : St R) (h : l = .L410 ∨ l = .L414) (o : s.r.out = s.r) : M call w (Old.step l s) (New.step l s) := by
  rcases h with rfl | rfl
  · show M call w (Old.L410 s) (Old.L410 s)
    unfold Old.L410
    dsimp only
    split
    · exact both rfl
    · refine .inr ⟨_, _, .same .L414 _ (.inr rfl) ?_, .one _ _, .one _ _⟩
      show ({ s.r.out with x28 := _ } : R) = _
      rw [o]
  · show M call w (Old.L414 s) (New.L414 s)
    rw [old_414, new_414]
    unfold pre
    dsimp only
    split
    · exact both rfl
    · split
      · exact both rfl
      · split
        · exact both rfl
        · rename_i g
          refine Meets.second (.one _ _) (at_position w _ (by simpa [Going] using g) ?_)
          show ({ s.r.out with fa_ := _, fb_ := _, nzcv := _, x24 := _ } : R) = _
          rw [o]

/-! Leaving the scan -/

theorem num_lanes (d v : V128) : num d v = of64 (fadd64 (fmul64 (fmul64 (f64_s (lane 32 d 0)) (lane 64 v 0)) (fmul64 (f64_s (lane 32 d 0)) (lane 64 v 0)))
    (fmul64 (fmul64 (f64_s (lane 32 d 1)) (lane 64 v 1)) (fmul64 (f64_s (lane 32 d 1)) (lane 64 v 1)))) 0#64 := by
  have l0 : lane 32 (shuffle 32 64 d d [0, 1] : BitVec 64) 0 = lane 32 d 0 := by unfold shuffle ofList; rw [lane_lanes _ 0 (by decide)]; rfl
  have l1 : lane 32 (shuffle 32 64 d d [0, 1] : BitVec 64) 1 = lane 32 d 1 := by unfold shuffle ofList; rw [lane_lanes _ 1 (by decide)]; rfl
  unfold num
  dsimp only
  rw [lane_map2_0, lane_map2_1, lane_map2_0, lane_map2_1, lane_of64_0, lane_of64_1, lane_map1 _ _ 0 (by decide), lane_map1 _ _ 1 (by decide),
    lane_convert _ _ 0 (by decide), lane_convert _ _ 1 (by decide), l0, l1]
  simp only [BitVec.shiftLeft_zero, of_int_wide]

theorem num_units (d : V128) : num d units = of64 (fadd64 (sqr (lane 32 d 0)) (sqr (lane 32 d 1))) 0#64 := by
  rw [num_lanes, lane_of64_0, lane_of64_1]; rfl

-- the last rejected unit, worked out behind the loop with plain operators
theorem flush (d : V128) : plus64 (lane 64 (map2 64 times64 (map2 64 times64 (convert 32 64 128 f64_s (shuffle 32 64 d d [0, 1] : BitVec 64)) units)
    (map2 64 times64 (convert 32 64 128 f64_s (shuffle 32 64 d d [0, 1] : BitVec 64)) units)) 0) (lane 64 (map2 64 times64 (map2 64 times64 (convert 32 64 128 f64_s
    (shuffle 32 64 d d [0, 1] : BitVec 64)) units) (map2 64 times64 (convert 32 64 128 f64_s (shuffle 32 64 d d [0, 1] : BitVec 64)) units)) 1) = fadd64 (sqr (lane 32 d 0)) (sqr (lane 32 d 1)) := by
  have l0 : lane 32 (shuffle 32 64 d d [0, 1] : BitVec 64) 0 = lane 32 d 0 := by unfold shuffle ofList; rw [lane_lanes _ 0 (by decide)]; rfl
  have l1 : lane 32 (shuffle 32 64 d d [0, 1] : BitVec 64) 1 = lane 32 d 1 := by unfold shuffle ofList; rw [lane_lanes _ 1 (by decide)]; rfl
  rw [lane_map2_0, lane_map2_1, lane_map2_0, lane_map2_1, lane_convert _ _ 0 (by decide), lane_convert _ _ 1 (by decide), l0, l1, lane_of64_0, lane_of64_1,
    (far_val _).1, (far_val _).1, (sqr_val _).1, (sqr_val _).1, (sum_val _ _).1]

-- which passes the test for a number
theorem solid (x y : U32) : feq64 (fadd64 (sqr x) (sqr y)) (fadd64 (sqr x) (sqr y)) = true := by
  unfold feq64 Fmt.eq; simp [isNaN_fin (fin_low (sum_val x y).2.1)]

-- the two blocks behind the scan, by the reason it stopped
def left (t : St R) : R := { (held t.r).out with x24 := t.r.x24 }
theorem leave {t : St R} (u : t.r.unit_ = units) : ∃ q, New.steer_norm_3 t = .goto .steer_norm_3_1 q ∧
    (t.r.resume_ = 0 → New.steer_norm_3_1 q = .goto .L414 ⟨back t, t.m, (held t.r).out⟩) ∧
    (t.r.resume_ = 1 → New.steer_norm_3_1 q = .goto .steer_position ⟨back t, t.m, { (held t.r).out with x24 := t.r.item_ }⟩) ∧
    (t.r.resume_ = 2 → New.steer_norm_3_1 q = .goto .steer_norm ⟨back t, t.m, { (held t.r).out with x24 := t.r.item_, v0 := t.r.diff_, v1 := t.r.scale_ }⟩) := by
  have e : New.steer_norm_3 t = .goto .steer_norm_3_1 ⟨t.c, t.m, { t.r with v0 := (held t.r).v0, v1 := (held t.r).v1 }⟩ := by
    unfold New.steer_norm_3 held
    dsimp only
    split
    · rw [u, flush, ite_eq_left (solid _ _), ← num_units]
    · rfl
  have o : (held t.r).out = { t.r.out with v0 := (held t.r).v0, v1 := (held t.r).v1 } := by unfold held; split <;> rfl
  refine ⟨_, e, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold New.steer_norm_3_1 back <;> rw [o] <;> simp only [h] <;> rfl

theorem high (m : Mem) (r : R) : setLane (apart m r) 1 0#64 = apart m r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold setLane
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Nat.mul_one]
  by_cases l : i < 64
  · simp [l]
  · have : (apart m r).getLsbD i = false := by
      unfold apart map2 lanes
      rw [lanes_bit _ (by decide)]
      have z (a : U64) (j : Nat) (hj : 2 ≤ j) : lane 32 (of64 a 0#64) j = 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        simp only [lane, of64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_zero]
        rw [ite_eq_right (by omega)]; simp
      rw [z _ _ (by omega), z _ _ (by omega)]; simp
    simp [this, show ¬ i < 64 from l]

theorem alike {a b : V128} (h : (((List.range 2).foldl (fun r i => r ||| lane 64 (test2 64 (fun x y => !(· == ·) x y) a b : V128) i) 0#64) != 0#64) = false) : a = b := by
  simp only [List.range, List.range.loop, List.foldl, bne_eq_false_iff_eq, BitVec.or_eq_zero_iff, BitVec.zero_or] at h
  have t (i : Nat) (hi : 64 * (i + 1) ≤ 64 * (128 / 64)) (z : lane 64 (test2 64 (fun x y => !(· == ·) x y) a b : V128) i = 0#64) : lane 64 a i = lane 64 b i := by
    unfold test2 at z
    rw [lane_map2 _ _ _ i hi] at z
    by_cases e : lane 64 a i = lane 64 b i
    · exact e
    · simp [e] at z
  have h0 := t 0 (by decide) h.1
  have h1 := t 1 (by decide) h.2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases l : i < 64
  · have := congrArg (·.getLsbD i) h0
    simpa [lane, l] using this
  · have := congrArg (·.getLsbD (i - 64)) h1
    simpa [lane, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

theorem at_scan (w : σ) (t s : St R) (h : Scan t) (hc : s.c = back t) (hm : s.m = t.m) (hr : er s.r = er (held t.r)) :
    M call w (Old.L410 s) (New.steer_norm_4 t) := by
  obtain ⟨c, m, r⟩ := s
  dsimp only at hc hm hr
  subst hc; subst hm
  have h28 : r.x28 = t.r.x28 := by
    have := congrArg R.x28 hr
    exact this.trans (by unfold held; split <;> rfl)
  unfold Old.L410
  dsimp only
  rw [h28]
  -- both read the link
  cases i0 : inside t.m t.r.x28 0 8
  · have : New.steer_norm_4 t = .trap := by unfold New.steer_norm_4; simp only [i0, Bool.not_false, ite_true]
    rw [this]; exact both rfl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  generalize hX : ld64 t.m (at' t.r.x28) = X
  refine Meets.first (.one _ _) ?_
  show M call w (Old.L414 _) _
  have oh : (held t.r).out = held t.r := by unfold held; split <;> rfl
  rw [old_same (r' := { held t.r with x28 := X }) (by
    have := congrArg (fun q : R => { q with x28 := X }) hr
    exact this)]
  have ou : ({ held t.r with x28 := X } : R).out = { held t.r with x28 := X } := by
    show ({ (held t.r).out with x28 := X } : R) = _
    rw [oh]
  have f21 : (held t.r).x21 = t.r.x21 := by unfold held; split <;> rfl
  have f22 : (held t.r).x22 = t.r.x22 := by unfold held; split <;> rfl
  have fsp : (held t.r).sp = t.r.sp := by unfold held; split <;> rfl
  have f11 : (held t.r).v11 = t.r.v11 := by unfold held; split <;> rfl
  have f12 : (held t.r).v12 = t.r.v12 := by unfold held; split <;> rfl
  by_cases stop : ((X == t.r.x21) || (BitVec.ult (t.r.span_ - 0x18#64) (X - t.r.lo_))) = true
  · -- the end of the list, or a node to read with care
    obtain ⟨q, e1, e2, -, -⟩ := leave (t := ⟨t.c, t.m, { t.r with x28 := X }⟩) h.unit
    have n4 : New.steer_norm_4 t = .goto .steer_norm_3 ⟨t.c, t.m, { t.r with x28 := X }⟩ := by
      unfold New.steer_norm_4; simp only [i0, hX, stop, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [n4]
    refine Meets.second (.more (step := New.step) (l := .steer_norm_3) (by show Far New.step (New.steer_norm_3 _) _; rw [e1]; exact .one _ _)) ?_
    show M call w _ (New.steer_norm_3_1 q)
    rw [e2 h.resume]
    refine Meets.second (.one _ _) ?_
    have z : back ⟨t.c, t.m, { t.r with x28 := X }⟩ = back t ∧ (held { t.r with x28 := X }).out = { held t.r with x28 := X } := by
      constructor
      · unfold back held; dsimp only; split <;> rfl
      · unfold held; dsimp only; split <;> rfl
    rw [z.1, z.2]
    exact at_same w .L414 _ (.inr rfl) ou
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at stop
  have g := h.going
  have cs : csub64 X t.r.x21 0 = false := stop.1
  have c9 : cfcmp64 (lane 64 t.r.v11 0) (lane 64 t.r.v12 0) 9 = false := g
  -- both read the item
  cases i1 : inside t.m X 16 8
  · have n4 : New.steer_norm_4 t = .trap := by
      unfold New.steer_norm_4; simp only [i0, hX, stop, i1, Bool.or_self, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    have o4 : Old.L414 ⟨back t, t.m, { held t.r with x28 := X }⟩ = .trap := by
      rw [old_414]; unfold pre; simp only [f21, cs, i1, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    rw [n4, o4]; exact both rfl
  generalize hI : ld64 t.m (at' X + 0x10) = I
  -- the original's state behind the item
  have o4 : ∃ u : R, Old.L414 ⟨back t, t.m, { held t.r with x28 := X }⟩ = load post ⟨back t, t.m, u⟩ ∧ er u = er { held t.r with x28 := X, x24 := I } := by
    refine ⟨{ held t.r with x28 := X, fa_ := lane 64 t.r.v11 0, fb_ := lane 64 t.r.v12 0, nzcv := fcmp64 (lane 64 t.r.v11 0) (lane 64 t.r.v12 0), x24 := I }, ?_, rfl⟩
    rw [old_414]; unfold pre; simp only [f21, f11, f12, cs, i1, c9, hI, Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨u, o4, hu⟩ := o4
  have gu : ∀ v : R, er v = er { held t.r with x28 := X, x24 := I } → Going v := by
    intro v hv
    have a := congrArg R.v11 hv; have b := congrArg R.v12 hv
    unfold Going; rw [show v.v11 = t.r.v11 from a.trans f11, show v.v12 = t.r.v12 from b.trans f12]; exact c9
  have hs := h
  have u22 : u.x22 = t.r.x22 := (congrArg R.x22 hu).trans f22
  have usp : u.sp = t.r.sp := (congrArg R.sp hu).trans fsp
  have u12 : u.v12 = t.r.v12 := (congrArg R.v12 hu).trans f12
  have u24 : u.x24 = I := congrArg R.x24 hu
  have uo : u.out = u := by
    have a : er u.out = er u := by
      show (er u).out = er u
      rw [hu]
      show er { (held t.r).out with x28 := X, x24 := I } = _
      rw [oh]
    calc u.out = { er u.out with fa_ := u.fa_, fb_ := u.fb_, nzcv := u.nzcv } := rfl
      _ = u := by rw [a]; rfl
  rw [o4]
  by_cases wild : BitVec.ult (t.r.span_ - 0x58#64) (I - t.r.lo_) = true
  · -- an item to read with care
    obtain ⟨q, e1, -, e2, -⟩ := leave (t := ⟨t.c, t.m, { t.r with item_ := I, resume_ := 1#32, x28 := X }⟩) h.unit
    have n4 : New.steer_norm_4 t = .goto .steer_norm_3 ⟨t.c, t.m, { t.r with item_ := I, resume_ := 1#32, x28 := X }⟩ := by
      unfold New.steer_norm_4; simp only [i0, hX, stop, i1, hI, wild, Bool.or_self, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [n4]
    refine Meets.second (.more (step := New.step) (l := .steer_norm_3) (by show Far New.step (New.steer_norm_3 _) _; rw [e1]; exact .one _ _)) ?_
    show M call w _ (New.steer_norm_3_1 q)
    rw [e2 rfl]
    refine Meets.second (.one _ _) ?_
    have z : ∃ v, New.step .steer_position ⟨back ⟨t.c, t.m, { t.r with item_ := I, resume_ := 1#32, x28 := X }⟩, t.m,
        { (held { t.r with item_ := I, resume_ := 1#32, x28 := X }).out with x24 := I }⟩ = New.steer_position ⟨back t, t.m, v⟩ ∧ er v = er u ∧ v.out = v := by
      refine ⟨{ held t.r with x28 := X, x24 := I }, ?_, hu.symm, ?_⟩
      · show New.steer_position _ = _
        congr 1
        unfold back held; dsimp only; split <;> rfl
      · show ({ (held t.r).out with x28 := X, x24 := I } : R) = _
        rw [oh]
    obtain ⟨v, z1, z2, z3⟩ := z
    rw [z1]
    have lp : load post ⟨back t, t.m, u⟩ = load post ⟨back t, t.m, v⟩ := by
      have q (c : Ctx) (m : Mem) (a : R) : load post ⟨c, m, a⟩ = load post ⟨c, m, er a⟩ := rfl
      rw [q, ← z2, ← q]
    rw [lp]
    exact at_position w _ (gu v (z2.trans hu)) z3
  simp only [Bool.not_eq_true] at wild
  -- both read the three places of the distance
  cases i2 : inside t.m t.r.x22 0 8
  · have n4 : New.steer_norm_4 t = .trap := by
      unfold New.steer_norm_4; simp only [i0, hX, stop, i1, hI, wild, i2, Bool.or_self, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    have : load post ⟨back t, t.m, u⟩ = .trap := by unfold load; simp only [u22, i2, Bool.not_false, ite_true]
    rw [n4, this]; exact both rfl
  cases i3 : inside t.m I 80 8
  · have n4 : New.steer_norm_4 t = .trap := by
      unfold New.steer_norm_4; simp only [i0, hX, stop, i1, hI, wild, i2, i3, Bool.or_self, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    have : load post ⟨back t, t.m, u⟩ = .trap := by unfold load; simp only [u22, u24, i2, i3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    rw [n4, this]; exact both rfl
  cases i4 : inside t.m t.r.sp 96 16
  · have n4 : New.steer_norm_4 t = .trap := by
      unfold New.steer_norm_4; simp only [i0, hX, stop, i1, hI, wild, i2, i3, i4, Bool.or_self, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    have : load post ⟨back t, t.m, u⟩ = .trap := by unfold load; simp only [u22, u24, usp, i2, i3, i4, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    rw [n4, this]; exact both rfl
  generalize hD : map2 32 (· - ·) (of64 (ld64 t.m (at' t.r.x22)) 0#64) (of64 (ld64 t.m (at' I + 0x50)) 0#64) = d
  generalize hV : ld128 t.m (at' t.r.sp + 0x60) = v
  have ap : apart t.m u = d := by unfold apart; rw [u22, u24]; exact hD
  have lp : load post ⟨back t, t.m, u⟩ = post ⟨back t, t.m, { u with v0 := d, v1 := v }⟩ := by
    unfold load; dsimp only; rw [high, ap, usp, hV]; simp only [u22, u24, i2, i3, i4, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [lp]
  have uo2 : ({ u with v0 := d, v1 := v } : R).out = { u with v0 := d, v1 := v } := by
    show ({ u.out with v0 := d, v1 := v } : R) = _
    rw [uo]
  have g2 : Going { u with v0 := d, v1 := v } := gu u hu
  by_cases miss : ((((List.range 2).foldl (fun r i => r ||| lane 64 (test2 64 (fun x y => !(· == ·) x y) v t.r.unit_ : V128) i) 0#64) != 0#64) ||
      (!(BitVec.ule t.r.bound2_ (lane 32 (dot_s 16 32 (narrow_s 32 16 d d) (narrow_s 32 16 d d)) 0)))) = true
  · -- a unit the integers do not settle
    obtain ⟨q, e1, -, -, e2⟩ := leave (t := ⟨t.c, t.m, { t.r with diff_ := d, item_ := I, resume_ := 2#32, scale_ := v, x28 := X }⟩) h.unit
    have n4 : New.steer_norm_4 t = .goto .steer_norm_3 ⟨t.c, t.m, { t.r with diff_ := d, item_ := I, resume_ := 2#32, scale_ := v, x28 := X }⟩ := by
      unfold New.steer_norm_4
      simp only [i0, hX, stop, i1, hI, wild, i2, i3, i4, hD, hV, miss, Bool.or_self, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [n4]
    refine Meets.second (.more (step := New.step) (l := .steer_norm_3) (by show Far New.step (New.steer_norm_3 _) _; rw [e1]; exact .one _ _)) ?_
    show M call w _ (New.steer_norm_3_1 q)
    rw [e2 rfl]
    refine Meets.second (.one _ _) ?_
    have z : New.step .steer_norm ⟨back ⟨t.c, t.m, { t.r with diff_ := d, item_ := I, resume_ := 2#32, scale_ := v, x28 := X }⟩, t.m,
        { (held { t.r with diff_ := d, item_ := I, resume_ := 2#32, scale_ := v, x28 := X }).out with x24 := I, v0 := d, v1 := v }⟩ =
        New.steer_norm ⟨back t, t.m, { u with v0 := d, v1 := v }⟩ := by
      show New.steer_norm _ = _
      rw [new_er (back t)]
      have : er { u with v0 := d, v1 := v } = { er u with v0 := d, v1 := v } := rfl
      rw [this, hu, new_er]
      congr 1
      unfold back held; dsimp only; split <;> rfl
    rw [z]
    exact at_norm w _ g2 uo2
  · -- a unit out of reach
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at miss
    have vu : v = units := (alike miss.1).trans h.unit
    have rj := reject (d := d) h.guard (by rw [← h.bound]; exact miss.2)
    have n4 : New.steer_norm_4 t = .goto .steer_norm_4 ⟨t.c, t.m, { t.r with diff_ := d, item_ := I, last_ := d, pending_ := 1#32, scale_ := v, x24 := I, x28 := X }⟩ := by
      unfold New.steer_norm_4
      simp only [i0, hX, stop, i1, hI, wild, i2, i3, i4, hD, hV, miss, Bool.or_self, Bool.not_true, Bool.false_eq_true, ite_false]
    have p5 : cfcmp64 (lane 64 (num d v) 0) (lane 64 u.v12 0) 5 = true := by
      rw [vu, num_units, lane_of64_0, u12]
      show (!(flt64 _ _)) = true
      rw [rj]; rfl
    have o5 : post ⟨back t, t.m, { u with v0 := d, v1 := v }⟩ = .goto .L410 ⟨{ back t with v0 := num d v, v1 := v }, t.m, tested { u with v0 := d, v1 := v }⟩ := by
      unfold post; dsimp only; rw [ite_eq_left p5, u24]
    rw [n4, o5]
    refine .inr ⟨_, _, .scan ⟨t.c, t.m, { t.r with diff_ := d, item_ := I, last_ := d, pending_ := 1#32, scale_ := v, x24 := I, x28 := X }⟩
      ⟨{ back t with v0 := num d v, v1 := v }, t.m, tested { u with v0 := d, v1 := v }⟩ ⟨h.unit, h.bound, h.guard, h.going, h.resume⟩ ?_ rfl ?_, .one _ _, .one _ _⟩
    · rw [vu]; rfl
    · have a : er (tested { u with v0 := d, v1 := v }) = { er u with v0 := num d v, v1 := v } := rfl
      rw [a, hu, vu]
      unfold held; dsimp only; split <;> rfl

/- From every label of the original and every state, the C without and with the rule has the same ends: the same label, registers in Ctx,
memory and locals, or a trap, and one runs for ever if the other does. `R.out` clears the locals that exist only inside the scan. -/
theorem same (w : σ) (l : L) (s : St R) (h : l = .L410 ∨ l = .L414) (f : Final σ L R) :
    Runs call Old.step (Old.step l { s with r := s.r.out }) w f ↔ Runs call New.step (New.step l { s with r := s.r.out }) w f := by
  refine meets (J := J) (fun o n j => ?_) (.same l _ h rfl) f
  cases j with
  | same l s h o => exact at_same w l s h o
  | scan t s h c m r => exact at_scan w t s h c m r

/-! The model keeps guest memory apart from Ctx, and while the scan runs its stores of v0 and v1 wait. What the guard is for: no pass
reads the 112 bytes from 192 on, which hold their slots, or anything outside the memory. -/

-- the place of Ctx in the memory
abbrev Home (c : Ctx) : Prop := c.self.toNat + 1024 ≤ 2 ^ 64

structure Inside (t : St R) : Prop where
  lo : t.r.lo_ = t.c.self + 0x130#64
  span : t.r.span_ = (t.m.size <<< 16) - t.r.lo_
  room : BitVec.ult (t.m.size <<< 16) (t.r.lo_ + 0x70#64) = false
  node : BitVec.ult (t.r.span_ - 0x18#64) (t.r.x28 - t.r.lo_) = false
  place : BitVec.ult (t.r.span_ - 8#64) (t.r.x22 - t.r.lo_) = false
  frame : BitVec.ult (t.r.span_ - 0x70#64) (t.r.sp - t.r.lo_) = false

theorem starts {s t : St R} (h : New.steer_norm s = .goto .steer_norm_4 t) : Inside t := by
  rw [new_norm] at h
  split at h
  · split at h
    · cases h
    · rename_i g
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at g
      cases h
      exact ⟨rfl, rfl, g.1.1.1.2, g.1.1.2, g.1.2, g.2⟩
  · cases h

section
variable {t : St R} (e : Home t.c) (i : Inside t)
include e i

-- n bytes behind the slots and inside the memory
theorem reach {a : U64} {k : U64} (h : BitVec.ult (t.r.span_ - k) (a - t.r.lo_) = false) (hk : 0 < k.toNat ∧ k.toNat ≤ 112) :
    at' a = a ∧ t.c.self.toNat + 304 ≤ a.toNat ∧ a.toNat + k.toNat ≤ t.m.pages.toNat * 65536 ∧ a.toNat + k.toNat ≤ 2 ^ 64 := by
  obtain ⟨k0, k1⟩ := hk
  have r := i.room
  have z := size_le t.m
  have p : (t.m.size <<< 16).toNat ≤ t.m.size.toNat * 65536 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_le _ _
  have y := e
  rw [i.span] at h
  rw [i.lo] at h r
  generalize t.m.size <<< 16 = q at *
  simp only [BitVec.ult, decide_eq_false_iff_not] at h r
  have l : (t.c.self + 0x130#64).toNat = t.c.self.toNat + 304 := by bv_omega
  have l' : (t.c.self + 0x130#64 + 0x70#64).toNat = t.c.self.toNat + 416 := by bv_omega
  have f : t.c.self.toNat + 304 ≤ a.toNat ∧ a.toNat + k.toNat ≤ q.toNat := by bv_omega
  refine ⟨at_id fun n => ?_, f.1, by omega, by have := q.isLt; omega⟩
  have := z.2.2 n; omega

theorem fits {a : U64} {k : U64} (h : BitVec.ult (t.r.span_ - k) (a - t.r.lo_) = false) (hk : 0 < k.toNat ∧ k.toNat ≤ 112) (j n : Nat) (l : j + n ≤ k.toNat) :
    inside t.m a j n = true := by
  have ⟨x, _, y, _⟩ := reach e i h hk
  rw [inside, x, decide_eq_true_eq]; omega

theorem clear {a : U64} {k : U64} (h : BitVec.ult (t.r.span_ - k) (a - t.r.lo_) = false) (hk : 0 < k.toNat ∧ k.toNat ≤ 112) (j : U64) (n : Nat) (l : j.toNat + n ≤ k.toNat) (hn : 0 < n) :
    Apart (at' a + j) n (t.c.self + 0xc0#64) 112 := by
  have ⟨x, y, _, z⟩ := reach e i h hk
  have w := e
  rw [x]; constructor <;> bv_omega

def over (m : Mem) : Step L R → Step L R
  | .goto l s => .goto l ⟨s.c, m, s.r⟩
  | s => s

theorem blind {m' : Mem} (s : Same (t.c.self + 0xc0#64) 112 t.m m') :
    New.steer_norm_4 t ≠ .trap ∧ New.steer_norm_4 ⟨t.c, m', t.r⟩ = over m' (New.steer_norm_4 t) ∧ ∀ t', New.steer_norm_4 t = .goto .steer_norm_4 t' → Inside t' := by
  have q (a : U64) (k n : Nat) : inside m' a k n = inside t.m a k n := by unfold inside; rw [s.1]
  have n0 := fits e i i.node (by decide) 0 8 (by decide)
  have r0 := s.ld64 (clear e i i.node (by decide) 0 8 (by decide) (by decide))
  rw [show at' t.r.x28 + 0 = at' t.r.x28 by simp] at r0
  have p0 := fits e i i.place (by decide) 0 8 (by decide)
  have rp := s.ld64 (clear e i i.place (by decide) 0 8 (by decide) (by decide))
  rw [show at' t.r.x22 + 0 = at' t.r.x22 by simp] at rp
  have f0 := fits e i i.frame (by decide) 96 16 (by decide)
  have rf := s.ld128 (clear e i i.frame (by decide) 0x60 16 (by decide) (by decide))
  unfold New.steer_norm_4
  dsimp only
  simp only [q, n0, ← r0, ← rp, ← rf, p0, f0, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize ld64 t.m (at' t.r.x28) = X
  by_cases c1 : ((X == t.r.x21) || (BitVec.ult (t.r.span_ - 0x18#64) (X - t.r.lo_))) = true
  · simp only [c1, ite_true]; exact ⟨nofun, rfl, fun _ h => nomatch h⟩
  have c1' := c1
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at c1'
  have n1 := fits e i c1'.2 (by decide) 16 8 (by decide)
  have r1 := s.ld64 (clear e i c1'.2 (by decide) 0x10 8 (by decide) (by decide))
  simp only [c1, n1, ← r1, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize ld64 t.m (at' X + 0x10) = I
  by_cases c2 : BitVec.ult (t.r.span_ - 0x58#64) (I - t.r.lo_) = true
  · simp only [c2, ite_true]; exact ⟨nofun, rfl, fun _ h => nomatch h⟩
  have c2' : BitVec.ult (t.r.span_ - 0x58#64) (I - t.r.lo_) = false := by simpa using c2
  have n2 := fits e i c2' (by decide) 80 8 (by decide)
  have r2 := s.ld64 (clear e i c2' (by decide) 0x50 8 (by decide) (by decide))
  simp only [c2, n2, ← r2, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · exact ⟨nofun, rfl, fun _ h => nomatch h⟩
  · refine ⟨nofun, rfl, fun t' h => ?_⟩
    cases h
    exact ⟨i.lo, i.span, i.room, c1'.2, i.place, i.frame⟩
end

-- A case of the game: a radius of 3 tiles, squared, and a neighbour 10 tiles away, which the integers reject.
example : Bounded 0x4022000000000000#64 ∧ BitVec.ule (trunc_u_i32_f64 (fceil64 (times64 0x4022000000000000#64 scale)))
    (lane 32 (dot_s 16 32 (narrow_s 32 16 2560#128 2560#128) (narrow_s 32 16 2560#128 2560#128)) 0) = true := by
  unfold Bounded; refine ⟨?_, ?_⟩ <;> decide +kernel
end Steer

theorem Proof.same : Spec.same :=
  ⟨fun _ w l s h f => Steer.same w l s h f, Steer.Inside, fun _ _ h => Steer.starts h, fun _ i e _ s => Steer.blind e i s⟩

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
