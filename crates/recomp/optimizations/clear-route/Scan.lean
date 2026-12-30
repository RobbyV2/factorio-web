prelude
import Bounds
import State
open Rt
noncomputable section
namespace Route

set_option maxHeartbeats 750000
set_option maxRecDepth 20000

def R.out (r : R) : R :=
  { r with
    bytes_ := 0, common_ := 0, distance_ := 0, frame_ := 0, i_ := 0, last_ := 0,
    limit_ := 0, n_ := 0, next_ := 0, row_ := 0, size_ := 0, start_ := 0 }

def base (s : St R) : St R := { s with r := s.r.out }

def fast (s : St R) : St R :=
  let r := s.r
  if r.i_ = 0#32 then base s else
    ⟨{s.c with x8 := 0, v0 := of64 r.last_ 0}, s.m, {r.out with
      v9 := of64 0x7fefffffffffffff#64 0, v10 := of64 r.distance_ 0,
      x9 := r.size_, x21 := r.x21 + r.i_.setWidth 64, x22 := r.x22 + (r.i_ * 32#32).setWidth 64, x23 := r.next_}⟩

def link (c : Ctx) := { c with x30 := 0x2948354#64 }
def previous (s : St R) : Mem := if s.r.i_ = 0#32 then s.m else save (link s.c) s.m
def slow (s : St R) : St R := { fast s with m := previous s }

theorem commit (s : St R) (clean : s.r.row_ = 0) : New.L60_3 s = .goto .L60_1 (fast s) := by
  by_cases h : s.r.i_ = 0#32
  · simp only [New.L60_3, fast, h, clean, bne_self_eq_false, Bool.not_false, ite_true]
    rfl
  · simp only [New.L60_3, fast, h, clean, bne_iff_ne.mpr h, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl

theorem returned (s : St R) (d : Ctx) (hf : frame s.c = frame d)
    (hr : Apart (at' s.r.x23 + 0x170) 8 (frame d) 16) :
    Align (New.L60_1 {s with m := save d s.m}) (New.L60_1 s) := by
  have i : inside (save d s.m) s.r.x23 368 8 = inside s.m s.r.x23 368 8 := rfl
  unfold New.L60_1
  dsimp only
  rw [i]
  split
  · exact .trap
  · unfold save
    rw [ld64_far hr]
    exact .gate (gate_saved _ d _ hf)

structure Cursor (s : St R) : Prop where
  bytes : s.r.bytes_ = s.m.size <<< 16
  memory : 65536 ≤ s.r.bytes_.toNat
  stack : inside s.m (s.c.sp + 0xffffffffffffffa0#64) 0 16 = true
  frameAt : s.r.frame_ = frame s.c
  frameEnd : s.r.frame_.toNat + 16 ≤ s.r.bytes_.toNat
  low : s.r.frame_.toNat + 16 ≤ s.r.sp.toNat
  first : s.r.i_ = 0#32 → s.r.distance_ = 0
  reach : ∀ i, i < s.r.n_.toNat → flt64 s.r.limit_ (distance i) = false
  table : Span s.m s.r.frame_ s.r.x20 24 40
  route : Span s.m s.r.frame_ s.r.start_ 0 (s.r.n_.toNat * 32 + 8)
  start : s.r.start_ = s.r.x8 + s.r.x22
  pointer : ld64 s.m (at' s.r.x20 + 24) = s.r.x8
  size : (ld64 s.m (at' s.r.x20 + 32) - s.r.x8) >>> 5 = s.r.size_
  small : s.r.size_.toNat < 2^32
  left : s.r.x21.toNat + s.r.n_.toNat < s.r.size_.toNat
  bound : s.r.n_.toNat ≤ 128
  count : s.r.i_.toNat ≤ s.r.n_.toNat
  limit : s.r.limit_ = lane 64 s.r.v8 0
  zero : s.r.i_ = 0#32 → s.r.next_ = s.r.x23 ∧ s.r.distance_ = lane 64 s.r.v10 0 ∧
    lane 64 s.r.v9 0 = 0x7fefffffffffffff#64
  checked : s.r.i_ ≠ 0#32 → Span s.m s.r.frame_ s.r.common_ 0 4 ∧ ld32 s.m (at' s.r.common_) = 0
  clean : s.r.row_ = 0

theorem handback {s : St R} (h : Cursor s) (hr : Span s.m s.r.frame_ s.r.next_ 368 384) :
    Align (New.L60_1 (slow s)) (New.L60_3 s) := by
  rw [commit _ h.clean]
  by_cases z : s.r.i_ = 0#32
  · have e : slow s = fast s := by simp only [slow, fast, base, previous, z, ite_true]
    rw [e]
    exact .scan (ordinary (fast s))
  · have e : slow s = {fast s with m := save (link s.c) (fast s).m} := by
      simp only [slow, fast, previous, z, ite_false]
    rw [e]
    refine .scan (returned (fast s) (link s.c) ?_ ?_)
    · simp only [fast, z, ite_false]
      rfl
    · have a := (hr.read 368 8).2
      rw [h.frameAt] at a
      simp only [fast, z, ite_false]
      exact a

theorem fresh (s : St R) (h : s.r.i_ = 0#32) (clean : s.r.row_ = 0) :
    Align (New.L60_1 (base s)) (New.L60_3 s) := by
  rw [commit _ clean, fast, ite_eq_left h]
  exact .scan (ordinary _)

def scrub (s : St R) : St R :=
  ⟨{ s.c with
     x0 := 0, x1 := 0, x9 := 0, x28 := 0, x30 := 0, v8 := 0, v9 := 0, v10 := 0,
     v11 := 0, v12 := 0, v13 := 0, v14 := 0, v15 := 0 },
   s.m, { s.r with x1 := 0, x8 := 0 }⟩

theorem scrubbed (s : St R) : New.L60_1 s = New.L60_1 (scrub s) := rfl

def after (s : St R) (size len next : U64) : St R :=
  ⟨{s.c with x8 := 0, v0 := of64 len 0}, save (link s.c) s.m,
   {s.r with
    x9 := size, x21 := s.r.x21 + 1#64, x22 := s.r.x22 + 32#64, x23 := next,
    v9 := of64 (lane 64 s.r.v9 0) 0,
    v10 := of64 (fadd64 (lane 64 s.r.v10 0) len) 0}⟩

theorem size_eq {size : U64} (h : size.toNat < 2^32) :
    size &&& 0x7ffffffffffffff#64 = size ∧ (size.setWidth 32).setWidth 64 = size := by
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_and, show (0x7ffffffffffffff#64).toNat = 2^59 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega

theorem inside_put (m : Mem) (a : U64) (v : V128) (p : U64) (k n : Nat) :
    inside (put m a 16 v) p k n = inside m p k n := rfl

theorem step_request {s : St R} {size len next : U64} {b : Step L R}
    (stack : inside s.m (s.c.sp + 0xffffffffffffffa0#64) 0 16 = true)
    (rail : inside s.m s.r.x23 368 8 = true)
    (gates : inside s.m (ld64 s.m (at' s.r.x23 + 368)) 0 4 = true)
    (far : Apart (at' (ld64 s.m (at' s.r.x23 + 368))) 4 (frame s.c) 16)
    (zero : ld32 s.m (at' (ld64 s.m (at' s.r.x23 + 368))) = 0)
    (under : flt64 (lane 64 s.r.v8 0) (lane 64 s.r.v10 0) = false)
    (head : inside s.m s.r.x20 24 8 = true)
    (tail : inside s.m s.r.x20 32 8 = true)
    (length : inside s.m s.r.x23 376 8 = true)
    (ptr : ld64 (save (link s.c) s.m) (at' s.r.x20 + 24) = s.r.x8)
    (sz : (ld64 (save (link s.c) s.m) (at' s.r.x20 + 32) - s.r.x8) >>> 5 = size)
    (last : ld64 (save (link s.c) s.m) (at' s.r.x23 + 376) = len)
    (small : size.toNat < 2^32)
    (more : s.r.x21.toNat + 1 < size.toNat)
    (ins : inside s.m (s.r.x8 + (s.r.x22 + 32#64)) 0 8 = true)
    (load : ld64 (save (link s.c) s.m) (at' (s.r.x8 + (s.r.x22 + 32#64))) = next)
    (done : Align (New.L60_1 (after s size len next)) b) :
    Align (New.L60_1 s) b := by
  have test : cfcmp64 (lane 64 s.r.v10 0) (lane 64 s.r.v8 0) 12 = false := under
  have keep : csub64 (s.r.x21 + 1#64) (((size.setWidth 32).setWidth 64) <<< 0) 3 = true := by
    rw [(size_eq small).2, BitVec.shiftLeft_zero]
    simp only [csub64, csub_3, BitVec.ule, Bool.not_eq_true', decide_eq_false_iff_not]
    bv_omega
  have no (x : U32) : cand32 ((((0:U64).setWidth 32).setWidth 64).setWidth 32) x 1 = false := by
    change cand32 0#32 x 1 = false
    simp [cand32]
  unfold New.L60_1
  dsimp only
  rw [rail]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [save, link, frame] at ptr sz last load
  refine .skip (gate_empty stack gates far zero) (by
    simp only [test, save, frame, inside_put, head, tail, length, ptr, sz, last, (size_eq small).1,
      keep, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rfl) ?_
  rw [original _ (by exact ins), scrubbed]
  rw [scrubbed] at done
  simp only [scrub, after, save, frame, link, load, lane_of64_0,
    no, Bool.false_eq_true, ite_false] at done ⊢
  exact done

def len (s : St R) := ld64 s.m (at' s.r.next_ + 376)
def gates (s : St R) := ld64 s.m (at' s.r.next_ + 368)
def slot (s : St R) := s.r.start_ + ((s.r.i_ + 1#32) * 32#32).setWidth 64
def peek (s : St R) := ld64 s.m (at' (slot s))

def advance (s : St R) : St R := {s with r := {s.r with
  common_ := gates s, distance_ := fadd64 s.r.distance_ (len s), i_ := s.r.i_ + 1#32,
  last_ := len s, next_ := peek s, row_ := 0}}

theorem offset {i : U32} (h : i.toNat ≤ 128) :
    ((i * 32#32).setWidth 64).toNat = i.toNat * 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, show (32#32).toNat = 32 from rfl]
  omega

theorem slot_safe {s : St R} (h : Cursor s) (next : s.r.i_.toNat < s.r.n_.toNat) :
    inside s.m (slot s) 0 8 = true ∧ Apart (at' (slot s)) 8 s.r.frame_ 16 := by
  have n := h.bound
  have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
  have left := h.route.bound
  have := (s.m.size <<< 16).isLt
  have sl : (slot s).toNat = s.r.start_.toNat + (s.r.i_.toNat + 1) * 32 := by
    rw [slot, BitVec.toNat_add, offset (by omega), hi]
    omega
  have hh := h.route.slice (slot s) 0 8 (by omega) (by omega)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hh

theorem saved {s : St R} :
    save (link (slow s).c) (slow s).m = save (link s.c) s.m := by
  by_cases z : s.r.i_ = 0#32
  · simp only [slow, fast, previous, z, ite_true, base]
  · simp only [slow, fast, previous, z, ite_false]
    exact save_same (link s.c) (link s.c) s.m rfl

theorem resumed {s : St R} (h : Cursor s) (next : s.r.i_.toNat < s.r.n_.toNat) :
    after (slow s) s.r.size_ (len s) (peek s) = slow (advance s) := by
  have n := h.bound
  have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
  have nz : s.r.i_ + 1#32 ≠ 0#32 := by bv_omega
  have a : s.r.x21 + s.r.i_.setWidth 64 + 1#64 = s.r.x21 + (s.r.i_ + 1#32).setWidth 64 := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hi, show (1#64).toNat = 1 from rfl]
    omega
  have b : s.r.x22 + (s.r.i_ * 32#32).setWidth 64 + 32#64 = s.r.x22 + ((s.r.i_ + 1#32) * 32#32).setWidth 64 := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, offset (by omega), offset (by omega), hi, show (32#64).toNat = 32 from rfl]
    omega
  unfold after
  rw [saved]
  by_cases z : s.r.i_ = 0#32
  · obtain ⟨_, d, v⟩ := h.zero z
    have nz' : (0#32 + 1#32) ≠ 0#32 := by decide
    simp only [slow, fast, previous, advance, base, z, nz', ite_true, ite_false, d, v, R.out]
    rfl
  · simp only [slow, fast, previous, advance, z, nz, ite_false, R.out, lane_of64_0, a, b]

theorem progress {s : St R} {b : Step L R} (h : Cursor s) (hr : Span s.m s.r.frame_ s.r.next_ 368 384)
    (more : s.r.i_.toNat < s.r.n_.toNat) (under : flt64 s.r.limit_ s.r.distance_ = false)
    (hg : Span s.m s.r.frame_ (gates s) 0 4) (hz : ld32 s.m (at' (gates s)) = 0)
    (done : Align (New.L60_1 (slow (advance s))) b) : Align (New.L60_1 (slow s)) b := by
  let u := slow s
  have same : Same s.r.frame_ 16 u.m s.m := by
    rw [h.frameAt]
    by_cases z : s.r.i_ = 0#32
    · simp only [u, slow, previous, z, ite_true]
      exact .refl
    · simp only [u, slow, previous, z, ite_false]
      exact (Same.refl.put (b := frame s.c) (k := 16) (by simp)).symm
  have stays : u.c.sp = s.c.sp ∧ frame u.c = s.r.frame_ ∧ u.r.x20 = s.r.x20 ∧ u.r.x8 = s.r.x8 ∧
      u.r.x23 = s.r.next_ ∧ u.r.x21 = s.r.x21 + s.r.i_.setWidth 64 ∧
      u.r.x22 = s.r.x22 + (s.r.i_ * 32#32).setWidth 64 ∧
      lane 64 u.r.v8 0 = s.r.limit_ ∧ lane 64 u.r.v10 0 = s.r.distance_ := by
    rw [h.frameAt, h.limit]
    by_cases z : s.r.i_ = 0#32
    · obtain ⟨q, d, _⟩ := h.zero z
      simp [u, slow, fast, z, q, d, base, R.out]
    · simp [u, slow, fast, z, frame, R.out]
  obtain ⟨sp, f, table, basePtr, rail, idx, pos, limit, dist⟩ := stays
  have gi : ld64 u.m (at' u.r.x23 + 368) = gates s := by
    rw [rail]; exact same.ld64 (hr.read 368 8).2
  have sv : save (link u.c) u.m = put s.m s.r.frame_ 16 (of64 s.c.x29 0x2948354#64) := by
    rw [h.frameAt]
    exact saved
  have eq (a : U64) (k n : Nat) : inside u.m a k n = inside s.m a k n := by
    simp only [inside, same.1]
  have p : u.r.x8 + (u.r.x22 + 32#64) = slot s := by
    rw [basePtr, pos, slot, h.start]
    have n := h.bound
    have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
    have add : (s.r.i_ * 32#32).setWidth 64 + 32#64 = ((s.r.i_ + 1#32) * 32#32).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, offset (by omega), offset (by omega), hi, show (32#64).toNat = 32 from rfl]
      omega
    rw [BitVec.add_assoc, add, BitVec.add_assoc]
  have ga := hg.read 0 4
  simp only [BitVec.add_zero] at ga
  have sl := slot_safe h more
  rw [← resumed h more] at done
  refine step_request (s := u) (size := s.r.size_) (len := len s) (next := peek s)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.small ?_ ?_ ?_ done
  · rw [sp, eq]; exact h.stack
  · rw [rail, eq]; exact (hr.read 368 8).1
  · rw [gi, eq]; exact ga.1
  · rw [gi, f]; exact ga.2
  · rw [gi, same.ld32 ga.2]; exact hz
  · rw [limit, dist]; exact under
  · rw [table, eq]; exact (h.table.read 24 8).1
  · rw [table, eq]; exact (h.table.read 32 8).1
  · rw [rail, eq]; exact (hr.read 376 8).1
  · rw [sv, table, basePtr]
    exact (ld64_far (h.table.read 24 8).2).trans h.pointer
  · rw [sv, table, basePtr]
    have e : ld64 (put s.m s.r.frame_ 16 (of64 s.c.x29 0x2948354#64)) (at' s.r.x20 + 32) =
        ld64 s.m (at' s.r.x20 + 32) := ld64_far (h.table.read 32 8).2
    rw [e]; exact h.size
  · rw [sv, rail]; exact ld64_far (hr.read 376 8).2
  · rw [idx, BitVec.toNat_add, BitVec.toNat_setWidth]
    have := h.left
    omega
  · rw [p, eq]; exact sl.1
  · rw [sv, p, ld64_far sl.2]; rfl

def Outcome (s : St R) (t : Step L R) : Prop :=
  Align (New.L60_1 (base s)) t ∨ Align (New.L60_1 (slow s)) t

theorem Cursor.advance {s : St R} (h : Cursor s) (more : s.r.i_.toNat < s.r.n_.toNat)
    (ok : Span s.m s.r.frame_ (gates s) 0 4 ∧ ld32 s.m (at' (gates s)) = 0) :
    Cursor (Route.advance s) := by
  have := h.bound
  have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
  have nz : s.r.i_ + 1#32 ≠ 0#32 := by bv_omega
  exact ⟨h.bytes, h.memory, h.stack, h.frameAt, h.frameEnd, h.low, fun z => (nz z).elim, h.reach, h.table, h.route, h.start,
    h.pointer, h.size, h.small, h.left, h.bound, by simp only [Route.advance, hi]; omega,
    h.limit, fun z => (nz z).elim, fun _ => ok, rfl⟩

theorem row {s : St R} (h : Cursor s) (hr : Span s.m s.r.frame_ s.r.next_ 368 384)
    (more : s.r.i_.toNat < s.r.n_.toNat) (under : flt64 s.r.limit_ s.r.distance_ = false)
    (common : U64) (checked : Span s.m s.r.frame_ common 0 4 ∧ ld32 s.m (at' common) = 0)
    (ih : Cursor (advance s) → Outcome (advance s) (New.L60_4 (advance s))) :
    Outcome s (.goto .L60_4_1 ⟨s.c, s.m, {s.r with common_ := common, row_ := of64 (gates s) (len s)}⟩) := by
  suffices Outcome s (New.L60_4_1 ⟨s.c, s.m, {s.r with common_ := common, row_ := of64 (gates s) (len s)}⟩) from
    this.imp (fun a => .scan a) (fun a => .scan a)
  have safe := (slot_safe h more).1
  unfold slot at safe
  simp only [New.L60_4_1, lane_of64_0, lane_of64_1, safe, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · refine .inr (.scan ?_)
    have forget : New.L60_3 ⟨s.c, s.m, {s.r with common_ := common, row_ := 0}⟩ = New.L60_3 s := by
      rw [commit _ rfl, commit _ h.clean]
      unfold fast
      dsimp only
      split <;> rfl
    change Align _ (New.L60_3 ⟨s.c, s.m, {s.r with common_ := common, row_ := 0}⟩)
    rw [forget]
    exact handback h hr
  · rename_i pass
    have ok := Bool.of_not_eq_true pass
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at ok
    have eq := ok.1.1
    subst common
    rcases ih (h.advance more checked) with fallback | step
    · exact .inl (.scan fallback)
    · exact .inr (.scan (progress h hr more under checked.1 checked.2 step))

namespace Batch

set_option maxHeartbeats 1800000

def ready (s : St R) (r : R) : St R :=
  ⟨s.c, s.m, {s.r with
     common_ := gates s, row_ := of64 (gates s) 0x4000000000000000#64,
     distance_ := r.distance_, next_ := r.next_, last_ := r.last_}⟩

structure Good (s : St R) : Prop extends Cursor s where
  room : s.r.sp ≤ s.r.bytes_ - 384
  next : s.r.i_.toNat < s.r.n_.toNat
  rail : Span s.m s.r.frame_ s.r.next_ 368 384
  empty : Span s.m s.r.frame_ (gates s) 0 4 ∧ ld32 s.m (at' (gates s)) = 0
  fixed : len s = 0x4000000000000000#64
  dist : s.r.distance_ = distance s.r.i_.toNat

theorem Good.under {s : St R} (h : Good s) : flt64 s.r.limit_ s.r.distance_ = false := by
  rw [h.dist]
  exact h.reach _ h.next

theorem Good.pos {s : St R} (h : Good s) : path s.r + 32#64 = slot s ∧ at' (slot s) = slot s := by
  have more := h.next
  have n := h.bound
  have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
  have total := h.route.bound
  constructor
  · rw [path, slot, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, offset (by omega), offset (by omega), hi, show (32#64).toNat = 32 from rfl]
    omega
  · apply (near (m := s.m) (a := slot s) (k := 0) (n := 8) ?_ (by decide)).2
    rw [slot, BitVec.toNat_add, offset (by omega), hi]
    omega

theorem Good.step {s : St R} (h : Good s) (r : R) (available : s.r.i_.toNat + 1 < s.r.n_.toNat)
    (first : identical (ready s r) 32) :
    Good (advance s) ∧ gates (advance s) = gates s ∧
    ready (advance s) r = ⟨s.c,s.m,{(ready s r).r with i_ := s.r.i_ + 1#32}⟩ ∧
    ∀ b, Outcome (advance s) b → Outcome s b := by
  have slotEq : Batch.rail (ready s r) 32 = peek s := by
    change ld64 s.m (path s.r + 32#64) = ld64 s.m (at' (slot s))
    rw [h.pos.1, h.pos.2]
  unfold identical at first
  rw [slotEq] at first
  obtain ⟨⟨floor,top⟩,eq⟩ := first
  change s.r.sp.toNat ≤ (peek s).toNat at floor
  change (peek s).toNat + 384 ≤ s.r.bytes_.toNat at top
  rw [h.bytes] at top
  have low := h.low
  have valid : Span s.m s.r.frame_ (peek s) 368 384 :=
    ⟨h.route.stack, top, .inl (by omega)⟩
  have toAddr := (near (m := s.m) (a := peek s) (k := 368) (n := 16) (by omega) (by decide)).2
  have both : of64 (gates (advance s)) (len (advance s)) = of64 (gates s) 0x4000000000000000#64 := by
    change of64 (ld64 s.m (at' (peek s) + 368)) (ld64 s.m (at' (peek s) + 376)) = _
    rw [toAddr]
    change ld128 s.m (peek s + 368) = of64 (gates s) 0x4000000000000000#64 at eq
    unfold ld128 at eq
    rw [BitVec.add_assoc] at eq
    exact eq
  have g := congrArg (fun x => Rt.lane 64 x 0) both
  have l := congrArg (fun x => Rt.lane 64 x 1) both
  simp only [lane_of64_0, lane_of64_1] at g l
  have n := h.bound
  have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
  refine ⟨⟨h.toCursor.advance h.next h.empty, h.room, ?_, valid, ?_, l, ?_⟩, g, ?_, ?_⟩
  · simp only [Route.advance, hi]; exact available
  · rw [g]; exact h.empty
  · simp only [Route.advance, hi, h.dist, h.fixed]
    exact exactSteps ⟨s.r.i_.toNat, by omega⟩
  · unfold ready
    rw [g]
    rfl
  · intro b done
    exact done.imp (fun a => a) (progress h.toCursor h.rail h.next h.under h.empty.1 h.empty.2)

theorem groupSteps (n : Nat) (s : St R) (h : Good s) (r : R)
    (enough : s.r.i_.toNat + n < s.r.n_.toNat)
    (rows : ∀ j : Nat, j < n → identical (ready s r) (BitVec.ofNat 64 ((j+1)*32))) :
    ∃ t : St R, Good t ∧ t.r.i_.toNat = s.r.i_.toNat + n ∧ t.r.n_ = s.r.n_ ∧
      ready t r = ⟨s.c,s.m,{(ready s r).r with i_ := s.r.i_ + BitVec.ofNat 32 n}⟩ ∧
      ∀ b, Outcome t b → Outcome s b := by
  induction n generalizing s with
  | zero =>
    exact ⟨s,h,rfl,rfl,by simp [ready],fun _ a => a⟩
  | succ n ih =>
    obtain ⟨next, _, arm, back⟩ := h.step r (by omega) (rows 0 (by omega))
    have bound := h.bound
    have hi : (advance s).r.i_.toNat = s.r.i_.toNat + 1 := by
      change (s.r.i_ + 1#32).toNat = _
      bv_omega
    have move (j : Nat) : identical (ready (advance s) r) (BitVec.ofNat 64 ((j+1)*32)) =
        identical (ready s r) (BitVec.ofNat 64 ((j+2)*32)) := by
      have pos : path (advance s).r = path s.r + 32#64 := h.pos.1.symm
      have add : path (advance s).r + BitVec.ofNat 64 ((j+1)*32) = path s.r + BitVec.ofNat 64 ((j+2)*32) := by
        rw [pos, BitVec.add_assoc, show (j+2)*32 = 32+(j+1)*32 by omega, BitVec.ofNat_add]
      unfold identical rail
      apply propext
      change safe (ld64 s.m (path (advance s).r + BitVec.ofNat 64 ((j+1)*32))) s.r.sp s.r.bytes_ ∧
        ld128 s.m (ld64 s.m (path (advance s).r + BitVec.ofNat 64 ((j+1)*32)) + 368) =
        (ready (advance s) r).r.row_ ↔ _
      rw [add,arm]
      exact Iff.rfl
    obtain ⟨t, ht, count, cap, resumed, cont⟩ := ih _ next
      (by change (advance s).r.i_.toNat+n < s.r.n_.toNat; omega)
      (fun j small => by rw [move]; exact rows (j+1) (by omega))
    refine ⟨t,ht,by omega,cap,?_,fun b ok => back _ (cont b ok)⟩
    rw [resumed,arm]
    have add : s.r.i_ + 1#32 + BitVec.ofNat 32 n = s.r.i_ + BitVec.ofNat 32 (n+1) := by
      rw [BitVec.add_assoc, Nat.add_comm n, BitVec.ofNat_add]
    simp only [Route.advance, add]

theorem run (n : Nat) (s : St R) (h : Good s) (r : R)
    (count : s.r.n_.toNat - s.r.i_.toNat = n)
    (resume : ∀ t, Cursor t → t.r.n_.toNat - t.r.i_.toNat < n → Outcome t (New.L60_4 t)) :
    Outcome s (.goto .L60_4_3 (ready s r)) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have mem : 65536 ≤ s.r.bytes_ := h.memory
    have ok : s.r.start_.toNat + s.r.n_.toNat * 32 + 8 ≤ s.r.bytes_.toNat := by
      rw [h.bytes, Nat.add_assoc]
      exact h.route.bound
    suffices Outcome s (New.L60_4_3 (ready s r)) from this.imp (fun a => .scan a) (fun a => .scan a)
    rcases emitted (ready s r) h.bytes mem h.room h.bound h.count ok with exit | ⟨go, enough, a,b,c,d⟩
    · rw [exit]
      have done : New.L60_4_2 (ready s r) =
          .goto .L60_4_1 ⟨s.c,s.m,{(ready s r).r with distance_ := distance s.r.i_.toNat}⟩ := by
        simp [New.L60_4_2,ready,distance]
      have next : New.L60_4_1 ⟨s.c,s.m,{(ready s r).r with distance_ := distance s.r.i_.toNat}⟩ =
          .goto .L60_4 (advance s) := by
        have safe := (slot_safe h.toCursor h.next).1
        unfold slot at safe
        rw [← h.dist]
        simp only [New.L60_4_1, ready, lane_of64_0, lane_of64_1, safe, bne_self_eq_false,
          show BitVec.ult 0x4000000000000000#64 0x4000000000000000#64 = false from rfl,
          show BitVec.ult 0x4040000000000000#64 0x4000000000000000#64 = false from rfl,
          Bool.not_true, Bool.false_eq_true, Bool.or_false, ite_false, advance, h.fixed]
        rfl
      have less : (advance s).r.n_.toNat - (advance s).r.i_.toNat < n := by
        have := h.next
        have bound := h.bound
        have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
        simp only [advance, hi]
        omega
      have after := resume _ (h.toCursor.advance h.next h.empty) less
      have matchStep : Outcome s (New.L60_4 (advance s)) := after.imp (fun a => a) (progress h.toCursor h.rail h.next h.under h.empty.1 h.empty.2)
      suffices Outcome s (New.L60_4_2 (ready s r)) from this.imp (fun a => .scan a) (fun a => .scan a)
      rw [done]
      suffices Outcome s (New.L60_4_1 ⟨s.c,s.m,{(ready s r).r with distance_ := distance s.r.i_.toNat}⟩) from
        this.imp (fun a => .scan a) (fun a => .scan a)
      rw [next]
      exact matchStep.imp (fun a => .scan a) (fun a => .scan a)
    · change s.r.i_.toNat + 5 ≤ s.r.n_.toNat at enough
      have rows (j : Nat) (small : j < 4) : identical (ready s r) (BitVec.ofNat 64 ((j+1)*32)) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
        · exact a
        · exact b
        · exact c
        · exact d
      obtain ⟨t, ht, shift, cap, same, back⟩ := groupSteps 4 s h r (by omega) rows
      have less : t.r.n_.toNat - t.r.i_.toNat < n := by rw [cap]; omega
      have result := back _ (ih _ less t ht rfl (fun u hu lt => resume u hu (Nat.lt_trans lt less)))
      rw [same] at result
      rw [go]
      exact result

end Batch

theorem walk (n : Nat) (s : St R) (h : Cursor s) (count : s.r.n_.toNat - s.r.i_.toNat = n) :
    Outcome s (New.L60_4 s) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have limit := h.memory
    have end_ := h.frameEnd
    rw [h.bytes] at limit end_
    unfold New.L60_4
    dsimp only
    split
    · exact .inl (.scan (fresh ⟨s.c, s.m, {s.r with i_ := 0#32}⟩ rfl h.clean))
    · rename_i passed
      have good := Bool.of_not_eq_true passed
      simp only [h.bytes, Bool.or_eq_false_iff] at good
      have hr : Span s.m s.r.frame_ s.r.next_ 368 384 :=
        span (lo := 368) (hi := 384#64) end_ (by decide) (by change 384 ≤ _; omega) good.1 good.2
      split
      · refine .inr (.scan ?_)
        exact handback h hr
      · rename_i fits
        have pass := Bool.of_not_eq_true fits
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at pass
        have more : s.r.i_.toNat < s.r.n_.toNat := by
          have := h.count
          exact Nat.lt_of_le_of_ne this (fun e => pass.1 (BitVec.eq_of_toNat_eq e))
        have done (t : Cursor (advance s)) : Outcome (advance s) (New.L60_4 (advance s)) := by
          refine ih _ ?_ _ t rfl
          have := h.bound
          have hi : (s.r.i_ + 1#32).toNat = s.r.i_.toNat + 1 := by bv_omega
          simp only [advance, hi]
          omega
        have pair : ld128 s.m (at' s.r.next_ + 368) = of64 (gates s) (len s) := by
          unfold ld128 of64 gates len
          rw [BitVec.add_assoc]
          rfl
        simp only [(hr.read 368 16).1, Bool.not_true, Bool.false_eq_true, ite_false,
          pair, lane_of64_0, pick]
        by_cases z : s.r.i_ = 0#32
        · rw [ite_eq_left (by simp [z])]
          split
          · exact .inl (.scan (fresh ⟨s.c, s.m, {s.r with common_ := gates s, row_ := 0}⟩ z rfl))
          · rename_i eligible
            have valid := Bool.of_not_eq_true eligible
            simp only [h.bytes, Bool.or_eq_false_iff] at valid
            have hg : Span s.m s.r.frame_ (gates s) 0 4 :=
              span (lo := 0#64) (hi := 4#64) end_ (by decide) (by change 4 ≤ _; omega) valid.1
                (by simpa only [BitVec.add_zero] using valid.2)
            rw [(hg.read 0 4).1]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            split
            · exact .inl (.scan (fresh ⟨s.c, s.m, {s.r with common_ := gates s, row_ := 0}⟩ z rfl))
            · rename_i empty
              have zero : ld32 s.m (at' (gates s)) = 0 := by simpa using empty
              simp only [lane_of64_1]
              split
              · rename_i hit
                obtain ⟨two, room⟩ := Bool.and_eq_true_iff.mp hit
                have fixed := beq_iff_eq.mp two
                have dist : s.r.distance_ = distance s.r.i_.toNat := by rw [h.first z, z]; rfl
                have good : Batch.Good s := ⟨h, of_decide_eq_true room, more, hr, ⟨hg, zero⟩, fixed, dist⟩
                rw [fixed]
                exact Batch.run n s good s.r count (fun t ht lt => ih _ lt t ht rfl)
              · exact row h hr more pass.2 _ ⟨hg, zero⟩ done
        · rw [ite_eq_right (by simp [z])]
          exact row h hr more pass.2 _ (h.checked z) done

theorem max_batch {size x : U64} {t n : U32} (small : size.toNat < 2^32)
    (idx : x.toNat < 2^32) (remain : (x + 1#64).toNat < size.toNat) (trunc : t.toNat < 256)
    (select : (if ((t >>> 1) + 1#32).ult ((size - x - 1#64).setWidth 32)
               then (t >>> 1) + 1#32 else (size - x - 1#64).setWidth 32) = n) :
    n.toNat ≤ 128 ∧ x.toNat + n.toNat < size.toNat ∧
    ((n * 32#32 + 8#32).setWidth 64).toNat = n.toNat * 32 + 8 := by
  have u : (x + 1#64).toNat = x.toNat + 1 := by bv_omega
  have a : ((size - x - 1#64).setWidth 32).toNat = size.toNat - x.toNat - 1 := by
    rw [BitVec.toNat_setWidth]
    bv_omega
  have b : ((t >>> 1) + 1#32).toNat ≤ 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1#32).toNat = 1 from rfl]
    omega
  have le : n.toNat ≤ 128 ∧ x.toNat + n.toNat < size.toNat := by
    split at select <;> rename_i cmp <;> simp only [BitVec.ult, decide_eq_true_eq] at cmp <;> rw [← select] <;> omega
  refine ⟨le.1, le.2, ?_⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul,
    show (32#32).toNat = 32 from rfl, show (8#32).toNat = 8 from rfl]
  omega

structure Ready (s : St R) : Prop where
  sp : s.r.sp = s.c.sp
  index : s.r.x21.toNat < 2^32
  insideEnd : inside s.m s.r.x20 32 8 = true
  pointer : ld64 s.m (at' s.r.x20 + 24) = s.r.x8

theorem choose {p : Bool} {a b c : Step L R} (yes : Align a b) (no : p = false → Align a c) :
    Align a (if p then b else c) := by
  cases p
  · exact no rfl
  · exact yes

theorem handoff (s : St R) (pre : Ready s) : Align (Old.L60 (base s)) (New.L60 (base s)) := by
  have okRead {b : Bool} (h : b = true) : ¬(!b) = true := by rw [h]; decide
  by_cases first : inside s.m (s.r.x8 + s.r.x22) 0 8 = true
  · rw [original _ (by exact first)]
    unfold New.L60
    dsimp only [base, R.out]
    rw [ite_eq_right (okRead first)]
    refine choose ?_ ?_
    · exact .scan (ordinary _)
    · intro valid
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, bne_eq_false_iff_eq] at valid
      obtain ⟨⟨dist, limit⟩, lo, hi⟩ := valid
      rw [ite_eq_right (okRead pre.insideEnd)]
      let size := (ld64 s.m (at' s.r.x20 + 32) - s.r.x8) >>> 5
      refine choose ?_ ?_
      · exact .scan (ordinary _)
      · intro ok
        change (BitVec.ult 0xffffffff#64 size || BitVec.ule size (s.r.x21 + 1#64)) = false at ok
        simp only [Bool.or_eq_false_iff, BitVec.ult, BitVec.ule, decide_eq_false_iff_not,
          show (0xffffffff#64).toNat = 2^32-1 from rfl] at ok
        have small : size.toNat < 2^32 := by omega
        let want := ((trunc_u_i32_f64 (lane 64 s.r.v8 0)) >>> 1) + 1#32
        let left := (size - s.r.x21 - 1#64).setWidth 32
        let n := if want.ult left then want else left
        have cap := max_batch (n := n) small pre.index (by omega) (budget lo hi).1 rfl
        have reach (i : Nat) (lt : i < n.toNat) : flt64 (lane 64 s.r.v8 0) (distance i) = false := by
          apply (budget lo hi).2
          have w : n.toNat ≤ want.toNat := by
            unfold n; split
            · exact Nat.le_refl _
            · rename_i neg; simp only [BitVec.ult, decide_eq_true_eq] at neg; omega
          simp only [want, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            show (1#32).toNat = 1 from rfl] at w
          have := (budget lo hi).1
          omega
        refine choose ?_ ?_
        · exact .scan (ordinary _)
        · intro guard
          simp only [Bool.or_eq_false_iff] at guard
          obtain ⟨⟨⟨⟨⟨⟨⟨mem, low⟩, high⟩, _⟩, rows⟩, table⟩, sep⟩, apartRows⟩ := guard
          simp only [BitVec.ult, decide_eq_false_iff_not, show (0x10000#64).toNat = 65536 from rfl,
            show (96#64).toNat = 96 from rfl] at mem low high
          have hf : (s.r.sp - 96#64).toNat + 16 ≤ (s.m.size <<< 16).toNat := by bv_omega
          have insideFrame := near (a := s.r.sp - 96#64) (k := 0) (n := 16) (m := s.m) (by omega) (by decide)
          have sp : s.c.sp + 0xffffffffffffffa0#64 = s.r.sp - 96#64 := by rw [pre.sp]; bv_omega
          have tableSafe : Span s.m (s.r.sp - 96#64) s.r.x20 24 40 :=
            span (lo := 24) (hi := 40#64) hf (by decide) (by change 40 ≤ _; omega) table sep
          have routeSafe : Span s.m (s.r.sp - 96#64) (s.r.x8 + s.r.x22) 0 (n.toNat * 32 + 8) := by
            rw [← cap.2.2]
            exact span (lo := 0#64) (hi := (n * 32#32 + 8#32).setWidth 64) hf (Nat.zero_le _) (by omega)
              rows (by simpa only [BitVec.add_zero] using apartRows)
          let rail := ld64 s.m (at' (s.r.x8 + s.r.x22))
          let t : St R := ⟨s.c, s.m, {s.r.out with
            bytes_ := s.m.size <<< 16,
            distance_ := f64_s 0#32, frame_ := s.r.sp - 96#64, limit_ := lane 64 s.r.v8 0,
            n_ := n, next_ := rail, size_ := size, start_ := s.r.x8 + s.r.x22, x23 := rail}⟩
          have cur : Cursor t := by
            refine ⟨rfl, by exact Nat.le_of_not_lt mem, ?_, ?_, hf, ?_, fun _ => rfl, reach, tableSafe, routeSafe,
              rfl, pre.pointer, rfl, small, cap.2.1, cap.1, Nat.zero_le _, rfl,
              fun _ => ⟨rfl, ?_, limit⟩, fun h => (h rfl).elim, rfl⟩
            · change inside s.m (s.c.sp + 0xffffffffffffffa0#64) 0 16 = true
              rw [sp]; exact insideFrame.1
            · change s.r.sp - 96#64 = frame s.c
              rw [frame, sp]; exact insideFrame.2.symm
            · change (s.r.sp - 96#64).toNat + 16 ≤ s.r.sp.toNat
              bv_omega
            · change f64_s 0#32 = lane 64 s.r.v10 0
              rw [dist]; rfl
          refine .scan ?_
          rcases walk _ t cur rfl with e | e <;> exact e
  · have bad := Bool.eq_false_iff.mpr first
    have invalid : (!inside s.m (s.r.x8 + s.r.x22) 0 8) = true := by rw [bad]; rfl
    unfold New.L60 Old.L60
    dsimp only [base, R.out]
    rw [ite_eq_left invalid, ite_eq_left invalid]
    exact .trap

end Route
