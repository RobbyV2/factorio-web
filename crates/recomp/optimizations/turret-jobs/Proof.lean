prelude
import Expected
import Accessed
import Twin
import Spec
import Guard

noncomputable section
open Rt Jobs Spec

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem gate_ok : Spec.gate := Bounds.gate

theorem unchanged_ok : Spec.unchanged := by
  intro s
  repeat' first | rfl | constructor

theorem synchronize_ok : Spec.synchronize := by
  intro s valid
  rw [(unchanged_ok s).2.1]
  dsimp only [Old.step, Old.Ldc]
  rw [valid]
  refine ⟨?_, rfl, rfl, rfl⟩
  first | exact Or.inl rfl | exact Or.inr rfl

theorem pads_ok : Spec.pads := by
  intro s
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [withoutHelper, New.step, Old.unwind_, unwind, bne, BEq.beq]
  split <;> split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all

theorem sameFinish_ok : Spec.sameFinish := by
  first
  | exact Or.inl (fun _ => rfl)
  | right
    intro s
    dsimp only [withoutHelper, New.step, Old.step, New.Lec, Old.Lec]
    iterate 3 (split; rfl)
    by_cases direct : (ld64 s.m (at' (ld64 s.m (at' (ld64 s.m (at' s.r.x20)))) + 16) == 0x34c55a8#64) = true
    · rw [ite_eq_left direct]
      have eq := eq_of_beq direct
      conv => lhs; arg 1; rw [eq]
      rfl
    · rw [ite_eq_right direct]
      rfl

theorem table_ok : Spec.tableFits := by
  intro m p last valid
  have lt := p.isLt
  have limit : p.toNat + 24 ≤ m.size.toNat * 65536 := by
    simp only [last, Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat, show (23 : U64).toNat = 23 by rfl] at valid
    omega
  have head : p ≠ 0 := by
    intro zero
    simp [last, zero] at valid
  have a := in_size (m := m) (a := p) (k := 0) (n := 8) (by omega) (by decide)
  exact ⟨head, a.2, a.1, (in_size (by omega) (by decide)).1, (in_size (by omega) (by decide)).1⟩

theorem restore_ok : Spec.epilogue := by
  intro s sp saved
  dsimp only [withoutHelper, New.step, Old.L104, sp, saved]
  split
  · rfl
  · have pair (p : U64) : ld128 s.m p = of64 (ld64 s.m p) (ld64 s.m (p+8)) := rfl
    rw [pair, lane_of64_0, lane_of64_1]
    rfl

theorem counts_ok : Spec.counts := by
  intro s
  have sub : (add64 s.r.x19 0xfffffffffffffff7#64 1#32).1 = s.r.x19 - 8 := by
    change s.r.x19 + 0xfffffffffffffff7#64 + 1#64 = _
    bv_omega
  have back (v : U32) : (v.setWidth 64).setWidth 32 = v := by
    simp [BitVec.setWidth_setWidth_of_le]
  refine ⟨?_, ?_, ?_, fun valid => ?_⟩
  · simp only [withoutHelper, New.step, New.L3c, prepareWith, sub, lane_of64_0, lane_of64_1] <;> rfl
  · rfl
  · simp only [withoutHelper, New.step, New.L84, advanceWith, back] <;> rfl
  · simp only [Old.step, Old.L3c, Old.L5c, Old.L84, width, prepareWith, launchWith, advanceWith,
      valid, Bool.not_true, Bool.false_eq_true, ite_false, back, lane_of64_0, lane_of64_1, sub]
    exact ⟨rfl, rfl, rfl⟩

theorem extend (f : Frame) (i : Nat) :
    submitted f (i+1) = submitted f i ++ [job f i] := by
  simp [submitted, List.range_succ]

theorem part (f : Frame) (i : Nat) (hi : i ≤ 8) : initial f (submitted f i) := by
  suffices h : ∀ k j : Nat, k + j = 8 → initial f (submitted f k) from h i (8-i) (by omega)
  intro k j
  induction j generalizing k with
  | zero =>
    intro eq
    have : k = 8 := by omega
    subst k
    exact ⟨[.join (.guest 0x2794c70) f.pool, .finish (.guest 0x34b9388) f.manager],
      by simp [completed, joined]⟩
  | succ j ih =>
    intro eq
    obtain ⟨rest, e⟩ := ih (k+1) (by omega)
    exact ⟨job f k :: rest, by simpa [extend, List.append_assoc] using e⟩

structure Args (f : Frame) (r : R) : Prop where
  list : r.x20 = f.list
  runner : r.x24 = f.r
  invoke : r.x26 = 0x34c8fc8
  destroy : r.x27 = 0x34c9018

def phase (f : Frame) (xs : List Event) (l : L) (s : St R) : Prop :=
  match l with
  | .L3c => xs = [] ∧ s.r.x19 = 8 ∧ s.r.x21 = 8 ∧ s.r.x25 = f.list ∧ s.r.x20 = f.list ∧ s.r.x24 = f.r
  | .L5c => xs = submitted f 0 ∧ s.r.x21 = 8 ∧ s.r.x20 = f.list ∧ s.r.x24 = f.r
  | .L94 => xs = submitted f s.r.x25.toNat ∧ s.r.x25.toNat < 8 ∧ s.r.x21 = 8 ∧ Args f s.r
  | .L84 => xs = submitted f (s.r.x25.toNat + 1) ∧ s.r.x25.toNat < 8 ∧ s.r.x21 = 8 ∧ Args f s.r
  | .Ldc => xs = submitted f 8 ∧ s.r.x21 = 8 ∧ s.r.x20 = f.list ∧ s.r.x24 = f.r
  | .Lec => xs = joined f ∧ s.r.x21 = 8 ∧ s.r.x20 = f.list
  | .L104 => xs = completed f
  | .R124 | .R128 | .R14c => (initial f xs ∧ handler f s.m) ∧ s.c.sp = s.r.sp
  | _ => initial f xs ∧ handler f s.m

variable {σ : Type} {f : Frame} {release : Release σ} {xs : Log σ}
  {l : L} {s : St R} {root : Ctx} {m : Mem}

structure Ready (f : Frame) (release : Release σ) (xs : Log σ) (m : Mem) : Prop where
  kept : f.kept m
  intact : intact release xs m
  apart : ∀ j, held release xs j → Separate f j.ptr

structure Live (f : Frame) (release : Release σ) (xs : Log σ) (l : L) (s : St R) : Prop where
  ready : Ready f release xs s.m
  frame : s.r.sp = f.sp
  map : s.r.x23 = f.map
  size : s.r.x22 = 1
  context : match l with
    | .unwind_ | .unwind__1 => True
    | _ => s.c.sp = f.sp
  history : phase f (events xs) l s

def sound (f : Frame) (release : Release σ) : Step L R → Log σ → Prop
  | .goto l s, xs => Live f release xs l s
  | .ret _ m _, xs => events xs = completed f ∧ Ready f release xs m
  | .throw _ m, xs => initial f (events xs) ∧ Ready f release xs m
  | .trap, _ => True
  | .call g c m pad k, xs =>
    Ready f release xs m ∧ c.sp = f.sp ∧ supplied f release xs c m ∧
    (∀ w w' c' m',
      let ys : Log σ := ⟨w, g, c, m, Answer.throw w' c' m'⟩ :: xs
      Ready f release ys m' → (handler f m → handler f m') → sound f release (pad c' m') ys) ∧
    (∀ w w' c' m' v,
      let ys : Log σ := ⟨w, g, c, m, Answer.ret w' c' m' v⟩ :: xs
      Ready f release ys m' → c'.sp = c.sp → (handler f m → handler f m') →
      (g = .guest 0x23ebec0 → c.x30 = 0x34c8dbc → c.x0 = 24 → Fresh f release ys m' c'.x0) →
      sound f release (k c' m' v) ys)
  | _, _ => False

theorem carry {a : Visit σ} (h : Ready f release xs a.m) (ok : supplied f release xs a.c a.m)
    (law : preserved f release xs a m) : Ready f release (a :: xs) m := by
  have given (site : a.c.x30 = 0x34c8dd8) : Fresh f release xs a.m a.ptr := by
    simp only [supplied, site, BEq.rfl, ite_true] at ok
    exact ok.1
  refine ⟨law.1 h.kept, ?_, ?_⟩
  · intro j hj
    rcases hj.1 with old | ⟨rfl, site⟩
    · have prev := h.intact j old
      have now := law.2 j hj prev.1
      exact ⟨now.1, now.2.trans prev.2⟩
    · exact law.2 _ hj (given site).fits
  · intro j hj
    rcases hj.1 with old | ⟨rfl, site⟩
    · exact h.apart j old
    · exact (given site).apart

theorem follow (call : World σ) (t : Step L R) (xs : Log σ) (w : σ)
    (hist : inputs f release xs) (ok : sound f release t xs) (law : partners f release call t (w, xs)) :
    Leads (watch call) (fun z l s => inputs f release z.2 ∧ Live f release z.2 l s)
      (result f release) t (w, xs) := by
  induction t generalizing w xs with
  | call g c m pad k thrown returned =>
    obtain ⟨ready, ctx, site, bad, good⟩ := ok
    unfold Leads
    rw [Step.eval, watch]
    rw [partners] at law
    cases e : call w g c m with
    | trap => trivial
    | throw w' c' m' =>
      rw [e] at law
      obtain ⟨saved, safe, rest⟩ := law
      exact thrown c' m' _ w' ⟨hist, ctx, ready.kept, ready.intact, site⟩
        (bad w w' c' m' (carry ready site saved) safe) rest
    | ret w' c' m' v =>
      rw [e] at law
      obtain ⟨saved, sp, safe, fresh, rest⟩ := law
      exact returned c' m' v _ w' ⟨hist, ctx, ready.kept, ready.intact, site⟩
        (good w w' c' m' v (carry ready site saved) sp safe fresh) rest
  | goto => exact ⟨hist, ok⟩
  | ret | throw => exact ⟨hist, ok.1, ok.2.kept, ok.2.intact⟩
  | trap => trivial
  | _ => contradiction

def invariant (f : Frame) (release : Release σ) (call : World σ) (z : σ × Log σ) (l : L) (s : St R) : Prop :=
  (inputs f release z.2 ∧ Live f release z.2 l s) ∧ ∀ n, allowed f release call n (withoutHelper l s) z

theorem advance (call : World σ) (t : Step L R) (xs : Log σ) (w : σ)
    (hist : inputs f release xs) (ok : sound f release t xs)
    (law : ∀ n, allowed f release call n t (w, xs)) :
    Leads (watch call) (invariant f release call) (result f release) t (w, xs) := by
  have next := follow call t xs w hist ok (law 1).1
  unfold Leads at next ⊢
  cases e : t.eval (watch call) (w, xs) with
  | inr y => rw [e] at next; exact next
  | inl z =>
    obtain ⟨z, l, s⟩ := z
    rw [e] at next
    refine ⟨next, fun n => ?_⟩
    have h := (law (n+1)).2
    rw [e] at h
    exact h

theorem subrange {a b : U64} {n z : Nat} (apart' : Apart b z a n) (i : U64) (k : Nat)
    (e : i.toNat + k ≤ n) : Apart b z (a+i) k := by
  rcases apart' with ⟨lo, hi⟩
  unfold Apart
  have eq : i.toNat ≤ (b-a).toNat := by omega
  rw [show b - (a+i) = b - a - i by bv_omega, BitVec.toNat_sub_of_le eq]
  constructor <;> omega

theorem firstBytes {a b : U64} {n z : Nat} (h : Apart b z a n) (k : Nat) (e : k ≤ z) :
    Apart b k a n := ⟨h.1, Nat.le_trans (Nat.add_le_add_left e _) h.2⟩

theorem save {a : U64} {n w : Nat} (h : Ready f release xs m) (region : Clear f a n)
    (prior : ∀ j, held release xs j → disjoint (at' j.ptr) 24 a n)
    (i : U64) (k : Nat) (bound : i.toNat + k ≤ n) (v : BitVec w) :
    Ready f release xs (put m (a+i) k v) := by
  have away {b : U64} {z : Nat} (h : disjoint b z a n) : Apart b z (a+i) k := subrange h i k bound
  have r := away region.runner
  have t := away region.table
  refine ⟨⟨(ld32_far (r.within 24 4 (by decide))).trans h.kept.count,
    (ld64_far (r.within 8 8 (by decide))).trans h.kept.pool,
    (ld64_far (away region.tick)).trans h.kept.tick, (ld64_far (away region.list)).trans h.kept.manager,
    (ld64_far (away region.manager)).trans h.kept.table,
    (ld64_far (firstBytes t 8 (by decide))).trans h.kept.prepare,
    (ld64_far (t.within 8 8 (by decide))).trans h.kept.update,
    (ld64_far (t.within 16 8 (by decide))).trans h.kept.finish⟩, ?_, h.apart⟩
  intro j active
  have p := away (prior j active)
  refine ⟨(h.intact j active).1, ?_⟩
  unfold readJob
  rw [ld64_far (firstBytes p 8 (by decide)), ld64_far (p.within 8 8 (by decide)),
    ld32_far (p.within 16 4 (by decide))]
  exact (h.intact j active).2

theorem stack {w : Nat} (h : Ready f release xs m) (a : Room f root)
    (i : U64) (k : Nat) (v : BitVec w) (bound : i.toNat + k ≤ 128 := by decide) :
    Ready f release xs (put m (at' f.sp + i) k v) :=
  save h a.stack (fun j hj => (h.apart j hj).stack) i k bound v

theorem flag (h : Ready f release xs m) (a : Room f root) (v : U8) :
    Ready f release xs (st8 m (at' f.map + 2032) v) := by
  have write := save h a.flag (fun j hj => (h.apart j hj).flag) 0#64 1 (by decide) v
  rw [BitVec.add_zero] at write
  exact write

theorem readIndex (m : Mem) (a : U64) (v : U32) : ld32 (st32 m a v) a = v := by
  have b (i : U64) (hi : i.toNat < 4) :
      (st32 m a v).byte (a+i) = v.extractLsb' (8*i.toNat) 8 := by
    have e : a+i-a = i := by bv_omega
    rw [st32, byte_put (by rw [e]; exact hi), e]
  have b0 := b 0 (by decide)
  rw [show a + 0 = a by simp] at b0
  rw [ld32, b0, b 1 (by decide), b 2 (by decide), b 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', show (0 : U64).toNat = 0 by rfl, show (1 : U64).toNat = 1 by rfl, show (2 : U64).toNat = 2 by rfl, show (3 : U64).toNat = 3 by rfl]
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

def packageJob (f : Frame) (m : Mem) (p i : U64) :=
  let m := st128 m (at' f.sp + 16) (of64 0x34c9018 0x34c8fc8)
  let m := st64 m (at' p) f.list
  let m := st64 m (at' p + 8) 1
  let m := st32 m (at' p + 16) (i.setWidth 32)
  st64 m (at' f.sp) p

theorem package_ok {p : U64} (a : Separate f p) (m : Mem) (i : U64) :
    let mem := packageJob f m p i
    ld64 mem (at' f.sp) = p ∧ ld128 mem (at' f.sp + 16) = of64 0x34c9018 0x34c8fc8 ∧
    readJob mem p = ⟨f.list, 1, BitVec.ofNat 32 i.toNat⟩ := by
  have sep : Apart (at' p) 24 (at' f.sp) 128 := a.stack
  have word : Apart (at' p) 24 (at' f.sp) 8 := by
    simpa using subrange sep 0 8 (by decide)
  have flip : Apart (at' f.sp) 128 (at' p) 24 := by
    obtain ⟨lo, hi⟩ := sep
    constructor <;> bv_omega
  have pair := flip.within 16 16 (by decide)
  have start : Apart (at' f.sp + 16) 16 (at' p) 8 := by
    simpa using subrange pair 0 8 (by decide)
  have env : Apart (at' f.sp + 16) 16 (at' f.sp) 8 := by apart
  have left : Apart (at' p) 8 (at' p + 16) 4 := by apart
  have right : Apart (at' p + 8) 8 (at' p + 16) 4 := by apart
  have fields : Apart (at' p) 8 (at' p + 8) 8 := by apart
  dsimp only [packageJob]
  refine ⟨ld64_put, ?_, ?_⟩
  · rw [st64, ld128_far env, st32, ld128_far (subrange pair 16 4 (by decide)),
      st64, ld128_far (subrange pair 8 8 (by decide)), st64, ld128_far start, st128, ld128_put]
  · simp only [readJob, st64, ld64_far (firstBytes word 8 (by decide)),
      ld64_far (word.within 8 8 (by decide)), ld32_far (word.within 16 4 (by decide)), readIndex]
    rw [st32, ld64_far left, ld64_far right, ld64_far fields, ld64_put, ld64_put]
    rfl

theorem package_ready (a : Room f root) {p : U64} (h : Ready f release xs m)
    (fresh : Fresh f release xs m p) (i : U64) : Ready f release xs (packageJob f m p i) := by
  have first := stack h a 16 16 (of64 0x34c9018 0x34c8fc8)
  have list := save first fresh.clear fresh.prior 0#64 8 (by decide) f.list
  rw [BitVec.add_zero] at list
  have count := save list fresh.clear fresh.prior 8 8 (by decide) (1#64)
  have index := save count fresh.clear fresh.prior 16 4 (by decide) (i.setWidth 32)
  have write := stack index a 0#64 8 p
  rw [BitVec.add_zero] at write
  exact write

theorem checked {p : Prop} [Decidable p] {t : Step L R} (ok : sound f release t xs) :
    sound f release (if p then .trap else t) xs := by
  split
  · exact True.intro
  · exact ok

theorem prepare (h : Live f release xs .L3c s) : sound f release (withoutHelper .L3c s) xs := by
  obtain ⟨k, sp, map, n, ctx, hx⟩ := h
  obtain ⟨hist, one, len, list, ptr, runner⟩ := hx
  dsimp only [withoutHelper, New.step, New.L3c]
  rw [one, list, map, k.kept.manager, k.kept.tick, k.kept.table, k.kept.prepare]
  iterate 4 apply checked
  refine ⟨k, ctx, True.intro, ?_, ?_⟩
  · intro w w' c m ys km _
    refine ⟨?_, km⟩
    change initial f (events xs ++ [.prepare (.guest 0x34b91c0) f.manager f.tick 8])
    rw [hist]
    exact part f 0 (by decide)
  · intro w w' c m v ys km eq _ _
    refine ⟨km, sp, rfl, n, eq.trans ctx, ⟨?_, len, ptr, runner⟩⟩
    change events xs ++ [.prepare (.guest 0x34b91c0) f.manager f.tick 8] = _
    rw [hist]
    rfl

theorem launch (a : Room f root) (h : Live f release xs .L5c s) : sound f release (withoutHelper .L5c s) xs := by
  obtain ⟨k, sp, map, n, ctx, hx⟩ := h
  obtain ⟨hist, len, list, runner⟩ := hx
  dsimp only [withoutHelper, New.step, New.L5c]
  rw [map]
  apply checked
  exact ⟨flag k a 1, sp, rfl, n, ctx, ⟨hist, show 0 < 8 by decide, len, ⟨list, runner, rfl, rfl⟩⟩⟩

theorem nextIndex (h : Live f release xs .L84 s) : sound f release (withoutHelper .L84 s) xs := by
  obtain ⟨k, sp, map, n, ctx, hx⟩ := h
  obtain ⟨hist, bound, len, args⟩ := hx
  let i := ((s.r.x25.setWidth 32) + 1#32).setWidth 64
  have inc : i.toNat = s.r.x25.toNat + 1 := by
    simp only [i, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have cond : csub32 (((i.setWidth 32).setWidth 64).setWidth 32) 8 2 = true ↔ 8 ≤ i.toNat := by
    change (8#32).ule (((i.setWidth 32).setWidth 64).setWidth 32) = true ↔ _
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  dsimp only [withoutHelper, New.step, New.L84]
  split
  · rename_i e
    have ge := cond.mp e
    exact ⟨k, sp, map, n, ctx, ⟨hist.trans (congrArg (submitted f) (by omega)), len, args.list, args.runner⟩⟩
  · rename_i e
    have lt := Nat.lt_of_not_ge (mt cond.mpr e)
    exact ⟨k, sp, map, n, ctx, ⟨hist.trans (congrArg (submitted f) inc.symm), lt, len, ⟨args.list, args.runner, args.invoke, args.destroy⟩⟩⟩

theorem submit (a : Room f root) (h : Live f release xs .L94 s) : sound f release (withoutHelper .L94 s) xs := by
  obtain ⟨k, sp, map, n, ctx, hx⟩ := h
  obtain ⟨hist, bound, len, args⟩ := hx
  rw [(unchanged_ok s).1]
  dsimp only [Old.step, Old.L94]
  rw [sp, args.list, args.runner, args.invoke, args.destroy, n, k.kept.pool]
  iterate 2 apply checked
  refine ⟨stack k a 8 8 0#64, ctx, True.intro, ?_, ?_⟩
  · intro w w' c m ys km _
    exact ⟨(congrArg (initial f) hist).mpr (part f _ (Nat.le_of_lt bound)), km⟩
  intro w w' c m v ys km eq _ valid
  have fresh := valid rfl rfl rfl
  iterate 5 apply checked
  let i := s.r.x25
  let mem := packageJob f m c.x0 i
  have pack := package_ok fresh.apart m i
  have installed : handler f mem := by
    right
    let p := at' f.sp + 16
    have pair : of64 (ld64 mem p) (ld64 mem (p + 8)) = of64 0x34c9018 0x34c8fc8 := pack.2.1
    exact (lane_of64_0 _ _).symm.trans ((congrArg (fun z => lane 64 z 0) pair).trans (lane_of64_0 _ _))
  have past : events ys = submitted f i.toNat := hist
  have recorded : events ys ++ [.job (.guest 0x2a69498) (0#64 ||| f.pool) (f.sp + 0#64)
      (ld128 mem (at' (f.sp + 0#64) + 16)) (readJob mem (ld64 mem (at' (f.sp + 0#64))))] =
      submitted f (i.toNat+1) := by
    dsimp only [mem]
    rw [past, BitVec.add_zero, BitVec.zero_or, pack.1, pack.2.1, pack.2.2, extend]
    rfl
  refine ⟨package_ready a km fresh i, eq.trans ctx, ?_, ?_, ?_⟩
  · change Fresh f release ys mem (ld64 mem (at' (f.sp + 0#64))) ∧ _
    have ptr : ld64 mem (at' (f.sp + 0#64)) = c.x0 := by rw [BitVec.add_zero]; exact pack.1
    rw [ptr]
    exact ⟨⟨fresh.fits, fresh.clear, fresh.apart, fresh.prior⟩, rfl, rfl, rfl, ptr⟩
  · intro _ _ _ _ _ km' safe
    exact ⟨km', rfl, map, rfl, True.intro, ⟨(congrArg (initial f) recorded).mpr (part f _ bound), safe installed⟩⟩
  intro _ _ _ _ _ _ km' eq' safe _
  apply checked
  split
  · exact ⟨km', rfl, map, rfl, eq'.trans (eq.trans ctx), ⟨recorded, bound, len, ⟨rfl, rfl, rfl, rfl⟩⟩⟩
  rename_i nonzero
  have validHandler := safe installed
  rw [Or.resolve_left validHandler (by simpa using nonzero)]
  refine ⟨km', eq'.trans (eq.trans ctx), True.intro, ?_, ?_⟩
  · intro _ _ _ _ _ km'' clean
    exact ⟨km'', rfl, map, rfl, True.intro, ⟨(congrArg (initial f) recorded).mpr (part f _ bound), clean validHandler⟩⟩
  · intro _ _ _ _ _ _ km'' eq'' _ _
    exact ⟨km'', rfl, map, rfl, eq''.trans (eq'.trans (eq.trans ctx)), ⟨recorded, bound, len, ⟨rfl, rfl, rfl, rfl⟩⟩⟩

theorem joinJobs (a : Room f root) (h : Live f release xs .Ldc s) : sound f release (withoutHelper .Ldc s) xs := by
  obtain ⟨k, sp, map, n, ctx, hx⟩ := h
  obtain ⟨hist, len, list, runner⟩ := hx
  rw [(unchanged_ok s).2.1]
  dsimp only [Old.step, Old.Ldc]
  rw [n, map, runner, k.kept.pool]
  apply checked
  have joined' : events xs ++ [.join (.guest 0x2794c70) f.pool] = joined f := by rw [hist]; rfl
  refine ⟨k, ctx, True.intro, ?_, ?_⟩
  · intro _ _ _ _ _ km _
    exact ⟨(congrArg (initial f) joined').mpr ⟨[.finish (.guest 0x34b9388) f.manager], rfl⟩, km⟩
  intro _ _ _ _ _ _ km eq _ _
  apply checked
  exact ⟨flag km a 0, sp, rfl, rfl, eq.trans ctx, ⟨joined', len, list⟩⟩

theorem finish (h : Live f release xs .Lec s) : sound f release (withoutHelper .Lec s) xs := by
  obtain ⟨k, sp, map, n, ctx, hx⟩ := h
  obtain ⟨hist, len, list⟩ := hx
  dsimp only [withoutHelper, New.step]
  first | dsimp only [Old.Lec] | dsimp only [New.Lec]
  rw [len, list, k.kept.manager, k.kept.table, k.kept.finish]
  iterate 3 apply checked
  have done' : events xs ++ [.finish (.guest 0x34b9388) f.manager] = completed f := by rw [hist]; rfl
  refine ⟨k, ctx, True.intro, ?_, ?_⟩
  · intro _ _ _ _ _ km _
    exact ⟨(congrArg (initial f) done').mpr ⟨[], List.append_nil _⟩, km⟩
  · intro _ _ _ _ _ _ km eq _ _
    exact ⟨km, sp, map, n, eq.trans ctx, done'⟩

theorem remaining (a : Room f root) (h : Live f release xs l s) : sound f release (withoutHelper l s) xs := by
  have ⟨k, sp, map, n, ctx, hx⟩ := h
  cases l <;> try exact True.intro
  case L3c => exact prepare h
  case L5c => exact launch a h
  case L94 => exact submit a h
  case L84 => exact nextIndex h
  case Ldc => exact joinJobs a h
  case Lec => exact finish h
  case L104 =>
    dsimp only [withoutHelper, New.step, Old.L104]
    split
    · exact True.intro
    · exact ⟨hx, k⟩
  case unwind_ =>
    rw [(pads_ok s).1]
    unfold unwind
    split
    · exact ⟨k, sp, map, n, True.intro, hx⟩
    rename_i eq
    have same : s.c.sp = s.r.sp := by simpa using eq
    repeat' split
    all_goals first | exact ⟨k, sp, map, n, same.trans sp, ⟨hx, same⟩⟩ | exact ⟨k, sp, map, n, True.intro, hx⟩
  case unwind__1 => exact ⟨hx.1, k⟩
  case R124 | R128 | R14c =>
    have ⟨hist, same⟩ : (initial f (events xs) ∧ handler f s.m) ∧ s.c.sp = s.r.sp := hx
    exact ⟨k, same.trans sp, map, n, ctx, hist⟩
  case L124 | L144 | L14c =>
    refine ⟨k, ctx, True.intro, ?_, ?_⟩
    · intro _ _ _ _ _ km _; exact ⟨hx.1, km⟩
    · intro _ _ _ _ _ _ km eq safe _
      exact ⟨km, sp, map, n, by first | exact eq.trans ctx | trivial, ⟨hx.1, safe hx.2⟩⟩
  case L128 =>
    dsimp only [withoutHelper, New.step, Old.L128]
    rw [sp]
    split
    · exact True.intro
    split
    · exact ⟨k, rfl, map, n, ctx, hx⟩
    rename_i nonzero
    have clean : handler f s.m := hx.2
    rw [Or.resolve_left clean (by simpa using nonzero)]
    refine ⟨k, ctx, True.intro, ?_, ?_⟩
    · intro _ _ _ _ _ km safe
      exact ⟨km, rfl, map, n, True.intro, ⟨hx.1, safe clean⟩⟩
    · intro _ _ _ _ _ _ km eq safe _
      exact ⟨km, rfl, map, n, eq.trans ctx, ⟨hx.1, safe clean⟩⟩

theorem beginJobs (c : Ctx) (m : Mem) (sel : Bounds.chosen c m = true)
    (a : Room (start c m) c) : sound (start c m) release (New.entry c m) [] := by
  obtain ⟨entry, len⟩ := Bounds.selected c m sel
  obtain ⟨_, _, _, prep, update, finish⟩ := Bounds.target c m sel
  rw [entry]
  let f := start c m
  let saved := of64 c.x29 c.x30
  let mem := st128 m (at' f.sp + 32) saved
  have k : Ready f release [] m :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, prep, update, finish⟩, fun _ h => False.elim h, fun _ h => False.elim h⟩
  have kept : Ready f release [] mem := stack k a 32 16 saved
  have pair := subrange a.pair 32 16 (by decide)
  have size : ld64 mem (at' c.x1 + 8) = 1 := (ld64_far (pair.within 8 8 (by decide))).trans len
  have list : ld64 mem (at' c.x1) = f.list := ld64_far (firstBytes pair 8 (by decide))
  have ref : ld64 mem (at' c.x0) = f.r := ld64_far (subrange a.ref 32 16 (by decide))
  have map : ld64 mem (at' f.r) = f.map := ld64_far (firstBytes (subrange a.stack.runner 32 16 (by decide)) 8 (by decide))
  dsimp only [Old.entry]
  iterate 5 apply checked
  change ld64 (st128 m (at' (c.sp - 128#64) + 32) (of64 c.x29 c.x30)) (at' c.x1 + 8) = 1 at size
  rw [size]
  refine ⟨kept, rfl, ?_, rfl, rfl, ⟨rfl, rfl, rfl, ?_, list, ref⟩⟩
  · change ld64 mem (at' (ld64 mem (at' c.x0))) = f.map
    rw [ref, map]
  · change 0#64 ||| ld64 mem (at' c.x1) = f.list
    rw [BitVec.zero_or, list]

theorem schedule_ok : Spec.schedule := by
  intro c m sel f a σ call w release law x run
  apply Runs.inv run (I := invariant f release call)
  · intro ⟨w, xs⟩ l s h
    exact advance call _ xs w h.1.1 (remaining a h.1.2) h.2
  · exact advance call _ _ _ True.intro (beginJobs c m sel a) law

def project : ((σ × Log σ) × L × St R ⊕ Final (σ × Log σ) L R) → (σ × L × St R ⊕ Final σ L R)
  | .inl ((w, _), l, s) => .inl (w, l, s)
  | .inr y => .inr (erase y)

theorem evaluated (call : World σ) (t : Step L R) (w : σ) (xs : Log σ) :
    project (t.eval (watch call) (w, xs)) = t.eval call w := by
  induction t generalizing w xs with
  | call g c m pad k thrown returned =>
    simp only [Step.eval, watch]
    cases call w g c m with
    | trap => rfl
    | throw w' c' m' => exact thrown c' m' w' _
    | ret w' c' m' v => exact returned c' m' v w' _
  | tail g c m =>
    simp only [Step.eval, watch]
    cases call w g c m <;> rfl
  | _ => rfl

theorem replay {call : World σ} {x : Final σ L R} (n : Nat) (t : Step L R) (w : σ)
    (xs : Log σ) (run' : run call withoutHelper n t w = some x) :
    ∃ y, run (watch call) withoutHelper n t (w, xs) = some y ∧ erase y = x := by
  induction n generalizing t w xs with
  | zero => cases run'
  | succ n ih =>
    rw [run, ← evaluated call t w xs] at run'
    rw [run]
    cases e : t.eval (watch call) (w, xs) with
    | inr y =>
      rw [e] at run'
      exact ⟨y, rfl, Option.some.inj run'⟩
    | inl z =>
      obtain ⟨⟨w', ys⟩, l, s⟩ := z
      rw [e] at run'
      exact ih (withoutHelper l s) w' ys run'

theorem observed_ok (verified : Spec.schedule) : Spec.observed := by
  intro c m sel f a σ call w release law x original
  obtain ⟨n, h⟩ := original
  obtain ⟨y, visit, eq⟩ := replay n _ _ [] h
  exact ⟨y, ⟨n, visit⟩, eq, verified c m sel a call w release law y ⟨n, visit⟩⟩

theorem Proof.same : Spec.same :=
  ⟨gate_ok, Bounds.settings, Bounds.target, table_ok, counts_ok, unchanged_ok,
    synchronize_ok, sameFinish_ok, restore_ok, pads_ok, schedule_ok, observed_ok schedule_ok⟩

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
