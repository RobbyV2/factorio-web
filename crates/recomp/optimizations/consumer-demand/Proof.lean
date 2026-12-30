prelude
import Expected
import Accessed
import Spec
import Twin
import Near
noncomputable section
open Rt
namespace Demand

def scalar (b : Bool) : L := if b then .L2dc else .L150
def fast (b : Bool) : L := if b then .L2cc_1 else .L140_1
def start (b : Bool) : L := if b then .L2cc else .L140
def install (b : Bool) (s : St R) : St R :=
  { s with r := { s.r with used_ := lane 64 s.r.v4 0, limit_ := if b then lane 64 s.r.v5 0 else s.r.limit_ } }

abbrev Row := U64 × U64
def floor0 (x : U64) := if flt64 x 0 then 0 else x
def take (b : Bool) (lim x : U64) := if b then (if flt64 x lim then x else lim) else x
def row (b plain : Bool) (used lim : U64) (p : V128) : Row :=
  let sub := if plain then minus64 else fsub64
  let r := floor0 (sub (lane 64 p 0) used)
  (r, take b lim (sub (lane 64 p 1) r))

theorem sub_near (x y : U64) : Near (minus64 x y) (fsub64 x y) := by
  unfold Near minus64 fsub64 lift2 Fmt.plain Fmt.sub Fmt.orNaN
  dsimp only
  cases Fmt.D.sub? x.toNat y.toNat
  · exact .inr ⟨plain_nan .., helper_nan ..⟩
  · exact .inl rfl

theorem lt_nan {x : U64} (h : nan64 x = true) (y : U64) : flt64 x y = false := by
  unfold nan64 at h
  simp only [flt64, Fmt.lt, h, Bool.not_true, Bool.false_and]

theorem sub_nan {y : U64} (x : U64) (h : nan64 y = true) : nan64 (minus64 x y) = true := by
  unfold nan64 at h
  unfold minus64 lift2 Fmt.plain Fmt.sub?
  dsimp only
  rw [ite_eq_left h]
  exact plain_nan ..

theorem self_eq (x : U64) : feq64 x x = !nan64 x := by
  simp [feq64, Fmt.eq, nan64]

-- Limiting a NaN can hide it from the sum, so the limited loop also checks the value stored.
theorem exact_row {b : Bool} {u l : U64} {p : V128}
    (r : b = true → nan64 (row b true u l p).1 = false) (w : nan64 (row b true u l p).2 = false) :
    row b true u l p = row b false u l p := by
  simp only [row, ite_true, Bool.false_eq_true, ite_false] at *
  have h : nan64 (floor0 (minus64 (lane 64 p 0) u)) = false := by
    cases b
    · cases e : nan64 (floor0 (minus64 (lane 64 p 0) u))
      · rfl
      · simp only [take, Bool.false_eq_true, ite_false, sub_nan _ e, Bool.true_eq_false] at w
    · exact r rfl
  have eq : minus64 (lane 64 p 0) u = fsub64 (lane 64 p 0) u := by
    apply Or.resolve_right (sub_near _ _)
    intro g
    simp only [floor0, lt_nan g.1, Bool.false_eq_true, ite_false, g.1, Bool.true_eq_false] at h
  rw [eq] at w ⊢
  rcases sub_near (lane 64 p 1) (floor0 (fsub64 (lane 64 p 0) u)) with e | ⟨x, y⟩
  · rw [e]
  · cases b
    · simp only [take, Bool.false_eq_true, ite_false, x, Bool.true_eq_false] at w
    · simp only [take, ite_true, lt_nan x, lt_nan y, Bool.false_eq_true, ite_false]

structure Four where
  a : Row
  b : Row
  c : Row
  d : Row

def rows (b plain : Bool) (s : St R) : Four :=
  let get := fun k => row b plain (lane 64 s.r.v4 0) (lane 64 s.r.v5 0) (ld128 s.m (s.r.x11 + k))
  ⟨get 32, get 96, get 160, get 224⟩

def total (add : U64 → U64 → U64) (x : U64) (q : Four) :=
  add (add (add (add x q.a.2) q.b.2) q.c.2) q.d.2

def valid (b : Bool) (sum : U64) (q : Four) : Bool :=
  if b then feq64 sum sum && feq64 q.a.1 q.a.1 && feq64 q.b.1 q.b.1 && feq64 q.c.1 q.c.1 && feq64 q.d.1 q.d.1
  else feq64 sum sum

theorem congrFour {a b c d i j k l : Row} (ea : a = i) (eb : b = j) (ec : c = k) (ed : d = l) :
    Four.mk a b c d = Four.mk i j k l := by rw [ea, eb, ec, ed]

theorem exact_four (b : Bool) (s : St R) (x : U64)
    (h : valid b (total plus64 x (rows b true s)) (rows b true s) = true) :
    rows b true s = rows b false s ∧ total plus64 x (rows b true s) = total fadd64 x (rows b false s) := by
  have g : nan64 (total plus64 x (rows b true s)) = false := by
    cases b <;> simp only [valid, self_eq, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at h
    · exact h
    · exact h.1.1.1.1
  have hr : b = true → nan64 (rows b true s).a.1 = false ∧ nan64 (rows b true s).b.1 = false ∧
      nan64 (rows b true s).c.1 = false ∧ nan64 (rows b true s).d.1 = false := by
    intro e
    have z := h
    simp only [valid, e, self_eq, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at z
    exact ⟨z.1.1.1.2, z.1.1.2, z.1.2, z.2⟩
  unfold total at g ⊢
  obtain ⟨d, p, wd⟩ := add_exact g
  obtain ⟨c, p, wc⟩ := add_exact p
  obtain ⟨j, p, wb⟩ := add_exact p
  obtain ⟨a, _, wa⟩ := add_exact p
  have e : rows b true s = rows b false s :=
    congrFour (exact_row (fun z => (hr z).1) wa) (exact_row (fun z => (hr z).2.1) wb)
      (exact_row (fun z => (hr z).2.2.1) wc) (exact_row (fun z => (hr z).2.2.2) wd)
  exact ⟨e, by rw [d, c, j, a, e]⟩

def update (s : St R) (q : Four) (sum : U64) : St R :=
  let x := s.r.x11
  let m := st64 s.m (x + 32) q.a.1
  let m := st64 m (x + 96) q.b.1
  let m := st64 m (x + 160) q.c.1
  let m := st64 m (x + 224) q.d.1
  ⟨s.c, m, { s.r with x11 := x + 256, v3 := of64 sum 0 }⟩

def batch (b : Bool) (s : St R) :=
  let q := rows b false s
  update s q (total fadd64 (lane 64 s.r.v3 0) q)

def clear (r : R) : Prop := r.v1 = 0 ∧ r.used_ = 0 ∧ r.limit_ = 0
abbrev ready (s : St R) := clear s.r
def fits (s : St R) : Prop :=
  s.r.x11.toNat < s.r.x12.toNat ∧ s.r.x12.toNat ≤ (s.m.size <<< 16).toNat

theorem ahead {s : St R} (f : fits s) (e : BitVec.ult 256#64 (s.r.x12 - s.r.x11) = true) :
    s.r.x11.toNat + 256 < s.r.x12.toNat := by
  rw [BitVec.ult, decide_eq_true_eq, sub_ge (Nat.le_of_lt f.1)] at e
  change 256 < _ at e
  omega

theorem inside_st (m : Mem) (p v x : U64) (k n : Nat) : inside (st64 m p v) x k n = inside m x k n := rfl
theorem zero : f64_s 0#32 = 0#64 := by decide +kernel
section
attribute [local irreducible] plus64 minus64 flt64 feq64 fle64 ld128 lane

theorem jump (s : St R) (h : ready s) (f : fits s) (b : Bool) :
    New.step (fast b) (install b s) = .goto (scalar b) s ∨
    (s.r.x11.toNat + 256 < s.r.x12.toNat ∧ New.step (fast b) (install b s) = .goto (fast b) (install b (batch b s))) := by
  have rollback : { s.r with used_ := 0, limit_ := 0 } = s.r := by
    calc
      _ = { s.r with limit_ := 0 } := by rw [← h.2.1]
      _ = s.r := by rw [← h.2.2]
  have back : { s.r with used_ := 0 } = s.r := by rw [← h.2.1]
  cases w : BitVec.ult 256#64 (s.r.x12 - s.r.x11)
  · left
    cases b <;> simp only [fast, scalar, install, ite_true, Bool.false_eq_true, ite_false, New.step,
      New.L140_1, New.L2cc_1, w, rollback, back]
  have p := ahead f w
  have g := Nat.lt_of_lt_of_le p f.2
  have pos (k n : Nat) (h : k + n ≤ 256 ∧ 0 < n) : inside s.m s.r.x11 k n = true :=
    (near (by omega) h.2).1
  have id := (near (m := s.m) (a := s.r.x11) (k := 32) (n := 16) (by omega) (by decide)).2
  let q := rows b true s
  let x := lane 64 s.r.v3 0
  have eq : New.step (fast b) (install b s) =
      if !(valid b (total plus64 x q) q) then .goto (scalar b) s
      else .goto (fast b) (install b (update s q (total plus64 x q))) := by
    dsimp only [q, x]
    cases b <;> simp (disch := decide) only [fast, scalar, install, ite_true, Bool.false_eq_true, ite_false,
      New.step, New.L140_1, New.L2cc_1, w, rollback, back, inside_st, pos, Bool.not_true, id, zero] <;> rfl
  rw [eq]
  cases check : valid b (total plus64 x q) q
  · exact .inl rfl
  · obtain ⟨a, d⟩ := exact_four b s x check
    right
    refine ⟨p, ?_⟩
    change Step.goto _ (install b (update s (rows b true s) (total plus64 x (rows b true s)))) = _
    rw [d, a]
    rfl

end

variable {σ : Type} {call : World σ} {w : σ} {b : Bool} {s : St R} {t : Step L R}

-- The remaining scalar iteration overwrites the registers that the batch leaves untouched.
def AtRow (call : World σ) (w : σ) (t : Step L R) (b : Bool) (s : St R) : Prop :=
  ∃ n a, Comes call Old.step n t w w (scalar b) a ∧ Old.step (scalar b) a = Old.step (scalar b) s

def advance (s : St R) (a x sum : U64) (v : Row) : St R :=
  ⟨s.c, st64 s.m a v.1, { s.r with x11 := x, v3 := of64 (fadd64 sum v.2) 0 }⟩

theorem low (m : Mem) (p : U64) : lane 64 (ld128 m p) 0 = ld64 m p := lane_of64_0 _ _
theorem high (m : Mem) (p : U64) : lane 64 (ld128 m (p + 32)) 1 = ld64 m (p + 40) := by
  change lane 64 (of64 _ (ld64 m (p + 32 + 8))) 1 = _
  rw [lane_of64_1, BitVec.add_assoc]
  rfl

def temps (b : Bool) (s : St R) (v w : V128) :=
  {s with r := if b then { s.r with v6 := v, v7 := w } else { s.r with v5 := v, v6 := w }}

theorem ignore_temps (b : Bool) (s : St R) (v w : V128) :
    Old.step (scalar b) (temps b s v w) = Old.step (scalar b) s := by cases b <;> rfl

theorem less (x y : U64) : cfcmp64 x y 4 = flt64 x y := rfl
theorem lane_zero : lane 64 (0 : V128) 0 = (0 : U64) := by decide
theorem AtRow.next (p : AtRow call w t b s) (h : ready s) (i : s.r.x12.toNat ≤ (s.m.size <<< 16).toNat)
    (e : s.r.x11.toNat + 64 < s.r.x12.toNat) {a x sum : U64} {q : V128}
    (ha : s.r.x11 + 32 = a) (hx : s.r.x11 + 64 = x)
    (hz : lane 64 s.r.v3 0 = sum) (hp : ld128 s.m a = q) :
    AtRow call w t b (advance s a x sum (row b false (lane 64 s.r.v4 0) (lane 64 s.r.v5 0) q)) := by
  obtain ⟨n, y, come, eq⟩ := p
  suffices ∃ v u, Old.step (scalar b) s = .goto (scalar b)
      (temps b (advance s a x sum (row b false (lane 64 s.r.v4 0) (lane 64 s.r.v5 0) q)) v u) by
    obtain ⟨v, u, g⟩ := this
    exact ⟨_, _, come.goto (k := 0) (by rw [eq, g]; rfl), ignore_temps _ _ _ _⟩
  subst a x sum q
  have p := near (m := s.m) (a := s.r.x11) (k := 32) (n := 8) (by omega) (by decide)
  have u := (near (m := s.m) (a := s.r.x11) (k := 40) (n := 8) (by omega) (by decide)).1
  have go : csub64 (s.r.x11 + 64#64) s.r.x12 1 = true := by
    simpa using (show s.r.x11 + 64 ≠ s.r.x12 by bv_omega)
  cases b <;> simp only [scalar, ite_true, Bool.false_eq_true, ite_false, Old.step, Old.L150, Old.L2dc,
    p.1, p.2, u, go, Bool.not_true, lane_of64_0, row, low, high, h.1, less, floor0, take, temps, advance, lane_zero]
  all_goals exact ⟨_, _, rfl⟩

set_option maxHeartbeats 1000000 in
theorem AtRow.four (p : AtRow call w t b s) (h : ready s) (f : fits s)
    (e : s.r.x11.toNat + 256 < s.r.x12.toNat) : AtRow call w t b (batch b s) := by
  let x := s.r.x11
  have more (k : U64) (hk : k.toNat ≤ 192) : (x + k).toNat + 64 < s.r.x12.toNat := by
    dsimp only [x]
    bv_omega
  have p1 := p.next h f.2 (by omega) rfl rfl rfl rfl
  have p2 := p1.next h f.2 (more 64 (by decide)) (a := x + 96) (x := x + 128) (q := ld128 s.m (x + 96))
    (by change x + 64 + 32 = _; bv_omega) (by change x + 64 + 64 = _; bv_omega) (lane_of64_0 ..)
    (ld128_far (by change Apart (x + 96) 16 (x + 32) 8; apart))
  have p3 := p2.next h f.2 (more 128 (by decide)) (a := x + 160) (x := x + 192) (q := ld128 s.m (x + 160))
    (by change x + 128 + 32 = _; bv_omega) (by change x + 128 + 64 = _; bv_omega) (lane_of64_0 ..)
    (Eq.trans (ld128_far (by change Apart (x + 160) 16 (x + 96) 8; apart))
      (ld128_far (by change Apart (x + 160) 16 (x + 32) 8; apart)))
  exact p3.next h f.2 (more 192 (by decide)) (a := x + 224) (x := x + 256) (q := ld128 s.m (x + 224))
    (by change x + 192 + 32 = _; bv_omega) (by change x + 192 + 64 = _; bv_omega) (lane_of64_0 ..)
    (Eq.trans (ld128_far (by change Apart (x + 224) 16 (x + 160) 8; apart))
      (Eq.trans (ld128_far (by change Apart (x + 224) 16 (x + 96) 8; apart))
        (ld128_far (by change Apart (x + 224) 16 (x + 32) 8; apart))))

def inner : L → Bool | .L140_1 | .L2cc_1 => true | _ => false
def clean (l : L) (r : R) := inner l = false ∧ clear r
abbrev I (l : L) (s : St R) := clean l s.r

set_option maxHeartbeats 700000 in
theorem keeps (w : σ) (l : L) (s : St R) (h : ready s) :
    Leads call (fun _ l s => clean l s.r) (fun _ => True) (Old.step l s) w := by
  cases l
  all_goals
    leads
    all_goals exact ⟨rfl, h⟩

theorem entry (w : σ) (c : Ctx) (m : Mem) : Leads call (fun _ l s => clean l s.r) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem loop {l : L} {z : St R} (n : Nat) :
    ∀ {s : St R}, s.r.x12.toNat - s.r.x11.toNat = n → ready s → fits s →
    AtRow call w (Old.step l z) b s →
    ∀ {k}, Comes call New.step k (New.step l z) w w (fast b) (install b s) →
    Meet call Old.step New.step I l z w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s g h f p k q
    rcases jump s h f b with back | ⟨e, step⟩
    · obtain ⟨_, a, x, eq⟩ := p
      have endEq : Old.step (scalar b) a = New.step (scalar b) s :=
        eq.trans (by cases b <;> rfl)
      have y := q.goto (k := 0) (l' := scalar b) (s' := s) (w'' := w) (by rw [back]; rfl)
      cases u : (Old.step (scalar b) s).eval call w with
      | inr fin =>
        exact .done (x.runs (Runs.now (by rw [eq, u]))) (y.runs (Runs.now (by rw [← endEq, eq, u])))
      | inl v =>
        obtain ⟨w', l', s'⟩ := v
        exact .again (w' := w') (x.goto (k := 0) (by rw [eq]; exact u)) (y.goto (k := 0) (by rw [← endEq, eq]; exact u)) ((keeps w _ _ h).next u)
    · have small : s.r.x12.toNat - (s.r.x11 + 256).toNat < n := by bv_omega
      have fit : fits (batch b s) := ⟨by change (s.r.x11 + 256).toNat < s.r.x12.toNat; bv_omega, f.2⟩
      exact ih _ small (s := batch b s) rfl h fit (p.four h f e) (q.goto (k := 0) (by rw [step]; rfl))

def inputs (s : St R) :=
  {s with r := {s.r with v3 := of64 0 0, x11 := ld64 s.m (at' s.r.x1 + 40), x12 := ld64 s.m (at' s.r.x1 + 48)}}

theorem guarded (b : Bool) (s : St R) : Old.step (start b) s = New.step (start b) s ∨
    (fits (inputs s) ∧ Old.step (start b) s = .goto (scalar b) (inputs s) ∧
      New.step (start b) s = .goto (fast b) (install b (inputs s))) := by
  cases b <;> simp only [start, Old.step, New.step, Old.L140, Old.L2cc, New.L140, New.L2cc,
    ite_true, Bool.false_eq_true, ite_false]
  all_goals
    repeat' first | exact .inl rfl | split
    rename_i g
    have a := (Bool.and_eq_true _ _).mp g
    exact .inr ⟨⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp a.1).1, of_decide_eq_true a.2⟩, rfl, rfl⟩

theorem at_start (b : Bool) (w : σ) (s : St R) (h : ready s) :
    Meet call Old.step New.step I (start b) s w := by
  rcases guarded b s with eq | ⟨f, x, y⟩
  · exact .same eq fun _ _ _ e => (keeps w _ _ h).next e
  · exact loop (s := inputs s) (b := b) _ rfl h f ⟨0, _, by rw [x]; rfl, rfl⟩ (k := 0) (by rw [y]; rfl)

theorem meets (w : σ) (l : L) (s : St R) (h : I l s) : Meet call Old.step New.step I l s w := by
  by_cases x : l = .L140
  · subst x; exact at_start false w s h.2
  by_cases y : l = .L2cc
  · subst y; exact at_start true w s h.2
  refine .same ?_ fun _ _ _ e => (keeps w _ _ h.2).next e
  cases l <;> first | rfl | contradiction | exact absurd h.1 (by decide)
end Demand

theorem Proof.same : Spec.same := fun _call w c m f =>
  twins Demand.I Demand.meets (fun _ _ _ e => (Demand.entry w c m).next e) f

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
