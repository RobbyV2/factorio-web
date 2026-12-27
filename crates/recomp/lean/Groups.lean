import Rt

namespace Groups
open Rt

inductive Width where
  | b8 | b16 | b32 | b64 | b128
  deriving DecidableEq

def Width.bits : Width → Nat
  | .b8 => 8 | .b16 => 16 | .b32 => 32 | .b64 => 64 | .b128 => 128

def Width.load (w : Width) : Mem → U64 → BitVec w.bits :=
  match w with
  | .b8 => ld8 | .b16 => ld16 | .b32 => ld32 | .b64 => ld64 | .b128 => ld128

def Width.store (w : Width) : Mem → U64 → BitVec w.bits → Mem :=
  match w with
  | .b8 => st8 | .b16 => st16 | .b32 => st32 | .b64 => st64 | .b128 => st128

inductive Event where
  | bound (endByte : Nat)
  | read (w : Width) (a : U64) (v : BitVec w.bits)
  | write (w : Width) (a : U64) (v : BitVec w.bits)
  deriving DecidableEq

-- Stores stay private until every check succeeds. A later load sees earlier stores, including partial overlaps.
def replay : List Event → Mem → Option Mem
  | [], m => some m
  | .bound e :: t, m => if e ≤ m.pages.toNat * 65536 then replay t m else none
  | .read w a v :: t, m => if w.load m a = v then replay t m else none
  | .write w a v :: t, m => replay t (w.store m a v)

theorem replay_append (a b : List Event) (m : Mem) :
    replay (a ++ b) m = (replay a m).bind (replay b) := by
  induction a generalizing m with
  | nil => rfl
  | cons e a ih =>
    cases e <;> simp only [List.cons_append, replay, ih] <;> split <;> rfl

-- A write invalidates any check of any byte it may change. Keep the two halves of ld128 separate.
def clear8 (a b : U64) (n : Nat) : Bool :=
  (List.range 8).all fun i => decide (n ≤ (a + BitVec.ofNat 64 i - b).toNat)

def Event.survives (b : U64) (n : Nat) : Event → Bool
  | .bound _ => true
  | .read w a _ => clear8 a b n && (decide (w.bits ≤ 64) || clear8 (a + 8) b n)
  | .write .. => false

def Event.valid (m : Mem) : Event → Prop
  | .bound e => e ≤ m.pages.toNat * 65536
  | .read w a v => w.load m a = v
  | .write .. => False

theorem clear8_byte {a b : U64} {n len : Nat} (m : Mem) (v : BitVec len) (h : clear8 a b n = true)
    (i : Nat) (hi : i < 8) :
    (put m b n v).byte (a + BitVec.ofNat 64 i) = m.byte (a + BitVec.ofNat 64 i) := by
  have ge := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  exact ite_eq_right (Nat.not_lt_of_ge ge)

theorem load_clear {a b : U64} {n len : Nat} (m : Mem) (v : BitVec len) (w : Width)
    (lo : clear8 a b n = true) (hi : w.bits ≤ 64 ∨ clear8 (a + 8) b n = true) :
    w.load (put m b n v) a = w.load m a := by
  have first := clear8_byte m v lo
  have first0 := first 0 (by decide)
  simp only [BitVec.add_zero] at first0
  have eight : ∀ x, clear8 x b n = true → ld64 (put m b n v) x = ld64 m x := by
    intro x h
    have e := clear8_byte m v h
    have z := e 0 (by decide)
    simp only [BitVec.add_zero] at z
    unfold ld64
    simp only [z, BitVec.ofNat_eq_ofNat, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide)]
  cases w with
  | b8 => exact first0
  | b16 => change ld16 _ a = ld16 _ a; simp only [ld16, first0, BitVec.ofNat_eq_ofNat, first 1 (by decide)]
  | b32 => change ld32 _ a = ld32 _ a; simp only [ld32, first0, BitVec.ofNat_eq_ofNat, first 1 (by decide), first 2 (by decide), first 3 (by decide)]
  | b64 => exact eight a lo
  | b128 => change ld128 _ a = ld128 _ a; unfold ld128; rw [eight a lo, eight _ (hi.resolve_left (by decide))]

theorem survives_write {e : Event} {m : Mem} (w : Width) (b : U64) (v : BitVec w.bits)
    (h : e.valid m) (s : e.survives b (w.bits / 8) = true) : e.valid (w.store m b v) := by
  cases e with
  | bound => cases w <;> exact h
  | write => contradiction
  | read k a x =>
    simp only [Event.survives, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s
    have g := load_clear m v k s.1 s.2
    cases w <;> exact g.trans h

def compact : List Event → List Event → List Event
  | [], _ => []
  | .write w a v :: t, seen =>
    .write w a v :: compact t (seen.filter (Event.survives a (w.bits / 8)))
  | e :: t, seen => if e ∈ seen then compact t seen else e :: compact t (e :: seen)

theorem compact_ok (t seen : List Event) (m : Mem) (h : ∀ e ∈ seen, e.valid m) :
    replay (compact t seen) m = replay t m := by
  induction t generalizing seen m with
  | nil => rfl
  | cons e t ih =>
    cases e with
    | write w a v =>
      rw [compact, replay, replay]
      apply ih
      intro e he
      obtain ⟨mem, valid⟩ := List.mem_filter.mp he
      exact survives_write w a v (h e mem) valid
    | bound _ | read _ _ _ =>
      rw [compact] <;> try { intros; contradiction }
      split
      · next k =>
        have he := h _ k
        simp only [Event.valid] at he
        rw [replay, ite_eq_left he, ih _ _ h]
      · simp only [replay]
        split
        · next k => exact ih _ _ (List.forall_mem_cons.mpr ⟨k, h⟩)
        · rfl

inductive Next (L R : Type) where
  | jump (l : L) (c : Ctx) (r : R)
  | ret (c : Ctx) (v : V128)

variable {L R : Type}

def Next.step (m : Mem) : Next L R → Step L R
  | .jump l c r => .goto l ⟨c, m, r⟩
  | .ret c v => .ret c m v

-- No Mem argument reaches an expression except through a recorded operation or a rejected path.
inductive Block (L R : Type) where
  | stop
  | done (next : Next L R)
  | branch (test : Bool) (yes no : Block L R)
  | guard (endByte : Nat) (rest : Block L R)
  | read (w : Width) (a : U64) (rest : BitVec w.bits → Block L R)
  | write (w : Width) (a : U64) (v : BitVec w.bits) (rest : Block L R)

def Block.eval (fallback : Step L R) : Block L R → Mem → Step L R
  | .stop, _ => fallback
  | .done x, m => x.step m
  | .branch b yes no, m => if b then yes.eval fallback m else no.eval fallback m
  | .guard e rest, m => if !decide (e ≤ m.pages.toNat * 65536) then .trap else rest.eval fallback m
  | .read w a rest, m => (rest (w.load m a)).eval fallback m
  | .write w a v rest, m => rest.eval fallback (w.store m a v)

structure Record (α : Type) where
  log : List Event
  out : α
  mem : Mem

def Record.prepend {α : Type} (e : Event) (r : Record α) := { r with log := e :: r.log }

def Block.record : Block L R → Mem → Option (Record (Next L R))
  | .stop, _ => none
  | .done x, m => some ⟨[], x, m⟩
  | .branch b yes no, m => if b then yes.record m else no.record m
  | .guard e rest, m =>
    if !decide (e ≤ m.pages.toNat * 65536) then none else
      (rest.record m).map (Record.prepend (.bound e))
  | .read w a rest, m =>
    let v := w.load m a
    ((rest v).record m).map (Record.prepend (.read w a v))
  | .write w a v rest, m =>
    (rest.record (w.store m a v)).map (Record.prepend (.write w a v))

theorem Block.sound (p : Block L R) (fallback : Step L R) {m r} (h : p.record m = some r) {i o}
    (hr : replay r.log i = some o) : p.eval fallback i = r.out.step o := by
  induction p generalizing m r i with
  | stop => simp [record] at h
  | done =>
    simp only [record, Option.some.injEq] at h
    subst r
    simp only [replay, Option.some.injEq] at hr
    subst o
    rfl
  | branch b y n iy in' =>
    cases b <;> simp only [record, eval, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact in' h hr
    · exact iy h hr
  | guard e t ih =>
    simp only [record] at h
    split at h
    · contradiction
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Record.prepend, replay] at hr
    split at hr
    · next b =>
      simp only [eval, decide_eq_true b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih hs hr
    · contradiction
  | read w a k ih =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Record.prepend, replay] at hr
    split at hr
    · next b =>
      rw [eval, b]
      exact ih _ hs hr
    · contradiction
  | write w a v t ih =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih hs (i := w.store i a v) hr

structure Plan where
  L : Type
  R : Type
  start : Ctx → Block L R
  next : L → Ctx → R → Block L R

structure Update where
  plan : Plan
  entry : Ctx → Mem → Step plan.L plan.R
  step : plan.L → St plan.R → Step plan.L plan.R
  atEntry : ∀ c m, entry c m = (plan.start c).eval (entry c m) m
  atLabel : ∀ l c r m, step l ⟨c, m, r⟩ = (plan.next l c r).eval (step l ⟨c, m, r⟩) m

abbrev Result := Ctx × V128

def walk (u : Plan) : Nat → Block u.L u.R → Mem → Option (Record Result)
  | 0, _, _ => none
  | n+1, b, m =>
    (b.record m).bind fun r =>
    match r.out with
    | .ret c v => some ⟨r.log, (c, v), r.mem⟩
    | .jump l c s =>
      (walk u n (u.next l c s) r.mem).bind fun t =>
      some ⟨r.log ++ t.log, t.out, t.mem⟩

variable {σ : Type}

theorem walk_sound (u : Update) (world : World σ) (w : σ) {n b m r} (fallback : Step u.plan.L u.plan.R)
    (h : walk u.plan n b m = some r) {i o} (hr : replay r.log i = some o) :
    run world u.step n (b.eval fallback i) w = some (.ret w r.out.1 o r.out.2) := by
  induction n generalizing b m r i fallback with
  | zero => contradiction
  | succ n ih =>
    rw [walk, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    cases e : s.out with
    | ret c v =>
      simp only [e, Option.some.injEq] at h
      subst r
      rw [b.sound fallback hs hr, e]
      rfl
    | jump l c v =>
      simp only [e, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨t, ht, rfl⟩ := h
      rw [replay_append, Option.bind_eq_some_iff] at hr
      obtain ⟨mid, a, z⟩ := hr
      rw [b.sound fallback hs a, e]
      change run world u.step n (u.step l ⟨c, mid, v⟩) w = _
      rw [u.atLabel]
      exact ih _ ht z

abbrev Jobs := List (Update × Ctx)

def plans (jobs : Jobs) := jobs.map fun j => (j.1.plan, j.2)

def record (fuel : Nat) : List (Plan × Ctx) → Mem → Option (Record (List Result))
  | [], m => some ⟨[], [], m⟩
  | (u, c) :: us, m =>
    (walk u fuel (u.start c) m).bind fun r =>
    (record fuel us r.mem).bind fun t =>
    some ⟨r.log ++ t.log, r.out :: t.out, t.mem⟩

-- Each update has its own input context. Only guest memory flows between them.
def serial (world : World σ) (w : σ) : Jobs → Mem → List Result → Mem → Prop
  | [], m, [], o => m = o
  | (u, c) :: us, m, (d, v) :: rs, o =>
    ∃ mid, Runs world u.step (u.entry c m) w (.ret w d mid v) ∧ serial world w us mid rs o
  | _, _, _, _ => False

theorem skip (world : World σ) (w : σ) {jobs : Jobs} {fuel m r}
    (h : record fuel (plans jobs) m = some r) {i o} (hr : replay r.log i = some o) :
    serial world w jobs i r.out o := by
  induction jobs generalizing m r i with
  | nil =>
    simp only [plans, List.map_nil, record, Option.some.injEq] at h
    subst r
    exact Option.some.inj hr
  | cons j js ih =>
    obtain ⟨u, c⟩ := j
    simp only [plans, List.map_cons, record, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    rw [replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨mid, a, z⟩ := hr
    refine ⟨mid, ⟨fuel, ?_⟩, ih ht z⟩
    rw [u.atEntry]
    exact walk_sound u world w _ hs a

abbrev Answer := List Result × Mem

-- The cache belongs to these input contexts. It keeps no snapshot of unrelated bytes.
def prepare (r : Option (Record (List Result))) : Mem → Option Answer :=
  match r with
  | none => fun _ => none
  | some ⟨log, out, _⟩ =>
    let t := compact log []
    fun m => (replay t m).map fun o => (out, o)

def reuse (cache : Mem → Option Answer) (original : Mem → Answer) (m : Mem) : Answer :=
  match cache m with
  | some answer => answer
  | none => original m

def Correct (world : World σ) (w : σ) (jobs : Jobs) (cache : Mem → Option Answer)
    (original : Mem → Answer) (i : Mem) : Prop :=
  let answer := reuse cache original i
  match cache i with
  | none => answer = original i
  | some _ => serial world w jobs i answer.1 answer.2

theorem reuse_sound (world : World σ) (w : σ) (jobs : Jobs) (fuel : Nat) (m i : Mem)
    (original : Mem → Answer) :
    Correct world w jobs (prepare (record fuel (plans jobs) m)) original i := by
  cases h : record fuel (plans jobs) m with
  | none => rfl
  | some r =>
    have hc := compact_ok r.log [] i (by simp)
    cases e : replay r.log i with
    | none => simp only [Correct, reuse, prepare, hc, e, Option.map_none]
    | some o =>
      simpa only [Correct, reuse, prepare, hc, e, Option.map_some] using skip world w h e

example : (compact [.read .b128 8 0, .write .b8 23 1, .read .b128 8 0] []).length = 3 := by decide
example : (compact [.read .b128 8 0, .write .b8 24 1, .read .b128 8 0] []).length = 2 := by decide

end Groups
