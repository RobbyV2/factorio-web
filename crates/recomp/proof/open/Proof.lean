prelude
import Expected
import Anneal.MirSymExec
import Anneal.InitLemmas
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.BitVec.Lemmas

set_option linter.unusedSimpArgs false

namespace Proof
open Spec

-- The decisions, once: as trees of comparisons with a meaning over numbers. `returns` below compares them with what the
-- compiled functions return.
inductive Term where
  | arg (i : Nat)
  | num (n : Nat)
inductive Tree where
  | eq (a b : Term)
  | ne (a b : Term)
  | lt (a b : Term)
  | le (a b : Term)
  | and (a b : Tree)
  | or (a b : Tree)

def Term.nat (ns : List Nat) : Term → Nat
  | .arg i => (ns[i]?).getD 0
  | .num n => n
def Tree.holds (ns : List Nat) : Tree → Prop
  | .eq a b => a.nat ns = b.nat ns
  | .ne a b => a.nat ns ≠ b.nat ns
  | .lt a b => a.nat ns < b.nat ns
  | .le a b => a.nat ns ≤ b.nat ns
  | .and a b => a.holds ns ∧ b.holds ns
  | .or a b => a.holds ns ∨ b.holds ns
instance Tree.dec (ns : List Nat) : (t : Tree) → Decidable (t.holds ns)
  | .eq _ _ => inferInstanceAs (Decidable (_ = _))
  | .ne _ _ => inferInstanceAs (Decidable (_ ≠ _))
  | .lt _ _ => inferInstanceAs (Decidable (_ < _))
  | .le _ _ => inferInstanceAs (Decidable (_ ≤ _))
  | .and a b => have := a.dec ns; have := b.dec ns; inferInstanceAs (Decidable (_ ∧ _))
  | .or a b => have := a.dec ns; have := b.dec ns; inferInstanceAs (Decidable (_ ∨ _))

section
local infixl:35 " & " => Tree.and
local infixl:30 " | " => Tree.or
local infix:50 " == " => Tree.eq
local infix:50 " != " => Tree.ne
local infix:50 " < " => Tree.lt
local infix:50 " <= " => Tree.le

def trees : List Tree :=
  let v := Term.arg
  let n := Term.num
  [ let (kind, base, src, out, last, source, says) := (v 0, v 1, v 2, v 3, v 4, v 5, v 6)
    let (claim, mark, claim2, mark2) := (v 7, v 8, v 9, v 10)
    claim2 == claim & (mark2 == mark & mark < base & mark != out | kind == n move & mark == src & mark2 == out) |
      mark2 == out & base <= mark & mark <= last &
        (n arith <= kind & kind != n eqz & claim == source & claim2 == says |
          kind == n eqz & (claim == n zero & claim2 == n nonzero | claim == n nonzero & claim2 == n zero)),
    let (kind, base, source, slot, format) := (v 0, v 1, v 2, v 3, v 4)
    base <= slot & (kind == n exact | kind == n branch | kind != n move & format != source),
    let (base, out, slot) := (v 0, v 1, v 2)
    slot < base & slot != out,
    let (kind, base, src, slot) := (v 0, v 1, v 2, v 3)
    kind == n move & slot == src | kind == n keep & base <= slot,
    let (kind, base, claim, mark, taken) := (v 0, v 1, v 2, v 3, v 4)
    kind == n branch & mark == base & (claim == n zero & taken == n 1 | claim == n nonzero & taken == n 0)]
end

def decisions : Decisions := fun k ns => (trees[k]?).any fun t => decide (t.holds ns)

section Soundness
variable {V M I : Type} {t : Module} {w : World V M I}

theorem claim_zero {x : V} : w.claim zero x ↔ w.truth x = false := Iff.rfl
theorem claim_nonzero {x : V} : w.claim nonzero x ↔ w.truth x = true := Iff.rfl
theorem claim_nan {f : Nat} {x : V} (h : nonzero < f) : w.claim f x ↔ w.nan f x := by
  unfold World.claim nothing zero nonzero at *
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

-- What two runs hold in the slot of a place if it differs.
structure Holds (w : World V M I) (a : Place) (f f' : Nat → V) : Prop where
  alike : w.alike a.format (f a.slot) (f' a.slot)
  ne : f a.slot ≠ f' a.slot
  facts : ∀ q ∈ a.facts, w.claim q.1 (f q.2) ∧ w.claim q.1 (f' q.2)

-- What a row makes, as far as facts depend on it.
def Made (w : World V M I) (p : At) (r : Row) (f new : Nat → V) : Prop :=
  (r.kind = move → new r.out = f r.src) ∧ (arith ≤ r.kind → w.result p r (fun j => f (r.base + j)) (new r.out))

theorem lay_stays {r : Row} {f g : Nat → V} {j : Nat} (h : j < r.base ∧ j ≠ r.out) : lay r f g j = f j := ite_eq_left h
theorem lay_out {r : Row} {f g : Nat → V} : lay r f g r.out = g r.out := ite_eq_right (fun h => h.2 rfl)

theorem bears_claim (conf : Conforms t w) {p : At} {r : Row} (hr : t.row p = some r) {f new : Nat → V} (made : Made w p r f new)
    {a b : Nat × Nat} (h : bears decisions r a b = true) (c : w.claim a.1 (f a.2)) : w.claim b.1 (lay r f new b.2) := by
  have h := of_decide_eq_true h
  simp only [Tree.holds, Term.nat, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h
  rcases h with ⟨h1, ⟨⟨h2, h3⟩, h4⟩ | ⟨⟨h2, h3⟩, h4⟩⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h⟩
  · rw [h1, h2, lay_stays ⟨h3, h4⟩]; exact c
  · rw [h1, h4, lay_out, made.1 h2, ← h3]; exact c
  · have at_ : r.base + (a.2 - r.base) = a.2 := Nat.add_sub_cancel' h2
    rcases h with ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ | ⟨h4, h⟩
    · rw [h1, h7, lay_out]
      exact conf.tells p r hr h4 h5 _ (a.2 - r.base) (by omega) (by rw [at_, ← h6]; exact c) _ (made.2 h4)
    · have x := made.2 (by rw [h4]; decide)
      unfold World.result at x
      rw [ite_eq_right (by rw [h4]; decide)] at x
      have y := conf.flips p r hr h4 (fun j => f (r.base + j)) (a.2 - r.base) (by omega)
      rw [at_] at y
      rw [h1, lay_out, x]
      rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5] at c <;> rw [h6]
      · rw [claim_nonzero, y, claim_zero.mp c]; rfl
      · rw [claim_zero, y, claim_nonzero.mp c]; rfl

-- What is known where a place's NaN is, and that the row brings it to another place.
def known (a : Place) : List (Nat × Nat) := (a.format, a.slot) :: a.facts
def Goes (s : List Place) (r : Row) (a : Place) (to slot : Nat) : Prop :=
  to = 0 ∨ ∃ b ∈ s, b.row = to ∧ b.slot = slot ∧ b.format = a.format ∧ ∀ q ∈ b.facts, ∃ p ∈ known a, bears decisions r p q = true

theorem closed_at {g : Nat} {s : List Place} (h : closed decisions t g s = true) {a : Place} (ha : a ∈ s) {r : Row}
    (hr : t.row (g, a.row) = some r) : reads decisions r a.slot a.format = false ∧
      (passes decisions r a.slot = true → Goes s r a r.next r.out) ∧
      (stays decisions r a.slot = true → ((∃ q ∈ known a, bars decisions r q 0 = true) ∨ Goes s r a r.next a.slot) ∧
        ((∃ q ∈ known a, bars decisions r q 1 = true) ∨ Goes s r a r.other a.slot)) := by
  have h := List.all_eq_true.mp h a ha
  simp only [hr, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true, beq_iff_eq, and_assoc] at h
  exact ⟨h.1, fun x => h.2.1.resolve_left (by rw [x]; decide), fun x => h.2.2.resolve_left (by rw [x]; decide)⟩

theorem knows (conf : Conforms t w) {a : Place} {f f' : Nat → V} (h : Holds w a f f') :
    ∀ q ∈ known a, w.claim q.1 (f q.2) ∧ w.claim q.1 (f' q.2) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · have d := conf.differ _ _ _ h.alike h.ne
    exact ⟨(claim_nan d.1).mpr d.2.1, (claim_nan d.1).mpr d.2.2⟩
  · exact h.facts q hq

-- Two runs agree in every slot but those that have a place in a closed set.
def Placed (t : Module) (w : World V M I) (p : At) (j : Nat) (f f' : Nat → V) : Prop :=
  ∃ s, closed decisions t p.1 s = true ∧ ∃ a ∈ s, a.row = p.2 ∧ a.slot = j ∧ Holds w a f f'
def Near (t : Module) (w : World V M I) (p : At) (f f' : Nat → V) : Prop :=
  t.row p = none ∨ ∀ j, f j = f' j ∨ Placed t w p j f f'

section Row
variable (conf : Conforms t w) {p : At} {r : Row} (hr : t.row p = some r) {f f' new new' : Nat → V}
include conf hr

theorem arrives (made : Made w p r f new) (made' : Made w p r f' new') {s : List Place} (hs : closed decisions t p.1 s = true)
    {a : Place} (hold : Holds w a f f') {to slot : Nat} (goes : Goes s r a to slot)
    (al : w.alike a.format (lay r f new slot) (lay r f' new' slot)) :
    to = 0 ∨ lay r f new slot = lay r f' new' slot ∨ Placed t w (p.1, to) slot (lay r f new) (lay r f' new') := by
  rcases goes with h | ⟨b, hb, row, at_, format, facts⟩
  · exact .inl h
  · right
    by_cases e : lay r f new slot = lay r f' new' slot
    · exact .inl e
    · refine .inr ⟨s, hs, b, hb, row, at_, by rw [at_, format]; exact al, by rw [at_]; exact e, fun q hq => ?_⟩
      have ⟨x, hx, y⟩ := facts q hq
      have k := knows conf hold x hx
      exact ⟨bears_claim conf hr made y k.1, bears_claim conf hr made' y k.2⟩

-- Both runs go on to row `to`.
theorem lands (near : ∀ j, f j = f' j ∨ Placed t w p j f f') (made : Made w p r f new) (made' : Made w p r f' new')
    {taken to : Nat} (way : taken = 0 ∧ to = r.next ∨ taken = 1 ∧ to = r.other)
    (free : ∀ q, bars decisions r q taken = true → ¬ w.claim q.1 (f q.2)) (rest : ∀ j, j ≠ r.out → new j = new' j)
    (out : to = 0 ∨ new r.out = new' r.out ∨ Placed t w (p.1, to) r.out (lay r f new) (lay r f' new')) :
    Near t w (p.1, to) (lay r f new) (lay r f' new') := by
  by_cases z : to = 0
  · exact .inl (by rw [z]; rfl)
  right
  intro j
  by_cases l : j < r.base ∧ j ≠ r.out
  · rcases near j with e | ⟨s, hs, a, ha, row, rfl, hold⟩
    · left; rw [lay_stays l, lay_stays l, e]
    · have c := (closed_at hs ha (by rw [row]; exact hr)).2.2 (decide_eq_true l)
      have goes : Goes s r a to a.slot := by
        rcases way with ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h h'
        · exact c.1.resolve_left (fun ⟨q, hq, x⟩ => free q x (knows conf hold q hq).1)
        · exact c.2.resolve_left (fun ⟨q, hq, x⟩ => free q x (knows conf hold q hq).1)
      exact (arrives conf hr made made' hs hold goes (by rw [lay_stays l, lay_stays l]; exact hold.alike)).resolve_left z
  · by_cases o : j = r.out
    · subst o; rw [lay_out, lay_out]; exact out.resolve_left z
    · left
      show ite _ _ _ = ite _ _ _
      rw [ite_eq_right l, ite_eq_right l]; exact rest j o

omit conf in
-- Operands: of one format, or the same.
theorem operands (near : ∀ j, f j = f' j ∨ Placed t w p j f f') (j : Nat) : f (r.base + j) = f' (r.base + j) ∨
    ∃ s, closed decisions t p.1 s = true ∧ ∃ a ∈ s, a.row = p.2 ∧ a.slot = r.base + j ∧ Holds w a f f' ∧
      ¬ ((r.kind = exact ∨ r.kind = branch) ∨ r.kind ≠ move ∧ a.format ≠ r.source) := by
  rcases near (r.base + j) with e | ⟨s, hs, a, ha, row, slot, hold⟩
  · exact .inl e
  · refine .inr ⟨s, hs, a, ha, row, slot, hold, fun h => ?_⟩
    have x := of_decide_eq_false (closed_at hs ha (by rw [row]; exact hr)).1
    exact x ⟨by show r.base ≤ a.slot; omega, h⟩

omit conf in
theorem same_operands (near : ∀ j, f j = f' j ∨ Placed t w p j f f') (kind : r.kind = exact ∨ r.kind = branch) :
    (fun j => f (r.base + j)) = fun j => f' (r.base + j) :=
  funext fun j => (operands hr near j).resolve_right fun ⟨_, _, _, _, _, _, _, h⟩ => h (.inl kind)

theorem alike_operands (near : ∀ j, f j = f' j ∨ Placed t w p j f f') (kind : r.kind ≠ move) (j : Nat) :
    w.alike r.source (f (r.base + j)) (f' (r.base + j)) := by
  rcases operands hr near j with e | ⟨_, _, a, _, _, slot, hold, h⟩
  · rw [e]; exact conf.refl _ _
  · have x := hold.alike
    rwa [Classical.byContradiction (fun n => h (.inr ⟨kind, n⟩)), slot] at x
end Row

inductive Waiting (t : Module) (w : World V M I) : List (At × (Nat → V)) → List (At × (Nat → V)) → Prop
  | nil : Waiting t w [] []
  | cons {p f f' rest rest'} (near : Near t w p f f') (below : Waiting t w rest rest') : Waiting t w ((p, f) :: rest) ((p, f') :: rest')

inductive Rel (t : Module) (w : World V M I) : State V M → State V M → Prop
  | mk {p f f' m l l'} (near : Near t w p f f') (waiting : Waiting t w l l') : Rel t w ⟨p, f, m, l⟩ ⟨p, f', m, l'⟩

def Match (t : Module) (w : World V M I) : Option (State V M × Event V M) → Option (State V M × Event V M) → Prop
  | none, none => True
  | some a, some b => a.2 = b.2 ∧ Rel t w a.1 b.1
  | _, _ => False

theorem steps (ok : Accepted decisions t) (conf : Conforms t w) {e e' : Engine V} (le : Legal t w e) (le' : Legal t w e')
    {s s' : State V M} (rel : Rel t w s s') (n n' : Nat) (i : I) : Match t w (step t w e n s i) (step t w e' n' s' i) := by
  obtain @⟨p, f, f', m, l, l', near, waiting⟩ := rel
  unfold step
  cases hr : t.row p with
  | none => simp only [hr]; trivial
  | some r =>
    have near := near.resolve_left (by rw [hr]; exact fun h => by cases h)
    have free0 : r.kind ≠ branch → ∀ q, bars decisions r q 0 = true → ¬ w.claim q.1 (f q.2) :=
      fun k q h => absurd (of_decide_eq_true h).1.1 k
    have plain : r.kind ≠ move → ¬ arith ≤ r.kind → ∀ g new, Made w p r g new := fun h k _ _ => ⟨fun x => absurd x h, fun x => absurd x k⟩
    simp only [hr]
    by_cases h0 : r.kind = exact
    · simp only [ite_eq_left h0]
      rw [same_operands hr near (.inl h0)]
      have k0 : ¬ arith ≤ r.kind := by rw [h0]; decide
      have k1 : r.kind ≠ move := by rw [h0]; decide
      have k2 : r.kind ≠ branch := by rw [h0]; decide
      cases w.run p (fun j => f' (r.base + j)) m i with
      | go taken new m =>
        refine ⟨rfl, .mk (lands conf hr near (plain k1 k0 _ _) (plain k1 k0 _ _) (taken := if taken then 1 else 0) (by cases taken <;> simp)
          (fun q h => absurd (of_decide_eq_true h).1.1 k2) (fun _ _ => rfl) (.inr (.inl rfl))) waiting⟩
      | enter p args m => exact ⟨rfl, .mk (.inr fun _ => .inl rfl) (.cons (.inr near) waiting)⟩
      | back m => cases waiting with
        | nil => trivial
        | cons near below => exact ⟨rfl, .mk near below⟩
    simp only [ite_eq_right h0]
    by_cases h1 : r.kind = move
    · simp only [ite_eq_left h1]
      have made : ∀ g : Nat → V, Made w p r g (fun j => if j = r.out then g r.src else w.zero) :=
        fun g => ⟨fun _ => ite_eq_left rfl, fun h => absurd h (by rw [h1]; decide)⟩
      refine ⟨rfl, .mk (lands conf hr near (made f) (made f') (.inl ⟨rfl, rfl⟩) (free0 (by rw [h1]; decide))
        (fun j h => by simp only [ite_eq_right h]) ?_) waiting⟩
      simp only [ite_true]
      rcases near r.src with x | ⟨s, hs, a, ha, row, slot, hold⟩
      · exact .inr (.inl x)
      · have goes := (closed_at hs ha (by rw [row]; exact hr)).2.1 (decide_eq_true (.inl ⟨h1, slot⟩))
        have x := arrives conf hr (made f) (made f') hs hold goes (by rw [lay_out, lay_out]; simp only [ite_true]; rw [← slot]; exact hold.alike)
        rwa [lay_out, lay_out, ite_eq_left rfl, ite_eq_left rfl] at x
    simp only [ite_eq_right h1]
    by_cases h2 : r.kind = branch
    · simp only [ite_eq_left h2]
      have same := congrFun (same_operands hr near (.inr h2)) 0
      simp only [show f (r.base + 0) = f' (r.base + 0) from same]
      have k := plain h1 (by rw [h2]; decide)
      refine ⟨rfl, .mk (lands conf hr near (k _ _) (k _ _) (taken := if w.truth (f' (r.base + 0)) then 1 else 0)
        (by cases w.truth (f' (r.base + 0)) <;> simp) (fun q h c => ?_) (fun _ _ => rfl) (.inr (.inl rfl))) waiting⟩
      have h := of_decide_eq_true h
      simp only [Tree.holds, Term.nat, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h
      rw [h.1.2, show f r.base = f' r.base from same] at c
      rcases h.2 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x] at c
      · rw [show w.truth (f' (r.base + 0)) = false from c] at y; cases y
      · rw [show w.truth (f' (r.base + 0)) = true from c] at y; cases y
    simp only [ite_eq_right h2]
    have al := alike_operands conf hr near h1
    -- the row leaves x in one run and y in the other
    have puts : ∀ x y, w.result p r (fun j => f (r.base + j)) x → w.result p r (fun j => f' (r.base + j)) y →
        (∀ nx ny, Made w p r f nx → Made w p r f' ny → nx r.out = x → ny r.out = y → r.next = 0 ∨ x = y ∨ Placed t w (p.1, r.next) r.out (lay r f nx) (lay r f' ny)) →
        Match t w (some (⟨(p.1, r.next), lay r f (fun j => if j = r.out then x else w.zero), m, l⟩, ⟨p, none, m⟩))
          (some (⟨(p.1, r.next), lay r f' (fun j => if j = r.out then y else w.zero), m, l'⟩, ⟨p, none, m⟩)) := by
      intro x y hx hy out
      have made : ∀ (g : Nat → V) z, w.result p r (fun j => g (r.base + j)) z → Made w p r g (fun j => if j = r.out then z else w.zero) :=
        fun g z h => ⟨fun k => absurd k h1, fun _ => by simp only [ite_true]; exact h⟩
      refine ⟨rfl, .mk (lands conf hr near (made f x hx) (made f' y hy) (.inl ⟨rfl, rfl⟩) (free0 h2)
        (fun j h => by simp only [ite_eq_right h]) ?_) waiting⟩
      simp only [ite_true]
      exact out _ _ (made f x hx) (made f' y hy) (ite_eq_left rfl) (ite_eq_left rfl)
    by_cases h3 : r.kind = arith
    · simp only [ite_eq_left h3]
      have hx := le n p r hr h3 (fun j => f (r.base + j))
      have hy := le' n' p r hr h3 (fun j => f' (r.base + j))
      have like := conf.number p r hr h3 _ _ al _ _ hx hy
      refine puts _ _ (by unfold World.result; rwa [ite_eq_left h3]) (by unfold World.result; rwa [ite_eq_left h3]) (fun nx ny _ _ ex ey => ?_)
      by_cases d : e n p (fun j => f (r.base + j)) = e' n' p (fun j => f' (r.base + j))
      · exact .inr (.inl d)
      · have ⟨s, hs, c⟩ := ok p.1 p.2 r hr h3
        refine .inr (.inr ⟨s, c, _, hs, rfl, rfl, ?_, ?_, fun _ h => by cases h⟩) <;> simp only [lay_out, ex, ey]
        · exact like
        · exact d
    simp only [ite_eq_right h3]
    by_cases h4 : r.kind ≤ eqz
    · simp only [ite_eq_left h4]
      refine puts _ _ (by unfold World.result; rw [ite_eq_right h3]) (by unfold World.result; rw [ite_eq_right h3]) (fun nx ny mx my ex ey => ?_)
      have cases_ : r.kind = keep ∨ r.kind = test ∨ r.kind = eqz := by unfold exact move branch arith keep test eqz at *; omega
      rcases cases_ with h5 | h5
      · have like := conf.kept p r hr h5 _ _ al
        by_cases d : (fun j => f (r.base + j)) = fun j => f' (r.base + j)
        · exact .inr (.inl (by rw [d]))
        have ⟨j, dj⟩ : ∃ j, f (r.base + j) ≠ f' (r.base + j) :=
          Classical.byContradiction fun no => d (funext fun j => Classical.byContradiction fun h => no ⟨j, h⟩)
        have ⟨s, hs, a, ha, row, slot, hold, h⟩ := (operands hr near j).resolve_left dj
        have goes := (closed_at hs ha (by rw [row]; exact hr)).2.1 (decide_eq_true (.inr ⟨h5, by show r.base ≤ a.slot; omega⟩))
        have format : a.format = r.source := Classical.byContradiction fun x => h (.inr ⟨h1, x⟩)
        have x := arrives conf hr mx my hs hold goes (by rw [lay_out, lay_out, ex, ey, format]; exact like)
        rwa [lay_out, lay_out, ex, ey] at x
      · exact .inr (.inl (conf.tested p r hr h5 _ _ al))
    · simp only [ite_eq_right h4]; trivial

theorem settled (ok : Accepted decisions t) : Settled t := by
  intro V M I w conf e e' le le' p slots m is
  have go : ∀ (is : List I) (s s' : State V M) (n n' : Nat), Rel t w s s' → trace t w e n s is = trace t w e' n' s' is := by
    intro is
    induction is with
    | nil => intros; rfl
    | cons i is ih =>
      intro s s' n n' rel
      have x := steps ok conf le le' rel n n' i
      unfold trace
      cases a : step t w e n s i <;> cases b : step t w e' n' s' i <;> rw [a, b] at x
      · exact x.elim
      · exact x.elim
      · obtain ⟨y, z⟩ := x
        simp only [y, ih _ _ (n + 1) (n' + 1) z]
  exact go is _ _ 0 0 (.mk (.inr fun _ => .inl rfl) .nil)
end Soundness

section Sample
-- An engine whose NaNs are 2 against one whose NaNs are 3. Numbers are 0 and 1.
def toy : World Nat Unit Unit where
  zero := 0
  truth x := x != 0
  nan _ x := 2 ≤ x
  alike f x y := x = y ∨ nonzero < f ∧ 2 ≤ x ∧ 2 ≤ y
  run _ _ _ _ := .go false (fun _ => 0) ()
  allowed _ _ x := 2 ≤ x
  value _ a := if 2 ≤ a 0 then 0 else 1

theorem sample_rows {b : Bool} {p : At} {r : Row} (h : (sample b).row p = some r) :
    r.kind = exact ∨ r.kind = move ∨ r.kind = branch ∨ r.kind = arith ∧ r.into = nan64 ∧ r.says = nan64 ∨
      r.kind = test ∧ r.source = nan64 ∧ r.says = zero ∧ r.last = r.base := by
  obtain ⟨g, k⟩ := p
  rcases g with _ | g
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> cases h <;> cases b <;> decide
  · unfold Module.row at h
    split at h <;> cases h

theorem toy_conforms (b : Bool) : Conforms (sample b) toy where
  refl _ _ := .inl rfl
  differ _ _ _ h n := h.resolve_left n
  number p r h k _ _ _ x y hx hy := by
    rcases sample_rows h with e | e | e | ⟨_, e, _⟩ | ⟨e, _⟩ <;> first
      | exact .inr ⟨by rw [e]; decide, hx, hy⟩
      | exact absurd (k.symm.trans e) (by decide)
  kept p r h k := by
    rcases sample_rows h with e | e | e | ⟨e, _⟩ | ⟨e, _⟩ <;> exact absurd (k.symm.trans e) (by decide)
  tested p r h k a b al := by
    show ite _ _ _ = ite _ _ _
    rcases al 0 with e | ⟨_, x, y⟩
    · rw [e]
    · rw [ite_eq_left x, ite_eq_left y]
  tells p r h k _ a j l c x hx := by
    rcases sample_rows h with e | e | e | ⟨e, _, s⟩ | ⟨e, s, s', l'⟩
    · exact absurd k (by rw [e]; decide)
    · exact absurd k (by rw [e]; decide)
    · exact absurd k (by rw [e]; decide)
    · rw [s]; unfold World.result at hx; rwa [ite_eq_left e] at hx
    · have z : j = 0 := by omega
      subst z
      rw [s] at c; rw [s']
      unfold World.result at hx
      rw [ite_eq_right (by rw [e]; decide)] at hx
      rw [hx]; show (ite _ _ _ != 0) = false
      rw [ite_eq_left (show 2 ≤ a 0 from c)]; rfl
  flips p r h k := by
    rcases sample_rows h with e | e | e | ⟨e, _⟩ | ⟨e, _⟩ <;> exact absurd (k.symm.trans e) (by decide)

theorem accepted : Accepted decisions (sample true) := by
  intro g k r h a
  refine ⟨[⟨2, 0, nan64, []⟩, ⟨3, 0, nan64, [(nan64, 1)]⟩, ⟨3, 1, nan64, []⟩, ⟨4, 0, nan64, [(zero, 1)]⟩, ⟨5, 0, nan64, []⟩], ?_⟩
  rcases g with _ | g
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> cases h <;> first
      | exact absurd a (by decide)
      | exact ⟨.head _, by decide +kernel⟩
  · unfold Module.row at h
    split at h <;> cases h

theorem breaks : ¬ Settled (sample false) := by
  intro h
  have t := h Nat Unit Unit toy (toy_conforms _) (fun _ _ _ => 2) (fun _ _ _ => 3) (fun _ _ _ _ _ _ => Nat.le_refl 2)
    (fun _ _ _ _ _ _ => show 2 ≤ 3 by decide) (0, 1) (fun _ => 0) () [(), (), (), (), ()]
  have e := congrArg (fun x => (x[4]?.bind Event.operands).map (· 0)) t
  exact absurd e (by decide)
end Sample

section Program
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec Anneal.MirTotal

theorem small {n : Nat} (h : n < 2 ^ 64) : truncateBitsComp .i64 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  have := truncateBitsComp_bitVec_of_lt (w := .i64) (BitVec.ofNat 64 n) (Nat.le_refl _)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this

def u64 (n : Nat) : ScalarVal := ⟨.i64, false, BitVec.ofNat 128 n⟩

theorem decode {n : Nat} (h : n < 2 ^ 64) : decodeScalar (u64 n) = Int.ofNat n := by
  rw [← decodeScalarComp_eq]
  show Int.ofNat (truncateBitsComp .i64 (BitVec.ofNat 128 n)).toNat = _
  rw [small h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

-- Whether what running a function symbolically returns is one of the trees.
def Term.is : Term → SymScalar → Bool
  | .arg i, .var j .i64 false => i == j
  | .num n, .lit ⟨.i64, false, bits⟩ => bits.toNat == n && decide (n < 2 ^ 64)
  | _, _ => false
def Tree.is : Tree → SymBool → Bool
  | .eq a b, .cmp .eq x y | .ne a b, .cmp .ne x y | .lt a b, .cmp .lt x y | .le a b, .cmp .le x y => a.is x && b.is y
  | .and a b, .bin .bitAnd x y | .or a b, .bin .bitOr x y => a.is x && b.is y
  | _, _ => false

-- Then it says the same of all arguments.
noncomputable def env (ws : List (BitVec 64)) : SymEnv := fun i => word ((ws[i]?).getD 0#64)

theorem Term.eval {ws : List (BitVec 64)} {a : Term} {x : SymScalar} (h : a.is x = true) :
    x.eval (env ws) = u64 (a.nat (ws.map BitVec.toNat)) ∧ a.nat (ws.map BitVec.toNat) < 2 ^ 64 := by
  unfold Term.is at h
  split at h
  · next i j =>
    have e : ((ws.map BitVec.toNat)[i]?).getD 0 = ((ws[i]?).getD 0#64).toNat := by
      rw [List.getElem?_map]; cases ws[i]? <;> rfl
    rw [← beq_iff_eq.mp h]
    refine ⟨?_, by show Option.getD _ _ < _; rw [e]; exact BitVec.isLt _⟩
    show ScalarVal.mk _ _ (truncateBitsComp .i64 (BitVec.ofNat 128 _)) = u64 (Option.getD _ _)
    rw [small (BitVec.isLt _), e]; rfl
  · next n bits =>
    have ⟨e, l⟩ := (Bool.and_eq_true _ _).mp h
    refine ⟨?_, of_decide_eq_true l⟩
    have e : bits = BitVec.ofNat 128 n := by rw [← beq_iff_eq.mp e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show ScalarVal.mk _ _ (truncateBitsComp .i64 bits) = u64 n
    rw [e, small (of_decide_eq_true l)]; rfl
  · cases h

theorem Tree.eval {ws : List (BitVec 64)} : ∀ {t : Tree} {x : SymBool}, t.is x = true →
    x.eval (env ws) = decide (t.holds (ws.map BitVec.toNat)) := by
  intro t
  induction t with
  | and a b iha ihb | or a b iha ihb =>
    intro x h
    rcases x with _ | _ | _ | ⟨op, x, y⟩ | _ <;> first
      | exact Bool.noConfusion (show false = true from h)
      | cases op <;> first
        | exact Bool.noConfusion (show false = true from h)
        | (have ⟨g, g'⟩ := (Bool.and_eq_true _ _).mp h
           first
            | (show (SymBool.eval _ x && SymBool.eval _ y) = _; rw [iha g, ihb g']; exact (Bool.decide_and _ _).symm)
            | (show (SymBool.eval _ x || SymBool.eval _ y) = _; rw [iha g, ihb g']; exact (Bool.decide_or _ _).symm))
  | eq a b | ne a b | lt a b | le a b =>
    intro x h
    rcases x with _ | _ | _ | _ | ⟨op, x, y⟩ <;> first
      | exact Bool.noConfusion (show false = true from h)
      | cases op <;> first
        | exact Bool.noConfusion (show false = true from h)
        | (have ⟨g, g'⟩ := (Bool.and_eq_true _ _).mp h
           have ⟨x, x'⟩ := Term.eval (ws := ws) g
           have ⟨y, y'⟩ := Term.eval (ws := ws) g'
           have z := evalBinOp_cmp_eq .i64 false (u64 (a.nat (ws.map BitVec.toNat))).bits (u64 (b.nat (ws.map BitVec.toNat))).bits
           have dx := decode x'
           have dy := decode y'
           unfold u64 at x y z dx dy
           rw [dx, dy] at z
           unfold SymBool.eval
           rw [x, y, evalBinOpComp_eq]
           first
            | (rw [z.1]; exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (Int.ofNat_inj.trans decide_eq_true_iff.symm)))
            | (rw [z.2.1]; exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr Int.ofNat_inj).trans decide_eq_true_iff.symm)))
            | (rw [z.2.2.1]; exact decide_eq_decide.mpr Int.ofNat_lt)
            | (rw [z.2.2.2.1]; exact decide_eq_decide.mpr Int.ofNat_le))

-- Arguments are 64-bit words.
def words (n : Nat) : List MirTy := List.replicate n (.int .i64 false)
def template (n : Nat) : List SymVal := (List.range n).map fun i => .scalar (.var i .i64 false)

theorem cover (ws : List (BitVec 64)) : (template ws.length).map (SymVal.eval (env ws)) = ws.map word := by
  apply List.ext_getElem (by simp [template])
  intro i h _
  have h : i < ws.length := by simpa [template] using h
  simp only [template, List.getElem_map, List.getElem_range]
  show Val.scalar ⟨.i64, false, truncateBitsComp .i64 (BitVec.ofNat 128 ((ws[i]?).getD 0#64).toNat)⟩ = _
  rw [small (BitVec.isLt _), List.getElem?_eq_getElem h]; rfl

theorem fits : ∀ ws : List (BitVec 64), checkArgsMatch (ws.map word) (words ws.length) = true
  | [] => rfl
  | w :: ws => checkArgsMatch_cons_iff.mpr ⟨word w, ws.map word, rfl, checkVal_u64_bvZeroExtend w, fits ws⟩

theorem are_words : ∀ (n : Nat) (args : List Val), checkArgsMatch args (words n) = true →
    ∃ ws : List (BitVec 64), ws.length = n ∧ args = ws.map word
  | 0, args, h => ⟨[], rfl, checkArgsMatch_nil_iff.mp h⟩
  | n + 1, args, h => by
    obtain ⟨v, rest, rfl, hv, hr⟩ := checkArgsMatch_cons_iff.mp h
    obtain ⟨ws, rfl, rfl⟩ := are_words n rest hr
    obtain ⟨bits, rfl, e⟩ := checkVal_int_iff.mp hv
    exact ⟨bvExtractLsb 63 0 bits :: ws, rfl, congrArg (· :: ws.map word) (congrArg (fun b => Val.scalar ⟨.i64, false, b⟩) e.symm)⟩

noncomputable def returns (b : Body) (n : Nat) (t : Tree) : Bool :=
  match symRunSteps b 400 (symEntry b (template n)) with
  | .ret (.bool x) => t.is x
  | _ => false

-- What is checked of each function.
structure Checked (p : Program) (k n : Nat) (b : Body) (t : Tree) : Prop where
  body : Trusted.MirSemantics.getElem? p.bodies k = some b
  tree : trees[k]? = some t
  admitted : BodyStaticAdmitted p b = true
  calls : bodyHasAnyCall b = false
  returned : returns b n t = true
  types : (b.locals.drop 1).take b.argumentCount = words n

theorem Checked.runs {p : Program} {k n : Nat} {b : Body} {t : Tree} (c : Checked p k n b t) :
    BodyVerified p k b (fun _ => True) ∧ ∀ ws : List (BitVec 64), ws.length = n →
      Behavior (entryProgForBody p k) { args := ws.map word } (.returned ⟨.bool (decisions k (ws.map BitVec.toNat)), ⟨[]⟩⟩) := by
  have g := c.returned
  unfold returns at g
  split at g
  · next x run =>
    refine ⟨symRun_bodyVerified c.body c.admitted (symRunSteps_ret_symRun run) (fun args valid _ => ?_) c.calls, fun ws h => ?_⟩
    · unfold ValidEntryArgs at valid
      rw [c.types] at valid
      obtain ⟨ws, rfl, rfl⟩ := are_words n args valid
      exact ⟨env ws, cover ws⟩
    · subst h
      have valid : ValidEntryArgs b ((template ws.length).map (SymVal.eval (env ws))) := by
        unfold ValidEntryArgs; rw [c.types, cover]; exact fits ws
      have r := (symRunSteps_entry_behavior c.body c.admitted (env ws) valid run c.calls).2.2.1
      rw [cover] at r
      have e : SymVal.eval (env ws) (.bool x) = .bool (decisions k (ws.map BitVec.toNat)) := by
        show Val.bool _ = _
        rw [Tree.eval g]; unfold decisions; rw [c.tree]; rfl
      rwa [e] at r
  · cases g

set_option maxRecDepth 100000
theorem checked : ∀ k n, functions[k]? = some n → ∃ b t, Checked Captured.program k n b t := by
  intro k n h
  rcases k with _ | _ | _ | _ | _ | k <;> cases h <;>
    exact ⟨_, _, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, decisions, ?_, fun _ => settled, accepted, breaks⟩
  · intro id body found
    have ⟨n, h⟩ : ∃ n, functions[id]? = some n := by
      rcases id with _ | _ | _ | _ | _ | id <;> first | exact ⟨_, rfl⟩ | cases found
    have ⟨b, t, c⟩ := checked id n h
    rw [c.body] at found
    cases found
    exact c.runs.1
  · intro k n h
    have ⟨_, _, c⟩ := checked k n h
    exact c.runs.2
end Program
end Proof
