prelude
import Table

namespace Proof
open Spec

section Simulation
variable {V B I W : Type} {t : Table} {w : World V B I}

def unsetRegs : Mask := passedRegs &&& ~~~resultRegs

def Agree (m : Mask) (f g : Nat → V) : Prop := ∀ j, has m j = true → f j = g j
def Under (a b : Mask) : Prop := ∀ j, has a j = true → has b j = true

theorem carried_results : Under carriedRegs resultRegs := within_iff.mp (by decide)
theorem results_passed : Under resultRegs passedRegs := within_iff.mp (by decide)
theorem carried_saved : Under carriedRegs savedRegs := within_iff.mp (by decide)
theorem carried_two {j : Nat} (h : has carriedRegs j = true) : j = 29 ∨ j = 31 := by
  have : ∀ j, j < 128 → has carriedRegs j = true → j = 29 ∨ j = 31 := by decide
  exact this j (has_lt h) h
theorem carried_plain : Under carriedRegs (~~~bankRegs) := within_iff.mp (by decide)
theorem bank_restored : Under bankRegs restoredRegs := within_iff.mp (by decide)
theorem bank_plain : Under bankRegs (~~~frameRegs) := within_iff.mp (by decide)
theorem arguments_plain : Under argumentRegs (~~~bankRegs) := within_iff.mp (by decide)
theorem unset_passed : Under unsetRegs passedRegs := within_iff.mp (by decide)
theorem passed_arguments : Under passedRegs argumentRegs := within_iff.mp (by decide)
theorem passed_plain : Under passedRegs (~~~frameRegs) := within_iff.mp (by decide)

theorem passed_cases {j : Nat} (h : has passedRegs j = true) : has resultRegs j = true ∨ has unsetRegs j = true := by
  have := within_iff.mp (show within passedRegs (resultRegs ||| unsetRegs) = true by decide) j h
  rwa [has_or, Bool.or_eq_true] at this

theorem saved_cases {j : Nat} (h : has savedRegs j = true) : has carriedRegs j = true ∨ has bankRegs j = true := by
  have := within_iff.mp (show within savedRegs (carriedRegs ||| bankRegs) = true by decide) j h
  rwa [has_or, Bool.or_eq_true] at this

theorem has_diff (a b : Mask) (j : Nat) : has (a &&& ~~~b) j = (has a j && !has b j) := by
  rw [has_and, has_not]
  cases h : has a j with
  | false => rfl
  | true => rw [decide_eq_true (has_lt h)]; rfl

theorem out_of {a b : Mask} (h : Under a (~~~b)) {j : Nat} (x : has a j = true) : has b j = false := by
  have := h j x
  rw [has_not, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.2

theorem bank_frame {j : Nat} (h : has bankRegs j = true) : has frameRegs j = false := out_of bank_plain h
theorem volatile_saved {j : Nat} (h : has volatileRegs j = true) : has savedRegs j = false :=
  out_of (within_iff.mp (show within volatileRegs (~~~savedRegs) = true by decide)) h
theorem volatile_frame {j : Nat} (h : has volatileRegs j = true) : has frameRegs j = false :=
  out_of (within_iff.mp (show within volatileRegs (~~~frameRegs) = true by decide)) h
theorem volatile_not {m : Mask} (h : Under (savedRegs ||| frameRegs) m) {j : Nat} (l : has m j = false) (s : j < 128) : has volatileRegs j = true := by
  unfold volatileRegs
  rw [has_not, decide_eq_true s, Bool.true_and, Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun x => by rw [h j x] at l; cases l
theorem unset_volatile : Under unsetRegs volatileRegs := within_iff.mp (by decide)
theorem apart_of {a b : Mask} (h : apart a b = true) {j : Nat} (x : has a j = true) : has b j = false := by
  unfold apart at h
  rw [beq_iff_eq] at h
  have : has (a &&& b) j = false := by rw [h, has_zero]
  rwa [has_and, x, Bool.true_and] at this
-- What a set apart from savedRegs and frameRegs holds can be unset.
theorem apart_volatile {a b : Mask} (h : apart a (savedRegs ||| frameRegs ||| b) = true) : Under a volatileRegs := by
  intro j x
  have := apart_of h x
  rw [has_or, Bool.or_eq_false_iff] at this
  exact volatile_not (fun _ h => h) this.1 (has_lt x)

theorem bank_saved : Under bankRegs savedRegs := within_iff.mp (by decide)

theorem row_of {k : Nat} {r : Row} (h : t.rows[k]? = some r) : (Table.row t) k = r := by unfold Table.row; rw [h]; rfl
theorem contract_of {k : Nat} {c : Contract} (h : t.contracts[k]? = some c) : (Table.contract t) k = c := by
  unfold Table.contract; rw [h]; rfl

theorem row_some {k : Nat} (l : k < t.rows.length) : t.rows[k]? = some ((Table.row t) k) := by
  rw [List.getElem?_eq_getElem l, row_of (List.getElem?_eq_getElem l)]

theorem contract_some {k : Nat} (l : k < t.contracts.length) : t.contracts[k]? = some ((Table.contract t) k) := by
  rw [List.getElem?_eq_getElem l, contract_of (List.getElem?_eq_getElem l)]

-- What a function that a pointer may lead to, or outside code, reads and takes.
def Plain (c : Contract) : Prop := Under c.inn argumentRegs ∧ c.args = 0#128 ∧ c.ret = 0#128

theorem contract_cases {c : Contract} {k : Nat} {e : Row} (h : contractOk c k e = true) :
    (Under (c.out ||| c.ret) (~~~frameRegs) ∧ Under (c.args ||| c.ret) (~~~bankRegs)) ∧
      (bodyOk c k e = true ∧ (c.kind = 0 ∨ c.kind = 1 ∧ Plain c ∧ Under resultRegs c.out ∧ (c.never = 1 ∨ Under savedRegs c.keeps)) ∨
      c.kind = 2 ∧ Plain c ∧ Under carriedRegs c.inn ∧ Under c.out passedRegs ∧ Under c.keeps savedRegs ∧ c.part = 0) := by
  unfold contractOk plainOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, within_iff] at h
  obtain ⟨o, (⟨a, b⟩ | ⟨⟨a, b⟩, ⟨⟨⟨x, y⟩, z⟩, d⟩, n⟩) | ⟨a, ⟨⟨⟨⟨⟨x, y⟩, z⟩, d⟩, e⟩, q⟩, n⟩⟩ := h
  · exact ⟨o, .inl ⟨b, .inl a⟩⟩
  · exact ⟨o, .inl ⟨b, .inr ⟨a, ⟨x, y, z⟩, d, n⟩⟩⟩
  · exact ⟨o, .inr ⟨a, ⟨x, y, z⟩, d, e, q, n⟩⟩

structure Row.Fits (t : Table) (r : Row) : Prop where
  next : t.rows[r.next]? = some ((Table.row t) r.next)
  other : t.rows[r.other]? = some ((Table.row t) r.other)
  own : t.contracts[r.owner]? = some ((Table.contract t) r.owner)
  callee : t.contracts[r.callee]? = some ((Table.contract t) r.callee)
  ok : rowOk r ((Table.row t) r.next) ((Table.row t) r.other) ((Table.contract t) r.owner) ((Table.contract t) r.callee) = true

structure Facts (t : Table) : Prop where
  pointer : t.contracts[0]? = some ((Table.contract t) 0) ∧ ((Table.contract t) 0).kind = 2 ∧ ((Table.contract t) 0).never = 0 ∧
    ((Table.contract t) 0).inn = argumentRegs ∧ ((Table.contract t) 0).out = passedRegs ∧ ((Table.contract t) 0).args = 0#128 ∧
    ((Table.contract t) 0).ret = 0#128 ∧ ((Table.contract t) 0).keeps = savedRegs ∧ ((Table.contract t) 0).part = 0 ∧ ((Table.contract t) 0).quiet = 0
  contract : ∀ (k : Nat) (c : Contract), t.contracts[k]? = some c → k ≠ 0 →
    t.rows[c.entry]? = some ((Table.row t) c.entry) ∧ contractOk c k ((Table.row t) c.entry) = true
  row : ∀ (k : Nat) (r : Row), t.rows[k]? = some r → r.owner ≠ 0 → Row.Fits t r

theorem allFrom_iff {p : Nat → Bool} {k n : Nat} : allFrom p k n = true ↔ ∀ j, k ≤ j → j < n → p j = true := by
  unfold allFrom
  rw [List.all_eq_true]
  constructor
  · intro h j a b
    have := h (j - k) (List.mem_range.mpr (by omega))
    rw [show k + (j - k) = j by omega] at this
    exact this
  · intro h j m
    have := List.mem_range.mp m
    exact h (k + j) (by omega) (by omega)

theorem facts (h : accept t = true) : Facts t := by
  unfold accept at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, some⟩, zero⟩, cs⟩, rs⟩ := h
  have cs := allFrom_iff.mp cs
  have rs := allFrom_iff.mp rs
  unfold reservedOk at zero
  simp only [Bool.and_eq_true, beq_iff_eq] at zero
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨owner, a⟩, b⟩, _⟩, c⟩, d⟩, e⟩, g⟩, h⟩, i⟩, q⟩ := zero
  refine ⟨⟨contract_some ?_, a, b, c, d, e, g, h, i, q⟩, ?_, ?_⟩
  · exact Nat.lt_trans Nat.zero_lt_one (Nat.blt_eq.mp some)
  · intro k c e n
    obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.mp e
    have ok := cs k (by omega) l
    unfold Table.contractAccepted at ok
    rw [contract_of e] at ok
    dsimp only at ok
    split at ok
    · rename_i b; exact ⟨row_some (Nat.blt_eq.mp b), ok⟩
    · cases ok
  · intro k r e n
    obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.mp e
    have nz : k ≠ 0 := by
      intro z; subst z; rw [row_of e] at owner; exact n owner
    have ok := rs k (by omega) l
    unfold Table.rowAccepted at ok
    rw [row_of e] at ok
    dsimp only at ok
    split at ok
    · rename_i b
      simp only [Bool.and_eq_true, Nat.blt_eq] at b
      exact ⟨row_some b.1.1.1, row_some b.1.1.2, contract_some b.1.2, contract_some b.2, ok⟩
    · cases ok

-- What any contract in the table provides, contract 0 included.
theorem cases_of (f : Facts t) {g : Nat} (h : t.contracts[g]? = some ((Table.contract t) g)) :
    (g ≠ 0 ∧ t.rows[((Table.contract t) g).entry]? = some ((Table.row t) ((Table.contract t) g).entry) ∧
      bodyOk ((Table.contract t) g) g ((Table.row t) ((Table.contract t) g).entry) = true ∧
      (((Table.contract t) g).kind = 0 ∨ ((Table.contract t) g).kind = 1 ∧ Plain ((Table.contract t) g) ∧
        Under resultRegs ((Table.contract t) g).out ∧ (((Table.contract t) g).never = 1 ∨ Under savedRegs ((Table.contract t) g).keeps))) ∨
      ((Table.contract t) g).kind = 2 ∧ Plain ((Table.contract t) g) ∧ Under carriedRegs ((Table.contract t) g).inn ∧
        Under ((Table.contract t) g).out passedRegs ∧ Under ((Table.contract t) g).keeps savedRegs ∧ ((Table.contract t) g).part = 0 := by
  by_cases z : g = 0
  · subst z
    obtain ⟨_, a, _, c, d, e, g, h, p, _⟩ := f.pointer
    refine .inr ⟨a, ⟨?_, e, g⟩, ?_, ?_, ?_, p⟩
    · rw [c]; exact fun _ h => h
    · rw [c]; exact within_iff.mp (by decide)
    · rw [d]; exact fun _ h => h
    · rw [h]; exact fun _ h => h
  · obtain ⟨here, ok⟩ := f.contract g _ h z
    rcases (contract_cases ok).2 with ⟨b, a⟩ | x
    · exact .inl ⟨z, here, b, a⟩
    · exact .inr x

theorem owed_row {k : Nat} {r : Row} {c : Contract} (h : t.rows[k]? = some r) (g : t.contracts[r.callee]? = some c) :
    owed t (.row k) = c.keeps := by
  unfold owed; dsimp only; rw [h]; dsimp only; rw [g]

-- No contract promises what belongs to an activation, and no direct argument or result is one of bankRegs.
theorem plain (f : Facts t) {g : Nat} (h : t.contracts[g]? = some ((Table.contract t) g)) :
    Under (((Table.contract t) g).out ||| ((Table.contract t) g).ret) (~~~frameRegs) ∧
      Under (((Table.contract t) g).args ||| ((Table.contract t) g).ret) (~~~bankRegs) := by
  by_cases z : g = 0
  · subst z
    obtain ⟨_, _, _, _, a, c, b, _⟩ := f.pointer
    rw [a, b, c]; exact ⟨within_iff.mp (by decide), within_iff.mp (by decide)⟩
  · exact (contract_cases (f.contract g _ h z).2).1

-- What a function must do before it returns: keep the slots R its caller relies on, either because its contract says so and
-- they were valid on entry (E), or because the caller finds them unset (loose).
structure Owes (c : Contract) (E : Nat → Prop) (loose : Bool) (R : Nat → Prop) (p : Mask) (n : Bool) : Prop where
  slots : ∀ j, R j → loose = true ∧ has unsetRegs j = true ∨ has c.out j = true ∧ (E j ∨ has (loses c) j = true)
  result : Under p c.ret
  never : n = true → c.never = 1

-- The slot still holds what the caller left there, if that was the Arm value (E).
def Held (c : Contract) (E : Nat → Prop) (X : Nat → V) (as : List (Frame V)) (j : Nat) : Prop :=
  (c.early = 1 ∧ c.part = 0) ∧ (has (c.keeps &&& savedRegs &&& ~~~bankRegs) j = true → E j → ∀ f rest, as = f :: rest → X j = f.regs j)

-- Only what a call may change is unset.
def Tame (U : Nat → Bool) : Prop := ∀ j, U j = true → has volatileRegs j = true

-- A local is right but for what nothing has set.
def Near (t : Table) (g : Nat) (O U : Nat → Bool) (m : Mask) (l a : Nat → V) : Prop :=
  ∀ j, has m j = true → blank t g O U j = true ∨ l j = a j

-- Registers that are the caller's still in row k and mean nothing to the function.
abbrev Table.vague (t : Table) (k : Nat) : Mask := Row.vague ((Table.row t) k) ((Table.contract t) ((Table.row t) k).owner)

-- What row k says is right, but for those.
def Said (t : Table) (k : Nat) (O U : Nat → Bool) (m : Mask) (l a : Nat → V) : Prop :=
  ∀ j, has m j = true → has (Table.vague t k) j = true ∨ blank t ((Table.row t) k).owner O U j = true ∨ l j = a j

structure Stands (t : Table) (k : Nat) (L X A : Nat → V) (O U : Nat → Bool) (E : Nat → Prop) (as : List (Frame V)) : Prop where
  row : t.rows[k]? = some ((Table.row t) k)
  real : ((Table.row t) k).owner ≠ 0
  tame : Tame U
  loc : Said t k O U ((Table.row t) k).loc L A
  slot : Said t k O U ((Table.row t) k).slot X A
  kept : ∀ j, has ((Table.row t) k).kept j = true → E j → U j = true ∨ X j = A j
  old : ∀ j, has ((Table.row t) k).old j = true → Held ((Table.contract t) ((Table.row t) k).owner) E X as j

-- What holds of landing pad h of the call at row k: what it takes from the locals is right, and of bankRegs it is what the callee keeps.
def Pad (t : Table) (k h : Nat) (o u : Nat → Bool) (l a : Nat → V) : Prop :=
  Said t h o u ((Table.row t) h).loc l a ∧ (∀ j, has ((Table.row t) h).loc j = true → has bankRegs j = true → has (Table.vague t h) j = true ∨ has (owed t (.row k)) j = true) ∧
    ((Table.row t) h).kind = 5 ∧ ((Table.row t) h).owner = ((Table.row t) k).owner

-- What must hold of the rows at which suspended activations continue, once the callee returns with the slots R valid
-- and registers p as its direct result, or never returns (n).
inductive Frames (t : Table) : Bool → (Nat → Prop) → Mask → List (Frame V) → List (Frame V) → Prop where
  | nil {n : Bool} {R : Nat → Prop} {p : Mask} : Frames t n R p [] []
  | outside {n n' : Bool} {R R' : Nat → Prop} {p : Mask} {g : Nat} {l a : Nat → V} {x y : Bool} {i o i' u : Nat → Bool} {cs as : List (Frame V)} :
      (∀ j, has resultRegs j = true → R j) → (∀ j, R' j → has passedRegs j = true) → (n' = true → silent t g = true) →
      Frames t n' R' 0#128 cs as → Frames t n R p (⟨.outside g, l, x, i, i'⟩ :: cs) (⟨.outside g, a, y, o, u⟩ :: as)
  | row {n n' : Bool} {R R' E : Nat → Prop} {p p' : Mask} {k : Nat} {l a : Nat → V} {x y : Bool} {i o i' u : Nat → Bool} {cs as : List (Frame V)} :
      t.rows[k]? = some ((Table.row t) k) → ((Table.row t) k).owner ≠ 0 → Tame u → (∀ j, R j → has ((Table.contract t) ((Table.row t) k).callee).out j = true) →
      (n = false → t.rows[((Table.row t) k).next]? = some ((Table.row t) ((Table.row t) k).next) ∧
        ((Table.row t) ((Table.row t) k).next).owner = ((Table.row t) k).owner ∧ Under ((Table.row t) k).unset volatileRegs ∧
        (∀ j, has ((Table.row t) ((Table.row t) k).next).loc j = true → has (Table.vague t ((Table.row t) k).next) j = true ∨ has ((Table.row t) k).unset j = true ∨
          has ((Table.row t) k).toLocal j = true ∨ (has (owed t (.row k)) j = true ∨ has frameRegs j = true) ∧
            (blank t ((Table.row t) k).owner o u j = true ∨ l j = a j)) ∧
        (∀ j, has ((Table.row t) ((Table.row t) k).next).slot j = true → has (Table.vague t ((Table.row t) k).next) j = true ∨ has ((Table.row t) k).unset j = true ∨
          undefined t ((Table.row t) k).owner o j = true ∧ has (owed t (.row k)) j = true ∨
          has frameRegs j = false ∧ (has ((Table.row t) k).toSlot j = true ∨ R j)) ∧
        (∀ j, has ((Table.row t) ((Table.row t) k).next).kept j = true →
          has frameRegs j = false ∧ (E j → has ((Table.row t) k).toSlot j = true ∨ R j)) ∧
        (∀ j, has ((Table.row t) ((Table.row t) k).next).old j = false)) →
      (∀ j, has ((Table.row t) k).toLocal j = true ∨ has ((Table.row t) k).toSlot j = true →
        has p j = true ∧ has ((Table.contract t) ((Table.row t) k).callee).ret j = true ∧ has frameRegs j = false) →
      (((Table.row t) k).other = nowhere ∨ Pad t k ((Table.row t) k).other o u l a) →
      Owes ((Table.contract t) ((Table.row t) k).owner) E y R' p' n' →
      Frames t n' R' p' cs as → Frames t n R p (⟨.row k, l, x, i, i'⟩ :: cs) (⟨.row k, a, y, o, u⟩ :: as)

-- What Ctx holds while frames unwind.
def Reached (brings : Option (Nat → V)) (U : Nat → Bool) (X A : Nat → V) : Prop :=
  Tame U ∧ (∀ j, has shownRegs j = true → U j = true ∨ X j = A j) ∧ ∀ v, brings = some v → Agree bankRegs X v

inductive Rel (t : Table) : Emitted V B → Arm V B → Prop where
  | run {k : Nat} {L X A : Nat → V} {loose n : Bool} {m : Int → B} {cs as : List (Frame V)} {R E : Nat → Prop} {p : Mask} {O U : Nat → Bool}
      {S : Int → Option V} :
      Stands t k L X A O U E as → Owes ((Table.contract t) ((Table.row t) k).owner) E loose R p n → Frames t n R p cs as →
      Rel t ⟨.run k, L, X, m, cs⟩ ⟨.run k, A, loose, m, as, O, U, S⟩
  | outside {g : Nat} {L X A : Nat → V} {loose n : Bool} {m : Int → B} {cs as : List (Frame V)} {R : Nat → Prop} {O U : Nat → Bool}
      {S : Int → Option V} :
      Agree carriedRegs X A → (∀ j, R j → has passedRegs j = true) → (n = true → silent t g = true) →
      Frames t n R 0#128 cs as → Rel t ⟨.outside g, L, X, m, cs⟩ ⟨.outside g, A, loose, m, as, O, U, S⟩
  | unwind {q : Nat} {brings : Option (Nat → V)} {L X A : Nat → V} {loose n : Bool} {m : Int → B} {cs as : List (Frame V)} {R : Nat → Prop} {p : Mask}
      {O U : Nat → Bool} {S : Int → Option V} :
      Reached brings U X A → Frames t n R p cs as → Rel t ⟨.unwind q brings, L, X, m, cs⟩ ⟨.unwind q brings, A, loose, m, as, O, U, S⟩
  | seek {q h k : Nat} {brings : Option (Nat → V)} {l a L X A : Nat → V} {loose n x y : Bool} {i o i' u : Nat → Bool} {m : Int → B} {cs as : List (Frame V)}
      {R : Nat → Prop} {p : Mask} {O U : Nat → Bool} {S : Int → Option V} :
      Reached brings U X A → Frames t n R p (⟨.row k, l, x, i, i'⟩ :: cs) (⟨.row k, a, y, o, u⟩ :: as) →
      (h = nowhere ∨ Pad t k h o u l a) →
      Rel t ⟨.seek q brings h, L, X, m, ⟨.row k, l, x, i, i'⟩ :: cs⟩ ⟨.seek q brings h, A, loose, m, ⟨.row k, a, y, o, u⟩ :: as, O, U, S⟩

-- One step of each machine under the same input.
def Match (t : Table) : Out (Emitted V B) V B W → Out (Arm V B) V B W → Prop
  | .next c e, .next a e' => e = e' ∧ Rel t c a
  | .halt h, .halt h' => h = h'
  | _, .breach _ => True
  | _, _ => False

theorem breach_ok {o : Out (Emitted V B) V B W} {b : Breach} : Match t o (.breach b) := by cases o <;> trivial
theorem match_unless {c : Prop} {_ : Decidable c} {b : Breach} {o : Out (Emitted V B) V B W} {o' : Out (Arm V B) V B W} (h : ¬ c → Match t o o') :
    Match t o (if c then .breach b else o') := by
  by_cases e : c
  · rw [ite_eq_left e]; exact breach_ok
  · rw [ite_eq_right e]; exact h e

-- What the Arm program finds in what is indeterminate: what the emitted program has there.
structure Told (t : Table) (w : World V B I) (c : Emitted V B) (u : Input V B I W) (o : Out (Emitted V B) V B W) (g : Junk V B) : Prop where
  read : g.read = finds t c
  shown : ∀ c' e, o = .next c' e → g.shown = c'.slots
  bytes : ∀ k i others r, c.mode = .run k → u = .go i others → t.rows[k]? = some r →
    g.bytes = (w.c k (w.pick r.names (over r.load c.slots c.locals)) c.mem i).mem

theorem lax_some {v : Nat → V} {U : Nat → Bool} {A : Nat → V} {j : Nat} : lax (some v) U A j = if U j = true then v j else A j := rfl

theorem pick_eq {m : Mask} {f g : Nat → V} (h : Agree m f g) : w.pick m f = w.pick m g := by
  funext j
  unfold World.pick
  cases e : has m j with
  | false => rfl
  | true => exact h j e

theorem over_in {m : Mask} {v f : Nat → V} {j : Nat} (h : has m j = true) : over m v f j = v j := by
  unfold over; rw [ite_eq_left h]

theorem over_out {m : Mask} {v f : Nat → V} {j : Nat} (h : has m j = false) : over m v f j = f j := by
  unfold over; rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem silent_of {g : Nat} {c : Contract} (h : t.contracts[g]? = some c) : silent t g = (c.never == 1) := by
  unfold silent; rw [h]

theorem undefined_plain {g : Nat} {O : Nat → Bool} {j : Nat} (h : has bankRegs j = false) : undefined t g O j = false := by
  unfold undefined; split <;> first | rfl | rw [h]; rfl

theorem blank_or {g : Nat} {O U : Nat → Bool} {j : Nat} : blank t g O U j = true ↔ undefined t g O j = true ∨ U j = true := by
  unfold blank; rw [Bool.or_eq_true]

theorem blank_plain {g : Nat} {O U : Nat → Bool} {j : Nat} (h : has bankRegs j = false) : blank t g O U j = U j := by
  unfold blank; rw [undefined_plain h, Bool.false_or]

theorem tame_not {U : Nat → Bool} (h : Tame U) {j : Nat} (s : has savedRegs j = true) : U j = false := by
  cases e : U j with
  | false => rfl
  | true => rw [volatile_saved (h j e)] at s; cases s

theorem tame_unsets {m : Mask} {U : Nat → Bool} : Tame (unsets m U) := fun j h => by
  unfold unsets at h; rw [Bool.and_eq_true] at h; exact h.1

theorem unsets_old {m : Mask} {U : Nat → Bool} (h : Tame U) {j : Nat} (x : U j = true) : unsets m U j = true := by
  unfold unsets; rw [h j x, x, Bool.or_true]; rfl

theorem unsets_new {m : Mask} {U : Nat → Bool} {j : Nat} (v : has volatileRegs j = true) (x : has m j = true) : unsets m U j = true := by
  unfold unsets; rw [v, x]; rfl

theorem undefined_of {g : Nat} {c : Contract} {O : Nat → Bool} {j : Nat} (h : t.contracts[g]? = some c) :
    undefined t g O j = (has bankRegs j && c.undef.testBit j && O j) := by unfold undefined; rw [h]

-- Entering a function: directly, or through a pointer when only the convention is known.
theorem enter (f : Facts t) {g : Nat} {ptr loose known n : Bool} {direct : Mask} {L X A : Nat → V} {m : Int → B} {mode : Mode V}
    {cs as : List (Frame V)} {R : Nat → Prop} {O U : Nat → Bool} {S : Int → Option V} {says : Option W} {v : Nat → V}
    (usable : ptr = false → t.contracts[g]? = some ((Table.contract t) g)) (tame : Tame U)
    (slots : ∀ j, has (if ptr then argumentRegs else ((Table.contract t) g).inn) j = true → blank t g O U j = true ∨ X j = A j)
    (given : ptr = false → ∀ j, has ((Table.contract t) g).args j = true → U j = true ∨ over direct L X j = A j)
    (never : n = true → ptr = false ∧ ((Table.contract t) g).never = 1)
    (through : ptr = true → loose = true)
    (kept : ∀ j, R j → loose = true ∧ has unsetRegs j = true ∨
      has (if ptr then passedRegs else ((Table.contract t) g).out) j = true ∧
        ((U j = true ∨ X j = A j) ∨ ptr = false ∧ has (loses ((Table.contract t) g)) j = true))
    (top : ((Table.contract t) g).part = 0 → ∀ f rest, as = f :: rest → A 31 = f.regs 31)
    (told : ∀ c' e, cEnter t w g ptr direct says L X m cs = .next c' e → v = c'.slots)
    (frames : Frames t n R (if ptr then 0#128 else ((Table.contract t) g).ret) cs as) :
    Match t (cEnter t w g ptr direct says L X m cs) (armEnter t w g ptr loose known (some v) says ⟨mode, A, loose, m, as, O, U, S⟩) := by
  unfold cEnter at told ⊢
  unfold armEnter
  cases found : t.contracts[g]? with
  | none =>
    cases ptr with
    | true => exact breach_ok
    | false => have := usable rfl; rw [found] at this; cases this
  | some c =>
    have ce := contract_of found
    subst ce
    rw [found] at told
    dsimp only at told ⊢
    refine match_unless fun struck => ?_
    have valid : ptr = false ∨ Under ((Table.contract t) g).inn argumentRegs → Near t g O U ((Table.contract t) g).inn X A := by
      intro a j h
      apply slots j
      cases ptr with
      | false => exact h
      | true => exact a.resolve_left (fun e => by cases e) j h
    rcases cases_of f found with ⟨nz, here, body, kind⟩ | ⟨k2, ⟨inn, _, noret⟩, saved, out, _, _⟩
    · have k2 : ¬ ((Table.contract t) g).kind = 2 := by rcases kind with a | a <;> omega
      rw [ite_eq_right k2, ite_eq_right k2]
      by_cases bad : ((Table.contract t) g).kind = 0 ∧ ptr = true
      · rw [ite_eq_left bad, ite_eq_left bad]; exact breach_ok
      · rw [ite_eq_right bad, ite_eq_right bad]
        refine match_unless fun framed => ?_
        have framed := Classical.not_not.mp framed
        have conv : ptr = true → Plain ((Table.contract t) g) ∧ Under resultRegs ((Table.contract t) g).out := by
          intro p
          rcases kind with a | a
          · exact absurd ⟨a, p⟩ bad
          · exact ⟨a.2.1, a.2.2.1⟩
        have valid := valid (by cases ptr with
          | false => exact .inl rfl
          | true => exact .inr (conv rfl).1.1)
        unfold bodyOk at body
        simp only [Bool.and_eq_true, beq_iff_eq] at body
        obtain ⟨⟨⟨⟨⟨⟨⟨owner, loc⟩, slot⟩, free⟩, _⟩, old⟩, _⟩, _⟩ := body
        have fresh : Under ((Table.contract t) g).unset volatileRegs := fun j h => by
          have := apart_of free h
          simp only [has_or, Bool.or_eq_false_iff] at this
          exact volatile_not (m := savedRegs ||| frameRegs) (fun _ h => h) (by rw [has_or, this.1.1.1.1, this.1.1.1.2]; rfl) (has_lt h)
        have nothing : Table.vague t ((Table.contract t) g).entry = Row.vague ((Table.row t) ((Table.contract t) g).entry) ((Table.contract t) g) := by
          unfold Table.vague; rw [owner]
        have mine : ∀ {j}, blank t g O U j = true →
            blank t g (if ((Table.contract t) g).part = 1 then O else fun _ => true) (unsets ((Table.contract t) g).unset U) j = true := by
          intro j u
          rw [blank_or] at u ⊢
          refine u.imp (fun u => ?_) (unsets_old tame)
          rw [undefined_of found] at u ⊢
          by_cases part : ((Table.contract t) g).part = 1
          · rw [ite_eq_left part]; exact u
          · rw [ite_eq_right part]; simp only [Bool.and_eq_true] at u ⊢; exact ⟨u.1, trivial⟩
        have said : ∀ {m m' : Mask} {x : Nat → V}, within m (m' ||| Row.vague ((Table.row t) ((Table.contract t) g).entry) ((Table.contract t) g) ||| ((Table.contract t) g).unset) = true →
            Near t g O U m' x A → Said t ((Table.contract t) g).entry (if ((Table.contract t) g).part = 1 then O else fun _ => true)
              (unsets ((Table.contract t) g).unset U) m x A := by
          intro m m' x a b j h
          have c := within_iff.mp a j h
          rw [has_or, has_or, Bool.or_eq_true, Bool.or_eq_true] at c
          rcases c with (c | c) | c
          · exact .inr ((b j c).imp (fun u => by rw [owner]; exact mine u) id)
          · exact .inl (by rw [nothing]; exact c)
          · exact .inr (.inl (blank_or.mpr (.inr (unsets_new (fresh j c) c))))
        refine ⟨rfl, .run (E := fun j => unsets ((Table.contract t) g).unset U j = true ∨ X j = A j) ⟨here, ?_, tame_unsets, said loc ?_, said slot valid, fun j _ h => h, ?_⟩ ?_ frames⟩
        · rw [owner]; exact nz
        · intro j a
          rw [over_in a]
          cases ptr with
          | false => exact (given rfl j a).imp (fun u => blank_or.mpr (.inr u)) id
          | true => rw [(conv rfl).1.2.1, has_zero] at a; cases a
        · intro j h
          rw [owner]
          have early : ((Table.contract t) g).early = 1 ∧ ((Table.contract t) g).part = 0 := by
            rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at old
            rcases old with e | e
            · exact e
            · rw [e, has_zero] at h; cases h
          refine ⟨early, fun s e f rest eq => ?_⟩
          have v : has (vow t g) j = true := by unfold vow; rw [found]; dsimp only; rw [ite_eq_left early]; exact s
          have c : has carriedRegs j = true := by
            unfold carriedRegs
            rw [has_and, has_and, Bool.and_eq_true, Bool.and_eq_true] at s
            rw [has_and, s.1.2, s.2]; rfl
          rw [e.resolve_left (by rw [tame_not tame_unsets (carried_saved j c)]; exact Bool.false_ne_true)]
          rcases carried_two c with e | e
          · subst e
            subst eq
            exact framed v
          · subst e; exact top early.2 f rest eq
        · rw [owner]
          refine ⟨fun j h => ?_, ?_, fun h => (never h).2⟩
          · rcases kept j h with x | ⟨o, e⟩
            · exact .inl x
            · have e := e.imp (fun e => e.imp (unsets_old (m := ((Table.contract t) g).unset) tame) id) id
              cases ptr with
              | false => exact .inr ⟨o, e.imp id (·.2)⟩
              | true => exact (passed_cases o).elim (fun x => .inr ⟨(conv rfl).2 j x, .inl (e.resolve_right fun e => by cases e.1)⟩) (fun x => .inl ⟨through rfl, x⟩)
          · intro j h
            cases ptr with
            | false => exact h
            | true => rw [ite_eq_left rfl, has_zero] at h; cases h
    · rw [ite_eq_left k2] at told
      rw [ite_eq_left k2, ite_eq_left k2]
      have told : v = X := told _ _ rfl
      subst told
      have all : ∀ j, has ((Table.contract t) g).inn j = true → U j = true ∨ v j = A j := fun j h => by
        have := valid (.inr inn) j h
        rwa [blank_plain (out_of arguments_plain (inn j h))] at this
      have ret : (if ptr = true then 0#128 else ((Table.contract t) g).ret) = 0#128 := by
        cases ptr with
        | false => exact noret
        | true => rfl
      rw [ret] at frames
      refine match_unless fun _ => ?_
      refine ⟨?_, .outside (fun j h => (all j (saved j h)).resolve_left (by rw [tame_not tame (carried_saved j h)]; exact Bool.false_ne_true)) (fun j h => ?_) ?_ frames⟩
      · rw [pick_eq (g := lax (some v) U A) fun j h => ?_]
        rw [lax_some]
        cases u : U j with
        | true => rfl
        | false => exact (all j h).resolve_left (by rw [u]; exact Bool.false_ne_true)
      · rcases kept j h with x | ⟨o, _⟩
        · exact unset_passed j x.2
        · cases ptr with
          | false => exact out j o
          | true => exact o
      · intro h; rw [silent_of found, (never h).2]; rfl

theorem after_of {r : Row} {c : Contract} {F P : Nat → Bool} (h : t.contracts[r.callee]? = some c) {j : Nat} :
    after t r F P j = true ↔ has volatileRegs j = true ∧ (has r.unset j = true ∨ (has c.out j = true ∨ has c.ret j = true) ∧ F j = true ∨ has c.keeps j = true ∧ P j = true) := by
  unfold after
  rw [h]
  simp only [Bool.and_eq_true, Bool.or_eq_true, has_or, or_assoc]

-- Returning with the owed slots valid and the direct result in `res`.
theorem returns (f : Facts t) {R : Nat → Prop} {p vowed : Mask} {res X A v : Nat → V} {s : Arm V B} {cs : List (Frame V)} {F : Nat → Bool} {says : Option W}
    (frames : Frames t false R p cs s.stack) (tame : Tame F) (void : (if s.loose = true then unsets (~~~resultRegs) s.void else s.void) = F)
    (back : ∀ f rest, s.stack = f :: rest → (has (owed t f.site ||| vowed) 29 = true → A 29 = f.regs 29) → ∀ j, has (owed t f.site) j = true → A j = f.regs j)
    (slots : ∀ f rest, s.stack = f :: rest → (has (owed t f.site ||| vowed) 29 = true → A 29 = f.regs 29) → ∀ j, R j → F j = true ∨ X j = A j)
    (result : ∀ j, has p j = true → F j = true ∨ res j = A j)
    (told : ∀ c' e, cReturn t w says res X s.mem cs = .next c' e → v = c'.slots) :
    Match t (cReturn t w says res X s.mem cs) (armReturn t w vowed (some v) says s A) := by
  obtain ⟨mode, _, loose, m, as, own, U, S⟩ := s
  dsimp only at frames slots back void told
  unfold cReturn at told ⊢
  unfold armReturn
  dsimp only
  rw [void]
  cases frames with
  | nil => exact rfl
  | outside r sub never rest =>
    dsimp only at told ⊢
    refine match_unless fun framed => ?_
    have slots := slots _ _ rfl (Classical.not_not.mp framed)
    have told : v = X := told _ _ rfl
    subst told
    have all : ∀ j, has resultRegs j = true → F j = true ∨ v j = A j := fun j h => slots j (r j h)
    refine ⟨?_, .outside (fun j h => (all j (carried_results j h)).resolve_left (by rw [tame_not tame (carried_saved j h)]; exact Bool.false_ne_true)) sub never rest⟩
    rw [pick_eq (g := lax (some v) F A) fun j h => ?_]
    rw [lax_some]
    cases u : F j with
    | true => rfl
    | false => exact (all j h).resolve_left (by rw [u]; exact Bool.false_ne_true)
  | row here real quiet outs go res' handler owes rest =>
    rename_i n' R' E p' k l a x y i o i' u cs as
    obtain ⟨next, owner, free, loc, slot, kept, old⟩ := go rfl
    have fit := f.row k _ here real
    dsimp only
    refine match_unless fun framed => ?_
    have framed := Classical.not_not.mp framed
    have slots := slots _ _ rfl framed
    have back := back _ _ rfl framed
    rw [here]
    dsimp only
    -- what the callee has left unset stays so
    have leaves : ∀ {j}, has ((Table.contract t) ((Table.row t) k).callee).out j = true ∨ has ((Table.contract t) ((Table.row t) k).callee).ret j = true →
        F j = true → after t ((Table.row t) k) F u j = true := fun h x => (after_of fit.callee).mpr ⟨tame _ x, .inr (.inl ⟨h, x⟩)⟩
    have into : ∀ j, has frameRegs j = false → has ((Table.row t) k).toSlot j = true ∨ R j →
        after t ((Table.row t) k) F u j = true ∨ over ((Table.row t) k).toSlot res X j = over frameRegs a A j := by
      intro j z h
      rw [over_out z]
      cases e : has ((Table.row t) k).toSlot j with
      | true =>
        rw [over_in e]
        obtain ⟨p, q, _⟩ := res' j (.inr e)
        exact (result j p).imp (leaves (.inr q)) id
      | false =>
        rw [over_out e]
        cases h with
        | inl x => rw [e] at x; cases x
        | inr x => exact (slots j x).imp (leaves (.inl (outs j x))) id
    have still : ∀ {j}, undefined t ((Table.row t) k).owner o j = true → has (owed t (.row k)) j = true →
        undefined t ((Table.row t) k).owner (fun j => o j && has (owed t (.row k)) j) j = true := by
      intro j u k
      unfold undefined at u ⊢
      split at u
      · cases u
      · rw [Bool.and_eq_true] at u ⊢; exact ⟨u.1, by dsimp only; rw [u.2, k]; rfl⟩
    have new : ∀ {j}, has ((Table.row t) k).unset j = true → after t ((Table.row t) k) F u j = true := fun h => (after_of fit.callee).mpr ⟨free _ h, .inl h⟩
    refine ⟨rfl, .run (E := E) ⟨next, ?_, fun j h => ((after_of fit.callee).mp h).1, fun j h => (loc j h).imp id fun loc => ?_, fun j h => (slot j h).imp id fun s => ?_,
      fun j h en => into j (kept j h).1 ((kept j h).2 en), fun j h => by rw [old j] at h; cases h⟩ ?_ rest⟩
    · rw [owner]; exact real
    · rw [owner]
      rcases loc with loc | loc
      · exact .inl (blank_or.mpr (.inr (new loc)))
      cases e : has ((Table.row t) k).toLocal j with
      | true =>
        obtain ⟨p, q, z⟩ := res' j (.inl e)
        rw [over_in e, over_out z]
        exact (result j p).imp (fun x => blank_or.mpr (.inr (leaves (.inr q) x))) id
      | false =>
        rw [over_out e]
        obtain ⟨keep, near⟩ := loc.resolve_left (by rw [e]; exact Bool.false_ne_true)
        rcases near with b | eq
        · refine .inl (blank_or.mpr ((blank_or.mp b).imp (fun u => ?_) fun x => ?_))
          · have b : has bankRegs j = true := by
              cases b : has bankRegs j with
              | true => rfl
              | false => rw [undefined_plain b] at u; cases u
            exact still u (keep.resolve_right (by rw [bank_frame b]; exact Bool.false_ne_true))
          · have k := keep.resolve_right (by rw [volatile_frame (quiet j x)]; exact Bool.false_ne_true)
            exact (after_of fit.callee).mpr ⟨quiet j x, .inr (.inr ⟨by rw [← owed_row here fit.callee]; exact k, x⟩)⟩
        · refine .inr ?_
          rw [eq]
          cases z : has frameRegs j with
          | true => rw [over_in z]
          | false =>
            rw [over_out z]
            exact (back j (keep.resolve_right (by rw [z]; exact Bool.false_ne_true))).symm
    · rw [owner]
      rcases s with s | s | s
      · exact .inl (blank_or.mpr (.inr (new s)))
      · exact .inl (blank_or.mpr (.inl (still s.1 s.2)))
      · exact (into j s.1 s.2).imp (fun x => blank_or.mpr (.inr x)) id
    · rw [owner]; exact owes

-- What the C statement and the stores of a row leave.
structure Left (t : Table) (r : Row) (L X A X0 : Nat → V) (O U : Nat → Bool) (E : Nat → Prop) : Prop where
  loc : Near t r.owner O U (Row.after r) L A
  slot : Near t r.owner O U (Row.slots r) X A
  kept : ∀ j, has (Row.keeps r ((Table.contract t) r.owner)) j = true → E j → U j = true ∨ X j = A j
  holds : ∀ j, has (Row.holds r) j = true → X j = X0 j

theorem loads {r : Row} {L X A : Nat → V} {O U : Nat → Bool} (loc : Near t r.owner O U r.loc L A) (slot : Near t r.owner O U r.slot X A) :
    Near t r.owner O U (Row.loaded r) (over r.load X L) A := by
  intro j h
  unfold Row.loaded at h
  simp only [has_or, has_and, has_not, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨a, _, b⟩ | ⟨a, b⟩
  · rw [over_out b]; exact loc j a
  · rw [over_in a]; exact slot j b

theorem left_by {r : Row} {L X A u v : Nat → V} {O U q : Nat → Bool} {E : Nat → Prop} (own : t.contracts[r.owner]? = some ((Table.contract t) r.owner))
    (loc : Near t r.owner O U r.loc L A) (slot : Near t r.owner O U r.slot X A)
    (kept : ∀ j, has r.kept j = true → E j → U j = true ∨ X j = A j) (sets : Under r.sets r.writes) (same : ∀ j, has r.sets j = true → has (Row.moving r) j = false → u j = v j) :
    Left t r (over r.sets u (over r.load X L)) (over r.store (over r.sets u (over r.load X L)) (over r.spoil u X))
      (over r.writes v A) X (fun j => if has r.writes j = true then q j else O j) (fun j => !has r.writes j && U j) E := by
  have loaded := loads loc slot
  -- a register the instruction does not write stays unset
  have stays : ∀ {j}, has r.writes j = false → blank t r.owner O U j = true →
      blank t r.owner (fun j => if has r.writes j = true then q j else O j) (fun j => !has r.writes j && U j) j = true := by
    intro j n b
    rw [blank_or] at b ⊢
    refine b.imp (fun x => ?_) (fun x => by rw [n, x]; rfl)
    rw [undefined_of own] at x ⊢
    rw [n]; exact x
  have done : Near t r.owner (fun j => if has r.writes j = true then q j else O j) (fun j => !has r.writes j && U j) (Row.after r) (over r.sets u (over r.load X L)) (over r.writes v A) := by
    intro j h
    unfold Row.after at h
    simp only [has_or, has_and, has_not, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨a, _, b⟩ | ⟨s, _, n⟩
    · cases s : has r.sets j with
      | true => rw [sets j s] at b; cases b
      | false =>
        rw [over_out s, over_out b]
        exact (loaded j a).imp (stays b) id
    · refine .inr ?_; rw [over_in s, over_in (sets j s)]; exact same j s n
  have store : ∀ (m : Mask) (j : Nat), has (m &&& ~~~(Row.lost r)) j = true →
      has m j = true ∧ has r.writes j = false ∧ over r.store (over r.sets u (over r.load X L)) (over r.spoil u X) j = X j ∧ over r.writes v A j = A j := by
    intro m j h
    unfold Row.lost at h
    simp only [has_or, has_diff, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    obtain ⟨a, ⟨b, c⟩, d⟩ := h
    exact ⟨a, b, by rw [over_out c, over_out d], over_out b⟩
  have stored : ∀ j, has (Row.stored r) j = true →
      blank t r.owner (fun j => if has r.writes j = true then q j else O j) (fun j => !has r.writes j && U j) j = true ∨
        over r.store (over r.sets u (over r.load X L)) (over r.spoil u X) j = over r.writes v A j := by
    intro j h
    unfold Row.stored at h
    rw [has_and, Bool.and_eq_true] at h
    rw [over_in h.1]; exact done j h.2
  refine ⟨done, fun j h => ?_, fun j h e => ?_, fun j h => ?_⟩
  · unfold Row.slots at h
    rw [has_or, Bool.or_eq_true] at h
    refine h.elim (fun h => ?_) (stored j)
    obtain ⟨m, n, a, b⟩ := store r.slot j h
    rw [a, b]
    exact (slot j m).imp (stays n) id
  · unfold Row.keeps at h
    rw [has_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨m, n, a, b⟩ := store r.kept j h
      rw [a, b]; exact (kept j m e).imp (fun x => by rw [n, x]; rfl) id
    · rw [has_diff, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h, free⟩ := h
      refine (stored j h).imp (fun x => (blank_or.mp x).resolve_left fun x => ?_) id
      rw [undefined_of own] at x
      simp only [Bool.and_eq_true] at x
      rw [wide_bit (Nat.lt_trans (bank_lt x.1.1) (by decide)), x.1.2] at free; cases free
  unfold Row.holds at h
  rw [has_diff, has_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  rw [over_out h.2.1, over_out h.2.2]

theorem vague_bit {r : Row} {c : Contract} {j : Nat} (h : has (Row.vague r c) j = true) :
    has bankRegs j = true ∧ c.undef.testBit j = true ∧ r.bank.testBit j = true := by
  unfold Row.vague at h
  rw [wide_bit (wide_lt h), first_bit, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.2, h.1.1, h.1.2⟩

theorem row_cases {r next other : Row} {own callee : Contract} (h : rowOk r next other own callee = true) :
    (frameTests r next other own callee).all id = true ∧ Under r.names ((Row.loaded r) &&& r.reads) ∧ Under r.sets r.writes ∧
      (r.kind = 0 ∧ flowOk r next other own = true ∨
        r.kind = 1 ∧ callOk r next other own callee = true ∨ r.kind = 2 ∧ retOk r own = true ∨
        r.kind = 3 ∧ tailOk r own callee = true ∨
        r.kind = 5 ∧ handlerOk r next other own = true ∨ r.kind = 4) := by
  unfold rowOk maskTests at h
  rw [List.all_append, Bool.and_eq_true] at h
  obtain ⟨f, h⟩ := h
  simp only [List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Nat.ble_eq, within_iff] at h
  obtain ⟨⟨⟨⟨_, a⟩, b⟩, le⟩, h0, h1, h2, h3, h5⟩ := h
  refine ⟨f, a, b, ?_⟩
  have : r.kind = 0 ∨ r.kind = 1 ∨ r.kind = 2 ∨ r.kind = 3 ∨ r.kind = 5 ∨ r.kind = 4 := by omega
  rcases this with k | k | k | k | k | k
  · exact .inl ⟨k, h0.resolve_left (· k)⟩
  · exact .inr (.inl ⟨k, h1.resolve_left (· k)⟩)
  · exact .inr (.inr (.inl ⟨k, h2.resolve_left (· k)⟩))
  · exact .inr (.inr (.inr (.inl ⟨k, h3.resolve_left (· k)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨k, h5.resolve_left (· k)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr k))))

theorem inner_kind {r next other : Row} {own callee : Contract} (h : rowOk r next other own callee = true) : own.kind ≤ 1 := by
  unfold rowOk maskTests at h
  rw [List.all_append, Bool.and_eq_true] at h
  have h := h.2
  simp only [List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.1.1

theorem loses_pointer (f : Facts t) (j : Nat) : ¬ has (loses ((Table.contract t) 0)) j = true := by
  unfold loses
  obtain ⟨_, _, _, _, _, _, _, keeps, _⟩ := f.pointer
  rw [keeps, has_diff, Bool.and_eq_true, Bool.not_eq_true']
  exact fun h => by rw [bank_saved j h.1] at h; cases h.2

-- What means nothing to a function it has to keep.
theorem undef_kept (f : Facts t) {g : Nat} {O : Nat → Bool} {j : Nat} (own : t.contracts[g]? = some ((Table.contract t) g))
    (inner : ((Table.contract t) g).kind ≤ 1) (u : undefined t g O j = true) (h : has (loses ((Table.contract t) g)) j = true) : False := by
  rcases cases_of f own with ⟨_, _, body, _⟩ | ⟨k2, _⟩
  · unfold bodyOk at body
    simp only [Bool.and_eq_true] at body
    rw [undefined_of own] at u
    simp only [Bool.and_eq_true] at u
    have l : j < 64 := Nat.lt_trans (bank_lt u.1.1) (by decide)
    have k := inside_ok (first_lt _) body.1.2 l u.1.2
    rw [first_bit, word_bit l, Bool.and_eq_true] at k
    unfold loses at h
    rw [has_diff, k.1, Bool.and_eq_true] at h
    cases h.2
  · omega

theorem row_kind {r next other : Row} {own callee : Contract} (h : rowOk r next other own callee = true) :
    (r.kind = 0 → flowOk r next other own = true) ∧ (r.kind = 1 → callOk r next other own callee = true) ∧
      (r.kind = 2 → retOk r own = true) ∧ (r.kind = 3 → tailOk r own callee = true) ∧ (r.kind = 5 → handlerOk r next other own = true) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
    rcases (row_cases h).2.2.2 with e | e | e | e | e | e <;> first | exact e.2 | (exfalso; omega)

-- Continuing at a row the certificate says follows.
theorem goes (r : Row) {L X A : Nat → V} {m : Int → B} {cs as : List (Frame V)} {E R : Nat → Prop} {p : Mask}
    {loose n : Bool} {k : Nat} {loc slot kept old : Mask} {O U : Nat → Bool} {S : Int → Option V}
    (here : t.rows[k]? = some ((Table.row t) k)) (ok : follows r ((Table.contract t) r.owner) ((Table.row t) k) loc slot kept old = true) (real : r.owner ≠ 0) (tame : Tame U)
    (hl : Near t r.owner O U loc L A) (hs : Near t r.owner O U slot X A) (hk : ∀ j, has kept j = true → E j → U j = true ∨ X j = A j)
    (ho : ∀ j, has old j = true → Held ((Table.contract t) r.owner) E X as j)
    (owes : Owes ((Table.contract t) r.owner) E loose R p n) (frames : Frames t n R p cs as) :
    Rel t ⟨.run k, L, X, m, cs⟩ ⟨.run k, A, loose, m, as, O, U, S⟩ := by
  unfold follows at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨owner, l⟩, s⟩, d⟩, o⟩ := ok
  have to : ∀ {m m' : Mask} {x : Nat → V}, within m (m' ||| Row.vague ((Table.row t) k) ((Table.contract t) r.owner)) = true → Near t r.owner O U m' x A →
      Said t k O U m x A := by
    intro m m' x a b j h
    have c := within_iff.mp a j h
    rw [has_or, Bool.or_eq_true] at c
    exact c.symm.imp (fun c => by unfold Table.vague; rw [owner]; exact c) (fun c => by rw [owner]; exact b j c)
  refine .run (E := E) ⟨here, ?_, tame, to l hl, to s hs,
    fun j h => hk j (within_iff.mp d j h), fun j h => by rw [owner]; exact ho j (within_iff.mp o j h)⟩ ?_ frames
  · rw [owner]; exact real
  · rw [owner]; exact owes

theorem handler_of {r : Row} {loc : Mask} (h : handled r ((Table.row t) r.other) ((Table.contract t) r.owner) loc = true) : r.other = nowhere ∨
    (∀ j, has ((Table.row t) r.other).loc j = true → has (Table.vague t r.other) j = true ∨ has loc j = true) ∧ ((Table.row t) r.other).kind = 5 ∧ ((Table.row t) r.other).owner = r.owner := by
  unfold handled at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨⟨h, i⟩, j⟩
  · exact .inl h
  · refine .inr ⟨fun k x => ?_, h, i⟩
    have := within_iff.mp j k x
    rw [has_or, Bool.or_eq_true] at this
    exact this.symm.imp (fun c => by unfold Table.vague; rw [i]; exact c) id

theorem carry_eq {a : Nat} {brings : Option (Nat → V)} {U : Nat → Bool} {X A : Nat → V} (h : Reached brings U X A) : Reached brings U (carry w a X) A := by
  refine ⟨h.1, fun j e => ?_, fun v b j e => ?_⟩ <;> unfold carry <;> rw [ite_eq_right (fun k => by subst k; exact absurd e (by decide))]
  · exact h.2.1 j e
  · exact h.2.2 v b j e

theorem follows_next {r next : Row} {own : Contract} {loc slot kept : Mask} (h : follows r own next loc slot kept 0#128 = true) :
    next.owner = r.owner ∧ Under next.loc (loc ||| Row.vague next own) ∧ Under next.slot (slot ||| Row.vague next own) ∧ Under next.kept kept ∧ ∀ j, has next.old j = false := by
  unfold follows at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1.1, within_iff.mp h.1.1.1.2, within_iff.mp h.1.1.2, within_iff.mp h.1.2, fun j => ?_⟩
  cases e : has next.old j with
  | false => rfl
  | true => have := within_iff.mp h.2 j e; rw [has_zero] at this; cases this

-- Suspended activations that take no direct result accept a callee with one.
theorem frames_ret {n : Bool} {R : Nat → Prop} {p q : Mask} {cs as : List (Frame V)} (h : Frames t n R p cs as)
    (z : p = 0#128) : Frames t n R q cs as := by
  cases h with
  | nil => exact .nil
  | outside a b c d => exact .outside a b c d
  | row a b q o c d e g i => exact .row a b q o c (fun j x => by have := (d j x).1; rw [z, has_zero] at this; cases this) e g i

-- A pointer is right: the function has set its register to the place it says, if z is the address of place 0.
def Points (w : World V B I) (A : Nat → V) (O U : Nat → Bool) (z : Int) (p : Nat) : Prop :=
  ∀ n, n < 32 → p.testBit n = true → w.point (A n) = z + (p / 4294967296 : Nat) ∧ (has bankRegs n = true → O n = false) ∧ U n = false

def Row.pointers (r : Row) (p : Nat) : Prop := p = r.a ∨ p = r.b ∨ p = r.c ∨ p = r.d

-- What the certificate of a row says of the frame, if the function was entered with the registers Z.
structure Anchored (w : World V B I) (c : Contract) (r : Row) (A Z : Nat → V) (z : Int) (S : Int → Option V) (O U : Nat → Bool) : Prop where
  held : ∀ j, has bankRegs j = true → r.bank.testBit j = true → A j = Z j ∧ O j = true
  saved : ∀ j, has bankRegs j = true → r.bank.testBit (j + 10) = true → S (z + c.home j) = some (Z j)
  points : ∀ p, Row.pointers r p → Points w A O U z p
  still : ∀ j, has c.keeps j = true → has savedRegs j = false → A j = Z j
  peak : w.point (Z 31) = z + top

def Row.moved (r : Row) (j : Nat) : Prop := r.moves.testBit j = true ∨ r.moves.testBit (j + 10) = true

-- What `doneOk` says of the registers of bankRegs that an instruction moves.
structure Acts (r : Row) (c : Contract) : Prop where
  saves : ∀ j, has bankRegs j = true → Row.moved r j → c.saves.testBit j = true
  made : ∀ d, d < 32 → r.made.testBit d = true → has r.writes d = true ∧ (has bankRegs d = true → ¬ Row.moved r d)
  gets : ∀ j, has bankRegs j = true → Row.moved r j → has r.writes j = true → r.bank.testBit (j + 10) = true
  puts : ∀ j, has bankRegs j = true → Row.moved r j → has r.writes j = false → r.bank.testBit j = true
  one : ∀ j, has bankRegs j = true → r.moves.testBit j = true → c.home j = r.low ∧
    ∀ i, has bankRegs i = true → r.moves.testBit i = true → i = j
  two : ∀ j, has bankRegs j = true → r.moves.testBit (j + 10) = true → c.home j = plus r.low 8 ∧
    ∀ i, has bankRegs i = true → r.moves.testBit (i + 10) = true → i = j
  far : ∀ j, has bankRegs j = true → r.bank.testBit (j + 10) = true → (Row.moved r j ∧ has r.writes j = false) ∨
    c.home j ≤ r.low ∧ plus (c.home j) 8 ≤ r.low ∨ r.high ≤ c.home j
  long : ∀ j, has bankRegs j = true → has r.writes j = false → (r.moves.testBit j = true → plus r.low 8 ≤ r.high) ∧
    (r.moves.testBit (j + 10) = true → plus r.low 16 ≤ r.high)

theorem moved_bit {r : Row} {j : Nat} (b : has bankRegs j = true) : (first r.moves ||| second r.moves).testBit j = true ↔ Row.moved r j := by
  rw [Nat.testBit_or, first_bit, second_bit, b, Bool.and_true, Bool.and_true, Bool.or_eq_true]; rfl

theorem moved_lt (r : Row) : first r.moves ||| second r.moves < 18446744073709551616 := or_lt (first_lt _) (second_lt _)

theorem gets_bit {r : Row} {j : Nat} (b : has bankRegs j = true) : (Row.gets r).testBit j = true ↔ Row.moved r j ∧ has r.writes j = true := by
  unfold Row.gets
  rw [Nat.testBit_and, Bool.and_eq_true, moved_bit b, word_bit (Nat.lt_trans (bank_lt b) (by decide))]

theorem puts_bit {r : Row} {j : Nat} (b : has bankRegs j = true) : (Row.puts r).testBit j = true ↔ Row.moved r j ∧ has r.writes j = false := by
  have l : j < 64 := Nat.lt_trans (bank_lt b) (by decide)
  unfold Row.puts
  rw [Nat.testBit_and, Bool.and_eq_true, moved_bit b, nt_bit (word_lt _) l, word_bit l, Bool.not_eq_true']

theorem puts_lt (r : Row) : Row.puts r < 18446744073709551616 := and_lt (nt_lt _)

theorem acts {r : Row} {c : Contract} (h : doneOk r c = true) (all : every (homeOk r c) = true) : Acts r c := by
  unfold doneOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨saves, made⟩, gets⟩, puts⟩, one⟩, two⟩ := h
  have small : ∀ {j}, has bankRegs j = true → j < 64 := fun b => Nat.lt_trans (bank_lt b) (by decide)
  have same : ∀ {x j : Nat}, has bankRegs j = true → first x = 2 ^ j → ∀ i, has bankRegs i = true → x.testBit i = true → i = j := by
    intro x j _ e i bi xi
    have := first_bit x i
    rw [e, xi, bi, Nat.testBit_two_pow] at this
    exact (of_decide_eq_true this).symm
  have same' : ∀ {x j : Nat}, has bankRegs j = true → second x = 2 ^ j → ∀ i, has bankRegs i = true → x.testBit (i + 10) = true → i = j := by
    intro x j _ e i bi xi
    have := second_bit x i
    rw [e, xi, bi, Nat.testBit_two_pow] at this
    exact (of_decide_eq_true this).symm
  have home : ∀ {j}, has bankRegs j = true → homeOk r c j = true := fun b => every_ok all b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j b m
    have := inside_ok (first_lt _) saves (small b) ((moved_bit b).mpr m)
    rw [first_bit, Bool.and_eq_true] at this
    exact this.1
  · intro d l x
    have l' : d < 64 := by omega
    have g : gpr.testBit d = true := by
      have : ∀ d, d < 32 → gpr.testBit d = true := by decide
      exact this d l
    have := inside_ok (and_lt (nt_lt _)) made l' (by rw [Nat.testBit_and, x, g]; rfl)
    rw [Nat.testBit_and, word_bit l', nt_bit (moved_lt r) l', Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1, fun b m => by rw [(moved_bit b).mpr m] at this; cases this.2⟩
  · intro j b m x
    have a := inside_ok (second_lt _) gets (small b) ((gets_bit b).mpr ⟨m, x⟩)
    rw [second_bit, Bool.and_eq_true] at a
    exact a.1
  · intro j b m x
    have a := inside_ok (first_lt _) puts (small b) ((puts_bit b).mpr ⟨m, x⟩)
    rw [first_bit, Bool.and_eq_true] at a
    exact a.1
  · intro j b x
    have h := home b
    unfold homeOk at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have h := h.1.1
    rw [bit_one (by rw [first_bit, x, b]; rfl), Bool.false_or, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact ⟨h.2, same b h.1⟩
  · intro j b x
    have h := home b
    unfold homeOk at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have h := h.1.2
    rw [bit_one (by rw [second_bit, x, b]; rfl), Bool.false_or, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact ⟨h.2, same' b h.1⟩
  · intro j b x
    have h := home b
    unfold homeOk at h
    rw [Bool.and_eq_true] at h
    have h := h.2
    by_cases q : (Row.puts r).testBit j = true
    · exact .inl ((puts_bit b).mp q)
    · rw [bit_one (by rw [Nat.testBit_and, second_bit, nt_bit (puts_lt r) (small b), x, b, Bool.eq_false_iff.mpr q]; rfl), Bool.false_or] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
      exact .inr h
  · intro j b x
    have l := small b
    refine ⟨fun m => one.resolve_left fun e => ?_, fun m => two.resolve_left fun e => ?_⟩
    · have := and_zero e (j := j) (by rw [first_bit, m, b]; rfl)
      rw [nt_bit (word_lt _) l, word_bit l, x] at this; cases this
    · have := and_zero e (j := j) (by rw [second_bit, m, b]; rfl)
      rw [nt_bit (word_lt _) l, word_bit l, x] at this; cases this

theorem plus_small {x y : Nat} (h : x ≤ top) (g : y ≤ 16) : plus x y = x + y := by
  unfold plus top at *; exact Nat.mod_eq_of_lt (by omega)

-- What is known of an instruction that goes by a pointer into the frame: z is the address of place 0, p that of its operand.
structure Known (w : World V B I) (r : Row) (z p : Int) (y : Nat → V) (stores : Int → Prop) : Prop where
  low : r.low ≤ r.high
  high : r.high ≤ top
  place : r.moves ≠ 0 → p = z + r.low
  stores : ∀ x, stores x → z + r.low ≤ x ∧ x < z + r.high
  made : ∀ d, d < 32 → r.made.testBit d = true → w.point (y d) = z + (r.made / 4294967296 : Nat)

open Classical in
theorem stored_at {r : Row} {c : Contract} (a : Acts r c) {stores : Int → Prop} {A : Nat → V} {S : Int → Option V} {p : Int} {o : Int} {j : Nat}
    (m : Moves r o j) (x : has r.writes j = false) : stored r stores A S p (p + o) = some (A j) := by
  have ex : ∃ i, has r.writes i = false ∧ Moves r (p + o - p) i := ⟨j, x, by rw [show p + o - p = o by omega]; exact m⟩
  unfold stored
  rw [dite_eq_left ex]
  obtain ⟨_, b, n⟩ := ex.choose_spec
  have bank := m.1
  have : ex.choose = j := by
    rcases m.2 with ⟨e, m⟩ | ⟨e, m⟩ <;> rcases n with ⟨e', n⟩ | ⟨e', n⟩
    · exact (a.one j bank m).2 _ b n
    · omega
    · omega
    · exact (a.two j bank m).2 _ b n
  rw [this]

open Classical in
theorem stored_else {r : Row} {stores : Int → Prop} {A : Nat → V} {S : Int → Option V} {p x : Int}
    (none : ¬ ∃ j, has r.writes j = false ∧ Moves r (x - p) j) (free : ¬ hits stores x) : stored r stores A S p x = S x := by
  unfold stored
  rw [dite_eq_right none, ite_eq_right free]

-- What an instruction does to a frame.
structure Effect (w : World V B I) (c : Contract) (r : Row) (A Z : Nat → V) (z : Int) (S S' : Int → Option V) (O U : Nat → Bool) : Prop where
  held : ∀ j, has bankRegs j = true → (Row.held r).testBit j = true → A j = Z j ∧ O j = true
  saved : ∀ j, has bankRegs j = true → (Row.saved r).testBit j = true → S' (z + c.home j) = some (Z j)
  points : ∀ q, q = r.made ∨ Row.pointers r q ∧ (∀ n, n < 32 → q.testBit n = true → has r.writes n = false) → Points w A O U z q
  still : ∀ j, has c.keeps j = true → has savedRegs j = false → A j = Z j
  peak : w.point (Z 31) = z + top
  above : ∀ x v, z + top ≤ x → S x = some v → S' x = some v

theorem effect {c : Contract} {r : Row} {A Z y : Nat → V} {z p : Int} {S : Int → Option V} {O U : Nat → Bool} {stores : Int → Prop}
    (a : Acts r c) (l : leavesOk r c = true) (h : Anchored w c r A Z z S O U) (known : r.base = 0 ∧ r.made = 0 ∧ r.moves = 0 ∨ Known w r z p y stores)
    (calm : r.base = 0 → ∀ x, S x ≠ none → ¬ hits stores x) :
    Effect w c r (over r.writes (fun j => (found r S p j).getD (y j)) A) Z z S (stored r stores A S p)
      (fun j => if has r.writes j = true then (found r S p j).isSome else O j) (fun j => !has r.writes j && U j) := by
  have still : ∀ {j}, r.moves = 0 → ¬ Row.moved r j := by
    intro j e m; unfold Row.moved at m; rw [e, Nat.zero_testBit, Nat.zero_testBit] at m; rcases m with m | m <;> cases m
  have moves : ∀ {o j}, Moves r o j → Row.moved r j := fun m => m.2.elim (fun x => .inl x.2) (fun x => .inr x.2)
  refine ⟨?_, ?_, ?_, ?_, h.peak, ?_⟩
  · intro j b x
    unfold Row.held at x
    have l : j < 64 := Nat.lt_trans (bank_lt b) (by decide)
    rw [Nat.testBit_or, Bool.or_eq_true, gets_bit b, Nat.testBit_and, first_bit, nt_bit (word_lt _) l, word_bit l, b, Bool.and_true,
      Bool.and_eq_true, Bool.not_eq_true'] at x
    rcases x with ⟨x, n⟩ | ⟨m, n⟩
    · rw [over_out n]
      obtain ⟨e, o⟩ := h.held j b x
      exact ⟨e, by rw [n]; exact o⟩
    · have k : Known w r z p y stores := known.resolve_left (fun e => still e.2.2 m)
      have at' := k.place (fun e => still e m)
      have here := h.saved j b (a.gets j b m n)
      have : found r S p j = some (Z j) := by
        unfold found
        by_cases f : Moves r 0 j
        · rw [ite_eq_left f, at']
          have : r.moves.testBit j = true := f.2.elim (·.2) (fun e => absurd e.1 (by decide))
          rw [← (a.one j b this).1]; exact here
        · have two : r.moves.testBit (j + 10) = true := m.resolve_left (fun e => f ⟨b, .inl ⟨rfl, e⟩⟩)
          rw [ite_eq_right f, ite_eq_left ⟨b, .inr ⟨rfl, two⟩⟩, at']
          have := (a.two j b two).1
          rw [plus_small (Nat.le_trans k.low k.high) (by decide)] at this
          rw [this] at here
          rw [show z + (r.low : Int) + 8 = z + ((r.low + 8 : Nat) : Int) by omega]; exact here
      exact ⟨by rw [over_in n, this]; rfl, by rw [n, this]; rfl⟩
  · intro j b x
    unfold Row.saved at x
    rw [Nat.testBit_or, Bool.or_eq_true, puts_bit b, second_bit, b, Bool.and_true] at x
    have put : Row.moved r j → has r.writes j = false → stored r stores A S p (z + c.home j) = some (Z j) := by
      intro m n
      have k : Known w r z p y stores := known.resolve_left (fun e => still e.2.2 m)
      have at' := k.place (fun e => still e m)
      rw [← (h.held j b (a.puts j b m n)).1]
      rcases m with m | m
      · rw [(a.one j b m).1, show z + (r.low : Int) = p + 0 by omega]
        exact stored_at a ⟨b, .inl ⟨rfl, m⟩⟩ n
      · rw [(a.two j b m).1, plus_small (Nat.le_trans k.low k.high) (by decide), show z + ((r.low + 8 : Nat) : Int) = p + 8 by omega]
        exact stored_at a ⟨b, .inr ⟨rfl, m⟩⟩ n
    rcases x with x | ⟨m, n⟩
    · rcases a.far j b x with ⟨m, n⟩ | far
      · exact put m n
      · have here := h.saved j b x
        rcases known with ⟨z0, _, m0⟩ | k
        · rw [stored_else (fun ⟨i, _, m⟩ => still m0 (moves m)) (calm z0 _ (by rw [here]; exact fun e => by cases e))]
          exact here
        · have low := Nat.le_trans k.low k.high
          have far : c.home j + 8 ≤ r.low ∨ r.high ≤ c.home j := by
            rcases far with ⟨f, g⟩ | f
            · rw [plus_small (Nat.le_trans f low) (by decide)] at g; exact .inl g
            · exact .inr f
          rw [stored_else]
          · exact here
          · rintro ⟨i, n, m⟩
            have at' := k.place (fun e => still e (moves m))
            have long := a.long i m.1 n
            rw [plus_small low (by decide), plus_small low (by decide)] at long
            rcases m.2 with ⟨e, m⟩ | ⟨e, m⟩
            · have := long.1 m; omega
            · have := long.2 m; omega
          · rintro ⟨x, s, l, u⟩
            have := k.stores x s
            omega
    · exact put m n
  · intro q e n l x
    rcases e with e | ⟨e, free⟩
    · subst e
      have m := a.made n l x
      have k : Known w r z p y stores := known.resolve_left (fun e => by rw [e.2.1, Nat.zero_testBit] at x; cases x)
      have : found r S p n = none := by
        unfold found
        rw [ite_eq_right (fun f => m.2 f.1 (moves f)), ite_eq_right (fun f => m.2 f.1 (moves f))]
      rw [over_in m.1, this]
      exact ⟨k.made n l x, fun _ => by dsimp only; rw [ite_eq_left m.1, this]; rfl, by dsimp only; rw [m.1]; rfl⟩
    · have same : (fun j => if has r.writes j = true then (found r S p j).isSome else O j) n = O n := by
        dsimp only; rw [free n l x]; exact ite_eq_right Bool.false_ne_true
      rw [over_out (free n l x), same]
      obtain ⟨a, b, u⟩ := h.points q e n l x
      exact ⟨a, b, by dsimp only; rw [u, Bool.and_false]⟩
  · intro j k s
    unfold leavesOk at l
    have : has (c.keeps &&& ~~~savedRegs &&& r.writes) j = false := by rw [beq_iff_eq.mp l, has_zero]
    rw [has_and, has_diff, k, s, Bool.not_false, Bool.true_and, Bool.true_and] at this
    rw [over_out this]; exact h.still j k s
  · intro x v far e
    rcases known with ⟨z0, _, m0⟩ | k
    · rw [stored_else (fun ⟨i, _, m⟩ => still m0 (moves m)) (calm z0 _ (by rw [e]; exact fun e => by cases e))]
      exact e
    · have low := Nat.le_trans k.low k.high
      have high := k.high
      rw [stored_else]
      · exact e
      · rintro ⟨i, n, m⟩
        have at' := k.place (fun e => still e (moves m))
        have long := a.long i m.1 n
        rw [plus_small low (by decide), plus_small low (by decide)] at long
        rcases m.2 with ⟨e, m⟩ | ⟨e, m⟩
        · have := long.1 m; omega
        · have := long.2 m; omega
      · rintro ⟨y, s, l, u⟩
        have := k.stores y s
        omega

-- What must hold of the frame at row q for the function of contract c to go on there after a call, with the registers a it
-- had then of those in `keeps`: what the callee may use for itself lies below s.
structure Back (w : World V B I) (S : Int → Option V) (s : Int) (c : Contract) (q : Row) (keeps : Mask) (a Z : Nat → V) (z : Int)
    (o u : Nat → Bool) : Prop where
  held : ∀ j, has bankRegs j = true → q.bank.testBit j = true → has keeps j = true ∧ a j = Z j ∧ o j = true
  saved : ∀ j, has bankRegs j = true → q.bank.testBit (j + 10) = true →
    s ≤ z + c.home j ∧ w.point (a 31) ≤ z + c.home j ∧ S (z + c.home j) = some (Z j)
  points : ∀ p, Row.pointers q p → Points w a o u z p ∧ ∀ n, n < 32 → p.testBit n = true → has keeps n = true ∧ has savedRegs n = true

-- What the function of contract g, entered with the registers Z, owes to who called it, which had the registers a. For x29 its
-- word is taken.
def Pays (t : Table) (g : Nat) (owes : Mask) (Z a : Nat → V) : Prop :=
  (Table.contract t g).never = 1 ∨ ∀ j, has owes j = true → j ≠ 29 → Z j = a j ∧
    (has (Table.contract t g).keeps j = true ∨ (Table.contract t g).kind = 2 ∧ has savedRegs j = true)

-- What a function has of its caller's when it returns, but for x29.
def Paid (t : Table) (g : Nat) (A Z : Nat → V) : Prop :=
  ∀ j, has (Table.contract t g).keeps j = true ∨ (Table.contract t g).kind = 2 ∧ has savedRegs j = true → j ≠ 29 → A j = Z j

-- The suspended activations below that of contract g, which was entered with the registers Z. All that they have saved lies at s
-- or above.
inductive Linked (t : Table) (w : World V B I) (S : Int → Option V) : Nat → (Nat → V) → Int → List (Frame V) → Prop where
  | nil {g : Nat} {Z : Nat → V} {s : Int} : Linked t w S g Z s []
  | outside {g h : Nat} {Z Z' a : Nat → V} {s s' : Int} {x : Bool} {o u : Nat → Bool} {rest : List (Frame V)} :
      Pays t g savedRegs Z a → Z 31 = a 31 → (rest = [] ∨ Under ((Table.contract t) h).keeps savedRegs) → (∀ j, has savedRegs j = true → j ≠ 29 → a j = Z' j) → s ≤ s' → w.point (a 31) ≤ s' →
      Linked t w S h Z' s' rest → Linked t w S g Z s (⟨.outside h, a, x, o, u⟩ :: rest)
  | row {g k : Nat} {Z Z' a : Nat → V} {z s s' : Int} {x : Bool} {o u : Nat → Bool} {rest : List (Frame V)} :
      t.rows[k]? = some ((Table.row t) k) → ((Table.row t) k).owner ≠ 0 →
      Pays t g (owed t (.row k)) Z a → Z 31 = a 31 → has (owed t (.row k)) 31 = true → w.point (Z' 31) = z + top →
      (((Table.contract t) ((Table.row t) k).callee).never = 1 ∨
        ∀ j, has ((Table.contract t) ((Table.row t) k).owner).keeps j = true → has savedRegs j = false → has (owed t (.row k)) j = true ∧ a j = Z' j) →
      (((Table.contract t) ((Table.row t) k).callee).never = 1 → ((Table.contract t) g).never = 1) →
      (((Table.contract t) ((Table.row t) k).callee).quiet = 1 → ((Table.contract t) g).quiet = 1) →
      (((Table.contract t) ((Table.row t) k).owner).quiet = 1 → ((Table.contract t) g).quiet = 1) →
      (((Table.contract t) ((Table.row t) k).callee).never = 1 ∨
        ((Table.row t) ((Table.row t) k).next).owner = ((Table.row t) k).owner ∧ Back w S s ((Table.contract t) ((Table.row t) k).owner) ((Table.row t) ((Table.row t) k).next) (owed t (.row k)) a Z' z o u) →
      (((Table.contract t) ((Table.row t) k).callee).quiet = 1 ∨ ((Table.row t) k).other = nowhere ∨ ((Table.row t) ((Table.row t) k).other).owner = ((Table.row t) k).owner ∧ Back w S s ((Table.contract t) ((Table.row t) k).owner) ((Table.row t) ((Table.row t) k).other) (owed t (.row k)) a Z' z o u) →
      s ≤ s' → w.point (a 31) ≤ s' → z + top ≤ s' →
      Linked t w S ((Table.row t) k).owner Z' s' rest → Linked t w S g Z s (⟨.row k, a, x, o, u⟩ :: rest)

theorem Back.move {S S' : Int → Option V} {s s' : Int} {c : Contract} {q : Row} {keeps : Mask} {a Z : Nat → V} {z : Int} {o u : Nat → Bool}
    (h : Back w S s c q keeps a Z z o u) (m : ∀ x v, s ≤ x → S x = some v → S' x = some v ∧ s' ≤ x) : Back w S' s' c q keeps a Z z o u :=
  ⟨h.held, fun j b x => by
    obtain ⟨a, b, c⟩ := h.saved j b x
    obtain ⟨d, e⟩ := m _ _ a c
    exact ⟨e, b, d⟩, h.points⟩

-- Saves below s come and go; those that stay lie at s' or above.
theorem Linked.move {S S' : Int → Option V} {g : Nat} {Z : Nat → V} {s : Int} {fs : List (Frame V)} (h : Linked t w S g Z s fs) :
    ∀ {s' : Int}, (∀ x v, s ≤ x → S x = some v → S' x = some v ∧ s' ≤ x) → Linked t w S' g Z s' fs := by
  induction h with
  | nil => intro _ _; exact .nil
  | @outside g h Z Z' a s s1 x o v rest pays sp keep same l u _ ih =>
    intro s' m
    exact .outside (s' := max s1 s') pays sp keep same (Int.le_max_right _ _) (Int.le_trans u (Int.le_max_left _ _))
      (ih (fun x v l' e => ⟨(m x v (Int.le_trans l l') e).1, Int.max_le.mpr ⟨l', (m x v (Int.le_trans l l') e).2⟩⟩))
  | @row g k Z Z' a z s s1 x o v rest here real pays sp keep high still never calm up next other l u d _ ih =>
    intro s' m
    exact .row (s' := max s1 s') here real pays sp keep high still never calm up (next.imp id (fun n => ⟨n.1, n.2.move m⟩)) (other.imp id (·.imp id (fun n => ⟨n.1, n.2.move m⟩))) (Int.le_max_right _ _)
      (Int.le_trans u (Int.le_max_left _ _)) (Int.le_trans d (Int.le_max_left _ _))
      (ih (fun x v l' e => ⟨(m x v (Int.le_trans l l') e).1, Int.max_le.mpr ⟨l', (m x v (Int.le_trans l l') e).2⟩⟩))

theorem Linked.head {S : Int → Option V} {g : Nat} {Z : Nat → V} {s : Int} {f : Frame V} {rest : List (Frame V)} (h : Linked t w S g Z s (f :: rest)) :
    Z 31 = f.regs 31 := by
  cases h with
  | outside _ sp _ _ _ _ _ => exact sp
  | row _ _ _ sp _ _ _ _ _ _ _ _ _ _ _ _ => exact sp

-- What the caller finds of its registers.
theorem Linked.paid {S : Int → Option V} {g : Nat} {A Z : Nat → V} {s : Int} {f : Frame V} {rest : List (Frame V)} (h : Linked t w S g Z s (f :: rest))
    (ends : ((Table.contract t) g).never ≠ 1) (same : Paid t g A Z) (x29 : has (owed t f.site) 29 = true → A 29 = f.regs 29) :
    ∀ j, has (owed t f.site) j = true → A j = f.regs j := by
  have go : ∀ {m : Mask} {a : Nat → V}, Pays t g m Z a → ∀ j, has m j = true → j ≠ 29 → A j = a j := fun p j o n => by
    obtain ⟨e, k⟩ := p.resolve_left ends j o n
    exact (same j k n).trans e
  intro j o
  by_cases n : j = 29
  · subst n; exact x29 o
  · cases h with
    | outside pays _ _ _ _ _ _ => exact go pays j o n
    | row _ _ pays _ _ _ _ _ _ _ _ _ _ _ _ _ => exact go pays j o n

-- What holds of the frames of the Arm program at every step.
inductive Sound (t : Table) (w : World V B I) : Arm V B → Prop where
  | run {k : Nat} {A Z : Nat → V} {loose : Bool} {m : Int → B} {as : List (Frame V)} {O U : Nat → Bool} {S : Int → Option V} {z s : Int} :
      t.rows[k]? = some ((Table.row t) k) → ((Table.row t) k).owner ≠ 0 → Anchored w ((Table.contract t) ((Table.row t) k).owner) ((Table.row t) k) A Z z S O U →
      z + top ≤ s → Linked t w S ((Table.row t) k).owner Z s as → Sound t w ⟨.run k, A, loose, m, as, O, U, S⟩
  | outside {g : Nat} {A Z : Nat → V} {loose : Bool} {m : Int → B} {as : List (Frame V)} {O U : Nat → Bool} {S : Int → Option V} {s : Int} :
      (∀ j, has savedRegs j = true → j ≠ 29 → A j = Z j) → (as = [] ∨ Under ((Table.contract t) g).keeps savedRegs) → Linked t w S g Z s as →
      Sound t w ⟨.outside g, A, loose, m, as, O, U, S⟩
  | unwind {q g : Nat} {brings : Option (Nat → V)} {loose : Bool} {A Z : Nat → V} {m : Int → B} {as : List (Frame V)} {O U : Nat → Bool} {S : Int → Option V} {s : Int} :
      ((Table.contract t) g).quiet ≠ 1 → Linked t w S g Z s as → Sound t w ⟨.unwind q brings, A, loose, m, as, O, U, S⟩
  | seek {q h k : Nat} {brings : Option (Nat → V)} {loose x : Bool} {A Z' a : Nat → V} {m : Int → B} {rest : List (Frame V)} {O U o u : Nat → Bool} {S : Int → Option V}
      {z s lo : Int} :
      ((Table.row t) k).owner ≠ 0 → ((Table.contract t) ((Table.row t) k).owner).quiet ≠ 1 → has (owed t (.row k)) 31 = true → w.point (Z' 31) = z + top →
      (h = nowhere ∨ ((Table.row t) h).owner = ((Table.row t) k).owner ∧ Back w S lo ((Table.contract t) ((Table.row t) k).owner) ((Table.row t) h) (owed t (.row k)) a Z' z o u) →
      w.point (a 31) ≤ s → z + top ≤ s → Linked t w S ((Table.row t) k).owner Z' s rest →
      Sound t w ⟨.seek q brings h, A, loose, m, ⟨.row k, a, x, o, u⟩ :: rest, O, U, S⟩

def Safe (t : Table) (w : World V B I) : Out (Arm V B) V B W → Prop
  | .next a _ => Sound t w a
  | _ => True

theorem fine_unless {c : Prop} {_ : Decidable c} {b : Breach} {o : Out (Arm V B) V B W} (h : ¬ c → Safe t w o) :
    Safe t w (if c then .breach b else o) := by
  by_cases e : c
  · rw [ite_eq_left e]; trivial
  · rw [ite_eq_right e]; exact h e

theorem above_at {sp : Int} {S : Int → Option V} {x : Int} (h : sp ≤ x) : above sp S x = S x := by
  unfold above; rw [ite_eq_right (by omega)]

structure Led (r q : Row) (made : Nat) (lost : Nat → Prop) (held saved : Nat → Prop) : Prop where
  held : ∀ j, has bankRegs j = true → q.bank.testBit j = true → held j
  saved : ∀ j, has bankRegs j = true → q.bank.testBit (j + 10) = true → saved j
  points : ∀ p, Row.pointers q p → p = 0 ∨ p = made ∨ Row.pointers r p ∧ ∀ n, n < 32 → p.testBit n = true → ¬ lost n

theorem gpr_bit : ∀ n, n < 32 → gpr.testBit n = true := by decide

theorem led {r q : Row} {made lost held saved : Nat} (h : leads r q made lost held saved = true) (sh : held < 18446744073709551616)
    (ss : saved < 18446744073709551616) : Led r q made (fun n => lost.testBit n = true) (fun j => held.testBit j = true) (fun j => saved.testBit j = true) := by
  unfold leads at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, p⟩, q⟩, u⟩, v⟩ := h
  have one : ∀ {old new : Nat}, pointerOk old new made lost = true → new = 0 ∨ new = made ∨ new = old ∧
      ∀ n, n < 32 → new.testBit n = true → ¬ lost.testBit n = true := by
    intro old new h
    unfold pointerOk at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | ⟨h, e⟩
    · exact .inl h
    · exact .inr (.inl h)
    · subst h
      refine .inr (.inr ⟨rfl, fun n l x y => ?_⟩)
      have := and_zero e x
      rw [Nat.testBit_and, gpr_bit n l, y] at this; cases this
  refine ⟨fun j b' x => inside_ok sh a (Nat.lt_trans (bank_lt b') (by decide)) (by rw [first_bit, x, b']; rfl),
    fun j b' x => inside_ok ss b (Nat.lt_trans (bank_lt b') (by decide)) (by rw [second_bit, x, b']; rfl), fun n e => ?_⟩
  rcases e with e | e | e | e
  · rw [e]; exact (one p).imp id (fun x => x.imp id (fun x => ⟨.inl x.1, x.2⟩))
  · rw [e]; exact (one q).imp id (fun x => x.imp id (fun x => ⟨.inr (.inl x.1), x.2⟩))
  · rw [e]; exact (one u).imp id (fun x => x.imp id (fun x => ⟨.inr (.inr (.inl x.1)), x.2⟩))
  · rw [e]; exact (one v).imp id (fun x => x.imp id (fun x => ⟨.inr (.inr (.inr x.1)), x.2⟩))

theorem points_zero {A : Nat → V} {O U : Nat → Bool} {z : Int} : Points w A O U z 0 := fun n _ x => by rw [Nat.zero_testBit] at x; cases x

theorem held_lt (r : Row) : Row.held r < 18446744073709551616 := or_lt (and_lt (nt_lt _)) (and_lt (word_lt _))
theorem saved_lt (r : Row) : Row.saved r < 18446744073709551616 := or_lt (second_lt _) (and_lt (nt_lt _))

-- Going on in the same activation at a row the certificate says follows.
theorem on {c : Contract} {r q : Row} {A Z : Nat → V} {z : Int} {S S' : Int → Option V} {O U : Nat → Bool} (e : Effect w c r A Z z S S' O U)
    (h : leads r q r.made (word64 r.writes) (Row.held r) (Row.saved r) = true) : Anchored w c q A Z z S' O U := by
  have l := led h (held_lt r) (saved_lt r)
  refine ⟨fun j b x => e.held j b (l.held j b x), fun j b x => e.saved j b (l.saved j b x), fun p m => ?_, e.still, e.peak⟩
  rcases l.points p m with x | x | ⟨x, y⟩
  · rw [x]; exact points_zero
  · exact e.points p (.inl x)
  · refine e.points p (.inr ⟨x, fun n l' b => ?_⟩)
    have := y n l' b
    rw [word_bit (by omega)] at this
    exact Bool.not_eq_true _ ▸ this

-- Suspending an activation at a call.
theorem back {c : Contract} {r q : Row} {A Z : Nat → V} {z s : Int} {S S' : Int → Option V} {O U : Nat → Bool} {keeps : Mask}
    (e : Effect w c r A Z z S S' O U) (below : ∀ j, has bankRegs j = true → (Row.saved r).testBit j = true → w.point (A 31) ≤ z + c.home j)
    (h : leads r q 0 (word64 r.writes ||| nt (word64 keeps &&& word64 savedRegs)) (Row.held r &&& word64 keeps) (Row.saved r) = true) (l : s = w.point (A 31)) :
    Back w S' s c q keeps A Z z O U := by
  have led := led h (and_lt (word_lt _)) (saved_lt r)
  refine ⟨fun j b x => ?_, fun j b x => ?_, fun p m => ?_⟩
  · have := led.held j b x
    rw [Nat.testBit_and, Bool.and_eq_true, word_bit (Nat.lt_trans (bank_lt b) (by decide))] at this
    exact ⟨this.2, e.held j b this.1⟩
  · have := led.saved j b x
    exact ⟨l ▸ below j b this, below j b this, e.saved j b this⟩
  · rcases led.points p m with x | x | ⟨x, y⟩
    · rw [x]; exact ⟨points_zero, fun n _ b => by rw [Nat.zero_testBit] at b; cases b⟩
    · rw [x]; exact ⟨points_zero, fun n _ b => by rw [Nat.zero_testBit] at b; cases b⟩
    · have free : ∀ n, n < 32 → p.testBit n = true → has r.writes n = false ∧ has keeps n = true ∧ has savedRegs n = true := by
        intro n l' b
        have := y n l' b
        rw [Nat.testBit_or, nt_bit (and_lt (word_lt _)) (by omega), Nat.testBit_and, word_bit (by omega), word_bit (by omega), word_bit (by omega)] at this
        cases f : has r.writes n <;> cases g : has keeps n <;> cases h : has savedRegs n <;> rw [f, g, h] at this <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd rfl this
      exact ⟨e.points p (.inr ⟨x, fun n l' b => (free n l' b).1⟩), fun n l' b => (free n l' b).2⟩

structure Framed (r next other : Row) (own callee : Contract) : Prop where
  known : r.base = 0 ∧ r.made = 0 ∧ r.moves = 0 ∨ knownOk r = true
  acts : Acts r own
  leaves : leavesOk r own = true
  flow : r.kind = 0 → leads r next r.made (word64 r.writes) (Row.held r) (Row.saved r) = true ∧
    leads r other r.made (word64 r.writes) (Row.held r) (Row.saved r) = true
  call : r.kind = 1 → belowOk r = true ∧ callee.part = 0 ∧ has callee.keeps 31 = true ∧
    (callee.never = 1 ∨ ∀ j, has own.keeps j = true → has savedRegs j = false → has callee.keeps j = true) ∧
    (callee.never = 1 ∨ leads r next 0 (word64 r.writes ||| nt (word64 callee.keeps &&& word64 savedRegs)) (Row.held r &&& word64 callee.keeps) (Row.saved r) = true) ∧
    (callee.quiet = 1 ∨ r.other = 0 ∨ leads r other 0 (word64 r.writes ||| nt (word64 callee.keeps &&& word64 savedRegs)) (Row.held r &&& word64 callee.keeps) (Row.saved r) = true)
  quiet : r.kind = 1 ∨ r.kind = 3 → own.quiet = 1 → callee.quiet = 1
  back : r.kind = 2 → (∀ j, has bankRegs j = true → has own.keeps j = true → (Row.held r).testBit j = true) ∧ r.base = entrySp ∧ has r.writes 31 = false
  tail : r.kind = 3 → r.callee = 0 ∧ own.lands = 1 ∨ belowOk r = true ∧ Under own.keeps callee.keeps ∧
    ((callee.part = 0 ∧ ∀ j, has bankRegs j = true → has own.keeps j = true → (Row.held r).testBit j = true) ∧ r.base = entrySp ∨
      callee.part = 1 ∧ r.next = callee.entry ∧ (∀ j, has bankRegs j = true → own.saves.testBit j = true → callee.saves.testBit j = true) ∧
        (∀ j, has bankRegs j = true → own.home j = callee.home j) ∧ leads r next r.made (word64 r.writes) (Row.held r) (Row.saved r) = true)
  pad : r.kind = 5 → ((r.toLocal = bankRegs ∨ r.toLocal = 0#128) ∧ Under own.keeps savedRegs) ∧
    (leads r next 0 (nt (spBit ||| 0x20000000)) (first r.bank &&& nt (first own.saves)) (second r.bank) = true ∨
      r.toLocal = bankRegs ∧ leads r next 0 (nt (word64 savedRegs)) (first r.bank) (second r.bank) = true) ∧
    (r.other = 0 ∨ leads r other 0 0 (first r.bank) (second r.bank) = true)

theorem framed {r next other : Row} {own callee : Contract} (h : (frameTests r next other own callee).all id = true) : Framed r next other own callee := by
  unfold frameTests restoredOk quietOk at h
  simp only [List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨k, d, le, a19, a20, a21, a22, a23, a24, h0, h0', h1, a25, a26, a27, a28, a40, a41, h1', h1'', h2, h3, h5, h5', h5'',
    a42, a43, a44, a45, a46, a47⟩ := h
  have all : every (homeOk r own) = true := by
    unfold every every1 every2 every3
    simp only [List.foldl, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a40, a41, a42, a43, a44, a45, a46, a47, Bool.and_self]
  have keep : ∀ {b : Nat}, inside (first (word64 own.keeps)) b = true → b < 18446744073709551616 → ∀ j, has bankRegs j = true → has own.keeps j = true →
      b.testBit j = true := by
    intro b h s j b' x
    have l : j < 64 := Nat.lt_trans (bank_lt b') (by decide)
    exact inside_ok s h l (by rw [first_bit, word_bit l, x, b']; rfl)
  refine ⟨?_, acts d all, le, fun e => ⟨h0.resolve_left (· e), h0'.resolve_left (· e)⟩, fun e => ?_, fun e q => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · refine k.imp (fun k => ⟨k.1, ?_, ?_⟩) id
    · exact Nat.eq_zero_of_le_zero (k.2 ▸ Nat.left_le_or)
    · exact Nat.eq_zero_of_le_zero (k.2 ▸ Nat.right_le_or)
  · obtain ⟨⟨⟨⟨a, _⟩, b⟩, c⟩, q⟩ := h1.resolve_left (· e)
    refine ⟨a, b, ?_, q.imp id fun q j x s => within_iff.mp q j (by rw [has_diff, x, s]; rfl), ?_, ?_⟩
    · rw [Bool.not_eq_true'] at c
      have := one_bit (j := 31) (.inl c)
      rwa [word_bit (by decide)] at this
    · exact (or_assoc.mp h1').resolve_left (· e)
    · rcases h1'' with ((x | x) | x) | x
      · exact absurd e x
      · exact .inr (.inl x)
      · exact .inl x
      · exact .inr (.inr x)
  · rcases e with e | e
    · have := (h1.resolve_left (· e)).1.1.1.2; omega
    · have := (h3.resolve_left (· e)).1; omega
  · obtain ⟨⟨a, b⟩, c⟩ := h2.resolve_left (· e)
    refine ⟨keep a (held_lt r), b, ?_⟩
    rw [← word_bit (by decide)]
    cases e : (word64 r.writes).testBit 31 with
    | false => rfl
    | true => have := and_zero c e; exact absurd this (by decide)
  · rcases (h3.resolve_left (· e)).2 with ⟨⟨a, b⟩, c⟩ | h
    · refine .inr ⟨a, within_iff.mp b, ?_⟩
      rcases c with ⟨⟨p, c⟩, e⟩ | ⟨⟨⟨⟨p, e⟩, s⟩, g⟩, l⟩
      · exact .inl ⟨⟨p, keep c (held_lt r)⟩, e⟩
      · refine .inr ⟨p, e, fun j b x => ?_, fun j b => beq_iff_eq.mp (every_ok g b), l⟩
        have := inside_ok (first_lt _) s (Nat.lt_trans (bank_lt b) (by decide)) x
        rw [first_bit, Bool.and_eq_true] at this
        exact this.1
    · exact .inl h
  · have h := h5.resolve_left (· e)
    refine ⟨⟨h.1.1, within_iff.mp h.1.2⟩, ?_, h.2⟩
    rcases h.1.1 with x | x
    · exact .inr ⟨x, h5''.resolve_left fun y => y.elim (· e) fun z => absurd (x.symm.trans z) (by decide)⟩
    · exact .inl (h5'.resolve_left fun y => y.elim (· e) fun z => absurd (x.symm.trans z) (by decide))

theorem known_of {w : World V B I} (placed : Placed t w) {k : Nat} {r : Row} {c : Contract} (here : t.rows[k]? = some r) (own : t.contracts[r.owner]? = some c)
    (ok : knownOk r = true) {A Z : Nat → V} {v : Option (Nat → V)} {z : Int} {S : Int → Option V} {O U : Nat → Bool} (h : Anchored w c r A Z z S O U) (m : Int → B) (i : I)
    (fits : ¬ ∃ zero, Origin w r (lax v (blank t r.owner O U) A) zero ∧ ¬ Fits r zero) :
    let f := w.pick r.reads (lax v (blank t r.owner O U) A)
    Known w r z (w.place k f m i) (w.arm k f m i).regs (w.stores k f m i) := by
  intro f
  unfold knownOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨some', one⟩, low⟩, high⟩ := ok
  have : ∃ n, n < 32 ∧ r.base.testBit n = true := by
    apply Classical.byContradiction
    intro none
    have : r.base &&& gpr = 0 := by
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases l : n < 32
      · cases e : r.base.testBit n with
        | false => rfl
        | true => exact absurd ⟨n, l, e⟩ none
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show gpr < 2 ^ 32 by decide) (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
    rw [this] at some'; cases some'
  obtain ⟨n, l, x⟩ := this
  have pointer : Row.pointers r r.base := by
    rcases one with ((e | e) | e) | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))
  have base := h.points _ pointer n l x
  have clear : blank t r.owner O U n = false := by
    unfold blank undefined
    rw [own, base.2.2]
    dsimp only
    cases b : has bankRegs n with
    | false => rfl
    | true => rw [base.2.1 b, Bool.and_false]; rfl
  have there : lax v (blank t r.owner O U) A n = A n := by
    unfold lax
    split
    · rfl
    · rw [clear]; rfl
  have origin : Origin w r (lax v (blank t r.owner O U) A) z :=
    ⟨n, l, x, by rw [there, base.1]; omega⟩
  have fits : Fits r z := Classical.byContradiction fun no => fits ⟨z, origin, no⟩
  have q := placed.2 k r here _ m i z origin fits
  exact ⟨low, high, q.1, fun x s => (q.2.1 x s).2, q.2.2⟩

-- Returning with what the function owes.
theorem return_fine (f : Facts t) {g : Nat} {vowed : Mask} {left : Option (Nat → V)} {says : Option W} {s : Arm V B} {regs Z : Nat → V} {lo : Int}
    (link : Linked t w s.saves g Z lo s.stack) (ends : ((Table.contract t) g).never ≠ 1) (same : Paid t g regs Z) :
    Safe t w (armReturn t w vowed left says s regs) := by
  obtain ⟨mode, _, loose, m, as, own, U, S⟩ := s
  dsimp only at link
  unfold armReturn
  dsimp only
  cases link with
  | nil => trivial
  | outside pays sp keep inner l u rest =>
    rename_i h Z' a s' x o v rest'
    refine fine_unless fun framed => ?_
    have back := Linked.paid (.outside pays sp keep inner l u rest) ends same (fun x => Classical.not_not.mp framed (by rw [has_or, x]; rfl))
    refine .outside (Z := Z') (s := s') (fun j b n => ?_) keep (rest.move fun x v l' e => ⟨?_, l'⟩)
    · rw [back j b]; exact inner j b n
    · rw [above_at (by rw [back 31 (show has savedRegs 31 = true by decide)]; exact Int.le_trans u l')]; exact e
  | row here real pays sp keep high still never calm up next other l u d rest =>
    rename_i k Z' a z s' x o v rest'
    refine fine_unless fun framed => ?_
    have back := Linked.paid (.row here real pays sp keep high still never calm up next other l u d rest) ends same (fun x => Classical.not_not.mp framed (by rw [has_or, x]; rfl))
    dsimp only
    rw [here]
    dsimp only
    obtain ⟨owner, next⟩ := next.resolve_left (fun e => ends (never e))
    have still := still.resolve_left (fun e => ends (never e))
    have fit := f.row k _ here real
    have plain : ∀ {j}, has savedRegs j = true → has frameRegs j = false := fun b =>
      out_of (within_iff.mp (show within savedRegs (~~~frameRegs) = true by decide)) b
    refine .run (Z := Z') (z := z) (s := s') fit.next (by rw [owner]; exact real) ⟨fun j b x => ?_, fun j b x => ?_, fun p m n l' b => ?_, fun j k' s => ?_, high⟩ d ?_
    · rw [owner] at *
      obtain ⟨keep, e, o'⟩ := next.held j b x
      rw [over_out (bank_frame b), back j keep]
      exact ⟨e, by rw [o', keep]; rfl⟩
    · rw [owner] at *
      obtain ⟨_, q, e⟩ := next.saved j b x
      rw [above_at (by rw [back 31 keep]; exact q)]; exact e
    · obtain ⟨p, keep⟩ := next.points p m
      obtain ⟨keep, saved⟩ := keep n l' b
      rw [over_out (plain saved), back n keep]
      refine ⟨(p n l' b).1, fun k => by rw [(p n l' b).2.1 k]; rfl, ?_⟩
      cases e : after t ((Table.row t) k) _ v n with
      | false => rfl
      | true => rw [volatile_saved ((after_of fit.callee).mp e).1] at saved; cases saved
    · rw [owner] at k'
      obtain ⟨keep, e⟩ := still j k' s
      cases z : has frameRegs j with
      | true => rw [over_in z]; exact e
      | false => rw [over_out z, back j keep]; exact e
    · rw [owner]
      exact rest.move fun x v l' e => ⟨by rw [above_at (by rw [back 31 keep]; exact Int.le_trans u l')]; exact e, l'⟩

-- Entering a function: s.regs are the registers it finds.
theorem enter_fine (f : Facts t) {g : Nat} {ptr loose known : Bool} {left : Option (Nat → V)} {says : Option W} {s : Arm V B}
    (direct : ptr = false → t.contracts[g]? = some ((Table.contract t) g))
    (ready : (known = false → ∀ x v, s.saves x = some v → w.point (s.regs 31) ≤ x) →
      (ptr = true → ((Table.contract t) g).part = 0 ∧
        (((Table.contract t) g).never = 1 ∨ ((Table.contract t) g).kind = 2 ∨ Under savedRegs ((Table.contract t) g).keeps)) →
      (((Table.contract t) g).part = 0 ∧ Linked t w (above (w.point (s.regs 31)) s.saves) g s.regs (w.point (s.regs 31)) s.stack) ∨
      (((Table.contract t) g).part = 1 ∧ ptr = false ∧ ((Table.contract t) g).kind ≠ 2 ∧ ∃ Z z lo, Anchored w ((Table.contract t) g) ((Table.row t) ((Table.contract t) g).entry) s.regs Z z
        (above (w.point (s.regs 31)) s.saves) s.own s.void ∧ z + top ≤ lo ∧ Linked t w (above (w.point (s.regs 31)) s.saves) g Z lo s.stack)) :
    Safe t w (armEnter t w g ptr loose known left says s) := by
  unfold armEnter
  cases found : t.contracts[g]? with
  | none => dsimp only; split <;> trivial
  | some c =>
    have ce := contract_of found
    subst ce
    dsimp only
    refine fine_unless fun calm => ?_
    have low : known = false → ∀ x v, s.saves x = some v → w.point (s.regs 31) ≤ x := fun k x v e => Int.not_lt.mp fun l =>
      calm ⟨k, x, l, by rw [e]; exact fun e => by cases e⟩
    have ready := ready low
    have whole := cases_of f found
    split
    · rename_i k2
      have out := whole.resolve_left (fun ⟨_, _, _, a⟩ => by rcases a with a | a <;> omega)
      refine fine_unless fun _ => ?_
      rcases ready (fun _ => ⟨out.2.2.2.2.2, .inr (.inl k2)⟩) with ⟨p, link⟩ | ⟨_, _, k, _⟩
      · exact .outside (fun _ _ _ => rfl) (.inr out.2.2.2.2.1) link
      · exact absurd k2 k
    · rename_i k2
      split
      · trivial
      rename_i bad
      refine fine_unless fun _ => ?_
      rcases whole with ⟨nz, here, body, kind⟩ | ⟨k, _⟩
      case inr => exact absurd k k2
      unfold bodyOk at body
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at body
      obtain ⟨⟨⟨⟨⟨⟨⟨owner, _⟩, _⟩, free⟩, clear⟩, _⟩, _⟩, fresh⟩ := body
      have conv : ptr = true → ((Table.contract t) g).part = 0 ∧
          (((Table.contract t) g).never = 1 ∨ ((Table.contract t) g).kind = 2 ∨ Under savedRegs ((Table.contract t) g).keeps) := by
        intro p
        rcases kind with a | a
        · exact absurd ⟨a, p⟩ bad
        · refine ⟨?_, a.2.2.2.imp id .inr⟩
          have := fresh.resolve_right (fun e => by omega)
          unfold freshOk at this
          simp only [Bool.and_eq_true, beq_iff_eq] at this
          exact this.1.1.1.1.1
      rcases ready conv with ⟨part, link⟩ | ⟨part, _, _, Z, z, lo, holds, up, link⟩
      · rw [ite_eq_right (by omega)]
        have fresh := fresh.resolve_right (fun e => by omega)
        unfold freshOk at fresh
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at fresh
        obtain ⟨⟨⟨⟨⟨_, none⟩, a⟩, b⟩, c⟩, d⟩ := fresh
        have entry : ∀ p, p = 0 ∨ p = entrySp → Points w s.regs (fun _ => true) (unsets ((Table.contract t) g).unset s.void) (w.point (s.regs 31) - top) p := by
          intro p e
          rcases e with e | e
          · rw [e]; exact points_zero
          · rw [e]
            intro n l b
            have : ∀ n, n < 32 → entrySp.testBit n = true → n = 31 := by decide
            rw [this n l b, show entrySp / 4294967296 = top from rfl]
            exact ⟨by omega, fun e => absurd e (by decide), tame_not tame_unsets (by decide)⟩
        refine .run (Z := s.regs) (z := w.point (s.regs 31) - top) (s := w.point (s.regs 31)) here (by rw [owner]; exact nz) ?_ (by omega) (by rw [owner]; exact link)
        rw [owner]
        refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun j b x => ?_, fun p m => ?_, fun _ _ _ => rfl, by omega⟩
        · have := second_bit ((Table.row t) ((Table.contract t) g).entry).bank j
          rw [none, x, b, Nat.zero_testBit] at this; cases this
        · rcases m with m | m | m | m <;> rw [m] <;> apply entry <;> assumption
      · rw [ite_eq_left part]
        have points : ∀ p, Row.pointers ((Table.row t) ((Table.contract t) g).entry) p → Points w s.regs s.own (unsets ((Table.contract t) g).unset s.void) z p := by
          intro p m n l b
          obtain ⟨x, y, u⟩ := holds.points p m n l b
          refine ⟨x, y, ?_⟩
          unfold unsets
          cases e : has ((Table.contract t) g).unset n with
          | false => rw [u]; exact Bool.and_false _
          | true =>
            have one : ((((Table.row t) ((Table.contract t) g).entry).a ||| ((Table.row t) ((Table.contract t) g).entry).b ||| ((Table.row t) ((Table.contract t) g).entry).c |||
                ((Table.row t) ((Table.contract t) g).entry).d) &&& gpr).testBit n = true := by
              rw [Nat.testBit_and, gpr_bit n l, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
              rcases m with m | m | m | m <;> rw [← m, b] <;> simp
            have := and_zero clear one
            rw [word_bit (by omega), e] at this; cases this
        exact .run (Z := Z) (z := z) (s := lo) here (by rw [owner]; exact nz) (by rw [owner]; exact ⟨holds.held, holds.saved, points, holds.still, holds.peak⟩) up (by rw [owner]; exact link)

theorem below_sp {r : Row} {c : Contract} {A Z : Nat → V} {z : Int} {S : Int → Option V} {O U : Nat → Bool} (h : belowOk r = true) (n : r.base ≠ 0)
    (known : knownOk r = true) (a : Acts r c) (e : Anchored w c r A Z z S O U) : has r.writes 31 = false ∧
    w.point (A 31) ≤ z + top ∧ ∀ j, has bankRegs j = true → (Row.saved r).testBit j = true → w.point (A 31) ≤ z + c.home j := by
  unfold belowOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨sp, keep⟩, none⟩, low⟩, high⟩ := h.resolve_left n
  unfold knownOk at known
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at known
  have x : r.base.testBit 31 = true := by
    have := congrArg (fun y : Nat => y.testBit 31) sp
    rw [Nat.testBit_and, show gpr.testBit 31 = true by decide, Bool.and_true] at this
    rw [this]; decide
  have at' := e.points r.base (by
    rcases known.1.1.2 with ((e | e) | e) | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))) 31 (by decide) x
  have at' := at'.1
  have free : has r.writes 31 = false := by
    rw [← word_bit (by decide)]
    cases e : (word64 r.writes).testBit 31 with
    | false => rfl
    | true => have := and_zero keep e; exact absurd this (by decide)
  rw [show r.base / 4294967296 = r.high by rw [← high, Nat.shiftRight_eq_div_pow]] at at'
  rw [at']
  refine ⟨free, by have := known.2; omega, fun j b s => ?_⟩
  have still : ¬ Row.moved r j := by
    intro m; unfold Row.moved at m; rw [none, Nat.zero_testBit, Nat.zero_testBit] at m; rcases m with m | m <;> cases m
  unfold Row.saved at s
  rw [Nat.testBit_or, Bool.or_eq_true, puts_bit b, second_bit, b, Bool.and_true] at s
  rcases a.far j b (s.resolve_right (fun s => still s.1)) with m | ⟨_, m⟩ | m
  · exact absurd m.1 still
  · have := plus_small (show c.home j ≤ top by have := known.1.2; have := known.2; omega) (show 8 ≤ 16 by decide)
    omega
  · omega

-- A jump to another function, which owes what this one did.
theorem Linked.pass {S : Int → Option V} {g h : Nat} {Z Z' : Nat → V} {s : Int} {fs : List (Frame V)} (l : Linked t w S g Z s fs) (sp : Z' 31 = Z 31)
    (never : ((Table.contract t) g).never = 1 → ((Table.contract t) h).never = 1)
    (quiet : ((Table.contract t) g).quiet = 1 → ((Table.contract t) h).quiet = 1)
    (keep : ((Table.contract t) h).never = 1 ∨ ∀ j, has ((Table.contract t) g).keeps j = true ∨ ((Table.contract t) g).kind = 2 ∧ has savedRegs j = true → j ≠ 29 →
      Z' j = Z j ∧ (has ((Table.contract t) h).keeps j = true ∨ ((Table.contract t) h).kind = 2 ∧ has savedRegs j = true)) : Linked t w S h Z' s fs := by
  have pass : ∀ {owes a}, Pays t g owes Z a → Pays t h owes Z' a := by
    intro owes a p
    rcases p with p | p
    · exact .inl (never p)
    · refine keep.imp id fun keep j o b => ?_
      obtain ⟨e, k⟩ := p j o b
      obtain ⟨e', k'⟩ := keep j k b
      exact ⟨e'.trans e, k'⟩
  cases l with
  | nil => exact .nil
  | outside pays e k same l u rest => exact .outside (pass pays) (sp.trans e) k same l u rest
  | row here real pays e sp' high still n c c' next other l u d rest =>
    exact .row here real (pass pays) (sp.trans e) sp' high still (fun e => never (n e)) (fun e => quiet (c e)) (fun e => quiet (c' e)) next other l u d rest

theorem pays_pointer (f : Facts t) {g k : Nat} {A : Nat → V} (here : t.rows[k]? = some ((Table.row t) k)) (z : ((Table.row t) k).callee = 0)
    (conv : ((Table.contract t) g).never = 1 ∨ ((Table.contract t) g).kind = 2 ∨ Under savedRegs ((Table.contract t) g).keeps) :
    Pays t g (owed t (.row k)) A A := by
  have o : owed t (.row k) = savedRegs := by
    rw [owed_row here (by rw [z]; exact f.pointer.1)]; exact f.pointer.2.2.2.2.2.2.2.1
  rw [o]
  rcases conv with e | e | e
  · exact .inl e
  · exact .inr fun j s _ => ⟨rfl, .inr ⟨e, s⟩⟩
  · exact .inr fun j s _ => ⟨rfl, .inl (e j s)⟩

-- One landing pad after another.
theorem Back.chain {S : Int → Option V} {s : Int} {c : Contract} {q q' : Row} {keeps : Mask} {a Z : Nat → V} {z : Int} {o u : Nat → Bool}
    (h : Back w S s c q keeps a Z z o u) (l : leads q q' 0 0 (first q.bank) (second q.bank) = true) : Back w S s c q' keeps a Z z o u := by
  have l := led l (first_lt _) (second_lt _)
  refine ⟨fun j b x => h.held j b ?_, fun j b x => h.saved j b ?_, fun p m => ?_⟩
  · have := l.held j b x
    rw [first_bit, Bool.and_eq_true] at this
    exact this.1
  · have := l.saved j b x
    rw [second_bit, Bool.and_eq_true] at this
    exact this.1
  · rcases l.points p m with x | x | ⟨x, _⟩
    · rw [x]; exact ⟨points_zero, fun n _ b => by rw [Nat.zero_testBit] at b; cases b⟩
    · rw [x]; exact ⟨points_zero, fun n _ b => by rw [Nat.zero_testBit] at b; cases b⟩
    · exact h.points p x

theorem quiet_not {g : Nat} (h : quiet t g = false) : ((Table.contract t) g).quiet ≠ 1 := by
  unfold quiet at h
  cases e : t.contracts[g]? with
  | none => unfold Table.contract; rw [e]; exact (by decide : (0 : Nat) ≠ 1)
  | some c => rw [contract_of e]; rw [e] at h; dsimp only at h; exact fun x => by rw [x] at h; cases h

theorem silent_never {g : Nat} (h : silent t g = false) : ((Table.contract t) g).never ≠ 1 := by
  unfold silent at h
  cases e : t.contracts[g]? with
  | none => unfold Table.contract; rw [e]; exact (by decide : (0 : Nat) ≠ 1)
  | some c => rw [contract_of e]; rw [e] at h; dsimp only at h; exact fun x => by rw [x] at h; cases h

-- What `below` and a base at the entry's sp say.
theorem below_free {r : Row} (h : belowOk r = true) (b : r.base = entrySp) : has r.writes 31 = false := by
  unfold belowOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have := (h.resolve_left (fun e => by rw [b] at e; exact absurd e (by decide))).1.1.1.2
  rw [← word_bit (by decide)]
  cases e : (word64 r.writes).testBit 31 with
  | false => rfl
  | true => have := and_zero this e; exact absurd this (by decide)

theorem entry_sp {r : Row} {c : Contract} {A Z : Nat → V} {z : Int} {S : Int → Option V} {O U : Nat → Bool} (known : knownOk r = true) (b : r.base = entrySp)
    (h : Anchored w c r A Z z S O U) : w.point (A 31) = z + top := by
  unfold knownOk at known
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at known
  have p : Row.pointers r entrySp := by
    rw [← b]
    rcases known.1.1.2 with ((e | e) | e) | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))
  exact (h.points _ p 31 (by decide) (by decide)).1

theorem frames_step (f : Facts t) (placed : Placed t w) {a : Arm V B} (h : Sound t w a) (u : Input V B I W × Option (Junk V B)) :
    Safe t w (armStep t w a u) := by
  obtain ⟨u, v⟩ := u
  cases h with
  | unwind loud link =>
    unfold armStep
    cases link with
    | nil => trivial
    | outside pays sp keep same l u rest =>
      refine fine_unless fun back => .outside (fun j s n => ?_) keep rest
      cases b : has bankRegs j with
      | true => rw [over_in b]; exact same j s n
      | false =>
        rw [over_out b, Classical.byContradiction fun ne => back ⟨j, (saved_cases s).resolve_right (by rw [b]; exact Bool.false_ne_true), ne⟩]
        exact same j s n
    | row here real pays sp keep high still never calm up next other l u d rest =>
      dsimp only
      rw [here]
      exact .seek real (fun e => loud (up e)) keep high (other.resolve_left (fun e => loud (calm e))) u d rest
  | @seek q h k brings loose x A Z' a m rest' O U o v' S z s lo real loud sp high other u d rest =>
    unfold armStep
    dsimp only
    by_cases gone : h = nowhere
    · rw [ite_eq_left gone]; exact .unwind loud rest
    rw [ite_eq_right gone]
    obtain ⟨owner, back⟩ := other.resolve_left gone
    cases at' : t.rows[h]? with
    | none => trivial
    | some r =>
      have re := row_of at'
      subst re
      dsimp only
      by_cases k5 : ((Table.row t) h).kind = 5
      case neg => rw [ite_eq_right k5]; trivial
      rw [ite_eq_left k5]
      have fit := f.row h _ at' (by rw [owner]; exact real)
      have pad := (framed (row_cases fit.ok).1).pad k5
      have ok := (row_kind fit.ok).2.2.2.2 k5
      unfold handlerOk at ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨_, chain⟩, follow⟩ := ok
      split
      · generalize back' : brought t _ ((Table.row t) h) v (given ((Table.row t) h) brings A) = B
        refine fine_unless fun unwound => fine_unless fun jumped => ?_
        have g31 : given ((Table.row t) h) brings A 31 = A 31 := by
          unfold given
          split
          · split
            · exact over_out (by decide)
            · rfl
          · rfl
        have b31 : B 31 = A 31 := by
          rw [← back']
          unfold brought
          split
          · exact g31
          · split
            · exact g31
            · rw [over_out (by rw [has_and, show has bankRegs 31 = false by decide, Bool.and_false])]; exact g31
        -- what is back as it was at the call
        have same : (∀ j, has savedRegs j = true → has (owed t (.row k)) j = true → B j = a j) ∨
            ((Table.row t) h).toLocal = 0#128 ∧ ∀ j, has carriedRegs j = true ∨ alone t ((Table.row t) h).owner o j = true → B j = a j := by
          by_cases zero : ((Table.row t) h).toLocal = 0#128
          · refine .inr ⟨zero, fun j e => Classical.byContradiction fun ne => jumped ⟨zero, .inr ⟨j, e, ne⟩⟩⟩
          · refine .inl fun j b e => Classical.byContradiction fun ne => unwound ⟨zero, j, ?_, ne⟩
            rw [has_and, e, b]; rfl
        have a31 : A 31 = a 31 := b31.symm.trans <| same.elim (fun s => s 31 (by decide) sp) (fun s => s.2 31 (.inl (by decide)))
        have plain : ∀ {j}, has savedRegs j = true → has frameRegs j = false := fun b =>
          out_of (within_iff.mp (show within savedRegs (~~~frameRegs) = true by decide)) b
        have R : ∀ j, has savedRegs j = true → over frameRegs a (over restoredRegs B A) j = B j := by
          intro j b
          rw [over_out (plain b), over_in (within_iff.mp (show within savedRegs restoredRegs = true by decide) j b)]
        have follow := follows_next follow
        refine .run (Z := Z') (z := z) (s := s) fit.next (by rw [follow.1, owner]; exact real) ⟨?_, ?_, ?_, ?_, high⟩ d ?_
        · intro j b x
          rw [R j (bank_saved j b)]
          have go : ((Table.row t) h).bank.testBit j = true → B j = a j →
              B j = Z' j ∧ (o j && has (owed t (.row k)) j) = true := by
            intro x e
            obtain ⟨keep, e', o'⟩ := back.held j b x
            exact ⟨e.trans e', by rw [o', keep]; rfl⟩
          rcases pad.2.1 with l | ⟨zero, l⟩
          · have := (led l (and_lt (nt_lt _)) (second_lt _)).held j b x
            have l64 : j < 64 := Nat.lt_trans (bank_lt b) (by decide)
            rw [Nat.testBit_and, nt_bit (first_lt _) l64, first_bit, first_bit, b, Bool.and_true, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at this
            obtain ⟨keep, _, o'⟩ := back.held j b this.1
            rw [owner] at this
            exact go this.1 (same.elim (fun s => s j (bank_saved j b) keep) (fun s => s.2 j (.inr (by unfold alone; rw [fit.own]; dsimp only; rw [b, owner, this.2, o']; rfl))))
          · have := (led l (first_lt _) (second_lt _)).held j b x
            rw [first_bit, Bool.and_eq_true] at this
            have s := same.resolve_right (fun s => by have := zero.symm.trans s.1; exact absurd this (by decide))
            exact go this.1 (s j (bank_saved j b) (back.held j b this.1).1)
        · intro j b x
          rw [follow.1, owner]
          have : ((Table.row t) h).bank.testBit (j + 10) = true := by
            have : (second ((Table.row t) h).bank).testBit j = true := by
              rcases pad.2.1 with l | ⟨_, l⟩
              · exact (led l (and_lt (nt_lt _)) (second_lt _)).saved j b x
              · exact (led l (first_lt _) (second_lt _)).saved j b x
            rw [second_bit, Bool.and_eq_true] at this
            exact this.1
          obtain ⟨_, l, e⟩ := back.saved j b this
          rw [above_at (by rw [a31]; exact l)]; exact e
        · intro p m n l b
          have go : Row.pointers ((Table.row t) h) p → B n = a n →
              w.point (over frameRegs a (over restoredRegs B A) n) = z + (p / 4294967296 : Nat) ∧
                (has bankRegs n = true → (o n && has (owed t (.row k)) n) = false) ∧
                (has volatileRegs n && (!has restoredRegs n || U n)) = false := by
            intro x e
            obtain ⟨this, keep⟩ := back.points p x
            have s := (keep n l b).2
            rw [R n s, e]
            refine ⟨(this n l b).1, fun k => by rw [(this n l b).2.1 k]; rfl, ?_⟩
            cases v : has volatileRegs n with
            | false => rfl
            | true => rw [volatile_saved v] at s; cases s
          have zero : p ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at b; cases b
          rcases pad.2.1 with h | ⟨bank, h⟩
          · obtain ⟨x, y⟩ := (((led h (and_lt (nt_lt _)) (second_lt _)).points p m).resolve_left zero).resolve_left zero
            have := y n l b
            rw [nt_bit (by decide) (by omega)] at this
            have two : ∀ n, n < 32 → ¬ (!(spBit ||| 0x20000000).testBit n) = true → has carriedRegs n = true := by decide
            have c := two n l this
            exact go x (same.elim (fun s => s n (carried_saved n c) ((back.points p x).2 n l b).1) (fun s => s.2 n (.inl c)))
          · obtain ⟨x, y⟩ := (((led h (first_lt _) (second_lt _)).points p m).resolve_left zero).resolve_left zero
            have s := same.resolve_right (fun s => by have := bank.symm.trans s.1; exact absurd this (by decide))
            obtain ⟨keep, c⟩ := (back.points p x).2 n l b
            exact go x (s n c keep)
        · intro j k' s
          rw [follow.1, owner] at k'
          rw [owner] at pad
          rw [pad.1.2 j k'] at s; cases s
        · rw [follow.1, owner]
          exact rest.move fun x v l e => ⟨by rw [above_at (by rw [a31]; exact Int.le_trans u l)]; exact e, l⟩
      · refine .seek (lo := lo) real loud sp high ?_ u d rest
        unfold handled at chain
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at chain
        rcases pad.2.2 with e | l
        · exact .inl e
        · rcases chain with e | ⟨⟨_, e⟩, _⟩
          · exact .inl e
          · exact .inr ⟨by rw [e, owner], back.chain l⟩
  | outside same keep link =>
    rename_i g A Z loose m as O U S s
    cases u with
    | go _ _ => trivial
    | stop => trivial
    | throw m' stores says q v' junk =>
      unfold armStep
      dsimp only
      cases q : quiet t g with
      | true => trivial
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        exact fine_unless fun _ => .unwind (quiet_not q) link
    | ret m' stores says v' junk =>
      unfold armStep
      dsimp only
      cases e : silent t g with
      | true => trivial
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        refine fine_unless fun _ => ?_
        cases as with
        | nil => trivial
        | cons fr rest =>
          have keep := keep.resolve_left (fun e => by cases e)
          exact return_fine f link (silent_never e) (fun j h n => by
            have s : has savedRegs j = true := h.elim (keep j) (·.2)
            rw [over_in s]; exact same j s n)
    | call m' stores says q v' junk =>
      unfold armStep
      dsimp only
      split
      · trivial
      cases w.resolve q with
      | none => trivial
      | some h =>
        dsimp only
        refine fine_unless fun _ => ?_
        refine enter_fine f (fun e => by cases e) (fun low conv => .inl ⟨(conv rfl).1, ?_⟩)
        have low := low rfl
        dsimp only at low ⊢
        refine .outside (s' := max s (w.point (over savedRegs A (over argumentRegs v' junk) 31))) ?_ rfl keep (fun j s n => by rw [over_in s]; exact same j s n)
          (Int.le_max_right _ _) (Int.le_max_right _ _) (link.move fun x v l e => ?_)
        · rcases (conv rfl).2 with e | e | e
          · exact .inl e
          · exact .inr fun j s _ => ⟨rfl, .inr ⟨e, s⟩⟩
          · exact .inr fun j s _ => ⟨rfl, .inl (e j s)⟩
        · have := low x v e
          exact ⟨by rw [above_at this]; exact e, Int.max_le.mpr ⟨l, this⟩⟩
  | run here real holds up link =>
    rename_i k A Z loose m as O U S z lo
    cases u with
    | stop => trivial
    | ret _ _ _ _ _ => trivial
    | call _ _ _ _ _ _ => trivial
    | throw _ _ _ _ _ _ => trivial
    | go i others =>
      have fit := f.row k _ here real
      have fr := framed (row_cases fit.ok).1
      have inner : ((Table.contract t) ((Table.row t) k).owner).kind ≠ 2 := by
        have := inner_kind fit.ok
        omega
      unfold armStep
      dsimp only
      rw [here]
      dsimp only
      refine fine_unless fun _ => fine_unless fun _ => fine_unless fun fits => fine_unless fun calm => ?_
      have e := effect fr.acts fr.leaves holds (fr.known.imp id (fun ok => known_of placed here fit.own ok holds m i fits))
        (fun b x n h => calm ⟨b, x, n, h⟩)
      try dsimp only at e ⊢
      generalize same : over ((Table.row t) k).writes _ A = A' at e ⊢
      have keep : has ((Table.row t) k).writes 31 = false → A' 31 = A 31 := fun h => by rw [← same]; exact over_out h
      generalize stored ((Table.row t) k) _ A S _ = S' at e ⊢
      generalize (fun j => if has ((Table.row t) k).writes j = true then (found ((Table.row t) k) S _ j).isSome else O j) = O' at e ⊢
      generalize (fun j => !has ((Table.row t) k).writes j && U j) = U' at e ⊢
      generalize w.arm k _ m i = x
      generalize written ((Table.row t) k) v _ x.mem = m'
      have link' : Linked t w S' ((Table.row t) k).owner Z lo as := link.move fun x v l h => ⟨e.above x v (Int.le_trans up l) h, l⟩
      have base : decide (((Table.row t) k).base ≠ 0) = false → ((Table.row t) k).base = 0 := fun h => Classical.not_not.mp (of_decide_eq_false h)
      -- where sp is when a function is entered
      have sp : belowOk ((Table.row t) k) = true → (decide (((Table.row t) k).base ≠ 0) = false → ∀ x v, S' x = some v → w.point (A' 31) ≤ x) →
          (∀ x v, lo ≤ x → S' x = some v → above (w.point (A' 31)) S' x = some v ∧ w.point (A' 31) ≤ x) ∧
          ∀ j, has bankRegs j = true → (Row.saved ((Table.row t) k)).testBit j = true → w.point (A' 31) ≤ z + ((Table.contract t) ((Table.row t) k).owner).home j := by
        intro b low
        by_cases n : ((Table.row t) k).base = 0
        · have low := low (decide_eq_false (fun h => h n))
          exact ⟨fun x v _ h => ⟨by rw [above_at (low x v h)]; exact h, low x v h⟩, fun j b x => low _ _ (e.saved j b x)⟩
        · obtain ⟨free, a, b⟩ := below_sp b n (fr.known.resolve_left (fun e => n e.1)) fr.acts holds
          rw [keep free]
          exact ⟨fun x v l h => ⟨by rw [above_at (by omega)]; exact h, by omega⟩, b⟩
      -- sp is back where it was
      have level : ((Table.row t) k).base = entrySp → has ((Table.row t) k).writes 31 = false → A' 31 = Z 31 := fun b free => by
        have n : ((Table.row t) k).base ≠ 0 := fun h => by rw [b] at h; exact absurd h (by decide)
        have known := fr.known.resolve_left (fun e => n e.1)
        rw [keep free]
        exact placed.1 _ _ ((entry_sp known b holds).trans holds.peak.symm)
      -- what the function has given back when its base is sp at the entry
      have paid : (∀ j, has bankRegs j = true → has ((Table.contract t) ((Table.row t) k).owner).keeps j = true → (Row.held ((Table.row t) k)).testBit j = true) → A' 31 = Z 31 →
          Paid t ((Table.row t) k).owner A' Z := by
        intro back level j h n
        have h := h.resolve_right (fun h => inner h.1)
        cases s : has savedRegs j with
        | false => exact e.still j h s
        | true =>
          rcases saved_cases s with c | b
          · rcases carried_two c with c | c
            · exact absurd c n
            · rw [c]; exact level
          · exact (e.held j b (back j b h)).1
      split
      · rename_i k0
        have fl := (row_kind fit.ok).1 k0
        unfold flowOk at fl
        simp only [Bool.and_eq_true] at fl
        have own : ∀ {n : Row} {l s d o : Mask}, follows ((Table.row t) k) ((Table.contract t) ((Table.row t) k).owner) n l s d o = true → n.owner = ((Table.row t) k).owner := by
          intro n l s d o h
          unfold follows at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact h.1.1.1.1
        cases x.taken with
        | true => rw [ite_eq_left rfl]; exact .run fit.next (by rw [own fl.1]; exact real) (by rw [own fl.1]; exact on e (fr.flow k0).1) up (by rw [own fl.1]; exact link')
        | false => rw [ite_eq_right Bool.false_ne_true]; exact .run fit.other (by rw [own fl.2]; exact real) (by rw [own fl.2]; exact on e (fr.flow k0).2) up (by rw [own fl.2]; exact link')
      split
      · rename_i k1
        obtain ⟨below, part, keep, leaves, next, other⟩ := fr.call k1
        have co := (row_kind fit.ok).2.1 k1
        unfold callOk at co
        simp only [Bool.and_eq_true] at co
        have ow := owed_row here fit.callee
        have linked : ∀ {g : Nat}, (decide (((Table.row t) k).base ≠ 0) = false → ∀ x v, S' x = some v → w.point (A' 31) ≤ x) → Pays t g (owed t (.row k)) A' A' →
            (((Table.contract t) ((Table.row t) k).callee).never = 1 → ((Table.contract t) g).never = 1) →
            (((Table.contract t) ((Table.row t) k).callee).quiet = 1 → ((Table.contract t) g).quiet = 1) →
            Linked t w (above (w.point (A' 31)) S') g A' (w.point (A' 31)) (⟨.row k, A', loose, O', U'⟩ :: as) := by
          intro g low pays never calm
          obtain ⟨more, mine⟩ := sp below low
          have shift : ∀ x v, w.point (A' 31) ≤ x → S' x = some v → above (w.point (A' 31)) S' x = some v ∧ w.point (A' 31) ≤ x :=
            fun x v l h => ⟨by rw [above_at l]; exact h, l⟩
          refine .row (Z' := Z) (z := z) (s' := max lo (w.point (A' 31))) here real pays rfl (by rw [ow]; exact keep) holds.peak ?_ never calm (fun e => calm (fr.quiet (.inl k1) e)) ?_ ?_ (Int.le_max_right _ _) (Int.le_max_right _ _)
            (Int.le_trans up (Int.le_max_left _ _)) (link'.move fun x v l h => ⟨(more x v l h).1, Int.max_le.mpr ⟨l, (more x v l h).2⟩⟩)
          · rw [ow]
            exact leaves.imp id fun leaves j k s => ⟨leaves j k s, e.still j k s⟩
          · rw [ow]
            rcases next with n | n
            · exact .inl n
            · have fo := co.2
              rw [Bool.or_eq_true, beq_iff_eq] at fo
              rcases fo with fo | fo
              · exact .inl fo
              · exact .inr ⟨(follows_next fo).1, (back e mine n rfl).move shift⟩
          · rw [ow]
            rcases other with n | n | n
            · exact .inl n
            · exact .inr (.inl n)
            · have ho := co.1.1.1.1.1
              unfold handled at ho
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
              rcases ho with ho | ho
              · exact .inr (.inl ho)
              · exact .inr (.inr ⟨ho.1.2, (back e mine n rfl).move shift⟩)
        split
        · rename_i ptr
          cases w.resolve x.goes with
          | none => trivial
          | some g =>
            exact enter_fine f (fun e => by cases e) (fun low conv => .inl ⟨(conv rfl).1,
              linked low (pays_pointer f here ptr (conv rfl).2) (fun e => by rw [show ((Table.row t) k).callee = 0 from ptr, f.pointer.2.2.1] at e; cases e)
                (fun e => by rw [show ((Table.row t) k).callee = 0 from ptr, f.pointer.2.2.2.2.2.2.2.2.2] at e; cases e)⟩)
        · exact enter_fine f (fun _ => fit.callee) (fun low _ => .inl ⟨part,
            linked low (.inr fun j o _ => ⟨rfl, .inl (by rw [ow] at o; exact o)⟩) id id⟩)
      split
      · rename_i k2
        have re := (row_kind fit.ok).2.2.1 k2
        unfold retOk at re
        simp only [Bool.and_eq_true, beq_iff_eq] at re
        obtain ⟨back, b, free⟩ := fr.back k2
        refine fine_unless fun _ => ?_
        exact return_fine f link' (by rw [re.1.1]; decide) (paid back (level b free))
      split
      · rename_i k3
        have ta := (row_kind fit.ok).2.2.2.1 k3
        unfold tailOk at ta
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ta
        have never := ta.2
        split
        · rename_i ptr
          have loud : ((Table.contract t) ((Table.row t) k).owner).quiet ≠ 1 := fun e => by
            have := fr.quiet (.inr k3) e
            rw [show ((Table.row t) k).callee = 0 from ptr, f.pointer.2.2.2.2.2.2.2.2.2] at this; cases this
          cases w.resolve x.goes with
          | none =>
            dsimp only
            split
            · exact .unwind loud link'
            · trivial
          | some g =>
            dsimp only
            refine fine_unless fun quiet => fine_unless fun lands' => ?_
            have ends : ((Table.contract t) ((Table.row t) k).owner).never ≠ 1 := fun e => quiet (by rw [silent_of fit.own, e]; rfl)
            obtain ⟨below, keeps, tail⟩ := (fr.tail k3).resolve_left (fun e => lands' (by unfold lands; rw [fit.own]; dsimp only; rw [e.2]; rfl))
            obtain ⟨⟨_, back⟩, b⟩ := tail.resolve_right (fun e => by have := e.1; rw [show ((Table.row t) k).callee = 0 from ptr, f.pointer.2.2.2.2.2.2.2.2.1] at this; cases this)
            have here := paid back (level b (below_free below b))
            refine enter_fine f (fun e => by cases e) (fun low conv => .inl ⟨(conv rfl).1, ?_⟩)
            refine ((link'.pass (Z' := A') (level b (below_free below b)) (fun e => absurd e ends) (fun e => absurd e loud) ?_).move (sp below low).1)
            have only : ∀ j, has ((Table.contract t) ((Table.row t) k).owner).keeps j = true → has savedRegs j = true := fun j h => by
              have := keeps j h
              rw [show ((Table.row t) k).callee = 0 from ptr, f.pointer.2.2.2.2.2.2.2.1] at this; exact this
            rcases (conv rfl).2 with c | c | c
            · exact .inl c
            · exact .inr fun j h n => ⟨here j h n, .inr ⟨c, only j (h.resolve_right fun h => inner h.1)⟩⟩
            · exact .inr fun j h n => ⟨here j h n, .inl (c j (only j (h.resolve_right fun h => inner h.1)))⟩
        · rename_i ptr
          obtain ⟨below, keeps, tail⟩ := (fr.tail k3).resolve_left (fun e => ptr e.1)
          have never : ((Table.contract t) ((Table.row t) k).owner).never = 1 → ((Table.contract t) ((Table.row t) k).callee).never = 1 := by
            intro e
            rcases never with (n | n) | n
            · omega
            · exact n
            · exact absurd n ptr
          refine enter_fine f (fun _ => fit.callee) (fun low _ => ?_)
          rcases tail with ⟨⟨part, back⟩, b⟩ | ⟨part, entry, saves, homes, l⟩
          · have here := paid back (level b (below_free below b))
            refine .inl ⟨part, (link'.pass (Z' := A') (level b (below_free below b)) never (fr.quiet (.inr k3)) (.inr fun j h n => ?_)).move (sp below low).1⟩
            exact ⟨here j h n, .inl (keeps j (h.resolve_right fun h => inner h.1))⟩
          · have h := on e l
            obtain ⟨more, mine⟩ := sp below low
            -- of what a call may change the callee keeps what this function leaves
            have z31 : over savedRegs Z A' 31 = Z 31 := over_in (by decide)
            refine .inr ⟨part, rfl, ?_, over savedRegs Z A', z, lo, ⟨fun j b x => ?_, fun j b x => ?_, fun p m => ?_, fun j _ s => ?_, by rw [z31]; exact h.peak⟩, up,
              (link'.pass (Z' := over savedRegs Z A') z31 never (fr.quiet (.inr k3)) (.inr fun j h' n => ⟨?_, .inl (keeps j (h'.resolve_right fun h => inner h.1))⟩)).move fun x v l h => ⟨(more x v l h).1, l⟩⟩
            · intro k2
              rcases cases_of f fit.callee with ⟨_, _, _, a⟩ | a
              · rcases a with a | a <;> omega
              · have := a.2.2.2.2.2; omega
            · rw [← entry] at x
              obtain ⟨e, o⟩ := h.held j b x
              exact ⟨by rw [over_in (bank_saved j b)]; exact e, o⟩
            · rw [← entry] at x
              rw [← homes j b, over_in (bank_saved j b)]
              have := (led l (held_lt _) (saved_lt _)).saved j b x
              rw [above_at (mine j b this)]
              exact h.saved j b x
            · rw [← entry] at m; exact h.points p m
            · exact (over_out s).symm
            · cases s : has savedRegs j with
              | true => exact over_in s
              | false => rw [over_out s]; exact e.still j (h'.resolve_right fun h => inner h.1) s
      trivial

-- What a function has given back where its base is sp at the entry.
theorem settled (f : Facts t) (placed : Placed t w) {k : Nat} {A Z : Nat → V} {v : Option (Nat → V)} {m : Int → B} {i : I} {z : Int} {S : Int → Option V}
    {O U : Nat → Bool} (here : t.rows[k]? = some ((Table.row t) k)) (real : ((Table.row t) k).owner ≠ 0)
    (holds : Anchored w ((Table.contract t) ((Table.row t) k).owner) ((Table.row t) k) A Z z S O U)
    (fits : ¬ ∃ zero, Origin w ((Table.row t) k) (lax v (blank t ((Table.row t) k).owner O U) A) zero ∧ ¬ Fits ((Table.row t) k) zero)
    (calm : ¬ (((Table.row t) k).base = 0 ∧ ∃ a, S a ≠ none ∧ hits (w.stores k (w.pick ((Table.row t) k).reads (lax v (blank t ((Table.row t) k).owner O U) A)) m i) a))
    (b : ((Table.row t) k).base = entrySp) (free : has ((Table.row t) k).writes 31 = false)
    (held : ∀ j, has bankRegs j = true → has ((Table.contract t) ((Table.row t) k).owner).keeps j = true → (Row.held ((Table.row t) k)).testBit j = true) :
    Paid t ((Table.row t) k).owner (over ((Table.row t) k).writes (fun j =>
      (found ((Table.row t) k) S (w.place k (w.pick ((Table.row t) k).reads (lax v (blank t ((Table.row t) k).owner O U) A)) m i) j).getD
        ((w.arm k (w.pick ((Table.row t) k).reads (lax v (blank t ((Table.row t) k).owner O U) A)) m i).regs j)) A) Z ∧
      over ((Table.row t) k).writes (fun j =>
      (found ((Table.row t) k) S (w.place k (w.pick ((Table.row t) k).reads (lax v (blank t ((Table.row t) k).owner O U) A)) m i) j).getD
        ((w.arm k (w.pick ((Table.row t) k).reads (lax v (blank t ((Table.row t) k).owner O U) A)) m i).regs j)) A 31 = Z 31 := by
  have fit := f.row k _ here real
  have fr := framed (row_cases fit.ok).1
  have inner := inner_kind fit.ok
  have known := fr.known.resolve_left (fun e => by have := e.1; rw [b] at this; exact absurd this (by decide))
  have e := effect fr.acts fr.leaves holds (.inr (known_of placed here fit.own known holds m i fits)) (fun b x n h => calm ⟨b, x, n, h⟩)
  have level : ∀ i' : Nat → V, over ((Table.row t) k).writes i' A 31 = Z 31 := fun i' => by
    rw [over_out free]; exact placed.1 _ _ ((entry_sp known b holds).trans holds.peak.symm)
  refine ⟨fun j h n => ?_, level _⟩
  have h := h.resolve_right (fun h => by have := h.1; omega)
  cases s : has savedRegs j with
  | false => exact e.still j h s
  | true =>
    rcases saved_cases s with c | b
    · rcases carried_two c with c | c
      · exact absurd c n
      · rw [c]; exact level _
    · exact (e.held j b (held j b h)).1

theorem step (f : Facts t) (faith : Faithful t w) {c : Emitted V B} {a : Arm V B} (rel : Rel t c a)
    (placed : Placed t w) (sound : Sound t w a) (u : Input V B I W) (g : Junk V B) (told : Told t w c u (cStep t w c u) g) : Match t (cStep t w c u) (armStep t w a (u, some g)) := by
  cases rel with
  | unwind same frames =>
    cases frames with
    | nil => exact rfl
    | outside r sub never rest =>
      rename_i q brings L X A loose n m R p O U S n' R' h l a x y i o i' u' cs as
      have shown : g.shown = X := told.shown _ _ rfl
      unfold cStep armStep
      dsimp only
      refine match_unless fun _ => ⟨?_, .outside (fun j h => ?_) sub never rest⟩
      · rw [pick_eq (g := lax ((some g).map Junk.shown) U A) fun j h => ?_]
        show X j = lax (some g.shown) U A j
        rw [lax_some, shown]
        cases u : U j with
        | true => rfl
        | false => exact (same.2.1 j h).resolve_left (by rw [u]; exact Bool.false_ne_true)
      · rw [over_out (out_of carried_plain h)]
        exact (same.2.1 j (within_iff.mp (show within carriedRegs shownRegs = true by decide) j h)).resolve_left
          (by rw [tame_not same.1 (carried_saved j h)]; exact Bool.false_ne_true)
    | row here real quiet outs go res handler owes rest =>
      unfold cStep armStep
      dsimp only
      rw [here]
      exact ⟨rfl, .seek same (.row here real quiet outs go res handler owes rest) handler⟩
  | seek same frames handler =>
    rename_i q h k brings l a L X A loose n x y i o i' u' m cs as R p O U S
    cases frames with
    | row here real quiet outs go res handler' owes rest =>
      rename_i n' R' E' p'
      unfold cStep armStep
      dsimp only
      by_cases gone : h = nowhere
      · rw [ite_eq_left gone, ite_eq_left gone]; exact ⟨rfl, .unwind same rest⟩
      · rw [ite_eq_right gone, ite_eq_right gone]
        obtain ⟨loc, keeps, kind, owner⟩ := handler.resolve_left gone
        have mine : ∀ {j}, has (Table.vague t h) j = true → undefined t ((Table.row t) k).owner o j = true ∧ has (owed t (.row k)) j = true := by
          intro j x
          obtain ⟨b, u, x⟩ := vague_bit x
          cases sound with
          | seek _ _ _ _ back _ _ _ =>
            obtain ⟨kept, _, mine⟩ := (back.resolve_left gone).2.held j b x
            have own := (f.row k _ here real).own
            rw [owner] at u
            exact ⟨by rw [undefined_of own, b, u, mine]; rfl, kept⟩
        have loc : Near t ((Table.row t) k).owner o u' ((Table.row t) h).loc l a := fun j x => by
          have := loc j x; rw [owner] at this; exact this.elim (fun x => .inl (blank_or.mpr (.inl (mine x).1))) id
        have keeps : ∀ j, has ((Table.row t) h).loc j = true → has bankRegs j = true → has (owed t (.row k)) j = true :=
          fun j x b => (keeps j x b).elim (fun x => (mine x).2) id
        have at' : t.rows[h]? = some ((Table.row t) h) := by
          cases e : t.rows[h]? with
          | none => unfold Table.row at kind; rw [e] at kind; cases kind
          | some r => rw [row_of e]
        rw [at']
        dsimp only
        rw [ite_eq_left kind, ite_eq_left kind]
        have fit := f.row h _ at' (by rw [owner]; exact real)
        have ok := (row_kind fit.ok).2.2.2.2 kind
        unfold handlerOk at ok
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, within_iff, within_iff] at ok
        obtain ⟨⟨⟨names, mine⟩, back⟩, next⟩ := ok
        have x31 : X 31 = A 31 := (same.2.1 31 (by decide)).resolve_left (by rw [tame_not same.1 (by decide)]; exact Bool.false_ne_true)
        -- a register that no call may change is right
        have firm : ∀ {j}, has ((Table.row t) h).loc j = true → has bankRegs j = false → has volatileRegs j = false → l j = a j := fun x b v =>
          (loc _ x).resolve_left (by
            rw [blank_plain b]
            intro e; rw [quiet _ e] at v; cases v)
        have names : ∀ j, has ((Table.row t) h).names j = true → l j = a j := by
          intro j e
          have := names j e
          rw [has_and, has_or, has_diff, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
          refine firm this.1 (this.2.elim (fun z => ?_) (·.2)) ?_
          · cases b : has bankRegs j with
            | false => rfl
            | true => rw [bank_frame b] at z; cases z
          · cases v : has volatileRegs j with
            | false => rfl
            | true =>
              rcases this.2 with z | z
              · rw [volatile_frame v] at z; cases z
              · rw [volatile_saved v] at z; cases z.1
        by_cases here' : ((Table.row t) h).address = q ∧ ∀ j, has ((Table.row t) h).names j = true → X 31 = l j
        · rw [ite_eq_left here', ite_eq_left ⟨here'.1, fun j e => by rw [← x31, here'.2 j e, names j e]⟩]
          generalize back' : brought t _ ((Table.row t) h) (some g) (given ((Table.row t) h) brings A) = B
          refine match_unless fun unwound => match_unless fun jumped => ?_
          have pad := (framed (row_cases fit.ok).1).pad kind
          have shown : ∀ j, has bankRegs j = false → B j = A j := by
            intro j b
            have : given ((Table.row t) h) brings A j = A j := by
              unfold given
              split
              · split
                · exact over_out b
                · rfl
              · rfl
            rw [← back']
            unfold brought
            dsimp only
            split
            · exact this
            · rw [over_out (by rw [has_and, b, Bool.and_false])]; exact this
          have own : ∀ j, has ((passedRegs ||| bankRegs) &&& ~~~((Table.row t) h).toLocal) j = true →
              (has volatileRegs j && (!has restoredRegs j || U j)) = true ∨ X j = over frameRegs a (over restoredRegs B A) j := by
            intro j e
            rw [has_diff, has_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at e
            have free : has frameRegs j = false := e.1.elim (out_of passed_plain) (out_of bank_plain)
            rw [over_out free]
            cases z : has restoredRegs j with
            | true =>
              rw [over_in z]
              cases b : has bankRegs j with
              | false =>
                rw [shown j b]
                refine (same.2.1 j ((has_diff _ _ _).trans (by rw [z, b]; rfl))).imp (fun u => ?_) id
                rw [same.1 j u, u, Bool.or_true]; rfl
              | true =>
                -- longjmp: the unwinder brings none of bankRegs in Ctx
                have zero : ((Table.row t) h).toLocal = 0#128 := by
                  refine pad.1.1.resolve_left fun x => ?_
                  rw [x, b] at e; cases e.2
                refine .inr ?_
                rw [← back']
                unfold brought
                dsimp only
                rw [ite_eq_left zero]
                unfold given
                split
                · rename_i v'
                  rw [ite_eq_left zero, over_in b]; exact same.2.2 v' rfl j b
                · exact absurd ⟨zero, .inl rfl⟩ jumped
            | false =>
              refine .inl ?_
              rcases e.1 with e | e
              · rw [within_iff.mp (show within (passedRegs &&& ~~~restoredRegs) volatileRegs = true by decide) j (by rw [has_diff, e, z]; rfl)]; rfl
              · rw [bank_restored j e] at z; cases z
          refine ⟨rfl, goes (E := E') ((Table.row t) h) fit.next next ?_ ?_ ?_ (fun j e => (own j e).imp (fun x => blank_or.mpr (.inr x)) id) (fun j e _ => own j e)
            (fun j e => by rw [has_zero] at e; cases e) ?_ rest⟩
          · rw [owner]; exact real
          · intro j e; rw [Bool.and_eq_true] at e; exact e.1
          · intro j e
            rw [has_and, has_or, Bool.and_eq_true, Bool.or_eq_true] at e
            rw [owner]
            rcases e.2 with z | z
            · refine .inr ?_
              have b : has bankRegs j = false := by rw [← Bool.not_eq_true]; intro b; rw [bank_frame b] at z; cases z
              have v : has volatileRegs j = false := by rw [← Bool.not_eq_true]; intro v; rw [volatile_frame v] at z; cases z
              rw [over_in z]
              exact firm e.1 b v
            · have b := mine j z
              have keep := keeps j e.1 b
              refine (loc j e.1).imp (fun u => ?_) (fun u => ?_)
              · rcases blank_or.mp u with u | u
                · refine blank_or.mpr (.inl ?_)
                  unfold undefined at u ⊢
                  split at u
                  · cases u
                  · rw [Bool.and_eq_true] at u ⊢; exact ⟨u.1, by dsimp only; rw [u.2, keep]; rfl⟩
                · rw [tame_not quiet (bank_saved j b)] at u; cases u
              · rw [over_out (bank_frame b), over_in (bank_restored j b), u]
                refine Classical.byContradiction fun ne => unwound ⟨fun zero => (by rw [zero, has_zero] at z; cases z), j, ?_, fun x => ne x.symm⟩
                rw [has_and, keep, bank_saved j b]; rfl
          · rw [owner]; exact owes
        · rw [ite_eq_right here', ite_eq_right (fun e => here' ⟨e.1, fun j n => by rw [x31, e.2 j n, names j n]⟩)]
          refine ⟨rfl, .seek same (.row here real quiet outs go res handler' owes rest) ?_⟩
          rcases handler_of back with e | ⟨s, e, o⟩
          · exact .inl e
          · exact .inr ⟨fun j x => (s j x).imp id fun x => by rw [o, owner]; exact loc j x, fun j x b => (s j x).imp id fun x => keeps j x b, e, by rw [o, owner]⟩
  | outside same sub never frames =>
    rename_i h0 L X A loose n m cs as R O U S
    -- what the callee keeps and what the environment leaves
    have both : ∀ {j : Nat} {v D : Nat → V}, has bankRegs j = false → v j = D j → over carriedRegs X v j = over savedRegs A D j := by
      intro j v D z h
      cases e : has savedRegs j with
      | true =>
        have c := (saved_cases e).resolve_right (by rw [z]; exact Bool.false_ne_true)
        rw [over_in c, over_in e]; exact same j c
      | false =>
        have c : has carriedRegs j = false := by
          cases c : has carriedRegs j with
          | false => rfl
          | true => rw [carried_saved j c] at e; cases e
        rw [over_out c, over_out e, h]
    have none : Tame fun _ => false := fun _ h => by cases h
    cases u with
    | go _ _ => exact rfl
    | stop => exact rfl
    | throw m' stores says q v' junk =>
      unfold cStep armStep
      dsimp only
      refine match_unless fun _ => match_unless fun _ => ?_
      exact ⟨rfl, .unwind (carry_eq ⟨none, fun j h => .inr (over_in h).symm, fun _ e j _ => by cases e; rfl⟩) frames⟩
    | ret m' stores says v' junk =>
      have shown := told.shown
      unfold cStep at shown ⊢
      unfold armStep
      dsimp only at shown ⊢
      refine match_unless fun loud => match_unless fun _ => ?_
      have n0 : n = false := by
        cases n with
        | false => rfl
        | true => exact absurd (never rfl) loud
      subst n0
      have less : ∀ {j}, has unsetRegs j = true → ∀ x : Bool,
          (if x = true then unsets (~~~resultRegs) (unsets (~~~resultRegs) fun _ => false) else unsets (~~~resultRegs) fun _ => false) j = true := by
        intro j z x
        have v := unset_volatile j z
        have r : has (~~~resultRegs) j = true := within_iff.mp (show within unsetRegs (~~~resultRegs) = true by decide) j z
        cases x with
        | true => rw [ite_eq_left rfl]; exact unsets_new v r
        | false => rw [ite_eq_right Bool.false_ne_true]; exact unsets_new v r
      refine returns (s := { (⟨.outside h0, A, loose, m, as, O, U, S⟩ : Arm V B) with mem := m', void := _ }) f frames
        (by cases loose <;> exact tame_unsets) rfl (fun fr rest eq x29 => ?_) (fun _ _ _ _ j h => ?_) (fun j h => by rw [has_zero] at h; cases h) shown
      · dsimp only at eq
        subst eq
        have s31 : ∀ {j} {D : Nat → V}, has savedRegs j = true → over savedRegs A D j = A j := fun h => over_in h
        cases sound with
        | outside back keep link =>
          have loud : ((Table.contract t) h0).never ≠ 1 := silent_never (Bool.eq_false_iff.mpr loud)
          exact link.paid loud (fun j k n => by
            have s : has savedRegs j = true := k.elim (keep.resolve_left (fun e => by cases e) j) (·.2)
            rw [over_in s]; exact back j s n) (fun x => x29 (by rw [has_or, x]; rfl))
      · have z := sub j h
        rcases passed_cases z with e | e
        · exact .inr (both (out_of arguments_plain (passed_arguments j z)) (by rw [over_in e]))
        · exact .inl (less e loose)
    | call m' stores says q v' junk =>
      have shown := told.shown
      unfold cStep at shown ⊢
      unfold armStep
      dsimp only at shown ⊢
      refine match_unless fun _ => ?_
      cases e : w.resolve q with
      | none => exact breach_ok
      | some h =>
        rw [e] at shown
        dsimp only at shown ⊢
        have sees : Agree argumentRegs (over carriedRegs X v') (over savedRegs A (over argumentRegs v' junk)) :=
          fun j h => both (out_of arguments_plain h) (by rw [over_in h])
        refine match_unless fun _ => ?_
        exact enter f (ptr := true) (n := false) (mode := .outside h0) (R := fun j => has resultRegs j = true) (fun e => by cases e) none (fun j h => .inr (sees j h)) (fun e => by cases e)
          (fun e => by cases e) (fun _ => rfl) (fun j h => .inr ⟨results_passed j h, .inl (.inr (sees j (passed_arguments j (results_passed j h))))⟩)
          (fun _ _ _ e => by cases e; rfl) shown (.outside (fun _ h => h) sub never frames)
  | run stands owes frames =>
    rename_i k L X A loose n m cs as R E p O U S
    cases u with
    | stop => exact rfl
    | ret _ _ _ _ _ => exact rfl
    | call _ _ _ _ _ _ => exact rfl
    | throw _ _ _ _ _ _ => exact rfl
    | go i others =>
      obtain ⟨here, real, tame, loc, slot, kept, old⟩ := stands
      have fit := f.row k _ here real
      obtain ⟨frame, names, sets, ok⟩ := row_cases fit.ok
      have fr := framed frame
      have mine : ∀ j, has (Table.vague t k) j = true → blank t ((Table.row t) k).owner O U j = true := by
        intro j h
        obtain ⟨b, u, x⟩ := vague_bit h
        cases sound with
        | run _ _ holds _ _ => exact blank_or.mpr (.inl (by rw [undefined_of fit.own, b, u, (holds.held j b x).2]; rfl))
      have loc : Near t ((Table.row t) k).owner O U ((Table.row t) k).loc L A := fun j h => (loc j h).elim (fun x => .inl (mine j x)) id
      have slot : Near t ((Table.row t) k).owner O U ((Table.row t) k).slot X A := fun j h => (slot j h).elim (fun x => .inl (mine j x)) id
      have read : g.read = over ((Table.row t) k).load X L := by rw [told.read]; unfold finds; dsimp only; rw [here]
      -- the statement sees the instruction's inputs and computes the same
      have sees : w.pick ((Table.row t) k).names (over ((Table.row t) k).load X L) =
          w.pick ((Table.row t) k).names (lax (some g.read) (blank t ((Table.row t) k).owner O U) A) := by
        refine pick_eq fun j h => ?_
        have n := names j h
        rw [has_and, Bool.and_eq_true] at n
        rw [lax_some]
        by_cases u : blank t ((Table.row t) k).owner O U j = true
        · rw [ite_eq_left u, read]
        · rw [ite_eq_right u]; exact (loads loc slot j n.1).resolve_left u
      have same := faith k _ here (fun j h => by have := names j h; rw [has_and, Bool.and_eq_true] at this; exact this.2) sets
        (lax (some g.read) (blank t ((Table.row t) k).owner O U) A) m i
      dsimp only at same
      rw [← sees] at same
      have bytes := told.bytes k i others _ rfl rfl here
      have shown := told.shown
      dsimp only at bytes
      have done := fun Z z lo (holds : Anchored w ((Table.contract t) ((Table.row t) k).owner) ((Table.row t) k) A Z z S O U) (link : Linked t w S ((Table.row t) k).owner Z lo as) =>
        settled (v := some g.read) (m := m) (i := i) f placed here real holds
      unfold cStep at shown ⊢
      unfold armStep
      dsimp only [Option.map] at shown ⊢
      rw [here] at shown ⊢
      dsimp only at shown ⊢
      refine match_unless fun _ => match_unless fun knows => match_unless fun fits => match_unless fun calm => ?_
      have same := same (Classical.not_not.mp knows)
      -- what is back when sp is where it was at the entry
      have back : ((Table.row t) k).base = entrySp → has ((Table.row t) k).writes 31 = false →
          (∀ j, has bankRegs j = true → has ((Table.contract t) ((Table.row t) k).owner).keeps j = true → (Row.held ((Table.row t) k)).testBit j = true) →
          ∃ Z lo, Linked t w S ((Table.row t) k).owner Z lo as ∧ Paid t ((Table.row t) k).owner (over ((Table.row t) k).writes (fun j =>
            (found ((Table.row t) k) S (w.place k (w.pick ((Table.row t) k).reads (lax (some g.read) (blank t ((Table.row t) k).owner O U) A)) m i) j).getD
              ((w.arm k (w.pick ((Table.row t) k).reads (lax (some g.read) (blank t ((Table.row t) k).owner O U) A)) m i).regs j)) A) Z ∧
            over ((Table.row t) k).writes (fun j =>
            (found ((Table.row t) k) S (w.place k (w.pick ((Table.row t) k).reads (lax (some g.read) (blank t ((Table.row t) k).owner O U) A)) m i) j).getD
              ((w.arm k (w.pick ((Table.row t) k).reads (lax (some g.read) (blank t ((Table.row t) k).owner O U) A)) m i).regs j)) A 31 = Z 31 := by
        intro b free held
        cases sound with
        | @run _ _ Z _ _ _ _ _ _ z lo _ _ holds _ link =>
          exact ⟨Z, lo, link, done Z z lo holds link fits calm b free held⟩
      clear done fits calm
      generalize w.place k _ m i = at' at same back ⊢
      generalize w.c k (w.pick ((Table.row t) k).names (over ((Table.row t) k).load X L)) m i = outc at same shown bytes ⊢
      generalize w.arm k _ m i = outa at same back ⊢
      obtain ⟨u, m', taken, q⟩ := outc
      obtain ⟨y, m'', _, _⟩ := outa
      dsimp only at same shown bytes back ⊢
      obtain ⟨e1, e2, e4, same⟩ := same
      subst e1; subst e2
      have mem : written ((Table.row t) k) (some g) at' m'' = m' := by
        funext x
        unfold written
        dsimp only
        split
        · rw [bytes]
        · rename_i no; exact (e4 x no).symm
      rw [mem]
      clear e4 mem bytes
      have same : ∀ j, has ((Table.row t) k).sets j = true → has (Row.moving ((Table.row t) k)) j = false → u j = (found ((Table.row t) k) S at' j).getD (y j) := by
        intro j h n
        have still : ∀ o, ¬ Moves ((Table.row t) k) o j := fun o m => by
          unfold Row.moving at n
          rw [wide_bit (Nat.lt_trans (bank_lt m.1) (by decide)), (moved_bit m.1).mpr (m.2.elim (fun x => .inl x.2) (fun x => .inr x.2))] at n
          cases n
        unfold found
        rw [ite_eq_right (still 0), ite_eq_right (still 8)]
        exact same j h
      have done := left_by (O := O) (U := U) (q := fun j => (found ((Table.row t) k) S at' j).isSome) fit.own loc slot kept sets same
      generalize over ((Table.row t) k).store (over ((Table.row t) k).sets u (over ((Table.row t) k).load X L))
        (over ((Table.row t) k).spoil u X) = X' at done shown ⊢
      generalize over ((Table.row t) k).sets u (over ((Table.row t) k).load X L) = L' at done shown ⊢
      generalize over ((Table.row t) k).writes (fun j => (found ((Table.row t) k) S at' j).getD (y j)) A = A' at done back ⊢
      generalize (fun j => if has ((Table.row t) k).writes j = true then (found ((Table.row t) k) S at' j).isSome else O j) = O' at done ⊢
      have tame' : Tame (fun j => !has ((Table.row t) k).writes j && U j) := fun j h => by
        dsimp only at h; rw [Bool.and_eq_true] at h; exact tame j h.2
      generalize (fun j => !has ((Table.row t) k).writes j && U j) = U' at done tame' ⊢
      have old : ∀ j, has (Row.holds ((Table.row t) k)) j = true →
          Held ((Table.contract t) ((Table.row t) k).owner) E X' as j := by
        intro j h
        have o := h
        unfold Row.holds at o
        rw [has_diff, Bool.and_eq_true] at o
        obtain ⟨early, since⟩ := old j o.1
        exact ⟨early, fun s e f rest eq => by rw [done.holds j h]; exact since s e f rest eq⟩
      -- what the callee may read is right, or as little to it as to this function
      have pass : ∀ {j}, has (Row.passed ((Table.row t) k) ((Table.contract t) ((Table.row t) k).owner) ((Table.contract t) ((Table.row t) k).callee)) j = true →
          blank t ((Table.row t) k).callee O' U' j = true ∨ X' j = A' j := by
        intro j h
        unfold Row.passed at h
        rw [has_diff, Bool.and_eq_true, Bool.not_eq_true'] at h
        refine (done.slot j h.1).imp (fun x => ?_) id
        rw [blank_or] at x ⊢
        refine x.imp (fun x => ?_) id
        rw [undefined_of fit.own] at x
        simp only [Bool.and_eq_true] at x
        have l : j < 64 := Nat.lt_trans (bank_lt x.1.1) (by decide)
        rw [wide_bit l, Nat.testBit_and, x.1.2, Bool.true_and, nt_bit (first_lt _) l, first_bit, Bool.not_eq_false', Bool.and_eq_true] at h
        rw [undefined_of fit.callee, x.1.1, h.2.1, x.2]; rfl
      have right : ∀ {j}, has bankRegs j = false → has (Row.after ((Table.row t) k)) j = true → U' j = true ∨ L' j = A' j := fun b h => by
        have := done.loc _ h; rwa [blank_plain b] at this
      rcases ok with ⟨k0, ok⟩ | ⟨k1, ok⟩ | ⟨k2, ok⟩ | ⟨k3, ok⟩ | ⟨k5, _⟩ | k4
      · rw [ite_eq_left k0, ite_eq_left k0]
        unfold flowOk at ok
        rw [Bool.and_eq_true] at ok
        cases taken with
        | true => exact ⟨rfl, goes ((Table.row t) k) fit.next ok.1 real tame' done.loc done.slot done.kept old owes frames⟩
        | false => exact ⟨rfl, goes ((Table.row t) k) fit.other ok.2 real tame' done.loc done.slot done.kept old owes frames⟩
      · have n0 : ¬ ((Table.row t) k).kind = 0 := by omega
        rw [ite_eq_right n0, ite_eq_left k1] at shown
        rw [ite_eq_right n0, ite_eq_right n0, ite_eq_left k1, ite_eq_left k1]
        unfold callOk at ok
        simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨⟨⟨⟨handler, inn⟩, args⟩, res⟩, free⟩, next⟩ := ok
        have inn := within_iff.mp inn
        have args := within_iff.mp args
        have res := within_iff.mp res
        have fresh : Under ((Table.row t) k).unset volatileRegs := fun j h => by
          have := apart_of free h
          simp only [has_or, Bool.or_eq_false_iff] at this
          exact volatile_not (m := savedRegs ||| frameRegs) (fun _ h => h) (by rw [has_or, this.1.1, this.1.2]; rfl) (has_lt h)
        have ow := owed_row here fit.callee
        have handler : ((Table.row t) k).other = nowhere ∨ Pad t k ((Table.row t) k).other O' U' L' A' := by
          refine (handler_of handler).imp id fun ⟨a, b, c⟩ => ⟨fun j h => (a j h).imp id fun this => ?_, fun j h x => (a j h).imp id fun this => ?_, b, c⟩
          · rw [has_and, Bool.and_eq_true] at this
            rw [c]; exact done.loc j this.1
          · rw [has_and, has_or, has_not, x, Bool.not_true, Bool.and_false, Bool.or_false, Bool.and_eq_true] at this
            rw [ow]; exact this.2
        have direct : ∀ j, has ((Table.row t) k).toLocal j = true ∨ has ((Table.row t) k).toSlot j = true →
            has ((Table.contract t) ((Table.row t) k).callee).ret j = true ∧ has ((Table.contract t) ((Table.row t) k).callee).ret j = true ∧ has frameRegs j = false := by
          intro j h
          have h := res j (by rw [has_or, Bool.or_eq_true]; exact h)
          exact ⟨h, h, out_of (plain f fit.callee).1 (by rw [has_or, h, Bool.or_true])⟩
        -- the caller goes on with what the contract leaves valid
        have stack : Frames t (((Table.contract t) ((Table.row t) k).callee).never == 1)
            (fun j => has ((Table.contract t) ((Table.row t) k).callee).out j = true ∧ ((U' j = true ∨ X' j = A' j) ∨ has (loses ((Table.contract t) ((Table.row t) k).callee)) j = true))
            ((Table.contract t) ((Table.row t) k).callee).ret (⟨.row k, L', false, fun _ => false, fun _ => false⟩ :: cs) (⟨.row k, A', loose, O', U'⟩ :: as) := by
          refine .row (E := E) here real tame' (fun j h => h.1) ?_ direct handler owes frames
          intro never
          rw [Bool.or_eq_true] at next
          rcases next with e | next
          · rw [never] at e; cases e
          obtain ⟨owner, nl, ns, nk, no⟩ := follows_next next
          have both : ∀ (m : Mask) (j : Nat), has ((m ||| loses ((Table.contract t) ((Table.row t) k).callee)) &&& ((Table.contract t) ((Table.row t) k).callee).out |||
              ((Table.row t) k).toSlot) j = true → has frameRegs j = false ∧
              ((has m j = true → (U' j = true ∨ X' j = A' j) ∨ has (loses ((Table.contract t) ((Table.row t) k).callee)) j = true) → has ((Table.row t) k).toSlot j = true ∨
                has ((Table.contract t) ((Table.row t) k).callee).out j = true ∧ ((U' j = true ∨ X' j = A' j) ∨ has (loses ((Table.contract t) ((Table.row t) k).callee)) j = true)) := by
            intro m j h
            simp only [has_or, has_and, Bool.or_eq_true, Bool.and_eq_true] at h
            rcases h with ⟨a, b⟩ | a
            · exact ⟨out_of (plain f fit.callee).1 (by rw [has_or, b, Bool.true_or]), fun old => .inr ⟨b, a.elim old .inr⟩⟩
            · exact ⟨(direct j (.inr a)).2.2, fun _ => .inl a⟩
          have vague : ∀ {j}, has (Row.vague ((Table.row t) ((Table.row t) k).next) ((Table.contract t) ((Table.row t) k).owner)) j = true →
              has (Table.vague t ((Table.row t) k).next) j = true := fun h => by unfold Table.vague; rw [owner]; exact h
          refine ⟨fit.next, owner, fresh, fun j h => ?_, fun j h => ?_,
            fun j h => ⟨(both _ j (nk j h)).1, fun e => (both _ j (nk j h)).2 (fun x => .inl (done.kept j x e))⟩, no⟩
          · have h := nl j h
            rw [has_or, has_or, has_or, has_and, has_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
            rcases h with ((⟨a, b⟩ | a) | u) | v
            · exact .inr (.inr (.inr ⟨by rw [ow]; exact b, done.loc j a⟩))
            · exact .inr (.inr (.inl a))
            · exact .inr (.inl u)
            · exact .inl (vague v)
          · have h := ns j h
            rw [has_or, has_or, Bool.or_eq_true, Bool.or_eq_true] at h
            rcases h with (h | h) | h
            · refine .inr (.inr ?_)
              by_cases u : undefined t ((Table.row t) k).owner O' j = true ∧ has (owed t (.row k)) j = true
              · exact .inl u
              · refine .inr ⟨(both _ j h).1, (both _ j h).2 fun m => ?_⟩
                rcases done.slot j m with x | x
                · rcases blank_or.mp x with x | x
                  · have b : has bankRegs j = true := by
                      cases b : has bankRegs j with
                      | true => rfl
                      | false => rw [undefined_plain b] at x; cases x
                    refine .inr ?_
                    unfold loses
                    rw [has_diff, b, Bool.true_and, Bool.not_eq_true']
                    exact Bool.eq_false_iff.mpr fun e => u ⟨x, by rw [ow]; exact e⟩
                  · exact .inl (.inl x)
                · exact .inl (.inr x)
            · exact .inr (.inl h)
            · exact .inl (vague h)
        by_cases ptr : ((Table.row t) k).callee = nowhere
        · rw [ite_eq_left ptr] at shown
          rw [ite_eq_left ptr, ite_eq_left ptr]
          cases e : w.resolve q with
          | none => exact breach_ok
          | some h =>
            rw [e] at shown
            obtain ⟨_, _, nev, pin, pout, _, pret, _⟩ := f.pointer
            have none := loses_pointer f
            rw [show ((Table.row t) k).callee = 0 from ptr] at inn stack pass
            rw [pin] at inn
            rw [nev, pout, pret] at stack
            exact enter f (n := false) (fun e => by cases e) tame'
              (fun j h => ((pass (inn j (by rw [has_or, Bool.or_eq_true]; exact .inl h))).imp (fun x => by
                rw [blank_plain (out_of arguments_plain h)] at x ⊢; exact x) id))
              (fun e => by cases e) (fun e => by cases e) (fun _ => rfl) (fun j h => .inr ⟨h.1, .inl (h.2.resolve_right (none j))⟩)
              (fun _ _ _ e => by cases e; rfl) shown stack
        · rw [ite_eq_right ptr] at shown
          rw [ite_eq_right ptr, ite_eq_right ptr]
          refine enter f (fun _ => fit.callee) tame' (fun j h => pass (inn j (by rw [has_or, Bool.or_eq_true]; exact .inl h)))
            ?_ (fun e => ⟨rfl, beq_iff_eq.mp e⟩) (fun e => by cases e) (fun j h => .inr ⟨h.1, h.2.imp id fun g => ⟨rfl, g⟩⟩) (fun _ _ _ e => by cases e; rfl) shown stack
          intro _ j h
          have b : has bankRegs j = false := out_of (plain f fit.callee).2 (by rw [has_or, h, Bool.true_or])
          cases d : has ((Table.row t) k).direct j with
          | true =>
            rw [over_in d]
            exact right b (args j (by rw [has_and, h, d]; rfl))
          | false =>
            rw [over_out d]
            have := pass (inn j (by rw [has_or, has_and, has_not, h, d, decide_eq_true (has_lt h)]; simp))
            rwa [blank_plain b] at this
      · have n0 : ¬ ((Table.row t) k).kind = 0 := by omega
        have n1 : ¬ ((Table.row t) k).kind = 1 := by omega
        rw [ite_eq_right n0, ite_eq_right n1, ite_eq_left k2] at shown
        rw [ite_eq_right n0, ite_eq_right n0, ite_eq_right n1, ite_eq_right n1, ite_eq_left k2, ite_eq_left k2]
        unfold retOk at ok
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨never, out⟩, ret⟩ := ok
        have n0 : n = false := by
          cases n with
          | false => rfl
          | true => have := owes.never rfl; omega
        subst n0
        obtain ⟨held, b, free⟩ := fr.back k2
        obtain ⟨Z, lo, link, paid, level⟩ := back b free held
        have void : ∀ {j}, U' j = true → (if loose = true then unsets (~~~resultRegs) U' else U') j = true := by
          intro j h
          cases loose with
          | false => rw [ite_eq_right Bool.false_ne_true]; exact h
          | true => rw [ite_eq_left rfl]; exact unsets_old tame' h
        refine match_unless fun _ => ?_
        refine returns (s := (⟨_, A', loose, m', as, O', U', _⟩ : Arm V B)) f frames (by dsimp only; split <;> first | exact tame_unsets | exact tame') rfl ?_ ?_ ?_ shown
        · intro f' rest' eq x29
          dsimp only at eq
          subst eq
          exact link.paid (by omega) paid (fun x => x29 (by rw [has_or, x]; rfl))
        · intro f' rest' eq x29 j h
          dsimp only at eq
          rcases owes.slots j h with ⟨l, z⟩ | ⟨o, e⟩
          · refine .inl ?_
            subst l
            dsimp only
            rw [ite_eq_left rfl]
            exact unsets_new (unset_volatile j z) (within_iff.mp (show within unsetRegs (~~~resultRegs) = true by decide) j z)
          · have := within_iff.mp out j o
            rw [has_or, has_diff, has_or, has_diff, has_and, has_and, has_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
              Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
            rcases this with ⟨this, own⟩ | ⟨this, own⟩
            case inr =>
              refine (done.slot j this).imp (fun u => ?_) id
              exact void ((blank_or.mp u).resolve_left fun u => undef_kept f fit.own (inner_kind fit.ok) u own)
            have e := e.resolve_right (by rw [Bool.not_eq_true'] at own; rw [own]; exact Bool.false_ne_true)
            rcases this with this | ⟨⟨⟨this, a⟩, b'⟩, z⟩
            · exact (done.kept j this e).imp void id
            · obtain ⟨early, since⟩ := old j this
              have s : has (((Table.contract t) ((Table.row t) k).owner).keeps &&& savedRegs &&& ~~~bankRegs) j = true := by
                rw [has_diff, has_and, a, b', z]; rfl
              refine .inr ?_
              rw [since s e f' rest' eq]
              have v : has (vow t ((Table.row t) k).owner) j = true := by unfold vow; rw [fit.own]; dsimp only; rw [ite_eq_left early]; exact s
              rcases carried_two (show has carriedRegs j = true by unfold carriedRegs; rw [has_diff, b', z]; rfl) with c | c
              · subst c; exact (x29 (by rw [has_or, v, Bool.or_true])).symm
              · subst c; subst eq; rw [level]; exact link.head.symm
        · intro j h
          have r := within_iff.mp ret j (owes.result j h)
          rw [has_and, Bool.and_eq_true] at r
          exact (right (out_of (within_iff.mp (show within resultRegs (~~~bankRegs) = true by decide)) r.2) r.1).imp void id
      · have n0 : ¬ ((Table.row t) k).kind = 0 := by omega
        have n1 : ¬ ((Table.row t) k).kind = 1 := by omega
        have n2 : ¬ ((Table.row t) k).kind = 2 := by omega
        rw [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_left k3] at shown
        rw [ite_eq_right n0, ite_eq_right n0, ite_eq_right n1, ite_eq_right n1, ite_eq_right n2, ite_eq_right n2, ite_eq_left k3, ite_eq_left k3]
        unfold tailOk at ok
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨⟨⟨inn, noargs⟩, noret⟩, out⟩, never⟩ := ok
        have inn := within_iff.mp inn
        have out := within_iff.mp out
        have pz : p = 0#128 := by
          apply BitVec.eq_of_getLsbD_eq
          intro j _
          rw [← has_eq, ← has_eq, has_zero]
          cases e : has p j with
          | false => rfl
          | true => have := owes.result j e; rw [noret, has_zero] at this; cases this
        -- the callee leaves what this function's caller relies on
        have kept : ∀ j, R j → loose = true ∧ has unsetRegs j = true ∨
            has ((Table.contract t) ((Table.row t) k).callee).out j = true ∧ ((U' j = true ∨ X' j = A' j) ∨ has (loses ((Table.contract t) ((Table.row t) k).callee)) j = true) := by
          intro j h
          rcases owes.slots j h with x | ⟨o, e⟩
          · exact .inl x
          · have := out j o
            rw [has_and, has_or, has_diff, has_and, has_or, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
            refine .inr ⟨this.2, ?_⟩
            rcases this.1 with ⟨x, own⟩ | ⟨x, own⟩
            · exact .inl (done.kept j x (e.resolve_right (by rw [own]; exact Bool.false_ne_true)))
            · exact x.imp (fun x => (done.slot j x).imp (fun u => (blank_or.mp u).resolve_left fun u => undef_kept f fit.own (inner_kind fit.ok) u own) id) id
        by_cases ptr : ((Table.row t) k).callee = nowhere
        · rw [ite_eq_left ptr] at shown
          rw [ite_eq_left ptr, ite_eq_left ptr]
          obtain ⟨_, _, _, pin, pout, _, _, _⟩ := f.pointer
          rw [show ((Table.row t) k).callee = 0 from ptr] at inn kept pass
          rw [pin] at inn
          rw [pout] at kept
          have same : ∀ j, has argumentRegs j = true → U' j = true ∨ X' j = A' j := fun j h => by
            have := pass (inn j h); rwa [blank_plain (out_of arguments_plain h)] at this
          cases e : w.resolve q with
          | none =>
            dsimp only
            split
            · exact ⟨rfl, .unwind (carry_eq ⟨tame', fun j h => same j (within_iff.mp (show within shownRegs argumentRegs = true by decide) j h), fun _ e => by cases e⟩) frames⟩
            · exact breach_ok
          | some h =>
            rw [e] at shown
            dsimp only at shown ⊢
            refine match_unless fun loud => match_unless fun lands' => ?_
            have n0 : n = false := by
              cases n with
              | false => rfl
              | true => exact absurd (by rw [silent_of fit.own, owes.never rfl]; rfl) loud
            subst n0 pz
            obtain ⟨below, _, tail⟩ := (fr.tail k3).resolve_left (fun e => lands' (by unfold lands; rw [fit.own]; dsimp only; rw [e.2]; rfl))
            obtain ⟨⟨_, held⟩, b⟩ := tail.resolve_right (fun e => by have := e.1; rw [show ((Table.row t) k).callee = 0 from ptr, f.pointer.2.2.2.2.2.2.2.2.1] at this; cases this)
            obtain ⟨Z, lo, link, _, level⟩ := back b (below_free below b) held
            exact enter f (fun e => by cases e) tame' (fun j h => (same j h).imp (fun x => blank_or.mpr (.inr x)) id) (fun e => by cases e) (fun e => by cases e) (fun _ => rfl)
              (fun j h => (kept j h).imp (fun x => ⟨rfl, x.2⟩) fun x => ⟨x.1, .inl (x.2.resolve_right (loses_pointer f j))⟩)
              (fun _ f' rest' e => by subst e; rw [level]; exact link.head) shown frames
        · rw [ite_eq_right ptr] at shown
          rw [ite_eq_right ptr, ite_eq_right ptr]
          refine enter f (fun _ => fit.callee) tame' (fun j h => pass (inn j h)) ?_ ?_ (fun e => by cases e)
            (fun j h => (kept j h).imp id fun x => ⟨x.1, x.2.imp id fun g => ⟨rfl, g⟩⟩) ?_ shown (frames_ret frames pz)
          · intro _ j h; rw [noargs, has_zero] at h; cases h
          · intro e
            have own1 := owes.never e
            simp only [Bool.or_eq_true, beq_iff_eq] at never
            rcases never with (x | x) | x
            · omega
            · exact ⟨rfl, x⟩
            · exact absurd x ptr
          · intro part f' rest' e
            obtain ⟨below, _, tail⟩ := (fr.tail k3).resolve_left (fun e => ptr e.1)
            obtain ⟨⟨_, held⟩, b⟩ := tail.resolve_right (fun e => by have := e.1; omega)
            obtain ⟨Z, lo, link, _, level⟩ := back b (below_free below b) held
            subst e; rw [level]; exact link.head
      all_goals
        have n0 : ¬ ((Table.row t) k).kind = 0 := by omega
        have n1 : ¬ ((Table.row t) k).kind = 1 := by omega
        have n2 : ¬ ((Table.row t) k).kind = 2 := by omega
        have n3 : ¬ ((Table.row t) k).kind = 3 := by omega
        rw [ite_eq_right n0, ite_eq_right n0, ite_eq_right n1, ite_eq_right n1, ite_eq_right n2, ite_eq_right n2, ite_eq_right n3, ite_eq_right n3]
        exact breach_ok

-- The junk that makes the original program the emitted one: what that has in the same places.
open Classical in
noncomputable def mirror (t : Table) (w : World V B I) (c : Emitted V B) (u : Input V B I W) : Junk V B where
  read := finds t c
  shown := match cStep t w c u with
    | .next c' _ => c'.slots
    | _ => c.slots
  bytes := match c.mode, u with
    | .run k, .go i _ => match t.rows[k]? with
      | some r => (w.c k (w.pick r.names (over r.load c.slots c.locals)) c.mem i).mem
      | none => c.mem
    | _, _ => c.mem

theorem mirror_told {c : Emitted V B} {u : Input V B I W} : Told t w c u (cStep t w c u) (mirror t w c u) := by
  refine ⟨rfl, fun c' e h => ?_, fun k i others r mode input row => ?_⟩
  · unfold mirror; dsimp only; rw [h]
  · unfold mirror; dsimp only; rw [mode, input]; dsimp only; rw [row]

-- The original program with the emitted one's junk goes with it step by step, unless a breach ends it.
theorem along (f : Facts t) (faith : Faithful t w) (placed : Placed t w) (env : List (Event V B W) → Input V B I W) {c : Emitted V B} {a : Arm V B}
    (rel : Rel t c a) (sound : Sound t w a) : ∃ junk : Nat → Option (Junk V B), ∀ n,
      (∃ h c' a', emitted t w env c n = (h, .at c') ∧ original t w env a n junk = (h, .at a') ∧ Rel t c' a' ∧ Sound t w a') ∨
      (∃ h e, emitted t w env c n = (h, .ended e) ∧ original t w env a n junk = (h, .ended e) ∧ e ≠ .bad) ∨
      ∃ b, (original t w env a n junk).2 = .ended (.breach b) := by
  refine ⟨fun n => match emitted t w env c n with
    | (h, .at c') => some (mirror t w c' (env h))
    | _ => none, fun n => ?_⟩
  induction n with
  | zero => exact .inl ⟨[], c, a, rfl, rfl, rel, sound⟩
  | succ n ih =>
    unfold emitted original at ih ⊢
    unfold run
    rcases ih with ⟨h, c', a', ec, ea, rel, sound⟩ | ⟨h, e, ec, ea, no⟩ | ⟨b, ea⟩
    · rw [ec, ea]
      dsimp only
      have m := step f faith rel placed sound (env h) _ mirror_told
      have s := frames_step f placed sound (env h, some (mirror t w c' (env h)))
      generalize armStep t w a' (env h, some (mirror t w c' (env h))) = x at m s ⊢
      generalize cStep t w c' (env h) = y at m ⊢
      cases x with
      | breach b => exact .inr (.inr ⟨b, rfl⟩)
      | next a' e' => cases y with
        | next c' e => obtain ⟨rfl, r⟩ := m; exact .inl ⟨_, c', a', rfl, rfl, r, s⟩
        | _ => exact m.elim
      | halt h' => cases y with
        | halt h => cases (show h = h' from m); exact .inr (.inl ⟨_, _, rfl, rfl, fun e => by cases e⟩)
        | _ => exact m.elim
      | bad => cases y <;> exact m.elim
    · rw [ec, ea]; exact .inr (.inl ⟨h, e, rfl, rfl, no⟩)
    · refine .inr (.inr ⟨b, ?_⟩)
      split
      · rename_i h s e; rw [e] at ea; cases ea
      · exact ea

def spotOf : Mode V → Spot
  | .run k => .row k
  | .outside g => .outside g
  | .unwind a _ => .unwind a
  | .seek a _ h => .seek a h

def Spotted {S : Type} (m : S → Mode V) : Out S V B W → Prop
  | .next s e => e.sight.spot = spotOf (m s)
  | _ => True

theorem spotted_unless {S : Type} {m : S → Mode V} {c : Prop} {_ : Decidable c} {o o' : Out S V B W} (h : Spotted m o) (h' : Spotted m o') :
    Spotted m (if c then o else o') := by split <;> assumption

theorem enter_spot {g : Nat} {ptr loose known : Bool} {left : Option (Nat → V)} {says : Option W} {s : Arm V B} :
    Spotted Arm.mode (armEnter t w g ptr loose known left says s) := by
  unfold armEnter
  split
  · exact spotted_unless trivial trivial
  · exact spotted_unless trivial (spotted_unless (spotted_unless trivial rfl) (spotted_unless trivial (spotted_unless trivial rfl)))

theorem return_spot {m : Mask} {left : Option (Nat → V)} {says : Option W} {s : Arm V B} {regs : Nat → V} :
    Spotted Arm.mode (armReturn t w m left says s regs) := by
  unfold armReturn
  split
  · trivial
  · refine spotted_unless trivial ?_
    dsimp only
    split
    · exact rfl
    · split <;> first | trivial | exact rfl

theorem arm_spot {a : Arm V B} {u : Input V B I W × Option (Junk V B)} : Spotted Arm.mode (armStep t w a u) := by
  unfold armStep
  dsimp only
  split
  · split
    · split
      · trivial
      · refine spotted_unless trivial (spotted_unless trivial (spotted_unless trivial (spotted_unless trivial (spotted_unless rfl (spotted_unless (spotted_unless ?_ enter_spot)
          (spotted_unless (spotted_unless trivial return_spot) (spotted_unless (spotted_unless ?_ enter_spot) trivial)))))))
        · split <;> first | trivial | exact enter_spot
        · split
          · exact spotted_unless rfl trivial
          · exact spotted_unless trivial (spotted_unless trivial enter_spot)
    · trivial
  · split
    · trivial
    · trivial
    · exact spotted_unless trivial (spotted_unless trivial return_spot)
    · refine spotted_unless trivial ?_
      split
      · trivial
      · exact spotted_unless trivial enter_spot
    · exact spotted_unless trivial (spotted_unless trivial rfl)
  · split
    · trivial
    · split
      · exact spotted_unless trivial rfl
      · split <;> first | trivial | exact rfl
  · split
    · trivial
    · refine spotted_unless rfl ?_
      split
      · trivial
      · exact spotted_unless (spotted_unless (spotted_unless trivial (spotted_unless trivial rfl)) rfl) trivial

-- The last event of a run shows where the program is.
theorem run_spot {S U : Type} {m : S → Mode V} {step : S → Input V B I W × U → Out S V B W} (each : ∀ s u, Spotted m (step s u))
    {env : List (Event V B W) → Input V B I W} {x : Nat → U} {s : S} : ∀ {n h s'}, run step env x s n = (h, .at s') →
      h = [] ∧ s' = s ∨ ∃ h' e, h = h' ++ [e] ∧ e.sight.spot = spotOf (m s')
  | 0, _, _, e => by cases e; exact .inl ⟨rfl, rfl⟩
  | n + 1, h, s', e => by
    unfold run at e
    split at e
    · rename_i h1 s1 _
      have := each s1 (env h1, x n)
      split at e
      · rename_i s2 e2 eq
        rw [eq] at this
        cases e; exact .inr ⟨_, _, rfl, this⟩
      all_goals cases e
    · rename_i r no
      exact absurd e (no h s')

-- What the statement at hand reads is the original's, or nobody has set it.
theorem reads_near (f : Facts t) {c : Emitted V B} {a : Arm V B} (rel : Rel t c a) (sound : Sound t w a) {k : Nat} {r : Row}
    (mode : c.mode = .run k) (row : t.rows[k]? = some r) : a.mode = .run k ∧ ∀ j, has r.names j = true →
      finds t c j = a.regs j ∨ blank t r.owner a.own a.void j = true := by
  cases rel with
  | @run k' L X A _ _ _ _ _ _ _ _ O U _ stands owes _ =>
    cases mode
    refine ⟨rfl, fun j hj => ?_⟩
    have e := row_of row
    subst e
    have ok := row_cases (f.row _ _ row stands.real).ok
    have := ok.2.1 j hj
    rw [has_and, Bool.and_eq_true] at this
    cases sound with
    | run _ _ holds _ _ =>
      have near : ∀ {m : Mask} {x y : Nat → V}, Said t k O U m x y → Near t ((Table.row t) k).owner O U m x y := fun h j m => (h j m).elim (fun x => by
        obtain ⟨b, u, x⟩ := vague_bit x
        exact .inl (blank_or.mpr (.inl (by rw [undefined_of (f.row _ _ row stands.real).own, b, u, (holds.held j b x).2]; rfl)))) id
      have := loads (near stands.loc) (near stands.slot) j this.1
      refine this.symm.imp (fun x => ?_) id
      unfold finds; dsimp only; rw [row]; exact x
  | outside _ _ _ _ => cases mode
  | unwind _ _ => cases mode
  | seek _ _ _ => cases mode

theorem sound (h : accept t = true) : Refines t := by
  intro V B I W w faith placed env g regs locals slots loose m same a arm c
  have f := facts h
  obtain ⟨junk, go⟩ := along f faith placed env (.outside (n := false) (R := fun _ => False) same (fun _ h => h.elim) (fun e => by cases e) .nil :
    Rel t (⟨.outside g, locals, slots, m, []⟩ : Emitted V B) a) (.outside (Z := regs) (s := 0) (fun _ _ _ => rfl) (.inl rfl) .nil)
  -- the original with that junk has the emitted program's events
  have both : ∀ n, Spared t w env a n → (∃ h c' a', c n = (h, .at c') ∧ arm n junk = (h, .at a') ∧ Rel t c' a' ∧ Sound t w a') ∨
      ∃ h e, c n = (h, .ended e) ∧ arm n junk = (h, .ended e) ∧ e ≠ .bad := fun n spared => by
    rcases go n with x | x | ⟨b, ea⟩
    · exact .inl x
    · exact .inr x
    · have ea : (arm n junk).2 = _ := ea
      exact absurd (show (decides (arm n junk)).2 = some (.breach b) by unfold decides; rw [ea]) (spared junk b)
  have alike : ∀ n, Spared t w env a n → (c n).1 = (arm n junk).1 ∧ decides (c n) = decides (arm n junk) ∧ (decides (c n)).2 ≠ some .bad := fun n spared => by
    rcases both n spared with ⟨h, c', a', ec, ea, _, _⟩ | ⟨h, e, ec, ea, no⟩
    · rw [ec, ea]; exact ⟨rfl, rfl, fun e => by cases e⟩
    · rw [ec, ea]; exact ⟨rfl, rfl, fun e' => no (by cases e'; rfl)⟩
  refine ⟨⟨junk, fun n spared => ⟨(alike n spared).1, (alike n spared).2.1, (alike n spared).2.2, fun c' k r at' mode row => ?_⟩⟩, fun n spared calm => ?_⟩
  · rcases both n spared with ⟨h, c1, a1, ec, ea, rel, sound⟩ | ⟨h, e, ec, ea, no⟩
    · rw [ec] at at'; cases at'
      exact ⟨a1, by rw [ea], reads_near f rel sound mode row⟩
    · rw [ec] at at'; cases at'
  have steady : decides (arm n junk) = decides (arm n untouched) := calm junk
  have same := alike n spared
  refine ⟨same.2.1.trans steady, fun i e e' he he' => ⟨fun x => ?_, fun j => ?_⟩, fun c' k r at' mode row => ?_⟩
  · by_cases eq : e.mem x = e'.mem x
    · exact .inl eq
    · exact .inr ⟨junk, e, by rw [← same.1]; exact he, eq⟩
  · by_cases eq : e.seen j = e'.seen j
    · exact .inl eq
    · exact .inr ⟨junk, e, by rw [← same.1]; exact he, eq⟩
  · rcases both n spared with ⟨h, c1, a1, ec, ea, rel, sound⟩ | ⟨h, e, ec, ea, no⟩
    · rw [ec] at at'
      cases at'
      obtain ⟨mode1, near⟩ := reads_near f rel sound mode row
      -- the original as it is is at the same place
      have ended : (decides (arm n untouched)).2 = none := by rw [← steady, ea]; rfl
      have sights : (arm n untouched).1.map Event.sight = h.map Event.sight := by
        have := congrArg Prod.fst steady; rw [ea] at this; exact this.symm
      cases real : arm n untouched with
      | mk h' now =>
        rw [real] at ended sights
        cases now with
        | ended e => cases ended
        | «at» a' =>
          have one := run_spot (m := Arm.mode) (fun _ _ => arm_spot) (show run (armStep t w) env junk a n = (h, .at a1) from ea)
          have two := run_spot (m := Arm.mode) (fun _ _ => arm_spot) (show run (armStep t w) env untouched a n = (h', .at a') from real)
          have mode' : a'.mode = .run k := by
            rcases one with ⟨rfl, rfl⟩ | ⟨h1, e1, rfl, s1⟩
            · cases mode1
            · rcases two with ⟨rfl, _⟩ | ⟨h2, e2, rfl, s2⟩
              · rw [List.map_append] at sights; exact absurd sights.symm (by simp)
              · rw [List.map_append, List.map_append] at sights
                have last := (List.append_inj' sights rfl).2
                have last : e2.sight = e1.sight := (List.cons.inj last).1
                rw [last, s1, mode1] at s2
                cases q : a'.mode with
                | run k' => rw [q] at s2; cases s2; rfl
                | outside _ => rw [q] at s2; cases s2
                | unwind _ _ => rw [q] at s2; cases s2
                | seek _ _ _ => rw [q] at s2; cases s2
          refine ⟨a', rfl, mode', fun j hj => ?_⟩
          by_cases eq : a1.regs j = a'.regs j
          · exact (near j hj).imp (fun x => x.trans eq) fun x => ⟨junk, a1, by rw [ea], .inl x⟩
          · exact .inr ⟨junk, a1, by rw [ea], .inr eq⟩
    · rw [ec] at at'; cases at'

end Simulation
end Proof
