prelude
import Trusted.MirSemantics
import Init.Data.BitVec.Basic
import Init.Data.List.Basic
import Init.Classical

namespace Spec

-- One step of a function of the emitted module. Slots number its locals, then its operand stack.
structure Row where
  kind : Nat
  -- the row after it, and where a taken branch or an exception goes (0: nowhere)
  next : Nat
  other : Nat
  -- its first operand: it drops the stack from here on
  base : Nat
  -- the slot a move copies, the slot of the result, and the last operand
  src : Nat
  out : Nat
  last : Nat
  -- if the first claim holds of an operand, the second holds of the result
  source : Nat
  says : Nat
  -- the format of an open result
  into : Nat

-- The rows of each function, numbered from 1.
abbrev Module := List (List Row)
abbrev At := Nat × Nat
def Module.row (t : Module) (p : At) : Option Row := if p.2 = 0 then none else (t[p.1]?).bind (·[p.2]?)

-- Kinds. Exact is everything not named below: loads, stores, atomics, integer work, calls, returns, throws, traps.
def exact := 0
def move := 1
def branch := 2
def arith := 3   -- arithmetic, rounding, demote, promote: the bits of a NaN it makes are the engine's choice
def keep := 4    -- abs, neg, lanes taken, put and moved
def test := 5    -- comparisons, conversions to integers, and, or, any_true
def eqz := 6    -- eqz

-- Claims about a value, and the formats a value has if it may differ in the bits of a NaN: lanes of 32 or 64 bits.
def nothing := 0
def zero := 1
def nonzero := 2
def nan32 := 3
def nan64 := 4

-- What an exact row does: it goes on, to its other row if taken, leaving results; or it enters a function (a call, an
-- import or the host that calls back) and waits; or it leaves the function for the one that waits, whose row then runs
-- again. Memory stands for all that is outside the slots: tables, globals, results and exceptions on their way.
inductive Act (V M : Type) where
  | go (taken : Bool) (results : Nat → V) (m : M)
  | enter (p : At) (args : Nat → V) (m : M)
  | back (m : M)

-- What instructions compute, as far as the specification fixes it. Operands are numbered from a row's base.
structure World (V M I : Type) where
  zero : V
  truth : V → Bool
  nan : Nat → V → Prop
  -- equal up to the bits of NaNs of a format
  alike : Nat → V → V → Prop
  -- an arbitrary function of operands, memory and an input: the clock, other threads, what imports return
  run : At → (Nat → V) → M → I → Act V M
  -- the results the specification allows arithmetic, and the one of keep, test and eqz
  allowed : At → (Nat → V) → V → Prop
  value : At → (Nat → V) → V

variable {V M I : Type}

def World.claim (w : World V M I) (c : Nat) (x : V) : Prop :=
  if c = nothing then True else if c = Spec.zero then w.truth x = false else if c = nonzero then w.truth x = true else w.nan c x

def World.result (w : World V M I) (p : At) (r : Row) (a : Nat → V) (x : V) : Prop :=
  if r.kind = arith then w.allowed p a x else x = w.value p a

-- What the WebAssembly specification says about these instructions (exec/numerics, "NaN propagation").
structure Conforms (t : Module) (w : World V M I) : Prop where
  refl : ∀ f x, w.alike f x x
  differ : ∀ f x y, w.alike f x y → x ≠ y → nonzero < f ∧ w.nan f x ∧ w.nan f y
  number : ∀ p r, t.row p = some r → r.kind = arith → ∀ a b, (∀ j, w.alike r.source (a j) (b j)) →
    ∀ x y, w.allowed p a x → w.allowed p b y → w.alike r.into x y
  kept : ∀ p r, t.row p = some r → r.kind = keep → ∀ a b, (∀ j, w.alike r.source (a j) (b j)) →
    w.alike r.source (w.value p a) (w.value p b)
  tested : ∀ p r, t.row p = some r → r.kind = test ∨ r.kind = eqz → ∀ a b, (∀ j, w.alike r.source (a j) (b j)) →
    w.value p a = w.value p b
  tells : ∀ p r, t.row p = some r → arith ≤ r.kind → r.kind ≠ eqz → ∀ a j, r.base + j ≤ r.last →
    w.claim r.source (a j) → ∀ x, w.result p r a x → w.claim r.says x
  flips : ∀ p r, t.row p = some r → r.kind = eqz → ∀ a j, r.base + j ≤ r.last →
    w.truth (w.value p a) = !w.truth (a j)

-- An engine picks a result wherever it has a choice. The pick may depend on everything that happened before.
abbrev Engine (V : Type) := Nat → At → (Nat → V) → V
def Legal (t : Module) (w : World V M I) (e : Engine V) : Prop :=
  ∀ n p r, t.row p = some r → r.kind = arith → ∀ a, w.allowed p a (e n p a)

structure State (V M : Type) where
  row : At
  slots : Nat → V
  mem : M
  waiting : List (At × (Nat → V))

-- What can be observed: which row ran, the operands of an exact one, and memory.
structure Event (V M : Type) where
  row : At
  operands : Option (Nat → V)
  mem : M

-- The slots after a row: those below its base are as before, but for its result.
def lay (r : Row) (old new : Nat → V) : Nat → V := fun j => if j < r.base ∧ j ≠ r.out then old j else new j

-- One step; none where the run ends.
def step (t : Module) (w : World V M I) (e : Engine V) (n : Nat) (s : State V M) (i : I) : Option (State V M × Event V M) :=
  match t.row s.row with
  | none => none
  | some r =>
    let a := fun j => s.slots (r.base + j)
    let on := fun k new => some (⟨(s.row.1, k), lay r s.slots new, s.mem, s.waiting⟩, ⟨s.row, none, s.mem⟩)
    let put := fun x => on r.next (fun j => if j = r.out then x else w.zero)
    if r.kind = exact then match w.run s.row a s.mem i with
      | .go taken new m => some (⟨(s.row.1, if taken then r.other else r.next), lay r s.slots new, m, s.waiting⟩, ⟨s.row, some a, m⟩)
      | .enter p args m => some (⟨p, args, m, (s.row, s.slots) :: s.waiting⟩, ⟨s.row, some a, m⟩)
      | .back m => match s.waiting with
        | [] => none
        | (p, slots) :: rest => some (⟨p, slots, m, rest⟩, ⟨s.row, some a, m⟩)
    else if r.kind = move then put (s.slots r.src)
    else if r.kind = branch then on (if w.truth (a 0) then r.other else r.next) (fun _ => w.zero)
    else if r.kind = arith then put (e n s.row a)
    else if r.kind ≤ eqz then put (w.value s.row a)
    else none

def trace (t : Module) (w : World V M I) (e : Engine V) : Nat → State V M → List I → List (Event V M)
  | _, _, [] => []
  | n, s, i :: is => match step t w e n s i with
    | none => []
    | some (s', x) => x :: trace t w e (n + 1) s' is

-- Whatever engine runs the module: from the same start the same inputs give the same rows, the same operands to every
-- exact one (so the same stores, calls of imports and their arguments) and the same memory after every step.
def Settled (t : Module) : Prop :=
  ∀ (V M I : Type) (w : World V M I), Conforms t w → ∀ e e' : Engine V, Legal t w e → Legal t w e' →
    ∀ (p : At) (slots : Nat → V) (m : M) (is : List I),
      trace t w e 0 ⟨p, slots, m, []⟩ is = trace t w e' 0 ⟨p, slots, m, []⟩ is

-- The decisions the checker makes, by the number of the Rust function and its arguments.
abbrev Decisions := Nat → List Nat → Bool
def bears (d : Decisions) (r : Row) (p q : Nat × Nat) : Bool :=
  d 0 [r.kind, r.base, r.src, r.out, r.last, r.source, r.says, p.1, p.2, q.1, q.2]
def reads (d : Decisions) (r : Row) (slot format : Nat) : Bool := d 1 [r.kind, r.base, r.source, slot, format]
def stays (d : Decisions) (r : Row) (slot : Nat) : Bool := d 2 [r.base, r.out, slot]
def passes (d : Decisions) (r : Row) (slot : Nat) : Bool := d 3 [r.kind, r.base, r.src, slot]
def bars (d : Decisions) (r : Row) (p : Nat × Nat) (taken : Nat) : Bool := d 4 [r.kind, r.base, p.1, p.2, taken]

-- Before `row` runs, `slot` may hold a NaN whose bits differ from engine to engine. Then each fact holds: a claim, and
-- the slot it is about.
structure Place where
  row : Nat
  slot : Nat
  format : Nat
  facts : List (Nat × Nat)

-- What `seen` in open.rs finds when a pass over its places changes nothing: nothing sees the NaN in one of them, and
-- wherever the row brings it is one of them again, with facts that the row bears out.
def closed (d : Decisions) (t : Module) (g : Nat) (s : List Place) : Bool :=
  s.all fun a => match t.row (g, a.row) with
    | none => true
    | some r =>
      let known := (a.format, a.slot) :: a.facts
      let goes := fun row slot => row == 0 || s.any fun b =>
        b.row == row && b.slot == slot && b.format == a.format && b.facts.all fun q => known.any fun p => bears d r p q
      let barred := fun taken => known.any fun p => bars d r p taken
      !reads d r a.slot a.format && (!passes d r a.slot || goes r.next r.out) &&
        (!stays d r a.slot || (barred 0 || goes r.next a.slot) && (barred 1 || goes r.other a.slot))

-- Every open result starts such a set.
def Accepted (d : Decisions) (t : Module) : Prop :=
  ∀ g k r, t.row (g, k) = some r → r.kind = arith → ∃ s, ⟨r.next, r.out, r.into, []⟩ ∈ s ∧ closed d t g s = true

-- A function that adds, tests the sum with itself, replaces a NaN and stores. If not `whole`, the replacement is jumped
-- over.
def sample (whole : Bool) : Module := [[
  ⟨exact, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨arith, 2, 0, 0, 0, 0, 1, nan64, nan64, nan64⟩,
  ⟨move, 3, 0, 2, 0, 1, 0, 0, 0, 0⟩,
  ⟨test, 4, 0, 1, 0, 1, 1, nan64, zero, 0⟩,
  ⟨branch, if whole then 5 else 6, 6, 1, 0, 1, 0, 0, 0, 0⟩,
  ⟨move, 6, 0, 1, 1, 0, 0, 0, 0, 0⟩,
  ⟨exact, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩]]

section Encoding
open Trusted.MirAst Trusted.MirSemantics

noncomputable def word (x : BitVec 64) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩

-- The Rust functions, in the order of the file and by their number of arguments, compute the decisions.
def functions : List Nat := [11, 5, 3, 4, 5]
noncomputable def Computes (p : Program) (d : Decisions) : Prop :=
  ∀ k n, functions[k]? = some n → ∀ ws : List (BitVec 64), ws.length = n →
    Behavior (entryProgForBody p k) { args := ws.map word } (.returned ⟨.bool (d k (ws.map BitVec.toNat)), ⟨[]⟩⟩)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun p => ∃ d : Decisions, Computes p d ∧ (∀ t, Accepted d t → Settled t) ∧
      -- not in vain: there is a world that conforms and has two engines that differ, and a guard makes the difference
      Accepted d (sample true) ∧ ¬ Settled (sample false) }
end Encoding

end Spec
