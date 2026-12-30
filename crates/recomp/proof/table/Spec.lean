prelude
import Trusted.MirSemantics
import Rt
import Find

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Map := Nat → Nat
abbrev Binary := Nat → Nat → Nat

def probe (advance : Map) (start n : Nat) : Nat :=
  Nat.rec start (fun _ i => advance i) n

-- n counts advances. The loop stops on the first equal or empty cell.
def stop (path keys : Map) (a n : Nat) : Prop :=
  (keys (path n) = a ∨ keys (path n) = 0) ∧
  ∀ j, j < n → keys (path j) ≠ a ∧ keys (path j) ≠ 0

-- What the translator tests in the table it has emitted (`tested` in lift.rs), and nothing about how it was filled: a cell is
-- empty, the search for the address of any other cell stops at that cell, and `target` is what these cells list.
structure Tested (path : Binary) (count : Nat) (target keys entries : Map) : Prop where
  free : ∃ i, i < count ∧ keys i = 0
  finds : ∀ i, i < count → keys i ≠ 0 →
    keys i < 2^32 ∧ ∃ n, stop (path (keys i)) keys (keys i) n ∧ path (keys i) n = i
  lists : ∀ i, i < count → keys i ≠ 0 → entries i = target (keys i) ∧ entries i ≠ 0
  rest : ∀ a, target a ≠ 0 → ∃ i, i < count ∧ keys i = a ∧ a ≠ 0

def lookup (path : Binary) (keys entries : Map) (count a result : Nat) : Prop :=
  if a / 2^32 ≠ 0 then result = (if a / 2^32 = 0xffffffff then a % 2^32 else 0)
  else
    let x := a % 2^32
    (∃ n, n < count ∧ stop (path x) keys x n) ∧
    ∀ n, stop (path x) keys x n →
      (keys (path x n) = 0 ↔ result = 0) ∧
      (if keys (path x n) = 0 then 0 else entries (path x n)) = result

-- The address in row i of the emitted table. It is an arbitrary function: `tested` finds out what a build has there.
noncomputable def rows (i : Nat) : Nat := (Rt.guest_targets_address (.ofNat 32 i)).toNat

abbrev Return (L R : Type) := Rt.Ctx → Rt.Mem → Rt.U64 → Rt.Step L R

-- A linked callback can change memory before the caller sees the row.
def finish {L R : Type} (b : Find.Border) (slot : Option Rt.U32) (c : Rt.Ctx) (m : Rt.Mem)
    (ret : Return L R) (v : Rt.U64) : Rt.Step L R :=
  match slot with
  | none => ret c m v
  | some i =>
    if Find.nearBytes ≠ 0 ∧ b.active ≠ 0 ∧ (b.mask (i >>> 3)).getLsbD (i.toNat % 8) = false then
      .call (.host "border_crossed") c m (fun c m => .throw c m) (fun c m _ => ret c m v)
    else ret c m v

/- guest_find in dispatch.c, over any table that passed the test. For every 64-bit address the search ends, below 2^32 at the row of that
address, or at 0 with no row having it. Above, only callbacks, whose upper half is all ones, are passed on. -/
def finds (hash : Map) (slot tag : Binary) : Prop :=
  ∃ k : Nat, 4 ≤ k ∧ k < 32 ∧
    let path := fun a => probe (fun i => slot (i+1) (2^k-1)) (tag (hash a) (32-k))
    ∀ target entries, Tested path (2^k) target rows entries → ∀ a : Rt.U64, ∃ slot v,
      (∀ {L R : Type} (b : Find.Border) (n : Nat) (c : Rt.Ctx) (m : Rt.Mem) (ret : Return L R), 2^k ≤ n →
        Find.guest_find b n c m a ret = finish b slot c m ret v) ∧
      if a.toNat < 2^32 then
        (∃ i, i < 2^k ∧ rows i = a.toNat ∧ a.toNat ≠ 0 ∧ v.toNat = i+1 ∧
          slot = some (.ofNat 32 i) ∧ (Find.nearBytes = 0 ∨ i / 8 < Find.nearBytes)) ∨
        (slot = none ∧ v = 0#64 ∧ ∀ i, i < 2^k → rows i = a.toNat → a.toNat = 0)
      else slot = none ∧ v = if a.toNat / 2^32 = 0xffffffff ∧ a.toNat % 2^32 ≠ 0 then a else 0#64

abbrev Select := Nat → Nat → Bool
abbrev Guards := List (Nat × Nat) -- full guest address, callable entry

-- The profile may propose any order. Each address must name the exact
-- public entry, including its wrapper or thunk when one is present.
def valid (target : Map) : Guards → Prop
  | [] => True
  | (pc,f) :: tail => target pc = f ∧ f ≠ 0 ∧ valid target tail

def promote {Action : Type} (selects : Select) (call : Nat → Action)
    (a : Nat) (fallback : Action) : Guards → Action
  | [] => fallback
  | (pc,f) :: tail => if selects a pc then call f else promote selects call a fallback tail

-- Action can be a relation on machine state, traces and exits, including
-- exceptions and longjmp. The fallback may already contain earlier guards.
def preserves (selects : Select) (target : Map) (a f : Nat) : Prop :=
  ∀ (Action : Type) (call trap : Nat → Action) (fallback : Action) (guards : Guards),
    fallback = (if f = 0 then trap a else call f) → valid target guards →
    promote selects call a fallback guards = fallback

def correct (hash : Map) (slot tag : Binary) (selects : Select) : Prop :=
  ∀ k : Nat, 4 ≤ k → k < 32 →
    let count := 2^k
    let start := fun a => tag (hash a) (32-k)
    let advance := fun i => slot (i+1) (count-1)
    let path := fun a => probe advance (start a)
    (∀ i, i < count → i+1 < 2^32 ∧ advance i = (i+1) % count) ∧
    (∀ a, a < 2^32 → hash a < 2^32 ∧ start a < count ∧ ∀ n, path a n < count) ∧
    ∀ target keys entries, Tested path count target keys entries →
      ∀ a, a < 2^64 →
        lookup path keys entries count a (if 0xffffffff00000000 ≤ a then a % 2^32 else target a) ∧
        ∀ f, lookup path keys entries count a f → preserves selects target a f

namespace Registers

abbrev Image := Fin 1024 → BitVec 8
abbrev Bank := Nat → Image

-- Distinct live contexts have private storage. Only the guard observes
-- addresses. Calls pass the current thread's TLS pointer as their argument.
structure Layout where
  home : Nat → BitVec 64
  slot : BitVec 64
  separate : ∀ t, (home t).toNat ≠ slot.toNat

def route (selects : Select) (l : Layout) (t : Nat) (incoming specialized : Bool) :=
  let ptr := if incoming then l.slot else l.home t
  if specialized && selects ptr.toNat l.slot.toNat then true else incoming

def put {α : Type} (f : Nat → α) (t : Nat) (v : α) := fun u => if u = t then v else f u

structure Context where
  home : Bank
  slot : Image
  owner : Option (Nat × Nat) -- thread and claiming frame depth
  tls : Nat → Bool
  depth : Map

def coherent (s : Context) : Prop :=
  match s.owner with
  | none => ∀ t, s.tls t = false
  | some (t,n) => 0 < n ∧ n ≤ s.depth t ∧ s.tls t = true ∧ ∀ u, u ≠ t → s.tls u = false

def visible (s : Context) : Bank := fun t => if s.tls t then s.slot else s.home t

-- Claim and release are atomic here. An absent or mismatched TLS pointer
-- prevents a claim. A failed switch leaves only an unowned copy.
def enter (s : Context) (t : Nat) (eligible switched : Bool) : Context :=
  let d := s.depth t + 1
  let next := {s with depth := put s.depth t d}
  if eligible && s.owner.isNone then
    let copied := {next with slot := s.home t}
    if switched then {copied with owner := some (t,d), tls := put s.tls t true}
    else copied
  else next

-- A guest step supplies the complete new image. Remaining depth covers
-- ordinary returns, unwinding to an older frame and thread exit at zero.
def commit (s : Context) (t : Nat) (pinned : Bool) (v : Image) (remaining : Nat) : Context :=
  let next := {s with depth := put s.depth t remaining}
  if pinned then
    let updated := {next with slot := v}
    match s.owner with
    | some (_,level) =>
      if remaining < level then
        {updated with home := put s.home t v, tls := put s.tls t false, owner := none}
      else updated
    | none => updated
  else {next with home := put s.home t v}

inductive Step where
  | begin (t : Nat) (eligible switched : Bool)
  | execute (t : Nat) (specialized : Bool) (image : Image) (remaining : Nat)

def ordinary (s : Bank × Map) : Step → Bank × Map
  | .begin t _ _ => (s.1,put s.2 t (s.2 t+1))
  | .execute t _ v d => (put s.1 t v,put s.2 t d)

def pinned (selects : Select) (l : Layout) (s : Context) : Step → Context
  | .begin t w ok => enter s t w ok
  | .execute t fast v d => commit s t (route selects l t (s.tls t) fast) v d

def view (s : Context) := (visible s,s.depth)

-- W can include shared memory and a trace. At each boundary the schedule
-- chooses the next thread and effects from all public state and history.
def run {S W : Type} (next : S → Step → S) (read : S → Bank × Map)
    (schedule : Nat → Bank × Map → W → Step × W) (s : S) (w : W) (n : Nat) : S × W :=
  Nat.rec (motive := fun _ => S × W) (s,w) (fun i p =>
    let out := schedule i (read p.1) p.2
    (next p.1 out.1,out.2)) n

def ownership (selects : Select) : Prop :=
  (∀ l t incoming fast, route selects l t incoming fast = incoming) ∧
  (∀ s t w ready, s.owner ≠ none →
    enter s t w ready = {s with depth := put s.depth t (s.depth t+1)}) ∧
  (∀ s t v d, coherent s → ∀ u n, s.owner = some (u,n) →
    let q := commit s t (s.tls t) v d
    (t ≠ u → q.owner = s.owner ∧ q.slot = s.slot ∧ q.tls = s.tls) ∧
    (t = u → n ≤ d → q.owner = s.owner ∧ q.slot = v ∧ q.tls = s.tls) ∧
    (t = u → d < n → q.owner = none ∧ q.tls t = false ∧ q.home t = v)) ∧
  ∀ (W : Type) (l : Layout) (schedule : Nat → Bank × Map → W → Step × W) bank slot world n,
    let zero := fun _ : Nat => 0
    let out := run (pinned selects l) view schedule ⟨bank,slot,none,fun _ => false,zero⟩ world n
    let ref := run ordinary (fun s => s) schedule (bank,zero) world n
    coherent out.1 ∧ (view out.1,out.2) = ref ∧
    (∀ t u, out.1.tls t = true → out.1.tls u = true → t = u) ∧
    (∀ t, ref.1.2 t = 0 → out.1.tls t = false ∧ out.1.home t = ref.1.1 t)

end Registers

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ hash slot tag selects, correct hash slot tag selects ∧ finds hash slot tag ∧ Registers.ownership selects ∧
        (∀ a, a < 2^32 →
          Behavior (entryProgForBody program 0) { args := [u32Val a] }
            (.returned ⟨u32Val (hash a), ⟨[]⟩⟩)) ∧
        (∀ h m, h < 2^32 → m < 2^32 →
          Behavior (entryProgForBody program 1) { args := [u32Val h,u32Val m] }
            (.returned ⟨u32Val (slot h m), ⟨[]⟩⟩)) ∧
        (∀ h k, h < 2^32 → k < 32 →
          Behavior (entryProgForBody program 2) { args := [u32Val h,u32Val k] }
            (.returned ⟨u32Val (tag h k), ⟨[]⟩⟩)) ∧
        (∀ a pc, a < 2^64 → pc < 2^64 →
          (selects a pc = true ↔ a = pc) ∧
          Behavior (entryProgForBody program 3)
            { args := [scalarNatVal .i64 false a, scalarNatVal .i64 false pc] }
            (.returned ⟨.bool (selects a pc), ⟨[]⟩⟩)) }

end Spec
