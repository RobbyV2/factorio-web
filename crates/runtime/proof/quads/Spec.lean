prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

noncomputable def word (x : BitVec 64) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- Uploaded indices for a sprite. A partial draw or invalidated group uses the full scan.
def indices (v : Nat) : List Nat := [v, v+1, v+2, v+2, v+1, v+3]

def includeIndex (r : Nat × Nat) (v : Nat) : Nat × Nat :=
  (if r.1 ≤ v then r.1 else v, if v < r.2 then r.2 else v)

-- Scan the first complete quad, followed by any number of consecutive groups.
def scan (first extra : Nat) : Nat × Nat :=
  Nat.rec (List.foldl includeIndex (first * 4, first * 4) (indices (first * 4)))
    (fun i r => List.foldl includeIndex r (indices ((first+i+1) * 4))) extra

-- The byte range fits the host address space and the validated indices fit u32.
def exactRange (boundary : BitVec 64 → BitVec 64) : Prop :=
  ∀ first extra width : Nat, width ≤ 64 →
    (first+extra+1) * 24 < 2^width → (first+extra+1) * 4 ≤ 2^32 →
    let bounds := scan first extra
    (boundary (BitVec.ofNat 64 (first * 24))).toNat = bounds.1 ∧
    (boundary (BitVec.ofNat 64 ((first+extra+1) * 24))).toNat = bounds.2 + 1 ∧
    bounds.2 < 2^32 ∧ bounds.2 + 1 < 2^width

-- Projection of the submission thread. ready summarizes the program, query,
-- VAO and buffer checks. Missing units have a zero sampler. active is the
-- destination of BindTexture and need not be the shader's sampling unit.
structure Inputs where
  unit : Nat
  verified : Nat
  vertices : Nat

structure GL where
  inputs : Inputs
  ready : Bool
  active : Nat
  texture : Nat → Nat
  sampler : Nat → Nat
  target : Nat → Bool

def fresh (g : GL) : Option Inputs :=
  if g.ready = true ∧ g.sampler g.inputs.unit ≠ 0 then some g.inputs else none

-- Whole nonempty triangle draws with u32 indices, after the checked byte
-- arithmetic. As in exactRange, the validated groups fit the index type.
structure Draw where
  first : Nat
  extra : Nat
  width : Nat
  host : width ≤ 64
  bytes : (first+extra+1)*24 < 2^width
  fits : (first+extra+1)*4 ≤ 2^32

def stop (d : Draw) := (d.first+d.extra+1)*24

abbrev Hit := Inputs × Nat × Nat × Nat
abbrev Boundary := BitVec 64 → BitVec 64

-- No cached state or boundary calls in the reference.
def reference (g : GL) (d : Draw) : Option Hit :=
  let i := g.inputs
  let t := g.texture i.unit
  let r := scan d.first d.extra
  if g.ready = true ∧ g.sampler i.unit ≠ 0 then
    if t ≠ 0 ∧ g.target t = false ∧ stop d ≤ i.verified ∧ r.2+1 ≤ i.vertices
    then some (i,t,r.1,r.2+1) else none
  else none

-- A saved input exists exactly for a nonempty run.
structure Run where
  gl : GL
  saved : Option Inputs

def cached (b : Boundary) (s : Run) (d : Draw) : Option Hit :=
  match s.saved.or (fresh s.gl) with
  | none => none
  | some i =>
    let t := s.gl.texture i.unit
    let lo := (b (BitVec.ofNat 64 (d.first*24))).toNat
    let hi := (b (BitVec.ofNat 64 (stop d))).toNat
    if t ≠ 0 ∧ s.gl.target t = false ∧ stop d ≤ i.verified ∧ hi ≤ i.vertices
    then some (i,t,lo,hi) else none

-- push and retry are arbitrary outcomes, including allocation failure.
-- A rejected draw or scratch failure flushes without saving anything.
inductive Event where
  | active (unit : Nat)
  | bind (is2D : Bool) (texture : Nat)
  | sampler (unit name : Nat)
  | draw (d : Draw) (scratch push retry : Bool)
  | flush
  | invalidate (offset : Nat)
  | before (changed : GL)

def update (f : Nat → Nat) (k v j : Nat) := if j = k then v else f j

def advanceRun (b : Boundary) (s : Run) : Event → Run
  | .active u => ⟨{s.gl with active := u},s.saved⟩
  | .bind false _ => ⟨s.gl,none⟩
  | .bind true t =>
    let g := {s.gl with texture := update s.gl.texture s.gl.active t}
    let keep := t ≠ 0 ∧ s.saved.map Inputs.unit = some s.gl.active
    ⟨g,if keep then s.saved else none⟩
  | .sampler u v =>
    if s.gl.sampler u = v then s
    else ⟨{s.gl with sampler := update s.gl.sampler u v},none⟩
  | .draw d scratch push retry =>
    match cached b s d with
    | none => ⟨s.gl,none⟩
    | some hit =>
      if scratch && (push || retry) then ⟨s.gl,some hit.1⟩ else ⟨s.gl,none⟩
  | .flush => ⟨s.gl,none⟩
  | .invalidate k =>
    let i := {s.gl.inputs with verified := min s.gl.inputs.verified k}
    ⟨{s.gl with inputs := i},none⟩
  | .before g => ⟨g,none⟩

-- Independently determine whether a run should be pending after the call.
def pending (g : GL) (live : Bool) : Event → Bool
  | .active _ => live
  | .bind is2D t => if is2D = true ∧ t ≠ 0 ∧ g.inputs.unit = g.active then live else false
  | .sampler u v => if g.sampler u = v then live else false
  | .draw d scratch push retry => (reference g d).isSome && scratch && (push || retry)
  | _ => false

-- before! flushes ahead of any other state change. Invalid/malformed draws
-- correspond to flush. Test every next draw after any finite event history.
def cacheLaw (b : Boundary) : Prop :=
  ∀ g events d, let s := List.foldl (advanceRun b) ⟨g,none⟩ events
    cached b s d = reference s.gl d ∧
    (∀ e, (advanceRun b s e).saved.isSome = pending s.gl s.saved.isSome e) ∧
    (∀ k, k < stop d → cached b (advanceRun b s (.invalidate k)) d = none) ∧
    ((scan d.first d.extra).2+1 > s.gl.inputs.vertices → cached b s d = none)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ boundary, exactRange boundary ∧ cacheLaw boundary ∧ ∀ x, Behavior (entryProgForBody program 0)
        { args := [word x] } (.returned ⟨word (boundary x), ⟨[]⟩⟩) }

end Spec
