prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

noncomputable def word (x : BitVec 64) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

def slot (write : Bool) (old fresh : Nat) : Nat := if write then fresh else old

-- Bypassed slots are passed directly or unused by this leaf.
-- Every later observer must still see the same value as an ordinary call.
def preserves (kept bypass later stores : BitVec 64) : Prop :=
  ∀ i : Nat, i < 64 → ∀ old fresh : Nat,
    let reference := slot (kept.toNat.testBit i) old fresh
    let saved := slot (stores.toNat.testBit i) old fresh
    (bypass.toNat.testBit i = false → saved = reference) ∧
    (later.toNat.testBit i = true → saved = reference) ∧
    (bypass.toNat.testBit i = true → later.toNat.testBit i = false → saved = old)

abbrev Mask := BitVec 64
abbrev Save := Mask → Mask → Mask → Mask
abbrev Check := Mask → Mask → Mask → Mask → Mask

-- Exact rejection set: even rejecting every graph would be sound but useless.
def detects (r d s l bad : Mask) : Prop :=
  ∀ i, i < 64 → (bad.toNat.testBit i = true ↔
    (r.toNat.testBit i = true ∨ (s.toNat.testBit i = true ∧ d.toNat.testBit i = false)) ∧
    l.toNat.testBit i = false)

-- A register read on any finite path before being overwritten must be present at
-- its start. Paths may take either branch, join and traverse loops arbitrarily.
def paths (save : Save) (check : Check) : Prop :=
  ∀ (read kill live : Nat → Mask) (edge : Nat → Nat → Prop),
    (∀ u, check (read u) (kill u) 0 (live u) = 0) →
    (∀ u v, edge u v → check (read u) (kill u) (live v) (live u) = 0) →
    ∀ (p : Nat → Nat) (n i : Nat), i < 64 →
      (∀ j, j < n → edge (p j) (p (j+1)) ∧ (kill (p j)).toNat.testBit i = false) →
      (read (p n)).toNat.testBit i = true →
      (live (p 0)).toNat.testBit i = true ∧
        ∀ (kept bypass : Mask) (old fresh : Nat),
          slot ((save kept bypass (live (p 0))).toNat.testBit i) old fresh =
          slot (kept.toNat.testBit i) old fresh

-- Dual use of the same checker. If the entry has no pending store, every
-- reaching path to a dirty slot must include a write, including back edges.
def written (check : Check) : Prop :=
  ∀ (writes dirty : Nat → Mask) (edge : Nat → Nat → Prop),
    (∀ u v, edge u v → check 0 (writes u) (dirty v) (dirty u) = 0) →
    ∀ (p : Nat → Nat) (n i : Nat), i < 64 →
      (dirty (p 0)).toNat.testBit i = false →
      (∀ j, j < n → edge (p j) (p (j+1))) →
      (dirty (p n)).toNat.testBit i = true →
      ∃ j, j < n ∧ (writes (p j)).toNat.testBit i = true

abbrev Bank := Nat → Nat

def agrees (live : Mask) (a b : Bank) : Prop :=
  ∀ i, i < 64 → live.toNat.testBit i = true → a i = b i

def put (mask : Mask) (a b : Bank) : Bank :=
  fun i => slot (mask.toNat.testBit i) (a i) (b i)

def inputs (args : Mask) (regs : Bank) : Bank :=
  fun i => if i < 64 then slot (args.toNat.testBit i) 0 (regs i) else 0

-- A sequence of typed calls. The original ABI reads arguments after writing
-- the context. The fast ABI passes dirty arguments directly from locals.
-- The callee can be any deterministic function of the entire argument bank.
def calls (save : Save) (check : Check) : Prop :=
  ∀ (args dirty kept bypass live later changed : Nat → Mask)
    (slow fast locals : Nat → Bank) (callee : Nat → Bank → Bank) (n : Nat),
    agrees (live 0) (slow 0) (fast 0) →
    (∀ t, t < n →
      check (args t) 0 (later t) (live t) = 0 ∧
      check 0 (changed t) (live (t+1)) (later t) = 0 ∧
      (∀ i, i < 64 → (kept t).toNat.testBit i =
        ((dirty t).toNat.testBit i && (live t).toNat.testBit i)) ∧
      let ordinary := put (kept t) (slow t) (locals t)
      let optimized := put (save (kept t) (bypass t) (later t)) (fast t) (locals t)
      let direct := put (dirty t) (fast t) (locals t)
      agrees (live (t+1)) (slow (t+1))
        (put (changed t) ordinary (callee t (inputs (args t) ordinary))) ∧
      agrees (live (t+1)) (fast (t+1))
        (put (changed t) optimized (callee t (inputs (args t) direct)))) →
    agrees (live n) (slow n) (fast n) ∧
    ∀ t, t < n →
      inputs (args t) (put (kept t) (slow t) (locals t)) =
      inputs (args t) (put (dirty t) (fast t) (locals t))

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ (save : Save) (check : Check),
        (∀ k b l, preserves k b l (save k b l) ∧
          Behavior (entryProgForBody program 0)
            { args := [word k, word b, word l] }
            (.returned ⟨word (save k b l), ⟨[]⟩⟩)) ∧
        (∀ r d s l, detects r d s l (check r d s l) ∧
          Behavior (entryProgForBody program 1)
            { args := [word r, word d, word s, word l] }
            (.returned ⟨word (check r d s l), ⟨[]⟩⟩)) ∧
        paths save check ∧ written check ∧ calls save check }

end Spec
