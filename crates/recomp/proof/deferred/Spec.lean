prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
abbrev Packed := BitVec 32
abbrev Encode := Bool → Bool → Nat
-- Both paths use the same pure add-with-carry helper to pack NZCV.
abbrev Pack := Bool → Nat → Nat → Bool → Packed

def modulus (wide : Bool) : Nat := if wide then 2^64 else 2^32

inductive Write where
  | keep
  | packed (flags : Packed) (a b : Word)
  | arithmetic (wide sub : Bool) (a b : Word)

structure Pending where
  tag : Nat
  saved : Packed
  a : Word
  b : Word

-- Original operation: narrow first, complement the second operand for
-- subtraction, and use carry-in one to complete two's complement.
def eager (pack : Pack) (old : Packed) : Write → Packed × Nat
  | .keep => (old, 0)
  | .packed f _ _ => (f, 0)
  | .arithmetic w sub a b =>
    let m := modulus w
    let x := a.toNat % m
    let y := if sub then m - (b.toNat % m + 1) else b.toNat % m
    (pack w x y sub, (x + y + (if sub then 1 else 0)) % m)

-- The generated result operates on 64-bit locals, then truncates.
def delay (encode : Encode) (old : Pending) : Write → Pending × Nat
  | .keep => (old, 0)
  | .packed f a b => (⟨0, f, a, b⟩, 0)
  | .arithmetic w sub a b =>
    (⟨encode w sub, old.saved, a, b⟩, (if sub then a - b else a + b).toNat % modulus w)

-- packed_flags complements the full captured operand before narrowing.
def observe (pack : Pack) (p : Pending) : Packed :=
  if p.tag == 0 then p.saved else
    let w := p.tag.testBit 1
    let sub := p.tag.testBit 0
    let b := if sub then 2^64 - (p.b.toNat + 1) else p.b.toNat
    pack w (p.a.toNat % modulus w) (b % modulus w) sub

-- State may include the program counter, registers, memory and an observation
-- trace. Choose instructions by old flags (e.g. ADC, CCMP or a branch), then
-- commit arbitrary effects using the old and new flags and arithmetic result.
def step {S F : Type} (read : F → Packed) (write : F → Write → F × Nat)
    (choose : S → Packed → Write) (commit : S → Packed → Packed → Nat → S)
    (s : S × F) : S × F :=
  let old := read s.2
  let out := write s.2 (choose s.1 old)
  (commit s.1 old (read out.1) out.2, out.1)

def run {S : Type} (next : S → S) (s : S) (n : Nat) : S :=
  Nat.rec (motive := fun _ => S) s (fun _ t => next t) n

def visible {S : Type} (pack : Pack) (s : S × Pending) : S × Packed :=
  (s.1, observe pack s.2)

-- Every finite prefix, including joins and repeated visits to a loop.
def equivalent (encode : Encode) : Prop :=
  ∀ (S : Type) (pack : Pack) (choose : S → Packed → Write)
    (commit : S → Packed → Packed → Nat → S) (start : S × Pending) (n : Nat),
    visible pack (run (step (observe pack) (delay encode) choose commit) start n) =
    run (step (fun f => f) (eager pack) choose commit) (visible pack start) n

noncomputable def args (w s : Bool) : List Val := [.bool w, .bool s]
noncomputable def byte (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ encode : Encode, equivalent encode ∧ ∀ w s : Bool,
        encode w s < 256 ∧
        Behavior (entryProgForBody program 0) { args := args w s }
          (.returned ⟨byte (encode w s), ⟨[]⟩⟩) }

end Spec
