prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

abbrev Word := BitVec 64
abbrev Bytes := List Nat

noncomputable def word (x : Word) : Val :=
  .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- The writer pushes byte v and goes on with rest v until a byte below 128.
def encode (byte rest : Nat → Nat) : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, v => byte v :: if byte v < 128 then [] else encode byte rest n (rest v)

-- Unsigned LEB128 as the binary format defines it, in at most n bytes.
def decode : Nat → Bytes → Option (Nat × Bytes)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else match decode n bs with
      | none => none
      | some (high, bs) => some (b - 128 + 128 * high, bs)

-- Removes k bytes, if there are as many.
def split : Nat → Bytes → Option (Bytes × Bytes)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => match split k bs with
    | none => none
    | some (xs, bs) => some (b :: xs, bs)

-- The sections after the header of a module: an id, the size and the contents, up to the last byte.
inductive Module : Bytes → List (Nat × Bytes) → Prop
  | done : Module [] []
  | next {id size : Nat} {bs body after tail : Bytes} {more : List (Nat × Bytes)} :
      decode 5 bs = some (size, after) → split size after = some (body, tail) →
      Module tail more → Module (id :: bs) ((id, body) :: more)

-- Execution depends on the sections other than the custom ones, which have id 0.
def meaning : List (Nat × Bytes) → List (Nat × Bytes)
  | [] => []
  | (0, _) :: more => meaning more
  | (id + 1, body) :: more => (id + 1, body) :: meaning more

-- A custom section between two sections of any module leaves its meaning alone.
def inserted (byte rest : Nat → Nat) : Prop :=
  ∀ before after body xs ys, Module before xs → Module after ys → body.length < 2^32 →
    let added := 0 :: (encode byte rest 5 body.length ++ body)
    Module (before ++ after) (xs ++ ys) ∧
    Module (before ++ (added ++ after)) (xs ++ ((0, body) :: ys)) ∧
    meaning (xs ++ ((0, body) :: ys)) = meaning (xs ++ ys)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ byte rest : Nat → Nat, (∀ v, byte v < 256) ∧ inserted byte rest ∧ ∀ x : Word,
        (∃ y : Word, y.toNat = byte x.toNat ∧
          Behavior (entryProgForBody program 0) { args := [word x] } (.returned ⟨word y, ⟨[]⟩⟩)) ∧
        (∃ y : Word, y.toNat = rest x.toNat ∧
          Behavior (entryProgForBody program 1) { args := [word x] } (.returned ⟨word y, ⟨[]⟩⟩)) }

end Spec
