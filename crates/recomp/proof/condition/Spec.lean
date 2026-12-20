prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

-- Architectural condition tested on a given NZCV, including AL and NV.
def holds (n z c v : Bool) : Nat → Bool
  | 0 => z
  | 1 => !z
  | 2 => c
  | 3 => !c
  | 4 => n
  | 5 => !n
  | 6 => v
  | 7 => !v
  | 8 => c && !z
  | 9 => !c || z
  | 10 => n == v
  | 11 => n != v
  | 12 => !z && (n == v)
  | 13 => z || (n != v)
  | _ => true

noncomputable def args (n z c v : Bool) : List Val :=
  [.bool n, .bool z, .bool c, .bool v]

noncomputable def word (bits : Nat) : Val :=
  .scalar ⟨.i16, false, BitVec.ofNat 128 bits⟩

-- If the original guard fails, ARM installs a four-bit literal instead of
-- the comparison result. The browser evaluates only the requested condition.
def equivalent (n z c v : Bool) (bits : Nat) : Prop :=
  ∀ k : Nat, k < 16 → ∀ guard a b d e : Bool,
    (if bits.testBit k then !guard || holds a b d e k else guard && holds a b d e k) =
    (if guard then holds a b d e k else holds n z c v k)

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∀ n z c v : Bool, ∃ bits : Nat,
        equivalent n z c v bits ∧
        Behavior (entryProgForBody program 0) { args := args n z c v }
          (.returned ⟨word bits, ⟨[]⟩⟩) }

end Spec
