prelude
import Trusted.MirSemantics
import Arm
import Text

namespace Spec
open Trusted.MirAst Trusted.MirSemantics Rt Arm

noncomputable def args (n z c v : Bool) : List Val :=
  [.bool n, .bool z, .bool c, .bool v]

noncomputable def word (bits : Nat) : Val :=
  .scalar ⟨.i16, false, BitVec.ofNat 128 bits⟩

/-! What rt.h says, for every bit pattern and all operands -/

-- FCVTZS to 32 bits, and FCVTNS, FCVTMS, FCVTPS, FCVTAS after their rounding; FMAXNM and FMINNM
def numbers : Prop :=
  (∀ x, Text.trunc_s_i32_f64 x = .ofInt 32 (FPToFixed Fmt.D (-2 ^ 31) (2 ^ 31 - 1) x.toNat)) ∧
  (∀ x, Text.trunc_s_i32_f32 x = .ofInt 32 (FPToFixed Fmt.S (-2 ^ 31) (2 ^ 31 - 1) x.toNat)) ∧
  (∀ a b, Text.fmaxnm64 a b = .ofNat 64 (FPMaxNum Fmt.D a.toNat b.toNat)) ∧
  (∀ a b, Text.fminnm64 a b = .ofNat 64 (FPMinNum Fmt.D a.toNat b.toNat)) ∧
  (∀ a b, Text.fmaxnm32 a b = .ofNat 32 (FPMaxNum Fmt.S a.toNat b.toNat)) ∧
  (∀ a b, Text.fminnm32 a b = .ofNat 32 (FPMinNum Fmt.S a.toNat b.toNat))

-- the packed flags, and condition k of them
def packs : Prop :=
  (∀ (a b : U64) (ci : Bool) f, Text.add64 a b (b2i 32 ci) f = (pack (AddWithCarry a b ci), a + b + .ofNat 64 ci.toNat)) ∧
  (∀ (a b : U32) (ci : Bool) f, Text.add32 a b (b2i 32 ci) f = (pack (AddWithCarry a b ci), a + b + .ofNat 32 ci.toNat)) ∧
  (∀ a b, Text.fcmp64 a b = pack (FPCompare Fmt.D a.toNat b.toNat)) ∧
  (∀ a b, Text.fcmp32 a b = pack (FPCompare Fmt.S a.toNat b.toNat)) ∧
  (∀ a, Text.nz64 a = pack ⟨a.msb, a == 0#64, false, false⟩) ∧
  (∀ a, Text.nz32 a = pack ⟨a.msb, a == 0#32, false, false⟩) ∧
  (∀ (p : Flags) (k : U32), Text.cc (pack p) k = b2i 32 (ConditionHolds p k.toNat)) ∧
  ∀ (p : Flags) (k : U32), k.toNat < 16 →
    Text.cond (b2i 32 p.n) (b2i 32 p.z) (b2i 32 p.c) (b2i 32 p.v) k = b2i 32 (ConditionHolds p k.toNat)

-- the same condition from the operands of the instruction, without its flags
def tests : Prop := ∀ k : U32, k.toNat < 16 →
  (∀ a b, Text.csub64 a b k = b2i 32 (ConditionHolds (AddWithCarry a (~~~b) true) k.toNat)) ∧
  (∀ a b, Text.cadd64 a b k = b2i 32 (ConditionHolds (AddWithCarry a b false) k.toNat)) ∧
  (∀ a b, Text.cand64 a b k = b2i 32 (ConditionHolds ⟨(a &&& b).msb, a &&& b == 0, false, false⟩ k.toNat)) ∧
  (∀ a b, Text.cfcmp64 a b k = b2i 32 (ConditionHolds (FPCompare Fmt.D a.toNat b.toNat) k.toNat)) ∧
  (∀ a b, Text.csub32 a b k = b2i 32 (ConditionHolds (AddWithCarry a (~~~b) true) k.toNat)) ∧
  (∀ a b, Text.cadd32 a b k = b2i 32 (ConditionHolds (AddWithCarry a b false) k.toNat)) ∧
  (∀ a b, Text.cand32 a b k = b2i 32 (ConditionHolds ⟨(a &&& b).msb, a &&& b == 0, false, false⟩ k.toNat)) ∧
  ∀ a b, Text.cfcmp32 a b k = b2i 32 (ConditionHolds (FPCompare Fmt.S a.toNat b.toNat) k.toNat)

-- A skipped CCMP installs the literal l in place of the comparison. CC_IF takes its conditions from the mask.
def literal (mask : U32) (l : Flags) : Prop := ∀ (g : Bool) (k : U32),
  let holds := fun p => b2i 32 (ConditionHolds (if g then p else l) (k &&& 15#32).toNat)
  (∀ a b, Text.literal_csub64 mask (b2i 32 g) a b k = holds (AddWithCarry a (~~~b) true)) ∧
  (∀ a b, Text.literal_cadd64 mask (b2i 32 g) a b k = holds (AddWithCarry a b false)) ∧
  (∀ a b, Text.literal_cfcmp64 mask (b2i 32 g) a b k = holds (FPCompare Fmt.D a.toNat b.toNat)) ∧
  (∀ a b, Text.literal_csub32 mask (b2i 32 g) a b k = holds (AddWithCarry a (~~~b) true)) ∧
  (∀ a b, Text.literal_cadd32 mask (b2i 32 g) a b k = holds (AddWithCarry a b false)) ∧
  ∀ a b, Text.literal_cfcmp32 mask (b2i 32 g) a b k = holds (FPCompare Fmt.S a.toNat b.toNat)

-- What rt.h's helpers call are helpers too, and the definitions that take their place say the same.
def helpers : Prop :=
  (∀ a, Text.snan64 a = b2i 32 (snan64 a)) ∧ (∀ a, Text.snan32 a = b2i 32 (snan32 a)) ∧
  (∀ a b, Text.nannm64 a b = nannm64 a b) ∧ (∀ a b, Text.nannm32 a b = nannm32 a b) ∧
  ∀ f tag a b, Text.packed_flags f tag a b = packed_flags f tag a b

-- `predicates` makes the mask of a literal.
noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program => numbers ∧ packs ∧ tests ∧ helpers ∧
      ∀ n z c v : Bool, ∃ bits : Nat, bits < 2 ^ 16 ∧ literal (.ofNat 32 bits) ⟨n, z, c, v⟩ ∧
        Behavior (entryProgForBody program 0) { args := args n z c v }
          (.returned ⟨word bits, ⟨[]⟩⟩) }

end Spec
