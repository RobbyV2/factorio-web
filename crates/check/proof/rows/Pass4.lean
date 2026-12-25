prelude
import Rules

namespace Proof
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

set_option maxRecDepth 100000 in
theorem pass8_ok : (known kinds3 (shares4 (named 12)) && agree (outcome kinds3 [] 75 5 (shares4 (named 12))) pass8) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pass9_ok : (known kinds2 whole && agree (outcome kinds2 [11] 87 34 whole) pass9) = true := by decide +kernel

end Proof
