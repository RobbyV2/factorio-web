prelude
import Rules

namespace Proof
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

set_option maxRecDepth 100000 in
theorem pass3_ok : (known kinds2 ready && agree (outcome kinds2 [10] 26 0 ready) pass3) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pass4_ok : (known kinds3 (shares (named 12)) && agree (outcome kinds3 [] 27 5 (shares (named 12))) pass4) = true := by decide +kernel

end Proof
