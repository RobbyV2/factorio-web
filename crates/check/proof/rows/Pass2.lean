prelude
import Rules

namespace Proof
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

set_option maxRecDepth 100000 in
theorem pass5_ok : (known kinds3 shares2 && agree (outcome kinds3 [] 43 7 shares2) pass5) = true := by decide +kernel

end Proof
