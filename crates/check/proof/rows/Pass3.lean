prelude
import Rules

namespace Proof
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

set_option maxRecDepth 100000 in
theorem pass6_ok : (known kinds3 (shares3 (named 12) ++ [(915, some truths), (916, none), (1125, none)]) && agree (outcome kinds3 [] 61 7 (shares3 (named 12) ++ [(915, some truths), (916, none), (1125, none)])) pass6) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pass7_ok : (known kinds3 (shares4 (named 12)) && agree (outcome kinds3 [] 69 5 (shares4 (named 12))) pass7) = true := by decide +kernel

end Proof
