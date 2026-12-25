prelude
import Rules

namespace Proof
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

set_option maxRecDepth 100000 in
theorem begins_ok : (known kinds0 entry && agree (outcome kinds0 [2, 3] 2 0 entry) begins) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pass1_ok : ∀ past, (known kinds1 (head1 past (.arg 4)) && agree (outcome kinds1 [5, 6, 7] 9 0 (head1 past (.arg 4))) (pass1 past)) = true := by
  intro past; cases past <;> decide +kernel

set_option maxRecDepth 100000 in
theorem pass2_ok : ∀ later, (known kinds2 (head2 true later (.arg 4) (.arg 5)) &&
    agree (outcome kinds2 [6, 7, 8, 9] 18 0 (head2 true later (.arg 4) (.arg 5))) pass2) = true := by
  intro later; cases later <;> decide +kernel

end Proof
