prelude
import Expected
import Accessed
import Region

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Route.same_gate,
    Route.realized, fun _ gate => Route.requests gate⟩
