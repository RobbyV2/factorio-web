prelude
import Expected
import Accessed

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, trivial⟩
