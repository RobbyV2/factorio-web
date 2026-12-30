prelude
import Access
import Tiles
import GetTile
open Rt

/- Surface::collideWithTileCommon with the scan does what it does without. A call of TileProxy::getTile is its own emitted code, and
that can be. -/
def Spec.getTile {σ : Type} (call : World σ) : Prop := Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry
def Spec.same : Prop := (∃ call : World Unit, Spec.getTile call) ∧ ∀ {σ : Type} (call : World σ), Spec.getTile call →
  Twins call Tiles.Old.step Tiles.New.step Tiles.Old.entry Tiles.New.entry

noncomputable def Spec.specs := Access.specs Spec.same
