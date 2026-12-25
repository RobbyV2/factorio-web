prelude
import Access
import Partition
import Swap
import Insert
import Linear
open Rt

/- std::introsort's loop over an inventory, and Inventory::sortRange, do with runs of empty stacks stepped over what they do without. A
call of std::swap<ItemStack>, or of the unguarded linear insert, is its own emitted code, and that can be. -/
def Spec.swap {σ : Type} (call : World σ) : Prop := Is call 0x27064b4 Swap.Old.step Swap.Old.entry
def Spec.linear {σ : Type} (call : World σ) : Prop := Is call 0x2705ea8 Linear.Old.step Linear.Old.entry
def Spec.same : Prop :=
  (∃ call : World Unit, Spec.swap call) ∧ (∃ call : World Unit, Spec.linear call) ∧
  (∀ {σ : Type} (call : World σ), Spec.swap call →
    Twins call Partition.Old.step Partition.New.step Partition.Old.entry Partition.New.entry) ∧
  ∀ {σ : Type} (call : World σ), Spec.linear call →
    Twins call Insert.Old.step Insert.New.step Insert.Old.entry Insert.New.entry

noncomputable def Spec.specs := Access.specs Spec.same
