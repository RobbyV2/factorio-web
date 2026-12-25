prelude
import Expected
import Anneal.MirWp.Execution
import Convert
import Tests

noncomputable section
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec

private def mask (n z c v : Bool) : Nat :=
  Nat.rec 0 (fun k bits => bits + (if Arm.ConditionHolds ⟨n, z, c, v⟩ k then 2 ^ k else 0)) 16

private theorem table (n z c v : Bool) : mask n z c v < 2 ^ 16 ∧ ∀ j < 16, (BitVec.ofNat 32 (mask n z c v)).getLsbD j = Arm.ConditionHolds ⟨n, z, c, v⟩ j := by
  cases n <;> cases z <;> cases c <;> cases v <;> decide

private theorem literals (n z c v : Bool) : literal (.ofNat 32 (mask n z c v)) ⟨n, z, c, v⟩ := by
  have h := (table n z c v).2
  intro g k
  exact ⟨fun a b => literal_csub64 a b k _ g _ h, fun a b => literal_cadd64 a b k _ g _ h, fun a b => literal_cfcmp64 a b k _ g _ h,
    fun a b => literal_csub32 a b k _ g _ h, fun a b => literal_cadd32 a b k _ g _ h, fun a b => literal_cfcmp32 a b k _ g _ h⟩

-- Check four groups independently so the kernel can release intermediate
-- execution states between groups even on Anneal's default memory budget.
private abbrev checked (n z c v : Bool) :=
  Runs Captured.body_0 200 (args n z c v) (word (mask n z c v))

section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem run00 (c v : Bool) : checked false false c v := by
  cases c <;> cases v <;> rfl

private theorem run01 (c v : Bool) : checked false true c v := by
  cases c <;> cases v <;> rfl

private theorem run10 (c v : Bool) : checked true false c v := by
  cases c <;> cases v <;> rfl

private theorem run11 (c v : Bool) : checked true true c v := by
  cases c <;> cases v <;> rfl
end

private theorem run (n z c v : Bool) : checked n z c v := by
  cases n <;> cases z
  · exact run00 c v
  · exact run01 c v
  · exact run10 c v
  · exact run11 c v

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨fcvtzs_d, fcvtzs_s, fmaxnm_d, fminnm_d, fmaxnm_s, fminnm_s⟩,
    ⟨add_d, add_s, fcmp_d, fcmp_s, nz_d, nz_s, cc_text, cond_text⟩,
    fun k h => ⟨fun a b => csub_d a b k h, fun a b => cadd_d a b k, fun a b => cand_d a b k, fun a b => cfcmp_d a b k h,
      fun a b => csub_s a b k h, fun a b => cadd_s a b k, fun a b => cand_s a b k, fun a b => cfcmp_s a b k h⟩,
    ⟨snan_d, snan_s, nannm_d, nannm_s, packed_text⟩, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.bool, .bool, .bool, .bool] = true at valid
      let ⟨a, xs, h1, ha, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨b, ys, h2, hb, ty⟩ := checkArgsMatch_cons_iff.mp tx
      let ⟨d, zs, h3, hd, tz⟩ := checkArgsMatch_cons_iff.mp ty
      let ⟨e, ws, h4, he, tw⟩ := checkArgsMatch_cons_iff.mp tz
      let ⟨n, h5⟩ := checkVal_bool_iff.mp ha
      let ⟨z, h6⟩ := checkVal_bool_iff.mp hb
      let ⟨c, h7⟩ := checkVal_bool_iff.mp hd
      let ⟨v, h8⟩ := checkVal_bool_iff.mp he
      subst h1; subst h2; subst h3; subst h4
      subst h5; subst h6; subst h7; subst h8
      rw [checkArgsMatch_nil_iff.mp tw]
      exact (run_initial_success (run n z c v)).1
  · intro n z c v
    exact ⟨mask n z c v, (table n z c v).1, literals n z c v,
      behavior_of_returns rfl rfl rfl (run_initial_success (run n z c v)).2⟩

end Proof
