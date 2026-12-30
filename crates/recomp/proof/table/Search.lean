prelude
import Spec
/- The text of guest_find walks the rows as `probe` does, and stops where `stop` says. -/
noncomputable section
namespace Search
open Spec Rt Find.guest_find

theorem later (f : Map) (a : Nat) : ∀ n, probe f a (n + 1) = probe f (f a) n
  | 0 => rfl
  | n + 1 => congrArg f (later f a n)

theorem stop_later {f keys : Map} {a x n : Nat} (h : stop (probe f a) keys x (n + 1)) : stop (probe f (f a)) keys x n :=
  ⟨later f a n ▸ h.1, fun j l => later f a j ▸ h.2 (j + 1) (Nat.succ_lt_succ l)⟩

theorem row_eq (i : U32) : rows i.toNat = (guest_targets_address i).toNat := by unfold rows; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

-- from one row on, with a round for each that is looked at
theorem walk {L' R' : Type} (b : Find.Border) (ret : Return L' R') (k : Nat) (next : U32 → U32)
    (goes : ∀ h : U32, (next h).toNat = Nat.land (h.toNat + 1) (2 ^ k - 1))
    (block : ∀ go s, entry_1 b ret go s = if guest_targets_address s.r.h = 0#32 then ret s.c s.m 0#64
      else if guest_targets_address s.r.h = s.r.address then finish b (some s.r.h) s.c s.m ret (s.r.h.setWidth 64 + 1#64)
      else go .entry_1 ⟨s.c, s.m, { s.r with h := next s.r.h }⟩) :
    ∀ (j n : Nat) (s : St R), j < n → stop (probe (fun i => Nat.land (i + 1) (2 ^ k - 1)) s.r.h.toNat) rows s.r.address.toNat j →
      let i := probe (fun i => Nat.land (i + 1) (2 ^ k - 1)) s.r.h.toNat j
      rounds (step b ret) n .entry_1 s = finish b (if rows i = 0 then none else some (.ofNat 32 i)) s.c s.m ret
        (if rows i = 0 then 0#64 else .ofNat 64 (i + 1)) := by
  intro j
  induction j with
  | zero =>
    intro n s l h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show entry_1 b ret _ s = _
    rw [block]
    have e : probe (fun i => Nat.land (i + 1) (2 ^ k - 1)) s.r.h.toNat 0 = s.r.h.toNat := rfl
    have h := h.1
    simp only [e, row_eq] at h ⊢
    by_cases z : guest_targets_address s.r.h = 0#32
    · simp [z, finish]
    · have nz : (guest_targets_address s.r.h).toNat ≠ 0 := fun x => z (BitVec.eq_of_toNat_eq x)
      have eq : guest_targets_address s.r.h = s.r.address := BitVec.eq_of_toNat_eq (h.resolve_right nz)
      rw [ite_eq_right z, ite_eq_left eq, ite_eq_right nz, ite_eq_right nz, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      congr 1
  | succ j ih =>
    intro n s l h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show entry_1 b ret _ s = _
    have first := h.2 0 (Nat.succ_pos _)
    have e : probe (fun i => Nat.land (i + 1) (2 ^ k - 1)) s.r.h.toNat 0 = s.r.h.toNat := rfl
    rw [e, row_eq] at first
    rw [block, ite_eq_right fun x => first.2 (congrArg BitVec.toNat x), ite_eq_right fun x => first.1 (congrArg BitVec.toNat x)]
    have s' := stop_later h
    have := ih n ⟨s.c, s.m, { s.r with h := next s.r.h }⟩ (by omega) (by simp only [goes]; exact s')
    simp only [goes] at this
    rw [this, later]
end Search
