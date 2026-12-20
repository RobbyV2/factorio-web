prelude
import Expected
import Anneal.MirWp.Execution

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec

private def code (w s : Bool) : Nat :=
  (if w then 6 else 4) + (if s then 1 else 0)

private theorem reduce (x y m : Nat) : (x%m + y)%m = (x+y)%m := by
  rw [← Nat.add_mul_mod_self_left (x%m+y) m (x/m), Nat.add_assoc, Nat.add_comm y,
    ← Nat.add_assoc, Nat.mod_add_div]

private theorem reduceBoth (x y m : Nat) : (x%m + y%m)%m = (x+y)%m := by
  rw [reduce, Nat.add_comm x, Nat.add_comm x, reduce]

private theorem wide (w : Bool) (n : Nat) :
    (n % 2^64) % modulus w = n % modulus w := by
  let m := modulus w
  have multiple : m * (2^64 / m) = 2^64 := by cases w <;> decide
  rw [← Nat.add_mul_mod_self_left (n % 2^64) m (2^64 / m * (n / 2^64)),
      ← Nat.mul_assoc, multiple, Nat.mod_add_div]

private theorem low (w : Bool) (x : Word) :
    (2^64 - (x.toNat + 1)) % modulus w = modulus w - (x.toNat % modulus w + 1) := by
  let m := modulus w
  let d := x.toNat % m
  let y := 2^64 - (x.toNat + 1)
  have hd : d+1 ≤ m := Nat.mod_lt _ (by cases w <;> decide)
  have cancel : (y + (d+1))%m = 0 := by
    rw [← Nat.add_mul_mod_self_left (y+(d+1)) m (x.toNat/m), Nat.add_assoc, Nat.add_assoc d,
        Nat.add_comm 1, ← Nat.add_assoc d, Nat.mod_add_div, Nat.sub_add_cancel x.isLt]
    unfold m; cases w <;> decide
  change y % m = m - (d+1)
  have split : y + m = y + (d+1 + (m-(d+1))) := congrArg (y+·) (Nat.add_sub_of_le hd).symm
  rw [← Nat.add_mod_right y m, split, ← Nat.add_assoc y, ← reduce, cancel, Nat.zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (by cases w <;> decide) (Nat.succ_pos _))

private theorem sum (w : Bool) (s : Bool) (a b : Word) :
    (if s then a-b else a+b).toNat % modulus w =
      (a.toNat % modulus w + (if s then modulus w - (b.toNat % modulus w + 1) else b.toNat % modulus w)
        + (if s then 1 else 0)) % modulus w := by
  cases s with
  | false =>
    change ((a.toNat + b.toNat) % 2^64) % modulus w =
      (a.toNat % modulus w + b.toNat % modulus w + 0) % modulus w
    rw [wide, Nat.add_zero, reduceBoth]
  | true =>
    change ((2^64 - b.toNat + a.toNat) % 2^64) % modulus w =
      (a.toNat % modulus w + (modulus w - (b.toNat % modulus w + 1)) + 1) % modulus w
    have pred : 2^64 - b.toNat = (2^64 - (b.toNat + 1)) + 1 := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt b.isLt)]
    rw [wide, pred, Nat.add_comm _ a.toNat, ← low, ← Nat.add_assoc,
        ← reduce _ 1, ← reduce (a.toNat % _ + _) 1, reduceBoth]

private theorem bits (w s : Bool) :
    (code w s == 0) = false ∧ (code w s).testBit 1 = w ∧ (code w s).testBit 0 = s := by
  cases w <;> cases s <;> decide

private theorem apply (pack : Pack) (p : Pending) (op : Write) :
    (observe pack (delay code p op).1, (delay code p op).2) = eager pack (observe pack p) op := by
  cases op with
  | keep => rfl
  | packed f _ _ => rfl
  | arithmetic w s a b =>
    dsimp only [delay, eager]
    have ⟨k, width, sub⟩ := bits w s
    unfold observe
    dsimp only
    rw [k, width, sub, sum]
    cases s
    · rfl
    · rw [← low]; rfl

private theorem one {S : Type} (pack : Pack) (choose : S → Packed → Write)
    (commit : S → Packed → Packed → Nat → S) (v : S × Pending) :
    visible pack (step (observe pack) (delay code) choose commit v) =
      step (fun f => f) (eager pack) choose commit (visible pack v) := by
  unfold step visible
  dsimp only
  rw [← apply]

private theorem advance {S : Type} (next : S → S) (s : S) (n : Nat) :
    run next s (n+1) = next (run next s n) := rfl

private theorem allSteps : equivalent code := by
  intro S pack choose commit start n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance, advance, one, ih]

private theorem evaluated (w s : Bool) :
    Runs Captured.body_0 60 (args w s) (byte (code w s)) := by
  cases w <;> cases s <;> rfl

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | succ _ => cases found
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.bool, .bool] = true at valid
      let ⟨a, xs, h1, ha, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨b, ys, h2, hb, ty⟩ := checkArgsMatch_cons_iff.mp tx
      let ⟨w, hw⟩ := checkVal_bool_iff.mp ha
      let ⟨s, hs⟩ := checkVal_bool_iff.mp hb
      subst h1; subst h2; subst hw; subst hs
      rw [checkArgsMatch_nil_iff.mp ty]
      exact (run_initial_success (evaluated w s)).1
  · refine ⟨code, allSteps, ?_⟩
    intro w s
    exact ⟨by cases w <;> cases s <;> decide,
      behavior_of_returns rfl rfl rfl (run_initial_success (evaluated w s)).2⟩

end Proof
