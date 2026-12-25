/- Two versions of a function whose runs come together again and again have the same runs: the same end, calls, traps, and
neither goes on for ever unless the other does. -/
prelude
import Run
noncomputable section
namespace Rt
variable {σ L R : Type} {call : World σ}

-- after n more blocks the run is at the label l with the state s
def Comes (call : World σ) (X : L → St R → Step L R) : Nat → Step L R → σ → σ → L → St R → Prop
  | 0, t, w, w', l, s => t.eval call w = .inl (w', l, s)
  | n + 1, t, w, w', l, s => ∃ w1 l1 s1, t.eval call w = .inl (w1, l1, s1) ∧ Comes call X n (X l1 s1) w1 w' l s

theorem Comes.run {X : L → St R → Step L R} : ∀ {n t w w' l s}, Comes call X n t w w' l s → ∀ k,
    run call X (n + 1 + k) t w = run call X k (X l s) w'
  | 0, t, w, w', l, s, h, k => by rw [show 0 + 1 + k = k + 1 by omega]; simp only [Comes] at h; simp only [Rt.run, h]
  | n + 1, t, w, w', l, s, ⟨w1, l1, s1, e, h⟩, k => by
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by omega]; simp only [Rt.run, e]; exact h.run k

theorem Comes.short {X : L → St R → Step L R} : ∀ {n t w w' l s}, Comes call X n t w w' l s → ∀ {k f},
    Rt.run call X k t w = some f → n + 1 ≤ k
  | _, _, _, _, _, _, _, 0, _, r => by simp [Rt.run] at r
  | 0, _, _, _, _, _, _, k + 1, _, _ => by omega
  | n + 1, _, _, _, _, _, ⟨w1, l1, s1, e, h⟩, k + 1, _, r => by
    simp only [Rt.run, e] at r; have := h.short r; omega

theorem Comes.runs {X : L → St R → Step L R} {n t w w' l s f} (h : Comes call X n t w w' l s) (r : Runs call X (X l s) w' f) : Runs call X t w f :=
  let ⟨k, r⟩ := r; ⟨n + 1 + k, (h.run k).trans r⟩

theorem Comes.goto {X : L → St R → Step L R} : ∀ {n t w w' l s}, Comes call X n t w w' l s → ∀ {k w'' l' s'},
    Comes call X k (X l s) w' w'' l' s' → Comes call X (n + 1 + k) t w w'' l' s'
  | 0, _, _, _, _, _, h, k, _, _, _, g => by rw [show 0 + 1 + k = k + 1 by omega]; exact ⟨_, _, _, h, g⟩
  | n + 1, _, _, _, _, _, ⟨w1, l1, s1, e, h⟩, k, _, _, _, g => by
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by omega]; exact ⟨w1, l1, s1, e, h.goto g⟩

theorem Runs.eval {X : L → St R → Step L R} {t : Step L R} {w w' : σ} {l s f} (e : t.eval call w = .inl (w', l, s)) (r : Runs call X (X l s) w' f) :
    Runs call X t w f := Comes.runs (n := 0) e r

/- From here the versions make the same step, or come to the same place again, or end alike. -/
inductive Meet (call : World σ) (X Y : L → St R → Step L R) (I : L → St R → Prop) (l : L) (s : St R) (w : σ) : Prop where
  | same (e : X l s = Y l s) (h : ∀ w' l' s', (X l s).eval call w = .inl (w', l', s') → I l' s')
  | again {n k w' l' s'} (x : Comes call X n (X l s) w w' l' s') (y : Comes call Y k (Y l s) w w' l' s') (h : I l' s')
  | done {f} (x : Runs call X (X l s) w f) (y : Runs call Y (Y l s) w f)

theorem Meet.symm {X Y : L → St R → Step L R} {I l s} {w : σ} : Meet call X Y I l s w → Meet call Y X I l s w
  | .same e h => .same e.symm (e ▸ h)
  | .again x y h => .again y x h
  | .done x y => .done y x

theorem Runs.unique {X : L → St R → Step L R} {t : Step L R} {w : σ} {f g} : Runs call X t w f → Runs call X t w g → f = g
  | ⟨n, a⟩, ⟨k, b⟩ => by
    have a := run_more (k := k) a; have b := run_more (k := n) b
    rw [Nat.add_comm] at b; exact Option.some.inj (a.symm.trans b)

theorem half {X Y : L → St R → Step L R} {I : L → St R → Prop} (h : ∀ w l s, I l s → Meet call X Y I l s w) (n : Nat) :
    ∀ {t w f}, (∀ w' l s, t.eval call w = .inl (w', l, s) → I l s) → run call X n t w = some f → Runs call Y t w f := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t w f ht r
    match n with
    | 0 => simp [run] at r
    | n + 1 =>
      simp only [run] at r
      split at r
      · rename_i g e; exact ⟨1, by simpa [run, e] using r⟩
      · rename_i w1 l s e
        cases h w1 l s (ht _ _ _ e) with
        | same eq hi => exact Runs.eval e (eq ▸ ih n (by omega) hi r)
        | done x y => exact Runs.eval e (Runs.unique x ⟨n, r⟩ ▸ y)
        | @again a b w' l' s' x y hi =>
          have := x.short r
          obtain ⟨k, rfl⟩ : ∃ k, n = a + 1 + k := ⟨n - (a + 1), by omega⟩
          rw [x.run k] at r
          have r : run call X (k + 1) (.goto l' s') w' = some f := r
          have := ih (k + 1) (by omega) (t := .goto l' s') (by rintro _ _ _ ⟨⟩; exact hi) r
          obtain ⟨j, q⟩ := this
          match j with
          | 0 => simp [run] at q
          | j + 1 => exact Runs.eval e (y.runs ⟨j, q⟩)

theorem twins {X Y : L → St R → Step L R} (I : L → St R → Prop) (h : ∀ w l s, I l s → Meet call X Y I l s w) {t : Step L R} {w : σ}
    (ht : ∀ w' l s, t.eval call w = .inl (w', l, s) → I l s) (f : Final σ L R) : Runs call X t w f ↔ Runs call Y t w f :=
  ⟨fun ⟨_, r⟩ => half h _ ht r, fun ⟨_, r⟩ => half (fun w l s i => (h w l s i).symm) _ ht r⟩

end Rt

/-! `Leads` through the shapes a block has. `leads` leaves the jumps with a claim that is not trivial. -/
namespace Rt
variable {σ L R : Type} {call : World σ} {I : σ → L → St R → Prop} {Q : Final σ L R → Prop} {w : σ}
theorem leads_ite {p : Prop} [Decidable p] {a b : Step L R} (x : p → Leads call I Q a w) (y : ¬p → Leads call I Q b w) :
    Leads call I Q (if p then a else b) w := by
  split
  · exact x ‹_›
  · exact y ‹_›
theorem leads_any {f c m pad} {k : Ctx → Mem → V128 → Step L R} (hk : ∀ w c m v, Leads call I Q (k c m v) w)
    (hp : ∀ w c m, Leads call I Q (pad c m) w) (hq : Q .trap) : Leads call I Q (.call f c m pad k) w := by
  unfold Leads; simp only [Step.eval]
  cases call w f c m
  · exact hk _ _ _ _
  · exact hp _ _ _
  · exact hq
theorem Leads.next {t : Step L R} (h : Leads call I Q t w) {w' l s} (e : t.eval call w = .inl (w', l, s)) : I w' l s := by
  unfold Leads at h; rw [e] at h; exact h
theorem leads_at {J : L → R → Prop} {l : L} {c m r} (h : J l r) : Leads call (fun _ l s => J l s.r) Q (.goto l ⟨c, m, r⟩) w := h
theorem leads_tail {f c m} (h : ∀ g, Q g) : Leads call I Q (.tail f c m : Step L R) w := h _
theorem leads_throw {c m} (h : ∀ g, Q g) : Leads call I Q (.throw c m : Step L R) w := h _
theorem leads_trap (h : Q .trap) : Leads call I Q (.trap : Step L R) w := h
macro "leads_step" : tactic => `(tactic| first
  | refine leads_ite (fun _ => ?_) (fun _ => ?_)
  | refine leads_at ?_
  | refine leads_goto ?_
  | refine leads_any (fun _ _ _ _ => ?_) (fun _ _ _ => ?_) trivial
  | exact leads_ret trivial | exact leads_trap trivial | exact leads_throw (fun _ => trivial) | exact leads_tail (fun _ => trivial))
-- only the first step opens the block, none looks into a condition
macro "leads" : tactic => `(tactic| (leads_step <;> repeat' with_reducible leads_step))
end Rt

/-! Differences of addresses as numbers -/
namespace Rt
theorem mem_ext {a b : Mem} (h : a.pages = b.pages) (k : ∀ p, a.byte p = b.byte p) : a = b := by
  obtain ⟨x, y⟩ := a; obtain ⟨u, v⟩ := b; dsimp only at h k; subst h; rw [show x = u from funext k]
theorem sub_lt {b f : U64} (h : b.toNat < f.toNat) : (b - f).toNat = 2 ^ 64 - f.toNat + b.toNat := by
  rw [BitVec.toNat_sub]; exact Nat.mod_eq_of_lt (by omega)
theorem sub_ge {b f : U64} (h : f.toNat ≤ b.toNat) : (b - f).toNat = b.toNat - f.toNat := BitVec.toNat_sub_of_le h
theorem add_nat {a k : U64} (h : a.toNat + k.toNat < 2 ^ 64) : (a + k).toNat = a.toNat + k.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
theorem apart_nat {b f : U64} {k n : Nat} (h : b.toNat + k ≤ f.toNat ∨ f.toNat + n ≤ b.toNat ∧ b.toNat + k ≤ 2 ^ 64) (hf : f.toNat + n ≤ 2 ^ 64) (hk : 0 < k) : Apart b k f n := by
  rcases h with h | h
  · have := sub_lt (b := b) (f := f) (by omega); exact ⟨by omega, by omega⟩
  · have := sub_ge (b := b) (f := f) (by omega); exact ⟨by omega, by omega⟩
end Rt

/-! Both versions at one state before blocks of equal text -/
namespace Rt
variable {σ L R : Type} {call : World σ} {X Y : L → St R → Step L R} {I : L → St R → Prop} {w : σ}
theorem Comes.of_eval {t t' : Step L R} {w0 w' : σ} {l s} (e : t.eval call w0 = t'.eval call w) : ∀ {a}, Comes call X a t' w w' l s → Comes call X a t w0 w' l s
  | 0, h => e.trans h
  | _ + 1, ⟨w1, l1, s1, g, h⟩ => ⟨w1, l1, s1, e.trans g, h⟩
theorem meet_tail {a b : Nat} {l lx ly : L} {s z : St R} (x : Comes call X a (X l s) w w lx z) (y : Comes call Y b (Y l s) w w ly z) (e : X lx z = Y ly z)
    (k : Leads call (fun _ => I) (fun _ => True) (X lx z) w) : Meet call X Y I l s w := by
  cases h : (X lx z).eval call w with
  | inr f => exact .done (x.runs (Runs.now h)) (y.runs (Runs.now (e ▸ h)))
  | inl q => obtain ⟨w', l', s'⟩ := q; exact .again (x.goto (k := 0) h) (y.goto (k := 0) (e ▸ h)) (k.next h)
theorem meet_here {b : Nat} {l ly : L} {s : St R} (y : Comes call Y b (Y l s) w w ly s) (e : X l s = Y ly s)
    (k : Leads call (fun _ => I) (fun _ => True) (X l s) w) : Meet call X Y I l s w := by
  cases h : (X l s).eval call w with
  | inr f => exact .done (Runs.now h) (y.runs (Runs.now (e ▸ h)))
  | inl q => obtain ⟨w', l', s'⟩ := q; exact .again (n := 0) h (y.goto (k := 0) (e ▸ h)) (k.next h)

theorem goto_ite {p : Prop} [Decidable p] {a b : Step L R} {P : L → St R → Prop} (x : ∃ l z, a = .goto l z ∧ P l z) (y : ∃ l z, b = .goto l z ∧ P l z) :
    ∃ l z, (if p then a else b) = .goto l z ∧ P l z := by split <;> assumption

-- the first number with a property
theorem least (p : Nat → Prop) (k : Nat) : p k → ∃ n, n ≤ k ∧ p n ∧ ∀ j, j < n → ¬p j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    by_cases g : ∃ j, j < k ∧ p j
    · obtain ⟨j, a, b⟩ := g; obtain ⟨n, c, d⟩ := ih j a b; exact ⟨n, by omega, d⟩
    · exact ⟨k, Nat.le_refl _, h, fun j a b => g ⟨j, a, b⟩⟩
end Rt

namespace Rt
-- the size a guard reads: what there is, up to the limit of the engine
theorem size_le (m : Mem) : m.size.toNat ≤ m.pages.toNat ∧ m.size.toNat ≤ 2 ^ 48 ∧ (wide = false → m.size.toNat ≤ 65536) := by
  unfold Mem.size
  cases wide <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> rename_i u <;> simp [BitVec.ult] at u ⊢ <;> omega

-- an address below the size that a guard has read is inside the memory of either width
theorem in_size {m : Mem} {a : U64} {k n : Nat} (h : a.toNat + k + n ≤ m.size.toNat * 65536) (hn : 0 < n) : inside m a k n = true ∧ at' a = a := by
  have s := size_le m
  have e : at' a = a := by
    unfold at'
    cases w : wide <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    have := s.2.2 w
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show 0xffffffff % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [inside, e, decide_eq_true_eq]; exact Nat.le_trans h (Nat.mul_le_mul_right _ s.1), e⟩
theorem near {m : Mem} {a : U64} {k n : Nat} (h : a.toNat + k + n ≤ (m.size <<< 16).toNat) (hn : 0 < n) : inside m a k n = true ∧ at' a = a :=
  in_size (Nat.le_trans h (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_le _ _)) hn

-- a byte's place in a store at a constant distance
theorem within (p s k : U64) (n : Nat) (h : k.toNat + n ≤ 2 ^ 64) : (p - (s + k)).toNat < n ↔ k.toNat ≤ (p - s).toNat ∧ (p - s).toNat < k.toNat + n := by
  rw [show p - (s + k) = p - s - k by bv_omega]
  generalize p - s = q
  have hq := q.isLt; have hk := k.isLt
  by_cases c : k.toNat ≤ q.toNat
  · rw [show (q - k).toNat = q.toNat - k.toNat by bv_omega]; omega
  · rw [show (q - k).toNat = 2 ^ 64 + q.toNat - k.toNat by bv_omega]; omega
end Rt
