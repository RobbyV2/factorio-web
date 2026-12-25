prelude
import Number
import Helper
import Group
/- A group agrees with the instructions it stands for, for every list, every set of tests and every NaN the engine picks. -/
namespace Group
open Rt
variable {w : Nat}

theorem set_ite {α : Type} (r : Nat → α) (d : Nat) (v : α) (i : Nat) : set r d v i = if i = d then v else r i := by
  unfold set; by_cases h : i = d <;> simp [h]

theorem fns64_eq : fns64 = fns Fmt.D := by
  unfold fns64 fns; congr 1 <;> funext op <;> cases op <;> rfl
theorem fns32_eq : fns32 = fns Fmt.S := by
  unfold fns32 fns; congr 1 <;> funext op <;> cases op <;> rfl

section
variable {f} (g : Arm.Good f)
include g

theorem inf_sign : f.inf < f.sign := by
  have ⟨_, _, e, s, i, _⟩ := Arm.pow_facts g
  rw [i, s, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem signed_number (s : Bool) {x : Nat} (h : x ≤ f.inf) : f.isNaN (f.signed s x) = false ∧ f.signed s x < 2 * f.sign := by
  have := inf_sign g
  have m : f.mag (f.signed s x) = x := by
    unfold Fmt.mag Fmt.signed; split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [Fmt.isNaN, m]; simpa using h, by unfold Fmt.signed; split <;> omega⟩

theorem round_number (s : Bool) (m : Nat) (e : Int) : f.isNaN (f.round s m e) = false ∧ f.round s m e < 2 * f.sign := by
  unfold Fmt.round; split
  · exact signed_number g s (Nat.zero_le _)
  · exact signed_number g s (Nat.min_le_left _ _)

theorem sum_number (s : Bool) (a : Nat) (e : Int) (t : Bool) (b : Nat) (k : Int) :
    f.isNaN (f.sum s a e t b k) = false ∧ f.sum s a e t b k < 2 * f.sign := by
  unfold Fmt.sum; dsimp only
  generalize (_ : Int) + _ = r
  split
  · exact signed_number g _ (Nat.zero_le _)
  · exact round_number g _ _ _

theorem add_number {a b v : Nat} (ha : a < 2 * f.sign) (hb : b < 2 * f.sign) (h : f.add? a b = some v) :
    f.isNaN v = false ∧ v < 2 * f.sign ∧ f.isNaN a = false ∧ f.isNaN b = false := by
  unfold Fmt.add? at h
  cases na : f.isNaN a <;> cases nb : f.isNaN b <;> simp only [na, nb, Bool.or_true, Bool.or_false, Bool.true_or, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq] at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨na, ha, rfl, rfl⟩
  · split at h
    · cases h; exact ⟨nb, hb, rfl, rfl⟩
    · cases h; have := sum_number g (f.neg a) (f.sig a) (f.ex a) (f.neg b) (f.sig b) (f.ex b); exact ⟨this.1, this.2, rfl, rfl⟩

theorem negate_lt {b : Nat} (hb : b < 2 * f.sign) : f.negate b < 2 * f.sign := by
  have ⟨_, _, _, s, _⟩ := Arm.pow_facts g
  have e : 2 * f.sign = 2 ^ (f.man + f.exp + 1) := by rw [s, ← Nat.pow_add, ← Nat.pow_succ']
  unfold Fmt.negate; rw [e] at hb ⊢
  refine Nat.xor_lt_two_pow hb ?_
  rw [s, ← Nat.pow_add]; exact Nat.pow_lt_pow_succ (by decide)

theorem number {op : Op} {a b v : Nat} (ha : a < 2 * f.sign) (hb : b < 2 * f.sign) (h : op.number f a b = some v) :
    f.isNaN v = false ∧ v < 2 * f.sign ∧ f.isNaN a = false ∧ f.isNaN b = false := by
  cases op
  · exact add_number g ha hb h
  · simp only [Op.number, Fmt.sub?] at h
    cases nb : f.isNaN b <;> simp only [nb, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    have := add_number g ha (negate_lt g hb) h
    exact ⟨this.1, this.2.1, this.2.2.1, rfl⟩
  · simp only [Op.number, Fmt.mul?] at h
    cases na : f.isNaN a <;> cases nb : f.isNaN b <;> simp only [na, nb, Bool.or_true, Bool.or_false, Bool.true_or, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    split at h
    · split at h
      · cases h
      · cases h; have := signed_number g (f.neg a != f.neg b) (Nat.le_refl f.inf); exact ⟨this.1, this.2, rfl, rfl⟩
    · cases h; have := round_number g (f.neg a != f.neg b) (f.sig a * f.sig b) (f.ex a + f.ex b); exact ⟨this.1, this.2, rfl, rfl⟩
  · simp only [Op.number, Fmt.div?] at h
    cases na : f.isNaN a <;> cases nb : f.isNaN b <;> simp only [na, nb, Bool.or_true, Bool.or_false, Bool.true_or, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq, Bool.false_or] at h
    split at h
    · cases h
    · split at h
      · cases h; have := signed_number g (f.neg a != f.neg b) (Nat.le_refl f.inf); exact ⟨this.1, this.2, rfl, rfl⟩
      · split at h
        · cases h; have := signed_number g (f.neg a != f.neg b) (Nat.zero_le f.inf); exact ⟨this.1, this.2, rfl, rfl⟩
        · cases h; have := round_number g (f.neg a != f.neg b); exact ⟨(this _ _).1, (this _ _).2, rfl, rfl⟩

omit g in
theorem self_eq (x : Nat) : f.eq x x = !f.isNaN x := by unfold Fmt.eq; cases f.isNaN x <;> simp

omit g in
theorem passes_cons (i : Item) (rest : List Item) (r : Regs w) (b : Option Bool) (h : passes (fns f) (i :: rest) r b = true) :
    (i.tested = false ∨ f.isNaN (plain f i.op (r i.x) (r i.y)).toNat = false) ∧
      ∃ b', passes (fns f) rest (set r i.d (plain f i.op (r i.x) (r i.y))) b' = true := by
  refine ⟨?_, _, h⟩
  have keep : ∀ (o : Fns w) (l : List Item) (r : Regs w), passes o l r (some false) = false := by
    intro o l; induction l with
    | nil => intro r; rfl
    | cons j l ih => intro r; simp only [passes, Bool.false_and]; split <;> exact ih _
  cases t : i.tested
  · exact .inl rfl
  · refine .inr ?_
    cases n : f.isNaN (plain f i.op (r i.x) (r i.y)).toNat
    · rfl
    · simp only [passes, fns, t, ite_true, self_eq, n, Bool.not_true] at h
      cases b <;> simp only [Bool.and_false, keep] at h <;> cases h

-- what one operation makes of operands of w bits
variable (hw : 2 ^ w = 2 * f.sign)
include hw

theorem bits_lt (x : BitVec w) : x.toNat < 2 * f.sign := hw ▸ x.isLt

omit hw in
theorem mag_or (x y : Nat) : f.mag (x ||| y) = f.mag x ||| f.mag y := by
  have ⟨_, _, _, s, _⟩ := Arm.pow_facts g
  unfold Fmt.mag; rw [s, ← Nat.pow_add, Nat.or_mod_two_pow]

omit hw in
theorem or_lt {x y : Nat} (hx : x < 2 * f.sign) (hy : y < 2 * f.sign) : x ||| y < 2 * f.sign := by
  have ⟨_, _, _, s, _⟩ := Arm.pow_facts g
  have e : 2 * f.sign = 2 ^ (f.man + f.exp + 1) := by rw [s, ← Nat.pow_add, ← Nat.pow_succ']
  rw [e] at hx hy ⊢; exact Nat.or_lt_two_pow hx hy

omit hw in
theorem quiet_facts : f.quiet < f.sign ∧ f.inf < f.inf ||| f.quiet := by
  have ⟨m, p, e, s, i, q⟩ := Arm.pow_facts g
  have b : f.inf.testBit (f.man - 1) = false := by
    rw [i, m, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ p]; simp
  constructor
  · rw [q, s, m, Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ 2 * 2 ^ f.exp by omega))
  · rw [q, Arm.or_bit b]; omega

omit hw in
theorem quieted {z : Nat} (h : z < 2 * f.sign) (n : f.inf ≤ f.mag z) : f.isNaN (z ||| f.quiet) = true ∧ z ||| f.quiet < 2 * f.sign := by
  have ⟨q, i⟩ := quiet_facts g
  refine ⟨?_, or_lt g h (by omega)⟩
  rw [Fmt.isNaN, mag_or g, show f.mag f.quiet = f.quiet from Nat.mod_eq_of_lt q, decide_eq_true_eq]
  rcases Nat.lt_or_eq_of_le n with l | e
  · exact Nat.lt_of_lt_of_le l Nat.left_le_or
  · rw [← e]; exact i

omit hw in
theorem engine_nan (k a b : Nat) : f.isNaN (Fmt.engine k a b % (2 * f.sign) ||| f.default) = true ∧
    (Fmt.engine k a b % (2 * f.sign) ||| f.default) < 2 * f.sign := by
  have s := inf_sign g
  rw [Fmt.default, ← Nat.or_assoc]
  have l := or_lt g (Nat.mod_lt (Fmt.engine k a b) (show 0 < 2 * f.sign by omega)) (show f.inf < 2 * f.sign by omega)
  refine quieted g l ?_
  rw [mag_or g, show f.mag f.inf = f.inf from Nat.mod_eq_of_lt s]; exact Nat.right_le_or

omit hw in
theorem nan_nan (a b : Nat) (ha : a < 2 * f.sign) (hb : b < 2 * f.sign) :
    f.isNaN (f.nan a b b) = true ∧ f.nan a b b < 2 * f.sign := by
  have s := inf_sign g
  have n : ∀ x, f.isNaN x = true → f.inf ≤ f.mag x := by intro x h; rw [Fmt.isNaN, decide_eq_true_eq] at h; omega
  have sn : ∀ x, f.snan x = true → f.inf ≤ f.mag x := by
    intro x h; rw [Fmt.snan, Bool.and_eq_true] at h; exact n x h.1
  unfold Fmt.nan
  split
  · exact quieted g ha (sn _ (by assumption))
  · split
    · exact quieted g hb (sn _ (by assumption))
    · split
      · exact quieted g ha (n _ (by assumption))
      · split
        · exact quieted g hb (n _ (by assumption))
        · exact quieted g (by omega) (Nat.le_of_eq (Nat.mod_eq_of_lt s).symm)

theorem op_cases (op : Op) (a b : BitVec w) :
    (plain f op a b = exact f op a b ∧ f.isNaN (exact f op a b).toNat = false ∧ f.isNaN a.toNat = false ∧ f.isNaN b.toNat = false) ∨
    (f.isNaN (plain f op a b).toNat = true ∧ f.isNaN (exact f op a b).toNat = true) := by
  have la := bits_lt g hw a; have lb := bits_lt g hw b
  unfold plain exact lift2
  cases h : op.number f a.toNat b.toNat with
  | some v =>
    have ⟨n, l, na, nb⟩ := number g la lb h
    refine .inl ⟨by simp only [Fmt.plain, Fmt.orNaN, h], ?_, na, nb⟩
    simp only [Fmt.orNaN, BitVec.toNat_ofNat, h]; rw [Nat.mod_eq_of_lt (hw ▸ l)]; exact n
  | none =>
    have e := engine_nan g op.index a.toNat b.toNat; have n := nan_nan g a.toNat b.toNat la lb
    refine .inr ⟨?_, ?_⟩
    · simp only [Fmt.plain, Fmt.orNaN, h, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (hw ▸ e.2)]; exact e.1
    · simp only [Fmt.orNaN, h, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (hw ▸ n.2)]; exact n.1

-- a NaN operand makes a NaN
theorem propagates (op : Op) (a b : BitVec w) (h : f.isNaN a.toNat = true ∨ f.isNaN b.toNat = true) :
    f.isNaN (plain f op a b).toNat = true ∧ f.isNaN (exact f op a b).toNat = true := by
  rcases op_cases g hw op a b with ⟨_, _, na, nb⟩ | r
  · rw [na, nb] at h; simp at h
  · exact r

theorem near_num {s : Bool} {x y : BitVec w} (h : Near f s x y) (n : f.isNaN x.toNat = false) : x = y := by
  rcases h with h | ⟨_, h, _⟩
  · exact h
  · rw [n] at h; cases h

omit g hw in
theorem near_exact {x y : BitVec w} (h : Near f false x y) : x = y := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · cases h

omit g hw in
theorem set_near {s : Nat → Bool} {c a : Regs w} (h : ∀ r, Near f (s r) (c r) (a r)) (d : Nat) {t : Bool} {x y : BitVec w}
    (n : Near f t x y) : ∀ r, Near f (set s d t r) (set c d x r) (set a d y r) := by
  intro r; simp only [set_ite]; split
  · exact n
  · exact h r

-- one operation on registers that agree
theorem step_near {s : Nat → Bool} {c a : Regs w} (h : ∀ r, Near f (s r) (c r) (a r)) (i : Item) (o : BitVec w)
    (ho : o = plain f i.op (c i.x) (c i.y) ∨ o = exact f i.op (c i.x) (c i.y)) : Near f true o (exact f i.op (a i.x) (a i.y)) := by
  by_cases n : f.isNaN (c i.x).toNat = true ∨ f.isNaN (c i.y).toNat = true
  · have m : f.isNaN (a i.x).toNat = true ∨ f.isNaN (a i.y).toNat = true := by
      rcases n with n | n
      · rcases h i.x with e | e
        · exact .inl (e ▸ n)
        · exact .inl e.2.2
      · rcases h i.y with e | e
        · exact .inr (e ▸ n)
        · exact .inr e.2.2
    refine .inr ⟨rfl, ?_, (propagates g hw i.op _ _ m).2⟩
    rcases ho with ho | ho <;> rw [ho]
    · exact (propagates g hw i.op _ _ n).1
    · exact (propagates g hw i.op _ _ n).2
  · have nx : f.isNaN (c i.x).toNat = false := by cases e : f.isNaN (c i.x).toNat <;> simp_all
    have ny : f.isNaN (c i.y).toNat = false := by cases e : f.isNaN (c i.y).toNat <;> simp_all
    rw [← near_num g hw (h i.x) nx, ← near_num g hw (h i.y) ny]
    rcases ho with ho | ho <;> rw [ho]
    · rcases op_cases g hw i.op (c i.x) (c i.y) with e | e
      · exact .inl e.1
      · exact .inr ⟨rfl, e.1, e.2⟩
    · exact .inl rfl

theorem caught_num : ∀ (l : List Item) (r : Regs w) (b : Option Bool) (d : Nat), passes (fns f) l r b = true → caught l d = true →
    f.isNaN (r d).toNat = false
  | [], _, _, _, _, h => by cases h
  | i :: rest, r, b, d, p, h => by
    obtain ⟨p1, b', p2⟩ := passes_cons i rest r b p
    simp only [caught, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨u, t⟩ | ⟨o, t⟩
    · have n : f.isNaN (plain f i.op (r i.x) (r i.y)).toNat = false := by
        rcases t with t | t
        · rcases p1 with q | q
          · rw [t] at q; cases q
          · exact q
        · have := caught_num rest _ b' i.d p2 t; simpa [set_ite] using this
      cases e : f.isNaN (r d).toNat
      · rfl
      · have := (propagates g hw i.op (r i.x) (r i.y) (by rcases u with u | u <;> subst u <;> simp [e])).1
        rw [n] at this; cases this
    · have := caught_num rest _ b' d p2 t
      simpa [set_ite, Ne.symm o] using this

theorem fast_near : ∀ (l : List Item) (s : Nat → Bool) (b : Option Bool) (c a : Regs w), (∀ r, Near f (s r) (c r) (a r)) →
    passes (fns f) l c b = true → ∀ r, Near f (loose l s r) (run (plain f) l c r) (run (exact f) l a r)
  | [], _, _, _, _, h, _ => h
  | i :: rest, s, b, c, a, h, p => by
    obtain ⟨p1, b', p2⟩ := passes_cons i rest c b p
    refine fast_near rest _ b' _ _ (set_near h i.d ?_) p2
    have n := step_near g hw h i _ (.inl rfl)
    cases t : (i.tested || caught rest i.d) && !s i.x && !s i.y
    · exact n
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at t
      have m : f.isNaN (plain f i.op (c i.x) (c i.y)).toNat = false := by
        rcases t.1.1 with t | t
        · rcases p1 with q | q
          · rw [t] at q; cases q
          · exact q
        · have := caught_num g hw rest _ b' i.d p2 t; simpa [set_ite] using this
      exact .inl (near_num g hw n m)

theorem slow_near : ∀ (l : List Item) (s : Nat → Bool) (c a : Regs w), allowed l = true → (∀ r, Near f (s r) (c r) (a r)) →
    ∀ r, Near f (loose l s r) (slow (fns f) l c r) (run (exact f) l a r)
  | [], _, _, _, _, h => h
  | i :: rest, s, c, a, k, h => by
    simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at k
    refine slow_near rest _ _ _ k.2 (set_near h i.d ?_)
    cases t : (i.tested || caught rest i.d) && !s i.x && !s i.y
    · refine step_near g hw h i _ ?_
      cases i.raw
      · exact .inr rfl
      · exact .inl rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
      have x := h i.x; have y := h i.y
      rw [t.1.2] at x; rw [t.2] at y
      have w : i.raw = false := by cases e : i.raw <;> simp_all
      rw [w]; exact .inl (by rw [near_exact x, near_exact y]; rfl)

/- Whatever NaNs the engine makes: registers that agree before the group agree after it, up to the bits of a NaN only where
`loose` says so. With no test every register written is loose. -/
theorem group (l : List Item) (k : allowed l = true) (s : Nat → Bool) (c a : Regs w) (h : ∀ r, Near f (s r) (c r) (a r)) :
    ∀ r, Near f (loose l s r) (text (fns f) l c r) (run (exact f) l a r) := by
  unfold text; split
  · rename_i p; exact fast_near g hw l s none c a h p
  · exact slow_near g hw l s c a k h

theorem alike : Alike f w := by
  intro s t a a' b b' h h'
  have nan : ∀ {s : Bool} {x x' : BitVec w}, Near f s x x' → x = x' ∨ f.isNaN x.toNat = true ∧ f.isNaN x'.toNat = true := fun h => h.imp id And.right
  refine ⟨fun k => ?_, fun lo hi => ⟨?_, fun k => ?_⟩⟩
  · rcases nan h with h | ⟨h1, h2⟩ <;> rcases nan h' with h' | ⟨h3, h4⟩ <;> simp_all [cfcmp, Fmt.eq, Fmt.lt, Fmt.le]
  · rcases nan h with h | ⟨h1, h2⟩
    · rw [h]
    · simp only [Fmt.toInt, h1, h2, ite_true]
  · rcases nan h with h | ⟨h1, h2⟩
    · rw [h]
    · simp only [Fmt.toInt, (propagates g hw .mul a k (.inl h1)).1, (propagates g hw .mul a' k (.inl h2)).1, ite_true]
end

theorem run_kept {w : Nat} (g : Op → BitVec w → BitVec w → BitVec w) : ∀ (l : List Item) (r : Regs w) (i : Nat), writes l i = false → run g l r i = r i
  | [], _, _, _ => rfl
  | j :: rest, r, i, h => by
    simp only [writes, List.any_cons, Bool.or_eq_false_iff] at h
    have n : i ≠ j.d := fun e => by subst e; simp at h
    rw [run, run_kept g rest _ i h.2, set_ite]; exact if_neg n

theorem slow_kept {w : Nat} (o : Fns w) : ∀ (l : List Item) (r : Regs w) (i : Nat), writes l i = false → slow o l r i = r i
  | [], _, _, _ => rfl
  | j :: rest, r, i, h => by
    simp only [writes, List.any_cons, Bool.or_eq_false_iff] at h
    have n : i ≠ j.d := fun e => by subst e; simp at h
    rw [slow, slow_kept o rest _ i h.2, set_ite]; exact if_neg n

theorem put64_reg : ∀ (ds : List Nat) (g : Regs 64) (c : Bank) (i : Nat), put64 ds g c i = if i ∈ ds then of64 (g i) 0#64 else c i
  | [], _, _, _ => by simp [put64]
  | d :: ds, g, c, i => by
    rw [put64, put64_reg ds g _ i, set_ite]
    by_cases a : i ∈ ds
    · simp [a]
    · by_cases e : i = d <;> simp [a, e]
theorem put32_reg : ∀ (ds : List Nat) (g : Regs 32) (c : Bank) (i : Nat), put32 ds g c i = if i ∈ ds then of32 (g i) 0#32 0#32 0#32 else c i
  | [], _, _, _ => by simp [put32]
  | d :: ds, g, c, i => by
    rw [put32, put32_reg ds g _ i, set_ite]
    by_cases a : i ∈ ds
    · simp [a]
    · by_cases e : i = d <;> simp [a, e]

-- from the tie of the text to its list
theorem agree64 {group : Bank → Bank} {l : List Item} {ds : List Nat} (tie : ∀ c, group c = put64 ds (text fns64 l (low64 c)) c)
    (all : ∀ i < 32, writes l i = decide (i ∈ ds)) (ok : allowed l = true) : Agrees64 group l := by
  intro s c a h i hi
  have g := Group.group (⟨by decide, by decide⟩ : Arm.Good Fmt.D) (by decide) l ok s (low64 c) a h i
  rw [← fns64_eq] at g
  have e : low64 (group c) i = text fns64 l (low64 c) i := by
    rw [tie]; unfold low64 at *
    rw [put64_reg]
    by_cases m : i ∈ ds
    · rw [if_pos m, low_half]
    · have k : writes l i = false := by rw [all i hi]; simpa using m
      rw [if_neg m]; unfold text; split
      · rw [run_kept _ _ _ _ k]
      · rw [slow_kept _ _ _ _ k]
  refine ⟨by rw [e]; exact g, ?_⟩
  rw [e, all i hi, tie, put64_reg]
  by_cases m : i ∈ ds <;> simp [m]
-- from the tie of the text to its list
theorem agree32 {group : Bank → Bank} {l : List Item} {ds : List Nat} (tie : ∀ c, group c = put32 ds (text fns32 l (low32 c)) c)
    (all : ∀ i < 32, writes l i = decide (i ∈ ds)) (ok : allowed l = true) : Agrees32 group l := by
  intro s c a h i hi
  have g := Group.group (⟨by decide, by decide⟩ : Arm.Good Fmt.S) (by decide) l ok s (low32 c) a h i
  rw [← fns32_eq] at g
  have e : low32 (group c) i = text fns32 l (low32 c) i := by
    rw [tie]; unfold low32 at *
    rw [put32_reg]
    by_cases m : i ∈ ds
    · rw [if_pos m, low_lane]
    · have k : writes l i = false := by rw [all i hi]; simpa using m
      rw [if_neg m]; unfold text; split
      · rw [run_kept _ _ _ _ k]
      · rw [slow_kept _ _ _ _ k]
  refine ⟨by rw [e]; exact g, ?_⟩
  rw [e, all i hi, tie, put32_reg]
  by_cases m : i ∈ ds <;> simp [m]

/-! The tie of a group's text to its list: the same operations in the same order, behind the same tests. Each step is a rule for `simp`. -/
section
variable {w : Nat} (o : Fns w) (g : Op → BitVec w → BitVec w → BitVec w) (i : Op) (d x y : Nat) (l : List Item) (r : Regs w) (b z : Bool)
theorem run_end : run g [] r = r := rfl
theorem run_step (t : Bool) : run g (⟨i, d, x, y, t, z⟩ :: l) r = run g l (set r d (g i (r x) (r y))) := rfl
theorem slow_end : slow o [] r = r := rfl
theorem slow_plain (t : Bool) : slow o (⟨i, d, x, y, t, true⟩ :: l) r = slow o l (set r d (o.plain i (r x) (r y))) := rfl
theorem slow_exact (t : Bool) : slow o (⟨i, d, x, y, t, false⟩ :: l) r = slow o l (set r d (o.exact i (r x) (r y))) := rfl
theorem pass_none : passes o [] r none = true := rfl
theorem pass_end : passes o [] r (some b) = b := rfl
theorem pass_step (u : Option Bool) : passes o (⟨i, d, x, y, false, z⟩ :: l) r u = passes o l (set r d (o.plain i (r x) (r y))) u := rfl
theorem pass_first : passes o (⟨i, d, x, y, true, z⟩ :: l) r none =
    passes o l (set r d (o.plain i (r x) (r y))) (some (o.same (o.plain i (r x) (r y)))) := rfl
theorem pass_next : passes o (⟨i, d, x, y, true, z⟩ :: l) r (some b) =
    passes o l (set r d (o.plain i (r x) (r y))) (some (b && o.same (o.plain i (r x) (r y)))) := rfl
theorem set_at {α : Type} (r : Nat → α) (d : Nat) (v : α) (n : Nat) : set r d v n = bif n == d then v else r n := rfl
end
theorem at64 (c : Bank) (i : Nat) : low64 c i = lane 64 (c i) 0 := rfl
theorem at32 (c : Bank) (i : Nat) : low32 c i = lane 32 (c i) 0 := rfl
-- both sides decide by the same test
theorem put64_text (o : Fns 64) (ds : List Nat) (l : List Item) (r : Regs 64) (c : Bank) :
    put64 ds (text o l r) c = if passes o l r none then put64 ds (run o.plain l r) c else put64 ds (slow o l r) c := by
  unfold text; split <;> rfl
theorem put32_text (o : Fns 32) (ds : List Nat) (l : List Item) (r : Regs 32) (c : Bank) :
    put32 ds (text o l r) c = if passes o l r none then put32 ds (run o.plain l r) c else put32 ds (slow o l r) c := by
  unfold text; split <;> rfl
theorem sides {α : Type} {t : Bool} {f : α → Bank} {a b : α} {x y : Bank} (h : f a = x) (g : f b = y) :
    f (if t then a else b) = if t then x else y := by cases t <;> assumption
-- a register held as a scalar has its own `if`
theorem either {t : Bool} {z x y : Bank} (h : t = true → z = x) (g : t = false → z = y) : z = if t then x else y := by cases t <;> simp_all
macro "tie" group:ident f:ident g:ident l:ident : tactic => `(tactic| (
  intro c
  simp only [$g:ident, $group:ident, $l:ident, Rt.pick, put64_text, put32_text, pass_none, pass_end, pass_step, pass_first, pass_next, set_at,
    fns64, fns32, at64, at32, low_half, low_lane, Nat.reduceBEq, cond_true, cond_false, ite_true]
  try first
    | apply sides
    | (apply either <;> intro h <;> simp only [h, ite_true, ite_false, Bool.false_eq_true])
  all_goals dsimp only [$f:ident, put64, put32, run_end, run_step, slow_end, slow_plain, slow_exact, set_at, fns64, fns32, at64, at32, Nat.reduceBEq, cond_true, cond_false]))
end Group
