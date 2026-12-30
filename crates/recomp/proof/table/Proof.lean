prelude
import Expected
import Anneal.LoopInv
import Anneal.InitLemmas
import Search

noncomputable section
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.NatBitwise Anneal.LoopInv Anneal.InitLemmas Spec

private def mix (a : Nat) := (a / 4 * 2654435761) % 2^32
private def place (h m : Nat) := Nat.land h m
private def high (h k : Nat) := h / 2^k

private theorem reduce (a b m : Nat) : (a % m + b) % m = (a + b) % m := by
  have eq : a + b = a % m + b + m * (a / m) := by
    rw [Nat.add_right_comm,Nat.mod_add_div]
  rw [eq,Nat.add_mul_mod_self_left]

-- One complete traversal reaches every cell, even across the wrap to zero.
private theorem cycle {advance : Map} {count start : Nat}
    (step : ∀ i, i < count → advance i = (i+1) % count) (valid : start < count) :
    (∀ n, probe advance start n < count) ∧
    (∀ i, i < count → ∃ n, n < count ∧ probe advance start n = i) := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) valid
  have atStep (n : Nat) : probe advance start n = (start+n) % count := by
    induction n with
    | zero => exact (Nat.mod_eq_of_lt valid).symm
    | succ n ih =>
      change advance (probe advance start n) = _
      rw [ih,step _ (Nat.mod_lt _ pos),reduce,Nat.add_assoc]
  constructor
  · intro n
    rw [atStep]
    exact Nat.mod_lt _ pos
  · intro i validCell
    refine ⟨(count-start+i) % count,Nat.mod_lt _ pos,?_⟩
    rw [atStep,Nat.add_comm start,reduce,Nat.add_comm _ start,← Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt valid),Nat.add_mod_left,Nat.mod_eq_of_lt validCell]

private theorem scan (path keys : Map) (a count : Nat) :
    (∃ n, n < count ∧ stop path keys a n) ∨
    (∀ j, j < count → keys (path j) ≠ a ∧ keys (path j) ≠ 0) := by
  induction count with
  | zero => exact .inr (fun j h => (Nat.not_lt_zero j h).elim)
  | succ n ih =>
    cases ih with
    | inl done =>
      let ⟨i,lt,halt⟩ := done
      exact .inl ⟨i,Nat.lt_succ_of_le (Nat.le_of_lt lt),halt⟩
    | inr scanned =>
      cases Decidable.em (keys (path n) = a ∨ keys (path n) = 0) with
      | inl endAt => exact .inl ⟨n,Nat.lt_succ_self _,endAt,scanned⟩
      | inr more =>
        refine .inr (fun j lt => ?_)
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
        | inl eq => subst j; exact ⟨fun h => more (.inl h),fun h => more (.inr h)⟩
        | inr earlier => exact scanned j earlier

-- A live address stays reachable without passing an empty slot.
private def reachable (path : Binary) (target keys : Map) : Prop :=
  ∀ a, target a ≠ 0 → a ≠ 0 ∧ ∃ n, keys (path a n) = a ∧
    ∀ j, j < n → keys (path a j) ≠ 0

private theorem absent {path : Binary} {target keys : Map} {a n : Nat}
    (all : reachable path target keys) (halt : stop (path a) keys a n)
    (empty : keys (path a n) = 0) : target a = 0 := by
  apply Decidable.byContradiction
  intro live
  let ⟨nz,m,found,prior⟩ := all a live
  cases Nat.lt_or_ge n m with
  | inl earlier => exact prior n earlier empty
  | inr later =>
    cases Nat.eq_or_lt_of_le later with
    | inl eq => subst m; exact nz (found.symm.trans empty)
    | inr before => exact (halt.2 m before).1 found

private theorem invariant {path : Binary} {count : Nat} {target keys entries : Map}
    (table : Tested path count target keys entries) :
    (∀ i, i < count → (keys i ≠ 0 → keys i < 2^32) ∧
      (keys i ≠ 0 → entries i = target (keys i) ∧ target (keys i) ≠ 0)) ∧ reachable path target keys := by
  refine ⟨fun i lt => ⟨fun used => (table.finds i lt used).1,fun used => ?_⟩,fun a live => ?_⟩
  · let ⟨same,live⟩ := table.lists i lt used
    exact ⟨same,same ▸ live⟩
  · let ⟨i,lt,key,nz⟩ := table.rest a live
    subst a
    let ⟨_,n,halt,here⟩ := table.finds i lt nz
    exact ⟨nz,n,congrArg keys here,fun j before => (halt.2 j before).2⟩

private theorem dispatch {path : Binary} {target keys entries : Map} {count : Nat}
    (table : Tested path count target keys entries)
    (bounded : ∀ a, a < 2^32 → ∀ n, path a n < count)
    (terminates : ∀ a, a < 2^32 → ∀ x, ∃ n, n < count ∧ stop (path a) keys x n)
    (a : Nat) (ha : a < 2^64) : lookup path keys entries count a
      (if 0xffffffff00000000 ≤ a then a % 2^32 else target a) := by
  have cells := invariant table
  unfold lookup
  cases Nat.lt_or_ge a (2^32) with
  | inl fit =>
    have low := Nat.lt_trans fit (by decide : 2^32 < 0xffffffff00000000)
    have ordinary : ¬a / 2^32 ≠ 0 := fun ne => ne (Nat.div_eq_of_lt fit)
    rw [ite_eq_right ordinary,ite_eq_right (Nat.not_le_of_gt low)]
    dsimp only
    rw [Nat.mod_eq_of_lt fit]
    refine ⟨terminates a fit a,?_⟩
    intro n halt
    have here := (cells.1 _ (bounded a fit n)).2
    constructor
    · refine ⟨absent cells.2 halt,?_⟩
      intro none
      apply Decidable.byContradiction
      intro used
      have hit := halt.1.elim (fun eq => eq) (fun h => (used h).elim)
      have present := (here used).2
      rw [hit] at present
      exact present none
    · cases Nat.decEq (keys (path a n)) 0 with
      | isTrue empty => rw [ite_eq_left empty,absent cells.2 halt empty]
      | isFalse used =>
        have hit := halt.1.elim (fun eq => eq) (fun h => (used h).elim)
        rw [ite_eq_right used,(here used).1,hit]
  | inr wide =>
    have absent : target a = 0 := by
      apply Decidable.byContradiction
      intro live
      let ⟨i,lt,found,nz⟩ := table.rest a live
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ((cells.1 i lt).1 (found ▸ nz)) wide) found
    have nonzero : a / 2^32 ≠ 0 :=
      Nat.ne_of_gt (show 1 ≤ a / 2^32 from (Nat.le_div_iff_mul_le (by decide)).mpr wide)
    rw [ite_eq_left nonzero,absent]
    cases Nat.lt_or_ge a 0xffffffff00000000 with
    | inl other =>
      have small : a / 2^32 < 0xffffffff := (Nat.div_lt_iff_lt_mul (by decide)).mpr other
      rw [ite_eq_right (Nat.not_le_of_gt other),ite_eq_right (Nat.ne_of_lt small)]
    | inr callback =>
      have lo : 0xffffffff ≤ a / 2^32 := (Nat.le_div_iff_mul_le (by decide)).mpr callback
      have hi : a / 2^32 < 0x100000000 := (Nat.div_lt_iff_lt_mul (by decide)).mpr ha
      rw [ite_eq_left callback,ite_eq_left (Nat.le_antisymm (Nat.le_of_lt_succ hi) lo)]

private def equal (a pc : Nat) := a == pc

private theorem unique {path : Binary} {keys entries : Map} {count a f g : Nat}
    (left : lookup path keys entries count a f) (right : lookup path keys entries count a g) :
    f = g := by
  unfold lookup at left right
  cases Decidable.em (a / 2^32 ≠ 0) with
  | inl wide =>
    rw [ite_eq_left wide] at left right
    exact left.trans right.symm
  | inr small =>
    rw [ite_eq_right small] at left right
    let ⟨n,_,halt⟩ := left.1
    exact (left.2 n halt).2.symm.trans (right.2 n halt).2

private theorem guards {path : Binary} {target keys entries : Map} {count a : Nat}
    (table : Tested path count target keys entries) :
    preserves equal target a (if 0xffffffff00000000 ≤ a then a % 2^32 else target a) := by
  intro Action call trap fallback chain prior validChain
  induction chain with
  | nil => rfl
  | cons pair tail ih =>
    let ⟨pc,f⟩ := pair
    let ⟨entry,live,rest⟩ := validChain
    unfold promote
    cases Nat.decEq a pc with
    | isFalse miss =>
      rw [ite_eq_right (show ¬equal a pc = true from fun eq => miss (Nat.eq_of_beq_eq_true eq))]
      exact ih rest
    | isTrue hit =>
      subst pc
      let ⟨i,lt,found,nz⟩ := table.rest a (fun h => live (entry.symm.trans h))
      have guest := (table.finds i lt (found ▸ nz)).1
      rw [found] at guest
      have low := Nat.lt_trans guest (by decide : 2^32 < 0xffffffff00000000)
      rw [ite_eq_right (Nat.not_le_of_gt low),entry,ite_eq_right live] at prior
      rw [ite_eq_left (show equal a a = true from Nat.beq_refl a),prior]

private theorem exactLookup : correct mix place high equal := by
  intro k _ hi
  let count := 2^k
  let start := fun a => high (mix a) (32-k)
  let advance := fun i => place (i+1) (count-1)
  let path := fun a => probe advance (start a)
  have fit (a : Nat) : mix a < 2^32 := Nat.mod_lt _ (by decide)
  have bound (a : Nat) : start a < count := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    have size := nat_pow_add 2 (32-k) k
    rw [Nat.sub_add_cancel (Nat.le_of_lt hi)] at size
    rw [Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (fit a) (Nat.le_of_eq size)
  have step (i : Nat) (_ : i < count) : advance i = (i+1) % count :=
    land_two_pow_sub_one_eq_mod (i+1) k
  have small : count < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ hi)) (by decide : 2^31 < 2^32)
  refine ⟨fun i lt => ⟨Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) small,step i lt⟩,
    fun a _ => ⟨fit a,bound a,(cycle step (bound a)).1⟩,?_⟩
  intro target keys entries table
  let ⟨i,lt,free⟩ := table.free
  have terminates (a : Nat) (_ : a < 2^32) (x : Nat) :
      ∃ n, n < count ∧ stop (path a) keys x n := by
    cases scan (path a) keys x count with
    | inl done => exact done
    | inr full =>
      let ⟨j,before,visit⟩ := (cycle step (bound a)).2 i lt
      have used := (full j before).2
      exact (used ((congrArg keys visit).trans free)).elim
  intro a ha
  have ordinary := dispatch table (fun a _ => (cycle step (bound a)).1) terminates a ha
  refine ⟨ordinary,fun f looked => ?_⟩
  rw [unique looked ordinary]
  exact guards table

private theorem once {path keys : Map} {a n j : Nat} (h : stop path keys a n) (g : stop path keys a j) : n = j := by
  rcases Nat.lt_trichotomy n j with l | e | l
  · have := g.2 n l; exact (h.1.elim this.1 this.2).elim
  · exact e
  · have := h.2 j l; exact (g.1.elim this.1 this.2).elim

-- the text with 2^k rows
private def Says (k : Nat) : Prop :=
  4 ≤ k ∧ k < 32 ∧ (∀ i : BitVec 32, (i + 1#32 &&& BitVec.ofNat 32 (2^k-1)).toNat = Nat.land (i.toNat + 1) (2^k-1)) ∧
  (Find.nearBytes = 0 ∨ 2^k = 8 * Find.nearBytes) ∧
  (∀ {L R : Type} (b : Find.Border) (ret : Return L R) go s, Find.guest_find.entry_1 b ret go s =
    if Rt.guest_targets_address s.r.h = 0#32 then ret s.c s.m 0#64 else if Rt.guest_targets_address s.r.h = s.r.address then finish b (some s.r.h) s.c s.m ret (s.r.h.setWidth 64 + 1#64)
    else go .entry_1 ⟨s.c, s.m, { s.r with h := s.r.h + 1#32 &&& BitVec.ofNat 32 (2^k-1) }⟩) ∧
  ∀ {L R : Type} (b : Find.Border) (n : Nat) (c : Rt.Ctx) (m : Rt.Mem) (a : Rt.U64) (ret : Return L R), Find.guest_find b n c m a ret =
    if a >>> 32 = 0#64 then Rt.rounds (Find.guest_find.step b ret) n .entry_1
      ⟨c, m, { address := a.setWidth 32, h := BitVec.ofNat 32 (high (mix a.toNat) (32-k)) }⟩
    else ret c m (if a >>> 32 = 0xffffffff#64 ∧ a.setWidth 32 ≠ 0#32 then a else 0#64)

private theorem searches {k : Nat} (says : Says k) : finds mix place high := by
  let ⟨lo, hi, goes, bytes, block, enters⟩ := says
  refine ⟨k, lo, hi, fun target entries table a => ?_⟩
  have facts := exactLookup k lo hi
  have size : 2^k ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have quot : (a >>> 32).toNat = a.toNat / 2^32 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases fit : a.toNat < 2^32
  · have zero : a >>> 32 = 0#64 := BitVec.eq_of_toNat_eq (by rw [quot, Nat.div_eq_of_lt fit]; rfl)
    have start := (facts.2.1 a.toNat fit).2
    have found := (facts.2.2 target rows entries table a.toNat a.isLt).1
    unfold lookup at found
    rw [ite_eq_right (show ¬a.toNat / 2^32 ≠ 0 by rw [Nat.div_eq_of_lt fit]; exact fun h => h rfl)] at found
    dsimp only at found
    rw [Nat.mod_eq_of_lt fit] at found
    obtain ⟨⟨j, lt, halt⟩, -⟩ := found
    have low : (a.setWidth 32).toNat = a.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit]
    have here : (BitVec.ofNat 32 (high (mix a.toNat) (32-k))).toNat = high (mix a.toNat) (32-k) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le start.1 size) (by decide))
    let row := probe (fun i => Nat.land (i + 1) (2^k-1)) (high (mix a.toNat) (32-k)) j
    refine ⟨if rows row = 0 then none else some (.ofNat 32 row),
      if rows row = 0 then 0#64 else .ofNat 64 (row + 1), fun b n c m ret le => ?_, ?_⟩
    · rw [enters, ite_eq_left zero]
      have walked := Search.walk b ret k (fun h => h + 1#32 &&& BitVec.ofNat 32 (2^k-1)) goes (block b ret) j n
        ⟨c, m, { address := a.setWidth 32, h := BitVec.ofNat 32 (high (mix a.toNat) (32-k)) }⟩ (by omega) (by simp only [low, here]; exact halt)
      simp only [here] at walked
      exact walked
    · rw [ite_eq_left fit]
      by_cases none : rows (probe (fun i => Nat.land (i + 1) (2^k-1)) (high (mix a.toNat) (32-k)) j) = 0
      · refine .inr ⟨ite_eq_left none, ite_eq_left none, fun i li at_ => ?_⟩
        apply Decidable.byContradiction; intro nz
        obtain ⟨-, j', halt', home⟩ := table.finds i li (at_ ▸ nz)
        rw [at_] at halt' home
        have e := once halt halt'
        subst e
        exact nz (at_.symm.trans ((congrArg rows home).symm.trans none))
      · have hit := halt.1.resolve_right none
        have span := start.2 j
        refine .inl ⟨_, span, hit, fun z => none (hit.trans z), ?_, ite_eq_right none, by omega⟩
        rw [ite_eq_right none, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (start.2 j) (Nat.lt_of_le_of_lt size (by decide)))
  · have some : a >>> 32 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [quot] at this; simp only [BitVec.toNat_ofNat] at this; omega
    refine ⟨none, if a >>> 32 = 0xffffffff#64 ∧ a.setWidth 32 ≠ 0#32 then a else 0#64,
      fun b n c m ret _ => by rw [enters, ite_eq_right some] <;> rfl, ?_⟩
    rw [ite_eq_right fit]
    refine ⟨rfl, ?_⟩
    have h1 : (a >>> 32 = 0xffffffff#64) ↔ a.toNat / 2^32 = 0xffffffff := by
      rw [← BitVec.toNat_inj, quot]; rfl
    have h2 : (a.setWidth 32 ≠ 0#32) ↔ a.toNat % 2^32 ≠ 0 := by
      rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth]; rfl
    simp only [h1, h2]

private theorem started {a : Rt.U64} (small : a >>> 32 = 0#64) (j : Nat) :
    ((a.setWidth 32 >>> 2) * 0x9e3779b1#32) >>> j = BitVec.ofNat 32 (high (mix a.toNat) j) := by
  have quot : a.toNat / 2^32 = 0 := by have := congrArg BitVec.toNat small; rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  have fit : a.toNat < 2^32 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit, show (0x9e3779b1#32).toNat = 2654435761 from rfl, show 2^2 = 4 from rfl, BitVec.toNat_ofNat]
  unfold high mix
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos 32)))]

private theorem active (x : Rt.U32) : x.setWidth 64 ≠ 0#64 ↔ x ≠ 0#32 := by
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] <;> rfl

private theorem bit (x : Rt.U8) (h : Rt.U32) :
    ((x.setWidth 32).sshiftRight (h &&& 7#32).toNat &&& 1#32) = 0#32 ↔
      x.getLsbD (h.toNat % 8) = false := by
  have low : (h &&& 7#32).toNat = h.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact land_two_pow_sub_one_eq_mod h.toNat 3
  have lt : h.toNat % 8 < 32 := by omega
  rw [low, BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_sshiftRight,
    Nat.add_zero, ite_eq_left lt, BitVec.getLsbD_setWidth]
  simp only [lt, decide_true, Bool.true_and]
  cases x.getLsbD (h.toNat % 8) <;> decide

macro "reads_row" : tactic => `(tactic| (
  intro _ _ b ret go s
  unfold Find.guest_find.entry_1
  by_cases z : Rt.guest_targets_address s.r.h = 0#32
  · simp [z]
  · by_cases e : Rt.guest_targets_address s.r.h = s.r.address
    · rw [ite_eq_right z, ite_eq_left e]
      simp only [bne_iff_ne.mpr z, beq_iff_eq.mpr e, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      simp only [finish, Rt.pick, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', bne_eq_false_iff_eq, active, bit]
      simp [Find.nearBytes]
    · rw [ite_eq_right z, ite_eq_right e]
      simp only [bne_iff_ne.mpr z, beq_eq_false_iff_ne.mpr e, Bool.not_true, Bool.false_eq_true, ite_false]))
macro "reads_start" k:num : tactic => `(tactic| (
  intro _ _ b n c m a ret
  unfold Find.guest_find
  by_cases z : a >>> 32 = 0#64
  · rw [ite_eq_left z, ← started z (32-$k)]
    simp only [z, bne_self_eq_false, Bool.false_eq_true, ite_false]
  · rw [ite_eq_right z]
    simp only [bne_iff_ne, ne_eq, z, not_false_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq]))

-- the k of this build
private theorem says : ∃ k, Says k := by
  have mask (k : Nat) (l : k < 32) (i : BitVec 32) : (i + 1#32 &&& BitVec.ofNat 32 (2^k-1)).toNat = Nat.land (i.toNat + 1) (2^k-1) := by
    have p : 2^k ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_and, BitVec.toNat_add, show (1#32).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2^k-1 < 2^32 by omega)]
    exact (land_two_pow_sub_one_eq_mod _ k).trans
      ((Nat.mod_mod_of_dvd (i.toNat + 1) (Nat.pow_dvd_pow 2 (by omega))).trans (land_two_pow_sub_one_eq_mod _ k).symm)
  have of (k : Nat) (l : 4 ≤ k ∧ k < 32)
      (count : Find.nearBytes = 0 ∨ 2^k = 8 * Find.nearBytes)
      (row : ∀ {L R : Type} (b : Find.Border) (ret : Return L R) go s, Find.guest_find.entry_1 b ret go s = _)
      (start : ∀ {L R : Type} (b : Find.Border) (n : Nat) (c : Rt.Ctx) (m : Rt.Mem) (a : Rt.U64) (ret : Return L R), Find.guest_find b n c m a ret = _) :
      ∃ k, Says k := ⟨k, l.1, l.2, mask k l.2, count, row, start⟩
  first
    | exact of 18 (by decide) (by decide) (by reads_row) (by reads_start 18) | exact of 17 (by decide) (by decide) (by reads_row) (by reads_start 17)
    | exact of 16 (by decide) (by decide) (by reads_row) (by reads_start 16) | exact of 19 (by decide) (by decide) (by reads_row) (by reads_start 19)
    | exact of 20 (by decide) (by decide) (by reads_row) (by reads_start 20) | exact of 15 (by decide) (by decide) (by reads_row) (by reads_start 15)
    | exact of 14 (by decide) (by decide) (by reads_row) (by reads_start 14) | exact of 13 (by decide) (by decide) (by reads_row) (by reads_start 13)

-- Connect the operations above to their captured Rust bodies.
private theorem fits {w : IntWidth} {n : Nat} (h : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus w := by
  rw [bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 w))]
  exact h

private theorem assign {body : Body} {bb i : Nat} {ls ls' : List LocalSlot} (dst : Nat) (rv : Rvalue)
    (mid : List LocalSlot) {result : Val} {t : MirTy} (ok : checkVal result t = true)
    (shape : evalStep (bodyProg body) 0 (mkState bb i ls) =
      attachCallers [] (evalStatement body (frameAt bb i ls)
        entryMemory ⟨[]⟩ (.assign ⟨dst, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? body.locals dst = some t)
    (eval : evalRvalue body.locals ls entryMemory t rv =
      .ok (result,mid,entryMemory))
    (available : Trusted.MirSemantics.getElem? mid dst = some (.immediate none))
    (store : Trusted.MirSemantics.setElem? mid dst (.immediate (some result)) = some ls') :
    evalStep (bodyProg body) 0 (mkState bb i ls) =
      .step (mkState bb (i+1) ls') := by
  rw [shape]
  unfold evalStatement
  dsimp only [frameAt]
  rw [ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl, ty]
  dsimp only
  rw [eval]
  dsimp only
  unfold writePlace
  rw [ok, ite_bool_false (b := !true) rfl, available]
  dsimp only
  rw [store]
  rfl

private theorem put {body : Body} {block i : Nat} {ls ls' : List LocalSlot} (dst : Nat) (rv : Rvalue)
    (mid : List LocalSlot) {w : IntWidth} {result : Nat} (ok : result < intWidthModulus w)
    (shape : evalStep (bodyProg body) 0 (mkState block i ls) =
      attachCallers [] (evalStatement body (frameAt block i ls)
        entryMemory ⟨[]⟩ (.assign ⟨dst, []⟩ rv)))
    (ty : Trusted.MirSemantics.getElem? body.locals dst = some (.int w false))
    (eval : evalRvalue body.locals ls entryMemory (.int w false) rv =
      .ok (scalarNatVal w false result,mid,entryMemory))
    (available : Trusted.MirSemantics.getElem? mid dst = some (.immediate none))
    (store : Trusted.MirSemantics.setElem? mid dst (.immediate (some (scalarNatVal w false result))) = some ls') :
    evalStep (bodyProg body) 0 (mkState block i ls) =
      .step (mkState block (i+1) ls') := by
  exact assign dst rv mid (checkVal_scalar_of_toNat_lt (s := false) (fits ok))
    shape ty eval available store

private theorem cast {ls ls' : List LocalSlot} (src : Nat) {n : Nat} {w : IntWidth}
    (hn : n < intWidthModulus w) (out : IntWidth)
    (read : evalOperandToSlot Captured.body_0.locals ls entryMemory isIntLikeTy
      (.move ⟨src,[]⟩) =
      .ok (.int w false,some (scalarNatVal w false n),ls',entryMemory)) :
    evalRvalue Captured.body_0.locals ls entryMemory (.int out false)
      (.cast .intToInt (.move ⟨src,[]⟩) (.int out false)) =
      .ok (scalarNatVal out false (n % intWidthModulus out),ls',entryMemory) := by
  dsimp only [evalRvalue]
  rw [read]
  dsimp only
  rw [ite_bool_false (b := !isIntLikeTy (.int w false)) rfl]
  unfold scalarNatVal
  rw [evalIntToIntCast_unsigned]
  have h := Nat.lt_of_lt_of_le hn (intWidthModulus_le_pow_128 w)
  have m : Nat.mod n (intWidthModulus w) = n := Nat.mod_eq_of_lt hn
  rw [bv_toNat_ofNat_of_lt h,m]
  rfl

private noncomputable def wide := scalarNatVal .i64 false

private theorem shift {a : Nat} (ha : a < 2^64) :
    evalBinOp .shr (wide a) (.scalar ⟨.i32,true,BitVec.ofNat 128 2⟩) =
      .ok (wide (a/4)) := by
  unfold wide scalarNatVal
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .i64 .i32 (fits ha) (by decide),
      bv_toNat_ofNat_of_lt (Nat.lt_trans ha (by decide))]
  have eq : Nat.shiftRight a 2 = a / 4 := Nat.shiftRight_eq_div_pow a 2
  change Except.ok (Val.scalar ⟨.i64,false,BitVec.ofNat 128 (Nat.shiftRight a 2)⟩) = _
  rw [eq]

private theorem product {a : Nat} (ha : a < 2^32) : a * 2654435761 < 2^64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha (by decide : 0 < 2654435761)) (by decide)

private theorem times {a : Nat} (ha : a < 2^32) :
    evalBinOp .mul (wide a) (wide 2654435761) = .ok (wide (a * 2654435761)) := by
  have h : a < 2^64 := Nat.lt_trans ha (by decide)
  unfold wide scalarNatVal
  rw [evalBinOp_mul_unsigned_eq _ (fits h) (fits (by decide)),
      bv_toNat_ofNat_of_lt (Nat.lt_trans h (by decide)), bv_toNat_ofNat_of_lt (by decide : 2654435761 < 2^128)]
  exact congrArg (fun r => Except.ok (Val.scalar ⟨.i64,false,BitVec.ofNat 128 r⟩))
    (Nat.mod_eq_of_lt (product ha))

private theorem masked {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    evalBinOp .bitAnd (u32Val x) (u32Val y) = .ok (u32Val (Nat.land x y)) := by
  unfold u32Val scalarNatVal
  rw [evalBinOp_bitAnd_eq _ _ _ _ (toNat_ofNat_lt_u32 hx) (toNat_ofNat_lt_u32 hy),
      toNat_ofNat_u32 hx, toNat_ofNat_u32 hy,
      truncateBits_u32_ofNat (Nat.lt_of_le_of_lt (land_le_left x y) hx)]

private theorem shifted {x k : Nat} (hx : x < 2^32) (hk : k < 2^32) :
    evalBinOp .shr (u32Val x) (u32Val k) = .ok (u32Val (high x (k%32))) := by
  unfold u32Val scalarNatVal high
  rw [evalBinOp_shr_unsigned_eq .i32 .i32 (toNat_ofNat_lt_u32 hx) (toNat_ofNat_lt_u32 hk),
      toNat_ofNat_u32 hx, toNat_ofNat_u32 hk]
  have eq : Nat.shiftRight x (Nat.mod k IntWidth.i32.bitWidth) = x / 2^(k%32) :=
    Nat.shiftRight_eq_div_pow x _
  rw [eq]

private theorem runHash {a : Nat} (ha : a < 2^32) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [u32Val a] 0 Captured.body_0.locals))
      (u32Val (mix a)) := by
  let d := LocalSlot.dead
  let u := LocalSlot.immediate none
  let w := fun x => LocalSlot.immediate (some (wide x))
  let q := a/4
  let p := q*2654435761
  have big : a < 2^64 := Nat.lt_trans ha (by decide)
  have small : q < 2^32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have low : mix a < 2^32 := Nat.mod_lt _ (by decide)
  let ls := fun tail => [u,u32Slot a] ++ tail
  let state := fun i tail => mkState 0 i (ls tail)
  let done := fun i tail => mkState 0 i ([u32Slot (mix a),u32Slot a] ++ tail)
  refine .next (next := state 1 [u,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,u32Slot a,d,d,d])
    (put (w := .i32) 3 (.use (.copy ⟨1,[]⟩)) (ls [u,u,d,d,d]) ha rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 4 [w a,u,d,d,d])
    (put (w := .i64) 2 (.cast .intToInt (.move ⟨3,[]⟩) (.int .i64 false))
      (ls [u,u,d,d,d]) big rfl rfl ?_ rfl rfl) ?_
  · have h := cast (w := .i32) (ls := ls [u,u32Slot a,d,d,d]) (ls' := ls [u,u,d,d,d]) 3 ha .i64 rfl
    rw [Nat.mod_eq_of_lt (show a < intWidthModulus .i64 from big)] at h
    exact h
  refine .next (next := state 5 [w a,d,d,d,d]) rfl ?_
  refine .next (next := state 6 [w a,d,u,d,d]) rfl ?_
  refine .next (next := state 7 [w a,d,u,u,d]) rfl ?_
  refine .next (next := state 8 [w a,d,u,u,u]) rfl ?_
  refine .next (next := state 9 [w a,d,u,u,w a])
    (put (w := .i64) 6 (.use (.copy ⟨2,[]⟩)) (ls [w a,d,u,u,u]) big rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 10 [w a,d,u,w q,u])
    (put (w := .i64) 5 (.binaryOp .shr (.move ⟨6,[]⟩)
      (.constant ⟨.int .i32 true,.scalar (BitVec.ofNat 128 2)⟩))
      (ls [w a,d,u,u,u]) (Nat.lt_trans small (by decide)) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [w a,d,u,u,u]) (m₁ := entryMemory) rfl rfl (shift big)) rfl rfl) ?_
  refine .next (next := state 11 [w a,d,u,w q,d]) rfl ?_
  refine .next (next := state 12 [w a,d,w p,u,d])
    (put (w := .i64) 4 (.binaryOp .mul (.move ⟨5,[]⟩)
      (.constant ⟨.int .i64 false,.scalar (BitVec.ofNat 128 2654435761)⟩))
      (ls [w a,d,u,u,d]) (product small) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [w a,d,u,u,d]) (m₁ := entryMemory) rfl rfl (times small)) rfl rfl) ?_
  refine .next (next := state 13 [w a,d,w p,d,d]) rfl ?_
  refine .next (next := done 14 [w a,d,u,d,d])
    (put (w := .i32) 0 (.cast .intToInt (.move ⟨4,[]⟩) u32Ty)
      (ls [w a,d,u,d,d]) low rfl rfl (cast (w := .i64) 4 (product small) .i32 rfl) rfl rfl) ?_
  refine .next (next := done 15 [w a,d,d,d,d]) rfl ?_
  exact .next (next := done 16 [d,d,d,d,d]) rfl (.ret rfl)

-- Mask and shift have the same MIR except for the final binary operator.
private def code (tag : Bool) := if tag then Captured.body_2 else Captured.body_1
private def result (tag : Bool) (x k : Nat) := if tag then high x (k%32) else place x k

private theorem runBinary (tag : Bool) {x k : Nat} (hx : x < 2^32) (hk : k < 2^32) :
    Executes (code tag) (mkState 0 0 (initLocalsLoop (code tag)
      [u32Val x,u32Val k] 0 (code tag).locals)) (u32Val (result tag x k)) := by
  let d := LocalSlot.dead
  let u := LocalSlot.immediate none
  let w := u32Slot
  let op := if tag then BinOp.shr else BinOp.bitAnd
  have fits : result tag x k < 2^32 := by
    cases tag
    · exact Nat.lt_of_le_of_lt (land_le_left _ _) hx
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have eval : evalBinOp op (u32Val x) (u32Val k) = .ok (u32Val (result tag x k)) := by
    cases tag
    · exact masked hx hk
    · exact shifted hx hk
  let ls := fun tail => [u,w x,w k] ++ tail
  let state := fun i tail => mkState 0 i (ls tail)
  let done := fun i tail => mkState 0 i ([w (result tag x k),w x,w k] ++ tail)
  refine .next (next := state 1 [u,d]) (by cases tag <;> rfl) ?_
  refine .next (next := state 2 [w x,d])
    (put (w := .i32) 3 (.use (.copy ⟨1,[]⟩)) (ls [u,d]) hx
      (by cases tag <;> rfl) (by cases tag <;> rfl) (by cases tag <;> rfl) rfl rfl) ?_
  refine .next (next := state 3 [w x,u]) (by cases tag <;> rfl) ?_
  refine .next (next := state 4 [w x,w k])
    (put (w := .i32) 4 (.use (.copy ⟨2,[]⟩)) (ls [w x,u]) hk
      (by cases tag <;> rfl) (by cases tag <;> rfl) (by cases tag <;> rfl) rfl rfl) ?_
  refine .next (next := done 5 [u,u])
    (put (w := .i32) 0 (.binaryOp op (.move ⟨3,[]⟩) (.move ⟨4,[]⟩))
      (ls [u,u]) fits (by cases tag <;> rfl) (by cases tag <;> rfl)
      (evalRvalue_binaryOp (ls₁ := ls [u,w k]) (m₁ := entryMemory)
        (by cases tag <;> rfl) (by cases tag <;> rfl) eval) rfl rfl) ?_
  refine .next (next := done 6 [u,d]) (by cases tag <;> rfl) ?_
  exact .next (next := done 7 [d,d]) (by cases tag <;> rfl) (by cases tag <;> exact .ret rfl)

private theorem eq64 {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    evalBinOp .eq (wide x) (wide y) = .ok (.bool (equal x y)) := by
  unfold wide scalarNatVal equal
  rw [(evalBinOp_cmp_eq .i64 false _ _).1, decodeScalar_unsigned_of_lt (fits hx),
      decodeScalar_unsigned_of_lt (fits hy), bv_toNat_ofNat_of_lt (Nat.lt_trans hx (by decide)),
      bv_toNat_ofNat_of_lt (Nat.lt_trans hy (by decide))]
  have cmp : (Int.ofNat x == Int.ofNat y) = (x == y) := by
    change decide (Int.ofNat x = Int.ofNat y) = _
    cases h : x == y with
    | false => exact decide_eq_false (fun e => (Nat.ne_of_beq_eq_false h) (Int.ofNat.inj e))
    | true => exact decide_eq_true (congrArg Int.ofNat (Nat.eq_of_beq_eq_true h))
  rw [cmp]

private theorem runSelect {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    Executes Captured.body_3 (mkState 0 0 (initLocalsLoop Captured.body_3
      [wide x,wide y] 0 Captured.body_3.locals)) (.bool (equal x y)) := by
  let d := LocalSlot.dead
  let u := LocalSlot.immediate none
  let w := fun n => LocalSlot.immediate (some (wide n))
  let z := LocalSlot.immediate (some (.bool (equal x y)))
  let ls := fun tail => [u,w x,w y] ++ tail
  let state := fun i tail => mkState 0 i (ls tail)
  let done := fun i tail => mkState 0 i ([z,w x,w y] ++ tail)
  refine .next (next := state 1 [u,d]) rfl ?_
  refine .next (next := state 2 [w x,d])
    (put (w := .i64) 3 (.use (.copy ⟨1,[]⟩)) (ls [u,d]) hx rfl rfl rfl rfl rfl) ?_
  refine .next (next := state 3 [w x,u]) rfl ?_
  refine .next (next := state 4 [w x,w y])
    (put (w := .i64) 4 (.use (.copy ⟨2,[]⟩)) (ls [w x,u]) hy rfl rfl rfl rfl rfl) ?_
  refine .next (next := done 5 [u,u])
    (assign 0 (.binaryOp .eq (.move ⟨3,[]⟩) (.move ⟨4,[]⟩))
      (ls [u,u]) (checkVal_bool_iff.mpr ⟨equal x y,rfl⟩) rfl rfl
      (evalRvalue_binaryOp (ls₁ := ls [u,w y]) (m₁ := entryMemory) rfl rfl (eq64 hx hy)) rfl rfl) ?_
  refine .next (next := done 6 [u,d]) rfl ?_
  exact .next (next := done 7 [d,d]) rfl (.ret rfl)

private theorem unsigned {v : Val} {w : IntWidth} (h : checkVal v (.int w false) = true) :
    ∃ n, n < intWidthModulus w ∧ v = scalarNatVal w false n := by
  let ⟨bits,eq,canon⟩ := checkVal_int_iff.mp h
  subst eq
  have bound := Nat.mod_lt bits.toNat (intWidth_modulus_pos w)
  change Nat.mod bits.toNat (intWidthModulus w) < _ at bound
  rw [← toNat_truncateBits, canon] at bound
  exact ⟨bits.toNat,bound,congrArg (fun b => Val.scalar ⟨w,false,b⟩)
    (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt).symm)⟩

private theorem arg {vs : List Val} {rest : List MirTy}
    (ok : checkArgsMatch vs (u32Ty :: rest) = true) :
    ∃ n tail, n < 2^32 ∧ vs = u32Val n :: tail ∧ checkArgsMatch tail rest = true := by
  let ⟨x,tail,eq,h,more⟩ := checkArgsMatch_cons_iff.mp ok
  let ⟨n,hn,value⟩ := unsigned h
  subst eq; subst value
  exact ⟨n,tail,hn,rfl,more⟩

private theorem cons {vs : List Val} {rest : List MirTy} {x : Nat} (hx : x < 2^32)
    (ok : checkArgsMatch vs rest = true) :
    checkArgsMatch (u32Val x :: vs) (u32Ty :: rest) = true :=
  checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_u32Val hx,ok⟩

private theorem safeBinary (tag : Bool) (vs : List Val)
    (ok : checkArgsMatch vs [u32Ty,u32Ty] = true) : Safe (code tag) vs := by
  let ⟨x,xs,hx,ex,more⟩ := arg ok
  let ⟨k,ks,hk,ek,endArgs⟩ := arg more
  rw [ex,ek,checkArgsMatch_nil_iff.mp endArgs]
  exact executes_safe (runBinary tag hx hk)

namespace Registers
open Spec.Registers

private theorem hit {α : Type} (f : Nat → α) (t : Nat) (v : α) :
    Spec.Registers.put f t v t = v := ite_eq_left rfl

private theorem miss {α : Type} (f : Nat → α) (t : Nat) (v : α) {u : Nat} (ne : u ≠ t) :
    Spec.Registers.put f t v u = f u := ite_eq_right ne

private theorem address (l : Layout) (t : Nat) (incoming fast : Bool) :
    route equal l t incoming fast = incoming := by
  cases incoming with
  | true => unfold route; dsimp only; exact ite_self true
  | false =>
    have ne : equal (l.home t).toNat l.slot.toNat = false := by
      cases h : equal (l.home t).toNat l.slot.toNat with
      | false => rfl
      | true => exact (l.separate t (Nat.eq_of_beq_eq_true h)).elim
    unfold route
    dsimp only
    rw [ite_eq_right (by decide : ¬false = true),ne,Bool.and_false]
    rfl

private theorem enterSafe (s : Context) (ok : coherent s) (t : Nat) (w ready : Bool) :
    coherent (enter s t w ready) ∧ view (enter s t w ready) = ordinary (view s) (.begin t w ready) := by
  let ⟨home,slot,owner,tls,d⟩ := s
  cases owner with
  | none =>
    change ∀ u, tls u = false at ok
    cases w with
    | false => exact ⟨ok,rfl⟩
    | true =>
      cases ready with
      | false =>
        refine ⟨ok,congrArg (fun bank => (bank,Spec.Registers.put d t (d t+1))) ?_⟩
        funext u
        change (if tls u then home t else home u) = (if tls u then slot else home u)
        rw [ok u]
        rfl
      | true =>
        refine ⟨⟨Nat.zero_lt_succ _,?_,hit _ _ _,fun u ne => (miss _ _ _ ne).trans (ok u)⟩,
          congrArg (fun bank => (bank,Spec.Registers.put d t (d t+1))) ?_⟩
        · exact Nat.le_of_eq (hit d t (d t+1)).symm
        · funext u
          change (if Spec.Registers.put tls t true u then home t else home u) =
            (if tls u then slot else home u)
          rw [ok u]
          cases Nat.decEq u t with
          | isTrue same => subst u; rw [hit]; rfl
          | isFalse ne => rw [miss _ _ _ ne,ok u]; rfl
  | some lease =>
    let ⟨u,n⟩ := lease
    let ⟨pos,level,here,other⟩ := ok
    have bound : n ≤ Spec.Registers.put d t (d t+1) u := by
      cases Nat.decEq u t with
      | isTrue same => subst t; rw [hit]; exact Nat.le_succ_of_le level
      | isFalse ne => rw [miss _ _ _ ne]; exact level
    cases w <;> exact ⟨⟨pos,bound,here,other⟩,rfl⟩

private theorem committed (s : Context) (ok : coherent s) (t : Nat) (v : Image) (d : Nat) :
    let next := commit s t (s.tls t) v d
    coherent next ∧ view next = (Spec.Registers.put (visible s) t v,Spec.Registers.put s.depth t d) := by
  let ⟨home,slot,owner,tls,depth⟩ := s
  let pair := fun bank : Bank => (bank,Spec.Registers.put depth t d)
  have plain (off : tls t = false) :
      (fun u => if tls u then slot else Spec.Registers.put home t v u) =
        Spec.Registers.put (fun u => if tls u then slot else home u) t v := by
    funext u
    cases Nat.decEq u t with
    | isTrue same => subst u; rw [hit,hit,off]; rfl
    | isFalse ne => rw [miss _ _ _ ne,miss _ _ _ ne]
  dsimp only
  cases owner with
  | none =>
    change ∀ u, tls u = false at ok
    rw [ok t]
    exact ⟨ok,congrArg pair (plain (ok t))⟩
  | some lease =>
    let ⟨u,n⟩ := lease
    change 0 < n ∧ n ≤ depth u ∧ tls u = true ∧ ∀ i, i ≠ u → tls i = false at ok
    let ⟨pos,level,active,others⟩ := ok
    cases Nat.decEq t u with
    | isFalse ne =>
      rw [others t ne]
      have bound : n ≤ Spec.Registers.put depth t d u := by
        rw [miss _ _ _ (Ne.symm ne)]
        exact level
      exact ⟨⟨pos,bound,active,others⟩,congrArg pair (plain (others t ne))⟩
    | isTrue same =>
      subst u
      rw [active]
      unfold commit
      dsimp only
      rw [ite_eq_left (Eq.refl true)]
      cases Nat.lt_or_ge d n with
      | inl crossed =>
        rw [ite_eq_left crossed]
        refine ⟨?_,congrArg pair ?_⟩
        · intro i
          change Spec.Registers.put tls t false i = false
          cases Nat.decEq i t with
          | isTrue eq => subst i; exact hit _ _ _
          | isFalse ne => exact (miss _ _ _ ne).trans (others i ne)
        · funext i
          change (if Spec.Registers.put tls t false i then v else Spec.Registers.put home t v i) =
            Spec.Registers.put (fun j => if tls j then slot else home j) t v i
          cases Nat.decEq i t with
          | isTrue eq => subst i; rw [hit,hit,hit]; rfl
          | isFalse ne => rw [miss _ _ _ ne,miss _ _ _ ne,miss _ _ _ ne,others i ne]; rfl
      | inr stays =>
        rw [ite_eq_right (Nat.not_lt_of_ge stays)]
        refine ⟨⟨pos,?_,active,others⟩,congrArg pair ?_⟩
        · exact Nat.le_trans stays (Nat.le_of_eq (hit depth t d).symm)
        · funext i
          change (if tls i then v else home i) =
            Spec.Registers.put (fun j => if tls j then slot else home j) t v i
          cases Nat.decEq i t with
          | isTrue eq => subst i; rw [hit,active]; rfl
          | isFalse ne => rw [miss _ _ _ ne,others i ne]; rfl

private theorem oneStep (l : Layout) (s : Context) (ok : coherent s) (cmd : Step) :
    coherent (pinned equal l s cmd) ∧ view (pinned equal l s cmd) = ordinary (view s) cmd := by
  cases cmd with
  | begin t w ready => exact enterSafe s ok t w ready
  | execute t fast v d =>
    unfold pinned
    dsimp only
    rw [address]
    exact committed s ok t v d

private theorem history {W : Type} (l : Layout)
    (schedule : Nat → Bank × Map → W → Step × W) (bank : Bank) (slot : Image) (w : W) (n : Nat) :
    let zero := fun _ : Nat => 0
    let out := run (pinned equal l) view schedule ⟨bank,slot,none,fun _ => false,zero⟩ w n
    coherent out.1 ∧ (view out.1,out.2) = run ordinary (fun s => s) schedule (bank,zero) w n := by
  induction n with
  | zero => exact ⟨fun _ => rfl,rfl⟩
  | succ n ih =>
    let zero := fun _ : Nat => 0
    let out := run (pinned equal l) view schedule ⟨bank,slot,none,fun _ => false,zero⟩ w n
    let ref := run ordinary (fun s => s) schedule (bank,zero) w n
    let cmd := schedule n (view out.1) out.2
    have next := oneStep l out.1 ih.1 cmd.1
    have same : (view out.1,out.2) = ref := ih.2
    refine ⟨next.1,?_⟩
    change (view (pinned equal l out.1 cmd.1),cmd.2) =
      (ordinary ref.1 (schedule n ref.1 ref.2).1,(schedule n ref.1 ref.2).2)
    rw [← same,next.2]

private theorem safe : ownership equal := by
  refine ⟨address,?_,?_,?_⟩
  · intro s t w ready busy
    have taken : s.owner.isNone = false := by
      cases eq : s.owner with
      | none => exact (busy eq).elim
      | some _ => rfl
    unfold enter
    rw [taken,Bool.and_false]
    rfl
  · intro s t v d ok u n active q
    unfold coherent at ok
    rw [active] at ok
    let ⟨_,_,here,other⟩ := ok
    unfold q commit
    dsimp only
    constructor
    · intro ne
      rw [other t ne]
      exact ⟨rfl,rfl,rfl⟩
    constructor
    · intro same stays
      subst t
      rw [here,active,ite_eq_left (Eq.refl true)]
      dsimp only
      rw [ite_eq_right (Nat.not_lt_of_ge stays)]
      exact ⟨rfl,rfl,rfl⟩
    · intro same crossed
      subst t
      rw [here,active,ite_eq_left (Eq.refl true)]
      dsimp only
      rw [ite_eq_left crossed]
      exact ⟨rfl,hit _ _ _,hit _ _ _⟩
  · intro W l schedule bank slot world n zero out ref
    have ok : coherent out.1 := (history l schedule bank slot world n).1
    have same : (view out.1,out.2) = ref := (history l schedule bank slot world n).2
    refine ⟨ok,same,?_,?_⟩
    · intro t u a b
      unfold coherent at ok
      cases e : out.1.owner with
      | none =>
        rw [e] at ok
        rw [ok t] at a
        cases a
      | some lease =>
        let ⟨i,d⟩ := lease
        rw [e] at ok
        have own (j : Nat) (h : out.1.tls j = true) : j = i := by
          apply Decidable.byContradiction
          intro ne
          rw [ok.2.2.2 j ne] at h
          cases h
        exact (own t a).trans (own u b).symm
    · intro t idle
      rw [← same] at idle ⊢
      change out.1.depth t = 0 at idle
      have off : out.1.tls t = false := by
        unfold coherent at ok
        cases e : out.1.owner with
        | none => rw [e] at ok; exact ok t
        | some lease =>
          let ⟨i,d⟩ := lease
          rw [e] at ok
          apply ok.2.2.2 t
          intro eq
          subst i
          exact (Nat.not_lt_of_ge (Nat.le_of_eq idle)) (Nat.lt_of_lt_of_le ok.1 ok.2.1)
      refine ⟨off,?_⟩
      change out.1.home t = if out.1.tls t then out.1.slot else out.1.home t
      rw [off]
      rfl

end Registers

theorem verify : Expected.claim := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,mix,place,high,equal,exactLookup,says.elim fun _ h => searches h,Registers.safe,?_,?_,?_,?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with eq
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs ok _ => ?_)
      change checkArgsMatch vs [u32Ty] = true at ok
      let ⟨a,tail,ha,eq,endArgs⟩ := arg ok
      rw [eq,checkArgsMatch_nil_iff.mp endArgs]
      exact executes_safe (runHash ha)
    | succ n =>
      cases n with
      | zero =>
        injection found with eq
        subst body
        exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safeBinary false vs ok)
      | succ i =>
        cases i with
        | succ j =>
          cases j with
          | succ _ => cases found
          | zero =>
            injection found with eq
            subst body
            refine bodyVerified_of_safe rfl rfl (fun vs ok _ => ?_)
            change checkArgsMatch vs [.int .i64 false,.int .i64 false] = true at ok
            let ⟨v,vs,hv,h1,more⟩ := checkArgsMatch_cons_iff.mp ok
            let ⟨u,us,hu,h2,endArgs⟩ := checkArgsMatch_cons_iff.mp more
            let ⟨x,hx,ex⟩ := unsigned h1
            let ⟨y,hy,ey⟩ := unsigned h2
            rw [hv,hu,ex,ey,checkArgsMatch_nil_iff.mp endArgs]
            exact executes_safe (runSelect hx hy)
        | zero =>
          injection found with eq
          subst body
          exact bodyVerified_of_safe rfl rfl (fun vs ok _ => safeBinary true vs ok)
  · intro a ha
    have ok : checkArgsMatch [u32Val a] [u32Ty] = true := cons ha rfl
    exact behavior_of_returns rfl rfl ok (executes_returns (runHash ha))
  · intro x m hx hm
    have ok : checkArgsMatch [u32Val x,u32Val m] [u32Ty,u32Ty] = true :=
      cons hx (cons hm rfl)
    exact behavior_of_returns rfl rfl ok (executes_returns (runBinary false hx hm))
  · intro x k hx hk
    have small : k < 2^32 := Nat.lt_trans hk (by decide)
    have ok : checkArgsMatch [u32Val x,u32Val k] [u32Ty,u32Ty] = true := cons hx (cons small rfl)
    have run := runBinary true hx small
    dsimp only [result,ite_eq_left (show true = true from rfl)] at run
    rw [Nat.mod_eq_of_lt hk] at run
    exact behavior_of_returns rfl rfl ok (executes_returns run)
  · intro x y hx hy
    have ok : checkArgsMatch [wide x,wide y] [.int .i64 false,.int .i64 false] = true := by
      refine checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_scalar_of_toNat_lt (fits hx),?_⟩
      exact checkArgsMatch_cons_iff.mpr ⟨_,_,rfl,checkVal_scalar_of_toNat_lt (fits hy),rfl⟩
    exact ⟨Iff.of_eq Nat.beq_eq,behavior_of_returns rfl rfl ok (executes_returns (runSelect hx hy))⟩

end Proof
