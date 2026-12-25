prelude
import Spec
import Init.Omega
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range

namespace Proof
open Spec

-- The checker as a function on tables.
def within (a b : Mask) : Bool := (a &&& ~~~b) == 0#128
def apart (a b : Mask) : Bool := (a &&& b) == 0#128

def noRow : Row := ⟨6, 0, 0, 0, 0, 0, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def noContract : Contract := ⟨0, 3, 0, 0, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0, 0, 0, 0, 0, fun _ => 0⟩

def Table.row (t : Table) (k : Nat) : Row := (t.rows[k]?).getD noRow
def Table.contract (t : Table) (k : Nat) : Contract := (t.contracts[k]?).getD noContract

-- Words: 64 bits. A set of bankRegs is one, or two of which the second is shifted by 10.
def word64 (x : Mask) : Nat := x.toNat % 18446744073709551616
def wide (x : Nat) : Mask := BitVec.ofNat 128 (x % 18446744073709551616)
def nt (x : Nat) : Nat := 18446744073709551616 - (x + 1)
def plus (x y : Nat) : Nat := (x + y) % 18446744073709551616
def locals : Nat := 0xff001ff80000
def gpr : Nat := 0xffffffff
def spBit : Nat := 0x80000000
def top : Nat := 0x80000000
def entrySp : Nat := 0x8000000080000000
def first (x : Nat) : Nat := x &&& locals
def second (x : Nat) : Nat := x >>> 10 &&& locals
def inside (a b : Nat) : Bool := a &&& nt b == 0

def Row.gets (r : Row) : Nat := (first r.moves ||| second r.moves) &&& word64 r.writes
def Row.puts (r : Row) : Nat := (first r.moves ||| second r.moves) &&& nt (word64 r.writes)
def Row.held (r : Row) : Nat := first r.bank &&& nt (word64 r.writes) ||| Row.gets r
def Row.saved (r : Row) : Nat := second r.bank ||| Row.puts r

def knownOk (r : Row) : Bool :=
  !(r.base &&& gpr == 0) && (r.base == r.a || r.base == r.b || r.base == r.c || r.base == r.d) &&
    Nat.ble r.low r.high && Nat.ble r.high top

def homeOk (r : Row) (c : Contract) (j : Nat) : Bool :=
  (first r.moves &&& 2 ^ j == 0 || first r.moves == 2 ^ j && c.home j == r.low) &&
    (second r.moves &&& 2 ^ j == 0 || second r.moves == 2 ^ j && c.home j == plus r.low 8) &&
    (second r.bank &&& nt (Row.puts r) &&& 2 ^ j == 0 ||
      Nat.ble (c.home j) r.low && Nat.ble (plus (c.home j) 8) r.low || Nat.ble r.high (c.home j))

-- Whether p holds for all of bankRegs.
def every1 (p : Nat → Bool) : Bool := [20, 21, 22, 23, 24].foldl (fun b j => b && p j) (p 19)
def every2 (p : Nat → Bool) : Bool := [26, 27, 28, 40, 41].foldl (fun b j => b && p j) (p 25)
def every3 (p : Nat → Bool) : Bool := [43, 44, 45, 46, 47].foldl (fun b j => b && p j) (p 42)
def every (p : Nat → Bool) : Bool := every1 p && every2 p && every3 p

def doneOk (r : Row) (own : Contract) : Bool :=
  inside (first r.moves ||| second r.moves) (first own.saves) &&
    inside (r.made &&& gpr) (word64 r.writes &&& nt (first r.moves ||| second r.moves)) &&
    inside (Row.gets r) (second r.bank) && inside (Row.puts r) (first r.bank) &&
    (first r.moves &&& nt (word64 r.writes) == 0 || Nat.ble (plus r.low 8) r.high) &&
    (second r.moves &&& nt (word64 r.writes) == 0 || Nat.ble (plus r.low 16) r.high)

def belowOk (r : Row) : Bool :=
  r.base == 0 || r.base &&& gpr == spBit && word64 r.writes &&& spBit == 0 && r.moves == 0 && r.low == 0 && r.base >>> 32 == r.high

def pointerOk (old new made lost : Nat) : Bool := new == 0 || new == made || new == old && old &&& (gpr &&& lost) == 0

def leads (r next : Row) (made lost held saved : Nat) : Bool :=
  inside (first next.bank) held && inside (second next.bank) saved && pointerOk r.a next.a made lost && pointerOk r.b next.b made lost &&
    pointerOk r.c next.c made lost && pointerOk r.d next.d made lost

def restoredOk (r : Row) (own : Contract) : Bool := inside (first (word64 own.keeps)) (Row.held r)
def quietOk (own callee : Contract) : Bool := own.quiet == 0 || callee.quiet == 1

-- What a function keeps of the registers a call may change it never writes.
def leavesOk (r : Row) (own : Contract) : Bool := (own.keeps &&& ~~~savedRegs &&& r.writes) == 0#128

-- The conditions on the frame, in the order of `check`.
def frameTests (r next other : Row) (own callee : Contract) : List Bool :=
  let writes := word64 r.writes
  let keeps := word64 callee.keeps
  let shared := callee.part == 1 && r.next == callee.entry && inside own.saves (first callee.saves) &&
    every (fun j => own.home j == callee.home j) && leads r next r.made writes (Row.held r) (Row.saved r)
  let lost := writes ||| nt (keeps &&& word64 savedRegs)
  [r.base == 0 && r.made ||| r.moves == 0 || knownOk r, doneOk r own, leavesOk r own,
    homeOk r own 19, homeOk r own 20, homeOk r own 21, homeOk r own 22, homeOk r own 23, homeOk r own 24,
    r.kind != 0 || leads r next r.made writes (Row.held r) (Row.saved r), r.kind != 0 || leads r other r.made writes (Row.held r) (Row.saved r),
    r.kind != 1 || belowOk r && quietOk own callee && callee.part == 0 && !(keeps &&& spBit == 0) &&
      (callee.never == 1 || within (own.keeps &&& ~~~savedRegs) callee.keeps),
    homeOk r own 25, homeOk r own 26, homeOk r own 27, homeOk r own 28, homeOk r own 40, homeOk r own 41,
    r.kind != 1 || callee.never == 1 || leads r next 0 lost (Row.held r &&& keeps) (Row.saved r),
    r.kind != 1 || r.other == 0 || callee.quiet == 1 || leads r other 0 lost (Row.held r &&& keeps) (Row.saved r),
    r.kind != 2 || restoredOk r own && r.base == entrySp && writes &&& spBit == 0,
    r.kind != 3 || quietOk own callee && (belowOk r && within own.keeps callee.keeps &&
      (callee.part == 0 && restoredOk r own && r.base == entrySp || shared) || r.callee == 0 && own.lands == 1),
    r.kind != 5 || (r.toLocal == bankRegs || r.toLocal == 0#128) && within own.keeps savedRegs && (r.other == 0 || leads r other 0 0 (first r.bank) (second r.bank)),
    r.kind != 5 || r.toLocal == bankRegs || leads r next 0 (nt (spBit ||| 0x20000000)) (first r.bank &&& nt (first own.saves)) (second r.bank),
    r.kind != 5 || r.toLocal == 0#128 || leads r next 0 (nt (word64 savedRegs)) (first r.bank) (second r.bank),
    homeOk r own 42, homeOk r own 43, homeOk r own 44, homeOk r own 45, homeOk r own 46, homeOk r own 47]

def Row.loaded (r : Row) : Mask := r.loc &&& ~~~r.load ||| r.load &&& r.slot
def Row.moving (r : Row) : Mask := wide (first r.moves ||| second r.moves)
def Row.after (r : Row) : Mask := (Row.loaded r) &&& ~~~r.writes ||| r.sets &&& ~~~(Row.moving r)
def Row.vague (r : Row) (own : Contract) : Mask := wide (first (own.undef &&& r.bank))
def Row.stored (r : Row) : Mask := r.store &&& (Row.after r)
def Row.lost (r : Row) : Mask := r.writes ||| r.store ||| r.spoil
def Row.slots (r : Row) : Mask := r.slot &&& ~~~(Row.lost r) ||| Row.stored r
def Row.keeps (r : Row) (own : Contract) : Mask := r.kept &&& ~~~(Row.lost r) ||| Row.stored r &&& ~~~(wide own.undef)
-- of the slots, what the callee may read
def Row.passed (r : Row) (own callee : Contract) : Mask := Row.slots r &&& ~~~(wide (own.undef &&& nt (first callee.undef)))


def Row.holds (r : Row) : Mask := r.old &&& ~~~(r.store ||| r.spoil)

-- Its landing pads, given the caller's locals they may read.
def handled (r other : Row) (own : Contract) (loc : Mask) : Bool :=
  r.other == 0 || other.kind == 5 && other.owner == r.owner && within other.loc (loc ||| Row.vague other own)

def follows (r : Row) (own : Contract) (next : Row) (loc slot kept old : Mask) : Bool :=
  next.owner == r.owner && within next.loc (loc ||| Row.vague next own) && within next.slot (slot ||| Row.vague next own) &&
    within next.kept kept && within next.old old

def flowOk (r next other : Row) (own : Contract) : Bool :=
  follows r own next (Row.after r) (Row.slots r) (Row.keeps r own) (Row.holds r) &&
    follows r own other (Row.after r) (Row.slots r) (Row.keeps r own) (Row.holds r)

-- What a function does not keep: it leaves that right in every slot of its `out`, whatever was there.
def loses (c : Contract) : Mask := bankRegs &&& ~~~c.keeps

def callOk (r next other : Row) (own callee : Contract) : Bool :=
  handled r other own ((Row.after r) &&& (callee.keeps ||| ~~~bankRegs)) &&
    within (callee.inn ||| callee.args &&& ~~~r.direct) (Row.passed r own callee) &&
    within (callee.args &&& r.direct) (Row.after r) && within (r.toLocal ||| r.toSlot) callee.ret &&
    apart r.unset (savedRegs ||| frameRegs ||| resultRegs) &&
    (callee.never == 1 || follows r own next ((Row.after r) &&& (callee.keeps ||| frameRegs) ||| r.toLocal ||| r.unset)
      ((Row.slots r ||| loses callee) &&& callee.out ||| r.toSlot ||| r.unset) ((Row.keeps r own ||| loses callee) &&& callee.out ||| r.toSlot) 0#128)

def retOk (r : Row) (own : Contract) : Bool :=
  own.never == 0 && within own.out ((Row.keeps r own ||| (Row.holds r) &&& own.keeps &&& savedRegs &&& ~~~bankRegs) &&& ~~~(loses own) |||
    Row.slots r &&& loses own) && within own.ret ((Row.after r) &&& resultRegs)

def tailOk (r : Row) (own callee : Contract) : Bool :=
  within callee.inn (Row.passed r own callee) && callee.args == 0#128 && own.ret == 0#128 &&
    within own.out ((Row.keeps r own &&& ~~~(loses own) ||| (Row.slots r ||| loses callee) &&& loses own) &&& callee.out) &&
    (own.never == 0 || callee.never == 1 || r.callee == 0)

def handlerOk (r next other : Row) (own : Contract) : Bool :=
  within r.names (r.loc &&& (frameRegs ||| savedRegs &&& ~~~bankRegs)) && within r.toLocal bankRegs && handled r other own r.loc && follows r own next (r.loc &&& (frameRegs ||| r.toLocal))
    ((passedRegs ||| bankRegs) &&& ~~~r.toLocal) ((passedRegs ||| bankRegs) &&& ~~~r.toLocal) 0#128

def maskTests (r next other : Row) (own callee : Contract) : List Bool :=
  [Nat.ble own.kind 1 && within r.names ((Row.loaded r) &&& r.reads) && within r.sets r.writes && Nat.ble r.kind 5,
    r.kind != 0 || flowOk r next other own, r.kind != 1 || callOk r next other own callee, r.kind != 2 || retOk r own,
    r.kind != 3 || tailOk r own callee, r.kind != 5 || handlerOk r next other own]

def rowOk (r next other : Row) (own callee : Contract) : Bool :=
  (frameTests r next other own callee ++ maskTests r next other own callee).all id

def freshOk (c : Contract) (entry : Row) : Bool :=
  c.part == 0 && second entry.bank == 0 && (entry.a == 0 || entry.a == entrySp) && (entry.b == 0 || entry.b == entrySp) &&
    (entry.c == 0 || entry.c == entrySp) && (entry.d == 0 || entry.d == entrySp)

def bodyOk (c : Contract) (k : Nat) (entry : Row) : Bool :=
  entry.owner == k && within entry.loc (c.args ||| Row.vague entry c ||| c.unset) && within entry.slot (c.inn ||| Row.vague entry c ||| c.unset) &&
    apart c.unset (savedRegs ||| frameRegs ||| argumentRegs ||| c.inn ||| c.args) &&
    (entry.a ||| entry.b ||| entry.c ||| entry.d) &&& gpr &&& word64 c.unset == 0 && (c.early == 1 && c.part == 0 || entry.old == 0#128) &&
    inside c.undef (first (word64 c.keeps)) && (freshOk c entry || c.part == 1 && c.kind == 0)

-- What AAPCS64 says of a callee's inputs.
def plainOk (c : Contract) : Bool := within c.inn argumentRegs && c.args == 0#128 && c.ret == 0#128

def contractOk (c : Contract) (k : Nat) (entry : Row) : Bool :=
  within (c.out ||| c.ret) (~~~frameRegs) && within (c.args ||| c.ret) (~~~bankRegs) && (c.kind == 0 && bodyOk c k entry ||
    c.kind == 1 && bodyOk c k entry && (plainOk c && within resultRegs c.out && (c.never == 1 || within savedRegs c.keeps)) ||
    c.kind == 2 && (plainOk c && within carriedRegs c.inn && within c.out passedRegs && within c.keeps savedRegs && c.part == 0))

def reservedOk (r : Row) (c : Contract) : Bool :=
  r.owner == 0 && c.kind == 2 && c.never == 0 && c.early == 0 && c.inn == argumentRegs && c.out == passedRegs && c.args == 0#128 &&
    c.ret == 0#128 && c.keeps == savedRegs && c.part == 0 && c.quiet == 0

def Table.rowAccepted (t : Table) (k : Nat) : Bool :=
  let r := (Table.row t) k
  if (Nat.blt r.next t.rows.length && Nat.blt r.other t.rows.length && Nat.blt r.owner t.contracts.length &&
      Nat.blt r.callee t.contracts.length) = true then
    rowOk r ((Table.row t) r.next) ((Table.row t) r.other) ((Table.contract t) r.owner) ((Table.contract t) r.callee)
  else false

def Table.contractAccepted (t : Table) (k : Nat) : Bool :=
  let c := (Table.contract t) k
  if Nat.blt c.entry t.rows.length = true then contractOk c k ((Table.row t) c.entry) else false

-- Whether p holds from k up to n.
def allFrom (p : Nat → Bool) (k n : Nat) : Bool := (List.range (n - k)).all (fun j => p (k + j))

def accept (t : Table) : Bool :=
  !t.rows.isEmpty && Nat.blt 1 t.contracts.length && reservedOk ((Table.row t) 0) ((Table.contract t) 0) &&
    allFrom (Table.contractAccepted t) 1 t.contracts.length && allFrom (Table.rowAccepted t) 1 t.rows.length

section Masks
theorem has_lt {m : Mask} {j : Nat} (h : has m j = true) : j < 128 := by
  unfold has at h
  by_cases l : j < 128
  · exact l
  · have : m.toNat < 2 ^ j := Nat.lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow this] at h
    cases h

theorem has_and (a b : Mask) (j : Nat) : has (a &&& b) j = (has a j && has b j) := by
  unfold has; rw [BitVec.toNat_and, Nat.testBit_and]

theorem has_or (a b : Mask) (j : Nat) : has (a ||| b) j = (has a j || has b j) := by
  unfold has; rw [BitVec.toNat_or, Nat.testBit_or]

theorem has_eq (a : Mask) (j : Nat) : has a j = a.getLsbD j := rfl

theorem has_not (a : Mask) (j : Nat) : has (~~~a) j = (decide (j < 128) && !has a j) := by
  rw [has_eq, has_eq, BitVec.getLsbD_not]

theorem has_zero (j : Nat) : has 0#128 j = false := by
  rw [has_eq, BitVec.getLsbD_zero]

theorem within_iff {a b : Mask} : within a b = true ↔ ∀ j, has a j = true → has b j = true := by
  unfold within
  rw [beq_iff_eq]
  constructor
  · intro h j ha
    have e : has (a &&& ~~~b) j = false := by rw [h, has_zero]
    rw [has_and, has_not, ha, decide_eq_true (has_lt ha)] at e
    cases hb : has b j with
    | true => rfl
    | false => rw [hb] at e; cases e
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [← has_eq, ← has_eq, has_and, has_not, has_zero]
    cases ha : has a j with
    | false => rfl
    | true => rw [h j ha]; cases decide (j < 128) <;> rfl
end Masks

section Words
theorem word_bit {x : Mask} {j : Nat} (l : j < 64) : (word64 x).testBit j = has x j := by
  unfold word64 has
  rw [show (18446744073709551616 : Nat) = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, decide_eq_true l, Bool.true_and]

theorem word_lt (x : Mask) : word64 x < 18446744073709551616 := Nat.mod_lt _ (by decide)

theorem nt_bit {x j : Nat} (h : x < 18446744073709551616) (l : j < 64) : (nt x).testBit j = !x.testBit j := by
  have := Nat.testBit_two_pow_sub_succ (n := 64) h j
  unfold nt
  rw [show (18446744073709551616 : Nat) = 2 ^ 64 from rfl, this, decide_eq_true l, Bool.true_and]

theorem nt_lt (x : Nat) : nt x < 18446744073709551616 := by unfold nt; omega

theorem bank_lt {j : Nat} (h : has bankRegs j = true) : j < 48 := by
  by_cases l : j < 48
  · exact l
  · have : bankRegs.toNat < 2 ^ j := Nat.lt_of_lt_of_le (show bankRegs.toNat < 2 ^ 48 by decide) (Nat.pow_le_pow_right (by omega) (by omega))
    unfold has at h
    rw [Nat.testBit_lt_two_pow this] at h
    cases h

theorem first_bit (x j : Nat) : (first x).testBit j = (x.testBit j && has bankRegs j) := by
  unfold first; rw [Nat.testBit_and]; rfl

theorem second_bit (x j : Nat) : (second x).testBit j = (x.testBit (j + 10) && has bankRegs j) := by
  unfold second; rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm]; rfl

theorem wide_bit {x j : Nat} (l : j < 64) : has (wide x) j = x.testBit j := by
  unfold wide has
  rw [BitVec.toNat_ofNat, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true l,
    decide_eq_true (Nat.lt_trans l (by decide : 64 < 128)), Bool.true_and, Bool.true_and]

theorem wide_lt {x j : Nat} (h : has (wide x) j = true) : j < 64 := by
  unfold wide has at h
  rw [BitVec.toNat_ofNat, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_decide_eq_true h.2.1

theorem first_lt (x : Nat) : first x < 18446744073709551616 := Nat.and_lt_two_pow (n := 64) x (by decide)
theorem second_lt (x : Nat) : second x < 18446744073709551616 := Nat.and_lt_two_pow (n := 64) _ (by decide)
theorem and_lt {x y : Nat} (h : y < 18446744073709551616) : x &&& y < 18446744073709551616 := Nat.and_lt_two_pow (n := 64) x h
theorem or_lt {x y : Nat} (h : x < 18446744073709551616) (g : y < 18446744073709551616) : x ||| y < 18446744073709551616 :=
  Nat.or_lt_two_pow (n := 64) h g

theorem inside_ok {a b j : Nat} (s : b < 18446744073709551616) (h : inside a b = true) (l : j < 64) (x : a.testBit j = true) :
    b.testBit j = true := by
  unfold inside at h
  have := congrArg (fun y : Nat => y.testBit j) (beq_iff_eq.mp h)
  rw [Nat.testBit_and, nt_bit s l, x, Nat.zero_testBit, Bool.true_and] at this
  cases e : b.testBit j with
  | true => rfl
  | false => rw [e] at this; cases this

-- A bit that is masked out.
theorem and_zero {a b j : Nat} (h : a &&& b = 0) (x : a.testBit j = true) : b.testBit j = false := by
  have := congrArg (fun y : Nat => y.testBit j) h
  rw [Nat.testBit_and, x, Nat.zero_testBit, Bool.true_and] at this
  exact this

theorem one_bit {a j : Nat} (h : (a &&& 2 ^ j == 0) = false ∨ a.testBit j = true) : a.testBit j = true := by
  rcases h with h | h
  · cases e : a.testBit j with
    | true => rfl
    | false =>
      have : a &&& 2 ^ j = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases k : j = i
        · subst k; rw [e]; rfl
        · rw [decide_eq_false k, Bool.and_false]
      rw [this] at h; cases h
  · exact h

theorem bit_one {a j : Nat} (h : a.testBit j = true) : (a &&& 2 ^ j == 0) = false := by
  cases e : a &&& 2 ^ j == 0 with
  | false => rfl
  | true => have := and_zero (beq_iff_eq.mp e) h; rw [Nat.testBit_two_pow_self] at this; cases this

theorem fold_all (p : Nat → Bool) : ∀ (l : List Nat) (b : Bool), l.foldl (fun b j => b && p j) b = true → b = true ∧ ∀ j ∈ l, p j = true
  | [], _, h => ⟨h, fun _ m => by cases m⟩
  | x :: l, b, h => by
    obtain ⟨a, r⟩ := fold_all p l _ h
    rw [Bool.and_eq_true] at a
    refine ⟨a.1, fun j m => ?_⟩
    cases m with
    | head => exact a.2
    | tail _ m => exact r j m

theorem every_ok {p : Nat → Bool} (h : every p = true) {j : Nat} (b : has bankRegs j = true) : p j = true := by
  unfold every at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨a, r⟩ := fold_all p _ _ h.1.1
  obtain ⟨a', r'⟩ := fold_all p _ _ h.1.2
  obtain ⟨a'', r''⟩ := fold_all p _ _ h.2
  have all : ∀ j, j < 48 → has bankRegs j = true → (j = 19 ∨ j ∈ [20, 21, 22, 23, 24]) ∨ (j = 25 ∨ j ∈ [26, 27, 28, 40, 41]) ∨
      j = 42 ∨ j ∈ [43, 44, 45, 46, 47] := by decide
  rcases all j (bank_lt b) b with (e | m) | (e | m) | e | m <;> first | (rw [e]; assumption) | exact r j m | exact r' j m | exact r'' j m
end Words

end Proof
