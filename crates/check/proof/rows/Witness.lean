prelude
import Simulation

-- A function that saves x19, restores it, reads what the save has left there and copies it to where x1 points; the save and
-- the restore are left out of the C.
namespace Proof.Witness
open Spec

def home : Nat := 0x7ffffff0
def frame : Nat := 0x7ffffff0 * 4294967296 + 0x80000000
def bank : Nat := 0xff001ff80000
def x19 : Nat := 0x80000
def kept : Nat := bank + x19 * 1024
def sp : Mask := 0x80000000#128
def here : Mask := 0x80000003#128
def slots : Mask := resultRegs

def row (kind next : Nat) (names sets reads writes loc : Mask) (base made low high moves a bank : Nat) : Row :=
  ⟨kind, next, next, 0, 1, 0, names, sets, reads, writes, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, loc, 0#128, slots, 0#128, 0#128, base, made, low, high, moves, a, 0, 0, 0, bank⟩

-- str x19, [sp]
def save : Row := row 0 3 sp 0#128 (sp ||| 0x80000#128) 0#128 here frame 0 home (home + 8) x19 frame bank
-- ldr x19, [sp]
def restore : Row := row 0 5 sp 0#128 sp 0x80000#128 here frame 0 home home x19 frame (kept - x19)

def table : Table where
  contracts := [
    ⟨0, 2, 0, 0, argumentRegs, passedRegs, 0#128, 0#128, savedRegs, 0#128, 0, 0, 0, 0, 0, fun _ => 0⟩,
    ⟨1, 1, 0, 0, argumentRegs, resultRegs, 0#128, 0#128, savedRegs, 0#128, 0, x19, 0, 0, 0, fun n => if n = 19 then home else 0⟩]
  rows := [
    ⟨4, 0, 0, 0, 0, 0, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    -- sub sp, sp, #16
    { row 0 2 sp sp sp sp 0#128 entrySp frame 0 0 0 entrySp bank with load := here, slot := argumentRegs, store := sp },
    save,
    -- mov x19, x0
    row 0 4 1#128 0x80000#128 1#128 0x80000#128 here 0 0 0 0 0 frame kept,
    restore,
    -- ldr x2, [sp]
    row 0 6 sp 4#128 sp 4#128 here 0 0 0 0 0 frame kept,
    -- str x2, [x1]
    row 0 7 6#128 0#128 6#128 0#128 (here ||| 4#128) 0 0 0 0 0 frame kept,
    -- add sp, sp, #16
    { row 0 8 sp sp sp sp here frame entrySp 0 0 0 frame kept with store := sp },
    -- ret
    row 2 0 0#128 0#128 0#128 0#128 0#128 entrySp 0 0 0 0 entrySp kept]

theorem accepted : accept table = true := by decide

abbrev Memory := Int → Int
def eight (p x : Int) : Prop := p ≤ x ∧ x < p + 8
open Classical in
noncomputable def put (m : Memory) (p v : Int) : Memory := fun x => if eight p x then v else m x

noncomputable def arm (k : Nat) (f : Nat → Int) (m : Memory) (_ : Unit) : Deed Int Int := match k with
  | 1 => ⟨fun _ => f 31 - 16, m, true, 0⟩
  | 2 => ⟨f, put m (f 31) (f 19), true, 0⟩
  | 3 => ⟨fun _ => f 0, m, true, 0⟩
  | 4 => ⟨fun _ => m (f 31), m, true, 0⟩
  | 5 => ⟨fun _ => m (f 31), m, true, 0⟩
  | 6 => ⟨f, put m (f 1) (f 2), true, 0⟩
  | 7 => ⟨fun _ => f 31 + 16, m, true, 0⟩
  | _ => ⟨f, m, true, 0⟩

def stores (k : Nat) (f : Nat → Int) (_ : Memory) (_ : Unit) : Int → Prop := match k with
  | 2 => eight (f 31)
  | 6 => eight (f 1)
  | _ => fun _ => False

-- The C does nothing for the save and the restore.
noncomputable def c (k : Nat) (f : Nat → Int) (m : Memory) (i : Unit) : Deed Int Int := match k with
  | 2 => ⟨f, m, true, 0⟩
  | 4 => ⟨f, m, true, 0⟩
  | k => arm k f m i

noncomputable def world : World Int Int Unit where
  arm := arm
  c := c
  place k f _ _ := if k = 6 then f 1 else f 31
  stores := stores
  known _ _ := True
  point v := v
  resolve a := if a = 7 then some 1 else none
  link _ := 0
  zero := 0
  junk _ := 5

theorem put_in {m : Memory} {p v x : Int} (h : eight p x) : put m p v x = v := by unfold put; exact ite_eq_left h
theorem put_out {m : Memory} {p v x : Int} (h : ¬ eight p x) : put m p v x = m x := by unfold put; exact ite_eq_right h

theorem still {r : Row} (z : r.moves = 0) (o : Int) (j : Nat) : ¬ Moves r o j := by
  rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> rw [z, Nat.zero_testBit] at h <;> cases h

theorem moves19 {r : Row} (h : r.moves = x19) : Moves r 0 19 := ⟨by decide, .inl ⟨rfl, by rw [h]; decide⟩⟩

theorem only19 {r : Row} (h : r.moves = x19) {o : Int} {j : Nat} (m : Moves r o j) : o = 0 ∧ j = 19 := by
  obtain ⟨b, m⟩ := m
  have l := bank_lt b
  have one : ∀ j, j < 48 → x19.testBit j = true → j = 19 := by decide
  have two : ∀ j, j < 48 → has bankRegs j = true → x19.testBit (j + 10) = false := by decide
  rw [h] at m
  rcases m with ⟨o, m⟩ | ⟨_, m⟩
  · exact ⟨o, one j l m⟩
  · rw [two j l b] at m; cases m

theorem faithful : Faithful table world := by
  intro k r h _ _ f m i _
  have lt : k < 9 := (List.getElem?_eq_some_iff.mp h).1
  match k, lt with
  | 0, _ | 1, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ => cases h; exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | 2, _ =>
    cases h
    have all : ∀ {p x : Int}, eight p x → Omits save p x := fun {p x} h => ⟨0, 19, moves19 rfl, by decide, by decide, by have := h.1; omega, by have := h.2; omega⟩
    exact ⟨rfl, rfl, fun x no => (put_out (fun h => no (all h))).symm, fun j s => by rw [show save.sets = 0#128 from rfl, has_zero] at s; cases s⟩
  | 4, _ =>
    cases h
    exact ⟨rfl, rfl, fun _ _ => rfl, fun j s => by rw [show restore.sets = 0#128 from rfl, has_zero] at s; cases s⟩

theorem pick31 {m : Mask} {f : Nat → Int} (h : has m 31 = true) : world.pick m f 31 = f 31 := by
  unfold World.pick; rw [ite_eq_left h]

theorem placed : Placed table world := by
  refine ⟨fun _ _ h => h, fun k r h f m i zero o _ => ?_⟩
  have lt : k < 9 := (List.getElem?_eq_some_iff.mp h).1
  have one : ∀ n, n < 32 → (entrySp.testBit n = true ∨ frame.testBit n = true) → n = 31 := by decide
  obtain ⟨n, l, b, o⟩ := o
  match k, lt with
  | 0, _ | 3, _ | 5, _ | 6, _ => cases h; exact absurd b (by rw [show Row.base _ = 0 from rfl, Nat.zero_testBit]; exact Bool.false_ne_true)
  | 1, _ =>
    cases h
    have e := one n l (.inl b)
    subst e
    have o : zero = f 31 - 2147483648 := o
    refine ⟨fun h => absurd rfl h, fun x h => h.elim, fun d l b => ?_⟩
    show world.pick sp f 31 - 16 = zero + 2147483632
    rw [pick31 (by decide)]; omega
  | 2, _ =>
    cases h
    have e := one n l (.inr b)
    subst e
    have o : zero = f 31 - 2147483632 := o
    have p : world.pick save.reads f 31 = f 31 := pick31 (by decide)
    refine ⟨fun _ => ?_, fun x h => ?_, fun d _ b => absurd b (by rw [show Row.made _ = 0 from rfl, Nat.zero_testBit]; exact Bool.false_ne_true)⟩
    · show world.pick save.reads f 31 = zero + 2147483632
      rw [p]; omega
    · have h : eight (world.pick save.reads f 31) x := h
      rw [p] at h
      obtain ⟨a, b⟩ := h
      refine ⟨rfl, ?_, ?_⟩
      · show zero + 2147483632 ≤ x; omega
      · show x < zero + 2147483640; omega
  | 4, _ =>
    cases h
    have e := one n l (.inr b)
    subst e
    have o : zero = f 31 - 2147483632 := o
    refine ⟨fun _ => ?_, fun x h => h.elim, fun d _ b => absurd b (by rw [show Row.made _ = 0 from rfl, Nat.zero_testBit]; exact Bool.false_ne_true)⟩
    show world.pick sp f 31 = zero + 2147483632
    rw [pick31 (by decide)]; omega
  | 7, _ =>
    cases h
    have e := one n l (.inr b)
    subst e
    have o : zero = f 31 - 2147483632 := o
    refine ⟨fun h => absurd rfl h, fun x h => h.elim, fun d l b => ?_⟩
    show world.pick sp f 31 + 16 = zero + 2147483648
    rw [pick31 (by decide)]; omega
  | 8, _ =>
    cases h
    exact ⟨fun h => absurd rfl h, fun x h => h.elim, fun d _ b => absurd b (by rw [show Row.made _ = 0 from rfl, Nat.zero_testBit]; exact Bool.false_ne_true)⟩

-- The run: outside code calls the function through a pointer, and stops when it is back.
def heap : Int := 5000
def top' : Int := 1000000
def input : Nat → Input Int Int Unit Unit
  | 0 => .call (fun _ => 0) (fun _ => False) () 7 (fun j => if j = 1 then heap else 7) (fun _ => 7)
  | 9 => .stop
  | _ => .go () (fun _ => False)
def env (seen : List (Event Int Int Unit)) : Input Int Int Unit Unit := input seen.length
def regs : Nat → Int := fun j => if j = 31 then top' else 77
def start : Arm Int Int := ⟨.outside 0, regs, false, fun _ => 0, [], fun _ => true, fun _ => false, fun _ => none⟩
def called : Nat → Int := over savedRegs regs (over argumentRegs (fun j => if j = 1 then heap else 7) (fun _ => 7))
def caller : Frame Int := ⟨.outside 0, called, false, fun _ => true, fun _ => false⟩

-- What each step finds. v is what the bytes of the save hold.
structure At (v : Int) (k : Nat) (low : Int) (s : Arm Int Int) : Prop where
  mode : s.mode = .run k
  sp : s.regs 31 = low
  heap : s.regs 1 = heap
  fp : s.regs 29 = 77
  lr : s.regs 30 = 7
  x19 : k ≤ 2 → s.regs 19 = 77
  x2 : k = 6 → s.regs 2 = v
  left : 3 ≤ k → k ≤ 5 → s.mem (top' - 16) = v
  stack : s.stack = [caller]
  saves : ∀ a, s.saves a ≠ none → a = top' - 16
  void : ∀ j, s.void j = false

theorem all_set {s : Arm Int Int} (void : ∀ j, s.void j = false) (v : Option (Nat → Int)) : lax v (blank table 1 s.own s.void) s.regs = s.regs := by
  have : ∀ j, blank table 1 s.own s.void j = false := fun j => by
    unfold blank undefined
    show (has bankRegs j && (0 : Nat).testBit j && s.own j || s.void j) = false
    rw [Nat.zero_testBit, Bool.and_false, Bool.false_and, void j]; rfl
  unfold lax
  split
  · rfl
  · funext j; rw [this j]; rfl

-- A row that goes on to the next.
theorem go {k next : Nat} {r : Row} {s : Arm Int Int} (junk : Option (Junk Int Int)) (hr : table.rows[k]? = some r) (hk : r.kind = 0) (hn : r.next = next)
    (ow : r.owner = 1) (hm : s.mode = .run k) (void : ∀ j, s.void j = false) (ha : (arm k (world.pick r.reads s.regs) s.mem ()).taken = true)
    (fits : ∀ zero, Origin world r s.regs zero → Fits r zero)
    (calm : r.base = 0 → ∀ a, s.saves a ≠ none → ¬ hits (stores k (world.pick r.reads s.regs) s.mem ()) a) :
    ∃ (s' : Arm Int Int) (e : Event Int Int Unit), armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ s'.mode = .run next ∧
      s'.regs = over r.writes (fun j => (found r s.saves (world.place k (world.pick r.reads s.regs) s.mem ()) j).getD ((arm k (world.pick r.reads s.regs) s.mem ()).regs j)) s.regs ∧
      s'.stack = s.stack ∧ s'.saves = stored r (stores k (world.pick r.reads s.regs) s.mem ()) s.regs s.saves (world.place k (world.pick r.reads s.regs) s.mem ()) ∧
      (∀ j, s'.void j = false) ∧ s'.mem = written r junk (world.place k (world.pick r.reads s.regs) s.mem ()) (arm k (world.pick r.reads s.regs) s.mem ()).mem ∧
      e.sight = ⟨.row next, none⟩ ∧ e.mem = s'.mem := by
  have seen : ∀ v, lax v (blank table r.owner s.own s.void) s.regs = s.regs := fun v => by rw [ow]; exact all_set void v
  unfold armStep
  dsimp only
  rw [hm]
  dsimp only
  rw [hr]
  dsimp only
  rw [seen, ite_eq_right (fun h => by obtain ⟨_, _, _, h, _⟩ := h; exact h), ite_eq_right (fun h => h trivial), ite_eq_right (fun ⟨z, o, h⟩ => h (fits z o)),
    ite_eq_right (fun ⟨b, a, n, h⟩ => calm b a n h), ite_eq_left hk]
  have ha : (world.arm k (world.pick r.reads s.regs) s.mem ()).taken = true := ha
  rw [ite_eq_left ha, hn]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun j => by dsimp only; rw [void j, Bool.and_false], rfl, rfl, rfl⟩

theorem stored_none {r : Row} {stores : Int → Prop} {A : Nat → Int} {S : Int → Option Int} {p a : Int} (h : stored r stores A S p a ≠ none) :
    (∃ j, has r.writes j = false ∧ Moves r (a - p) j) ∨ S a ≠ none := by
  unfold stored at h
  split at h
  · rename_i e; exact .inl e
  · split at h
    · exact absurd rfl h
    · exact .inr h

theorem found_none {r : Row} (z : r.moves = 0) (S : Int → Option Int) (p : Int) (j : Nat) : found r S p j = none := by
  unfold found; rw [ite_eq_right (still z _ _), ite_eq_right (still z _ _)]

theorem written_all {r : Row} (no : ∀ p x, ¬ Omits r p x) (junk : Option (Junk Int Int)) (p : Int) (m : Memory) : written r junk p m = m := by
  unfold written
  split
  · rfl
  · funext x; rw [ite_eq_right (no p x)]

-- One more step of the run.
structure Here (junk : Nat → Option (Junk Int Int)) (n : Nat) (l : List (Sight Unit)) (P : Arm Int Int → Prop) (Q : List (Event Int Int Unit) → Prop) : Prop where
  ran : ∃ h s, original table world env start n junk = (h, .at s) ∧ h.length = n ∧ h.map Event.sight = l ∧ P s ∧ Q h

theorem more {junk : Nat → Option (Junk Int Int)} {n : Nat} {l : List (Sight Unit)} {v : Sight Unit} {P P' : Arm Int Int → Prop} {Q Q' : List (Event Int Int Unit) → Prop}
    (at' : Here junk n l P Q) (step : ∀ s h, P s → Q h → h.length = n → ∃ s' e, armStep table world s (input n, junk n) = .next s' e ∧ e.sight = v ∧ P' s' ∧ Q' (h ++ [e])) :
    Here junk (n + 1) (l ++ [v]) P' Q' := by
  obtain ⟨h, s, run', len, sights, p, q⟩ := at'.ran
  obtain ⟨s', e, go, v', p', q'⟩ := step s h p q len
  refine ⟨h ++ [e], s', ?_, by rw [List.length_append, len]; rfl, by rw [List.map_append, sights, ← v']; rfl, p', q'⟩
  unfold original
  unfold run
  rw [show run (armStep table world) env junk start n = (h, .at s) from run']
  dsimp only
  rw [show env h = input n by unfold env; rw [len], go]

theorem no_base {r : Row} (h : r.base = 0) {f : Nat → Int} : ∀ zero, Origin world r f zero → Fits r zero := fun _ ⟨n, _, b, _⟩ => by
  rw [h, Nat.zero_testBit] at b; cases b

theorem at_sp {r : Row} (h : r.base = entrySp ∨ r.base = frame) {f : Nat → Int} {zero : Int} (o : Origin world r f zero) : zero = f 31 - (r.base / 4294967296 : Nat) := by
  obtain ⟨n, l, b, o⟩ := o
  have one : ∀ n, n < 32 → (entrySp.testBit n = true ∨ frame.testBit n = true) → n = 31 := by decide
  rw [one n l (by rcases h with h | h <;> rw [h] at b <;> simp only [b, true_or, or_true])] at o
  exact o

theorem calm_of {k : Nat} {f : Nat → Int} {m : Memory} {S : Int → Option Int} (h : ∀ x, ¬ stores k f m () x) (b : Prop) :
    b → ∀ a, S a ≠ none → ¬ hits (stores k f m ()) a := fun _ _ _ ⟨x, s, _⟩ => h x s

variable {v : Int} {s : Arm Int Int} (junk : Option (Junk Int Int))

theorem step1 (h : At v 1 top' s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 2, none⟩ ∧ At v 2 (top' - 16) s' := by
  obtain ⟨s', e, step, mode, regs, stack, saves, void, _, sight, _⟩ := go (k := 1) junk rfl rfl rfl rfl h.mode h.void rfl
    (fun zero o => by
      have o := at_sp (.inl rfl) o
      rw [h.sp] at o
      have o : zero = 1000000 - 2147483648 := o
      refine ⟨fun _ => ?_, fun w => absurd w (by decide)⟩
      show 0 ≤ zero + 2147483632 ∧ zero + 2147483632 < 18446744073709551616
      omega) (calm_of (k := 1) (fun _ h => h) _)
  have keep : ∀ j, has sp j = false → s'.regs j = s.regs j := fun j n => by rw [regs]; exact over_out n
  refine ⟨s', e, step, sight, ⟨mode, ?_, ?_, ?_, (keep _ (by decide)).trans h.lr, fun _ => ?_, fun e => (by cases e), fun e => absurd e (by decide), stack.trans h.stack, fun a n => ?_, void⟩⟩
  · rw [regs, over_in (by decide), found_none rfl]
    show world.pick sp s.regs 31 - 16 = _
    rw [pick31 (by decide), h.sp]
  · rw [keep _ (by decide)]; exact h.heap
  · rw [keep _ (by decide)]; exact h.fp
  · rw [keep _ (by decide)]; exact h.x19 (by decide)
  · rw [saves] at n
    exact (stored_none n).elim (fun ⟨_, _, m⟩ => absurd m (still rfl _ _)) (h.saves a)

-- What the bytes of the save hold.
def left (junk : Option (Junk Int Int)) : Int := match junk with
  | none => 77
  | some g => g.bytes (top' - 16)

theorem step2 (h : At v 2 (top' - 16) s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 3, none⟩ ∧ At (left junk) 3 (top' - 16) s' := by
  have p : world.pick save.reads s.regs 31 = top' - 16 := by rw [pick31 (by decide), h.sp]
  obtain ⟨s', e, step, mode, regs, stack, saves, void, mem, sight, _⟩ := go (k := 2) junk rfl rfl rfl rfl h.mode h.void rfl
    (fun zero o => by
      have o := at_sp (.inr rfl) o
      rw [h.sp] at o
      have o : zero = 1000000 - 16 - 2147483632 := o
      refine ⟨fun w => absurd rfl w, fun _ => ?_⟩
      show (0 ≤ zero + 2147483632 ∧ zero + 2147483632 < 18446744073709551616) ∧ zero + 2147483640 ≤ 18446744073709551616
      omega) (fun b => absurd b (by decide))
  have keep : ∀ j, s'.regs j = s.regs j := fun j => by rw [regs]; exact over_out (has_zero j)
  have all : ∀ {x : Int}, eight (top' - 16) x → Omits save (top' - 16) x := fun {x} h => ⟨0, 19, moves19 rfl, by decide, by decide, by have := h.1; omega, by have := h.2; omega⟩
  refine ⟨s', e, step, sight, ⟨mode, (keep _).trans h.sp, (keep _).trans h.heap, (keep _).trans h.fp, (keep _).trans h.lr, fun e => absurd e (by decide), fun e => (by cases e), fun _ _ => ?_, stack.trans h.stack, fun a n => ?_, void⟩⟩
  · rw [mem]
    show written save junk (world.pick save.reads s.regs 31) (put s.mem (world.pick save.reads s.regs 31) (world.pick save.reads s.regs 19)) (top' - 16) = _
    rw [p]
    have own : eight (top' - 16) (top' - 16) := ⟨Int.le_refl _, by omega⟩
    unfold written left
    split
    · rw [put_in own]
      show (if has save.reads 19 then s.regs 19 else 0) = 77
      rw [ite_eq_left (by decide), h.x19 (by decide)]
    · rw [ite_eq_left (all own)]
  · rw [saves] at n
    have at' : world.place 2 (world.pick save.reads s.regs) s.mem () = top' - 16 := p
    rw [at'] at n
    rcases stored_none n with ⟨_, _, m⟩ | n
    · have := (only19 rfl m).1; omega
    · exact h.saves a n

theorem step3 (h : At v 3 (top' - 16) s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 4, none⟩ ∧ At v 4 (top' - 16) s' := by
  obtain ⟨s', e, step, mode, regs, stack, saves, void, mem, sight, _⟩ := go (k := 3) junk rfl rfl rfl rfl h.mode h.void rfl (no_base rfl) (calm_of (k := 3) (fun _ h => h) _)
  have keep : ∀ j, has 0x80000#128 j = false → s'.regs j = s.regs j := fun j n => by rw [regs]; exact over_out n
  refine ⟨s', e, step, sight, ⟨mode, (keep _ (by decide)).trans h.sp, (keep _ (by decide)).trans h.heap, (keep _ (by decide)).trans h.fp, (keep _ (by decide)).trans h.lr,
    fun e => absurd e (by decide), fun e => (by cases e), fun _ _ => ?_, stack.trans h.stack, fun a n => ?_, void⟩⟩
  · rw [mem, written_all (fun p x ⟨o, j, m, _⟩ => still rfl o j m)]; exact h.left (by decide) (by decide)
  · rw [saves] at n
    exact (stored_none n).elim (fun ⟨_, _, m⟩ => absurd m (still rfl _ _)) (h.saves a)

theorem step4 (h : At v 4 (top' - 16) s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 5, none⟩ ∧ At v 5 (top' - 16) s' := by
  have p : world.pick restore.reads s.regs 31 = top' - 16 := by rw [pick31 (by decide), h.sp]
  obtain ⟨s', e, step, mode, regs, stack, saves, void, mem, sight, _⟩ := go (k := 4) junk rfl rfl rfl rfl h.mode h.void rfl
    (fun zero o => by
      have o := at_sp (.inr rfl) o
      rw [h.sp] at o
      have o : zero = 1000000 - 16 - 2147483632 := o
      refine ⟨fun w => absurd rfl w, fun _ => ?_⟩
      show (0 ≤ zero + 2147483632 ∧ zero + 2147483632 < 18446744073709551616) ∧ zero + 2147483632 ≤ 18446744073709551616
      omega) (calm_of (k := 4) (fun _ h => h) _)
  have keep : ∀ j, has 0x80000#128 j = false → s'.regs j = s.regs j := fun j n => by rw [regs]; exact over_out n
  refine ⟨s', e, step, sight, ⟨mode, (keep _ (by decide)).trans h.sp, (keep _ (by decide)).trans h.heap, (keep _ (by decide)).trans h.fp, (keep _ (by decide)).trans h.lr, fun e => absurd e (by decide),
    fun e => (by cases e), fun _ _ => ?_, stack.trans h.stack, fun a n => ?_, void⟩⟩
  · rw [mem, written_all (fun p x ⟨o, j, m, w, _⟩ => by rw [(only19 rfl m).2] at w; exact absurd w (by decide))]; exact h.left (by decide) (by decide)
  · rw [saves] at n
    rcases stored_none n with ⟨j, w, m⟩ | n
    · rw [(only19 rfl m).2] at w; exact absurd w (by decide)
    · exact h.saves a n

theorem step5 (h : At v 5 (top' - 16) s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 6, none⟩ ∧ At v 6 (top' - 16) s' := by
  have p : world.pick sp s.regs 31 = top' - 16 := by rw [pick31 (by decide), h.sp]
  obtain ⟨s', e, step, mode, regs, stack, saves, void, mem, sight, _⟩ := go (k := 5) junk rfl rfl rfl rfl h.mode h.void rfl (no_base rfl) (calm_of (k := 5) (fun _ h => h) _)
  have keep : ∀ j, has 4#128 j = false → s'.regs j = s.regs j := fun j n => by rw [regs]; exact over_out n
  refine ⟨s', e, step, sight, ⟨mode, (keep _ (by decide)).trans h.sp, (keep _ (by decide)).trans h.heap, (keep _ (by decide)).trans h.fp, (keep _ (by decide)).trans h.lr,
    fun e => absurd e (by decide), fun _ => ?_, fun _ e => absurd e (by decide), stack.trans h.stack, fun a n => ?_, void⟩⟩
  · rw [regs, over_in (by decide), found_none rfl]
    show s.mem (world.pick sp s.regs 31) = v
    rw [p]; exact h.left (by decide) (by decide)
  · rw [saves] at n
    exact (stored_none n).elim (fun ⟨_, _, m⟩ => absurd m (still rfl _ _)) (h.saves a)

theorem step6 (h : At v 6 (top' - 16) s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 7, none⟩ ∧ At v 7 (top' - 16) s' ∧ e.mem heap = v := by
  have p : world.pick 6#128 s.regs 1 = heap := by unfold World.pick; rw [ite_eq_left (by decide), h.heap]
  have q : world.pick 6#128 s.regs 2 = v := by unfold World.pick; rw [ite_eq_left (by decide), h.x2 rfl]
  obtain ⟨s', e, step, mode, regs, stack, saves, void, mem, sight, same⟩ := go (k := 6) junk rfl rfl rfl rfl h.mode h.void rfl (no_base rfl) (fun _ a n => by
    rw [h.saves a n]
    rintro ⟨x, t, l, u⟩
    have t : eight (world.pick 6#128 s.regs 1) x := t
    rw [p] at t
    have t1 : (5000 : Int) ≤ x := t.1
    have t2 : x < (5000 : Int) + 8 := t.2
    have l : (1000000 : Int) - 16 ≤ x := l
    omega)
  have keep : ∀ j, s'.regs j = s.regs j := fun j => by rw [regs]; exact over_out (has_zero j)
  refine ⟨s', e, step, sight, ⟨mode, (keep _).trans h.sp, (keep _).trans h.heap, (keep _).trans h.fp, (keep _).trans h.lr,
    fun e => absurd e (by decide), fun e => (by cases e), fun _ e => absurd e (by decide), stack.trans h.stack, fun a n => ?_, void⟩, ?_⟩
  · rw [saves] at n
    exact (stored_none n).elim (fun ⟨_, _, m⟩ => absurd m (still rfl _ _)) (h.saves a)
  · rw [same, mem, written_all (fun p x ⟨o, j, m, _⟩ => still rfl o j m)]
    show put s.mem (world.pick 6#128 s.regs 1) (world.pick 6#128 s.regs 2) heap = v
    rw [p, q, put_in ⟨Int.le_refl _, by omega⟩]

theorem step7 (h : At v 7 (top' - 16) s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.row 8, none⟩ ∧ At v 8 top' s' := by
  obtain ⟨s', e, step, mode, regs, stack, saves, void, _, sight, _⟩ := go (k := 7) junk rfl rfl rfl rfl h.mode h.void rfl
    (fun zero o => by
      have o := at_sp (.inr rfl) o
      rw [h.sp] at o
      have o : zero = 1000000 - 16 - 2147483632 := o
      refine ⟨fun _ => ?_, fun w => absurd w (by decide)⟩
      show 0 ≤ zero + 2147483648 ∧ zero + 2147483648 < 18446744073709551616
      omega) (calm_of (k := 7) (fun _ h => h) _)
  have keep : ∀ j, has sp j = false → s'.regs j = s.regs j := fun j n => by rw [regs]; exact over_out n
  refine ⟨s', e, step, sight, ⟨mode, ?_, (keep _ (by decide)).trans h.heap, (keep _ (by decide)).trans h.fp, (keep _ (by decide)).trans h.lr, fun e => absurd e (by decide),
    fun e => (by cases e), fun _ e => absurd e (by decide), stack.trans h.stack, fun a n => ?_, void⟩⟩
  · rw [regs, over_in (by decide), found_none rfl]
    show world.pick sp s.regs 31 + 16 = _
    rw [pick31 (by decide), h.sp]; omega
  · rw [saves] at n
    exact (stored_none n).elim (fun ⟨_, _, m⟩ => absurd m (still rfl _ _)) (h.saves a)

-- The state in which the function is entered, and the one in which outside code goes on.
def entered : Arm Int Int := ⟨.outside 0, called, false, fun _ => 0, [caller], fun _ => true, fun _ => false, fun _ => none⟩

theorem called31 : called 31 = top' := by unfold called; rw [over_in (by decide)]; rfl
theorem called29 : called 29 = 77 := by unfold called; rw [over_in (by decide)]; rfl
theorem called30 : called 30 = 7 := by unfold called; rw [over_out (by decide), over_in (by decide)]; rfl
theorem called19 : called 19 = 77 := by unfold called; rw [over_in (by decide)]; rfl
theorem called1 : called 1 = heap := by unfold called; rw [over_out (by decide), over_in (by decide)]; rfl

theorem step0 (v : Int) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit), armStep table world start (input 0, junk) = .next s' e ∧ e.sight = ⟨.row 1, some ()⟩ ∧ At v 1 top' s' := by
  have none : ∀ {p : Prop}, ¬ (p ∧ ∃ a : Int, a < world.point (called 31) ∧ (Option.none : Option Int) ≠ Option.none) := fun ⟨_, _, _, h⟩ => h rfl
  have e1 : armStep table world start (input 0, junk) = armEnter table world 1 true true false (junk.map Junk.shown) (some ()) entered := by
    show armStep table world start (.call (fun _ => 0) (fun _ => False) () 7 (fun j => if j = 1 then heap else 7) (fun _ => 7), junk) = _
    unfold armStep start
    dsimp only
    rw [ite_eq_right (show ¬ Spec.quiet table 0 = true by decide), show world.resolve 7 = some 1 from rfl]
    dsimp only
    rw [ite_eq_right (fun ⟨_, h, _⟩ => h rfl)]
    rfl
  have e2 : armEnter table world 1 true true false (junk.map Junk.shown) (some ()) entered =
      .next ⟨.run 1, called, true, fun _ => 0, [caller], fun _ => true, unsets 0#128 fun _ => false, above (world.point (called 31)) fun _ => .none⟩
        (world.note (.row 1) (some ()) fun _ => 0) := by
    unfold armEnter entered
    rw [show table.contracts[1]? = some ((Table.contract table) 1) from rfl]
    dsimp only
    rw [ite_eq_right none, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (fun h => h (fun x => absurd x (by decide)))]
    rfl
  refine ⟨_, _, e1.trans e2, rfl, ⟨rfl, called31, called1, called29, called30, fun _ => called19, fun e => (by cases e), fun e => absurd e (by decide), rfl, fun a n => ?_, fun j => ?_⟩⟩
  · exact absurd (show above _ (fun _ => .none) a = .none by unfold above; split <;> rfl) n
  · show (has volatileRegs j && (has 0#128 j || false)) = false
    rw [has_zero]; exact Bool.and_false _

def return' : Row := row 2 0 0#128 0#128 0#128 0#128 0#128 entrySp 0 0 0 0 entrySp kept

theorem step8 (h : At v 8 top' s) : ∃ (s' : Arm Int Int) (e : Event Int Int Unit),
    armStep table world s (.go () (fun _ => False), junk) = .next s' e ∧ e.sight = ⟨.outside 0, none⟩ ∧ s'.mode = .outside 0 ∧ ∀ a, s'.saves a ≠ none → a = top' - 16 := by
  have seen : ∀ v, lax v (blank table return'.owner s.own s.void) s.regs = s.regs := fun v => all_set h.void v
  have back : ∀ v, ¬ Strays (over return'.writes v s.regs) s.stack := fun v => by
    rw [h.stack]; exact fun n => n ((over_out (has_zero 30)).trans (h.lr.trans called30.symm))
  -- the step as it is, up to the return
  have e1 : ∃ t : Arm Int Int, t.stack = [caller] ∧ (∀ a, t.saves a ≠ none → a = top' - 16) ∧ armStep table world s (.go () (fun _ => False), junk) =
      armReturn table world (vow table 1) (junk.map Junk.shown) (none : Option Unit) t (over 0#128 (fun j =>
        (found return' s.saves (world.pick 0#128 s.regs 31) j).getD (world.pick 0#128 s.regs j)) s.regs) := by
    unfold armStep
    dsimp only
    rw [h.mode]
    dsimp only
    rw [show table.rows[8]? = some return' from rfl]
    dsimp only
    rw [seen, ite_eq_right (fun ⟨_, _, _, h, _⟩ => h), ite_eq_right (fun h => h trivial), ite_eq_right (fun ⟨z, o, f⟩ => f ⟨fun w => absurd rfl w, fun w => absurd w (by decide)⟩),
      ite_eq_right (fun ⟨b, _⟩ => absurd b (by decide)), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (back _)]
    refine ⟨_, ?_, ?_, rfl⟩
    · exact h.stack
    · exact fun a n => (stored_none (r := return') n).elim (fun ⟨_, _, m⟩ => absurd m (still rfl _ _)) (h.saves a)
  obtain ⟨t, stack, lies, e1⟩ := e1
  rw [e1]
  unfold armReturn
  dsimp only
  rw [stack]
  dsimp only
  rw [ite_eq_right (fun n => n (fun _ => by
    show over 0#128 _ s.regs 29 = called 29
    rw [over_out (has_zero 29), h.fp, called29]))]
  refine ⟨_, _, rfl, rfl, rfl, fun a n => lies a fun e => n ?_⟩
  show above _ t.saves a = none
  unfold above; split
  · rfl
  · exact e

def sights : List (Sight Unit) := [⟨.row 1, some ()⟩, ⟨.row 2, none⟩, ⟨.row 3, none⟩, ⟨.row 4, none⟩, ⟨.row 5, none⟩,
  ⟨.row 6, none⟩, ⟨.row 7, none⟩, ⟨.row 8, none⟩, ⟨.outside 0, none⟩]

-- What the run has decided after so many steps.
def course : Nat → List (Sight Unit) × Option End
  | _ + 10 => (sights, some (.halt .finished))
  | n => (sights.take n, none)

theorem course_calm (n : Nat) (b : Breach) : (course n).2 ≠ some (.breach b) := by
  unfold course; split <;> intro h <;> cases h

-- The run is the same whatever is in the bytes of the save, but for what it copies from there.
theorem ends (junk : Nat → Option (Junk Int Int)) : decides (original table world env start 10 junk) = (sights, some (.halt .finished)) ∧
    (∃ e, (original table world env start 10 junk).1[6]? = some e ∧ e.mem heap = left (junk 2)) ∧
    (∀ n s, (original table world env start n junk).2 = .at s → ∀ a, s.saves a ≠ none → a = top' - 16) ∧
    ∀ n, decides (original table world env start n junk) = course n := by
  have any : List (Event Int Int Unit) → Prop := fun _ => True
  have h0 : Here junk 0 [] (fun s => s = start) (fun _ => True) := ⟨[], start, rfl, rfl, rfl, rfl, trivial⟩
  have h1 := more h0 (P' := At 0 1 top') (Q' := fun _ => True) (fun s _ p _ _ => by
    subst p; obtain ⟨s', e, a, b, c⟩ := step0 (junk 0) 0; exact ⟨s', e, a, b, c, trivial⟩)
  have h2 := more h1 (P' := At 0 2 (top' - 16)) (Q' := fun _ => True) (fun s _ p _ _ => by
    obtain ⟨s', e, a, b, c⟩ := step1 (junk 1) p; exact ⟨s', e, a, b, c, trivial⟩)
  have h3 := more h2 (P' := At (left (junk 2)) 3 (top' - 16)) (Q' := fun _ => True) (fun s _ p _ _ => by
    obtain ⟨s', e, a, b, c⟩ := step2 (junk 2) p; exact ⟨s', e, a, b, c, trivial⟩)
  have h4 := more h3 (P' := At (left (junk 2)) 4 (top' - 16)) (Q' := fun _ => True) (fun s _ p _ _ => by
    obtain ⟨s', e, a, b, c⟩ := step3 (junk 3) p; exact ⟨s', e, a, b, c, trivial⟩)
  have h5 := more h4 (P' := At (left (junk 2)) 5 (top' - 16)) (Q' := fun _ => True) (fun s _ p _ _ => by
    obtain ⟨s', e, a, b, c⟩ := step4 (junk 4) p; exact ⟨s', e, a, b, c, trivial⟩)
  have h6 := more h5 (P' := At (left (junk 2)) 6 (top' - 16)) (Q' := fun _ => True) (fun s _ p _ _ => by
    obtain ⟨s', e, a, b, c⟩ := step5 (junk 5) p; exact ⟨s', e, a, b, c, trivial⟩)
  let Q : List (Event Int Int Unit) → Prop := fun h => ∃ e, h[6]? = some e ∧ e.mem heap = left (junk 2)
  have on : ∀ {h : List (Event Int Int Unit)} (e), Q h → Q (h ++ [e]) := fun {h} e ⟨e', a, b⟩ =>
    ⟨e', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a, b⟩
  have h7 := more h6 (P' := At (left (junk 2)) 7 (top' - 16)) (Q' := Q) (fun s h p _ len => by
    obtain ⟨s', e, a, b, c, d⟩ := step6 (junk 6) p
    exact ⟨s', e, a, b, c, e, by rw [List.getElem?_append_right (by omega), len]; rfl, d⟩)
  have h8 := more h7 (P' := At (left (junk 2)) 8 top') (Q' := Q) (fun s _ p q _ => by
    obtain ⟨s', e, a, b, c⟩ := step7 (junk 7) p; exact ⟨s', e, a, b, c, on e q⟩)
  have h9 := more h8 (P' := fun s => s.mode = .outside 0 ∧ ∀ a, s.saves a ≠ none → a = top' - 16) (Q' := Q) (fun s _ p q _ => by
    obtain ⟨s', e, a, b, c⟩ := step8 (junk 8) p; exact ⟨s', e, a, b, c, on e q⟩)
  obtain ⟨h, s, ran, len, shown, ⟨mode, _⟩, q⟩ := h9.ran
  have last : original table world env start 10 junk = (h, .ended (.halt .finished)) := by
    unfold original
    unfold run
    rw [show run (armStep table world) env junk start 9 = (h, .at s) from ran]
    dsimp only
    rw [show env h = .stop by unfold env; rw [len]; rfl]
    unfold armStep
    dsimp only
    rw [mode]
  have lies : ∀ {n l P Q}, Here junk n l P Q → (∀ s, P s → ∀ a, s.saves a ≠ none → a = top' - 16) →
      ∀ s, (original table world env start n junk).2 = .at s → ∀ a, s.saves a ≠ none → a = top' - 16 := by
    intro n l P Q at' p s e
    obtain ⟨_, s', ran, _, _, q, _⟩ := at'.ran
    rw [ran] at e; cases e; exact p s q
  have over : ∀ n, original table world env start (n + 10) junk = (h, .ended (.halt .finished)) := by
    intro n
    induction n with
    | zero => exact last
    | succ n on => show run _ _ _ _ (n + 10 + 1) = _; unfold run; rw [show run (armStep table world) env junk start (n + 10) = _ from on]
  have so : ∀ {n l P Q}, Here junk n l P Q → decides (original table world env start n junk) = (l, none) := by
    intro n l P Q at'
    obtain ⟨_, _, ran, _, shown, _, _⟩ := at'.ran
    rw [ran]; exact congrArg (·, _) shown
  refine ⟨by rw [last]; exact congrArg (·, _) shown, by rw [last]; exact q, fun n => ?_, fun n => ?_⟩
  · match n with
    | 0 => exact lies h0 (fun s e a n => by subst e; exact absurd rfl n)
    | 1 => exact lies h1 (fun _ p => p.saves)
    | 2 => exact lies h2 (fun _ p => p.saves)
    | 3 => exact lies h3 (fun _ p => p.saves)
    | 4 => exact lies h4 (fun _ p => p.saves)
    | 5 => exact lies h5 (fun _ p => p.saves)
    | 6 => exact lies h6 (fun _ p => p.saves)
    | 7 => exact lies h7 (fun _ p => p.saves)
    | 8 => exact lies h8 (fun _ p => p.saves)
    | 9 => exact lies h9 (fun _ p => p.2)
    | n + 10 => intro s e; rw [over n] at e; cases e
  · match n with
    | 0 => exact so h0
    | 1 => exact so h1
    | 2 => exact so h2
    | 3 => exact so h3
    | 4 => exact so h4
    | 5 => exact so h5
    | 6 => exact so h6
    | 7 => exact so h7
    | 8 => exact so h8
    | 9 => exact so h9
    | n + 10 => rw [over n]; exact congrArg (·, _) shown

theorem met : Met table := by
  refine ⟨Int, Int, Unit, Unit, world, env, regs, fun _ => 0, 10, faithful, placed, fun n => ⟨fun junk b h => ?_, fun junk => ?_⟩, ?_, ?_⟩
  · have h : (decides (original table world env start n junk)).2 = _ := h
    rw [(ends junk).2.2.2 n] at h; exact course_calm n b h
  · exact ((ends junk).2.2.2 n).trans ((ends untouched).2.2.2 n).symm
  · show (decides (original table world env start 10 untouched)).2 = _
    rw [(ends untouched).1]
  · obtain ⟨_, ⟨e, a, b⟩, _⟩ := ends (fun _ => some ⟨fun _ => 0, fun _ => 0, fun _ => 13⟩)
    obtain ⟨_, ⟨e', a', b'⟩, lies, _⟩ := ends untouched
    refine ⟨_, 6, e, e', heap, a, a', ?_, fun n s h y l => .inl ?_⟩
    · rw [b, b']; exact (by decide : (13 : Int) ≠ 77)
    · rw [lies n s h y l]; exact (by decide : (5000 : Int) < 1000000 - 16)
end Proof.Witness
