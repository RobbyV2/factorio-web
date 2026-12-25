prelude
import Trusted.MirSemantics
import Init.Data.BitVec.Basic
import Init.Data.List.Basic
import Init.Classical

namespace Spec

-- Register sets: bits 0-30 x0-x30, 31 sp, 32-63 and 64-95 the halves of v0-v31, 96 up the flags and their other forms.
abbrev Mask := BitVec 128

def has (m : Mask) (j : Nat) : Bool := m.toNat.testBit j

structure Row where
  kind : Nat
  next : Nat
  other : Nat
  callee : Nat
  owner : Nat
  address : Nat
  names : Mask
  sets : Mask
  reads : Mask
  writes : Mask
  load : Mask
  store : Mask
  spoil : Mask
  direct : Mask
  toLocal : Mask
  toSlot : Mask
  loc : Mask
  slot : Mask
  kept : Mask
  old : Mask
  unset : Mask
  base : Nat
  made : Nat
  low : Nat
  high : Nat
  moves : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  bank : Nat

structure Contract where
  entry : Nat
  kind : Nat
  never : Nat
  early : Nat
  inn : Mask
  out : Mask
  args : Mask
  ret : Mask
  keeps : Mask
  unset : Mask
  undef : Nat
  saves : Nat
  part : Nat
  lands : Nat
  quiet : Nat
  home : Nat → Nat

structure Table where
  rows : List Row
  contracts : List Contract

-- Row 0 is no row. As a callee, contract 0 is whatever a register points to.
def nowhere : Nat := 0
def savedRegs : Mask := 0xff00bff80000#128
-- x19-x28 and the low halves of v8-v15: a function that sets one keeps it in a local over its calls. No call, return or
-- landing pad carries them in Ctx, but between functions whose contracts say so.
def bankRegs : Mask := 0xff001ff80000#128
-- What outside code leaves in Ctx as it found it: x29 and sp.
def carriedRegs : Mask := savedRegs &&& ~~~bankRegs
def argumentRegs : Mask := 0xff000000ffe00001ff#128
-- What the unwinder sets at a landing pad, and longjmp where setjmp returned: x0, x1 and savedRegs.
def restoredRegs : Mask := 0xff00bff80003#128
def resultRegs : Mask := 0xf0000000fa0000003#128
-- resultRegs and the other argument registers. AAPCS64 leaves those unset after a call, and a caller may pass on what is in
-- them, in place of arguments the next callee does not have.
def passedRegs : Mask := 0xff000000ffa00001ff#128
-- What outside code finds that an exception has reached: restoredRegs, but for bankRegs.
def shownRegs : Mask := restoredRegs &&& ~~~bankRegs
-- Not registers: what an activation's setjmp calls saved. They stay with the activation.
def frameRegs : Mask := 0xc0000000000000000000000000000000#128
-- What AAPCS64 lets a call change. Only these are ever unset.
def volatileRegs : Mask := ~~~(savedRegs ||| frameRegs)

-- What an instruction or statement does: register values, memory, whether a branch is taken, and an address.
structure Deed (V B : Type) where
  regs : Nat → V
  mem : Int → B
  taken : Bool
  goes : Nat

-- What the instructions and the C statements do, all arbitrary: a function of the registers they are given, memory and an
-- input from the environment (what other threads and devices make a load return, and what a statement leaves in slots it
-- spoils).
structure World (V B I : Type) where
  arm : Nat → (Nat → V) → (Int → B) → I → Deed V B
  c : Nat → (Nat → V) → (Int → B) → I → Deed V B
  -- the address of an instruction's operand in memory, the bytes it stores to, and the address in a register
  place : Nat → (Nat → V) → (Int → B) → I → Int
  stores : Nat → (Nat → V) → (Int → B) → I → Int → Prop
  -- what a statement counts on of the registers its instruction reads: where it goes through a jump table by index, that
  -- the address to jump to is the table's entry at that index
  known : Nat → (Nat → V) → Prop
  point : V → Int
  -- the function behind an address, and an address as a register value
  resolve : Nat → Option Nat
  link : Nat → V
  zero : V
  junk : Nat → V

variable {V B I W : Type}

def over (m : Mask) (v f : Nat → V) : Nat → V := fun j => if has m j then v j else f j

def World.pick (w : World V B I) (m : Mask) (f : Nat → V) : Nat → V := fun j => if has m j then f j else w.zero

-- The instruction moves register j whole, o bytes from its place.
def Moves (r : Row) (o : Int) (j : Nat) : Prop :=
  has bankRegs j = true ∧ (o = 0 ∧ r.moves.testBit j = true ∨ o = 8 ∧ r.moves.testBit (j + 10) = true)

-- Whether byte x is one of a save that the C statement leaves out or makes of another value. The operand is at p.
def Omits (r : Row) (p x : Int) : Prop :=
  ∃ o j, Moves r o j ∧ has r.writes j = false ∧ has r.names j = false ∧ p + o ≤ x ∧ x < p + o + 8

-- Each C statement computes its instruction, provided it names only registers the instruction reads and assigns only
-- registers the instruction writes: the same branch and address, the same value for each register it assigns, and the
-- same memory but for the bytes that `Omits` names. It need not compute what it leaves out, such as flags nothing tests,
-- and may count on what is known of the registers.
def Faithful (t : Table) (w : World V B I) : Prop :=
  ∀ (k : Nat) (r : Row), t.rows[k]? = some r →
    (∀ j, has r.names j = true → has r.reads j = true) →
    (∀ j, has r.sets j = true → has r.writes j = true) →
    ∀ (f : Nat → V) (m : Int → B) (i : I), w.known k (w.pick r.reads f) →
      let c := w.c k (w.pick r.names f) m i
      let a := w.arm k (w.pick r.reads f) m i
      let p := w.place k (w.pick r.reads f) m i
      c.taken = a.taken ∧ c.goes = a.goes ∧ (∀ x, ¬ Omits r p x → c.mem x = a.mem x) ∧
        ∀ j, has r.sets j = true → c.regs j = a.regs j

def inMemory (a : Int) : Prop := 0 ≤ a ∧ a < 18446744073709551616

-- The address of place 0, by the register a row goes by. sp at the entry of a function is place 2^31.
def Origin (w : World V B I) (r : Row) (f : Nat → V) (zero : Int) : Prop :=
  ∃ n, n < 32 ∧ r.base.testBit n = true ∧ zero = w.point (f n) - (r.base / 4294967296 : Nat)

-- The addresses in the frame that a row names exist.
def Fits (r : Row) (zero : Int) : Prop :=
  (r.made ≠ 0 → inMemory (zero + (r.made / 4294967296 : Nat))) ∧
    (r.moves ≠ 0 ∨ r.kind = 0 ∧ r.low < r.high → inMemory (zero + r.low) ∧ zero + r.high ≤ 18446744073709551616)

-- What rows say of places is right, and registers with the same address in them hold the same.
def Placed (t : Table) (w : World V B I) : Prop :=
  (∀ a b, w.point a = w.point b → a = b) ∧
  ∀ (k : Nat) (r : Row), t.rows[k]? = some r → ∀ (f : Nat → V) (m : Int → B) (i : I) (zero : Int), Origin w r f zero → Fits r zero →
    let g := w.pick r.reads f
    (r.moves ≠ 0 → w.place k g m i = zero + r.low) ∧
      (∀ x, w.stores k g m i x → r.kind = 0 ∧ zero + r.low ≤ x ∧ x < zero + r.high) ∧
      ∀ d, d < 32 → r.made.testBit d = true → w.point ((w.arm k g m i).regs d) = zero + (r.made / 4294967296 : Nat)

-- What the environment does next. `go`: the input of an instruction and where other threads have stored since the last one.
-- Otherwise outside code returns, calls or throws with the memory and registers it leaves, and shows `says` to the world,
-- such as a system call. `junk` is what the Arm code finds in the registers of which AAPCS64 says nothing there.
inductive Input (V B I W : Type) where
  | go (i : I) (others : Int → Prop)
  | ret (m : Int → B) (stores : Int → Prop) (says : W) (v junk : Nat → V)
  | call (m : Int → B) (stores : Int → Prop) (says : W) (address : Nat) (v junk : Nat → V)
  | throw (m : Int → B) (stores : Int → Prop) (says : W) (address : Nat) (v junk : Nat → V)
  | stop

-- `brings`: what longjmp has loaded, if outside code jumped and not the program itself.
inductive Mode (V : Type) where
  | run (k : Nat)
  | outside (callee : Nat)
  | unwind (address : Nat) (brings : Option (Nat → V))
  | seek (address : Nat) (brings : Option (Nat → V)) (handler : Nat)

inductive Spot where
  | row (k : Nat)
  | outside (callee : Nat)
  | unwind (address : Nat)
  | seek (address handler : Nat)

-- What a step decides: where the program goes on, and what the world sees of it.
structure Sight (W : Type) where
  spot : Spot
  says : Option W

-- What can be observed of a step: that, memory, and the registers outside code is shown.
structure Event (V B W : Type) where
  sight : Sight W
  mem : Int → B
  seen : Nat → V

inductive Site where
  | row (k : Nat)
  | outside (callee : Nat)

-- A call to return to: where it was made and the registers or locals then, and `own` and `void` of the function.
structure Frame (V : Type) where
  site : Site
  regs : Nat → V
  loose : Bool
  own : Nat → Bool
  void : Nat → Bool

-- `loose`: the running activation was entered through a pointer, so its caller finds all but the results unset.
-- `own`: the registers that still or again hold what they did at the entry. `void`: those unset, which is what AAPCS64 leaves
-- so and what `Contract.unset` and `Row.unset` call so, even if a caller or callee has set them.
-- `saves`: bankRegs saved in memory, by address.
structure Arm (V B : Type) where
  mode : Mode V
  regs : Nat → V
  loose : Bool
  mem : Int → B
  stack : List (Frame V)
  own : Nat → Bool
  void : Nat → Bool
  saves : Int → Option V

structure Emitted (V B : Type) where
  mode : Mode V
  locals : Nat → V
  slots : Nat → V
  mem : Int → B
  stack : List (Frame V)

-- What the theorem assumes never happens in the original program.
inductive Breach where
  -- a store of outside code or through a pointer of unknown place hits a save, or one lies below an sp of unknown place
  | struck
  -- the same by a block of a rule, which has an address
  | edited
  -- the same by another thread
  | crossed
  -- the unwinder enters a landing pad, or outside code that catches, and has not given back a register that the callee keeps
  | unwound
  -- longjmp has not given back sp, x29 or a register the function leaves alone, or the program has a longjmp of its own
  | jumped
  -- a frame runs past the end of memory
  | overrun
  -- a function returns, or jumps to one that relies on it, without its caller's x29
  | unframed
  -- a function returns, or jumps to outside code, with another address in x30 than the one its caller goes on at
  | strayed
  -- a function that jumps to landing pads jumps to a function
  | landed
  -- something that never returns did (abort and the like), or outside code such as memcpy threw or called back
  | returned
  -- a call or jump goes where no function is
  | unknown
  -- an instruction at which the emitted program stops
  | stopped
  -- the code before a statement has not left in the registers what is known of them
  | mistaken

inductive Halt where
  | trap | unknown | uncaught | finished | idle

-- `bad`: the table is malformed.
inductive Out (S V B W : Type) where
  | next (s : S) (e : Event V B W)
  | breach (b : Breach)
  | halt (h : Halt)
  | bad

-- Other contents of what is indeterminate: of the unset registers an instruction reads and those outside code is shown, and
-- of the bytes of a save that the emitted program leaves out.
structure Junk (V B : Type) where
  read : Nat → V
  shown : Nat → V
  bytes : Int → B

-- The registers as they are found: with v, anything may be in those nobody has set.
def lax (v : Option (Nat → V)) (void : Nat → Bool) (regs : Nat → V) : Nat → V := match v with
  | none => regs
  | some v => fun j => if void j = true then v j else regs j

def World.note (w : World V B I) (spot : Spot) (says : Option W) (m : Int → B) : Event V B W :=
  ⟨⟨spot, says⟩, m, fun _ => w.zero⟩

-- Outside code that never returns, such as abort.
def silent (t : Table) (g : Nat) : Bool := match t.contracts[g]? with
  | none => false
  | some c => c.never == 1

-- Whether a function's jumps through registers lead to landing pads.
def lands (t : Table) (g : Nat) : Bool := match t.contracts[g]? with
  | none => false
  | some c => c.lands == 1

-- Whether no exception leaves a function.
def quiet (t : Table) (g : Nat) : Bool := match t.contracts[g]? with
  | none => false
  | some c => c.quiet == 1

-- What the function of contract g restores whoever it returns to, if it has a return that skips the reloads of its
-- epilogue: such a return is right only because the epilogue brings back what the slots have held since the entry.
def vow (t : Table) (g : Nat) : Mask := match t.contracts[g]? with
  | none => 0#128
  | some c => if c.early = 1 ∧ c.part = 0 then c.keeps &&& savedRegs &&& ~~~bankRegs else 0#128

-- What a function restores for a call: all that AAPCS64 says, but for the registers its contract admits it breaks. Behind
-- a pointer (contract 0) that is none.
def owed (t : Table) : Site → Mask
  | .outside _ => savedRegs
  | .row k => match t.rows[k]? with
    | none => savedRegs
    | some r => match t.contracts[r.callee]? with
      | none => savedRegs
      | some c => c.keeps

-- Whether x29 is the caller's, if m has it.
def FrameKept (m : Mask) (regs : Nat → V) : List (Frame V) → Prop
  | [] => True
  | f :: _ => has m 29 = true → regs 29 = f.regs 29

-- Whether x30 is not what the call left there.
def Strays (regs : Nat → V) : List (Frame V) → Prop
  | [] => False
  | f :: _ => regs 30 ≠ f.regs 30

-- The unset registers once those of m are too.
def unsets (m : Mask) (void : Nat → Bool) : Nat → Bool := fun j => has volatileRegs j && (has m j || void j)

-- Those after the call of row r, given those at the callee's return and at the call.
def after (t : Table) (r : Row) (void old : Nat → Bool) : Nat → Bool := match t.contracts[r.callee]? with
  | none => old
  | some c => fun j => has volatileRegs j && (has r.unset j || has (c.out ||| c.ret) j && void j || has c.keeps j && old j)

-- Whether the bytes s include one of the eight at a.
def hits (s : Int → Prop) (a : Int) : Prop := ∃ x, s x ∧ a ≤ x ∧ x < a + 8

-- What an instruction at p loads into register j if that was saved there.
open Classical in
noncomputable def found (r : Row) (saves : Int → Option V) (p : Int) (j : Nat) : Option V :=
  if Moves r 0 j then saves p else if Moves r 8 j then saves (p + 8) else none

-- The saves after an instruction at p.
open Classical in
noncomputable def stored (r : Row) (stores : Int → Prop) (regs : Nat → V) (saves : Int → Option V) (p : Int) : Int → Option V :=
  fun a => if h : ∃ j, has r.writes j = false ∧ Moves r (a - p) j then some (regs h.choose)
    else if hits stores a then none else saves a

def above (sp : Int) (saves : Int → Option V) : Int → Option V := fun a => if a < sp then none else saves a

open Classical in
noncomputable def armReturn (t : Table) (w : World V B I) (vowed : Mask) (left : Option (Nat → V)) (says : Option W)
    (s : Arm V B) (regs : Nat → V) : Out (Arm V B) V B W :=
  match s.stack with
  | [] => .halt .finished
  | f :: rest =>
    if ¬ FrameKept (owed t f.site ||| vowed) regs s.stack then .breach .unframed
    else
      let own := fun j => f.own j && has (owed t f.site) j
      let void := if s.loose = true then unsets (~~~resultRegs) s.void else s.void
      let saves := above (w.point (regs 31)) s.saves
      match f.site with
      | .outside g => .next ⟨.outside g, regs, f.loose, s.mem, rest, own, void, saves⟩
          ⟨⟨.outside g, says⟩, s.mem, w.pick resultRegs (lax left void regs)⟩
      | .row k => match t.rows[k]? with
        | none => .bad
        | some r => .next ⟨.run r.next, over frameRegs f.regs regs, f.loose, s.mem, rest, own, after t r void f.void, saves⟩
            (w.note (.row r.next) says s.mem)

-- `known`: the place of sp is.
open Classical in
noncomputable def armEnter (t : Table) (w : World V B I) (g : Nat) (pointer loose known : Bool) (left : Option (Nat → V))
    (says : Option W) (s : Arm V B) : Out (Arm V B) V B W :=
  match t.contracts[g]? with
  | none => if pointer = true then .breach .unknown else .bad
  | some c =>
    let sp := w.point (s.regs 31)
    let own := if c.part = 1 then s.own else fun _ => true
    if known = false ∧ ∃ a, a < sp ∧ s.saves a ≠ none then .breach .struck
    else if c.kind = 2 then
      if Strays s.regs s.stack then .breach .strayed else .next ⟨.outside g, s.regs, loose, s.mem, s.stack, own, s.void, above sp s.saves⟩
        ⟨⟨.outside g, says⟩, s.mem, w.pick c.inn (lax left s.void s.regs)⟩
    else if c.kind = 0 ∧ pointer = true then .breach .unknown
    else if ¬ FrameKept (vow t g) s.regs s.stack then .breach .unframed
    else .next ⟨.run c.entry, s.regs, loose, s.mem, s.stack, own, unsets c.unset s.void, above sp s.saves⟩ (w.note (.row c.entry) says s.mem)

-- Whether register j still has its caller's value, which means nothing to the function.
def undefined (t : Table) (g : Nat) (own : Nat → Bool) (j : Nat) : Bool := match t.contracts[g]? with
  | none => false
  | some c => has bankRegs j && c.undef.testBit j && own j

-- Whether register j is unset where the function of contract g runs.
def blank (t : Table) (g : Nat) (own void : Nat → Bool) (j : Nat) : Bool := undefined t g own j || void j

-- Whether register j is one of bankRegs that the function neither sets nor saves.
def alone (t : Table) (g : Nat) (own : Nat → Bool) (j : Nat) : Bool := match t.contracts[g]? with
  | none => false
  | some c => has bankRegs j && !c.saves.testBit j && own j

-- The registers at handler r: longjmp from outside code brings bankRegs to where setjmp returned.
def given (r : Row) (brings : Option (Nat → V)) (regs : Nat → V) : Nat → V := match brings with
  | some v => if r.toLocal = 0#128 then over bankRegs v regs else regs
  | none => regs

-- Memory after row r at p. What the bytes of a save hold that the emitted program leaves out is indeterminate.
open Classical in
noncomputable def written (r : Row) (junk : Option (Junk V B)) (p : Int) (mem : Int → B) : Int → B := match junk with
  | none => mem
  | some g => fun a => if Omits r p a then g.bytes a else mem a

-- The registers at landing pad r of the call in frame f. With junk in the saves the unwinder still finds, as a restore does,
-- what was saved.
def brought (t : Table) (f : Frame V) (r : Row) (junk : Option (Junk V B)) (regs : Nat → V) : Nat → V := match junk with
  | none => regs
  | some _ => if r.toLocal = 0#128 then regs else over (owed t f.site &&& bankRegs) f.regs regs

-- `u.2` is what the machine finds in what is indeterminate, if other than what is there.
open Classical in
noncomputable def armStep (t : Table) (w : World V B I) (s : Arm V B) (u : Input V B I W × Option (Junk V B)) : Out (Arm V B) V B W :=
  let left := u.2.map Junk.shown
  let outside (stores : Int → Prop) (o : Out (Arm V B) V B W) : Out (Arm V B) V B W :=
    if ∃ a, s.saves a ≠ none ∧ hits stores a then .breach .struck else o
  match s.mode with
  | .run k => match u.1 with
    | .go i others => match t.rows[k]? with
      | none => .bad
      | some r =>
        let f := w.pick r.reads (lax (u.2.map Junk.read) (blank t r.owner s.own s.void) s.regs)
        let x := w.arm k f s.mem i
        let p := w.place k f s.mem i
        let regs := over r.writes (fun j => (found r s.saves p j).getD (x.regs j)) s.regs
        let own := fun j => if has r.writes j = true then (found r s.saves p j).isSome else s.own j
        let void := fun j => !has r.writes j && s.void j
        let saves := stored r (w.stores k f s.mem i) s.regs s.saves p
        let mem := written r u.2 p x.mem
            let known := decide (r.base ≠ 0)
        let to (loose : Bool) (stack : List (Frame V)) : Arm V B := ⟨s.mode, regs, loose, mem, stack, own, void, saves⟩
        if ∃ a, s.saves a ≠ none ∧ hits others a then .breach .crossed
        else if ¬ w.known k f then .breach .mistaken
        else if ∃ zero, Origin w r (lax (u.2.map Junk.read) (blank t r.owner s.own s.void) s.regs) zero ∧ ¬ Fits r zero then .breach .overrun
        else if r.base = 0 ∧ ∃ a, s.saves a ≠ none ∧ hits (w.stores k f s.mem i) a then .breach (if r.address = 0 then .struck else .edited)
        else if r.kind = 0 then
          let next := if x.taken then r.next else r.other
          .next { to s.loose s.stack with mode := .run next } (w.note (.row next) none mem)
        else if r.kind = 1 then
          let stack := ⟨.row k, regs, s.loose, own, void⟩ :: s.stack
          if r.callee = nowhere then match w.resolve x.goes with
            | none => .breach .unknown
            | some g => armEnter t w g true true known left none (to true stack)
          else armEnter t w r.callee false false known left none (to false stack)
        else if r.kind = 2 then if Strays regs s.stack then .breach .strayed else armReturn t w (vow t r.owner) left none (to s.loose s.stack) regs
        else if r.kind = 3 then
          if r.callee = nowhere then match w.resolve x.goes with
            -- the unwinder enters a landing pad
            | none => if lands t r.owner = true then .next { to s.loose s.stack with mode := .unwind x.goes none } (w.note (.unwind x.goes) none mem)
              else .breach .unknown
            | some g => if silent t r.owner = true then .breach .returned
              else if lands t r.owner = true then .breach .landed
              else armEnter t w g true true known left none (to true s.stack)
          else armEnter t w r.callee false s.loose known left none (to s.loose s.stack)
        else .breach .stopped
    | _ => .halt .idle
  | .outside g => match u.1 with
    | .go _ _ => .halt .idle
    | .stop => .halt .finished
    | .ret m stores says v junk =>
      if silent t g = true then .breach .returned
      else outside stores (armReturn t w 0#128 left (some says) { s with mem := m, void := unsets (~~~resultRegs) fun _ => false }
        (over savedRegs s.regs (over resultRegs v junk)))
    | .call m stores says a v junk => if quiet t g = true then .breach .returned else match w.resolve a with
      | none => .breach .unknown
      | some h =>
        let regs := over savedRegs s.regs (over argumentRegs v junk)
        outside stores (armEnter t w h true true false left (some says) { s with
          regs := regs, mem := m, stack := ⟨.outside g, regs, s.loose, s.own, fun _ => false⟩ :: s.stack, void := fun _ => false })
    | .throw m stores says a v junk => if quiet t g = true then .breach .returned else outside stores (.next { s with
        mode := .unwind a (some v), regs := over shownRegs v junk, mem := m, void := fun _ => false } (w.note (.unwind a) (some says) m))
  | .unwind a brings => match s.stack with
    | [] => .halt .uncaught
    | f :: rest => match f.site with
      -- outside code has bankRegs of its own
      | .outside g => if ∃ j, has carriedRegs j = true ∧ s.regs j ≠ f.regs j then .breach .unwound
        else .next { s with mode := .outside g, regs := over bankRegs f.regs s.regs, loose := f.loose, stack := rest, own := f.own }
          ⟨⟨.outside g, none⟩, s.mem, w.pick shownRegs (lax left s.void s.regs)⟩
      | .row k => match t.rows[k]? with
        | none => .bad
        | some r => .next { s with mode := .seek a brings r.other } (w.note (.seek a r.other) none s.mem)
  | .seek a brings h => match s.stack with
    | [] => .bad
    | f :: rest =>
      if h = nowhere then .next { s with mode := .unwind a brings, stack := rest } (w.note (.unwind a) none s.mem)
      else match t.rows[h]? with
        | none => .bad
        | some r =>
          if r.kind = 5 then
            -- The activation that owns the landing pad has the stack pointer the unwinder restored, and the one that
            -- called setjmp had it then.
            if r.address = a ∧ ∀ j, has r.names j = true → s.regs 31 = f.regs j then
              let back := brought t f r u.2 (given r brings s.regs)
              if r.toLocal ≠ 0#128 ∧ ∃ j, has (owed t f.site &&& savedRegs) j = true ∧ back j ≠ f.regs j then .breach .unwound
              else if r.toLocal = 0#128 ∧ (brings.isNone = true ∨ ∃ j, (has carriedRegs j = true ∨ alone t r.owner f.own j = true) ∧
                  back j ≠ f.regs j) then .breach .jumped
              else .next ⟨.run r.next, over frameRegs f.regs (over restoredRegs back s.regs), f.loose, s.mem, rest,
                fun j => f.own j && has (owed t f.site) j, fun j => has volatileRegs j && (!has restoredRegs j || s.void j),
                above (w.point (s.regs 31)) s.saves⟩ (w.note (.row r.next) none s.mem)
            else .next { s with mode := .seek a brings r.other } (w.note (.seek a r.other) none s.mem)
          else .bad

def cReturn (t : Table) (w : World V B I) (says : Option W) (result slots : Nat → V) (m : Int → B) :
    List (Frame V) → Out (Emitted V B) V B W
  | [] => .halt .finished
  | f :: rest => match f.site with
    | .outside g => .next ⟨.outside g, w.junk, slots, m, rest⟩ ⟨⟨.outside g, says⟩, m, w.pick resultRegs slots⟩
    | .row k => match t.rows[k]? with
      | none => .bad
      | some r => .next ⟨.run r.next, over r.toLocal result f.regs, over r.toSlot result slots, m, rest⟩ (w.note (.row r.next) says m)

-- `locals` and `direct` are the caller's: a typed callee gets its arguments from them or from Ctx.
def cEnter (t : Table) (w : World V B I) (g : Nat) (pointer : Bool) (direct : Mask) (says : Option W) (locals slots : Nat → V)
    (m : Int → B) (stack : List (Frame V)) : Out (Emitted V B) V B W :=
  match t.contracts[g]? with
  | none => if pointer = true then .halt .unknown else .bad
  | some c =>
    if c.kind = 2 then .next ⟨.outside g, w.junk, slots, m, stack⟩ ⟨⟨.outside g, says⟩, m, w.pick c.inn slots⟩
    else if c.kind = 0 ∧ pointer = true then .halt .unknown
    else .next ⟨.run c.entry, over c.args (over direct locals slots) w.junk, slots, m, stack⟩ (w.note (.row c.entry) says m)

-- x30 carries the address while the frames unwind.
def carry (w : World V B I) (a : Nat) (slots : Nat → V) : Nat → V := fun j => if j = 30 then w.link a else slots j

open Classical in
noncomputable def cStep (t : Table) (w : World V B I) (s : Emitted V B) (u : Input V B I W) : Out (Emitted V B) V B W :=
  match s.mode with
  | .run k => match u with
    | .go i _ => match t.rows[k]? with
      | none => .bad
      | some r =>
        let loaded := over r.load s.slots s.locals
        let x := w.c k (w.pick r.names loaded) s.mem i
        let locals := over r.sets x.regs loaded
        let slots := over r.store locals (over r.spoil x.regs s.slots)
        if r.kind = 0 then
          let next := if x.taken then r.next else r.other
          .next ⟨.run next, locals, slots, x.mem, s.stack⟩ (w.note (.row next) none x.mem)
        else if r.kind = 1 then
          let stack := ⟨.row k, locals, false, fun _ => false, fun _ => false⟩ :: s.stack
          if r.callee = nowhere then match w.resolve x.goes with
            | none => .halt .unknown
            | some g => cEnter t w g true r.direct none locals slots x.mem stack
          else cEnter t w r.callee false r.direct none locals slots x.mem stack
        else if r.kind = 2 then cReturn t w none locals slots x.mem s.stack
        else if r.kind = 3 then
          if r.callee = nowhere then match w.resolve x.goes with
            | none => .next ⟨.unwind x.goes none, w.junk, carry w x.goes slots, x.mem, s.stack⟩ (w.note (.unwind x.goes) none x.mem)
            | some g => cEnter t w g true r.direct none locals slots x.mem s.stack
          else cEnter t w r.callee false r.direct none locals slots x.mem s.stack
        else .halt .trap
    | _ => .halt .idle
  | .outside g => match u with
    | .go _ _ => .halt .idle
    | .stop => .halt .finished
    | .ret m _ says v _ => cReturn t w (some says) w.junk (over carriedRegs s.slots v) m s.stack
    | .call m _ says a v _ => match w.resolve a with
      | none => .halt .unknown
      | some h => cEnter t w h true 0#128 (some says) w.junk (over carriedRegs s.slots v) m
          (⟨.outside g, w.junk, false, fun _ => false, fun _ => false⟩ :: s.stack)
    | .throw m _ says a v _ => .next ⟨.unwind a (some v), w.junk, carry w a v, m, s.stack⟩ (w.note (.unwind a) (some says) m)
  | .unwind a brings => match s.stack with
    | [] => .halt .uncaught
    | f :: rest => match f.site with
      | .outside g => .next ⟨.outside g, w.junk, s.slots, s.mem, rest⟩
          ⟨⟨.outside g, none⟩, s.mem, w.pick shownRegs s.slots⟩
      | .row k => match t.rows[k]? with
        | none => .bad
        | some r => .next ⟨.seek a brings r.other, s.locals, s.slots, s.mem, s.stack⟩ (w.note (.seek a r.other) none s.mem)
  | .seek a brings h => match s.stack with
    | [] => .bad
    | f :: rest =>
      if h = nowhere then .next ⟨.unwind a brings, s.locals, s.slots, s.mem, rest⟩ (w.note (.unwind a) none s.mem)
      else match t.rows[h]? with
        | none => .bad
        | some r =>
          if r.kind = 5 then
            if r.address = a ∧ ∀ j, has r.names j = true → s.slots 31 = f.regs j then
              .next ⟨.run r.next, f.regs, s.slots, s.mem, rest⟩ (w.note (.row r.next) none s.mem)
            else .next ⟨.seek a brings r.other, s.locals, s.slots, s.mem, s.stack⟩ (w.note (.seek a r.other) none s.mem)
          else .bad

inductive End where
  | breach (b : Breach) | halt (h : Halt) | bad

inductive Now (S : Type) where
  | at (s : S)
  | ended (e : End)

-- The events of the first n steps, and the state then or how the run ended. The environment, which is outside code, other
-- threads and devices, goes by all that it has seen so far.
def run {S U : Type} (step : S → Input V B I W × U → Out S V B W) (env : List (Event V B W) → Input V B I W) (inputs : Nat → U) (s : S) :
    Nat → List (Event V B W) × Now S
  | 0 => ([], .at s)
  | n + 1 => match run step env inputs s n with
    | (seen, .at s) => match step s (env seen, inputs n) with
      | .next s' e => (seen ++ [e], .at s')
      | .breach b => (seen, .ended (.breach b))
      | .halt h => (seen, .ended (.halt h))
      | .bad => (seen, .ended .bad)
    | r => r

-- What a run decides: every branch and call, what the world sees, and how it ends.
def decides {S : Type} (r : List (Event V B W) × Now S) : List (Sight W) × Option End :=
  (r.1.map Event.sight, match r.2 with
    | .at _ => none
    | .ended e => some e)

-- The first n steps of the original program with junk in what is indeterminate, and as it is.
noncomputable def original (t : Table) (w : World V B I) (env : List (Event V B W) → Input V B I W) (a : Arm V B) (n : Nat)
    (junk : Nat → Option (Junk V B)) : List (Event V B W) × Now (Arm V B) := run (armStep t w) env junk a n

def untouched : Nat → Option (Junk V B) := fun _ => none

noncomputable def emitted (t : Table) (w : World V B I) (env : List (Event V B W) → Input V B I W) (c : Emitted V B) (n : Nat) :
    List (Event V B W) × Now (Emitted V B) := run (fun s u => cStep t w s u.1) env (fun _ => ()) c n

-- What is assumed of the original program over its first n steps: none of the breaches happens, whatever is in what is
-- indeterminate.
def Spared (t : Table) (w : World V B I) (env : List (Event V B W) → Input V B I W) (a : Arm V B) (n : Nat) : Prop :=
  ∀ junk b, (decides (original t w env a n junk)).2 ≠ some (.breach b)

-- Whether nothing that it decides in them depends on an indeterminate value.
def Steady (t : Table) (w : World V B I) (env : List (Event V B W) → Input V B I W) (a : Arm V B) (n : Nat) : Prop :=
  ∀ junk, decides (original t w env a n junk) = decides (original t w env a n untouched)

-- What the statement at hand finds in its locals.
def finds (t : Table) (c : Emitted V B) : Nat → V := match c.mode with
  | .run k => match t.rows[k]? with
    | some r => over r.load c.slots c.locals
    | none => c.locals
  | _ => c.locals

-- Whether both programs are at the same row and each register that its statement names, from its local or from Ctx, is the
-- original's or one that nobody has set.
def Reads (t : Table) (c : Now (Emitted V B)) (a : Now (Arm V B)) : Prop :=
  ∀ (c' : Emitted V B) (k : Nat) (r : Row), c = .at c' → c'.mode = .run k → t.rows[k]? = some r → ∃ a', a = .at a' ∧ a'.mode = .run k ∧
    ∀ j, has r.names j = true → finds t c' j = a'.regs j ∨ blank t r.owner a'.own a'.void j = true

-- One thread; the others are part of the environment, with what the emitted program leaves in memory for them. A block of a
-- rule counts as one instruction of the original.
-- Whatever the instructions compute and the environment does, the emitted program does, step by step, exactly what the
-- original does with certain other contents of what is indeterminate: the unset registers and the bytes of the saves that
-- the emitted program leaves out. So all that holds of the original with any contents there holds of the emitted program.
-- And as long as nothing the original decides depends on them, the emitted program decides what the original does as it
-- is: it takes the same branches, makes the same calls, shows the world the same and ends the same way. Then after every
-- step each byte of memory, each register outside code is shown and each register the next statement names is the
-- original's or indeterminate: unset, or another one with other contents of those.
def Refines (t : Table) : Prop :=
  ∀ (V B I W : Type) (w : World V B I), Faithful t w → Placed t w →
    ∀ (env : List (Event V B W) → Input V B I W) (g : Nat) (regs locals slots : Nat → V) (loose : Bool) (m : Int → B),
      (∀ j, has carriedRegs j = true → slots j = regs j) →
        let a : Arm V B := ⟨.outside g, regs, loose, m, [], fun _ => true, fun _ => false, fun _ => none⟩
        let arm := original t w env a
        let c := emitted t w env ⟨.outside g, locals, slots, m, []⟩
        (∃ junk, ∀ n, Spared t w env a n →
          (c n).1 = (arm n junk).1 ∧ decides (c n) = decides (arm n junk) ∧ (decides (c n)).2 ≠ some .bad ∧ Reads t (c n).2 (arm n junk).2) ∧
        ∀ n, Spared t w env a n → Steady t w env a n →
          decides (c n) = decides (arm n untouched) ∧
          (∀ (i : Nat) (e e' : Event V B W), (c n).1[i]? = some e → (arm n untouched).1[i]? = some e' →
            (∀ x, e.mem x = e'.mem x ∨ ∃ junk e'', (arm n junk).1[i]? = some e'' ∧ e''.mem x ≠ e'.mem x) ∧
            ∀ j, e.seen j = e'.seen j ∨ ∃ junk e'', (arm n junk).1[i]? = some e'' ∧ e''.seen j ≠ e'.seen j) ∧
          ∀ (c' : Emitted V B) (k : Nat) (r : Row), (c n).2 = .at c' → c'.mode = .run k → t.rows[k]? = some r →
            ∃ a', (arm n untouched).2 = .at a' ∧ a'.mode = .run k ∧ ∀ j, has r.names j = true → finds t c' j = a'.regs j ∨
              ∃ junk a'', (arm n junk).2 = .at a'' ∧ (blank t r.owner a''.own a''.void j = true ∨ a''.regs j ≠ a'.regs j)

-- That all of this can hold at once: over a whole run, with a byte that is indeterminate though no save ever lies there.
def Met (t : Table) : Prop :=
  ∃ (V B I W : Type) (w : World V B I) (env : List (Event V B W) → Input V B I W) (regs : Nat → V) (m : Int → B) (n : Nat),
    let a : Arm V B := ⟨.outside 0, regs, false, m, [], fun _ => true, fun _ => false, fun _ => none⟩
    Faithful t w ∧ Placed t w ∧ (∀ n', Spared t w env a n' ∧ Steady t w env a n') ∧
      (decides (original t w env a n untouched)).2 = some (.halt .finished) ∧
      ∃ (junk : Nat → Option (Junk V B)) (i : Nat) (e e' : Event V B W) (x : Int),
        (original t w env a n junk).1[i]? = some e ∧ (original t w env a n untouched).1[i]? = some e' ∧ e.mem x ≠ e'.mem x ∧
          ∀ (n' : Nat) (s : Arm V B), (original t w env a n' untouched).2 = .at s → ∀ y, s.saves y ≠ none → x < y ∨ y + 8 ≤ x

-- Two functions: the first writes x0 and x1 and calls the second, which sets x0 from both. The caller must store both to
-- Ctx; with `whole` false it stores only x0.
def sample (whole : Bool) : Table :=
  let z := 0#128
  let entry := carriedRegs ||| 0x40000003#128
  let written := 0x40000003#128
  let bank := 0xff001ff80000
  let sp := 0x8000000080000000
  { contracts := [
      ⟨0, 2, 0, 0, argumentRegs, passedRegs, z, z, savedRegs, z, 0, 0, 0, 0, 0, fun _ => 0⟩,
      ⟨1, 0, 0, 0, carriedRegs, carriedRegs, z, z, savedRegs, z, 0, 0, 0, 0, 0, fun _ => 0⟩,
      ⟨3, 0, 0, 0, entry, carriedRegs ||| 3#128, z, z, savedRegs, z, 0, 0, 0, 0, 0, fun _ => 0⟩]
    rows := [
      ⟨4, 0, 0, 0, 0, 0, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      ⟨1, 2, 0, 2, 1, 0, z, written, z, written, z, if whole then written else 0x40000001#128, z, z, z, z, z, carriedRegs, ~~~z, z, z,
        sp, 0, 0, 0x80000000, 0, sp, 0, 0, 0, bank⟩,
      ⟨2, 0, 0, 0, 1, 0, z, z, z, z, z, z, z, z, z, z, z, carriedRegs ||| 3#128, carriedRegs ||| 3#128, z, z, sp, 0, 0, 0, 0, sp, 0, 0, 0, bank⟩,
      ⟨2, 0, 0, 0, 2, 0, 3#128, 1#128, 3#128, 1#128, 3#128, 1#128, z, z, z, z, z, entry, ~~~z, z, z, sp, 0, 0, 0, 0, sp, 0, 0, 0, bank⟩] }

section Encoding
open Trusted.MirAst Trusted.MirSemantics

noncomputable def word (x : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 x⟩
noncomputable def mask (x : Mask) : Val := .scalar ⟨.i128, false, x⟩

-- The Rust structs, field by field in declaration order.
noncomputable def rowVal (r : Row) : Val := .tuple [word r.kind, word r.next, word r.other, word r.callee, word r.owner,
  word r.address, mask r.names, mask r.sets, mask r.reads, mask r.writes, mask r.load, mask r.store, mask r.spoil, mask r.direct, mask r.toLocal,
  mask r.toSlot, mask r.loc, mask r.slot, mask r.kept, mask r.old, mask r.unset, word r.base, word r.made, word r.low, word r.high, word r.moves,
  word r.a, word r.b, word r.c, word r.d, word r.bank]

noncomputable def contractVal (c : Contract) : Val := .tuple [word c.entry, word c.kind, word c.never, word c.early, mask c.inn,
  mask c.out, mask c.args, mask c.ret, mask c.keeps, mask c.unset, word c.undef, word c.saves, word c.part, word c.lands, word c.quiet, word (c.home 19),
  word (c.home 20), word (c.home 21), word (c.home 22), word (c.home 23), word (c.home 24), word (c.home 25), word (c.home 26),
  word (c.home 27), word (c.home 28), word (c.home 40), word (c.home 41), word (c.home 42), word (c.home 43), word (c.home 44),
  word (c.home 45), word (c.home 46), word (c.home 47)]

-- The slice at p of n elements of type ty holds the values vs in the caller's memory.
noncomputable def Slice (q : Query) (ty : MirTy) (size : Nat) (p : PtrVal) (n : UInt64) (vs : List Val) : Prop :=
  n.toNat = vs.length ∧ ∀ (k : Nat) (v : Val), vs[k]? = some v →
    ∃ a, p.allocId = some a ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) ty ⟨a, p.offsetBytes.toNat + k * size⟩ = .ok (some v)

noncomputable def elemTy (body : Body) (k : Nat) : MirTy := match Trusted.MirSemantics.getElem? body.locals k with
  | some (.ref _ (.slice ty)) => ty
  | _ => .unit

-- The arguments of `check` are a table.
noncomputable def Holds (body : Body) (q : Query) (t : Table) : Prop :=
  ∃ (p s : PtrVal) (n m : UInt64), q.args = [.slicePtr p n, .slicePtr s m] ∧
    Slice q (elemTy body 1) 368 p n (t.rows.map rowVal) ∧ Slice q (elemTy body 2) 320 s m (t.contracts.map contractVal)

noncomputable def named (p : Program) (name : String) (k : Nat) (body : Body) : Prop :=
  Trusted.MirSemantics.getElem? p.bodies k = some body ∧ body.identity = name

noncomputable def specs : SpecsV2 where
  safety := fun _ _ => True
  property := fun p => ∃ accept : Table → Bool,
    (∀ t, accept t = true → Refines t) ∧
    (accept (sample true) = true ∧ accept (sample false) = false) ∧
    (∃ t, accept t = true ∧ Met t) ∧
    ∃ k body, named p "rust-path-v1::check" k body ∧
      ∀ q, ValidEntryArgsV2 body q → ∃ t, Holds body q t ∧
        BehaviorV2 (entryProgForBody p k) q (.returned ⟨.bool (accept t), q.callerMem⟩)
end Encoding

end Spec
