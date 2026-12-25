prelude
import Machine

namespace Proof
open Spec

section Rules
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

-- The conditions of `check` as expressions over the values it loads, in the order in which its macros write them. The
-- kernel compares them with what running the compiled code gives.
def f (value field : Nat) : SymValV2 := .projField field (.arg value)
def m (x : Mask) : SymValV2 := .conc (.scalar ⟨.i128, false, x⟩)
def w (x : BitVec 128) : SymValV2 := .conc (.scalar ⟨.i64, false, x⟩)
local infixl:70 " ⋏ " => SymValV2.binOp BinOp.bitAnd
local infixl:65 " ⋎ " => SymValV2.binOp BinOp.bitOr
local infix:75 " ≡ " => SymValV2.binOp BinOp.eq
local infix:75 " ≢ " => SymValV2.binOp BinOp.ne
local infix:75 " ⊑ " => SymValV2.binOp BinOp.le
local prefix:max "∁" => SymValV2.unOp UnOp.not

def withinE (a b : SymValV2) : SymValV2 := (a ⋏ ∁b) ≡ m 0#128
def wideE (a : SymValV2) : SymValV2 := .intCast (.int .i128 false) a
def cut (a : SymValV2) : SymValV2 := .intCast (.int .i64 false) a

-- Words, and sets of bankRegs in them.
def insideE (a b : SymValV2) : SymValV2 := (a ⋏ ∁b) ≡ w 0#128
def firstE (a : SymValV2) : SymValV2 := a ⋏ w 0xff001ff80000#128
def secondE (a : SymValV2) : SymValV2 := .binOp .shr a (w 10#128) ⋏ w 0xff001ff80000#128
def plusE (a : SymValV2) (n : BitVec 128) : SymValV2 := .binOp .add a (w n)
def gprE : SymValV2 := w 0xffffffff#128
def spE : SymValV2 := w 0x80000000#128

-- A register's bit, and the field of a contract that says where it is saved.
def every1E (p : BitVec 128 → Nat → SymValV2) : SymValV2 :=
  [(0x100000#128, 16), (0x200000#128, 17), (0x400000#128, 18), (0x800000#128, 19), (0x1000000#128, 20)].foldl (fun a x => a ⋏ p x.1 x.2)
    (p 0x80000#128 15)
def every2E (p : BitVec 128 → Nat → SymValV2) : SymValV2 :=
  [(0x4000000#128, 22), (0x8000000#128, 23), (0x10000000#128, 24), (0x10000000000#128, 25), (0x20000000000#128, 26)].foldl
    (fun a x => a ⋏ p x.1 x.2) (p 0x2000000#128 21)
def every3E (p : BitVec 128 → Nat → SymValV2) : SymValV2 :=
  [(0x80000000000#128, 28), (0x100000000000#128, 29), (0x200000000000#128, 30), (0x400000000000#128, 31), (0x800000000000#128, 32)].foldl
    (fun a x => a ⋏ p x.1 x.2) (p 0x40000000000#128 27)
def everyE (p : BitVec 128 → Nat → SymValV2) : SymValV2 := every1E p ⋏ every2E p ⋏ every3E p

section
variable (r next other own callee : Nat)

def movesE := firstE (f r 25) ⋎ secondE (f r 25)

-- The values the conditions on the frame share: as `check` computes them, or numbers of the environment.
structure Shared where
  writes : SymValV2
  one : SymValV2
  two : SymValV2
  moves : SymValV2
  gets : SymValV2
  puts : SymValV2
  held : SymValV2
  saved : SymValV2
  rest : SymValV2
  second : SymValV2
  known : SymValV2
  below : SymValV2
  keeps : SymValV2
  restored : SymValV2
  quiet : SymValV2
  on : SymValV2
  lost : SymValV2
  shared : SymValV2
  pad : SymValV2
  same : SymValV2
  home : SymValV2

def knownE := ((f r 21 ⋏ gprE) ≢ w 0#128) ⋏ ((f r 21 ≡ f r 26) ⋎ (f r 21 ≡ f r 27) ⋎ (f r 21 ≡ f r 28) ⋎ (f r 21 ≡ f r 29)) ⋏
  (f r 23 ⊑ f r 24) ⋏ (f r 24 ⊑ w 0x80000000#128)

def pointerE (k : Nat) (made lost : SymValV2) :=
  (f next k ≡ w 0#128) ⋎ (f next k ≡ made) ⋎ (f next k ≡ f r k) ⋏ ((f r k ⋏ (gprE ⋏ lost)) ≡ w 0#128)

def leadsE (made lost held saved : SymValV2) := insideE (firstE (f next 30)) held ⋏ insideE (secondE (f next 30)) saved ⋏
  pointerE r next 26 made lost ⋏ pointerE r next 27 made lost ⋏ pointerE r next 28 made lost ⋏ pointerE r next 29 made lost

-- Each value by those before it in v.
def computed (v : Shared) : Shared where
  writes := cut (f r 9)
  one := firstE (f r 25)
  two := secondE (f r 25)
  moves := v.one ⋎ v.two
  gets := v.moves ⋏ v.writes
  puts := v.moves ⋏ ∁v.writes
  held := firstE (f r 30) ⋏ ∁v.writes ⋎ v.gets
  saved := secondE (f r 30) ⋎ v.puts
  rest := secondE (f r 30) ⋏ ∁v.puts
  second := plusE (f r 23) 8#128
  known := knownE r
  below := (f r 21 ≡ w 0#128) ⋎ ((f r 21 ⋏ gprE) ≡ spE) ⋏ ((v.writes ⋏ spE) ≡ w 0#128) ⋏ (f r 25 ≡ w 0#128) ⋏ (f r 23 ≡ w 0#128) ⋏
    (.binOp .shr (f r 21) (w 32#128) ≡ f r 24)
  keeps := cut (f callee 8)
  restored := insideE (firstE (cut (f own 8))) v.held
  quiet := (f own 14 ≡ w 0#128) ⋎ (f callee 14 ≡ w 1#128)
  on := leadsE r next (f r 22) v.writes v.held v.saved
  lost := v.writes ⋎ ∁(v.keeps ⋏ cut (m savedRegs))
  shared := (f callee 12 ≡ w 1#128) ⋏ (f r 1 ≡ f callee 0) ⋏ insideE (f own 11) (firstE (f callee 11)) ⋏ everyE (fun _ k => f own k ≡ f callee k) ⋏ v.on
  pad := (f r 14 ≡ m bankRegs) ⋎ (f r 14 ≡ m 0#128)
  same := firstE (f r 30)
  home := secondE (f r 30)

def untouched : Shared := ⟨m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128,
  m 0#128, m 0#128, m 0#128, m 0#128, m 0#128, m 0#128⟩
-- The first of them by the row and the contracts alone.
def raw : Shared :=
  let step := computed r next own callee
  step (step (step (step untouched)))
def named (n : Nat) : Shared := ⟨.arg n, .arg (n + 1), .arg (n + 2), .arg (n + 3), .arg (n + 4), .arg (n + 5), .arg (n + 6), .arg (n + 7), .arg (n + 8),
  .arg (n + 9), .arg (n + 10), .arg (n + 11), .arg (n + 12), .arg (n + 13), .arg (n + 14), .arg (n + 15), .arg (n + 16), .arg (n + 17), .arg (n + 18), .arg (n + 19),
  .arg (n + 20)⟩

section
variable (v : Shared)

def homeE (bit : BitVec 128) (k : Nat) :=
  (((v.one ⋏ w bit) ≡ w 0#128) ⋎ (v.one ≡ w bit) ⋏ (f own k ≡ f r 23)) ⋏
    (((v.two ⋏ w bit) ≡ w 0#128) ⋎ (v.two ≡ w bit) ⋏ (f own k ≡ v.second)) ⋏
    (((v.rest ⋏ w bit) ≡ w 0#128) ⋎ (f own k ⊑ f r 23) ⋏ (plusE (f own k) 8#128 ⊑ f r 23) ⋎ (f r 24 ⊑ f own k))

def homes (l : List (BitVec 128 × Nat)) : List SymValV2 := l.map fun x => homeE r own v x.1 x.2

-- The conditions on the frame, in the order of `check`, by stretches.
def frame0 : List SymValV2 := [(f r 21 ≡ w 0#128) ⋏ ((f r 22 ⋎ f r 25) ≡ w 0#128) ⋎ v.known]

def frame1 : List SymValV2 :=
  [insideE v.moves (firstE (f own 11)) ⋏ insideE (f r 22 ⋏ gprE) (v.writes ⋏ ∁v.moves) ⋏ insideE v.gets (secondE (f r 30)) ⋏ insideE v.puts (firstE (f r 30)) ⋏
      (((v.one ⋏ ∁v.writes) ≡ w 0#128) ⋎ (v.second ⊑ f r 24)) ⋏ (((v.two ⋏ ∁v.writes) ≡ w 0#128) ⋎ (plusE (f r 23) 16#128 ⊑ f r 24)),
    (f own 8 ⋏ ∁(m savedRegs) ⋏ f r 9) ≡ m 0#128] ++
  homes r own v [(0x80000#128, 15), (0x100000#128, 16), (0x200000#128, 17), (0x400000#128, 18), (0x800000#128, 19), (0x1000000#128, 20)]

def frame2 (u : Shared) : List SymValV2 :=
  [(f r 0 ≢ w 0#128) ⋎ u.on, (f r 0 ≢ w 0#128) ⋎ leadsE r other (f r 22) v.writes v.held v.saved,
    (f r 0 ≢ w 1#128) ⋎ u.below ⋏ u.quiet ⋏ (f callee 12 ≡ w 0#128) ⋏ ((u.keeps ⋏ spE) ≢ w 0#128) ⋏
      ((f callee 2 ≡ w 1#128) ⋎ withinE (f own 8 ⋏ ∁(m savedRegs)) (f callee 8))] ++
  homes r own v [(0x2000000#128, 21), (0x4000000#128, 22), (0x8000000#128, 23), (0x10000000#128, 24), (0x10000000000#128, 25), (0x20000000000#128, 26)]

def frame3 (u : Shared) : List SymValV2 :=
  [(f r 0 ≢ w 1#128) ⋎ (f callee 2 ≡ w 1#128) ⋎ leadsE r next (w 0#128) u.lost (v.held ⋏ v.keeps) v.saved,
    (f r 0 ≢ w 1#128) ⋎ (f r 2 ≡ w 0#128) ⋎ (f callee 14 ≡ w 1#128) ⋎ leadsE r other (w 0#128) u.lost (v.held ⋏ v.keeps) v.saved,
    (f r 0 ≢ w 2#128) ⋎ v.restored ⋏ (f r 21 ≡ w 0x8000000080000000#128) ⋏ ((v.writes ⋏ spE) ≡ w 0#128),
    (f r 0 ≢ w 3#128) ⋎ v.quiet ⋏ (v.below ⋏ withinE (f own 8) (f callee 8) ⋏
      ((f callee 12 ≡ w 0#128) ⋏ v.restored ⋏ (f r 21 ≡ w 0x8000000080000000#128) ⋎ u.shared) ⋎ (f r 3 ≡ w 0#128) ⋏ (f own 13 ≡ w 1#128))]

def frame4 : List SymValV2 :=
  [(f r 0 ≢ w 5#128) ⋎ v.pad ⋏ withinE (f own 8) (m savedRegs) ⋏ ((f r 2 ≡ w 0#128) ⋎ leadsE r other (w 0#128) (w 0#128) v.same v.home),
    (f r 0 ≢ w 5#128) ⋎ (f r 14 ≡ m bankRegs) ⋎ leadsE r next (w 0#128) ∁(spE ⋎ w 0x20000000#128) (v.same ⋏ ∁(firstE (f own 11))) v.home,
    (f r 0 ≢ w 5#128) ⋎ (f r 14 ≡ m 0#128) ⋎ leadsE r next (w 0#128) ∁(cut (m savedRegs)) v.same v.home]

def frame5 : List SymValV2 :=
  homes r own v [(0x40000000000#128, 27), (0x80000000000#128, 28), (0x100000000000#128, 29), (0x200000000000#128, 30), (0x400000000000#128, 31), (0x800000000000#128, 32)]
end

def loadedE := f r 16 ⋏ ∁(f r 10) ⋎ f r 10 ⋏ f r 17
def afterE := loadedE r ⋏ ∁(f r 9) ⋎ f r 7 ⋏ ∁(wideE (movesE r))
def storedE := f r 11 ⋏ afterE r
def vagueE (r own : Nat) := wideE (firstE (f own 10 ⋏ f r 30))
def lostE := f r 9 ⋎ f r 11 ⋎ f r 12
def slotsE := f r 17 ⋏ ∁(lostE r) ⋎ storedE r
def keepsE := f r 18 ⋏ ∁(lostE r) ⋎ storedE r ⋏ ∁(wideE (f own 10))
def passedE := slotsE r ⋏ ∁(wideE (f own 10 ⋏ ∁(firstE (f callee 10))))
def losesE (c : Nat) := m bankRegs ⋏ ∁(f c 8)
def holdsE := f r 19 ⋏ ∁(f r 11 ⋎ f r 12)

def followsE (r own next : Nat) (loc slot kept old : SymValV2) :=
  (f next 4 ≡ f r 4) ⋏ withinE (f next 16) (loc ⋎ vagueE next own) ⋏ withinE (f next 17) (slot ⋎ vagueE next own) ⋏
    withinE (f next 18) kept ⋏ withinE (f next 19) old

def handledE (loc : SymValV2) :=
  (f r 2 ≡ w 0#128) ⋎ (f other 0 ≡ w 5#128) ⋏ (f other 4 ≡ f r 4) ⋏ withinE (f other 16) (loc ⋎ vagueE other own)

def flowE := followsE r own next (afterE r) (slotsE r) (keepsE r own) (holdsE r) ⋏ followsE r own other (afterE r) (slotsE r) (keepsE r own) (holdsE r)

def callE := handledE r other own (afterE r ⋏ (f callee 8 ⋎ ∁(m bankRegs))) ⋏
  withinE (f callee 4 ⋎ f callee 6 ⋏ ∁(f r 13)) (passedE r own callee) ⋏
  withinE (f callee 6 ⋏ f r 13) (afterE r) ⋏ withinE (f r 14 ⋎ f r 15) (f callee 7) ⋏
  ((f r 20 ⋏ (m savedRegs ⋎ m frameRegs ⋎ m resultRegs)) ≡ m 0#128) ⋏
  ((f callee 2 ≡ w 1#128) ⋎ followsE r own next (afterE r ⋏ (f callee 8 ⋎ m frameRegs) ⋎ f r 14 ⋎ f r 20) ((slotsE r ⋎ losesE callee) ⋏ f callee 5 ⋎ f r 15 ⋎ f r 20)
    ((keepsE r own ⋎ losesE callee) ⋏ f callee 5 ⋎ f r 15) (m 0#128))

def retE := (f own 2 ≡ w 0#128) ⋏ withinE (f own 5) ((keepsE r own ⋎ holdsE r ⋏ f own 8 ⋏ m savedRegs ⋏ ∁(m bankRegs)) ⋏ ∁(losesE own) ⋎ slotsE r ⋏ losesE own) ⋏
  withinE (f own 7) (afterE r ⋏ m resultRegs)

def tailE := withinE (f callee 4) (passedE r own callee) ⋏ (f callee 6 ≡ m 0#128) ⋏ (f own 7 ≡ m 0#128) ⋏
  withinE (f own 5) ((keepsE r own ⋏ ∁(losesE own) ⋎ (slotsE r ⋎ losesE callee) ⋏ losesE own) ⋏ f callee 5) ⋏ ((f own 2 ≡ w 0#128) ⋎ (f callee 2 ≡ w 1#128) ⋎ (f r 3 ≡ w 0#128))

def handlerE := withinE (f r 6) (f r 16 ⋏ (m frameRegs ⋎ m savedRegs ⋏ ∁(m bankRegs))) ⋏ withinE (f r 14) (m bankRegs) ⋏ handledE r other own (f r 16) ⋏
  followsE r own next (f r 16 ⋏ (m frameRegs ⋎ f r 14)) ((m passedRegs ⋎ m bankRegs) ⋏ ∁(f r 14)) ((m passedRegs ⋎ m bankRegs) ⋏ ∁(f r 14)) (m 0#128)

def maskEs : List SymValV2 :=
  [(f own 1 ⊑ w 1#128) ⋏ withinE (f r 6) (loadedE r ⋏ f r 8) ⋏ withinE (f r 7) (f r 9) ⋏ (f r 0 ⊑ w 5#128),
    (f r 0 ≢ w 0#128) ⋎ flowE r next other own, (f r 0 ≢ w 1#128) ⋎ callE r next other own callee, (f r 0 ≢ w 2#128) ⋎ retE r own,
    (f r 0 ≢ w 3#128) ⋎ tailE r own callee, (f r 0 ≢ w 5#128) ⋎ handlerE r next other own]
end

section
variable (c entry : Nat) (k : SymValV2)

def freshE := (f c 12 ≡ w 0#128) ⋏ (secondE (f entry 30) ≡ w 0#128) ⋏ ((f entry 26 ≡ w 0#128) ⋎ (f entry 26 ≡ w 0x8000000080000000#128)) ⋏
  ((f entry 27 ≡ w 0#128) ⋎ (f entry 27 ≡ w 0x8000000080000000#128)) ⋏ ((f entry 28 ≡ w 0#128) ⋎ (f entry 28 ≡ w 0x8000000080000000#128)) ⋏
  ((f entry 29 ≡ w 0#128) ⋎ (f entry 29 ≡ w 0x8000000080000000#128))
def bodyE := (f entry 4 ≡ k) ⋏ withinE (f entry 16) (f c 6 ⋎ vagueE entry c ⋎ f c 9) ⋏ withinE (f entry 17) (f c 4 ⋎ vagueE entry c ⋎ f c 9) ⋏
  ((f c 9 ⋏ (m savedRegs ⋎ m frameRegs ⋎ m argumentRegs ⋎ f c 4 ⋎ f c 6)) ≡ m 0#128) ⋏
  (((f entry 26 ⋎ f entry 27 ⋎ f entry 28 ⋎ f entry 29) ⋏ gprE ⋏ cut (f c 9)) ≡ w 0#128) ⋏
  ((f c 3 ≡ w 1#128) ⋏ (f c 12 ≡ w 0#128) ⋎ (f entry 19 ≡ m 0#128)) ⋏ insideE (f c 10) (firstE (cut (f c 8))) ⋏
  (freshE c entry ⋎ (f c 12 ≡ w 1#128) ⋏ (f c 1 ≡ w 0#128))
def plainE := withinE (f c 4) (m argumentRegs) ⋏ (f c 6 ≡ m 0#128) ⋏ (f c 7 ≡ m 0#128)

def contractE := withinE (f c 5 ⋎ f c 7) ∁(m frameRegs) ⋏ withinE (f c 6 ⋎ f c 7) ∁(m bankRegs) ⋏ ((f c 1 ≡ w 0#128) ⋏ bodyE c entry k ⋎
  (f c 1 ≡ w 1#128) ⋏ bodyE c entry k ⋏ (plainE c ⋏ withinE (m resultRegs) (f c 5) ⋏ ((f c 2 ≡ w 1#128) ⋎ withinE (m savedRegs) (f c 8))) ⋎
  (f c 1 ≡ w 2#128) ⋏ (plainE c ⋏ withinE (m savedRegs ⋏ ∁(m bankRegs)) (f c 4) ⋏ withinE (f c 5) (m passedRegs) ⋏ withinE (f c 8) (m savedRegs) ⋏ (f c 12 ≡ w 0#128)))

def reservedE (r : Nat) := (f r 4 ≡ w 0#128) ⋏ (f c 1 ≡ w 2#128) ⋏ (f c 2 ≡ w 0#128) ⋏ (f c 3 ≡ w 0#128) ⋏ (f c 4 ≡ m argumentRegs) ⋏
  (f c 5 ≡ m passedRegs) ⋏ (f c 6 ≡ m 0#128) ⋏ (f c 7 ≡ m 0#128) ⋏ (f c 8 ≡ m savedRegs) ⋏ (f c 12 ≡ w 0#128) ⋏ (f c 14 ≡ w 0#128)
end

-- The environments: both slices, row and contract 0, and what a pass of either loop is about.
def env0 (p : PtrVal) (n : UInt64) (q : PtrVal) (m : UInt64) (r0 : Row) (c0 : Contract) : List D :=
  [.list true p n, .list false q m, .row r0, .contract c0]

variable (p : PtrVal) (n : UInt64) (q : PtrVal) (m : UInt64) (r0 : Row) (c0 : Contract)

set_option maxRecDepth 100000 in
theorem reserved_means : den (env0 p n q m r0 c0) 64 (reservedE 3 2) = some (.truth (reservedOk r0 c0)) := rfl

def env1 (k : Nat) (c : Contract) (e : Row) (z : Nat) : List D := env0 p n q m r0 c0 ++ [.word .isize k, .contract c, .row e, .word .isize z]

set_option maxRecDepth 100000 in
theorem contract_means (k : Nat) (c : Contract) (e : Row) (z : Nat) :
    den (env1 p n q m r0 c0 k c e z) 64 (contractE 5 6 (.intCast (.int .i64 false) (.arg 4))) = some (.truth (contractOk c k e)) := rfl

def env2 (k j : Nat) (r next other : Row) (own callee : Contract) (z : Nat) : List D :=
  env0 p n q m r0 c0 ++ [.word .isize k, .word .isize j, .row r, .row next, .row other, .contract own, .contract callee, .word .isize z]

def env3 (k j : Nat) (r next other : Row) (own callee : Contract) (z : Nat) : List D :=
  let writes := word64 r.writes
  let keeps := word64 callee.keeps
  let on := leads r next r.made writes (Row.held r) (Row.saved r)
  env2 p n q m r0 c0 k j r next other own callee z ++ [.word .i64 writes, .word .i64 (first r.moves), .word .i64 (second r.moves),
    .word .i64 (first r.moves ||| second r.moves), .word .i64 (Row.gets r), .word .i64 (Row.puts r), .word .i64 (Row.held r), .word .i64 (Row.saved r),
    .word .i64 (second r.bank &&& nt (Row.puts r)), .word .i64 (plus r.low 8), .truth (knownOk r),
    .truth (belowOk r), .word .i64 keeps, .truth (restoredOk r own), .truth (quietOk own callee), .truth on,
    .word .i64 (writes ||| nt (keeps &&& word64 savedRegs)),
    .truth (callee.part == 1 && r.next == callee.entry && inside own.saves (first callee.saves) && every (fun j => own.home j == callee.home j) && on),
    .truth (r.toLocal == bankRegs || r.toLocal == 0#128), .word .i64 (first r.bank), .word .i64 (second r.bank)]

-- What a stretch of tests asks of the table: conditions i to i + n on the frame.
def asked (i n : Nat) (r next other : Row) (own callee : Contract) : List Bool := ((frameTests r next other own callee).drop i).take n

theorem both {α : Type} {a b : α} {l k : List α} : a = b → l = k → a :: l = b :: k := fun | rfl, rfl => rfl

section
variable (k j : Nat) (r next other : Row) (own callee : Contract) (z : Nat)

abbrev Means (env : List D) (es : List SymValV2) (xs : List Bool) : Prop := es.map (den env 64) = xs.map (fun x => some (.truth x))

set_option maxRecDepth 100000 in
theorem frame0_means : Means (env2 p n q m r0 c0 k j r next other own callee z) (frame0 6 (raw 6 7 9 10)) (asked 0 1 r next other own callee) := rfl
set_option maxRecDepth 100000 in
theorem frame1_means : Means (env3 p n q m r0 c0 k j r next other own callee z) (frame1 6 9 (named 12)) (asked 1 8 r next other own callee) := by
  iterate 7 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem frame2_means : Means (env3 p n q m r0 c0 k j r next other own callee z) (frame2 6 8 9 10 (named 12) (computed 6 7 9 10 (named 12))) (asked 9 9 r next other own callee) := by
  iterate 8 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem frame3_means : Means (env3 p n q m r0 c0 k j r next other own callee z) (frame3 6 7 8 9 10 (named 12) (computed 6 7 9 10 (named 12))) (asked 18 4 r next other own callee) := by
  iterate 3 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem frame4_means : Means (env3 p n q m r0 c0 k j r next other own callee z) (frame4 6 7 8 9 (named 12)) (asked 22 3 r next other own callee) := by
  iterate 2 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem frame5_means : Means (env3 p n q m r0 c0 k j r next other own callee z) (frame5 6 9 (named 12)) (asked 25 6 r next other own callee) := by
  iterate 5 refine both rfl ?_
  rfl
end

set_option maxRecDepth 100000 in
theorem masks_mean (k j : Nat) (r next other : Row) (own callee : Contract) (z : Nat) :
    (maskEs 6 7 8 9 10).map (den (env2 p n q m r0 c0 k j r next other own callee z) 64) =
      (maskTests r next other own callee).map (fun x => some (.truth x)) := by
  iterate 5 refine both rfl ?_
  rfl

def eqL : Live SymValV2 → Live SymValV2 → Bool
  | [], [] => true
  | (x, some a) :: l, (y, some b) :: k => Nat.beq x y && (eqE 64 a b && eqL l k)
  | (x, none) :: l, (y, none) :: k => Nat.beq x y && eqL l k
  | _, _ => false

theorem eqL_ok : ∀ {l k : Live SymValV2}, eqL l k = true → l = k
  | [], [], _ => rfl
  | (_, some _) :: _, (_, some _) :: _, h => by
    unfold eqL at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqE_ok h.2.1, eqL_ok h.2.2]
  | (_, none) :: _, (_, none) :: _, h => by
    unfold eqL at h; rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_ok h.2]
  | [], _ :: _, h => by cases h
  | (_, some _) :: _, [], h => by cases h
  | (_, none) :: _, [], h => by cases h
  | (_, some _) :: _, (_, none) :: _, h => by cases h
  | (_, none) :: _, (_, some _) :: _, h => by cases h

def agree : Out → Out → Bool
  | .stop b i l, .stop b' i' l' => Nat.beq b b' && (Nat.beq i i' && eqL l l')
  | .test e n y, .test e' n' y' => eqE 64 e e' && (agree n n' && agree y y')
  | .want e x o, .want e' x' o' => eqE 64 e e' && (x == x' && agree o o')
  | .fetch a b i n o, .fetch a' b' i' n' o' => Nat.beq a a' && (b == b' && (eqE 64 i i' && (Nat.beq n n' && agree o o')))
  | .next i n o, .next i' n' o' => eqE 64 i i' && (Nat.beq n n' && agree o o')
  | .ret e, .ret e' => eqE 64 e e'
  | _, _ => false

theorem agree_ok : ∀ {a b : Out}, agree a b = true → a = b := by
  intro a
  induction a with
  | stop b i l =>
    intro c h; cases c <;> first | cases h | skip
    unfold agree at h; simp only [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqL_ok h.2.2]
  | test e n y hn hy =>
    intro c h; cases c <;> first | cases h | skip
    unfold agree at h; simp only [Bool.and_eq_true] at h
    rw [eqE_ok h.1, hn h.2.1, hy h.2.2]
  | want e x o ho =>
    intro c h; cases c <;> first | cases h | skip
    unfold agree at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [eqE_ok h.1, h.2.1, ho h.2.2]
  | fetch a b i n o ho =>
    intro c h; cases c <;> first | cases h | skip
    unfold agree at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [Nat.eq_of_beq_eq_true h.1, h.2.1, eqE_ok h.2.2.1, Nat.eq_of_beq_eq_true h.2.2.2.1, ho h.2.2.2.2]
  | next i n o ho =>
    intro c h; cases c <;> first | cases h | skip
    unfold agree at h; simp only [Bool.and_eq_true] at h
    rw [eqE_ok h.1, Nat.eq_of_beq_eq_true h.2.1, ho h.2.2]
  | ret e => intro c h; cases c <;> first | cases h | (unfold agree at h; rw [eqE_ok h])
  | fail => intro c h; cases c <;> cases h

def size (a : Nat) : SymValV2 := .sliceLen (.arg a)
-- What each run comes to.
def no : Out := .ret (.conc (.bool false))
def lt (a b : SymValV2) : SymValV2 := .binOp .lt a b
def i64 (a : SymValV2) : SymValV2 := .intCast (.int .i64 false) a
def index (a : SymValV2) : SymValV2 := .intCast (.int .isize false) a
def zero : SymValV2 := .conc (.scalar ⟨.isize, false, 0#128⟩)

-- The live locals at the heads of the loops. Locals without storage statements hold a value after the first pass.
def one : SymValV2 := .conc (.scalar ⟨.isize, false, 1#128⟩)
def fixed : Live SymValV2 := [(1, some (.arg 0)), (2, some (.arg 1)), (3, some (size 0)), (5, some (size 1)), (14, some (.arg 2)),
  (16, some (size 0)), (18, some (.arg 3)), (20, some (size 1))]

def unit (past : Bool) : Live SymValV2 := if past then [(58, some (.conc .unit))] else []
def read (past : Bool) : Live SymValV2 := if past then [(64, some (size 1)), (75, some (size 0))] else []
def lengths (later : Bool) : Live SymValV2 := if later then
  [(277, some (size 0)), (303, some (size 0)), (308, some (size 0)), (313, some (size 1)), (318, some (size 1))] else []

def head1 (past : Bool) (k : SymValV2) : Live SymValV2 := fixed ++ (56, some k) :: (57, none) :: unit past ++ read past
def head2 (past later : Bool) (k j : SymValV2) : Live SymValV2 := fixed ++ (56, some k) :: unit (past || later) ++ read past ++
  (270, some j) :: (271, none) :: lengths later
-- Reads element i of slice a as value n, once the code has tested the index.
def take (rows : Bool) (i : SymValV2) (n : Nat) (o : Out) : Out :=
  let a := if rows then 0 else 1
  .want (lt i (size a)) true (.fetch a rows i n o)

-- One test after the other, with false at the first that fails.
def tests : List SymValV2 → Out → Out
  | [], o => o
  | e :: es, o => .test e no (tests es o)

def begins : Out := .test ((size 0 ≡ zero) ⋎ lt (size 1) (.conc (.scalar ⟨.isize, false, 2#128⟩)))
  (take true zero 2 (take false zero 3 (.test (reservedE 3 2) no (.stop 9 0 (head1 false one))))) no

def pass1 (past : Bool) : Out := .test (lt (.arg 4) (size 1)) (.stop 18 0 (head2 past false (.arg 4) one))
  (take false (.arg 4) 5 (.test (.binOp .ge (f 5 0) (i64 (size 0))) (take true (index (f 5 0)) 6
    (.test (contractE 5 6 (i64 (.arg 4))) no (.next (.arg 4) 7 (.stop 9 0 (head1 true (.arg 7)))))) no))

-- Within a pass: once a row and what it refers to are loaded, all but the callee's contract, and once that is too.
def within' (callee : Live SymValV2) : Live SymValV2 := fixed ++ (56, some (.arg 4)) :: unit true ++ read true ++
  [(270, some (.arg 5)), (271, none), (272, none), (275, some (.arg 6)), (277, some (size 0)), (300, some (.arg 7)), (303, some (size 0)), (305, some (.arg 8)),
    (308, some (size 0)), (310, some (.arg 9)), (313, some (size 1))] ++ callee ++ [(318, some (size 1))]
def ready : Live SymValV2 := within' [(315, none), (316, some (index (f 6 3)))]
def whole : Live SymValV2 := within' [(315, some (.arg 10))]
def shares (v : Shared) : Live SymValV2 := whole ++ [(320, none), (321, some v.writes), (323, some v.one), (325, some v.two), (328, some v.moves), (331, some v.gets),
  (334, some v.puts), (338, some v.held), (345, some v.saved), (350, some v.rest), (356, some v.second), (358, some v.known)]
def truths : SymValV2 := (List.replicate 5 (SymValV2.conc (.bool true))).foldl (· ⋏ ·) (.conc (.bool true))
def shares2 : Live SymValV2 := shares (named 12) ++ [(457, some truths), (458, none), (667, none)]
def shares3 (v : Shared) : Live SymValV2 := shares (named 12) ++ [(708, some v.below), (729, some v.keeps), (731, some v.restored), (738, some v.quiet), (743, some v.on)]
def shares4 (v : Shared) : Live SymValV2 := shares3 (named 12) ++ [(1193, some v.lost), (1397, some v.shared), (1484, some v.pad), (1489, some v.same),
  (1491, some v.home)]

def pass2 : Out := .test (lt (.arg 5) (size 0)) (.ret (.conc (.bool true)))
  (take true (.arg 5) 6 (.test (lt (f 6 1) (i64 (size 0)) ⋏ lt (f 6 2) (i64 (size 0)) ⋏ lt (f 6 4) (i64 (size 1)) ⋏ lt (f 6 3) (i64 (size 1))) no
    (take true (index (f 6 1)) 7 (take true (index (f 6 2)) 8 (take false (index (f 6 4)) 9
      (.want (lt (index (f 6 3)) (size 1)) true (.stop 26 0 ready)))))))

def by' : Shared := computed 6 7 9 10 (named 12)
def pass3 : Out := .fetch 1 false (index (f 6 3)) 10 (tests (frame0 6 (raw 6 7 9 10)) (.stop 27 5 (shares (raw 6 7 9 10))))
def pass4 : Out := tests (frame1 6 9 (named 12)) (.stop 43 7 shares2)
def pass5 : Out := tests (frame2 6 8 9 10 (named 12) by') (.stop 61 7 (shares3 by' ++ [(942, some truths), (943, none), (1152, none)]))
def pass6 : Out := tests (frame3 6 7 8 9 10 (named 12) by') (.stop 69 5 (shares4 by'))
def pass7 : Out := tests (frame4 6 7 8 9 (named 12)) (.stop 75 5 (shares4 (named 12)))
def pass8 : Out := tests (frame5 6 9 (named 12)) (.stop 87 34 whole)
def pass9 : Out := tests (maskEs 6 7 8 9 10) (.next (.arg 5) 11 (.stop 18 0 (head2 true true (.arg 4) (.arg 11))))

def used : Nat := marked Captured.body_0.basicBlocks 0
def cuts (b i : Nat) : Bool := match b, i with
  | 9, 0 | 18, 0 | 26, 0 | 27, 5 | 43, 7 | 61, 7 | 69, 5 | 75, 5 | 87, 34 => true
  | _, _ => false
noncomputable def types : BinTree MirTy := binTreeOfList Captured.body_0.locals

noncomputable def outcome (ks : List K) (plan : List Nat) (b i : Nat) (l : Live SymValV2) : Out :=
  match Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b with
  | some bb => match Nat.ble i bb.statements.length with
    | true => exec used types Captured.body_0 ks cuts 8000 plan (bb.statements.drop i) bb b i (binTreeOfList (slotsOf used l 0 Captured.body_0.locals))
    | false => .fail
  | none => .fail

def kinds0 : List K := [.list true, .list false, .row, .contract]
def kinds1 : List K := kinds0 ++ [.word .isize, .contract, .row, .word .isize]
def kinds2 : List K := kinds0 ++ [.word .isize, .word .isize, .row, .row, .row, .contract, .contract, .word .isize]

def kinds3 : List K := kinds2 ++ List.replicate 10 (.word .i64) ++
  [.truth, .truth, .word .i64, .truth, .truth, .truth, .word .i64, .truth, .truth, .word .i64, .word .i64]

def entry : Live SymValV2 := [(1, some (.arg 0)), (2, some (.arg 1)), (3, some (size 0)), (5, some (size 1)), (6, none)]
-- Where one stretch ends the next begins, with the shared values by their numbers.
section
variable (p : PtrVal) (n : UInt64) (q : PtrVal) (m : UInt64) (r0 : Row) (c0 : Contract) (k j : Nat) (r next other : Row) (own callee : Contract) (z : Nat)
set_option maxRecDepth 100000 in
theorem link1 : shown (env2 p n q m r0 c0 k j r next other own callee z) (shares (raw 6 7 9 10)) = shown (env3 p n q m r0 c0 k j r next other own callee z) (shares (named 12)) := by
  iterate 36 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem link2 : shown (env3 p n q m r0 c0 k j r next other own callee z) (shares3 by' ++ [(942, some truths), (943, none), (1152, none)]) =
    shown (env3 p n q m r0 c0 k j r next other own callee z) (shares3 (named 12) ++ [(942, some truths), (943, none), (1152, none)]) := by
  iterate 44 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem link3 : shown (env3 p n q m r0 c0 k j r next other own callee z) (shares4 by') = shown (env3 p n q m r0 c0 k j r next other own callee z) (shares4 (named 12)) := by
  iterate 46 refine both rfl ?_
  rfl
set_option maxRecDepth 100000 in
theorem link4 : shown (env3 p n q m r0 c0 k j r next other own callee z) whole = shown (env2 p n q m r0 c0 k j r next other own callee z) whole := by
  iterate 24 refine both rfl ?_
  rfl
end
end Rules

end Proof
