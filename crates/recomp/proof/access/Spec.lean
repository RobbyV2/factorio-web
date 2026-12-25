prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

inductive Class | plain | ordered | exclusive | rmw | fence
inductive Kind | plain | atomic | fence

abbrev Mapping := Class → Bool → Kind

-- `named`: the source performs this plain access through std::atomic.
-- A marked access may race. An unmarked one is ordinary C++ data.
def marked (c : Class) (named : Bool) : Prop :=
  c ≠ .fence ∧ (c ≠ .plain ∨ named = true)

inductive Plus {α : Type} (r : α → α → Prop) : α → α → Prop
  | one {a b} : r a b → Plus r a b
  | more {a b c} : r a b → Plus r b c → Plus r a c

def Acyclic {α : Type} (r : α → α → Prop) : Prop := ∀ a, ¬ Plus r a a

-- WebAssembly threads proposal, core/exec/relaxed.rst, on one shared memory
-- without wait and notify. Plain i64 and v128 accesses may tear. hbTot is stated
-- in ECMA-262 (sequentially consistent atomics), whose model this one shares.
structure Wasm (F : Type) where
  reads : F → Prop
  writes : F → Prop
  init : F → Prop
  sc : F → Prop
  notears : F → Prop
  lo : F → Nat
  size : F → Nat
  readByte : F → Nat → Nat
  writeByte : F → Nat → Nat
  hb : F → F → Prop
  tot : F → F → Prop
  rf : Nat → F → F → Prop

namespace Wasm
variable {F : Type} (w : Wasm F)

def covers (f : F) (k : Nat) : Prop := w.lo f ≤ k ∧ k < w.lo f + w.size f
def overlap (f g : F) : Prop := ∃ k, w.covers f k ∧ w.covers g k
def same (f g : F) : Prop := w.lo f = w.lo g ∧ w.size f = w.size g
def sync (f g : F) : Prop := w.same f g ∧ w.sc f ∧ w.sc g
def whole (f : F) : Prop := w.sc f ∨ w.notears f

structure Consistent : Prop where
  irrefl : ∀ f, ¬ w.tot f f
  trans : ∀ {f g h}, w.tot f g → w.tot g h → w.tot f h
  total : ∀ f g, f = g ∨ w.tot f g ∨ w.tot g f
  hbTot : ∀ {f g}, w.hb f g → w.tot f g
  hbTrans : ∀ {f g h}, w.hb f g → w.hb g h → w.hb f h
  rmwSc : ∀ f, w.reads f → w.writes f → w.sc f
  initFirst : ∀ f g, w.init f → f ≠ g → w.overlap f g → w.hb f g
  readsEach : ∀ r k, w.reads r → w.covers r k → ∃ s, w.rf k s r
  source : ∀ {k s r}, w.rf k s r →
    r ≠ s ∧ w.writes s ∧ w.covers r k ∧ w.covers s k ∧ w.readByte r k = w.writeByte s k
  notFuture : ∀ {k s r}, w.rf k s r → ¬ w.hb r s
  synchronizes : ∀ {k s r}, w.rf k s r → w.sync s r → w.hb s r
  notStale : ∀ {k s r}, w.rf k s r → ∀ m, w.writes m → w.hb s m → w.hb m r → ¬ w.covers m k
  scLast : ∀ {k s r}, w.rf k s r → ∀ m, w.writes m → w.hb s r →
    (w.tot s m → w.tot m r → w.sync s r → ¬ w.sync m r) ∧
    (w.hb s m → w.tot m r → ¬ w.sync m r) ∧
    (w.tot s m → w.hb m r → ¬ w.sync s m)
  noTear : ∀ {j k s t r}, w.rf j s r → w.rf k t r → w.whole r →
    w.same r s → w.whole s → w.same r t → w.whole t → s = t

end Wasm

-- One Armv8-A candidate without rf and co. An event is one single-copy atomic
-- access, so STP is two and an unaligned access one per byte. An LSE atomic is a
-- read and a write joined by rmw, as are LDXR and its successful STXR.
structure Arm (E : Type) where
  reads : E → Prop
  writes : E → Prop
  init : E → Prop
  cls : E → Class
  named : E → Bool
  acquire : E → Prop
  acquirePC : E → Prop
  release : E → Prop
  dmb : E → Prop
  dmbLd : E → Prop
  dmbSt : E → Prop
  isb : E → Prop
  thread : E → Nat
  lo : E → Nat
  size : E → Nat
  byte : E → Nat → Nat
  po : E → E → Prop
  addr : E → E → Prop
  data : E → E → Prop
  ctrl : E → E → Prop
  rmw : E → E → Prop
  -- further local order, such as DSB and pick dependencies. Up to all of po (deps
  -- below), where external is sequential consistency: Sound shows that much.
  other : E → E → Prop

-- Mixed-size aarch64.cat: rf and co relate bytes, and what one byte observes
-- orders the whole access (obs; sca-class).
namespace Arm
variable {E : Type} (a : Arm E) (rf co : Nat → E → E → Prop)

def covers (x : E) (k : Nat) : Prop := a.lo x ≤ k ∧ k < a.lo x + a.size x
def access (x : E) : Prop := a.reads x ∨ a.writes x
def mem (x : E) : Prop := a.access x ∧ 0 < a.size x
def meets (x y : E) : Prop := ∃ k, a.covers x k ∧ a.covers y k
def same (x y : E) : Prop := a.lo x = a.lo y ∧ a.size x = a.size y
def mark (x : E) : Prop := marked (a.cls x) (a.named x)
def fr (k : Nat) (x y : E) : Prop := ∃ s, rf k s x ∧ co k s y
def ext (r : Nat → E → E → Prop) (x y : E) : Prop := (∃ k, r k x y) ∧ a.thread x ≠ a.thread y
def int (r : Nat → E → E → Prop) (x y : E) : Prop := (∃ k, r k x y) ∧ a.thread x = a.thread y

def obs (x y : E) : Prop :=
  a.ext rf x y ∨ a.ext (fr rf co) x y ∨ a.ext co x y

def haz (x y : E) : Prop :=
  ∃ m, a.reads x ∧ a.po x m ∧ a.reads m ∧ a.meets x m ∧ a.ext (fr rf co) m y

def dob (x y : E) : Prop :=
  a.addr x y ∨ a.data x y ∨ (a.ctrl x y ∧ a.writes y) ∨
  (∃ i, (a.ctrl x i ∨ ∃ m, a.addr x m ∧ a.po m i) ∧ a.isb i ∧ a.po i y) ∨
  (a.po x y ∧ a.meets x y ∧ a.writes y) ∨
  (∃ m, a.addr x m ∧ a.po m y ∧ a.writes y) ∨
  (∃ m, (a.ctrl x m ∨ a.data x m) ∧ a.int co m y) ∨
  (∃ m, (a.addr x m ∨ a.data x m) ∧ a.int rf m y)

def aob (x y : E) : Prop :=
  a.rmw x y ∨ ((∃ r, a.rmw r x) ∧ a.int rf x y ∧ (a.acquire y ∨ a.acquirePC y))

def bob (x y : E) : Prop :=
  (∃ f, a.po x f ∧ a.dmb f ∧ a.po f y) ∨
  (a.release x ∧ a.po x y ∧ a.acquire y) ∨
  (∃ f, a.reads x ∧ a.po x f ∧ a.dmbLd f ∧ a.po f y) ∨
  ((a.acquire x ∨ a.acquirePC x) ∧ a.po x y) ∨
  (∃ f, a.writes x ∧ a.po x f ∧ a.dmbSt f ∧ a.po f y ∧ a.writes y) ∨
  (a.po x y ∧ a.release y) ∨
  ((∃ r, a.rmw r x ∧ a.acquire r) ∧ a.release x ∧ a.po x y) ∨
  (∃ m, a.po x m ∧ a.release m ∧ a.int co m y)

def ob (x y : E) : Prop :=
  a.mem x ∧ a.mem y ∧
    (a.obs rf co x y ∨ a.haz rf co x y ∨ a.dob rf co x y ∨ a.aob rf x y ∨ a.bob co x y ∨ a.other x y)

def poByte (k : Nat) (x y : E) : Prop :=
  a.po x y ∧ a.access x ∧ a.access y ∧ a.covers x k ∧ a.covers y k

-- Internal visibility per byte, external visibility per access and atomicity.
structure Consistent : Prop where
  source : ∀ {k s x}, rf k s x →
    a.writes s ∧ a.reads x ∧ a.covers s k ∧ a.covers x k ∧ a.byte x k = a.byte s k
  readsEach : ∀ x k, a.reads x → a.covers x k → ∃ s, rf k s x ∧ ∀ t, rf k t x → t = s
  coWrites : ∀ {k x y}, co k x y → a.writes x ∧ a.writes y ∧ a.covers x k ∧ a.covers y k
  coIrrefl : ∀ k x, ¬ co k x x
  coTrans : ∀ {k x y z}, co k x y → co k y z → co k x z
  coTotal : ∀ k x y, a.writes x → a.writes y → a.covers x k → a.covers y k →
    x = y ∨ co k x y ∨ co k y x
  coInit : ∀ k x y, a.init x → a.writes y → a.covers x k → a.covers y k → x ≠ y → co k x y
  internal : ∀ k, Acyclic (fun x y => a.poByte k x y ∨ rf k x y ∨ co k x y ∨ fr rf co k x y)
  external : Acyclic (a.ob rf co)
  atomic : ∀ x y z, a.rmw x y → a.ext (fr rf co) x z → a.ext co z y → False

end Arm

-- How the emitted module carries the Arm accesses: h x k is the Wasm event for
-- byte k of x. Unmarked accesses may share an event (STP as one v128.store) or
-- be split over several (a v128 as two i64), a marked access is one event of its own
-- address and width. LDXR is a load, a successful STXR a compare-exchange.
structure Translates {E F : Type} (κ : Mapping) (a : Arm E) (w : Wasm F) (h : E → Nat → F) : Prop where
  poIrrefl : ∀ x, ¬ a.po x x
  poTrans : ∀ {x y z}, a.po x y → a.po y z → a.po x z
  split : ∀ x, a.reads x → ¬ a.writes x
  access : ∀ x, a.access x → a.cls x ≠ .fence
  reads : ∀ x k, a.reads x → a.covers x k →
    w.reads (h x k) ∧ w.covers (h x k) k ∧ a.byte x k = w.readByte (h x k) k
  writes : ∀ x k, a.writes x → a.covers x k →
    w.writes (h x k) ∧ w.covers (h x k) k ∧ a.byte x k = w.writeByte (h x k) k
  onto : ∀ f k, w.writes f → w.covers f k → ∃ x, a.writes x ∧ a.covers x k ∧ h x k = f
  distinct : ∀ x y k, a.writes x → a.writes y → a.covers x k → a.covers y k → h x k = h y k → x = y
  -- an access that shares an event is not also split
  shared : ∀ x y j k, a.access x → a.access y → a.covers x j → a.covers y k → h x j = h y k →
    x = y ∨ ((∀ i, a.covers x i → h x i = h x j) ∧ ∀ i, a.covers y i → h y i = h y k)
  update : ∀ x y j k, a.reads x → a.writes y → a.covers x j → a.covers y k → h x j = h y k → a.rmw x y
  -- no other access is ordered between the parts of a split one
  block : ∀ x i j g, a.access x → a.covers x i → a.covers x j →
    (w.hb (h x i) g → w.hb (h x j) g ∨ ∃ k, a.covers x k ∧ g = h x k) ∧
    (w.hb g (h x i) → w.hb g (h x j) ∨ ∃ k, a.covers x k ∧ g = h x k)
  exact : ∀ x k, a.access x → a.mark x → a.covers x k →
    h x k = h x (a.lo x) ∧ w.lo (h x k) = a.lo x ∧ w.size (h x k) = a.size x
  init : ∀ x, a.init x → a.writes x ∧ ∀ k, a.covers x k → w.init (h x k)
  kind : ∀ x k, a.access x → ¬ a.init x → a.covers x k →
    (w.sc (h x k) ↔ κ (a.cls x) (a.named x) = .atomic)
  po : ∀ x y j k, a.po x y → a.access x → a.access y → a.covers x j → a.covers y k →
    w.hb (h x j) (h y k) ∨ h x j = h y k
  deps : ∀ x y, a.addr x y ∨ a.data x y ∨ a.ctrl x y ∨ a.other x y → a.po x y
  rmw : ∀ x y, a.rmw x y →
    a.reads x ∧ a.writes y ∧ a.same x y ∧ a.po x y ∧ ∀ k, a.covers y k → w.reads (h y k)

def conflict {E : Type} (a : Arm E) (k : Nat) (x y : E) : Prop :=
  x ≠ y ∧ a.access x ∧ a.access y ∧ (a.writes x ∨ a.writes y) ∧ a.covers x k ∧ a.covers y k

def ordered {E F : Type} (w : Wasm F) (h : E → Nat → F) (k : Nat) (x y : E) : Prop :=
  h x k = h y k ∨ w.hb (h x k) (h y k) ∨ w.hb (h y k) (h x k)

-- Any two accesses that race are marked and have one address and width. All
-- others may overlap at any address and width.
def RacesMarked {E F : Type} (a : Arm E) (w : Wasm F) (h : E → Nat → F) : Prop :=
  ∀ x y k, conflict a k x y →
    ordered w h k x y ∨ (¬ a.init x ∧ ¬ a.init y ∧ a.mark x ∧ a.mark y ∧ a.same x y)

-- The compare-exchange of a successful STXR reads the write its LDXR read.
def SameSource {E F : Type} (a : Arm E) (w : Wasm F) (h : E → Nat → F) : Prop :=
  ∀ x y k, a.rmw x y → a.covers x k → h x k ≠ h y k → ∀ s, w.rf k s (h x k) → w.rf k s (h y k)

def last {α : Type} (writes : α → Prop) (lt : α → α → Prop) (x : α) : Prop :=
  writes x ∧ ∀ y, writes y → y = x ∨ lt y x

-- The Arm execution with the same reads, values and final memory exists.
def Explained {E F : Type} (a : Arm E) (w : Wasm F) (h : E → Nat → F) : Prop :=
  ∃ rf co : Nat → E → E → Prop, a.Consistent rf co ∧
    (∀ k s x, rf k s x → w.rf k (h s k) (h x k)) ∧
    (∀ x k, a.writes x → a.covers x k →
      (last (fun y => a.writes y ∧ a.covers y k) (co k) x ↔
       last (fun f => w.writes f ∧ w.covers f k) w.tot (h x k)))

def Sound (κ : Mapping) : Prop :=
  ∀ (E F : Type) (a : Arm E) (w : Wasm F) (h : E → Nat → F),
    w.Consistent → Translates κ a w h → RacesMarked a w h → SameSource a w h → Explained a w h

-- Without SameSource even the all-atomic mapping loses exclusives to ABA.
def ExclusiveGap : Prop :=
  ∃ (E F : Type) (a : Arm E) (w : Wasm F) (h : E → Nat → F),
    w.Consistent ∧ Translates (fun _ _ => .atomic) a w h ∧ RacesMarked a w h ∧ ¬ Explained a w h

-- Races between atomics of different width: a load-acquire that reads a narrower
-- store-release synchronizes on Arm and not in Wasm.
def WidthGap : Prop :=
  ∃ (E F : Type) (a : Arm E) (w : Wasm F) (h : E → Nat → F),
    w.Consistent ∧ Translates (fun _ _ => .atomic) a w h ∧ SameSource a w h ∧
    (∀ x y k, conflict a k x y → ordered w h k x y ∨ (a.mark x ∧ a.mark y)) ∧ ¬ Explained a w h

-- DMB between plain accesses orders them on Arm. atomic.fence does not.
def FenceGap (κ : Mapping) : Prop :=
  ∃ (E F : Type) (a : Arm E) (w : Wasm F) (h : E → Nat → F),
    w.Consistent ∧ Translates κ a w h ∧ SameSource a w h ∧
    (∀ x y, a.po x y → a.access x → a.access y → ∃ f, a.dmb f ∧ a.po x f ∧ a.po f y) ∧
    ¬ Explained a w h

-- The hypotheses of Sound hold together on an execution with a race between
-- marked accesses of two threads, a conflict of different widths across threads
-- ordered by hb, a load whose bytes come from two writes, and two Arm stores
-- carried by one Wasm store.
def Witness (κ : Mapping) : Prop :=
  ∃ (E F : Type) (a : Arm E) (w : Wasm F) (h : E → Nat → F),
    w.Consistent ∧ Translates κ a w h ∧ RacesMarked a w h ∧ SameSource a w h ∧
    (∃ x y k, conflict a k x y ∧ a.thread x ≠ a.thread y ∧ ¬ ordered w h k x y) ∧
    (∃ x y k, conflict a k x y ∧ a.thread x ≠ a.thread y ∧ ¬ a.init x ∧ ¬ a.same x y ∧
      w.hb (h x k) (h y k)) ∧
    (∃ x j k s t, a.reads x ∧ a.covers x j ∧ a.covers x k ∧
      w.rf j s (h x j) ∧ w.rf k t (h x k) ∧ s ≠ t) ∧
    (∃ x y j k, x ≠ y ∧ a.writes x ∧ a.writes y ∧ a.covers x j ∧ a.covers y k ∧ h x j = h y k)

-- Arm ARM C4.1, loads and stores: fixed fields of the encoding groups.
def field (word : BitVec 64) (mask value : Nat) : Bool := decide (Nat.land word.toNat mask = value)

def classOf (word : BitVec 64) : Class :=
  if field word 0x3fa00000 0x08000000 then .exclusive   -- LDXR STXR
  else if field word 0xbfa00000 0x88200000 then .exclusive -- LDXP STXP
  else if field word 0x3fa00000 0x08800000 then .ordered  -- LDAR STLR LDLAR STLLR
  else if field word 0x3f000000 0x08000000 then .rmw     -- CAS CASP
  else if field word 0x3f20fc00 0x3820c000 then .ordered  -- LDAPR
  else if field word 0x3f200c00 0x38200000 then .rmw     -- LDADD SWP
  else if field word 0x3f200c00 0x19000000 then .ordered  -- LDAPUR STLUR
  else if field word 0xfffff0df 0xd503309f then .fence    -- DSB DMB
  else .plain

def chosen : Mapping
  | .fence, _ => .fence
  | .plain, false => .plain
  | _, _ => .atomic

def kindOf (atomic fence : Bool) : Kind :=
  if fence then .fence else if atomic then .atomic else .plain

noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      (∀ (word : BitVec 64) (named : Bool), ∃ atomic fence : Bool,
        chosen (classOf word) named = kindOf atomic fence ∧
        Behavior (entryProgForBody program 0)
          { args := [.scalar ⟨.i64, false, bvZeroExtend 128 word⟩, .bool named] }
          (.returned ⟨.bool atomic, ⟨[]⟩⟩) ∧
        Behavior (entryProgForBody program 1)
          { args := [.scalar ⟨.i64, false, bvZeroExtend 128 word⟩] }
          (.returned ⟨.bool fence, ⟨[]⟩⟩)) ∧
      Sound chosen ∧
      (∀ κ, Sound κ ↔ ∀ c named, marked c named → κ c named = .atomic) ∧
      (∀ κ, κ .plain false = .plain → FenceGap κ) ∧
      ExclusiveGap ∧ WidthGap ∧ Witness chosen }

end Spec
