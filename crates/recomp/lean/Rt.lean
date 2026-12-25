/-
What the emitted C means: the operations of rt.h, guest memory, and how a function goes from block to block.
`fw lean` writes definitions over these. A floating-point value is its bit pattern. Guest memory is separate from Ctx.
One thread: nothing else changes memory between two statements.
-/
prelude
import Init.Prelude
import Init.Notation
import Init.Tactics
import Init.TacticsExtra
import Init.ByCases
import Init.RCases
import Init.Core
import Init.Control
import Init.WF
import Init.WFTactics
import Init.Data
import Init.NotationExtra
import Init.SimpLemmas
import Init.PropLemmas
import Init.Conv
import Init.Simproc
import Init.SizeOfLemmas
import Init.BinderPredicates
import Init.Ext
import Init.Omega
import Init.Grind
noncomputable section
namespace Rt

abbrev U8 := BitVec 8
abbrev U16 := BitVec 16
abbrev U32 := BitVec 32
abbrev U64 := BitVec 64
abbrev V128 := BitVec 128

/- What the text leaves open, as one value nobody knows: a theorem holds whatever it is. The tests put a value here. -/
structure Unknown where
  wide : Bool                    -- Memory64
  nan : Nat → Nat → Nat → Nat    -- the NaN of an engine, by operation and operands
  row : U32 → U32                -- the address in a row of the dispatch table, 0 in a free one
def unknown : Unknown := Classical.choice ⟨⟨true, fun _ _ _ => 0, fun _ => 0⟩⟩
-- a local without a value: anything, and nothing says that two of them agree
def unset {α : Type} [h : Nonempty α] (name : String) : α :=
  (Classical.choice (h.elim fun a => ⟨fun _ => a⟩) : String → α) name

/-! Guest memory. `pages` is the size of the Wasm memory in 64 KiB. An address wraps; the module traps there instead. -/

structure Mem where
  byte : U64 → U8
  pages : U64

/- `wide` is Memory64. A theorem that leaves it open holds for wasm32 too. The specification keeps a memory at 2^48 pages, and at 2^16
in wasm32. -/
def wide : Bool := unknown.wide
def Mem.size (m : Mem) : U64 :=
  let most := if wide then 0x1000000000000#64 else 0x10000#64
  if most.ult m.pages then most else m.pages
def ld8 (m : Mem) (a : U64) : U8 := m.byte a
def ld16 (m : Mem) (a : U64) : U16 := m.byte (a + 1) ++ m.byte a
def ld32 (m : Mem) (a : U64) : U32 := m.byte (a + 3) ++ m.byte (a + 2) ++ m.byte (a + 1) ++ m.byte a
def ld64 (m : Mem) (a : U64) : U64 :=
  m.byte (a + 7) ++ m.byte (a + 6) ++ m.byte (a + 5) ++ m.byte (a + 4) ++ m.byte (a + 3) ++ m.byte (a + 2) ++ m.byte (a + 1) ++ m.byte a
def ld128 (m : Mem) (a : U64) : V128 := ld64 m (a + 8) ++ ld64 m a

/- With `--traps` an access of n bytes at `MEM(T, a, k)` first asks what the engine asks. wasm32 narrows the address before it adds the
constant. -/
def at' (a : U64) : U64 := if wide then a else a &&& 0xffffffff#64
def inside (m : Mem) (a : U64) (k n : Nat) : Bool := (at' a).toNat + k + n ≤ m.pages.toNat * 65536

def put (m : Mem) (a : U64) (n : Nat) {w : Nat} (v : BitVec w) : Mem :=
  { m with byte := fun p => if (p - a).toNat < n then v.extractLsb' (8 * (p - a).toNat) 8 else m.byte p }

def st8 (m : Mem) (a : U64) (v : U8) : Mem := put m a 1 v
def st16 (m : Mem) (a : U64) (v : U16) : Mem := put m a 2 v
def st32 (m : Mem) (a : U64) (v : U32) : Mem := put m a 4 v
def st64 (m : Mem) (a : U64) (v : U64) : Mem := put m a 8 v
def st128 (m : Mem) (a : U64) (v : V128) : Mem := put m a 16 v

-- LD2 to LD4 and ST2 to ST4: k vectors r, whose elements of es bytes take turns in memory. Only their low `bytes` take part.
def insides (m : Mem) (a : U64) (k es bytes : Nat) : Bool := (List.range (bytes / es * k)).all fun i => inside m (a + .ofNat 64 (i * es)) 0 es
def ldn (m : Mem) (a : U64) (k es bytes : Nat) (r : Nat → V128) : Nat → V128 := fun j =>
  if j < k then
    (List.range bytes).foldl (fun v b => v &&& ~~~(0xff#128 <<< (8 * b)) |||
      (m.byte (at' (a + .ofNat 64 ((b / es * k + j) * es)) + .ofNat 64 (b % es))).setWidth 128 <<< (8 * b)) (r j)
  else r j
def stn (m : Mem) (a : U64) (k es bytes : Nat) (r : Nat → V128) : Mem :=
  (List.range (bytes / es * k)).foldl (fun m i => put m (at' (a + .ofNat 64 (i * es))) es ((r (i % k)).extractLsb' (8 * es * (i / k)) (8 * es))) m

/-! The dispatch table: the address in a row, 0 in a free one -/
def guest_targets_address : U32 → U32 := unknown.row

/-! Integers -/

def b2i (w : Nat) (b : Bool) : BitVec w := if b then 1 else 0

def flags (n z c v : Bool) : U32 := b2i 32 n <<< 31 ||| b2i 32 z <<< 30 ||| b2i 32 c <<< 29 ||| b2i 32 v <<< 28

-- result and flags of a + b + ci, ci being 0 or 1
def addc {w : Nat} (a b : BitVec w) (ci : U32) : BitVec w × U32 :=
  let r := a + b + ci.setWidth w
  (r, flags r.msb (r == 0) (if ci == 0 then r.ult a else r.ule a) ((a ^^^ r) &&& (b ^^^ r)).msb)

def add64 (a b : U64) (ci : U32) : U64 × U32 := addc a b ci
def add32 (a b : U32) (ci : U32) : U32 × U32 :=
  let w : U64 := a.setWidth 64 + b.setWidth 64 + ci.setWidth 64
  let r := w.setWidth 32
  (r, flags r.msb (r == 0) (w.getLsbD 32) ((a ^^^ r) &&& (b ^^^ r)).msb)

def packed_flags (f tag : U32) (a b : U64) : U32 :=
  if tag == 0 then f
  else
    let sub := tag &&& 1
    let b := if sub != 0 then ~~~b else b
    if tag &&& 2 != 0 then (add64 a b sub).2 else (add32 (a.setWidth 32) (b.setWidth 32) sub).2

def nz64 (r : U64) : U32 := flags r.msb (r == 0) false false
def nz32 (r : U32) : U32 := flags r.msb (r == 0) false false

-- odd conditions are the opposite of the even one before them, but 15 is always, as 14 is
def flip (k : Nat) (r : Bool) : Bool := if k % 2 = 1 ∧ k ≠ 15 then !r else r

def cond (n z c v : Bool) (k : Nat) : Bool :=
  flip k (match k / 2 with
    | 0 => z | 1 => c | 2 => n | 3 => v | 4 => c && !z | 5 => n == v | 6 => !z && n == v | _ => true)

def cc (f : U32) (k : Nat) : Bool := cond (f.getLsbD 31) (f.getLsbD 30) (f.getLsbD 29) (f.getLsbD 28) k

def csub {w : Nat} (a b : BitVec w) (k : Nat) : Bool :=
  flip k (match k / 2 with
    | 0 => a == b | 1 => b.ule a | 2 => (a - b).msb | 3 => BitVec.ssubOverflow a b
    | 4 => b.ult a | 5 => b.sle a | 6 => b.slt a | _ => true)
def cadd {w : Nat} (a b : BitVec w) (k : Nat) : Bool :=
  cond (a + b).msb (a + b == 0) (BitVec.uaddOverflow a b) (BitVec.saddOverflow a b) k
def cand {w : Nat} (a b : BitVec w) (k : Nat) : Bool := cond (a &&& b).msb (a &&& b == 0) false false k

abbrev csub64 (a b : U64) := csub a b
abbrev csub32 (a b : U32) := csub a b
abbrev cadd64 (a b : U64) := cadd a b
abbrev cadd32 (a b : U32) := cadd a b
abbrev cand64 (a b : U64) := cand a b
abbrev cand32 (a b : U32) := cand a b

-- BitVec division by 0 is 0
def udiv64 (a b : U64) : U64 := a / b
def udiv32 (a b : U32) : U32 := a / b
def sdiv64 (a b : U64) : U64 := a.sdiv b
def sdiv32 (a b : U32) : U32 := a.sdiv b
def mulhu (a b : U64) : U64 := ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64
def mulhs (a b : U64) : U64 := ((a.signExtend 128 * b.signExtend 128) >>> 64).setWidth 64
def clz64 (x : U64) : U64 := x.clz
def clz32 (x : U32) : U32 := x.clz
def rev16 (x : U64) : U64 := (x >>> 8 &&& 0x00ff00ff00ff00ff) ||| (x &&& 0x00ff00ff00ff00ff) <<< 8
def crc32 (crc : U32) (v : U64) (bytes : Nat) (poly : U32) : U32 :=
  (List.range (bytes * 8)).foldl
    (fun c i => if (c.getLsbD 0) ^^ (v.getLsbD i) then c >>> 1 ^^^ poly else c >>> 1) crc
def bswap {w : Nat} (x : BitVec w) : BitVec w :=
  (List.range (w / 8)).foldl (fun r i => r ||| (x >>> (8 * i) &&& 0xff) <<< (w - 8 - 8 * i)) 0
def bitrev {w : Nat} (x : BitVec w) : BitVec w := x.reverse
def umin {w : Nat} (a b : BitVec w) : BitVec w := if a.ult b then a else b
def umax {w : Nat} (a b : BitVec w) : BitVec w := if a.ult b then b else a
def smin {w : Nat} (a b : BitVec w) : BitVec w := if a.slt b then a else b
def smax {w : Nat} (a b : BitVec w) : BitVec w := if a.slt b then b else a
def popcount {w : Nat} (x : BitVec w) : U32 := x.cpop.setWidth 32

/-! Floating point: exact arithmetic on integers, rounded once to nearest even -/

structure Fmt where
  man : Nat
  exp : Nat

namespace Fmt

def D : Fmt := ⟨52, 11⟩
def S : Fmt := ⟨23, 8⟩

variable (f : Fmt)
def inf : Nat := (2 ^ f.exp - 1) <<< f.man
def quiet : Nat := 1 <<< (f.man - 1)
def sign : Nat := 1 <<< (f.man + f.exp)
def low : Int := 2 - 2 ^ (f.exp - 1) - f.man  -- exponent of the last bit of a subnormal number
def mag (x : Nat) : Nat := x % f.sign
def neg (x : Nat) : Bool := x.testBit (f.man + f.exp)
def isNaN (x : Nat) : Bool := f.inf < f.mag x
def isInf (x : Nat) : Bool := f.mag x == f.inf
def snan (x : Nat) : Bool := f.isNaN x && !x.testBit (f.man - 1)

-- a finite value is ± sig * 2 ^ ex
def sig (x : Nat) : Nat := if f.mag x >>> f.man = 0 then f.mag x else f.mag x % 1 <<< f.man + 1 <<< f.man
def ex (x : Nat) : Int := (max 1 (f.mag x >>> f.man) : Nat) - 1 + f.low

def signed (s : Bool) (x : Nat) : Nat := if s then x + f.sign else x

-- the number nearest to ± m * 2 ^ e
def round (s : Bool) (m : Nat) (e : Int) : Nat :=
  if m = 0 then f.signed s 0
  else
    let q := max (e + m.log2 - f.man) f.low
    let r := if q ≤ e then m <<< (e - q).toNat
      else
        let d := (q - e).toNat
        let r := m >>> d
        let rest := m % 1 <<< d
        let half := 1 <<< (d - 1)
        if half < rest ∨ (half = rest ∧ r % 2 = 1) then r + 1 else r
    f.signed s (min f.inf ((q - f.low).toNat <<< f.man + r))

-- one bit set when n is not 0, below everything the rounding looks at
def sticky (m n : Nat) : Nat := 2 * m + if n = 0 then 0 else 1

-- (± a * 2 ^ e) + (± b * 2 ^ g); an exact zero is positive unless both are negative
def sum (s : Bool) (a : Nat) (e : Int) (t : Bool) (b : Nat) (g : Int) : Nat :=
  let l := min e g
  let x : Int := (a <<< (e - l).toNat : Nat)
  let y : Int := (b <<< (g - l).toNat : Nat)
  let r := (if s then -x else x) + (if t then -y else y)
  if r = 0 then f.signed (s && t) 0 else f.round (r < 0) r.natAbs l

def default : Nat := f.inf ||| f.quiet
-- which NaN rt.h makes of up to three operands
def nan (a b c : Nat) : Nat :=
  (if f.snan a then a else if f.snan b then b else if f.snan c then c
    else if f.isNaN a then a else if f.isNaN b then b else if f.isNaN c then c else f.inf) ||| f.quiet

-- none: the operation has no number as its result
def add? (a b : Nat) : Option Nat :=
  if f.isNaN a || f.isNaN b then none
  else if f.isInf a then (if f.isInf b && f.neg a != f.neg b then none else some a)
  else if f.isInf b then some b
  else some (f.sum (f.neg a) (f.sig a) (f.ex a) (f.neg b) (f.sig b) (f.ex b))
def negate (a : Nat) : Nat := a ^^^ f.sign
def sub? (a b : Nat) : Option Nat := if f.isNaN b then none else f.add? a (f.negate b)
def mul? (a b : Nat) : Option Nat :=
  let s := f.neg a != f.neg b
  if f.isNaN a || f.isNaN b then none
  else if f.isInf a || f.isInf b then (if f.mag a = 0 || f.mag b = 0 then none else some (f.signed s f.inf))
  else some (f.round s (f.sig a * f.sig b) (f.ex a + f.ex b))
def div? (a b : Nat) : Option Nat :=
  let s := f.neg a != f.neg b
  if f.isNaN a || f.isNaN b || (f.isInf a && f.isInf b) || (f.mag a = 0 && f.mag b = 0) then none
  else if f.isInf a || f.mag b = 0 then some (f.signed s f.inf)
  else if f.isInf b then some (f.signed s 0)
  else
    let k := 2 * f.man + 4
    let n := f.sig a <<< k
    some (f.round s (sticky (n / f.sig b) (n % f.sig b)) (f.ex a - f.ex b - k - 1))

def isqrt (n : Nat) : Nat :=
  (List.range (n.log2 / 2 + 1)).foldr (fun i r => let t := r + 1 <<< i; if t * t ≤ n then t else r) 0
def sqrt? (a : Nat) : Option Nat :=
  if f.isNaN a then none else if f.mag a = 0 then some a else if f.neg a then none else if f.isInf a then some a
  else
    let k := 2 * f.man + 4 + (f.ex a % 2).toNat
    let n := f.sig a <<< k
    let r := isqrt n
    some (f.round false (sticky r (n - r * r)) ((f.ex a - k) / 2 - 1))

-- a number as an integer that orders like it
def key (a : Nat) : Int := if f.neg a then -(f.mag a : Int) else f.mag a
def eq (a b : Nat) : Bool := !f.isNaN a && !f.isNaN b && f.key a == f.key b
def lt (a b : Nat) : Bool := !f.isNaN a && !f.isNaN b && decide (f.key a < f.key b)
def le (a b : Nat) : Bool := !f.isNaN a && !f.isNaN b && decide (f.key a ≤ f.key b)

def orNaN (r : Option Nat) (n : Nat) : Nat := match r with | some x => x | none => n
def add (a b : Nat) : Nat := orNaN (f.add? a b) (f.nan a b b)
def sub (a b : Nat) : Nat := orNaN (f.sub? a b) (f.nan a b b)
def mul (a b : Nat) : Nat := orNaN (f.mul? a b) (f.nan a b b)
def div (a b : Nat) : Nat := orNaN (f.div? a b) (f.nan a b b)
def sqrt (a : Nat) : Nat := orNaN (f.sqrt? a) (f.nan a a a)

-- a plain C operator: when it has no number, the engine picks the NaN
def engine : Nat → Nat → Nat → Nat := unknown.nan
def plain (op : Nat) (r : Option Nat) (a b : Nat) : Nat := orNaN r (engine op a b % (2 * f.sign) ||| f.default)

def max (a b : Nat) : Nat := if f.isNaN a || f.isNaN b then f.nan a b b else if f.key a = f.key b then a &&& b else if f.lt a b then b else a
def min (a b : Nat) : Nat := if f.isNaN a || f.isNaN b then f.nan a b b else if f.key a = f.key b then a ||| b else if f.lt a b then a else b
def nannm (a b : Nat) : Nat :=
  if f.snan a then a ||| f.quiet else if f.snan b then b ||| f.quiet else if f.isNaN a && !f.isNaN b then b else a
def maxnm (a b : Nat) : Nat := if f.lt b a then a else if f.lt a b then b else if f.eq a b then a &&& b else f.nannm a b
def minnm (a b : Nat) : Nat := if f.lt a b then a else if f.lt b a then b else if f.eq a b then a ||| b else f.nannm a b

def fma (a b c : Nat) : Nat :=
  let s := f.neg a != f.neg b
  let zero := (f.isInf a && f.mag b = 0) || (f.mag a = 0 && f.isInf b)
  if f.isNaN a || f.isNaN b || f.isNaN c || zero then
    (if zero && f.isNaN c && !f.snan c then f.default else f.nan c a b)
  else if f.isInf a || f.isInf b then
    (if f.isInf c && f.neg c != s then f.nan c a b else f.signed s f.inf)
  else if f.isInf c then c
  else f.sum s (f.sig a * f.sig b) (f.ex a + f.ex b) (f.neg c) (f.sig c) (f.ex c)

-- to an integral value: 0 toward zero, 1 down, 2 up, 3 to nearest even, 4 to nearest with halves away from zero.
-- A NaN keeps its payload and is made quiet, as the instructions of x86 and Arm do; Wasm leaves it open.
def integral (mode : Nat) (a : Nat) : Nat :=
  if f.isNaN a then a ||| f.quiet
  else if f.isInf a || 0 ≤ f.ex a then a
  else
    let d := (-f.ex a).toNat
    let r := f.sig a >>> d
    let rest := f.sig a % 1 <<< d
    let half := 1 <<< (d - 1)
    let up := match mode with
      | 0 => false | 1 => f.neg a && rest ≠ 0 | 2 => !f.neg a && rest ≠ 0
      | 3 => decide (half < rest ∨ (half = rest ∧ r % 2 = 1)) | _ => decide (half ≤ rest)
    f.round (f.neg a) (if up then r + 1 else r) 0

-- toward zero, clamped to [lo, hi]
def toInt (lo hi : Int) (a : Nat) : Int :=
  if f.isNaN a then 0
  else if f.isInf a then (if f.neg a then lo else hi)
  else
    let n : Int := (if 0 ≤ f.ex a then f.sig a <<< (f.ex a).toNat else f.sig a >>> (-f.ex a).toNat : Nat)
    Max.max lo (Min.min hi (if f.neg a then -n else n))
def ofInt (n : Int) : Nat := f.round (n < 0) n.natAbs 0

end Fmt

-- the NaN of a conversion as in `integral`
def widen (x : Nat) : Nat :=
  if Fmt.S.isNaN x then Fmt.D.signed (Fmt.S.neg x) ((Fmt.S.mag x % 2 ^ 23) <<< 29 ||| Fmt.D.default)
  else if Fmt.S.isInf x then Fmt.D.signed (Fmt.S.neg x) Fmt.D.inf
  else Fmt.D.round (Fmt.S.neg x) (Fmt.S.sig x) (Fmt.S.ex x)
def narrow (x : Nat) : Nat :=
  if Fmt.D.isNaN x then Fmt.S.signed (Fmt.D.neg x) ((Fmt.D.mag x % 2 ^ 52) >>> 29 ||| Fmt.S.default)
  else if Fmt.D.isInf x then Fmt.S.signed (Fmt.D.neg x) Fmt.S.inf
  else Fmt.S.round (Fmt.D.neg x) (Fmt.D.sig x) (Fmt.D.ex x)
def f64_f32 (x : U32) : U64 := .ofNat 64 (widen x.toNat)
def f32_f64 (x : U64) : U32 := .ofNat 32 (narrow x.toNat)

def lift1 {w : Nat} (g : Nat → Nat) (a : BitVec w) : BitVec w := .ofNat w (g a.toNat)
def lift2 {w : Nat} (g : Nat → Nat → Nat) (a b : BitVec w) : BitVec w := .ofNat w (g a.toNat b.toNat)

def fadd64 : U64 → U64 → U64 := lift2 Fmt.D.add
def fsub64 : U64 → U64 → U64 := lift2 Fmt.D.sub
def fmul64 : U64 → U64 → U64 := lift2 Fmt.D.mul
def fdiv64 : U64 → U64 → U64 := lift2 Fmt.D.div
def fsqrt64 : U64 → U64 := lift1 Fmt.D.sqrt
def fmax64 : U64 → U64 → U64 := lift2 Fmt.D.max
def fmin64 : U64 → U64 → U64 := lift2 Fmt.D.min
def fmaxnm64 : U64 → U64 → U64 := lift2 Fmt.D.maxnm
def fminnm64 : U64 → U64 → U64 := lift2 Fmt.D.minnm
def nannm64 : U64 → U64 → U64 := lift2 Fmt.D.nannm
def snan64 (x : U64) : Bool := Fmt.D.snan x.toNat
def rnda64 : U64 → U64 := lift1 (Fmt.D.integral 4)
def fma64 (a b c : U64) : U64 := .ofNat 64 (Fmt.D.fma a.toNat b.toNat c.toNat)
def fadd32 : U32 → U32 → U32 := lift2 Fmt.S.add
def fsub32 : U32 → U32 → U32 := lift2 Fmt.S.sub
def fmul32 : U32 → U32 → U32 := lift2 Fmt.S.mul
def fdiv32 : U32 → U32 → U32 := lift2 Fmt.S.div
def fsqrt32 : U32 → U32 := lift1 Fmt.S.sqrt
def fmax32 : U32 → U32 → U32 := lift2 Fmt.S.max
def fmin32 : U32 → U32 → U32 := lift2 Fmt.S.min
def fmaxnm32 : U32 → U32 → U32 := lift2 Fmt.S.maxnm
def fminnm32 : U32 → U32 → U32 := lift2 Fmt.S.minnm
def nannm32 : U32 → U32 → U32 := lift2 Fmt.S.nannm
def snan32 (x : U32) : Bool := Fmt.S.snan x.toNat
def rnda32 : U32 → U32 := lift1 (Fmt.S.integral 4)
def fma32 (a b c : U32) : U32 := .ofNat 32 (Fmt.S.fma a.toNat b.toNat c.toNat)

-- the C operators + - * / on f64 and f32
def plus64 : U64 → U64 → U64 := lift2 fun a b => Fmt.D.plain 0 (Fmt.D.add? a b) a b
def minus64 : U64 → U64 → U64 := lift2 fun a b => Fmt.D.plain 1 (Fmt.D.sub? a b) a b
def times64 : U64 → U64 → U64 := lift2 fun a b => Fmt.D.plain 2 (Fmt.D.mul? a b) a b
def over64 : U64 → U64 → U64 := lift2 fun a b => Fmt.D.plain 3 (Fmt.D.div? a b) a b
def plus32 : U32 → U32 → U32 := lift2 fun a b => Fmt.S.plain 0 (Fmt.S.add? a b) a b
def minus32 : U32 → U32 → U32 := lift2 fun a b => Fmt.S.plain 1 (Fmt.S.sub? a b) a b
def times32 : U32 → U32 → U32 := lift2 fun a b => Fmt.S.plain 2 (Fmt.S.mul? a b) a b
def over32 : U32 → U32 → U32 := lift2 fun a b => Fmt.S.plain 3 (Fmt.S.div? a b) a b
def root64 : U64 → U64 := lift1 fun a => Fmt.D.plain 4 (Fmt.D.sqrt? a) a a
def root32 : U32 → U32 := lift1 fun a => Fmt.S.plain 4 (Fmt.S.sqrt? a) a a
def fneg64 : U64 → U64 := lift1 Fmt.D.negate
def fneg32 : U32 → U32 := lift1 Fmt.S.negate
def fabs64 : U64 → U64 := lift1 Fmt.D.mag
def fabs32 : U32 → U32 := lift1 Fmt.S.mag
def ftrunc64 : U64 → U64 := lift1 (Fmt.D.integral 0)
def ffloor64 : U64 → U64 := lift1 (Fmt.D.integral 1)
def fceil64 : U64 → U64 := lift1 (Fmt.D.integral 2)
def frint64 : U64 → U64 := lift1 (Fmt.D.integral 3)
def ftrunc32 : U32 → U32 := lift1 (Fmt.S.integral 0)
def ffloor32 : U32 → U32 := lift1 (Fmt.S.integral 1)
def fceil32 : U32 → U32 := lift1 (Fmt.S.integral 2)
def frint32 : U32 → U32 := lift1 (Fmt.S.integral 3)

def feq64 (a b : U64) : Bool := Fmt.D.eq a.toNat b.toNat
def flt64 (a b : U64) : Bool := Fmt.D.lt a.toNat b.toNat
def fle64 (a b : U64) : Bool := Fmt.D.le a.toNat b.toNat
def feq32 (a b : U32) : Bool := Fmt.S.eq a.toNat b.toNat
def flt32 (a b : U32) : Bool := Fmt.S.lt a.toNat b.toNat
def fle32 (a b : U32) : Bool := Fmt.S.le a.toNat b.toNat

def cfcmp (f : Fmt) (a b k : Nat) : Bool :=
  flip k (match k / 2 with
    | 0 => f.eq a b | 1 => !f.lt a b | 2 => f.lt a b | 3 => f.isNaN a || f.isNaN b
    | 4 => !f.le a b | 5 => f.le b a | 6 => f.lt b a | _ => true)
def cfcmp64 (a b : U64) (k : Nat) : Bool := cfcmp Fmt.D a.toNat b.toNat k
def cfcmp32 (a b : U32) (k : Nat) : Bool := cfcmp Fmt.S a.toNat b.toNat k
def fcmp64 (a b : U64) : U32 := if feq64 a b then 0x60000000 else if flt64 a b then 0x80000000 else if flt64 b a then 0x20000000 else 0x30000000
def fcmp32 (a b : U32) : U32 := if feq32 a b then 0x60000000 else if flt32 a b then 0x80000000 else if flt32 b a then 0x20000000 else 0x30000000

def trunc_s_i32_f64 (x : U64) : U32 := .ofInt 32 (Fmt.D.toInt (-2 ^ 31) (2 ^ 31 - 1) x.toNat)
def trunc_u_i32_f64 (x : U64) : U32 := .ofInt 32 (Fmt.D.toInt 0 (2 ^ 32 - 1) x.toNat)
def trunc_s_i64_f64 (x : U64) : U64 := .ofInt 64 (Fmt.D.toInt (-2 ^ 63) (2 ^ 63 - 1) x.toNat)
def trunc_u_i64_f64 (x : U64) : U64 := .ofInt 64 (Fmt.D.toInt 0 (2 ^ 64 - 1) x.toNat)
def trunc_s_i32_f32 (x : U32) : U32 := .ofInt 32 (Fmt.S.toInt (-2 ^ 31) (2 ^ 31 - 1) x.toNat)
def trunc_u_i32_f32 (x : U32) : U32 := .ofInt 32 (Fmt.S.toInt 0 (2 ^ 32 - 1) x.toNat)
def trunc_s_i64_f32 (x : U32) : U64 := .ofInt 64 (Fmt.S.toInt (-2 ^ 63) (2 ^ 63 - 1) x.toNat)
def trunc_u_i64_f32 (x : U32) : U64 := .ofInt 64 (Fmt.S.toInt 0 (2 ^ 64 - 1) x.toNat)
def f64_s {w : Nat} (x : BitVec w) : U64 := .ofNat 64 (Fmt.D.ofInt x.toInt)
def f64_u {w : Nat} (x : BitVec w) : U64 := .ofNat 64 (Fmt.D.ofInt x.toNat)
def f32_s {w : Nat} (x : BitVec w) : U32 := .ofNat 32 (Fmt.S.ofInt x.toInt)
def f32_u {w : Nat} (x : BitVec w) : U32 := .ofNat 32 (Fmt.S.ofInt x.toNat)

/-! Vectors: lane 0 is the low end -/

def lane (w : Nat) {t : Nat} (v : BitVec t) (i : Nat) : BitVec w := v.extractLsb' (w * i) w
def setLane {w t : Nat} (v : BitVec t) (i : Nat) (x : BitVec w) : BitVec t :=
  (v &&& ~~~((BitVec.allOnes w).setWidth t <<< (w * i))) ||| x.setWidth t <<< (w * i)
def lanes (w t : Nat) (g : Nat → BitVec w) : BitVec t :=
  (List.range (t / w)).foldl (fun r i => r ||| (g i).setWidth t <<< (w * i)) 0
def of64 (a b : U64) : V128 := b ++ a
def of32 (a b c d : U32) : V128 := d ++ c ++ b ++ a
def ofList (w t : Nat) (l : List (BitVec w)) : BitVec t := lanes w t fun i => l.getD i 0
def splat {w : Nat} (t : Nat) (x : BitVec w) : BitVec t := lanes w t fun _ => x
def map1 (w : Nat) {t : Nat} (g : BitVec w → BitVec w) (a : BitVec t) : BitVec t := lanes w t fun i => g (lane w a i)
def map2 (w : Nat) {t : Nat} (g : BitVec w → BitVec w → BitVec w) (a b : BitVec t) : BitVec t :=
  lanes w t fun i => g (lane w a i) (lane w b i)
-- a true lane is all ones
def test2 (w : Nat) {t : Nat} (g : BitVec w → BitVec w → Bool) (a b : BitVec t) : BitVec t :=
  map2 w (fun x y => if g x y then BitVec.allOnes w else 0) a b
def convert (w z t : Nat) {s : Nat} (g : BitVec w → BitVec z) (a : BitVec s) : BitVec t := lanes z t fun i => g (lane w a i)
-- lanes picked from a, then b; a lane of the C that may hold anything is an error in the reader
def shuffle (w t : Nat) {s : Nat} (a b : BitVec s) (l : List Nat) : BitVec t :=
  ofList w t (l.map fun i => if i < s / w then lane w a i else lane w b (i - s / w))

-- each lane of a shifted left by the signed low byte of its lane in b, right when that is negative
def vshl (w : Nat) (signed : Bool) (a b : V128) : V128 :=
  map2 w (fun x y =>
    let s := (y.setWidth 8).toInt
    if 0 ≤ s then x <<< s.toNat else if signed then x.sshiftRight (-s).toNat else x >>> (-s).toNat) a b
def map3 (w : Nat) (g : BitVec w → BitVec w → BitVec w → BitVec w) (a b c : V128) : V128 :=
  lanes w 128 fun i => g (lane w a i) (lane w b i) (lane w c i)
-- a signed number clamped to z bits; the lanes of a, then those of b
def sat_s {w : Nat} (z : Nat) (x : BitVec w) : BitVec z := .ofInt z (max (-2 ^ (z - 1)) (min (2 ^ (z - 1) - 1) x.toInt))
def narrow_s (w z : Nat) (a b : V128) : V128 :=
  lanes z 128 fun i => sat_s z (if i < 128 / w then lane w a i else lane w b (i - 128 / w))
-- sums of two signed products of neighbours
def dot_s (w z : Nat) (a b : V128) : V128 :=
  let p := fun i => (lane w a i).signExtend z * (lane w b i).signExtend z
  lanes z 128 fun i => p (2 * i) + p (2 * i + 1)
def tbl (t : List V128) (n : Nat) (idx dflt : V128) : V128 :=
  lanes 8 128 fun i => let k := (lane 8 idx i).toNat; if k < n then lane 8 (t.getD (k / 16) 0) (k % 16) else lane 8 dflt i

/-! Ctx, calls, and the way through a function -/

structure Ctx where
  (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U64)
  (x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : U64)
  (sp nzcv tpidr : U64)
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : V128)
  (v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : V128)
  (fpcr fpsr : U32)
  self : U64  -- where the Ctx lies, for code that compares it with guest addresses

/- f_X(c) and guest_call(c, a) both call the guest address of the function: what the dispatch table says is taken as given.
`leaf` is the entry of a function with its general and its vector arguments and its result in C. -/
inductive Callee where
  | guest (a : U64)
  | leaf (a : U64) (x : List U64) (v : List V128)
  | host (name : String) (x : List U64 := [])

structure St (R : Type) where
  c : Ctx
  m : Mem
  r : R

-- What a block does. `pad` is where an exception of the call goes, `k` what follows its return.
inductive Step (L R : Type) where
  | goto (l : L) (s : St R)
  | exit (l : L) (s : St R)
  | ret (c : Ctx) (m : Mem) (v : V128)
  | tail (f : Callee) (c : Ctx) (m : Mem)
  | call (f : Callee) (c : Ctx) (m : Mem) (pad : Ctx → Mem → Step L R) (k : Ctx → Mem → V128 → Step L R)
  | throw (c : Ctx) (m : Mem)
  | trap
  | more  -- a function of the text is not done after the rounds it was given

-- C gives this no meaning: anything may follow, so a theorem has to exclude it
def undefined {L R : Type} (c : Ctx) (m : Mem) : Step L R := .tail (.host "undefined") c m
-- the way on from several places
def pick {α β : Type} (way : α → β) (on : α) : β := way on
-- an array with another element
def upd {α : Type} (a : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else a j
-- the blocks of a function of the text, each a round
def rounds {L R L' R' : Type} (step : (L → St R → Step L' R') → L → St R → Step L' R') : Nat → L → St R → Step L' R'
  | 0, _, _ => .more
  | n + 1, l, s => step (rounds step n) l s

inductive Answer (σ : Type) where
  | ret (w : σ) (c : Ctx) (m : Mem) (v : V128)
  | throw (w : σ) (c : Ctx) (m : Mem)
  | trap
deriving Inhabited

/- Everything outside the function: any answer to a call, from the call, registers, memory and a state σ of its own.
σ makes the number and order of calls count. -/
abbrev World (σ : Type) := σ → Callee → Ctx → Mem → Answer σ

inductive Final (σ L R : Type) where
  | ret (w : σ) (c : Ctx) (m : Mem) (v : V128)
  | throw (w : σ) (c : Ctx) (m : Mem)
  | exit (w : σ) (l : L) (s : St R)
  | trap
  | more

def Answer.final {σ L R : Type} : Answer σ → Final σ L R
  | .ret w c m v => .ret w c m v
  | .throw w c m => .throw w c m
  | .trap => .trap

-- a block with its calls answered: the next label, or the end
def Step.eval {σ L R : Type} (call : World σ) : Step L R → σ → σ × L × St R ⊕ Final σ L R
  | .goto l s, w => .inl (w, l, s)
  | .exit l s, w => .inr (.exit w l s)
  | .ret c m v, w => .inr (.ret w c m v)
  | .tail f c m, w => .inr (call w f c m).final
  | .throw c m, w => .inr (.throw w c m)
  | .trap, _ => .inr .trap
  | .more, _ => .inr .more
  | .call f c m pad k, w => match call w f c m with
    | .ret w c m v => (k c m v).eval call w
    | .throw w c m => (pad c m).eval call w
    | .trap => .inr .trap

-- at most n blocks
def run {σ L R : Type} (call : World σ) (step : L → St R → Step L R) : Nat → Step L R → σ → Option (Final σ L R)
  | 0, _, _ => none
  | n + 1, t, w => match t.eval call w with
    | .inr f => some f
    | .inl (w, l, s) => run call step n (step l s) w

def Runs {σ L R : Type} (call : World σ) (step : L → St R → Step L R) (t : Step L R) (w : σ) (f : Final σ L R) : Prop :=
  ∃ n, run call step n t w = some f

-- the call of a function is its definition
def Is {σ L R : Type} (call : World σ) (a : U64) (step : L → St R → Step L R) (entry : Ctx → Mem → Step L R) : Prop :=
  ∀ w c m f, Runs call step (entry c m) w f → (Step.tail (L := L) (R := R) (.guest a) c m).eval call w = .inr f

/- Two versions of a function do the same: for all registers, all memory and all that its callees do, one ends exactly when the
other does, in the same way (return, exception, trap), with the same Ctx, memory and calls. -/
def Twins {σ L R : Type} (call : World σ) (old new : L → St R → Step L R) (a b : Ctx → Mem → Step L R) : Prop :=
  ∀ (w : σ) (c : Ctx) (m : Mem) (f : Final σ L R), Runs call old (a c m) w f ↔ Runs call new (b c m) w f

end Rt
