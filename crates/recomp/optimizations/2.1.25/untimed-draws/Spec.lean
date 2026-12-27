prelude
import Access
import Clock
import Draw
import Frame
import Overlay
open Rt

/- While show-time-usage and show-gpu-time-usage stand at "never", only the closing reads are skipped, and the sum of the draws' times
in the frame gets a mark. An address is what MEM(T, x, k) makes of it, at' x + k, and an access outside the memory is a trap. -/
noncomputable section
namespace Spec

def draw : U64 := 0x453ead0#64  -- drawIndexed
def now : U64 := 0x23fba20#64   -- std::chrono::system_clock::now
def global : U64 := 0x4f0ac00#64
def settings (m : Mem) : U64 := ld64 m (at' (ld64 m (at' global)) + 0x208)
def statistics (m : Mem) : U64 := ld64 m (at' (ld64 m (at' global)) + 0x1d8)
-- none until the settings are loaded, and then an option counts as on
def never (m : Mem) : Bool :=
  settings m != 0#64 && (ld8 m (at' (settings m) + 0x6d8)).setWidth 32 == 3#32 && (ld8 m (at' (settings m) + 0x818)).setWidth 32 == 3#32
-- all of it lies in the memory. The old drawIndexed adds to the statistics on every way out, so these and the global object exist.
def there (m : Mem) : Bool :=
  inside m global 0 8 && inside m (ld64 m (at' global)) 520 8 && (settings m == 0#64 || inside m (settings m) 2072 1) && inside m (statistics m) 152 8

-- k bytes at b are none of the n bytes at a
def Apart (b : U64) (k : Nat) (a : U64) (n : Nat) : Prop := n ≤ (b - a).toNat ∧ (b - a).toNat + k ≤ 2 ^ 64
-- memories that agree outside n bytes at a
def Same (a : U64) (n : Nat) (m m' : Mem) : Prop := m.pages = m'.pages ∧ ∀ p : U64, n ≤ (p - a).toNat → m.byte p = m'.byte p

def closing (lr : U64) : Bool := (lr - draw == 0xf4#64) || (lr - draw == 0x138#64)

/-! Only the two closing reads may change. -/
def others : Prop := ∀ {σ : Type} (call : World σ) (w : σ) (c : Ctx) (m : Mem), closing c.x30 = false → ∀ f,
  (Runs call Clock.Old.step (Clock.Old.entry c m) w f ↔ Runs call Clock.New.step (Clock.New.entry c m) w f)

/-! drawIndexed keeps its text. What its calls do is one world with the old clock and one with the new. A call of the clock is its emitted
code; a call that comes to no draw itself, `plain`, is answered alike. The state of a world is the history of the other calls: reading the
clock is none of them, and the time it answers is the time at that point. -/
structure Worlds {σ : Type} (plain : σ → Callee → Ctx → Mem → Bool) (old new : World σ) : Prop where
  slow : Is old now Clock.Old.step Clock.Old.entry
  fast : Is new now Clock.New.step Clock.New.entry
  time : ∀ w c m, plain w (.host "imp_clock_gettime") c m = true
  rest : ∀ w f c m, plain w f c m = true → f ≠ .guest now → new w f c m = old w f c m

-- the memory in which the clock looks at the settings: it has stored its frame
def seen (c : Ctx) (m : Mem) : Mem := st128 m (at' (c.sp - 0x20#64)) (of64 c.x29 c.x30)
/- A world that ends with a trap at a call of the clock that finds both settings at "never", or outside the memory, and at any other
call that comes to a draw -/
def timing {σ : Type} (plain : σ → Callee → Ctx → Mem → Bool) (call : World σ) : World σ := fun w f c m =>
  match f with
  | .guest a => if (if a == now then there (seen c m) && !never (seen c m) else plain w (.guest a) c m) then call w (.guest a) c m else .trap
  | f => if plain w f c m then call w f c m else .trap

/- An option on, or no settings yet: a draw whose calls of the clock all find that does the same with both, from every state: the same end,
registers, memory and calls. -/
def shown : Prop := ∀ {σ : Type} (plain : σ → Callee → Ctx → Mem → Bool) (old new : World σ), Worlds plain old new →
  ∀ (w : σ) (c : Ctx) (m : Mem) (f : Final σ Draw.L Draw.R), f ≠ .trap →
  Runs (timing plain old) Draw.Old.step (Draw.Old.entry c m) w f ∨ Runs (timing plain new) Draw.New.step (Draw.New.entry c m) w f →
    Runs old Draw.Old.step (Draw.Old.entry c m) w f ∧ Runs new Draw.New.step (Draw.New.entry c m) w f

-- what the runtime's clock and the addition leave of Ctx as it was
structure Kept (c c' : Ctx) : Prop where
  x19 : c'.x19 = c.x19
  x20 : c'.x20 = c.x20
  x21 : c'.x21 = c.x21
  x22 : c'.x22 = c.x22
  x23 : c'.x23 = c.x23
  x24 : c'.x24 = c.x24
  x25 : c'.x25 = c.x25
  x26 : c'.x26 = c.x26
  x27 : c'.x27 = c.x27
  x28 : c'.x28 = c.x28
  x29 : c'.x29 = c.x29
  sp : c'.sp = c.sp
  v8 : lane 64 c'.v8 0 = lane 64 c.v8 0
  v9 : lane 64 c'.v9 0 = lane 64 c.v9 0
  v10 : lane 64 c'.v10 0 = lane 64 c.v10 0
  v11 : lane 64 c'.v11 0 = lane 64 c.v11 0
  v12 : lane 64 c'.v12 0 = lane 64 c.v12 0
  v13 : lane 64 c'.v13 0 = lane 64 c.v13 0
  v14 : lane 64 c'.v14 0 = lane 64 c.v14 0
  v15 : lane 64 c'.v15 0 = lane 64 c.v15 0

/- Two memories that differ at most in the marked field, 8 bytes at F, and below the stack pointer, whose address is B: 64 KiB that no
function reads before it has written them. -/
def Near (B F : U64) (m m' : Mem) : Prop :=
  m.pages = m'.pages ∧ ∀ p : U64, 65536 ≤ (p - (B - 65536#64)).toNat → 8 ≤ (p - F).toNat → m.byte p = m'.byte p
-- n bytes at a are none of those
def Clear (B F a : U64) (n : Nat) : Prop := Apart a n (B - 65536#64) 65536 ∧ Apart a n F 8

-- the slots in Ctx, but for arguments, that a function finds and leaves alike in both runs
structure Side (c c' : Ctx) : Prop where
  x19 : c.x19 = c'.x19
  x20 : c.x20 = c'.x20
  x21 : c.x21 = c'.x21
  x22 : c.x22 = c'.x22
  x23 : c.x23 = c'.x23
  x24 : c.x24 = c'.x24
  x25 : c.x25 = c'.x25
  x26 : c.x26 = c'.x26
  x27 : c.x27 = c'.x27
  x28 : c.x28 = c'.x28
  x29 : c.x29 = c'.x29
  sp : c.sp = c'.sp
  v8 : lane 64 c.v8 0 = lane 64 c'.v8 0
  v9 : lane 64 c.v9 0 = lane 64 c'.v9 0
  v10 : lane 64 c.v10 0 = lane 64 c'.v10 0
  v11 : lane 64 c.v11 0 = lane 64 c'.v11 0
  v12 : lane 64 c.v12 0 = lane 64 c'.v12 0
  v13 : lane 64 c.v13 0 = lane 64 c'.v13 0
  v14 : lane 64 c.v14 0 = lane 64 c'.v14 0
  v15 : lane 64 c.v15 0 = lane 64 c'.v15 0
-- what an exception hands to the frame it lands in
structure Thrown (c c' : Ctx) : Prop where
  x0 : c.x0 = c'.x0
  x1 : c.x1 = c'.x1
  x30 : c.x30 = c'.x30
-- the first n arguments
def Args (n : Nat) (c c' : Ctx) : Prop := (0 < n → c.x0 = c'.x0) ∧ (1 < n → c.x1 = c'.x1) ∧ (2 < n → c.x2 = c'.x2) ∧ (3 < n → c.x3 = c'.x3)

/- The calls of a draw but those of the clock: the state of the world, the function, the number of argument registers it reads, the
registers. `gl` is the graphics interface, `binds`, `verts`, `buf`, `count` and `start` are the bindings, the vertex and the index buffer,
and the number and first of the indices, `S` is the vertex array object of the interface. `Bound` are the states with an index buffer
bound, `Flies` are the exception objects under way. -/
inductive Asks {σ : Type} (Bound : σ → Prop) (Flies : U64 → Prop) (gl binds verts buf count start S : U64) : σ → U64 → Nat → Ctx → Mem → Prop
  -- GraphicsInterface::bindBindings, VertexArrayObjectOpenGL::bindVertexBuffer
  | bind {w c m} : c.x0 = gl → c.x1 = binds → c.x30 = 0x453eb14#64 → Asks Bound Flies gl binds verts buf count start S w 0x453ab60 2 c m
  | attach {w c m} : c.x0 = S + 0x28#64 → c.x1 = verts → c.x30 = 0x453eb24#64 → Asks Bound Flies gl binds verts buf count start S w 0x453f598 2 c m
  -- the pointers to glBindBuffer and glDrawElements
  | buffer {w c m} : c.x0 = 0x8893#64 → c.x1 = (ld32 m (at' buf + 0x38)).setWidth 64 → c.x30 = 0x453eb6c#64 →
      Asks Bound Flies gl binds verts buf count start S w (ld64 m (at' 0x512f000#64 + 0x868)) 2 c m
  | elements {w c m} : Bound w → c.x0 = (ld32 m (at' S + 0x6c)).setWidth 64 → c.x1 = (count.setWidth 32).setWidth 64 → c.x2 = 0x1405#64 →
      c.x3 = ((start.setWidth 32).setWidth 64 &&& 0xffffffff#64) <<< 2 → c.x30 = 0x453ebb4#64 →
      Asks Bound Flies gl binds verts buf count start S w (ld64 m (at' 0x512f000#64 + 0x7b8)) 4 c m
  | resume {w c m} : Flies c.x0 → c.x30 = 0x453ec28#64 → Asks Bound Flies gl binds verts buf count start S w 0x24b7fd0 1 c m

-- two answers alike: the same way out, and the memories stay near
inductive Alike {σ : Type} (Good : σ → Mem → Prop) (Flies : U64 → Prop) (sp F : U64) : Answer σ → Answer σ → Prop
  | ret {w c1 c1' m1 m1' v v'} : Side c1 c1' → c1.sp = sp → Near (at' sp) F m1 m1' → Good w m1 → Good w m1' →
      Alike Good Flies sp F (.ret w c1 m1 v) (.ret w c1' m1' v')
  | throw {w c1 c1' m1 m1'} : Side c1 c1' → Thrown c1 c1' → Flies c1.x0 → Near (at' sp) F m1 m1' → Good w m1 → Good w m1' →
      Alike Good Flies sp F (.throw w c1 m1) (.throw w c1' m1')
  | trap : Alike Good Flies sp F .trap .trap

/- What the proof takes from the game while both settings stand at "never". `E` is the interface of the index buffer, `G` are the
statistics, `sp` is the stack pointer inside the draw. `Good` are the states of the world and memories a draw comes through once it has
stored its frame. -/
structure Game {σ : Type} (call : World σ) (plain : σ → Callee → Ctx → Mem → Bool) (Good : σ → Mem → Prop) (Bound : σ → Prop)
    (Flies : U64 → Prop) (gl binds verts buf count start S E G sp : U64) : Prop where
  -- the runtime's clock_gettime of clock 0 returns and writes the 16 bytes at its pointer, if they lie in the memory
  time : ∀ w c m, c.x0 = 0#64 → inside m c.x1 0 16 = true →
    ∃ c' m' v, call w (.host "imp_clock_gettime") c m = .ret w c' m' v ∧ Kept c c' ∧ Same (at' c.x1) 16 m m'
  -- the atomic addition changes the field alone
  add : ∀ w c m d, Good w m → ∃ c' m' v, call w (.leaf 0x24b1130 [d, G + 0x98] []) c m = .ret w c' m' v ∧ Kept c c' ∧ Same (at' G + 0x98) 8 m m'
  adds : ∀ w c m d, plain w (.leaf 0x24b1130 [d, G + 0x98] []) c m = true
  -- in these calls a function reads neither the field nor what is below the stack pointer nor registers that are none of its arguments
  blind : ∀ w a n c c' m m', Asks Bound Flies gl binds verts buf count start S w a n c m →
    Asks Bound Flies gl binds verts buf count start S w a n c' m' → Args n c c' → Side c c' → c.sp = sp → c.x30 = c'.x30 →
    Near (at' sp) (at' G + 0x98) m m' → Good w m → Good w m' →
    Alike Good Flies sp (at' G + 0x98) (call w (.guest a) c m) (call w (.guest a) c' m')
  -- none of them is the clock or comes to a draw, and _Unwind_Resume does not return
  asks : ∀ w a n c m, Good w m →
    Asks Bound Flies gl binds verts buf count start S w a n c m → a ≠ now ∧ plain w (.guest a) c m = true
  noreturn : ∀ w c m w' c' m' v, Good w m → Flies c.x0 → c.x30 = 0x453ec28#64 → call w (.guest 0x24b7fd0) c m ≠ .ret w' c' m' v
  -- in all these memories the settings stand at "never", and the objects of the draw are the same
  never : ∀ w m, Good w m → there m = true ∧ never m = true ∧ statistics m = G
  state : ∀ w m, Good w m → ld64 m (at' gl + 0x498) = S
  owner : ∀ w m, Good w m → ld64 m (at' buf + 0x28) = E
  -- the index buffer is one, so the draw binds it as that, unless the vertex array object has it on record
  kind : ∀ w m, Good w m → ld32 m (at' buf + 0xc) = 1#32
  held : ∀ w m, Good w m → ld64 m (at' S + 0x38) = ld64 m (at' buf + 0x30) → Bound w
  fixes : ∀ w c m w' c' m' v, Good w m → c.x0 = 0x8893#64 → c.x1 = (ld32 m (at' buf + 0x38)).setWidth 64 →
    call w (.guest (ld64 m (at' 0x512f000#64 + 0x868))) c m = .ret w' c' m' v → Bound w'
  -- they stay such memories through what a draw stores: the field, what is below its stack pointer, the bound buffer, the count of draws
  near : ∀ w m m', Good w m → Near (at' sp) (at' G + 0x98) m m' → Good w m'
  bound : ∀ w m, Good w m → Bound w → Good w (st64 m (at' S + 0x38) (ld64 m (at' buf + 0x30)))
  unbound : ∀ w m, Good w m → ld64 m (at' E + 0x498) ≠ 0#64 → Good w (st64 m (at' (ld64 m (at' E + 0x498)) + 0x38) 0#64)
  counted : ∀ w m, Good w m → Good w (st64 m (at' gl + 0x308) (ld64 m (at' gl + 0x308) + 1#64))
  -- the stack has 64 KiB below the draw, and lies in the memory
  room : 65536 ≤ (at' sp).toNat
  stack : ∀ w m, Good w m → (at' sp).toNat ≤ m.pages.toNat * 65536
  -- what the draw reads is neither the field nor dead stack
  clear : Clear (at' sp) (at' G + 0x98) (at' gl + 0x498) 8 ∧ Clear (at' sp) (at' G + 0x98) (at' gl + 0x308) 8 ∧
    Clear (at' sp) (at' G + 0x98) (at' S + 0x38) 8 ∧ Clear (at' sp) (at' G + 0x98) (at' S + 0x6c) 4 ∧
    Clear (at' sp) (at' G + 0x98) (at' buf + 0xc) 4 ∧ Clear (at' sp) (at' G + 0x98) (at' buf + 0x28) 8 ∧
    Clear (at' sp) (at' G + 0x98) (at' buf + 0x30) 8 ∧ Clear (at' sp) (at' G + 0x98) (at' buf + 0x38) 4 ∧
    Clear (at' sp) (at' G + 0x98) (at' E + 0x498) 8 ∧ Clear (at' sp) (at' G + 0x98) (at' 0x512f000#64 + 0x868) 8 ∧
    Clear (at' sp) (at' G + 0x98) (at' 0x512f000#64 + 0x7b8) 8
  -- the field is neither dead stack nor in the draw's own frame
  field : Apart (at' sp - 65536#64) 65536 (at' G + 0x98) 8
  frame : Apart (at' sp) 80 (at' G + 0x98) 8

-- the memory once drawIndexed has stored its frame
def pushed (c : Ctx) (m : Mem) : Mem :=
  st128 m (at' (c.sp - 0x50#64)) (of64 c.x29 c.x30)
/- How the ends of a draw differ: not in the way out, the calls and their order, the registers a function hands back, or the memory,
but for the field and what is below the stack pointer. -/
def Ends {σ : Type} (sp F : U64) : Final σ Draw.L Draw.R → Final σ Draw.L Draw.R → Prop
  | .ret w c m v, .ret w' c' m' v' => w = w' ∧ v = v' ∧ Side c c' ∧ c.x30 = c'.x30 ∧ Near (at' sp) F m m'
  | .throw w c m, .throw w' c' m' => w = w' ∧ Side c c' ∧ Thrown c c' ∧ Near (at' sp) F m m'
  | .trap, .trap => True
  | _, _ => False
/- Both settings at "never": each of the two runs ends if the other does, with ends alike but for the field. The new closing clock makes no call
and marks the field. -/
def hidden : Prop := ∀ {σ : Type} (plain : σ → Callee → Ctx → Mem → Bool) (old new : World σ), Worlds plain old new → ∀ (Good : σ → Mem → Prop) (Bound : σ → Prop)
    (Flies : U64 → Prop) (S E G : U64) (w : σ) (c : Ctx) (m : Mem), Game old plain Good Bound Flies c.x0 c.x1 c.x2 c.x3 c.x4 c.x5 S E G (c.sp - 0x50#64) → Good w (pushed c m) →
  (∀ f, Runs old Draw.Old.step (Draw.Old.entry c m) w f → ∃ f', Runs new Draw.New.step (Draw.New.entry c m) w f' ∧ Ends (c.sp - 0x50#64) (at' G + 0x98) f f') ∧
  (∀ f', Runs new Draw.New.step (Draw.New.entry c m) w f' → ∃ f, Runs old Draw.Old.step (Draw.Old.entry c m) w f ∧ Ends (c.sp - 0x50#64) (at' G + 0x98) f f')
/- The skipped closing clock signals (0,1,0), impossible on a normal return, stores its own frame and
the mark, and nothing else. -/
def skips : Prop := ∀ {σ : Type} (call : World σ) (w : σ) (c : Ctx) (m : Mem), closing c.x30 = true →
  inside m (c.sp - 0x20#64) 0 16 = true → there (seen c m) = true → never (seen c m) = true →
  Apart (at' (c.sp - 0x20#64)) 16 (at' (statistics (seen c m)) + 0x98) 8 →
  Runs call Clock.New.step (Clock.New.entry c m) w (.ret w
    { c with x0 := 0, x1 := 1, x2 := 0 }
    (st64 (seen c m) (at' (statistics (seen c m)) + 0x98) 0xa000000000000000#64) 0)

/-! TimeStatisticsBuffer<FrameTimeStatistics::Item>::nextFrame, x19 being the statistics: a ring of 200 bytes a frame, its place, size,
first entry and count at 0, 8, 12 and 16, and the frame that ends at 24. The draws' time is 128 into a frame: at 152, and at 952 the
smallest of this window. -/
-- no sum of times comes near a mark
def marked (t : U64) : Bool := t >>> 62 == 2#64
def count (m : Mem) (x : U64) : U32 := ld32 m (at' x + 0x10)
def newest (m : Mem) (x : U64) : U64 :=
  let size := ld32 m (at' x + 0x8)
  let i := ld32 m (at' x + 0xc) + count m x - 1#32
  ld64 m (at' x) + ((if i.ult size then i else i - size).setWidth 64) * 0xc8#64
def timed (m : Mem) (x : U64) : Bool := !marked (ld64 m (at' (newest m x) + 0x80))

/- The old function, but for what it finds when it has compared the frame with the extremes and is about to append it (.L304): after a
marked frame the smallest time is 0, which stands for none yet; with a timed frame behind a marked one the ring is empty. -/
def frame : Frame.L → St Frame.R → Step Frame.L Frame.R
  | .L304, s =>
    let x := s.r.x19
    if !inside s.m x 152 8 then .trap
    else if marked (ld64 s.m (at' x + 0x98)) then
      if !inside s.m x 952 8 then .trap else Frame.Old.step .L304 { s with m := st64 s.m (at' x + 0x3b8) 0#64 }
    else if count s.m x = 0#32 then Frame.Old.step .L304 s
    else if !inside s.m (newest s.m x) 128 8 then .trap
    else if timed s.m x then Frame.Old.step .L304 s
    else Frame.Old.step .L304 { s with m := st32 (st32 s.m (at' x + 0xc) 0#32) (at' x + 0x10) 0#32 }
  | l, s => Frame.Old.step l s
def frames : Prop := ∀ {σ : Type} (call : World σ), Twins call frame Frame.New.step Frame.Old.entry Frame.New.entry

/- Before that the function compares each field of its list with the extremes (.Le0 to .L120), as numbers with a sign: a marked frame leaves
the largest time of the draws, at 552, as it was, and its own field too. An entry of the list has 48 bytes and begins with the place of a
field in a frame. -/
def loop : Frame.L → St Frame.R → Step Frame.L Frame.R
  | .L120, s => .exit .L120 s
  | l, s => Frame.Old.step l s
def largest : Prop := ∀ {σ : Type} (call : World σ) (w w' : σ) (n : Nat) (s z : St Frame.R),
  let x := s.r.x19
  0 < n → s.r.x15 = x + 0x18#64 → s.r.x10 = x + 0x1a8#64 → s.r.x11 = x + 0x338#64 → (∀ j : U64, j.toNat < 1032 → at' (x + j) = at' x + j) →
  s.r.x9 = s.r.x8 + BitVec.ofNat 64 (48 * n) →
  (∀ i, i < n → let p := s.r.x8 + BitVec.ofNat 64 (48 * i); Apart (at' p) 8 (at' x) 1032 ∧
    8 ≤ (ld64 s.m (at' p)).toNat ∧ (ld64 s.m (at' p)).toNat ≤ 184 ∧ (ld64 s.m (at' p)).toNat % 8 = 0) →
  marked (ld64 s.m (at' x + 0x98)) = true → (ld64 s.m (at' x + 0x228)).msb = false →
  Runs call loop (loop .Le0 s) w (.exit w' .L120 z) →
    ld64 z.m (at' x + 0x228) = ld64 s.m (at' x + 0x228) ∧ ld64 z.m (at' x + 0x98) = ld64 s.m (at' x + 0x98)

/-! DebugInfoRenderer::prepare from .L1d00, where the overlays' part begins, x9 being the global object: the old function, unless the newest
frame is marked. Then it goes on where the old one goes with an empty ring. With an empty ring it reads no entry. -/
def overlay : Overlay.L → St Overlay.R → Step Overlay.L Overlay.R
  | .L1d00, s =>
    if !inside s.m s.r.x9 472 8 then .trap else
    let x := ld64 s.m (at' s.r.x9 + 0x1d8)
    if !inside s.m x 16 4 then .trap
    else if count s.m x = 0#32 then Overlay.Old.step .L1d00 s
    else if !inside s.m (newest s.m x) 128 8 then .trap
    else if timed s.m x then Overlay.Old.step .L1d00 s
    else .exit .L1fe4 { s with c := { s.c with x9 := s.r.x9 }, r := { s.r with x8 := 0#64 } }
  | l, s => Overlay.Old.step l s
def waits : Prop := Overlay.New.step = overlay

-- what is assumed can be: some world and memory have all of it
def met : Prop := ∃ (plain : Unit → Callee → Ctx → Mem → Bool) (old new : World Unit) (Good : Unit → Mem → Prop) (Bound : Unit → Prop) (Flies : U64 → Prop)
    (gl binds verts buf count start S E G sp : U64) (m : Mem),
  Worlds plain old new ∧ Game old plain Good Bound Flies gl binds verts buf count start S E G sp ∧ Good () m
-- Every ordinary return, including a clock failure, combines the two returned words.
def seconds : Prop := ∀ {σ : Type} {call : World σ} {w w' : σ} {c c' : Ctx} {m m' : Mem} {v : V128},
  Runs call Clock.Old.step (Clock.Old.entry c m) w (.ret w' c' m' v) ∨
    ((closing c.x30 = false ∨ (there (seen c m) && !never (seen c m)) = true) ∧
     Runs call Clock.New.step (Clock.New.entry c m) w (.ret w' c' m' v)) →
  c'.x0 = c'.x1 + c'.x2 * 1000000000#64
def same : Prop := others ∧ skips ∧ shown ∧ hidden ∧ met ∧ frames ∧ largest ∧ waits ∧ seconds

def specs := Access.specs same
end Spec
