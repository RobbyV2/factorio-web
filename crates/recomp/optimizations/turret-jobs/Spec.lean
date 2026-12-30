prelude
import Access
import Jobs

noncomputable section
open Rt Jobs

namespace Bounds
def fits (m : Mem) (base bytes : U64) : Bool :=
  Jobs.readable base bytes m.size

def select {α : Type} (c : Ctx) (m : Mem) (yes no trap : α) : α :=
  if c.x30 != 0x36a0158#64 then no else
  if !fits m c.x1 16 then no else
  if !inside m c.x1 8 8 then trap else
  if ld64 m (at' c.x1 + 8) != 1 || !fits m c.x0 8 || !fits m 0x4f0ac00 8 then no else
  if !inside m c.x0 0 8 then trap else
  let runner := ld64 m (at' c.x0)
  if !inside m 0x4f0ac00 0 8 then trap else
  let context := ld64 m (at' 0x4f0ac00)
  if !fits m runner 28 then no else
  if !inside m runner 24 4 then trap else
  if (ld32 m (at' runner + 24)).ule 8 || !fits m context 584 then no else
  if !inside m context 576 8 then trap else
  let config := ld64 m (at' context + 576)
  if !inside m runner 0 8 then trap else
  let map := ld64 m (at' runner)
  if !fits m config 11401 then no else
  if !inside m config 11400 1 then trap else
  if ld8 m (at' config + 11400) != 0 || !fits m map 368 then no else
  if !inside m c.x1 0 8 then trap else
  let list := ld64 m (at' c.x1)
  if !fits m list 8 then no else
  if !inside m list 0 8 then trap else
  let manager := ld64 m (at' list)
  if !fits m manager 8 then no else
  if !inside m map 360 8 then trap else
  if manager != ld64 m (at' map + 360) then no else
  if !inside m manager 0 8 then trap else
  let table := ld64 m (at' manager)
  if !fits m table 24 then no else
  if !inside m table 0 8 then trap else
  if ld64 m (at' table) != 0x34b91c0 then no else
  if !inside m table 8 8 then trap else
  if ld64 m (at' table + 8) != 0x34b9300 then no else
  if !inside m table 16 8 then trap else
  if ld64 m (at' table + 16) != 0x34b9388 then no else yes

def original (c : Ctx) (m : Mem) : Step L R := .tail (.host "game") c m
def chosen (c : Ctx) (m : Mem) : Bool := select c m true false false

def automatic (m : Mem) : Prop :=
  let context := ld64 m (at' 0x4f0ac00)
  let config := ld64 m (at' context + 576)
  fits m context 584 = true ∧ fits m config 11401 = true ∧ ld8 m (at' config + 11400) = 0

def turret (c : Ctx) (m : Mem) : Prop :=
  let runner := ld64 m (at' c.x0)
  let map := ld64 m (at' runner)
  let manager := ld64 m (at' (ld64 m (at' c.x1)))
  let table := ld64 m (at' manager)
  c.x30 = 0x36a0158#64 ∧ (ld32 m (at' runner + 24)).ule 8 = false ∧
    manager = ld64 m (at' map + 360) ∧ ld64 m (at' table) = 0x34b91c0 ∧
    ld64 m (at' table + 8) = 0x34b9300 ∧ ld64 m (at' table + 16) = 0x34b9388


end Bounds

namespace Spec

abbrev withoutHelper := New.step (fun _ _ => false)

def runner (c : Ctx) (m : Mem) := ld64 m (at' c.x0)
def width (r : U64) (m : Mem) := ld32 m (at' r + 24)
def gate : Prop := ∀ c m, New.entry c m = if Bounds.chosen c m then Old.entry c m else Bounds.original c m

def restore (s : St R) : St R :=
  { s with r := { s.r with sp := s.c.sp, x0 := s.c.x0, x8 := s.c.x8 } }

def unwind (s : St R) : Step L R :=
  let miss := Step.goto L.unwind__1 s
  if s.c.sp != s.r.sp then miss else
  if s.c.x30 == 0x34c8e3c then .goto .R124 s else
  if s.c.x30 == 0x34c8e40 then .goto .R128 s else
  if s.c.x30 == 0x34c8e64 then .goto .R14c s else miss

def pads : Prop := ∀ s,
  withoutHelper .unwind_ s = unwind s ∧
  withoutHelper .unwind__1 s = .throw s.c s.m ∧
  withoutHelper .R124 s = .goto .L124 (restore s) ∧
  withoutHelper .R128 s = .goto .L128 (restore s) ∧
  withoutHelper .R14c s = .goto .L14c (restore s)

def unchanged : Prop := ∀ s,
  withoutHelper .L94 s = Old.step .L94 s ∧
  withoutHelper .Ldc s = Old.step .Ldc s ∧
  withoutHelper .L104 s = Old.step .L104 s ∧
  withoutHelper .L124 s = Old.step .L124 s ∧
  withoutHelper .L128 s = Old.step .L128 s ∧
  withoutHelper .L144 s = Old.step .L144 s ∧
  withoutHelper .L14c s = Old.step .L14c s ∧
  withoutHelper .unwind_ s = Old.step .unwind_ s ∧
  withoutHelper .unwind__1 s = Old.step .unwind__1 s ∧
  withoutHelper .R124 s = Old.step .R124 s ∧
  withoutHelper .R128 s = Old.step .R128 s ∧
  withoutHelper .R14c s = Old.step .R14c s

def synchronize : Prop := ∀ s : St R, inside s.m s.r.x24 8 8 = true →
  match withoutHelper .Ldc s with
  | .call g c m _ _ =>
    (g = .guest 0x2794c70 ∨ g = .host "w_1794c70") ∧
    c.x0 = ld64 s.m (at' s.r.x24 + 8) ∧ c.x30 = 0x34c8dfc ∧ m = s.m
  | _ => False

structure Frame where
  sp : U64
  r : U64
  n : U32
  map : U64
  pool : U64
  tick : U64
  list : U64
  manager : U64
  table : U64

def start (c : Ctx) (m : Mem) : Frame :=
  let r := runner c m
  let map := ld64 m (at' r)
  let list := ld64 m (at' c.x1)
  let manager := ld64 m (at' list)
  ⟨c.sp - 128, r, width r m, map, ld64 m (at' r + 8), ld64 m (at' map + 400),
    list, manager, ld64 m (at' manager)⟩

structure Frame.kept (f : Frame) (m : Mem) : Prop where
  count : width f.r m = f.n
  pool : ld64 m (at' f.r + 8) = f.pool
  tick : ld64 m (at' f.map + 400) = f.tick
  manager : ld64 m (at' f.list) = f.manager
  table : ld64 m (at' f.manager) = f.table
  prepare : ld64 m (at' f.table) = 0x34b91c0
  update : ld64 m (at' f.table + 8) = 0x34b9300
  finish : ld64 m (at' f.table + 16) = 0x34b9388

def disjoint (b : U64) (k : Nat) (a : U64) (n : Nat) : Prop := n ≤ (b-a).toNat ∧ (b-a).toNat + k ≤ 2^64

structure Clear (f : Frame) (a : U64) (n : Nat) : Prop where
  runner : disjoint (at' f.r) 28 a n
  tick : disjoint (at' f.map + 400) 8 a n
  list : disjoint (at' f.list) 8 a n
  manager : disjoint (at' f.manager) 8 a n
  table : disjoint (at' f.table) 24 a n

structure Room (f : Frame) (c : Ctx) : Prop where
  stack : Clear f (at' f.sp) 128
  flag : Clear f (at' f.map + 2032) 1
  ref : disjoint (at' c.x0) 8 (at' f.sp) 128
  pair : disjoint (at' c.x1) 16 (at' f.sp) 128
  apart : disjoint (at' f.map + 2032) 1 (at' f.sp) 128

structure Payload where
  list : U64
  count : U64
  index : U32

def readJob (m : Mem) (p : U64) : Payload :=
  ⟨ld64 m (at' p), ld64 m (at' p + 8), ld32 m (at' p + 16)⟩

inductive Event where
  | prepare (target : Callee) (manager tick jobs : U64)
  | job (target : Callee) (pool slot : U64) (handlers : V128) (data : Payload)
  | join (target : Callee) (pool : U64)
  | finish (target : Callee) (manager : U64)
  | unexpected (target : Callee) (site : U64)

def job (f : Frame) (i : Nat) : Event :=
  .job (.guest 0x2a69498) f.pool f.sp (of64 0x34c9018 0x34c8fc8) ⟨f.list, 1, BitVec.ofNat 32 i⟩
def submitted (f : Frame) (i : Nat) : List Event :=
  .prepare (.guest 0x34b91c0) f.manager f.tick 8 :: (List.range i).map (job f)
def joined (f : Frame) := submitted f 8 ++ [.join (.guest 0x2794c70) f.pool]
def completed (f : Frame) := joined f ++ [.finish (.guest 0x34b9388) f.manager]
def initial (f : Frame) (xs : List Event) : Prop := ∃ rest, xs ++ rest = completed f

structure Visit (σ : Type) where
  w : σ
  g : Callee
  c : Ctx
  m : Mem
  answer : Answer σ

variable {σ : Type}

abbrev Log (σ : Type) := List (Visit σ)
abbrev Release (σ : Type) := Visit σ → Visit σ → Prop

def Visit.ptr (a : Visit σ) := ld64 a.m (at' a.c.x1)

def helper (a : Visit σ) : Bool :=
  let site := a.c.x30
  match a.g with
  | .guest g =>
    (site == 0x34c8dbc && g == 0x23ebec0 && a.c.x0 == 24) ||
    ((site == 0x34c8df0 || site == 0x34c8e5c) && g == 0x34c9018 && a.c.x2 == 3) ||
    ((site == 0x34c8e40 || site == 0x34c8e68) && g == 0x256a4f8) ||
    (site == 0x34c8e64 && g == 0x24b7fd0)
  | _ => false

def joinTarget : Callee → Callee
  | .host "w_1794c70" [] => .guest 0x2794c70
  | g => g

def events : Log σ → List Event
  | [] => []
  | a :: xs =>
    let ys := events xs
    if a.c.x30 == 0x34c8d6c then ys ++ [.prepare a.g a.c.x0 a.c.x1 a.c.x2] else
    if a.c.x30 == 0x34c8dd8 then
      ys ++ [.job a.g a.c.x0 a.c.x1 (ld128 a.m (at' a.c.x1 + 16)) (readJob a.m a.ptr)] else
    if a.c.x30 == 0x34c8dfc then ys ++ [.join (joinTarget a.g) a.c.x0] else
    if a.c.x30 == 0x34c8e14 then ys ++ [.finish a.g a.c.x0] else
    if helper a then ys else ys ++ [.unexpected a.g a.c.x30]

def held (release : Release σ) : Log σ → Visit σ → Prop
  | [], _ => False
  | a :: xs, j => (held release xs j ∨ (j = a ∧ a.c.x30 = 0x34c8dd8)) ∧ ¬release a j

structure Separate (f : Frame) (p : U64) : Prop where
  stack : disjoint (at' p) 24 (at' f.sp) 128
  flag : disjoint (at' p) 24 (at' f.map + 2032) 1

structure Fresh (f : Frame) (release : Release σ) (xs : Log σ) (m : Mem) (p : U64) : Prop where
  fits : Bounds.fits m p 24 = true
  clear : Clear f (at' p) 24
  apart : Separate f p
  prior : ∀ j, held release xs j → disjoint (at' j.ptr) 24 (at' p) 24

def intact (release : Release σ) (xs : Log σ) (m : Mem) : Prop :=
  ∀ j, held release xs j → Bounds.fits m j.ptr 24 = true ∧ readJob m j.ptr = readJob j.m j.ptr

def supplied (f : Frame) (release : Release σ) (xs : Log σ) (c : Ctx) (m : Mem) : Prop :=
  if c.x30 == 0x34c8dd8 then
    let p := ld64 m (at' c.x1)
    Fresh f release xs m p ∧
      match xs with
      | a :: _ =>
        a.g = .guest 0x23ebec0 ∧ a.c.x30 = 0x34c8dbc ∧ a.c.x0 = 24 ∧
          match a.answer with
          | .ret _ d _ _ => p = d.x0
          | _ => False
      | [] => False
  else True

def inputs (f : Frame) (release : Release σ) : Log σ → Prop
  | [] => True
  | a :: xs => inputs f release xs ∧ a.c.sp = f.sp ∧ f.kept a.m ∧ intact release xs a.m ∧ supplied f release xs a.c a.m

def handler (f : Frame) (m : Mem) : Prop :=
  let g := ld64 m (at' f.sp + 16)
  g = 0 ∨ g = 0x34c9018

def preserved (f : Frame) (release : Release σ) (xs : Log σ) (a : Visit σ) (m : Mem) : Prop :=
  (f.kept a.m → f.kept m) ∧ ∀ j, held release (a :: xs) j → Bounds.fits a.m j.ptr 24 = true →
    Bounds.fits m j.ptr 24 = true ∧ readJob m j.ptr = readJob a.m j.ptr

def watch (call : World σ) : World (σ × Log σ) := fun (w, xs) g c m =>
  match call w g c m with
  | .trap => .trap
  | .throw w' c' m' => .throw (w', ⟨w, g, c, m, .throw w' c' m'⟩ :: xs) c' m'
  | .ret w' c' m' v => .ret (w', ⟨w, g, c, m, .ret w' c' m' v⟩ :: xs) c' m' v

def partners (f : Frame) (release : Release σ) (call : World σ) : Step L R → σ × Log σ → Prop
  | .call g c m pad k, (w, xs) =>
    match call w g c m with
    | .trap => True
    | .throw w' c' m' =>
      let a : Visit σ := ⟨w, g, c, m, Answer.throw w' c' m'⟩
      preserved f release xs a m' ∧ (handler f m → handler f m') ∧
        partners f release call (pad c' m') (w', a :: xs)
    | .ret w' c' m' v =>
      let a : Visit σ := ⟨w, g, c, m, Answer.ret w' c' m' v⟩
      preserved f release xs a m' ∧ c'.sp = c.sp ∧ (handler f m → handler f m') ∧
        (g = .guest 0x23ebec0 → c.x30 = 0x34c8dbc → c.x0 = 24 → Fresh f release (a :: xs) m' c'.x0) ∧
        partners f release call (k c' m' v) (w', a :: xs)
  | _, _ => True

def allowed (f : Frame) (release : Release σ) (call : World σ) : Nat → Step L R → σ × Log σ → Prop
  | 0, _, _ => True
  | n+1, t, z => partners f release call t z ∧
    match t.eval (watch call) z with
    | .inl (z', l, s) => allowed f release call n (withoutHelper l s) z'
    | .inr _ => True

def result (f : Frame) (release : Release σ) : Final (σ × Log σ) L R → Prop
  | .ret (_, xs) _ m _ => inputs f release xs ∧ events xs = completed f ∧ f.kept m ∧ intact release xs m
  | .throw (_, xs) _ m => inputs f release xs ∧ initial f (events xs) ∧ f.kept m ∧ intact release xs m
  | .trap => True
  | _ => False

def schedule : Prop := ∀ c m, Bounds.chosen c m = true →
  let f := start c m
  Room f c → ∀ {σ : Type} (call : World σ) w (release : Release σ),
    (∀ n, allowed f release call n (New.entry c m) (w, [])) → ∀ x,
    Runs (watch call) withoutHelper (New.entry c m) (w, []) x → result f release x

def joinFinish : Step L R → Step L R
  | .call g c m pad k => .call g c m pad fun c m v =>
    match k c m v with
    | .goto .Lec s => .goto .Lec s
    | .goto .L104 s => .goto .L104 s
    | .goto l s => Old.step l s
    | t => t
  | t => t

def sameFinish : Prop :=
  (∀ s, withoutHelper .Lec s = Old.step .Lec s) ∨
  (∀ s, withoutHelper .Lec s = joinFinish (Old.step .Lec s))

def tableFits : Prop := ∀ (m : Mem) (p : U64),
  let last := p + 23
  ((23#64).ult last && (last >>> 16).ult m.size) = true →
  p ≠ 0 ∧ at' p = p ∧ inside m p 0 8 = true ∧ inside m p 8 8 = true ∧ inside m p 16 8 = true

def epilogue : Prop := ∀ s : St R,
  let sp := s.r.sp
  let saved := at' sp + 32
  withoutHelper .L104 s =
    if !inside s.m sp 32 16 then .trap else
    .ret { s.c with x29 := ld64 s.m saved, x30 := ld64 s.m (saved + 8), sp := sp + 128 } s.m 0

def prepareWith (s : St R) (jobs : U32) : Step L R :=
  let r := s.r
  let m := s.m
  if !inside m r.x25 0 8 then .trap else
  let manager := ld64 m (at' r.x25)
  if !inside m r.x23 400 8 then .trap else
  let tick := ld64 m (at' r.x23 + 400)
  if !inside m manager 0 8 then .trap else
  let table := ld64 m (at' manager)
  if !inside m table 0 8 then .trap else
  let target := ld64 m (at' table)
  let next := r.x25 + 8
  let args := { s.c with
    x0 := manager, x1 := tick, x2 := jobs.setWidth 64, x8 := target,
    x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23,
    x24 := r.x24, x25 := next, x26 := r.x26, x27 := r.x27, x28 := r.x28, x30 := 0x34c8d6c,
    v8 := r.v8, v9 := r.v9, v10 := r.v10, v11 := r.v11, v12 := r.v12, v13 := r.v13, v14 := r.v14, v15 := r.v15 }
  .call (.guest target) args m (fun c m => .throw c m) fun c m _ =>
    let after := { r with x0 := manager, x19 := r.x19 - 8, x25 := next, x8 := target }
    if r.x19 != 8 then .goto .L3c ⟨c, m, after⟩ else .goto .L5c ⟨c, m, after⟩

def launchWith (s : St R) (jobs : U32) : Step L R :=
  if !inside s.m s.r.x23 2032 1 then .trap else
  let m := st8 s.m (at' s.r.x23 + 2032) 1
  let c := { s.c with x9 := 1 }
  let r := { s.r with x8 := jobs.setWidth 64 }
  if !(jobs != 0) then .goto .Ldc ⟨c, m, r⟩ else
  .goto .L94 ⟨c, m, { r with x25 := 0, x26 := 0x34c8fc8, x27 := 0x34c9018 }⟩

def advanceWith (s : St R) (jobs : U32) : Step L R :=
  let i := s.r.x25.setWidth 32 + 1
  let next := { s with r := { s.r with x25 := i.setWidth 64, x8 := jobs.setWidth 64 } }
  if jobs.ule i then .goto .Ldc next else .goto .L94 next

def counts : Prop := ∀ s : St R,
  withoutHelper .L3c s = prepareWith s 8 ∧
  withoutHelper .L5c s = launchWith s 8 ∧
  withoutHelper .L84 s = advanceWith s 8 ∧
  (inside s.m s.r.x24 24 4 = true →
    let n := width s.r.x24 s.m
    Old.step .L3c s = prepareWith s n ∧
    Old.step .L5c s = launchWith s n ∧
    Old.step .L84 s = advanceWith s n)

def erase : Final (σ × Log σ) L R → Final σ L R
  | .ret (w, _) c m v => .ret w c m v
  | .throw (w, _) c m => .throw w c m
  | .exit (w, _) l s => .exit w l s
  | .trap => .trap
  | .more => .more

def observed : Prop := ∀ c m, Bounds.chosen c m = true →
  let f := start c m
  Room f c → ∀ {σ : Type} (call : World σ) w (release : Release σ),
    (∀ n, allowed f release call n (New.entry c m) (w, [])) → ∀ x,
    Runs call withoutHelper (New.entry c m) w x →
    ∃ y, Runs (watch call) withoutHelper (New.entry c m) (w, []) y ∧ erase y = x ∧ result f release y

def same : Prop := gate ∧
  (∀ c m, ¬Bounds.automatic m → New.entry c m = Bounds.original c m) ∧
  (∀ c m, Bounds.chosen c m = true → Bounds.turret c m) ∧ tableFits ∧ counts ∧ unchanged ∧
  synchronize ∧ sameFinish ∧ epilogue ∧ pads ∧ schedule ∧ observed

def specs := Access.specs same

end Spec
