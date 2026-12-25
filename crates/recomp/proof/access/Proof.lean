prelude
import Expected
import Anneal.BitVec
import Anneal.MirWp.Execution
import Anneal.InitLemmas
import Init.Omega
import Init.Data.Fin.Lemmas
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas

namespace Proof
open Spec

section Sound
variable {E F : Type} {κ : Mapping} {a : Arm E} {w : Wasm F} {h : E → Nat → F}

private structure Given (κ : Mapping) (a : Arm E) (w : Wasm F) (h : E → Nat → F) : Prop where
  c : w.Consistent
  t : Translates κ a w h
  r : RacesMarked a w h
  k : ∀ c named, marked c named → κ c named = .atomic

private theorem cycle (c : w.Consistent) {e f : F} (x : w.tot e f) (y : w.tot f e) : False :=
  c.irrefl _ (c.trans x y)

private theorem positive {x : E} {k : Nat} (c : a.covers x k) : 0 < a.size x :=
  Nat.pos_of_ne_zero (fun e => by
    have q := c.2
    rw [e] at q
    exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le q c.1))

private theorem start {x : E} (p : 0 < a.size x) : a.covers x (a.lo x) :=
  ⟨Nat.le_refl _, Nat.lt_add_of_pos_right p⟩

private theorem same_cov {x y : E} {k : Nat} (s : a.same x y) (c : a.covers x k) : a.covers y k := by
  unfold Arm.covers at *
  rw [← s.1, ← s.2]; exact c

private theorem flip {k : Nat} {x y : E} (q : conflict a k x y) : conflict a k y x :=
  ⟨Ne.symm q.1, q.2.2.1, q.2.1, q.2.2.2.1.symm, q.2.2.2.2.2, q.2.2.2.2.1⟩

private theorem synced (t : Translates κ a w h) (k : ∀ c named, marked c named → κ c named = .atomic)
    {x y : E} {i : Nat} (ax : a.access x) (ay : a.access y) (cx : a.covers x i) (cy : a.covers y i)
    (ix : ¬ a.init x) (iy : ¬ a.init y) (mx : a.mark x) (my : a.mark y) (s : a.same x y) :
    w.sync (h x i) (h y i) := by
  have ⟨_, lx, sx⟩ := t.exact x i ax mx cx
  have ⟨_, ly, sy⟩ := t.exact y i ay my cy
  exact ⟨⟨by rw [lx, ly]; exact s.1, by rw [sx, sy]; exact s.2⟩,
    (t.kind x i ax ix cx).mpr (k _ _ mx), (t.kind y i ay iy cy).mpr (k _ _ my)⟩

private theorem pair (g : Given κ a w h) {k : Nat} {x y : E} (q : conflict a k x y)
    (lt : w.tot (h x k) (h y k)) :
    w.hb (h x k) (h y k) ∨ (w.sync (h x k) (h y k) ∧ a.mark x ∧ a.mark y) := by
  rcases g.r x y k q with (e | b | b) | ⟨ix, iy, mx, my, s⟩
  · rw [e] at lt; exact (g.c.irrefl _ lt).elim
  · exact .inl b
  · exact (cycle g.c lt (g.c.hbTot b)).elim
  · exact .inr ⟨synced g.t g.k q.2.1 q.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ix iy mx my s, mx, my⟩

private theorem follows (g : Given κ a w h) {x : E} {k : Nat} {s : F} (ax : a.access x)
    (cx : a.covers x k) (rf : w.rf k s (h x k)) : w.hb s (h x k) := by
  have ⟨ne, ws, _, cs, _⟩ := g.c.source rf
  let ⟨y, wy, cy, ey⟩ := g.t.onto s k ws cs
  subst ey
  have q : conflict a k y x := ⟨fun e => ne (by rw [e]), .inr wy, ax, .inl wy, cy, cx⟩
  rcases g.c.total (h y k) (h x k) with e | lt | gt
  · exact (ne e.symm).elim
  · rcases pair g q lt with b | s
    · exact b
    · exact g.c.synchronizes rf s.1
  · rcases pair g (flip q) gt with b | s
    · exact (g.c.notFuture rf b).elim
    · exact g.c.synchronizes rf ⟨⟨s.1.1.1.symm, s.1.1.2.symm⟩, s.1.2.2, s.1.2.1⟩

private theorem latest (g : Given κ a w h) {x : E} {k : Nat} {s : F} (ax : a.access x)
    (cx : a.covers x k) (rf : w.rf k s (h x k)) {m : F} (wm : w.writes m) (sm : w.tot s m)
    (mx : w.tot m (h x k)) : ¬ w.covers m k := by
  intro cm
  have ⟨_, ws, _, cs, _⟩ := g.c.source rf
  have hb := follows g ax cx rf
  let ⟨y, wy, cy, ey⟩ := g.t.onto s k ws cs
  subst ey
  let ⟨z, wz, cz, ez⟩ := g.t.onto m k wm cm
  subst ez
  have yz : conflict a k y z := ⟨fun e => g.c.irrefl _ (e ▸ sm), .inr wy, .inr wz, .inl wy, cy, cz⟩
  have zx : conflict a k z x := ⟨fun e => g.c.irrefl _ (e ▸ mx), .inr wz, ax, .inl wz, cz, cx⟩
  have last := g.c.scLast rf _ wm hb
  rcases pair g yz sm with b | s
  · rcases pair g zx mx with b' | s'
    · exact g.c.notStale rf _ wm b b' cm
    · exact last.2.1 b mx s'.1
  · rcases pair g zx mx with b' | s'
    · exact last.2.2 sm b' s.1
    · exact last.1 sm mx ⟨⟨s.1.1.1.trans s'.1.1.1, s.1.1.2.trans s'.1.1.2⟩, s.1.2.1, s'.1.2.2⟩ s'.1

private theorem unique (g : Given κ a w h) {x : E} {k : Nat} {s t : F} (ax : a.access x)
    (cx : a.covers x k) (p : w.rf k s (h x k)) (q : w.rf k t (h x k)) : s = t := by
  have ⟨_, ws, _, cs, _⟩ := g.c.source p
  have ⟨_, wt, _, ct, _⟩ := g.c.source q
  rcases g.c.total s t with e | lt | gt
  · exact e
  · exact (latest g ax cx p wt lt (g.c.hbTot (follows g ax cx q)) ct).elim
  · exact (latest g ax cx q ws gt (g.c.hbTot (follows g ax cx p)) cs).elim

-- An access stands at the event of its first byte.
private theorem lift (g : Given κ a w h) {x y : E} {i j : Nat} (ax : a.access x) (ay : a.access y)
    (cx : a.covers x i) (cy : a.covers y j) (ne : x ≠ y) (b : w.hb (h x i) (h y j)) :
    w.tot (h x (a.lo x)) (h y (a.lo y)) := by
  have fx := start (positive cx)
  have fy := start (positive cy)
  have one : w.hb (h x (a.lo x)) (h y j) := by
    rcases (g.t.block x i (a.lo x) (h y j) ax cx fx).1 b with b | ⟨k, ck, e⟩
    · exact b
    · rcases g.t.shared x y k j ax ay ck cy e.symm with s | s
      · exact (ne s).elim
      · rw [s.1 i cx, ← e] at b; exact (g.c.irrefl _ (g.c.hbTot b)).elim
  rcases (g.t.block y j (a.lo y) (h x (a.lo x)) ay cy fy).2 one with b | ⟨k, ck, e⟩
  · exact g.c.hbTot b
  · rcases g.t.shared x y (a.lo x) k ax ay fx ck e with s | s
    · exact (ne s).elim
    · rw [s.2 j cy, ← e] at one; exact (g.c.irrefl _ (g.c.hbTot one)).elim

private theorem place (g : Given κ a w h) {k : Nat} {x y : E} (q : conflict a k x y)
    (lt : w.tot (h x k) (h y k)) : w.tot (h x (a.lo x)) (h y (a.lo y)) := by
  have ⟨ne, ax, ay, _, cx, cy⟩ := q
  rcases pair g q lt with b | ⟨_, mx, my⟩
  · exact lift g ax ay cx cy ne b
  · rw [← (g.t.exact x k ax mx cx).1, ← (g.t.exact y k ay my cy).1]; exact lt

private def RF (a : Arm E) (w : Wasm F) (h : E → Nat → F) (k : Nat) (y x : E) : Prop :=
  a.writes y ∧ a.reads x ∧ a.covers y k ∧ a.covers x k ∧ w.rf k (h y k) (h x k)
private def CO (a : Arm E) (w : Wasm F) (h : E → Nat → F) (k : Nat) (y z : E) : Prop :=
  a.writes y ∧ a.writes z ∧ a.covers y k ∧ a.covers z k ∧ w.tot (h y k) (h z k)
private def Lt (a : Arm E) (w : Wasm F) (h : E → Nat → F) (x y : E) : Prop :=
  w.tot (h x (a.lo x)) (h y (a.lo y)) ∨ (h x (a.lo x) = h y (a.lo y) ∧ a.po x y)

private theorem lt_trans (g : Given κ a w h) {x y z : E} (p : Lt a w h x y) (q : Lt a w h y z) :
    Lt a w h x z := by
  rcases p with p | p
  · rcases q with q | q
    · exact .inl (g.c.trans p q)
    · exact .inl (q.1 ▸ p)
  · rcases q with q | q
    · exact .inl (p.1 ▸ q)
    · exact .inr ⟨p.1.trans q.1, g.t.poTrans p.2 q.2⟩

private theorem acyclic (g : Given κ a w h) {r : E → E → Prop} (sub : ∀ x y, r x y → Lt a w h x y) :
    Acyclic r := by
  have all : ∀ {x y}, Plus r x y → Lt a w h x y := by
    intro x y p
    induction p with
    | one s => exact sub _ _ s
    | more s _ ih => exact lt_trans g (sub _ _ s) ih
  intro x p
  rcases all p with t | t
  · exact g.c.irrefl _ t
  · exact g.t.poIrrefl _ t.2

private theorem po_lt (g : Given κ a w h) {x y : E} (p : a.po x y) (mx : a.mem x) (my : a.mem y) :
    Lt a w h x y := by
  rcases g.t.po x y _ _ p mx.1 my.1 (start mx.2) (start my.2) with b | e
  · exact .inl (g.c.hbTot b)
  · exact .inr ⟨e, p⟩

private theorem rf_lt (g : Given κ a w h) {k : Nat} {x y : E} (p : RF a w h k x y) : Lt a w h x y :=
  let ⟨wx, ry, cx, cy, q⟩ := p
  .inl (place g ⟨fun e => g.t.split _ ry (e ▸ wx), .inr wx, .inl ry, .inl wx, cx, cy⟩
    (g.c.hbTot (follows g (.inl ry) cy q)))

private theorem co_tot (g : Given κ a w h) {k : Nat} {x y : E} (p : CO a w h k x y) :
    w.tot (h x (a.lo x)) (h y (a.lo y)) :=
  let ⟨wx, wy, cx, cy, q⟩ := p
  place g ⟨fun e => g.c.irrefl _ (e ▸ q), .inr wx, .inr wy, .inl wx, cx, cy⟩ q

private theorem fr_lt (g : Given κ a w h) {k : Nat} {x z : E}
    (p : Arm.fr (RF a w h) (CO a w h) k x z) : Lt a w h x z := by
  let ⟨s, ⟨_, rx, _, cx, q⟩, _, wz, _, cz, lt⟩ := p
  have ne : x ≠ z := fun e => g.t.split _ rx (e ▸ wz)
  rcases g.c.total (h x k) (h z k) with e | t | t
  · have r := g.t.rmw x z (g.t.update x z k k rx wz cx cz e)
    rcases g.t.shared x z k k (.inl rx) (.inr wz) cx cz e with s | s
    · exact (ne s).elim
    · refine .inr ⟨?_, r.2.2.2.1⟩
      rw [s.1 _ (start (positive cx)), s.2 _ (start (positive cz))]; exact e
  · exact .inl (place g ⟨ne, .inl rx, .inr wz, .inr wz, cx, cz⟩ t)
  · exact (latest g (.inl rx) cx q (g.t.writes z k wz cz).1 lt t (g.t.writes z k wz cz).2.1).elim

private theorem ob_lt (g : Given κ a w h) {x y : E} (p : a.ob (RF a w h) (CO a w h) x y) :
    Lt a w h x y := by
  let ⟨mx, my, p⟩ := p
  have po {x y} (p : a.po x y) (mx : a.mem x) (my : a.mem y) := po_lt g p mx my
  have dep {x y} (p : a.addr x y ∨ a.data x y ∨ a.ctrl x y ∨ a.other x y) : a.po x y := g.t.deps _ _ p
  have two {x y z} (p : a.po x y) (q : a.po y z) : a.po x z := g.t.poTrans p q
  have co {m y} (px : a.po x m) (q : a.int (CO a w h) m y) : Lt a w h x y := by
    let ⟨⟨_, q⟩, _⟩ := q
    exact lt_trans g (po px mx ⟨.inr q.1, positive q.2.2.1⟩) (.inl (co_tot g q))
  have rf {m y} (px : a.po x m) (q : a.int (RF a w h) m y) : Lt a w h x y := by
    let ⟨⟨_, q⟩, _⟩ := q
    exact lt_trans g (po px mx ⟨.inr q.1, positive q.2.2.1⟩) (rf_lt g q)
  rcases p with (⟨⟨_, p⟩, _⟩ | ⟨⟨_, p⟩, _⟩ | ⟨⟨_, p⟩, _⟩) | p | p | p | p | p
  · exact rf_lt g p
  · exact fr_lt g p
  · exact .inl (co_tot g p)
  · let ⟨m, _, pm, rm, _, ⟨_, f⟩, _⟩ := p
    have cm : a.covers m _ := let ⟨_, r, _⟩ := f; r.2.2.2.1
    exact lt_trans g (po pm mx ⟨.inl rm, positive cm⟩) (fr_lt g f)
  · rcases p with p | p | p | ⟨i, p, _, q⟩ | p | ⟨m, p, q, _⟩ | ⟨m, p, q⟩ | ⟨m, p, q⟩
    · exact po (dep (.inl p)) mx my
    · exact po (dep (.inr (.inl p))) mx my
    · exact po (dep (.inr (.inr (.inl p.1)))) mx my
    · rcases p with p | ⟨m, p, r⟩
      · exact po (two (dep (.inr (.inr (.inl p)))) q) mx my
      · exact po (two (two (dep (.inl p)) r) q) mx my
    · exact po p.1 mx my
    · exact po (two (dep (.inl p)) q) mx my
    · rcases p with p | p
      · exact co (dep (.inr (.inr (.inl p)))) q
      · exact co (dep (.inr (.inl p))) q
    · rcases p with p | p
      · exact rf (dep (.inl p)) q
      · exact rf (dep (.inr (.inl p))) q
  · rcases p with p | ⟨_, ⟨⟨_, p⟩, _⟩, _⟩
    · exact po (g.t.rmw _ _ p).2.2.2.1 mx my
    · exact rf_lt g p
  · rcases p with ⟨f, p, _, q⟩ | p | ⟨f, _, p, _, q⟩ | p | ⟨f, _, p, _, q, _⟩ | p | p | ⟨m, p, _, q⟩
    · exact po (two p q) mx my
    · exact po p.2.1 mx my
    · exact po (two p q) mx my
    · exact po p.2 mx my
    · exact po (two p q) mx my
    · exact po p.1 mx my
    · exact po p.2.2 mx my
    · exact co p q
  · exact po (dep (.inr (.inr (.inr p)))) mx my

private theorem explained (g : Given κ a w h) (source : SameSource a w h) : Explained a w h := by
  refine ⟨RF a w h, CO a w h, ?_, fun _ _ _ p => p.2.2.2.2, ?_⟩
  · constructor
    · intro k s x ⟨ws, rx, cs, cx, q⟩
      refine ⟨ws, rx, cs, cx, ?_⟩
      rw [(g.t.reads x k rx cx).2.2, (g.c.source q).2.2.2.2, (g.t.writes s k ws cs).2.2]
    · intro x k rx cx
      let ⟨t, r⟩ := g.c.readsEach (h x k) k (g.t.reads x k rx cx).1 (g.t.reads x k rx cx).2.1
      have ⟨_, wt, _, ct, _⟩ := g.c.source r
      let ⟨y, wy, cy, ey⟩ := g.t.onto t k wt ct
      subst ey
      refine ⟨y, ⟨wy, rx, cy, cx, r⟩, fun z p => ?_⟩
      exact g.t.distinct z y k p.1 wy p.2.2.1 cy (unique g (.inl rx) cx p.2.2.2.2 r)
    · intro k x y p; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩
    · intro k x p; exact g.c.irrefl _ p.2.2.2.2
    · intro k x y z p q
      exact ⟨p.1, q.2.1, p.2.2.1, q.2.2.2.1, g.c.trans p.2.2.2.2 q.2.2.2.2⟩
    · intro k x y wx wy cx cy
      rcases g.c.total (h x k) (h y k) with e | t | t
      · exact .inl (g.t.distinct x y k wx wy cx cy e)
      · exact .inr (.inl ⟨wx, wy, cx, cy, t⟩)
      · exact .inr (.inr ⟨wy, wx, cy, cx, t⟩)
    · intro k x y ix wy cx cy ne
      have ⟨wx, i⟩ := g.t.init x ix
      exact ⟨wx, wy, cx, cy, g.c.hbTot (g.c.initFirst _ _ (i k cx)
        (fun e => ne (g.t.distinct x y k wx wy cx cy e))
        ⟨k, (g.t.writes x k wx cx).2.1, (g.t.writes y k wy cy).2.1⟩)⟩
    · intro k
      refine acyclic g (fun x y p => ?_)
      rcases p with ⟨p, ax, ay, cx, cy⟩ | p | p | p
      · exact po_lt g p ⟨ax, positive cx⟩ ⟨ay, positive cy⟩
      · exact rf_lt g p
      · exact .inl (co_tot g p)
      · exact fr_lt g p
    · exact acyclic g (fun _ _ p => ob_lt g p)
    · intro x y z m ⟨⟨k, f⟩, _⟩ ⟨⟨_, c⟩, _⟩
      have ⟨rx, wy, sm, _, _⟩ := g.t.rmw x y m
      have zy := co_tot g c
      have xz := fr_lt g f
      let ⟨s, ⟨_, _, _, cx, r⟩, _, wz, _, cz, sz⟩ := f
      have cy := same_cov sm cx
      have apart (ne : h x k ≠ h y k) : False := by
        have r' := source x y k m cx ne _ r
        rcases g.c.total (h z k) (h y k) with e | t | t
        · have e := g.t.distinct z y k wz wy cz cy e
          subst e; exact g.c.irrefl _ zy
        · exact latest g (.inr wy) cy r' (g.t.writes z k wz cz).1 sz t (g.t.writes z k wz cz).2.1
        · exact cycle g.c zy (place g ⟨fun e => g.c.irrefl _ (e ▸ t), .inr wy, .inr wz, .inl wy, cy, cz⟩ t)
      rcases g.c.total (h x k) (h y k) with e | t | t
      · rcases g.t.shared x y k k (.inl rx) (.inr wy) cx cy e with q | q
        · subst q; exact g.t.split _ rx wy
        · have one : h x (a.lo x) = h y (a.lo y) := by
            rw [q.1 _ (start (positive cx)), q.2 _ (start (positive cy))]; exact e
          rw [← one] at zy
          rcases xz with t | t
          · exact cycle g.c t zy
          · rw [t.1] at zy; exact g.c.irrefl _ zy
      · exact apart (fun e => g.c.irrefl _ (e ▸ t))
      · exact apart (fun e => g.c.irrefl _ (e ▸ t))
  · intro x k wx cx
    constructor
    · intro p
      refine ⟨⟨(g.t.writes x k wx cx).1, (g.t.writes x k wx cx).2.1⟩, fun f wf => ?_⟩
      let ⟨y, wy, cy, e⟩ := g.t.onto f k wf.1 wf.2
      subst e
      rcases p.2 y ⟨wy, cy⟩ with e | c
      · exact .inl (by rw [e])
      · exact .inr c.2.2.2.2
    · intro p
      refine ⟨⟨wx, cx⟩, fun y wy => ?_⟩
      have q := g.t.writes y k wy.1 wy.2
      rcases p.2 (h y k) ⟨q.1, q.2.1⟩ with e | c
      · exact .inl (g.t.distinct y x k wy.1 wx wy.2 cx e)
      · exact .inr ⟨wy.1, wx, wy.2, cx, c⟩

theorem sound {κ : Mapping} (k : ∀ c named, marked c named → κ c named = .atomic) : Sound κ :=
  fun _ _ _ _ _ c t r s => explained ⟨c, t, r, k⟩ s

end Sound

-- A finite execution on bytes 0 to 15, every access naturally aligned. tot is
-- the numbering of the Wasm events and a read's value is that of its sources.
private structure Table (n m : Nat) where
  reads : Fin n → Bool
  writes : Fin n → Bool
  init : Fin n → Bool
  sc : Fin n → Bool
  lo : Fin n → Nat
  size : Fin n → Nat
  src : Fin n → Nat → Fin n
  put : Fin n → Nat → Nat
  hb : Fin n → Fin n → Bool
  h : Fin m → Fin n
  ar : Fin m → Bool := fun x => reads (h x) && !writes (h x)
  aw : Fin m → Bool := fun x => writes (h x)
  ai : Fin m → Bool := fun x => init (h x)
  racy : Fin m → Bool := fun _ => true
  alo : Fin m → Nat := fun x => lo (h x)
  asize : Fin m → Nat := fun x => size (h x)
  thread : Fin m → Nat
  po : Fin m → Fin m → Bool
  rmw : Fin m → Fin m → Bool := fun _ _ => false
  dmb : Fin m → Bool := fun _ => false
  acq : Fin m → Bool := fun _ => false
  rel : Fin m → Bool := fun _ => false

namespace Table
variable {n m : Nat} (t : Table n m)

private def cov (f : Fin n) (k : Nat) : Bool := decide (t.lo f ≤ k) && decide (k < t.lo f + t.size f)
private def acov (x : Fin m) (k : Nat) : Bool := decide (t.alo x ≤ k) && decide (k < t.alo x + t.asize x)
private def same (f g : Fin n) : Bool := t.lo f == t.lo g && t.size f == t.size g
private def whole (f : Fin n) : Bool := t.sc f || decide (t.size f ≤ 4)
private def acc (x : Fin m) : Bool := t.ar x || t.aw x

private def wasm : Wasm (Fin n) where
  reads f := t.reads f = true
  writes f := t.writes f = true
  init f := t.init f = true
  sc f := t.sc f = true
  notears f := t.size f ≤ 4
  lo := t.lo
  size := t.size
  readByte f k := t.put (t.src f k) k
  writeByte f k := t.put f k
  hb f g := t.hb f g = true
  tot f g := f.val < g.val
  rf k s r := t.reads r = true ∧ t.cov r k = true ∧ t.src r k = s

private def arm (cls : Fin m → Class) (named : Fin m → Bool) : Arm (Fin m) where
  reads x := t.ar x = true
  writes x := t.aw x = true
  init x := t.ai x = true
  cls := cls
  named := named
  acquire x := t.acq x = true
  acquirePC _ := False
  release x := t.rel x = true
  dmb x := t.dmb x = true
  dmbLd _ := False
  dmbSt _ := False
  isb _ := False
  thread := t.thread
  lo := t.alo
  size := t.asize
  byte x k := if t.aw x then t.put (t.h x) k else t.put (t.src (t.h x) k) k
  po x y := t.po x y = true
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  other _ _ := False
  rmw x y := t.rmw x y = true

private structure Valid : Prop where
  bound : ∀ f, t.lo f + t.size f ≤ 16
  abound : ∀ x, t.alo x + t.asize x ≤ 16
  hbLt : ∀ f g, t.hb f g = true → f.val < g.val
  hbTrans : ∀ f g e, t.hb f g = true → t.hb g e = true → t.hb f e = true
  both : ∀ f, t.reads f = true → t.writes f = true → t.sc f = true
  initw : ∀ f g, t.init f = true → f ≠ g → (∃ k : Fin 16, t.cov f k.val = true ∧ t.cov g k.val = true) →
    t.hb f g = true
  source : ∀ r, t.reads r = true → ∀ k : Fin 16, t.cov r k.val = true →
    r ≠ t.src r k.val ∧ t.writes (t.src r k.val) = true ∧ t.cov (t.src r k.val) k.val = true ∧
    t.hb r (t.src r k.val) = false ∧
    (t.same (t.src r k.val) r = true → t.sc (t.src r k.val) = true → t.sc r = true →
      t.hb (t.src r k.val) r = true)
  stale : ∀ r, t.reads r = true → ∀ k : Fin 16, t.cov r k.val = true → ∀ m, t.writes m = true →
    ¬ (t.hb (t.src r k.val) m = true ∧ t.hb m r = true ∧ t.cov m k.val = true) ∧
    (t.hb (t.src r k.val) r = true →
      ¬ ((t.src r k.val).val < m.val ∧ m.val < r.val ∧ t.same (t.src r k.val) r = true ∧
        t.sc (t.src r k.val) = true ∧ t.sc r = true ∧ t.same m r = true ∧ t.sc m = true) ∧
      ¬ (t.hb (t.src r k.val) m = true ∧ m.val < r.val ∧ t.same m r = true ∧ t.sc m = true ∧
        t.sc r = true) ∧
      ¬ ((t.src r k.val).val < m.val ∧ t.hb m r = true ∧ t.same (t.src r k.val) m = true ∧
        t.sc (t.src r k.val) = true ∧ t.sc m = true))
  tear : ∀ r, t.reads r = true → t.whole r = true → ∀ j : Fin 16, t.cov r j.val = true →
    t.same r (t.src r j.val) = true → t.whole (t.src r j.val) = true →
    ∀ k : Fin 16, t.cov r k.val = true → t.same r (t.src r k.val) = true →
    t.whole (t.src r k.val) = true → t.src r j.val = t.src r k.val
  poIrrefl : ∀ x, t.po x x = false
  poTrans : ∀ x y z, t.po x y = true → t.po y z = true → t.po x z = true
  split : ∀ x, t.ar x = true → t.aw x = false
  readsAt : ∀ x, t.ar x = true → ∀ k : Fin 16, t.acov x k.val = true →
    t.reads (t.h x) = true ∧ t.cov (t.h x) k.val = true
  writesAt : ∀ x, t.aw x = true → ∀ k : Fin 16, t.acov x k.val = true →
    t.writes (t.h x) = true ∧ t.cov (t.h x) k.val = true
  onto : ∀ f, t.writes f = true → ∀ k : Fin 16, t.cov f k.val = true →
    ∃ x, t.aw x = true ∧ t.acov x k.val = true ∧ t.h x = f
  distinct : ∀ x y, t.aw x = true → t.aw y = true → t.h x = t.h y →
    ∀ k : Fin 16, t.acov x k.val = true → t.acov y k.val = true → x = y
  update : ∀ x y, t.ar x = true → t.aw y = true → t.h x = t.h y → t.rmw x y = true
  exact : ∀ x, t.acc x = true → t.racy x = true → t.lo (t.h x) = t.alo x ∧ t.size (t.h x) = t.asize x
  inits : ∀ x, t.ai x = true → t.aw x = true ∧ t.init (t.h x) = true
  order : ∀ x y, t.po x y = true → t.acc x = true → t.acc y = true →
    t.hb (t.h x) (t.h y) = true ∨ t.h x = t.h y
  pairs : ∀ x y, t.rmw x y = true → t.ar x = true ∧ t.aw y = true ∧ t.alo x = t.alo y ∧
    t.asize x = t.asize y ∧ t.po x y = true ∧ t.reads (t.h y) = true

private theorem both_iff {p q : Prop} [Decidable p] [Decidable q] :
    (decide p && decide q) = true ↔ p ∧ q := by
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
private theorem cov_iff {t : Table n m} {f : Fin n} {k : Nat} : t.cov f k = true ↔ t.wasm.covers f k := both_iff
private theorem acov_iff {t : Table n m} {cls : Fin m → Class} {named : Fin m → Bool} {x : Fin m}
    {k : Nat} : t.acov x k = true ↔ (t.arm cls named).covers x k := both_iff
private theorem same_of {t : Table n m} {f g : Fin n} (s : t.wasm.same f g) : t.same f g = true := by
  unfold same
  rw [Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr s.1, beq_iff_eq.mpr s.2⟩
private theorem whole_of {t : Table n m} {f : Fin n} (p : t.wasm.whole f) : t.whole f = true := by
  unfold whole
  rw [Bool.or_eq_true]
  exact p.elim .inl (fun q => .inr (decide_eq_true q))
private theorem acc_iff {t : Table n m} {cls : Fin m → Class} {named : Fin m → Bool} {x : Fin m} :
    t.acc x = true ↔ (t.arm cls named).access x := by
  unfold acc
  rw [Bool.or_eq_true]; exact Iff.rfl

private theorem consistent {t : Table n m} (v : t.Valid) : t.wasm.Consistent where
  irrefl f := Nat.lt_irrefl _
  trans p q := Nat.lt_trans p q
  total f g := by
    rcases Nat.lt_trichotomy f.val g.val with p | p | p
    · exact .inr (.inl p)
    · exact .inl (Fin.ext p)
    · exact .inr (.inr p)
  hbTot p := v.hbLt _ _ p
  hbTrans p q := v.hbTrans _ _ _ p q
  rmwSc f p q := v.both f p q
  initFirst f g p ne o :=
    let ⟨k, c, d⟩ := o
    v.initw f g p ne ⟨⟨k, Nat.lt_of_lt_of_le c.2 (v.bound f)⟩, cov_iff.mpr c, cov_iff.mpr d⟩
  readsEach r k p c := ⟨t.src r k, p, cov_iff.mpr c, rfl⟩
  source := by
    intro k s r ⟨rr, cr, e⟩
    subst e
    have q := v.source r rr ⟨k, Nat.lt_of_lt_of_le (cov_iff.mp cr).2 (v.bound r)⟩ cr
    exact ⟨q.1, q.2.1, cov_iff.mp cr, cov_iff.mp q.2.2.1, rfl⟩
  notFuture := by
    intro k s r ⟨rr, cr, e⟩ b
    subst e
    have q := v.source r rr ⟨k, Nat.lt_of_lt_of_le (cov_iff.mp cr).2 (v.bound r)⟩ cr
    exact Bool.noConfusion (q.2.2.2.1.symm.trans b)
  synchronizes := by
    intro k s r ⟨rr, cr, e⟩ b
    subst e
    exact (v.source r rr ⟨k, Nat.lt_of_lt_of_le (cov_iff.mp cr).2 (v.bound r)⟩ cr).2.2.2.2
      (same_of b.1) b.2.1 b.2.2
  notStale := by
    intro k s r ⟨rr, cr, e⟩ m wm b c d
    subst e
    exact (v.stale r rr ⟨k, Nat.lt_of_lt_of_le (cov_iff.mp cr).2 (v.bound r)⟩ cr m wm).1
      ⟨b, c, cov_iff.mpr d⟩
  scLast := by
    intro k s r ⟨rr, cr, e⟩ m wm b
    subst e
    have q := (v.stale r rr ⟨k, Nat.lt_of_lt_of_le (cov_iff.mp cr).2 (v.bound r)⟩ cr m wm).2 b
    exact ⟨fun x y y1 z => q.1 ⟨x, y, same_of y1.1, y1.2.1, y1.2.2, same_of z.1, z.2.1⟩,
      fun x y z => q.2.1 ⟨x, y, same_of z.1, z.2.1, z.2.2⟩,
      fun x y z => q.2.2 ⟨x, y, same_of z.1, z.2.1, z.2.2⟩⟩
  noTear := by
    intro j k s u r ⟨rr, cj, e⟩ ⟨_, ck, e'⟩ wr s1 w1 s2 w2
    subst e; subst e'
    exact v.tear r rr (whole_of wr) ⟨j, Nat.lt_of_lt_of_le (cov_iff.mp cj).2 (v.bound r)⟩ cj
      (same_of s1) (whole_of w1) ⟨k, Nat.lt_of_lt_of_le (cov_iff.mp ck).2 (v.bound r)⟩ ck
      (same_of s2) (whole_of w2)

private theorem translates {t : Table n m} (v : t.Valid) {κ : Mapping} {cls : Fin m → Class}
    {named : Fin m → Bool} (acc : ∀ x, t.acc x = true → cls x ≠ .fence)
    (mark : ∀ x, marked (cls x) (named x) → t.racy x = true)
    (kind : ∀ x, t.acc x = true → t.ai x = false →
      (t.sc (t.h x) = true ↔ κ (cls x) (named x) = .atomic)) :
    Translates κ (t.arm cls named) t.wasm (fun x _ => t.h x) where
  poIrrefl x p := Bool.noConfusion ((v.poIrrefl x).symm.trans p)
  poTrans p q := v.poTrans _ _ _ p q
  split x p q := Bool.noConfusion ((v.split x p).symm.trans q)
  access x p := acc x (acc_iff.mpr p)
  reads x k p c := by
    have b := Nat.lt_of_lt_of_le c.2 (v.abound x)
    have q := v.readsAt x p ⟨k, b⟩ (acov_iff.mpr c)
    refine ⟨q.1, cov_iff.mp q.2, ?_⟩
    show (if t.aw x then _ else _) = _
    rw [v.split x p]; rfl
  writes x k p c := by
    have b := Nat.lt_of_lt_of_le c.2 (v.abound x)
    have q := v.writesAt x p ⟨k, b⟩ (acov_iff.mpr c)
    refine ⟨q.1, cov_iff.mp q.2, ?_⟩
    show (if t.aw x then _ else _) = _
    rw [show t.aw x = true from p]; rfl
  onto f k p c := by
    let ⟨x, q, e, r⟩ := v.onto f p ⟨k, Nat.lt_of_lt_of_le c.2 (v.bound f)⟩ (cov_iff.mpr c)
    exact ⟨x, q, acov_iff.mp e, r⟩
  distinct x y k p q c e s :=
    v.distinct x y p q s ⟨k, Nat.lt_of_lt_of_le c.2 (v.abound x)⟩ (acov_iff.mpr c) (acov_iff.mpr e)
  shared x y j k _ _ _ _ _ := .inr ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  update x y j k p q _ _ e := v.update x y p q e
  block x i j g _ _ _ := ⟨.inl, .inl⟩
  exact x k p q _ := ⟨rfl, v.exact x (acc_iff.mpr p) (mark x q)⟩
  init x p := ⟨(v.inits x p).1, fun _ _ => (v.inits x p).2⟩
  kind x k p i _ := kind x (acc_iff.mpr p) (by
    cases e : t.ai x with
    | false => rfl
    | true => exact (i e).elim)
  po x y j k p q r _ _ := v.order x y p (acc_iff.mpr q) (acc_iff.mpr r)
  deps x y p := by rcases p with p | p | p | p <;> exact p.elim
  rmw x y p := by
    have q := v.pairs x y p
    exact ⟨q.1, q.2.1, ⟨q.2.2.1, q.2.2.2.1⟩, q.2.2.2.2.1, fun _ _ => q.2.2.2.2.2⟩

private def clash (x y : Fin m) (k : Nat) : Bool :=
  decide (x ≠ y) && t.acc x && t.acc y && (t.aw x || t.aw y) && t.acov x k && t.acov y k

private theorem clash_of {t : Table n m} {cls : Fin m → Class} {named : Fin m → Bool} {x y : Fin m}
    {k : Nat} (q : conflict (t.arm cls named) k x y) : t.clash x y k = true := by
  have ⟨ne, ax, ay, w, cx, cy⟩ := q
  unfold clash
  rw [decide_eq_true ne, acc_iff.mpr ax, acc_iff.mpr ay, acov_iff.mpr cx, acov_iff.mpr cy]
  rcases w with w | w <;> rw [show t.aw _ = true from w] <;> cases t.aw x <;> rfl

private def near (x y : Fin m) : Bool := t.h x == t.h y || t.hb (t.h x) (t.h y) || t.hb (t.h y) (t.h x)

private theorem near_iff {t : Table n m} {x y : Fin m} {k : Nat} :
    t.near x y = true ↔ ordered t.wasm (fun x _ => t.h x) k x y := by
  unfold near
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc]; exact Iff.rfl

private theorem races {t : Table n m} (v : t.Valid) {cls : Fin m → Class} {named : Fin m → Bool}
    (mark : ∀ x, t.racy x = true → marked (cls x) (named x))
    (all : ∀ x y, ∀ k : Fin 16, t.clash x y k.val = true → t.near x y = true ∨
      (t.ai x = false ∧ t.ai y = false ∧ t.racy x = true ∧ t.racy y = true ∧ t.alo x = t.alo y ∧
        t.asize x = t.asize y)) :
    RacesMarked (t.arm cls named) t.wasm (fun x _ => t.h x) := by
  intro x y k q
  rcases all x y ⟨k, Nat.lt_of_lt_of_le q.2.2.2.2.1.2 (v.abound x)⟩ (clash_of q) with b | ⟨i, j, mx, my, l, s⟩
  · exact .inl (near_iff.mp b)
  · exact .inr ⟨fun e => Bool.noConfusion (i.symm.trans e), fun e => Bool.noConfusion (j.symm.trans e),
      mark x mx, mark y my, l, s⟩
end Table

private theorem no_rmw {n m : Nat} {t : Table n m} (e : ∀ x y, t.rmw x y = false) {cls : Fin m → Class}
    {named : Fin m → Bool} : SameSource (t.arm cls named) t.wasm (fun x _ => t.h x) :=
  fun x y _ p => Bool.noConfusion ((e x y).symm.trans p)

private theorem read_from {n m : Nat} {t : Table n m} {cls : Fin m → Class} {named : Fin m → Bool}
    {rf co : Nat → Fin m → Fin m → Prop} (c : (t.arm cls named).Consistent rf co)
    (match_ : ∀ k s x, rf k s x → t.wasm.rf k (t.h s) (t.h x)) (x : Fin m) (k : Nat)
    (r : t.ar x = true) (b : t.acov x k = true) : ∃ s, rf k s x ∧ t.src (t.h x) k = t.h s :=
  let ⟨s, p, _⟩ := c.readsEach x k r (Table.acov_iff.mp b)
  ⟨s, p, (match_ k s x p).2.2⟩

private def coherence : Table 4 4 where
  reads f := 2 ≤ f.val
  writes f := f.val ≤ 1
  init f := f.val == 0
  sc _ := false
  lo _ := 0
  size _ := 4
  src f _ := if f.val == 2 then 1 else 0
  put f _ := f.val
  hb f g := (f.val == 0 && g.val != 0) || (f.val == 2 && g.val == 3)
  h := id
  thread x := if x.val == 0 then 2 else if x.val == 1 then 0 else 1
  po x y := x.val == 2 && y.val == 3

-- MP with a DMB between the accesses of each thread
private def publication : Table 7 7 where
  reads f := f.val == 4 || f.val == 6
  writes f := f.val == 0 || f.val == 1 || f.val == 3
  init f := f.val == 0
  sc _ := false
  lo f := if f.val == 3 || f.val == 4 then 4 else 0
  size f := if f.val == 0 then 8 else if f.val == 2 || f.val == 5 then 0 else 4
  src f _ := if f.val == 4 then 3 else 0
  put f _ := if f.val == 0 then 0 else 1
  hb f g := (f.val == 0 && g.val != 0) ||
    (1 ≤ f.val && f.val < g.val && (g.val ≤ 3 || 4 ≤ f.val))
  h := id
  racy _ := false
  thread x := if x.val == 0 then 2 else if x.val ≤ 3 then 0 else 1
  po x y := 1 ≤ x.val && x.val < y.val && (y.val ≤ 3 || 4 ≤ x.val)
  dmb x := x.val == 2 || x.val == 5

private def aba : Table 5 5 where
  reads f := f.val == 1 || f.val == 4
  writes f := f.val != 1
  init f := f.val == 0
  sc f := f.val != 0
  lo _ := 0
  size _ := 4
  src f _ := if f.val == 1 then 0 else 3
  put f _ := if f.val == 2 then 1 else if f.val == 4 then 2 else 0
  hb f g := (f.val == 0 && g.val != 0) || (g.val == 4 && f.val < 4) || (f.val == 2 && g.val == 3)
  h := id
  thread x := if x.val == 0 then 2 else if x.val == 2 || x.val == 3 then 1 else 0
  po x y := (x.val == 1 && y.val == 4) || (x.val == 2 && y.val == 3)
  rmw x y := x.val == 1 && y.val == 4

-- 1 load-acquires eight bytes of which 4 store-releases the low four
private def width : Table 5 5 where
  reads f := f.val == 1 || f.val == 2
  writes f := f.val == 0 || 3 ≤ f.val
  init f := f.val == 0
  sc f := f.val != 0
  lo f := if f.val == 1 || f.val == 4 then 8 else 0
  size f := if f.val == 0 then 16 else if f.val == 1 then 8 else 4
  src f k := if f.val == 1 && k < 12 then 4 else 0
  put f _ := if f.val == 0 then 0 else 1
  hb f g := (f.val == 0 && g.val != 0) || (f.val == 1 && g.val == 2) || (f.val == 3 && g.val == 4)
  h := id
  thread x := if x.val == 0 then 2 else if x.val < 3 then 1 else 0
  po x y := (x.val == 1 && y.val == 2) || (x.val == 3 && y.val == 4)
  acq x := x.val == 1
  rel x := x.val == 4

-- Thread 0: STP of two words (2, 3, one Wasm store), STRB into the first (4),
-- STLR of a flag (5). Thread 1: relaxed atomic load of the flag before (1) and
-- after (6) it is set, then an eight-byte load of the data (7).
private def exchange : Table 7 8 where
  reads f := f.val == 1 || 5 ≤ f.val
  writes f := f.val == 0 || (2 ≤ f.val && f.val ≤ 4)
  init f := f.val == 0
  sc f := f.val == 1 || f.val == 4 || f.val == 5
  lo f := if f.val == 1 || f.val == 4 || f.val == 5 then 8 else 0
  size f := if f.val == 0 then 12 else if f.val == 2 || f.val == 6 then 8 else if f.val == 3 then 1 else 4
  src f k := if f.val == 1 then 0 else if f.val == 5 then 4 else if k == 0 then 3 else 2
  put f _ := if f.val == 0 then 0 else if f.val == 3 then 2 else 1
  hb f g := (f.val == 0 && g.val != 0) || (2 ≤ f.val && f.val < g.val) || (f.val == 1 && 5 ≤ g.val)
  h x := match x.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | _ => 6
  ar x := x.val == 1 || 6 ≤ x.val
  aw x := x.val == 0 || (2 ≤ x.val && x.val ≤ 5)
  ai x := x.val == 0
  racy x := x.val == 1 || x.val == 5 || x.val == 6
  alo x := if x.val == 1 || x.val == 5 || x.val == 6 then 8 else if x.val == 3 then 4 else 0
  asize x := if x.val == 0 then 12 else if x.val == 7 then 8 else if x.val == 4 then 1 else 4
  thread x := if x.val == 0 then 2 else if 2 ≤ x.val && x.val ≤ 5 then 0 else 1
  po x y := (2 ≤ x.val && x.val < y.val && y.val ≤ 5) || (x.val == 1 && 6 ≤ y.val) ||
    (x.val == 6 && y.val == 7)
  rel x := x.val == 5

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem coherence_valid : coherence.Valid := by constructor <;> decide
private theorem publication_valid : publication.Valid := by constructor <;> decide
private theorem aba_valid : aba.Valid := by constructor <;> decide
private theorem width_valid : width.Valid := by constructor <;> decide
private theorem exchange_valid : exchange.Valid := by constructor <;> decide
private theorem coherence_races : ∀ x y, ∀ k : Fin 16, coherence.clash x y k.val = true →
    coherence.near x y = true ∨ (coherence.ai x = false ∧ coherence.ai y = false ∧ coherence.racy x = true ∧
      coherence.racy y = true ∧ coherence.alo x = coherence.alo y ∧ coherence.asize x = coherence.asize y) := by
  decide
private theorem aba_races : ∀ x y, ∀ k : Fin 16, aba.clash x y k.val = true → aba.near x y = true ∨
    (aba.ai x = false ∧ aba.ai y = false ∧ aba.racy x = true ∧ aba.racy y = true ∧ aba.alo x = aba.alo y ∧
      aba.asize x = aba.asize y) := by decide
private theorem exchange_races : ∀ x y, ∀ k : Fin 16, exchange.clash x y k.val = true →
    exchange.near x y = true ∨ (exchange.ai x = false ∧ exchange.ai y = false ∧ exchange.racy x = true ∧
      exchange.racy y = true ∧ exchange.alo x = exchange.alo y ∧ exchange.asize x = exchange.asize y) := by
  decide
private theorem publication_fenced : ∀ x y, publication.po x y = true → publication.acc x = true →
    publication.acc y = true → ∃ f, publication.dmb f = true ∧ publication.po x f = true ∧
      publication.po f y = true := by decide
end

theorem needed {κ : Mapping} (s : Sound κ) (c : Class) (named : Bool) (m : marked c named) :
    κ c named = .atomic := by
  cases e : κ c named with
  | atomic => rfl
  | plain | fence =>
    exfalso
    have ⟨rf, co, k, q, _⟩ := s _ _ (coherence.arm (fun _ => c) (fun _ => named)) coherence.wasm
      (fun x _ => coherence.h x) (Table.consistent coherence_valid)
      (Table.translates coherence_valid (fun _ _ => m.1) (fun _ _ => rfl)
        (fun f _ _ => ⟨fun p => Bool.noConfusion p, fun p => by rw [e] at p; cases p⟩))
      (Table.races coherence_valid (fun _ _ => m) coherence_races) (no_rmw (fun _ _ => rfl))
    let ⟨u, p, pt⟩ := read_from k q 2 0 rfl rfl
    let ⟨v, r, rt⟩ := read_from k q 3 0 rfl rfl
    have eu : (1 : Fin 4) = u := pt
    have ev : (0 : Fin 4) = v := rt
    subst eu; subst ev
    have cov {x : Fin 4} : (coherence.arm (fun _ => c) (fun _ => named)).covers x 0 :=
      Table.acov_iff.mp rfl
    have first := k.coInit 0 0 1 rfl rfl cov cov (by decide)
    exact k.internal 0 1 (.more (b := 2) (.inr (.inl p))
      (.more (b := 3) (.inl ⟨rfl, .inl rfl, .inl rfl, cov, cov⟩)
        (.one (.inr (.inr (.inr ⟨0, r, first⟩))))))

theorem fences {κ : Mapping} (e : κ .plain false = .plain) : FenceGap κ := by
  refine ⟨_, _, publication.arm (fun _ => .plain) (fun _ => false), publication.wasm,
    fun x _ => publication.h x, Table.consistent publication_valid,
    Table.translates publication_valid (fun _ _ p => Class.noConfusion p)
      (fun _ p => (p.2.elim (fun p => p rfl) (fun p => Bool.noConfusion p)).elim)
      (fun f _ _ => ⟨fun p => Bool.noConfusion p, fun p => by rw [e] at p; cases p⟩),
    no_rmw (fun _ _ => rfl),
    fun x y p ax ay => publication_fenced x y p (Table.acc_iff.mpr ax) (Table.acc_iff.mpr ay), ?_⟩
  intro ⟨rf, co, k, q, _⟩
  let ⟨u, p, pt⟩ := read_from k q 4 4 rfl rfl
  let ⟨v, r, rt⟩ := read_from k q 6 0 rfl rfl
  have eu : (3 : Fin 7) = u := pt
  have ev : (0 : Fin 7) = v := rt
  subst eu; subst ev
  have first := k.coInit 0 0 1 rfl rfl (Table.acov_iff.mp rfl) (Table.acov_iff.mp rfl) (by decide)
  have ne : (1 : Nat) ≠ 0 := by decide
  have four : (0 : Nat) < 4 := by decide
  exact k.external 1
    (.more (b := 3) ⟨⟨.inr rfl, four⟩, ⟨.inr rfl, four⟩,
        .inr (.inr (.inr (.inr (.inl (.inl ⟨2, rfl, rfl, rfl⟩)))))⟩
      (.more (b := 4) ⟨⟨.inr rfl, four⟩, ⟨.inl rfl, four⟩, .inl (.inl ⟨⟨4, p⟩, fun e => ne e.symm⟩)⟩
        (.more (b := 6) ⟨⟨.inl rfl, four⟩, ⟨.inl rfl, four⟩,
            .inr (.inr (.inr (.inr (.inl (.inl ⟨5, rfl, rfl, rfl⟩)))))⟩
          (.one ⟨⟨.inl rfl, four⟩, ⟨.inr rfl, four⟩, .inl (.inr (.inl ⟨⟨0, 0, r, first⟩, ne⟩))⟩))))

theorem exclusives : ExclusiveGap := by
  have m : ∀ x : Fin 5, marked .exclusive false := fun _ =>
    ⟨fun p => Class.noConfusion p, .inl (fun p => Class.noConfusion p)⟩
  refine ⟨_, _, aba.arm (fun _ => .exclusive) (fun _ => false), aba.wasm, fun x _ => aba.h x,
    Table.consistent aba_valid,
    Table.translates aba_valid (fun _ _ p => Class.noConfusion p) (fun _ _ => rfl)
      (fun f _ i => ⟨fun _ => rfl, fun _ => (by decide : ∀ f : Fin 5, aba.ai f = false → aba.sc (aba.h f) = true) f i⟩),
    Table.races aba_valid (fun x _ => m x) aba_races, ?_⟩
  intro ⟨rf, co, k, q, l⟩
  let ⟨u, p, pt⟩ := read_from k q 1 0 rfl rfl
  have eu : (0 : Fin 5) = u := pt
  subst eu
  have first := k.coInit 0 0 2 rfl rfl (Table.acov_iff.mp rfl) (Table.acov_iff.mp rfl) (by decide)
  have top := (l 4 0 rfl (Table.acov_iff.mp rfl)).mpr ⟨⟨rfl, Table.cov_iff.mp rfl⟩, fun y _ =>
    (by decide : ∀ y : Fin 5, y = 4 ∨ y.val < 4) y⟩
  have ne : (0 : Nat) ≠ 1 := by decide
  rcases top.2 2 ⟨rfl, Table.acov_iff.mp rfl⟩ with e | c
  · exact absurd e (by decide)
  · exact k.atomic 1 4 2 rfl ⟨⟨0, 0, p, first⟩, ne⟩ ⟨⟨0, c⟩, fun e => ne e.symm⟩

theorem widths : WidthGap := by
  have m : ∀ x : Fin 5, marked .ordered false := fun _ =>
    ⟨fun p => Class.noConfusion p, .inl (fun p => Class.noConfusion p)⟩
  refine ⟨_, _, width.arm (fun _ => .ordered) (fun _ => false), width.wasm, fun x _ => width.h x,
    Table.consistent width_valid,
    Table.translates width_valid (fun _ _ p => Class.noConfusion p) (fun _ _ => rfl)
      (fun f _ i => ⟨fun _ => rfl, fun _ => (by decide : ∀ f : Fin 5, width.ai f = false → width.sc (width.h f) = true) f i⟩),
    no_rmw (fun _ _ => rfl), fun x y _ _ => .inr ⟨m x, m y⟩, ?_⟩
  intro ⟨rf, co, k, q, _⟩
  let ⟨u, p, pt⟩ := read_from k q 1 8 rfl rfl
  let ⟨v, r, rt⟩ := read_from k q 2 0 rfl rfl
  have eu : (4 : Fin 5) = u := pt
  have ev : (0 : Fin 5) = v := rt
  subst eu; subst ev
  have first := k.coInit 0 0 3 rfl rfl (Table.acov_iff.mp rfl) (Table.acov_iff.mp rfl) (by decide)
  have ne : (0 : Nat) ≠ 1 := by decide
  have four : (0 : Nat) < 4 := by decide
  have eight : (0 : Nat) < 8 := by decide
  exact k.external 3
    (.more (b := 4) ⟨⟨.inr rfl, four⟩, ⟨.inr rfl, four⟩,
        .inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))))⟩
      (.more (b := 1) ⟨⟨.inr rfl, four⟩, ⟨.inl rfl, eight⟩, .inl (.inl ⟨⟨8, p⟩, ne⟩)⟩
        (.more (b := 2) ⟨⟨.inl rfl, eight⟩, ⟨.inl rfl, four⟩,
            .inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨.inl rfl, rfl⟩))))))))⟩
          (.one ⟨⟨.inl rfl, four⟩, ⟨.inr rfl, four⟩, .inl (.inr (.inl ⟨⟨0, 0, r, first⟩, fun e => ne e.symm⟩))⟩))))

private def one5 (x : Fin 8) : Class := if x.val == 5 then .ordered else .plain

theorem witness : Witness chosen := by
  have mark : ∀ x : Fin 8, marked (one5 x) (x.val == 1 || x.val == 6) ↔ exchange.racy x = true := by
    intro x
    show marked (if x.val == 5 then .ordered else .plain) (x.val == 1 || x.val == 6) ↔
      (x.val == 1 || x.val == 5 || x.val == 6) = true
    cases x.val == 5 <;> cases x.val == 1 <;> cases x.val == 6
    · exact ⟨fun q => (q.2.elim (fun q => q rfl) (fun q => Bool.noConfusion q)).elim, fun q => Bool.noConfusion q⟩
    all_goals first
      | exact ⟨fun _ => rfl, fun _ => ⟨fun q => Class.noConfusion q, .inr rfl⟩⟩
      | exact ⟨fun _ => rfl, fun _ => ⟨fun q => Class.noConfusion q, .inl (fun q => Class.noConfusion q)⟩⟩
  have kinds : ∀ x : Fin 8, exchange.ai x = false → exchange.sc (exchange.h x) = exchange.racy x := by decide
  refine ⟨_, _, exchange.arm one5 (fun x => x.val == 1 || x.val == 6), exchange.wasm,
    fun x _ => exchange.h x, Table.consistent exchange_valid,
    Table.translates exchange_valid
      (fun f _ q => by unfold one5 at q; cases e : (f.val == 5) <;> simp [e] at q)
      (fun x q => (mark x).mp q) (fun x _ i => ?_),
    Table.races exchange_valid (fun x q => (mark x).mpr q) exchange_races, no_rmw (fun _ _ => rfl),
    ⟨1, 5, 8, ⟨by decide, .inl rfl, .inr rfl, .inr rfl, Table.acov_iff.mp rfl, Table.acov_iff.mp rfl⟩,
      show (1 : Nat) ≠ 0 by decide, fun q => Bool.noConfusion ((Table.near_iff (t := exchange)).mpr q)⟩,
    ⟨4, 7, 0, ⟨by decide, .inr rfl, .inl rfl, .inl rfl, Table.acov_iff.mp rfl, Table.acov_iff.mp rfl⟩,
      show (0 : Nat) ≠ 1 by decide, fun q => Bool.noConfusion q,
      fun q => absurd (show (1 : Nat) = 8 from q.2) (by decide), rfl⟩,
    ⟨7, 0, 1, 3, 2, rfl, Table.acov_iff.mp rfl, Table.acov_iff.mp rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      by decide⟩,
    ⟨2, 3, 0, 4, by decide, rfl, rfl, Table.acov_iff.mp rfl, Table.acov_iff.mp rfl, rfl⟩⟩
  rw [kinds x i, ← mark x]
  show marked (if x.val == 5 then .ordered else .plain) (x.val == 1 || x.val == 6) ↔
    chosen (if x.val == 5 then .ordered else .plain) (x.val == 1 || x.val == 6) = .atomic
  cases x.val == 5 <;> cases (x.val == 1 || x.val == 6)
  · exact ⟨fun q => (q.2.elim (fun q => q rfl) (fun q => Bool.noConfusion q)).elim,
      fun q => Kind.noConfusion q⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨fun q => Class.noConfusion q, .inr rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨fun q => Class.noConfusion q, .inl (fun q => Class.noConfusion q)⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨fun q => Class.noConfusion q, .inr rfl⟩⟩

theorem exact_mapping (κ : Mapping) :
    Sound κ ↔ ∀ c named, marked c named → κ c named = .atomic :=
  ⟨fun s c named m => needed s c named m, sound⟩


section Program
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private abbrev Word := BitVec 64
private noncomputable def word (x : Word) : Val := .scalar ⟨.i64, false, bvZeroExtend 128 x⟩
private def masked (x : Word) (m : Nat) : Word := Anneal.BitVec.and x (BitVec.ofNat 64 m)
private noncomputable def hit (x : Word) (m c : Nat) : Bool :=
  decodeScalar ⟨.i64, false, bvZeroExtend 128 (masked x m)⟩ == Int.ofNat c

private theorem hit_field (x : Word) (m c : Nat) (small : m < 2 ^ 64) : hit x m c = field x m c := by
  have value : (masked x m).toNat = Nat.land x.toNat m := by
    change Nat.land x.toNat (BitVec.ofNat 64 m).toNat = _
    rw [show (BitVec.ofNat 64 m).toNat = m from Nat.mod_eq_of_lt small]
  have decode : decodeScalar ⟨.i64, false, bvZeroExtend 128 (masked x m)⟩ = Int.ofNat (Nat.land x.toNat m) := by
    change Int.ofNat (truncateBits .i64 (bvZeroExtend 128 (masked x m))).toNat = _
    rw [truncateBits_i64_bvZeroExtend, bvZeroExtend_128_toNat, value]
  unfold hit field
  rw [decode]
  cases h : decide (Nat.land x.toNat m = c) with
  | true => rw [beq_iff_eq, of_decide_eq_true h]
  | false =>
    cases b : (Int.ofNat (Nat.land x.toNat m) == Int.ofNat c) with
    | false => rfl
    | true => exact absurd (Int.ofNat.inj (beq_iff_eq.mp b)) (of_decide_eq_false h)

private theorem narrow {x : Word} {m c : Nat} (p : field x m c = true) (n : Nat) :
    Nat.land x.toNat (Nat.land m n) = Nat.land c n := by
  have q : Nat.land x.toNat m = c := of_decide_eq_true p
  rw [← q]
  exact (Anneal.NatBitwise.land_assoc x.toNat m n).symm

private theorem implies {x : Word} {m c n v : Nat} (p : field x m c = true)
    (k : Nat.land m n = n) (d : Nat.land c n = v) : field x n v = true := by
  have q := narrow p n
  rw [k, d] at q
  exact decide_eq_true q

private theorem excludes {x : Word} {m c n v : Nat} (p : field x m c = true)
    (k : Nat.land m n = n) (d : Nat.land c n ≠ v) : field x n v = false := by
  have q := narrow p n
  rw [k] at q
  exact decide_eq_false (fun e => d (q.symm.trans e))

private noncomputable def ordered (x : Word) (named : Bool) : Bool :=
  ((hit x 0x3f000000 0x08000000 || hit x 0x3f200c00 0x38200000) || hit x 0x3f200c00 0x19000000) || named
private noncomputable def barrier (x : Word) : Bool := hit x 0xfffff0df 0xd503309f

private theorem classes (x : Word) (named : Bool) :
    chosen (classOf x) named = kindOf (ordered x named) (barrier x) := by
  unfold ordered barrier classOf
  rw [hit_field _ _ _ (by decide), hit_field _ _ _ (by decide), hit_field _ _ _ (by decide),
    hit_field _ _ _ (by decide)]
  have a1 : field x 0x3fa00000 0x08000000 = true → field x 0x3f000000 0x08000000 = true :=
    fun p => implies p (by decide) (by decide)
  have a2 : field x 0xbfa00000 0x88200000 = true → field x 0x3f000000 0x08000000 = true :=
    fun p => implies p (by decide) (by decide)
  have a3 : field x 0x3fa00000 0x08800000 = true → field x 0x3f000000 0x08000000 = true :=
    fun p => implies p (by decide) (by decide)
  have a4 : field x 0x3f20fc00 0x3820c000 = true → field x 0x3f200c00 0x38200000 = true :=
    fun p => implies p (by decide) (by decide)
  have b1 : field x 0xfffff0df 0xd503309f = true → field x 0x3f000000 0x08000000 = false :=
    fun p => excludes p (by decide) (by decide)
  have b2 : field x 0xfffff0df 0xd503309f = true → field x 0x3f200c00 0x38200000 = false := by
    intro p
    cases h : field x 0x3f200c00 0x38200000 with
    | false => rfl
    | true =>
      have r := narrow (implies h (n := 0x3f200000) (v := 0x38200000) (by decide) (by decide)) 0x3f200000
      have s := narrow p 0x3f200000
      exact absurd (r.symm.trans s) (by decide)
  have b3 : field x 0xfffff0df 0xd503309f = true → field x 0x3f200c00 0x19000000 = false := by
    intro p
    cases h : field x 0x3f200c00 0x19000000 with
    | false => rfl
    | true =>
      have r := narrow (implies h (n := 0x3f200000) (v := 0x19000000) (by decide) (by decide)) 0x3f200000
      have s := narrow p 0x3f200000
      exact absurd (r.symm.trans s) (by decide)
  generalize field x 0x3fa00000 0x08000000 = e1 at *
  generalize field x 0xbfa00000 0x88200000 = e2 at *
  generalize field x 0x3fa00000 0x08800000 = o1 at *
  generalize field x 0x3f000000 0x08000000 = r1 at *
  generalize field x 0x3f20fc00 0x3820c000 = o2 at *
  generalize field x 0x3f200c00 0x38200000 = r2 at *
  generalize field x 0x3f200c00 0x19000000 = o3 at *
  generalize field x 0xfffff0df 0xd503309f = f at *
  cases f with
  | true =>
    have r := b1 rfl; have s := b2 rfl; have t := b3 rfl
    subst r; subst s; subst t
    cases e1 with
    | true => exact Bool.noConfusion (a1 rfl)
    | false => cases e2 with
      | true => exact Bool.noConfusion (a2 rfl)
      | false => cases o1 with
        | true => exact Bool.noConfusion (a3 rfl)
        | false => cases o2 with
          | true => exact Bool.noConfusion (a4 rfl)
          | false => cases named <;> rfl
  | false =>
    cases r1 with
    | true => cases e1 <;> cases e2 <;> cases o1 <;> rfl
    | false =>
      cases e1 with
      | true => exact Bool.noConfusion (a1 rfl)
      | false => cases e2 with
        | true => exact Bool.noConfusion (a2 rfl)
        | false => cases o1 with
          | true => exact Bool.noConfusion (a3 rfl)
          | false => cases r2 with
            | true => cases o2 <;> rfl
            | false => cases o2 with
              | true => exact Bool.noConfusion (a4 rfl)
              | false => cases o3 <;> cases named <;> rfl

private theorem runOrdered (x : Word) (named : Bool) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [word x, .bool named] 0 Captured.body_0.locals))
      (.bool (ordered x named)) := by
  let v := fun a => LocalSlot.immediate (some (word a))
  let b := fun a => LocalSlot.immediate (some (.bool a))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let state := fun i slots => mkState 0 i ([u, v x, b named] ++ slots)
  let m1 := masked x 0x3f000000
  let m2 := masked x 0x3f200c00
  let p := hit x 0x3f000000 0x08000000
  let q := hit x 0x3f200c00 0x38200000
  let r := hit x 0x3f200c00 0x19000000
  refine .next (next := state 1 [u,d,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 2 [u,u,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 3 [u,u,u,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 4 [u,u,u,u,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 5 [u,u,u,u,u,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 6 [u,u,u,u,v x,d,d,d,d,d,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 7 [u,u,u,v m1,u,d,d,d,d,d,d,d]) (step_u64And x (BitVec.ofNat 64 0x3f000000) rfl rfl) ?_
  refine .next (next := state 8 [u,u,u,v m1,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 9 [u,u,b p,u,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 10 [u,u,b p,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 11 [u,u,b p,d,d,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 12 [u,u,b p,d,d,u,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 13 [u,u,b p,d,d,u,u,u,d,d,d,d]) rfl ?_
  refine .next (next := state 14 [u,u,b p,d,d,u,u,v x,d,d,d,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 15 [u,u,b p,d,d,u,v m2,u,d,d,d,d]) (step_u64And x (BitVec.ofNat 64 0x3f200c00) rfl rfl) ?_
  refine .next (next := state 16 [u,u,b p,d,d,u,v m2,d,d,d,d,d]) rfl ?_
  refine .next (next := state 17 [u,u,b p,d,d,b q,u,d,d,d,d,d]) rfl ?_
  refine .next (next := state 18 [u,u,b p,d,d,b q,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 19 [u,b (p || q),u,d,d,u,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 20 [u,b (p || q),u,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 21 [u,b (p || q),d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 22 [u,b (p || q),d,d,d,d,d,d,u,d,d,d]) rfl ?_
  refine .next (next := state 23 [u,b (p || q),d,d,d,d,d,d,u,u,d,d]) rfl ?_
  refine .next (next := state 24 [u,b (p || q),d,d,d,d,d,d,u,u,u,d]) rfl ?_
  refine .next (next := state 25 [u,b (p || q),d,d,d,d,d,d,u,u,v x,d]) (step_u64Use x rfl rfl) ?_
  refine .next (next := state 26 [u,b (p || q),d,d,d,d,d,d,u,v m2,u,d]) (step_u64And x (BitVec.ofNat 64 0x3f200c00) rfl rfl) ?_
  refine .next (next := state 27 [u,b (p || q),d,d,d,d,d,d,u,v m2,d,d]) rfl ?_
  refine .next (next := state 28 [u,b (p || q),d,d,d,d,d,d,b r,u,d,d]) rfl ?_
  refine .next (next := state 29 [u,b (p || q),d,d,d,d,d,d,b r,d,d,d]) rfl ?_
  refine .next (next := state 30 [b ((p || q) || r),u,d,d,d,d,d,d,u,d,d,d]) rfl ?_
  refine .next (next := state 31 [b ((p || q) || r),u,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 32 [b ((p || q) || r),d,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  refine .next (next := state 33 [b ((p || q) || r),d,d,d,d,d,d,d,d,d,d,u]) rfl ?_
  refine .next (next := state 34 [b ((p || q) || r),d,d,d,d,d,d,d,d,d,d,b named]) rfl ?_
  let done := fun i slots => mkState 0 i ([b (ordered x named), v x, b named] ++ slots)
  refine .next (next := done 35 [u,d,d,d,d,d,d,d,d,d,d,u]) rfl ?_
  refine .next (next := done 36 [u,d,d,d,d,d,d,d,d,d,d,d]) rfl ?_
  exact .next (next := done 37 [d,d,d,d,d,d,d,d,d,d,d,d]) rfl (.ret rfl)

private theorem runBarrier (x : Word) :
    Executes Captured.body_1
      (mkState 0 0 (initLocalsLoop Captured.body_1 [word x] 0 Captured.body_1.locals))
      (.bool (barrier x)) := by
  let v := fun a => LocalSlot.immediate (some (word a))
  let b := LocalSlot.immediate (some (.bool (barrier x)))
  let u := LocalSlot.immediate none
  let d := LocalSlot.dead
  let m := masked x 0xfffff0df
  refine .next (next := mkState 0 1 [u,v x,u,d]) rfl ?_
  refine .next (next := mkState 0 2 [u,v x,u,u]) rfl ?_
  refine .next (next := mkState 0 3 [u,v x,u,v x]) (step_u64Use x rfl rfl) ?_
  refine .next (next := mkState 0 4 [u,v x,v m,u]) (step_u64And x (BitVec.ofNat 64 0xfffff0df) rfl rfl) ?_
  refine .next (next := mkState 0 5 [u,v x,v m,d]) rfl ?_
  refine .next (next := mkState 0 6 [b,v x,u,d]) rfl ?_
  exact .next (next := mkState 0 7 [b,v x,d,d]) rfl (.ret rfl)

private theorem marks (c : Class) (named : Bool) (m : marked c named) : chosen c named = .atomic := by
  cases c with
  | plain => cases named with
    | true => rfl
    | false => exact (m.2.elim (fun p => p rfl) (fun p => Bool.noConfusion p)).elim
  | fence => exact (m.1 rfl).elim
  | ordered | exclusive | rmw => rfl

private theorem as_word {v : Val} (h : checkVal v (.int .i64 false) = true) : ∃ x : Word, v = word x := by
  let ⟨b, eq, ht⟩ := checkVal_int_iff.mp h
  subst eq
  exact ⟨bvExtractLsb 63 0 b, congrArg (fun bits => Val.scalar ⟨.i64, false, bits⟩) ht.symm⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, sound marks, exact_mapping, fun _ e => fences e, exclusives, widths, witness⟩
  · intro id body found
    cases id with
    | succ n =>
      cases n with
      | succ _ => cases found
      | zero =>
        injection found with hb
        subst body
        refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
        change checkArgsMatch vs [.int .i64 false] = true at valid
        let ⟨x, xs, h, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
        subst h
        let ⟨a, h⟩ := as_word hx
        subst h
        rw [checkArgsMatch_nil_iff.mp tx]
        exact executes_safe (runBarrier a)
    | zero =>
      injection found with hb
      subst body
      refine bodyVerified_of_safe rfl rfl (fun vs valid _ => ?_)
      change checkArgsMatch vs [.int .i64 false, .bool] = true at valid
      let ⟨x, xs, h1, hx, tx⟩ := checkArgsMatch_cons_iff.mp valid
      let ⟨y, ys, h2, hy, ty⟩ := checkArgsMatch_cons_iff.mp tx
      subst h1; subst h2
      let ⟨a, h3⟩ := as_word hx
      let ⟨n, h4⟩ := checkVal_bool_iff.mp hy
      subst h3; subst h4
      rw [checkArgsMatch_nil_iff.mp ty]
      exact executes_safe (runOrdered a n)
  · intro x named
    refine ⟨ordered x named, barrier x, classes x named,
      behavior_of_returns rfl rfl ?_ (executes_returns (runOrdered x named)),
      behavior_of_returns rfl rfl ?_ (executes_returns (runBarrier x))⟩
    · change checkArgsMatch [word x, .bool named] [.int .i64 false, .bool] = true
      refine checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x, ?_⟩
      exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_bool_iff.mpr ⟨named, rfl⟩, rfl⟩
    · change checkArgsMatch [word x] [.int .i64 false] = true
      exact checkArgsMatch_cons_iff.mpr ⟨_, _, rfl, checkVal_u64_bvZeroExtend x, rfl⟩

end Program
end Proof
