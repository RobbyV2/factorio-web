prelude
import Expected
import Accessed
import Spec
import Twin
import Linked
import Partition
import Swap
import Insert
import Linear
noncomputable section
open Rt
namespace EmptyProof
attribute [local irreducible] add32 add64

section
/-! Bytes that are zero, and stores of zeros to them -/
def Zero (m : Mem) (a : U64) (n : Nat) : Prop := ∀ p : U64, (p - a).toNat < n → m.byte p = 0#8

theorem put_zero {m : Mem} {a : U64} {n w : Nat} (h : Zero m a n) : put m a n 0#w = m := by
  obtain ⟨byte, pages⟩ := m
  simp only [put, Mem.mk.injEq, and_true]
  funext p; split
  · rename_i g; rw [show byte p = 0#8 from h p g]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  · rfl
theorem Zero.sub {m : Mem} {a b : U64} {n k : Nat} (h : Zero m a n) (hk : (b - a).toNat + k ≤ n) : Zero m b k := fun p g => h p (by bv_omega)
theorem Zero.far {m : Mem} {a b : U64} {n k w : Nat} {v : BitVec w} (h : Zero m a n) (g : Apart a n b k) : Zero (put m b k v) a n := fun p q => by
  rw [byte_put_far (by obtain ⟨x, y⟩ := g; bv_omega)]; exact h p q
theorem Zero.new {m : Mem} {a : U64} {n w : Nat} : Zero (put m a n 0#w) a n := fun p q => by
  rw [byte_put q]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
theorem Zero.b {m : Mem} {a : U64} {n : Nat} (h : Zero m a n) (i : U64) (hi : i.toNat < n) : m.byte (a + i) = 0#8 := h _ (by rw [show a + i - a = i by bv_omega]; exact hi)
theorem Zero.z8 {m : Mem} {a : U64} (h : Zero m a 1) : ld8 m a = 0#8 := h a (by simp)
theorem Zero.z16 {m : Mem} {a : U64} (h : Zero m a 2) : ld16 m a = 0#16 := by
  unfold ld16; rw [h.b 1 (by decide), h a (by simp)]; rfl
theorem Zero.z32 {m : Mem} {a : U64} (h : Zero m a 4) : ld32 m a = 0#32 := by
  unfold ld32; rw [h.b 1 (by decide), h.b 2 (by decide), h.b 3 (by decide), h a (by simp)]; rfl
theorem Zero.z64 {m : Mem} {a : U64} (h : Zero m a 8) : ld64 m a = 0#64 := by
  unfold ld64; rw [h.b 1 (by decide), h.b 2 (by decide), h.b 3 (by decide), h.b 4 (by decide), h.b 5 (by decide), h.b 6 (by decide), h.b 7 (by decide), h a (by simp)]; rfl
theorem of_ld64 {m : Mem} {a : U64} (h : ld64 m a = 0#64) : Zero m a 8 := fun p g => by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := ld64_bit m a (p - a).toNat i g hi
  rw [show a + BitVec.ofNat 64 (p - a).toNat = p by bv_omega] at this
  rw [← this, h]; simp
theorem of_ld16 {m : Mem} {a : U64} (h : ld16 m a = 0#16) : Zero m a 2 := fun p g => by
  have o : p = a + 1 ∨ p = a := by bv_omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases o with e | e <;> subst e
  · have q : (ld16 m a).getLsbD (i + 8) = false := by rw [h]; simp
    simp only [ld16, BitVec.getLsbD_append] at q
    rw [if_neg (by omega), Nat.add_sub_cancel] at q; rw [q]; simp
  · have q : (ld16 m p).getLsbD i = false := by rw [h]; simp
    simp only [ld16, BitVec.getLsbD_append] at q
    rw [if_pos hi] at q; rw [q]; simp
theorem wide16 {x : U16} (h : x.setWidth 64 = 0#64) : x = 0#16 := by have := congrArg (BitVec.setWidth 16) h; simpa using this
theorem Zero.join {m : Mem} {a : U64} {k n : Nat} (h : Zero m a k) (g : Zero m (a + BitVec.ofNat 64 k) n) (l : k + n < 2 ^ 64) : Zero m a (k + n) := fun p q => by
  by_cases c : (p - a).toNat < k
  · exact h p c
  · exact g p (by bv_omega)

/-! std::swap of two empty stacks: only its frame changes. -/
section
variable (c : Ctx) (m : Mem)
abbrev S : U64 := c.sp - 0x30#64
def pairs : Mem := put m (S c + 0x20) 16 (of64 c.x29 c.x30)
def F : Mem := put (pairs c m) (S c + 0x8) 24 0#192
def swapR (c : Ctx) : Swap.R :=
  { sp := S c, x0 := c.x0, x1 := c.x1, x29 := S c + 0x20#64
    x19 := c.x19, x20 := c.x20, x21 := c.x21, x22 := c.x22, x23 := c.x23
    x24 := c.x24, x25 := c.x25, x26 := c.x26, x27 := c.x27, x28 := c.x28
    v8 := c.v8, v9 := c.v9, v10 := c.v10, v11 := c.v11, v12 := c.v12, v13 := c.v13, v14 := c.v14, v15 := c.v15 }
structure Clear : Prop where
  a : Zero m c.x0 16
  b : Zero m c.x1 16
  a' : Apart c.x0 16 (S c) 48
  b' : Apart c.x1 16 (S c) 48
  s : ∀ k n, 0 < n → k + n ≤ 48 → inside m (S c) k n = true
  ia : ∀ k n, 0 < n → k + n ≤ 16 → inside m c.x0 k n = true
  ib : ∀ k n, 0 < n → k + n ≤ 16 → inside m c.x1 k n = true
  sa : at' (S c) = S c
  aa : at' c.x0 = c.x0
  ab : at' c.x1 = c.x1
end
theorem part {b : U64} {s : U64} {n k : Nat} {o : U64} (h : Apart b 16 s 48) (hk : o.toNat + k ≤ 48) (hn : n ≤ 16) : Apart b n (s + o) k := by
  obtain ⟨x, y⟩ := h; constructor <;> bv_omega
theorem Zero.at16 {m : Mem} {a : U64} (h : Zero m a 16) (o : U64) (k : Nat) (g : o.toNat + k ≤ 16) : Zero m (a + o) k := h.sub (by rw [show a + o - a = o by bv_omega]; exact g)
theorem frame_eq (c : Ctx) (m : Mem) : put (put (put (put (put (put (pairs c m) (S c + 0x8) 4 0#32) (S c + 0xc) 2 0#16) (S c + 0xe) 1 0#8) (S c + 0xf) 1 0#8) (S c + 0x10) 8 0#64) (S c + 0x18) 8 0#64 = F c m := by
  unfold F
  have z {w : Nat} (i : Nat) : (0#w).extractLsb' i 8 = 0#8 := by apply BitVec.eq_of_getLsbD_eq; intro j hj; simp
  generalize S c = s
  simp only [put, Mem.mk.injEq, and_true, z]
  funext p
  have w1 := within p s 0x8 4 (by decide); have w2 := within p s 0xc 2 (by decide); have w3 := within p s 0xe 1 (by decide)
  have w4 := within p s 0xf 1 (by decide); have w5 := within p s 0x10 8 (by decide); have w6 := within p s 0x18 8 (by decide); have w7 := within p s 0x8 24 (by decide)
  simp only [show (0x8 : U64).toNat = 8 from rfl, show (0xc : U64).toNat = 12 from rfl, show (0xe : U64).toNat = 14 from rfl, show (0xf : U64).toNat = 15 from rfl,
    show (0x10 : U64).toNat = 16 from rfl, show (0x18 : U64).toNat = 24 from rfl] at w1 w2 w3 w4 w5 w6 w7
  simp only [w1, w2, w3, w4, w5, w6, w7]
  generalize (p - s).toNat = t
  by_cases g : 8 ≤ t ∧ t < 8 + 24
  · rw [if_pos g]; repeat' split
    all_goals first | rfl | (exfalso; omega)
  · rw [if_neg g, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

variable {c : Ctx} {m : Mem} (h : Clear c m)
include h
theorem za0 : Zero (pairs c m) c.x0 16 := h.a.far (part h.a' (by decide) (by decide))
theorem za : Zero (F c m) c.x0 16 := (za0 h).far (part h.a' (by decide) (by decide))
theorem zb : Zero (F c m) c.x1 16 := (h.b.far (part h.b' (by decide) (by decide))).far (part h.b' (by decide) (by decide))
theorem zs (o : U64) (k : Nat) (g : 8 ≤ o.toNat ∧ o.toNat + k ≤ 32) : Zero (F c m) (S c + o) k := Zero.new.sub (by have := g; bv_omega)

theorem swap_entry : Swap.Old.entry c m = .goto .L48 ⟨c, F c m, swapR c⟩ := by
  have p {w : Nat} (x : Mem) (a : U64) (n : Nat) (v : BitVec w) (b : U64) (k j : Nat) : inside (put x a n v) b k j = inside x b k j := rfl
  have p0 (b : U64) (k j : Nat) : inside (pairs c m) b k j = inside m b k j := rfl
  have p1 (b : U64) (k j : Nat) : inside (F c m) b k j = inside m b k j := rfl
  have z := za0 h
  have l0 : ld32 (pairs c m) c.x0 = 0#32 := (z.sub (b := c.x0) (by simp)).z32
  have l1 : ld16 (pairs c m) (c.x0 + 0x4) = 0#16 := (z.at16 0x4 2 (by decide)).z16
  have l2 : ld8 (pairs c m) (c.x0 + 0x6) = 0#8 := (z.at16 0x6 1 (by decide)).z8
  have l3 : ld8 (pairs c m) (c.x0 + 0x7) = 0#8 := (z.at16 0x7 1 (by decide)).z8
  have l4 : ld64 (pairs c m) (c.x0 + 0x8) = 0#64 := (z.at16 0x8 8 (by decide)).z64
  have s0 : put (pairs c m) c.x0 4 0#32 = pairs c m := put_zero (z.sub (b := c.x0) (by simp))
  have s1 : put (pairs c m) (c.x0 + 0x4) 4 0#32 = pairs c m := put_zero (z.at16 0x4 4 (by decide))
  have s2 : put (F c m) (c.x0 + 0x8) 8 0#64 = F c m := put_zero ((za h).at16 0x8 8 (by decide))
  have q : put m (c.sp - 0x30#64 + 0x20) 16 (of64 c.x29 c.x30) = pairs c m := rfl
  have fe := frame_eq c m
  have w1 : ((0#32).setWidth 64).setWidth 32 = 0#32 := rfl
  have w2 : (((0#16).setWidth 32).setWidth 64) = 0#64 := rfl
  have w3 : (((0#8).setWidth 32).setWidth 64) = 0#64 := rfl
  have w4 : (((0#64).setWidth 32).setWidth 16) = 0#16 := rfl
  have w5 : (((0#64).setWidth 32).setWidth 8) = 0#8 := rfl
  have w0 : (0#32).setWidth 64 = 0#64 := rfl
  have w6 : (0#64).setWidth 32 = 0#32 := rfl
  have hs := h.s; have ha := h.ia; have sa := h.sa
  unfold Swap.Old.entry; dsimp only
  simp only [st128, st64, st32, st16, st8, p, p0, p1, q, sa, h.aa, lane_of64_0, lane_of64_1, hs 32 16 (by decide) (by decide), hs 8 4 (by decide) (by decide), hs 12 2 (by decide) (by decide), hs 14 1 (by decide) (by decide), hs 15 1 (by decide) (by decide),
    hs 16 8 (by decide) (by decide), hs 24 8 (by decide) (by decide), ha 0 4 (by decide) (by decide), ha 4 2 (by decide) (by decide), ha 6 1 (by decide) (by decide), ha 7 1 (by decide) (by decide), ha 8 8 (by decide) (by decide), ha 4 4 (by decide) (by decide),
    Bool.not_true, Bool.false_eq_true, ite_false, l0, l1, l2, l3, l4, w0, w1, w2, w3, w4, w5, w6]
  rw [show S c = c.sp - 0x30#64 from rfl] at *
  simp only [show (0#32).setWidth 16 = 0#16 from rfl, show (0#32).setWidth 8 = 0#8 from rfl, fe, s0, s1, s2, bne_self_eq_false, Bool.not_false, ite_true]
  rfl
theorem swap_48 (r : Swap.R) (h0 : r.x0 = c.x0) (h1 : r.x1 = c.x1) : Swap.Old.L48 ⟨c, F c m, r⟩ = .goto .L9c ⟨c, F c m, { r with x8 := 0#64, x14 := 0#64 }⟩ := by
  have p1 (b : U64) (k j : Nat) : inside (F c m) b k j = inside m b k j := rfl
  have a := za h; have b := zb h
  have w0 : (0#32).setWidth 64 = 0#64 := rfl
  have w1 : (0#64).setWidth 32 = 0#32 := rfl
  have w2 : (((0#16).setWidth 32).setWidth 64) = 0#64 := rfl
  have w3 : (((0#8).setWidth 32).setWidth 64) = 0#64 := rfl
  have w4 : (0#32).setWidth 16 = 0#16 := rfl
  have w5 : (0#32).setWidth 8 = 0#8 := rfl
  have ha := h.ia; have hb := h.ib
  unfold Swap.Old.L48; dsimp only; rw [h0, h1]
  simp only [st64, st32, st16, st8, p1, h.aa, h.ab, ha 0 4 (by decide) (by decide), ha 4 2 (by decide) (by decide), ha 6 1 (by decide) (by decide), ha 7 1 (by decide) (by decide), ha 8 8 (by decide) (by decide),
    hb 0 4 (by decide) (by decide), hb 4 2 (by decide) (by decide), hb 6 1 (by decide) (by decide), hb 7 1 (by decide) (by decide), hb 8 8 (by decide) (by decide), Bool.not_true, Bool.false_eq_true, ite_false,
    (b.sub (b := c.x1) (k := 4) (by simp)).z32, (b.at16 0x4 2 (by decide)).z16, (b.at16 0x6 1 (by decide)).z8, (b.at16 0x7 1 (by decide)).z8, (b.at16 0x8 8 (by decide)).z64,
    (a.at16 0x6 1 (by decide)).z8, (a.at16 0x7 1 (by decide)).z8, (a.at16 0x8 8 (by decide)).z64, w0, w1, w2, w3, w4, w5,
    put_zero (w := 32) (a.sub (b := c.x0) (k := 4) (by simp)), put_zero (w := 32) (b.sub (b := c.x1) (k := 4) (by simp)), put_zero (w := 16) (a.at16 0x4 2 (by decide)), put_zero (w := 16) (b.at16 0x4 2 (by decide)),
    put_zero (w := 8) (a.at16 0x6 1 (by decide)), put_zero (w := 8) (b.at16 0x6 1 (by decide)), put_zero (w := 8) (a.at16 0x7 1 (by decide)), put_zero (w := 8) (b.at16 0x7 1 (by decide)),
    put_zero (w := 64) (a.at16 0x8 8 (by decide)), put_zero (w := 64) (b.at16 0x8 8 (by decide)), bne_self_eq_false, Bool.not_false, ite_true]
theorem swap_a4 (r : Swap.R) (h1 : r.x1 = c.x1) (hs : r.sp = S c) (z9 : r.x9 = 0#64) (z10 : r.x10 = 0#64) (z11 : r.x11 = 0#64) (z12 : r.x12 = 0#64) (z13 : r.x13 = 0#64) (z8 : r.x8 = 0#64) :
    Swap.Old.La4 ⟨c, F c m, r⟩ = .goto .Lcc ⟨c, F c m, { r with x14 := 0#64, x15 := 0#64 }⟩ := by
  have p1 (b : U64) (k j : Nat) : inside (F c m) b k j = inside m b k j := rfl
  have b := zb h
  have w0 : (0#32).setWidth 64 = 0#64 := rfl
  have w1 : (0#64).setWidth 32 = 0#32 := rfl
  have w4 : (0#32).setWidth 16 = 0#16 := rfl
  have w5 : (0#32).setWidth 8 = 0#8 := rfl
  have hb := h.ib; have hS := h.s
  unfold Swap.Old.La4; dsimp only; rw [h1, hs, z9, z10, z11, z12, z13, z8]
  simp only [st64, st32, st16, st8, p1, h.sa, h.ab, hb 0 4 (by decide) (by decide), hb 4 4 (by decide) (by decide), hb 4 2 (by decide) (by decide), hb 6 1 (by decide) (by decide), hb 7 1 (by decide) (by decide), hb 8 8 (by decide) (by decide),
    hS 8 4 (by decide) (by decide), hS 12 4 (by decide) (by decide), hS 16 8 (by decide) (by decide), Bool.not_true, Bool.false_eq_true, ite_false,
    (b.sub (b := c.x1) (k := 4) (by simp)).z32, (b.at16 0x4 4 (by decide)).z32, w0, w1, w4, w5,
    put_zero (w := 32) (b.sub (b := c.x1) (k := 4) (by simp)), put_zero (w := 16) (b.at16 0x4 2 (by decide)), put_zero (w := 8) (b.at16 0x6 1 (by decide)), put_zero (w := 8) (b.at16 0x7 1 (by decide)),
    put_zero (w := 64) (b.at16 0x8 8 (by decide)), put_zero (w := 32) (zs h 0x8 4 (by decide)), put_zero (w := 32) (zs h 0xc 4 (by decide)), put_zero (w := 64) (zs h 0x10 8 (by decide)), bne_self_eq_false, Bool.not_false, ite_true]

-- the whole call
def swapped (c : Ctx) : Ctx := { c with x8 := 0#64, x9 := 0#64, x10 := 0#64, x11 := 0#64, x12 := 0#64, x13 := 0#64, x14 := 0#64, x15 := 0#64 }
theorem swap_e8 (r : Swap.R) (hs : r.sp = S c) : Swap.Old.Le8 ⟨swapped c, F c m, r⟩ = .ret (swapped c) (F c m) 0 := by
  have l : ld128 (F c m) (S c + 0x20) = of64 c.x29 c.x30 := (ld128_far (by apart)).trans ld128_put
  have p1 (b : U64) (k j : Nat) : inside (F c m) b k j = inside m b k j := rfl
  have back : S c + 0x30#64 = c.sp := by show c.sp - 0x30#64 + 0x30#64 = c.sp; bv_omega
  unfold Swap.Old.Le8; dsimp only; rw [hs]
  simp only [p1, h.sa, h.s 32 16 (by decide) (by decide), Bool.not_true, Bool.false_eq_true, ite_false, l, lane_of64_0, lane_of64_1, back]
  rfl
theorem swap {σ : Type} {call : World σ} (is : Is call 0x27064b4 Swap.Old.step Swap.Old.entry) (w : σ) :
    call w (.guest 0x27064b4) c m = .ret w (swapped c) (F c m) 0 := by
  have r : Runs call Swap.Old.step (Swap.Old.entry c m) w (.ret w (swapped c) (F c m) 0) := by
    refine Runs.eval (l := .L48) (by rw [swap_entry h]; rfl) ?_
    refine Runs.eval (l := .L9c) (by show (Swap.Old.L48 _).eval call w = _; rw [swap_48 h _ rfl rfl]; rfl) ?_
    refine Runs.eval (l := .La4) (s := ⟨c, F c m, swapR c⟩) (by show (Swap.Old.L9c _).eval call w = _; rfl) ?_
    refine Runs.eval (l := .Lcc) (by show (Swap.Old.La4 _).eval call w = _; rw [swap_a4 h _ rfl rfl rfl rfl rfl rfl rfl rfl]; rfl) ?_
    refine Runs.eval (l := .Le8) (s := ⟨swapped c, F c m, swapR c⟩) (by show (Swap.Old.Lcc _).eval call w = _; rfl) ?_
    exact Runs.now (by show (Swap.Old.Le8 _).eval call w = _; rw [swap_e8 h _ rfl]; rfl)
  have r := is w c m _ r
  simp only [Step.eval, Sum.inr.injEq] at r
  revert r
  cases call w (.guest 0x27064b4) c m <;> simp only [Answer.final, reduceCtorEq, false_implies, Final.ret.injEq, and_imp]
  rintro rfl rfl rfl rfl; rfl
end

-- These are C locals. The context of every call, including all register slots, is compared in full.
section
variable {σ L R : Type} {call : World σ} {d : L → R → R}

def view (d : L → R → R) : σ × L × St R ⊕ Final σ L R → σ × L × St R ⊕ Final σ L R
  | .inl (w, l, s) => .inl (w, l, { s with r := d l s.r })
  | .inr f => .inr f

def Alike (call : World σ) (d : L → R → R) (a b : Step L R) : Prop :=
  ∀ w, view d (a.eval call w) = view d (b.eval call w)

theorem alike_same {a : Step L R} : Alike call d a a := fun _ => rfl
theorem alike_next {l : L} {c m} {r t : R} (e : d l r = d l t) :
    Alike call d (.goto l ⟨c, m, r⟩) (.goto l ⟨c, m, t⟩) := by
  intro w; simp only [Step.eval, view, e]
theorem alike_if {p : Prop} [Decidable p] {a b x y : Step L R} (left : Alike call d a x) (right : Alike call d b y) :
    Alike call d (if p then a else b) (if p then x else y) := by split <;> assumption
theorem alike_call {f c m} {p q : Ctx → Mem → Step L R} {k j : Ctx → Mem → V128 → Step L R} (ret : ∀ c m v, Alike call d (k c m v) (j c m v))
    (pad : ∀ c m, Alike call d (p c m) (q c m)) :
    Alike call d (.call f c m p k) (.call f c m q j) := by
  intro w; simp only [Step.eval]; cases call w f c m
  · exact ret _ _ _ _
  · exact pad _ _ _
  · rfl

macro "compare_step" : tactic => `(tactic| first
  | refine alike_if ?_ ?_
  | refine alike_call (fun _ _ _ => ?_) (fun _ _ => ?_)
  | exact alike_next rfl
  | exact alike_same)
macro "compare_blocks" : tactic => `(tactic| (compare_step <;> repeat' with_reducible compare_step))

variable {X : L → St R → Step L R}
theorem same_run (h : ∀ l s, Alike call d (X l s) (X l { s with r := d l s.r }))
    (n : Nat) (a b : Step L R) (g : Alike call d a b) (w : σ) : run call X n a w = run call X n b w := by
  induction n generalizing a b w with
  | zero => rfl
  | succ n ih =>
    have e := g w
    simp only [run]
    cases x : a.eval call w <;> cases y : b.eval call w <;> rw [x, y] at e
    · rename_i u v
      obtain ⟨w₁, l, c, m, r⟩ := u
      obtain ⟨w₂, j, c', m', r'⟩ := v
      simp only [view, Sum.inl.injEq, Prod.mk.injEq, St.mk.injEq] at e
      obtain ⟨ew, el, ec, em, er⟩ := e
      subst w₂; subst j; subst c'; subst m'
      apply ih
      intro a
      have h₁ := h l ⟨c, m, r⟩ a
      dsimp only at h₁
      rw [er] at h₁
      exact h₁.trans (h l ⟨c, m, r'⟩ a).symm
    · cases e
    · cases e
    · cases e; rfl

variable {Y : L → St R → Step L R} {I : L → St R → Prop} {l : L} {s : St R} {w : σ}

def Join (call : World σ) (X Y : L → St R → Step L R) (I : L → St R → Prop) (l : L) (s : St R) (w : σ) : Prop :=
  (∃ f, Runs call X (X l s) w f ∧ Runs call Y (Y l s) w f) ∨
  ∃ a b w' j u v, Comes call X a (X l s) w w' j u ∧ Comes call Y b (Y l s) w w' j v ∧ I j v ∧
    ∀ n, run call X n (X j u) w' = run call X n (X j v) w'

theorem joined (q : Meet call X Y I l s w) : Join call X Y I l s w := by
  cases q with
  | same eq h =>
    cases e : (X l s).eval call w with
    | inr f => exact .inl ⟨f, Runs.now e, Runs.now (eq ▸ e)⟩
    | inl t =>
      obtain ⟨w', j, u⟩ := t
      exact .inr ⟨0, 0, w', j, u, u, e, eq ▸ e, h _ _ _ e, fun _ => rfl⟩
  | again x y h => exact .inr ⟨_, _, _, _, _, _, x, y, h, fun _ => rfl⟩
  | done x y => exact .inl ⟨_, x, y⟩

theorem together (I : L → St R → Prop) (h : ∀ w l s, I l s → Join call X Y I l s w)
    {t : Step L R} (ht : ∀ w' l s, t.eval call w = .inl (w', l, s) → I l s) (f : Final σ L R) :
    Runs call X t w f ↔ Runs call Y t w f := by
  have go (k : Nat) : ∀ w l s, I l s →
      (run call X k (X l s) w = some f → Runs call Y (Y l s) w f) ∧
      (run call Y k (Y l s) w = some f → Runs call X (X l s) w f) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w l s i
      rcases h w l s i with ⟨g, x, y⟩ | ⟨a, b, w', j, u, v, x, y, hv, e⟩
      · exact ⟨fun r => Runs.unique x ⟨k, r⟩ ▸ y, fun r => Runs.unique y ⟨k, r⟩ ▸ x⟩
      constructor
      · intro r
        have := x.short r
        obtain ⟨n, rfl⟩ : ∃ n, k = a + 1 + n := ⟨k - (a + 1), by omega⟩
        rw [x.run n, e n] at r
        exact y.runs ((ih n (by omega) _ _ _ hv).1 r)
      · intro r
        have := y.short r
        obtain ⟨n, rfl⟩ : ∃ n, k = b + 1 + n := ⟨k - (b + 1), by omega⟩
        rw [y.run n] at r
        obtain ⟨m, q⟩ := (ih n (by omega) _ _ _ hv).2 r
        exact x.runs ⟨m, (e m).trans q⟩
  constructor <;> rintro ⟨_ | n, r⟩ <;> simp only [run, reduceCtorEq] at r
  all_goals split at r
  all_goals rename_i e
  all_goals first | exact Runs.now (e.trans (congrArg Sum.inr (Option.some.inj r)))
                  | exact Runs.eval e ((go n _ _ _ (ht _ _ _ e)).1 r)
                  | exact Runs.eval e ((go n _ _ _ (ht _ _ _ e)).2 r)
end

attribute [local irreducible] Alike

section
open Partition

theorem F_again (c d : Ctx) (m : Mem) (e : d.sp = c.sp) : F c (F d m) = F c m := by
  have z (i : Nat) : (0#192).extractLsb' i 8 = 0#8 := by apply BitVec.eq_of_getLsbD_eq; intro j hj; simp
  unfold F pairs S; rw [e]; generalize c.sp - 0x30#64 = s
  simp only [put, Mem.mk.injEq, and_true, z]
  funext p
  by_cases a : (p - (s + 0x8)).toNat < 24 <;> by_cases b : (p - (s + 0x20)).toNat < 16 <;> simp only [a, b, ite_true, ite_false]
theorem F_same (c : Ctx) (m : Mem) : Same (S c) 48 m (F c m) := (Same.refl.put (by bv_omega)).put (by bv_omega)

/-! `z` is the state at the head of the loop. The n-th pair from both ends: -/
section
variable (z : St R)
def left (n : Nat) : U64 := z.r.x23 + BitVec.ofNat 64 (24 * n)
def right (n : Nat) : U64 := z.r.x22 - BitVec.ofNat 64 (24 * n)
-- one step of the scan: room for two records, and the pivot's id and both records' first 16 bytes zero
def clear (n : Nat) : Prop := BitVec.ule 0x30#64 (right z n - left z n) = true ∧
  ((((((ld16 z.m (z.r.x19 + 0x4)).setWidth 64 ||| ld64 z.m (left z n)) ||| ld64 z.m (left z n + 0x8)) ||| ld64 z.m (right z n - 0x18#64)) ||| ld64 z.m (right z n - 0x18#64 + 0x8)) != 0#64) = false
structure Ready : Prop where
  sp0 : 48 < z.r.sp.toNat
  sp1 : z.r.sp.toNat + 144 ≤ (z.m.size <<< 16).toNat
  csp : z.c.sp = z.r.sp
  pivot : z.r.x19.toNat + 24 ≤ z.r.x23.toNat
  room : z.r.x23.toNat + 48 ≤ z.r.x22.toNat
  top : z.r.x22.toNat ≤ (z.m.size <<< 16).toNat
  far : z.r.x22.toNat ≤ z.r.sp.toNat - 48 ∨ z.r.sp.toNat + 144 ≤ z.r.x19.toNat
  left_ : z.r.left_ = 0
  right_ : z.r.right_ = 0
def mark : U64 := 0x27059d4#64
def callCtx (c : Ctx) (n : Nat) : Ctx :=
  { c with
    x0 := left z n, x1 := right z (n + 1), x9 := 0#64, x30 := mark
    x19 := z.r.x19, x20 := z.r.x20, x21 := z.r.x21, x22 := right z (n + 1), x23 := left z n
    x24 := z.r.x24, x25 := z.r.x25, x26 := z.r.x26, x27 := left z n, x28 := z.r.x28
    v8 := z.r.v8, v9 := z.r.v9, v10 := z.r.v10, v11 := z.r.v11, v12 := z.r.v12, v13 := z.r.v13, v14 := z.r.v14, v15 := z.r.v15 }
def after (n : Nat) := swapped (callCtx z z.c n)
def stop (n : Nat) : St R := ⟨after z n, F (after z n) z.m, { z.r with fa_ := left z n, fb_ := right z (n + 1), x0 := left z n, x1 := right z (n + 1), x22 := right z (n + 1), x23 := left z (n + 1), x27 := left z n, x8 := 0#64, x9 := 0#64 }⟩
structure At (n : Nat) (t : St R) : Prop where
  m : t.m = z.m ∨ ∃ d : Ctx, d.sp = z.r.sp ∧ t.m = F d z.m
  c : ∀ j, swapped (callCtx z t.c j) = after z j
  r : ∃ f g x0 x1 x27 x8 x9, t.r = { z.r with fa_ := f, fb_ := g, x0 := x0, x1 := x1, x22 := right z n, x23 := left z n, x27 := x27, x8 := x8, x9 := x9 }
end
theorem size_lt (m : Mem) : (m.size <<< 16).toNat < 2 ^ 64 := BitVec.isLt _
theorem stop_at {z : St R} (h : Ready z) (n : Nat) : At z (n + 1) (stop z n) :=
  ⟨.inr ⟨after z n, h.csp, rfl⟩, fun _ => rfl, ⟨_, _, _, _, _, _, _, rfl⟩⟩
theorem at_0 (z : St R) : At z 0 z := by
  refine ⟨.inl rfl, fun _ => rfl, ⟨z.r.fa_, z.r.fb_, z.r.x0, z.r.x1, z.r.x27, z.r.x8, z.r.x9, ?_⟩⟩
  have a : left z 0 = z.r.x23 := by unfold left; simp
  have b : right z 0 = z.r.x22 := by unfold right; simp
  rw [a, b]

variable {z : St R} (h : Ready z)
include h
-- the pairs taken so far leave room
theorem span {n : Nat} (g : ∀ j, j < n → clear z j) : z.r.x23.toNat + 48 * n ≤ z.r.x22.toNat ∧ (left z n).toNat = z.r.x23.toNat + 24 * n ∧ (right z n).toNat = z.r.x22.toNat - 24 * n := by
  have r := h.room; have t := h.top; have E := size_lt z.m
  induction n with
  | zero => unfold left right; simp; omega
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih fun j hj => g j (by omega)
    have q := (g n (by omega)).1
    simp only [BitVec.ule, decide_eq_true_eq] at q
    have q : 48 ≤ (right z n).toNat - (left z n).toNat := by bv_omega
    have k : z.r.x23.toNat + 48 * (n + 1) ≤ z.r.x22.toNat := by omega
    refine ⟨k, ?_, ?_⟩
    · unfold left; have := z.r.x23.isLt; bv_omega
    · unfold right; have := z.r.x22.isLt; bv_omega

structure Pair (n : Nat) : Prop where
  l0 : (left z n).toNat = z.r.x23.toNat + 24 * n
  l1 : (left z (n + 1)).toNat = z.r.x23.toNat + 24 * n + 24
  r1 : (right z (n + 1)).toNat = z.r.x22.toNat - 24 * n - 24
  room : z.r.x23.toNat + 48 * n + 48 ≤ z.r.x22.toNat
  re : right z n - 0x18#64 = right z (n + 1)
  le : left z n + 0x18#64 = left z (n + 1)
theorem pair {n : Nat} (g : ∀ j, j ≤ n → clear z j) : Pair (z := z) n := by
  obtain ⟨a, b, c⟩ := span h (n := n) fun j hj => g j (by omega)
  obtain ⟨d, e, f⟩ := span h (n := n + 1) fun j hj => g j (by omega)
  exact ⟨b, by omega, by omega, by omega, by unfold right; bv_omega, by unfold left; bv_omega⟩

-- an address from the pivot to the end of the range
theorem inside_range {a : U64} {k n : Nat} (hn : 0 < n) (hi : a.toNat + k + n ≤ z.r.x22.toNat) : inside z.m a k n = true ∧ at' a = a :=
  near (by have := h.top; omega) hn
theorem apart_frame {a : U64} {n : Nat} (lo : z.r.x19.toNat ≤ a.toNat) (hi : a.toNat + n ≤ z.r.x22.toNat) (hn : 0 < n := by decide) : Apart a n (z.r.sp - 0x30#64) 48 := by
  have s0 := h.sp0; have s1 := h.sp1; have t := h.top; have E := size_lt z.m; have f := h.far
  have : (z.r.sp - 0x30#64).toNat = z.r.sp.toNat - 48 := by bv_omega
  exact apart_nat (by omega) (by have := z.r.sp.isLt; omega) hn

-- the records and the pivot in any memory the loop has
structure Look (μ : Mem) (n : Nat) : Prop where
  same : Same (z.r.sp - 0x30#64) 48 z.m μ
  ins : ∀ p k j, inside μ p k j = inside z.m p k j
  pid : ld16 μ (z.r.x19 + 0x4) = 0#16
  lz : Zero μ (left z n) 16
  rz : Zero μ (right z (n + 1)) 16
theorem or_0 {a b c d e : U64} (h : ((((a ||| b) ||| c) ||| d) ||| e) = 0#64) : a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64 ∧ e = 0#64 := by
  simp only [BitVec.or_eq_zero_iff] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem look {n : Nat} (g : ∀ j, j ≤ n → clear z j) {t : St R} (a : At z n t) : Look (z := z) t.m n := by
  have p := pair h g
  have pv := h.pivot
  have sm : Same (z.r.sp - 0x30#64) 48 z.m t.m := by
    rcases a.m with e | ⟨d, e, f⟩
    · rw [e]; exact Same.refl
    · rw [f, ← e]; exact F_same d z.m
  have zz := or_0 (h := h) (by simpa using (g n (Nat.le_refl _)).2)
  rw [p.re] at zz
  have six {b : U64} (lo : z.r.x19.toNat ≤ b.toNat) (hi : b.toNat + 16 ≤ z.r.x22.toNat) (x : ld64 z.m b = 0#64) (y : ld64 z.m (b + 0x8) = 0#64) : Zero t.m b 16 := by
    have w : Zero z.m b 16 := (of_ld64 x).join (n := 8) (of_ld64 y) (by decide)
    intro q hq
    rw [← sm.2 q ?_]; · exact w q hq
    have ap := apart_frame h lo hi
    obtain ⟨u, v⟩ := ap; bv_omega
  refine ⟨sm, ?_, ?_, six (by rw [p.l0]; omega) (by rw [p.l0]; have := p.room; omega) zz.2.1 zz.2.2.1, six (by rw [p.r1]; have := p.room; omega) (by rw [p.r1]; have := p.room; omega) zz.2.2.2.1 zz.2.2.2.2⟩
  · intro p k j; rcases a.m with e | ⟨d, _, f⟩
    · rw [e]
    · rw [f]; rfl
  · have w : (z.r.x19 + 0x4).toNat = z.r.x19.toNat + 4 := by have := h.room; have := z.r.x22.isLt; exact add_nat (by show _ + 4 < _; omega)
    rw [← sm.ld16 (apart_frame h (by omega) (by have := h.room; omega))]
    exact wide16 zz.1

variable {σ : Type} {call : World σ} (is : Is call 0x27064b4 Swap.Old.step Swap.Old.entry) (w : σ)
include is
-- the original's way round for one pair of empty stacks
theorem one_pair (X : L → St R → Step L R)
    (steps : X .L378 = Old.L378 ∧ X .L39c = Old.L39c ∧ X .L400 = Old.L400 ∧ X .L404 = Old.L404)
    {n : Nat} (g : ∀ j, j ≤ n → clear z j) {t : St R} (a : At z n t) : Comes call X 4 (Old.L2c8 t) w w .L2c8 (stop z n) := by
  have p := pair h g; have lk := look h g a; have E := size_lt z.m
  have pv := h.pivot; have tp := h.top; have rm := p.room; have l0 := p.l0; have r1 := p.r1
  obtain ⟨tc, tm, tr⟩ := t
  obtain ⟨fm, ec, ⟨f, g', x0, x1, x27, x8, x9, er⟩⟩ := a
  dsimp only at fm ec er lk; subst er
  have i1 := (inside_range h (a := left z n) (k := 4) (n := 2) (by decide) (by omega))
  have i2 := (inside_range h (a := z.r.x19) (k := 4) (n := 2) (by decide) (by omega))
  have lid : ld16 tm (left z n + 0x4) = 0#16 := (lk.lz.at16 0x4 2 (by decide)).z16
  have w0 : ((0#16).setWidth 32).setWidth 64 = 0#64 := rfl
  have w1 : (0#64).setWidth 32 = 0#32 := rfl
  let r : R := { z.r with fa_ := f, fb_ := g', x0 := x0, x1 := x1, x22 := right z n, x23 := left z n, x27 := x27, x8 := x8, x9 := x9 }
  let c : Ctx := { tc with x9 := 0#64 }
  let r1 := { r with x8 := 0#64, x9 := 0#64 }
  let r2 := { r1 with x27 := left z n }
  let r3 := { r2 with x22 := right z (n + 1) }
  have e1 : Old.L2c8 ⟨tc, tm, r⟩ = .goto .L378 ⟨c, tm, r1⟩ := by
    delta Old.L2c8; dsimp only [c, r1, r]
    simp only [lk.ins, i1.1, i1.2, i2.1, i2.2, lid, lk.pid, w0, w1, bne_self_eq_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  change Comes call X 4 (Old.L2c8 ⟨tc, tm, r⟩) _ _ _ _
  rw [e1]
  refine ⟨w, .L378, _, rfl, w, .L39c, ⟨c, tm, r2⟩, ?_, w, .L400, ⟨c, tm, r3⟩, ?_, w, .L404, ⟨c, tm, r3⟩, ?_, ?_⟩
  · rw [steps.1]
    delta Old.L378; dsimp only [r1, r]; simp only [BitVec.zero_or]; rfl
  · rw [steps.2.1]
    delta Old.L39c; dsimp only [r2, r1, r]; simp only [p.re, w1, bne_self_eq_false, Bool.not_false, ite_true]; rfl
  · rw [steps.2.2.1]
    delta Old.L400; dsimp only [r3, r2, r1, r]; simp only [BitVec.zero_or]; rfl
  · change (X .L404 _).eval call w = _
    rw [steps.2.2.2]
    delta Old.L404; dsimp only [r3, r2, r1, r, c]
    have ge : csub64 (left z n) (right z (n + 1)) 2 = false := by
      show BitVec.ule (right z (n + 1)) (left z n) = false
      simp only [BitVec.ule, decide_eq_false_iff_not]; omega
    simp only [ge, Bool.false_eq_true, ite_false, BitVec.zero_or, lane_of64_0, lane_of64_1, Step.eval]
    let c1 := callCtx z tc n
    have done : swapped c1 = after z n := ec n
    have cl : Clear c1 tm := by
      have s0 := h.sp0; have s1 := h.sp1
      have se : S c1 = z.r.sp - 0x30#64 := by
        have e : c1.sp = z.c.sp := by have e := congrArg Ctx.sp done; exact e
        unfold S; rw [e, h.csp]
      have sn : (z.r.sp - 0x30#64).toNat = z.r.sp.toNat - 48 := by bv_omega
      refine ⟨lk.lz, lk.rz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [se]; exact apart_frame h (a := left z n) (n := 16) (by omega) (by omega)
      · rw [se]; exact apart_frame h (a := right z (n + 1)) (n := 16) (by omega) (by omega)
      · intro k j hj hk; rw [se, lk.ins]; exact (near (by omega) hj).1
      · intro k j hj hk; rw [lk.ins]; exact (inside_range h (a := left z n) hj (by omega)).1
      · intro k j hj hk; rw [lk.ins]; exact (inside_range h (a := right z (n + 1)) hj (by omega)).1
      · rw [se]; exact (near (m := z.m) (k := 0) (n := 1) (by omega) (by decide)).2
      · exact (inside_range h (a := left z n) (k := 0) (n := 1) (by decide) (by omega)).2
      · exact (inside_range h (a := right z (n + 1)) (k := 0) (n := 1) (by decide) (by omega)).2
    have fe : F c1 tm = F (after z n) z.m := by
      change F (swapped c1) tm = _
      rw [done]
      rcases fm with e | ⟨d, e1, e2⟩
      · rw [e]
      · rw [e2, F_again _ _ _ (by show d.sp = z.c.sp; rw [e1, h.csp])]
    have ca := swap cl is w
    rw [fe, done] at ca
    dsimp only [c1, callCtx, mark] at ca
    rw [ca]; simp only [p.le]; rfl
end

section
open Partition

abbrev scratch (l : L) (r : R) : R :=
  match l with
  | .L2c8 | .L2c8_1 | .L2c8_3 | .L2c8_4 | .L2e0 | .L30c | .L378 | .L39c | .L400 | .L404
  | .L4c | .L68 | .L1ec | .L1f0 | .L240 | .L280 | .L2b4 | .L43c | .L450 | .L460 | .L470
  | .L580 | .L598 | .L5b8 | .L5ec | .R680 | .R684 | .unwind_ | .unwind__1 =>
    { r with x10 := 0#64, x11 := 0#64, x12 := 0#64, x13 := 0#64 }
  | .L320 => { r with x11 := 0#64, x12 := 0#64, x13 := 0#64 }
  | .L4d0 | .L524 | .L52c | .L54c => { r with x12 := 0#64, x13 := 0#64 }
  | _ => r

variable {σ : Type} {call : World σ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem old_scratch (l : L) (s : St R) : Alike call scratch (Old.step l s) (Old.step l { s with r := scratch l s.r }) := by
  cases l <;> first | with_reducible exact alike_same | skip
  all_goals as_aux_lemma => compare_blocks
/-! What holds at every label of the original -/
def inner : L → Bool | .L2c8_1 | .L2c8_3 | .L2c8_4 => true | _ => false
abbrev Clean (r : R) : Prop := r.left_ = 0 ∧ r.right_ = 0
structure I (l : L) (s : St R) : Prop where
  out : inner l = false
  clean : Clean s.r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem keeps (w : σ) (l : L) (s : St R) (h : I l s) : Leads call (fun _ => I) (fun _ => True) (Old.step l s) w := by
  cases l <;> first | exact absurd h.out (by decide) | skip
  all_goals as_aux_lemma =>
    have k := h.clean
    leads
    all_goals exact ⟨rfl, k⟩
theorem entry_keeps (c : Ctx) (m : Mem) (w : σ) : Leads call (fun _ => I) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact ⟨rfl, rfl, rfl⟩

/-! The new code: its guard, its scan and what it leaves -/
def scan (z : St R) (n : Nat) : St R := ⟨z.c, z.m, { z.r with left_ := left z n, right_ := right z n }⟩
theorem enters (z : St R) (l : Clean z.r) : New.L2c8 z = .goto .L2c8_1 z ∨ (New.L2c8 z = .goto .L2c8_4 (scan z 0) ∧ Ready z) := by
  have E := size_lt z.m
  delta New.L2c8; dsimp only
  split
  · exact .inl rfl
  · rename_i c
    right
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, bne_eq_false_iff_eq, bne_iff_ne, BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩ := c
    generalize he : (z.m.size <<< 16) = e at *
    have t9 : 24 ≤ z.r.x23.toNat - z.r.x19.toNat := by have := sub_ge (b := z.r.x23) (f := z.r.x19) (by omega); have : (0x18#64).toNat = 24 := rfl; omega
    have t11 : 48 ≤ z.r.x22.toNat - z.r.x23.toNat := by have := sub_ge (b := z.r.x22) (f := z.r.x23) (by omega); have : (0x30#64).toNat = 48 := rfl; omega
    have t4 : 48 < z.r.sp.toNat := by have : (0x30#64).toNat = 48 := rfl; omega
    have t1 : 1024 ≤ e.toNat := by have : (0x400#64).toNat = 1024 := rfl; omega
    have t5 : z.r.sp.toNat + 144 ≤ e.toNat := by have := sub_ge (b := e) (f := 0x90#64) (by show 144 ≤ _; omega); have : (0x90#64).toNat = 144 := rfl; omega
    refine ⟨?_, ⟨t4, by rw [he]; exact t5, by simpa using c3, by omega, by omega, by rw [he]; omega, ?_, l.1, l.2⟩⟩
    · unfold scan left right; simp
    · have s1 : (z.r.sp - 0x30#64).toNat = z.r.sp.toNat - 48 := sub_ge (by show 48 ≤ _; omega)
      have s2 : (z.r.sp + 0x90#64).toNat = z.r.sp.toNat + 144 := by bv_omega
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at c13
      omega

variable {z : St R} (h : Ready z)
include h
-- the scan at pair n: on to the next one, or out
theorem scans {n : Nat} (g : ∀ j, j < n → clear z j) : (clear z n → New.L2c8_4 (scan z n) = .goto .L2c8_4 (scan z (n + 1))) ∧
    (¬clear z n → New.L2c8_4 (scan z n) = .goto .L2c8_3 (scan z n)) := by
  obtain ⟨a, b, c⟩ := span h g
  have tp := h.top; have pv := h.pivot; have E := size_lt z.m
  by_cases q : BitVec.ule 0x30#64 (right z n - left z n) = true
  · have q' : 48 ≤ (right z n).toNat - (left z n).toNat := by
      have := sub_ge (b := right z n) (f := left z n) (by omega); simp only [BitVec.ule, decide_eq_true_eq] at q; have : (0x30#64).toNat = 48 := rfl; omega
    have rn : (right z n - 0x18#64).toNat = (right z n).toNat - 24 := sub_ge (by show 24 ≤ _; omega)
    have i1 := inside_range h (a := z.r.x19) (k := 4) (n := 2) (by decide) (by omega)
    have i2 := inside_range h (a := left z n) (k := 0) (n := 8) (by decide) (by omega)
    have i3 := (inside_range h (a := left z n) (k := 8) (n := 8) (by decide) (by omega)).1
    have i4 := inside_range h (a := right z n - 0x18#64) (k := 0) (n := 8) (by decide) (by omega)
    have i5 := (inside_range h (a := right z n - 0x18#64) (k := 8) (n := 8) (by decide) (by omega)).1
    have ln : left z n + 0x18#64 = left z (n + 1) := by unfold left; bv_omega
    have rn : right z n - 0x18#64 = right z (n + 1) := by unfold right; bv_omega
    delta New.L2c8_4; dsimp only [scan]
    simp only [q, i1.1, i1.2, i2.1, i2.2, i3, i4.1, i4.2, i5, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · intro k; rw [if_neg (by rw [k.2]; decide), ln, rn]
    · intro k; rw [if_pos]
      cases e : ((((((ld16 z.m (z.r.x19 + 0x4)).setWidth 64 ||| ld64 z.m (left z n)) ||| ld64 z.m (left z n + 0x8)) ||| ld64 z.m (right z n - 0x18#64)) ||| ld64 z.m (right z n - 0x18#64 + 0x8)) != 0#64)
      · exact absurd ⟨q, e⟩ k
      · rfl
  · constructor
    · intro k; exact absurd k.1 q
    · intro _; delta New.L2c8_4; dsimp only [scan]; rw [if_neg q]
theorem leaves_0 : New.L2c8_3 (scan z 0) = .goto .L2c8_1 z := by
  have e : left z 0 = z.r.x23 := by unfold left; simp
  delta New.L2c8_3; dsimp only [scan]
  rw [e, beq_self_eq_true, if_pos rfl]
  have : ({ z.r with left_ := 0, right_ := 0 } : R) = z.r := by
    show ({ z.r with left_ := 0, right_ := 0 } : R) = { z.r with left_ := z.r.left_, right_ := z.r.right_ }; rw [h.left_, h.right_]
  rw [this]
def last (z : St R) (n : Nat) : St R :=
  ⟨{ z.c with x10 := 0#64, x11 := 0#64, x12 := 0#64, x13 := 0#64, x14 := 0#64, x15 := 0#64 }, z.m,
    { scratch .L2c8 z.r with x22 := right z n, x23 := left z n }⟩

-- Two empty pairs leave the inside pair for the original swap.
omit h in
example (c : Ctx) (m : Mem) (r : R) :
    New.L2c8_3 ⟨c, m, { r with x23 := 64, x22 := 160, left_ := 112, right_ := 112 }⟩ =
    .goto .L2c8_1 ⟨{ c with x10 := 0, x11 := 0, x12 := 0, x13 := 0, x14 := 0, x15 := 0 }, m,
      { r with x23 := 88, x22 := 136, x10 := 0, x11 := 0, x12 := 0, x13 := 0, left_ := 0, right_ := 0 }⟩ := by simp [New.L2c8_3]

theorem leaves_n {n : Nat} (g : ∀ j, j ≤ n → clear z j) : New.L2c8_3 (scan z (n + 1)) = .goto .L2c8_1 (last z n) := by
  have p := pair h g
  have ne : (left z (n + 1) == z.r.x23) = false := by rw [beq_eq_false_iff_ne]; intro e; have := p.l1; rw [e] at this; omega
  have ln : left z (n + 1) - 0x18#64 = left z n := by rw [← p.le]; bv_omega
  have rn : right z (n + 1) + 0x18#64 = right z n := by rw [← p.re]; bv_omega
  delta New.L2c8_3; dsimp only [scan]
  rw [ne, ite_eq_right (by decide), ln, rn]
  have : ∀ r : R, r.left_ = 0 → r.right_ = 0 → ({ r with left_ := 0, right_ := 0 } : R) = r := by
    intro r a b; cases r; dsimp only at a b; subst a; subst b; rfl
  exact congrArg (fun r => Step.goto L.L2c8_1 ⟨(last z n).c, z.m, r⟩) (this (last z n).r h.left_ h.right_)

theorem new_chain (w : σ) {N : Nat} (all : ∀ j, j < N → clear z j) (no : ¬clear z N) (k : Nat) :
    ∀ n, n + k = N → ∃ a, Comes call New.step a (New.L2c8_4 (scan z n)) w w .L2c8_3 (scan z N) := by
  induction k with
  | zero => intro n e; obtain rfl : n = N := by omega
            exact ⟨0, by rw [(scans h all).2 no]; rfl⟩
  | succ k ih =>
    intro n e
    obtain ⟨a, q⟩ := ih (n + 1) (by omega)
    exact ⟨a + 1, w, .L2c8_4, _, by rw [(scans h fun j hj => all j (by omega)).1 (all n (by omega))]; rfl, q⟩
theorem old_chain (is : Is call 0x27064b4 Swap.Old.step Swap.Old.entry) (w : σ) {N : Nat} (all : ∀ j, j ≤ N → clear z j) (k : Nat) :
    ∀ n t, At z n t → n + k = N → ∃ a, Comes call Old.step a (Old.L2c8 t) w w .L2c8 (stop z N) := by
  induction k with
  | zero => intro n t a e; obtain rfl : n = N := by omega
            exact ⟨4, one_pair h is w Old.step ⟨rfl, rfl, rfl, rfl⟩ all a⟩
  | succ k ih =>
    intro n t a e
    obtain ⟨b, q⟩ := ih (n + 1) _ (stop_at h n) (by omega)
    exact ⟨4 + 1 + b, (one_pair h is w Old.step ⟨rfl, rfl, rfl, rfl⟩ (fun j hj => all j (by omega)) a).goto q⟩
omit h

theorem shared (l : L) (s : St R) (h : inner l = false) (n : l ≠ .L2c8) : Old.step l s = New.step l s := by
  cases l <;> first | exact absurd rfl n | exact absurd h (by decide) | rfl
theorem meets (is : Is call 0x27064b4 Swap.Old.step Swap.Old.entry) (w : σ) (l : L) (s : St R) (h : I l s) : Join call Old.step New.step I l s w := by
  have same (e : Old.step l s = New.step l s) : Meet call Old.step New.step I l s w := .same e fun _ _ _ e => (keeps w l s h).next e
  by_cases el : l = .L2c8
  case neg => exact joined (same (shared l s h.out el))
  subst el
  have text (z : St R) : Old.step .L2c8 z = New.step .L2c8_1 z := rfl
  rcases enters s h.clean with e | ⟨e, rd⟩
  · apply joined; exact meet_here (b := 0) (ly := .L2c8_1) (by show (New.L2c8 s).eval call w = _; rw [e]; rfl) (text s) (keeps w _ _ h)
  · obtain ⟨N0, n0⟩ : ∃ N, ¬clear s N := Classical.byContradiction fun no => by
      have := (span rd (n := s.r.x22.toNat + 1) fun j _ => Classical.not_not.mp fun q => no ⟨j, q⟩).1; omega
    obtain ⟨N, -, no, before⟩ := least (fun n => ¬clear s n) N0 n0
    have all (j : Nat) (hj : j < N) : clear s j := Classical.not_not.mp (before j hj)
    obtain ⟨a, y⟩ := new_chain (call := call) rd w all no N 0 (by omega)
    have y : Comes call New.step (a + 1) (New.step .L2c8 s) w w .L2c8_3 (scan s N) := ⟨w, .L2c8_4, _, by show (New.L2c8 s).eval call w = _; rw [e]; rfl, y⟩
    cases N with
    | zero => apply joined; exact meet_here (ly := .L2c8_1) (y.goto (k := 0) (by show (New.L2c8_3 _).eval call w = _; rw [leaves_0 rd]; rfl)) (text s) (keeps w _ _ h)
    | succ N =>
      have al : ∀ j, j ≤ N → clear s j := fun j hj => all j (by omega)
      obtain ⟨b, x⟩ := old_chain rd is w al N 0 s (at_0 s) (by omega)
      let z := { s with r := scratch .L2c8 s.r }
      have hz : Ready z := ⟨rd.sp0, rd.sp1, rd.csp, rd.pivot, rd.room, rd.top, rd.far, rd.left_, rd.right_⟩
      have a' : At z N (last s N) := ⟨.inl rfl, fun _ => rfl, ⟨_, _, _, _, _, _, _, rfl⟩⟩
      have end_ := one_pair hz is w New.step ⟨rfl, rfl, rfl, rfl⟩ (n := N) al a'
      have y := y.goto (k := 0) (w'' := w) (l' := .L2c8_1) (s' := last s N)
        (by show (New.L2c8_3 _).eval call w = _; rw [leaves_n rd al]; rfl)
      exact .inr ⟨_, _, w, .L2c8, stop s N, stop z N, x, y.goto end_, ⟨rfl, h.clean⟩,
        fun n => same_run old_scratch n _ _ (old_scratch .L2c8 (stop s N)) w⟩

/- std::introsort's loop over an inventory, with runs of empty stacks stepped over, does what it does without: for all registers, all
memory and all that its callees do, one ends exactly when the other does, in the same way (return, exception, trap), with the same Ctx,
memory and other calls. std::swap<ItemStack> is taken from its own emitted code. -/
theorem partition {σ : Type} (call : World σ) (is : Is call 0x27064b4 Swap.Old.step Swap.Old.entry) (w : σ) (c : Ctx) (m : Mem) (f : Final σ L R) :
    Runs call Old.step (Old.entry c m) w f ↔ Runs call New.step (New.entry c m) w f :=
  together I (fun w l s h => meets is w l s h) (fun _ _ _ e => (entry_keeps c m w).next e) f
end

/-! The unguarded linear insert of a stack without id and owner: it moves the record into its frame, finds nothing to compare, and
puts every byte back. -/
namespace Lin
section
variable (c : Ctx) (m : Mem)
abbrev S : U64 := c.sp - 0x40#64
def P : Mem := put m (S c + 0x20) 16 (of64 c.x29 c.x30)
def F : Mem := put (P c m) (S c + 0x8) 24 (0#192)
def count : U32 := ld32 m c.x0
def rest : U16 := ld16 m (c.x0 + 0x6)
-- memory where the record is in the frame
def E : Mem := put (put (put (put (put (put (put (P c m) (S c + 0xe) 2 (rest c m)) (S c + 0x8) 4 (count c m)) (S c + 0xc) 2 0#16) (S c + 0x10) 8 0#64) (S c + 0x18) 8 0#64) c.x0 8 0#64) (c.x0 + 0x8) 8 0#64
structure Clear : Prop where
  id : ld16 m (c.x0 + 0x4) = 0#16
  owner : ld64 m (c.x0 + 0x8) = 0#64
  a' : Apart c.x0 16 (S c) 64
  s : ∀ k n, 0 < n → k + n ≤ 64 → inside m (S c) k n = true
  ia : ∀ k n, 0 < n → k + n ≤ 16 → inside m c.x0 k n = true
  sa : at' (S c) = S c
  aa : at' c.x0 = c.x0
end

-- the bytes of a word
theorem byte_ld32 (m : Mem) (a : U64) (k : Nat) (h : k < 4) : (ld32 m a).extractLsb' (8 * k) 8 = m.byte (a + BitVec.ofNat 64 k) := by
  have z : (ld32 m a) = (ld64 m a).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have kq : i / 8 < 4 := by omega
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, show i = 8 * (i / 8) + i % 8 by omega, ld64_bit _ _ _ _ (by omega) (by omega)]
    generalize i / 8 = q at *; have : i % 8 < 8 := by omega
    generalize i % 8 = t at *
    simp only [ld32, BitVec.getLsbD_append]
    match q, kq with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      simp only [Nat.mul_zero, Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      try (congr 1; omega)
  rw [z]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and, ld64_bit _ _ _ _ (by omega) hi]
theorem low_ld16 (m : Mem) (a : U64) : (ld16 m a).extractLsb' 0 8 = m.byte a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ld16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ite_true]
theorem high_ld16 (m : Mem) (a : U64) : (ld16 m a).extractLsb' 8 8 = m.byte (a + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ld16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem cancel (s y k : U64) : s + y - (s + k) = y - k := by bv_omega
theorem apart_sum (a s : U64) : a = s + (a - s) := by bv_omega
theorem region {a s o k : U64} {n j : Nat} (h : Apart a 16 s 64) (ho : o.toNat + n ≤ 16) (hk : k.toNat + j ≤ 64) (h0 : 0 < n := by decide) : Apart (a + o) n (s + k) j := by
  have e : a + o - (s + k) = (a - s) + o - k := by
    conv => lhs; rw [apart_sum a s, BitVec.add_assoc]
    exact cancel s _ k
  obtain ⟨x, y⟩ := h
  unfold Apart; rw [e]; clear e
  generalize a - s = A at *
  have p : (A + o).toNat = A.toNat + o.toNat := add_nat (by omega)
  have q : (A + o - k).toNat = (A + o).toNat - k.toNat := sub_ge (by omega)
  rw [q, p]; omega

variable {c : Ctx} {m : Mem} (h : Clear c m)
include h
-- a byte by its distance from the frame and from the record
theorem cross (p : U64) : ((p - S c).toNat < 64 → 16 ≤ (p - c.x0).toNat) ∧ ((p - c.x0).toNat < 16 → 64 ≤ (p - S c).toNat) := by
  obtain ⟨x, y⟩ := h.a'
  have e2 : p - c.x0 = (p - S c) - (c.x0 - S c) := by bv_omega
  have e1 : p - S c = (p - c.x0) + (c.x0 - S c) := by bv_omega
  constructor
  · intro t; rw [e2]; generalize p - S c = T at *; generalize c.x0 - S c = A at *; rw [sub_lt (by omega)]; clear e2 e1; omega
  · intro t; rw [e1]; generalize p - c.x0 = T at *; generalize c.x0 - S c = A at *; rw [add_nat (by omega)]; clear e2 e1; omega

def linearR (c : Ctx) (m : Mem) : Linear.R :=
  { sp := S c, x0 := c.x0, x19 := c.x0, x29 := S c + 0x20#64, x9 := (count c m).setWidth 64
    x20 := c.x20, x21 := c.x21, x22 := c.x22, x23 := c.x23, x24 := c.x24
    x25 := c.x25, x26 := c.x26, x27 := c.x27, x28 := c.x28
    v8 := c.v8, v9 := c.v9, v10 := c.v10, v11 := c.v11, v12 := c.v12, v13 := c.v13, v14 := c.v14, v15 := c.v15 }
theorem entry_eq : Linear.Old.entry c m = .goto .L44 ⟨c, E c m, linearR c m⟩ := by
  have pi {w : Nat} (x : Mem) (a : U64) (n : Nat) (v : BitVec w) (b : U64) (k j : Nat) : inside (put x a n v) b k j = inside x b k j := rfl
  have pp (b : U64) (k j : Nat) : inside (P c m) b k j = inside m b k j := rfl
  have q : put m (c.sp - 0x40#64 + 0x20) 16 (of64 c.x29 c.x30) = P c m := rfl
  have far (o : U64) (n : Nat) (hn : o.toNat + n ≤ 16) (k : U64) (hk : k.toNat + 16 ≤ 64) (h0 : 0 < n := by decide) : Apart (c.x0 + o) n (S c + k) 16 := region h.a' hn hk h0
  have far0 (k : U64) (hk : k.toNat + 16 ≤ 64) : Apart c.x0 4 (S c + k) 16 := by have := region (o := 0#64) (n := 4) h.a' (by decide) hk; rwa [BitVec.add_zero] at this
  have l1 : ld16 (P c m) (c.x0 + 0x6) = rest c m := ld16_far (far 0x6 2 (by decide) 0x20 (by decide))
  have l2 : ld32 (P c m) c.x0 = count c m := ld32_far (far0 0x20 (by decide))
  have l3 : ld16 (P c m) (c.x0 + 0x4) = 0#16 := (ld16_far (far 0x4 2 (by decide) 0x20 (by decide))).trans h.id
  have a8 : Apart (c.x0 + 0x8) 8 (S c + 0xe) 2 := region h.a' (by decide) (by decide)
  have l4 : ld64 (put (P c m) (S c + 0xe) 2 (rest c m)) (c.x0 + 0x8) = 0#64 :=
    (ld64_far a8).trans ((ld64_far (far 0x8 8 (by decide) 0x20 (by decide))).trans h.owner)
  have w1 (x : U16) : (((x.setWidth 32).setWidth 64).setWidth 32).setWidth 16 = x := by simp
  have w2 : (((0#16).setWidth 32).setWidth 64) = 0#64 := rfl
  have w3 (x : U32) : (x.setWidth 64).setWidth 32 = x := by simp
  have w4 : ((0#64).setWidth 32).setWidth 16 = 0#16 := rfl
  have hs := h.s; have ha := h.ia; have sa := h.sa
  unfold Linear.Old.entry; dsimp only
  simp only [st128, st64, st32, st16, pi, pp, q, sa, h.aa, lane_of64_0, lane_of64_1, BitVec.zero_or, hs 32 16 (by decide) (by decide), hs 14 2 (by decide) (by decide), hs 8 4 (by decide) (by decide),
    hs 12 2 (by decide) (by decide), hs 16 8 (by decide) (by decide), hs 24 8 (by decide) (by decide), ha 6 2 (by decide) (by decide), ha 0 4 (by decide) (by decide), ha 4 2 (by decide) (by decide),
    ha 8 8 (by decide) (by decide), ha 0 8 (by decide) (by decide), Bool.not_true, Bool.false_eq_true, ite_false, l1, l2, l3, w1, w2, w3, w4, show ∀ x : U16, (x.setWidth 32).setWidth 16 = x from fun x => by simp, l4, bne_self_eq_false, Bool.not_false, ite_true]
  rfl

-- what the epilogue's stores leave: the frame as `F` has it, and the record as it was
def M1 (c : Ctx) (m : Mem) : Mem := put (E c m) c.x0 4 (count c m)
def M2 (c : Ctx) (m : Mem) : Mem := put (M1 c m) (c.x0 + 0x4) 2 0#16
def M4 (c : Ctx) (m : Mem) : Mem := put (put (M2 c m) (S c + 0xc) 2 0#16) (S c + 0x8) 4 0#32
def M5 (c : Ctx) (m : Mem) : Mem := put (M4 c m) (c.x0 + 0x6) 1 ((rest c m).extractLsb' 0 8)
def M7 (c : Ctx) (m : Mem) : Mem := put (put (M5 c m) (S c + 0xe) 1 0#8) (c.x0 + 0x7) 1 ((rest c m).extractLsb' 8 8)
def M10 (c : Ctx) (m : Mem) : Mem := put (put (put (M7 c m) (S c + 0xf) 1 0#8) (c.x0 + 0x8) 8 0#64) (S c + 0x10) 8 0#64
omit h in
theorem at_ (p s k : U64) (hk : k.toNat ≤ (p - s).toNat) : (p - (s + k)).toNat = (p - s).toNat - k.toNat := by
  rw [show p - (s + k) = p - s - k by bv_omega, sub_ge hk]
omit h in
theorem ext_0 {w : Nat} (i : Nat) : (0#w).extractLsb' i 8 = 0#8 := by apply BitVec.eq_of_getLsbD_eq; intro j hj; simp
-- every store's test as one about the byte's distance from the frame (t) and from the record (u)
macro "tests" : tactic => `(tactic| simp only [M10, M7, M5, M4, M2, M1, E, F, P, put, within _ _ 0x4 2 (by decide), within _ _ 0x6 1 (by decide), within _ _ 0x7 1 (by decide), within _ _ 0x8 8 (by decide),
  within _ _ 0x8 4 (by decide), within _ _ 0xc 2 (by decide), within _ _ 0xe 2 (by decide), within _ _ 0xe 1 (by decide), within _ _ 0xf 1 (by decide), within _ _ 0x10 8 (by decide), within _ _ 0x18 8 (by decide),
  within _ _ 0x20 16 (by decide), within _ _ 0x30 16 (by decide), within _ _ 0x8 24 (by decide), show (0x4 : U64).toNat = 4 from rfl, show (0x6 : U64).toNat = 6 from rfl, show (0x7 : U64).toNat = 7 from rfl,
  show (0x8 : U64).toNat = 8 from rfl, show (0xc : U64).toNat = 12 from rfl, show (0xe : U64).toNat = 14 from rfl, show (0xf : U64).toNat = 15 from rfl, show (0x10 : U64).toNat = 16 from rfl,
  show (0x18 : U64).toNat = 24 from rfl, show (0x20 : U64).toNat = 32 from rfl, show (0x30 : U64).toNat = 48 from rfl, ext_0])
macro "pick" : tactic => `(tactic| repeat first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

omit h in
theorem away {s i j : U64} {k n : Nat} (g : (j.toNat + n ≤ i.toNat ∨ i.toNat + k ≤ j.toNat) ∧ i.toNat + k ≤ 2 ^ 63 ∧ j.toNat + n ≤ 2 ^ 63) (hk : 0 < k := by decide) : Apart (s + i) k (s + j) n := by
  have e : s + i - (s + j) = i - j := by bv_omega
  unfold Apart; rw [e]
  rcases g with ⟨g | g, g2, g3⟩
  · rw [sub_ge (by omega)]; omega
  · rw [sub_lt (by omega)]; omega
omit h in
theorem away0 {s i : U64} {k n : Nat} (g : n ≤ i.toNat ∧ i.toNat + k ≤ 2 ^ 63) : Apart (s + i) k s n := by
  have e : s + i - s = i := by bv_omega
  unfold Apart; rw [e]; omega
-- the frame seen from the record
theorem region' {o k : U64} {n j : Nat} (ho : o.toNat + n ≤ 16) (hk : k.toNat + j ≤ 64) (hj : 0 < j := by decide) (h0 : 0 < n := by decide) : Apart (S c + k) j (c.x0 + o) n := by
  have e : S c + k - (c.x0 + o) = k - ((c.x0 - S c) + o) := by
    conv => lhs; rw [apart_sum c.x0 (S c), BitVec.add_assoc]
    exact cancel (S c) k _
  obtain ⟨x, y⟩ := h.a'
  unfold Apart; rw [e]; clear e
  generalize c.x0 - S c = A at *
  have p : (A + o).toNat = A.toNat + o.toNat := add_nat (by omega)
  have q : (k - (A + o)).toNat = 2 ^ 64 - (A + o).toNat + k.toNat := sub_lt (by omega)
  rw [q, p]; omega
theorem region'0 {k : U64} {n j : Nat} (ho : n ≤ 16) (hk : k.toNat + j ≤ 64) (hj : 0 < j := by decide) (h0 : 0 < n := by decide) : Apart (S c + k) j c.x0 n := by
  have := region' h (o := 0#64) (k := k) (n := n) (j := j) (by show 0 + n ≤ 16; omega) hk hj h0; rwa [BitVec.add_zero] at this
omit h in
theorem ld8_in {w : Nat} {m : Mem} {s i j : U64} {n : Nat} {v : BitVec w} (g : j.toNat ≤ i.toNat ∧ i.toNat < j.toNat + n) : ld8 (put m (s + j) n v) (s + i) = v.extractLsb' (8 * (i.toNat - j.toNat)) 8 := by
  have e : (s + i - (s + j)).toNat = i.toNat - j.toNat := by rw [show s + i - (s + j) = i - j by bv_omega, sub_ge g.1]
  show (put _ _ _ _).byte _ = _; rw [byte_put (by rw [e]; omega), e]
omit h in
theorem ld8_in0 {m : Mem} {s i : U64} {n : Nat} (g : i.toNat < n) : ld8 (put m s n 0#64) (s + i) = 0#8 := by
  have e : (s + i - s).toNat = i.toNat := by rw [show s + i - s = i by bv_omega]
  show (put _ _ _ _).byte _ = _; rw [byte_put (by rw [e]; exact g), ext_0]

theorem r1 : ld8 (M1 c m) (c.x0 + 0x6) = 0#8 :=
  (ld8_far (away0 (by decide))).trans ((ld8_far (away (by decide))).trans (ld8_in0 (by decide)))
theorem r2 : ld8 (M2 c m) (S c + 0xe) = (rest c m).extractLsb' 0 8 :=
  (ld8_far (region' h (by decide) (by decide))).trans <| (ld8_far (region'0 h (by decide) (by decide))).trans <| (ld8_far (region' h (by decide) (by decide))).trans <|
  (ld8_far (region'0 h (by decide) (by decide))).trans <| (ld8_far (away (by decide))).trans <| (ld8_far (away (by decide))).trans <| (ld8_far (away (by decide))).trans <|
  (ld8_far (away (by decide))).trans (ld8_in (by decide))
theorem r3 : ld8 (put (M2 c m) (S c + 0xc) 2 0#16) (c.x0 + 0x7) = 0#8 :=
  (ld8_far (region h.a' (by decide) (by decide))).trans <| (ld8_far (away (by decide))).trans <| (ld8_far (away0 (by decide))).trans <| (ld8_far (away (by decide))).trans (ld8_in0 (by decide))
theorem r4 : ld8 (M5 c m) (S c + 0xf) = (rest c m).extractLsb' 8 8 :=
  (ld8_far (region' h (by decide) (by decide))).trans <| (ld8_far (away (by decide))).trans <| (ld8_far (away (by decide))).trans <|
  (ld8_far (region' h (by decide) (by decide))).trans <| (ld8_far (region'0 h (by decide) (by decide))).trans <| (ld8_far (region' h (by decide) (by decide))).trans <|
  (ld8_far (region'0 h (by decide) (by decide))).trans <| (ld8_far (away (by decide))).trans <| (ld8_far (away (by decide))).trans <| (ld8_far (away (by decide))).trans <|
  (ld8_far (away (by decide))).trans (ld8_in (by decide))
theorem r5 : ld64 (M7 c m) (S c + 0x10) = 0#64 :=
  (ld64_far (region' h (by decide) (by decide))).trans <| (ld64_far (away (by decide))).trans <| (ld64_far (region' h (by decide) (by decide))).trans <| (ld64_far (away (by decide))).trans <|
  (ld64_far (away (by decide))).trans <| (ld64_far (region' h (by decide) (by decide))).trans <| (ld64_far (region'0 h (by decide) (by decide))).trans <| (ld64_far (region' h (by decide) (by decide))).trans <|
  (ld64_far (region'0 h (by decide) (by decide))).trans <| (ld64_far (away (by decide))).trans ld64_put

omit h in
set_option maxHeartbeats 2000000 in
theorem layout (t u : Nat) (o b0 b6 b7 r0 c0 p1 : U8) (x : (t < 64 → 16 ≤ u) ∧ (u < 16 → 64 ≤ t)) (v0 : u < 4 → o = b0) (v4 : 4 ≤ u ∧ u < 6 → o = 0#8) (v6 : u = 6 → o = b6) (v7 : u = 7 → o = b7)
    (v8 : 8 ≤ u ∧ u < 16 → o = 0#8) :
    (if 16 ≤ t ∧ t < 16 + 8 then 0#8 else if 8 ≤ u ∧ u < 8 + 8 then 0#8 else if 15 ≤ t ∧ t < 15 + 1 then 0#8 else if 7 ≤ u ∧ u < 7 + 1 then b7 else if 14 ≤ t ∧ t < 14 + 1 then 0#8 else
      if 6 ≤ u ∧ u < 6 + 1 then b6 else if 8 ≤ t ∧ t < 8 + 4 then 0#8 else if 12 ≤ t ∧ t < 12 + 2 then 0#8 else if 4 ≤ u ∧ u < 4 + 2 then 0#8 else if u < 4 then b0 else
      if 8 ≤ u ∧ u < 8 + 8 then 0#8 else if u < 8 then 0#8 else if 24 ≤ t ∧ t < 24 + 8 then 0#8 else if 16 ≤ t ∧ t < 16 + 8 then 0#8 else if 12 ≤ t ∧ t < 12 + 2 then 0#8 else
      if 8 ≤ t ∧ t < 8 + 4 then c0 else if 14 ≤ t ∧ t < 14 + 2 then r0 else if 32 ≤ t ∧ t < 32 + 16 then p1 else o) =
    (if 8 ≤ t ∧ t < 8 + 24 then 0#8 else if 32 ≤ t ∧ t < 32 + 16 then p1 else o) := by
  by_cases c : u < 16
  · have x := x.2 c

    rcases (by omega : u < 4 ∨ (4 ≤ u ∧ u < 6) ∨ u = 6 ∨ u = 7 ∨ (8 ≤ u ∧ u < 16)) with e | e | e | e | e
    · rw [v0 e]; clear v0 v4 v6 v7 v8; pick
    · rw [v4 e]; clear v0 v4 v6 v7 v8; pick
    · rw [v6 e]; clear v0 v4 v6 v7 v8; pick
    · rw [v7 e]; clear v0 v4 v6 v7 v8; pick
    · rw [v8 e]; clear v0 v4 v6 v7 v8; pick
  · clear x v0 v4 v6 v7 v8
    rcases (by omega : t < 8 ∨ (8 ≤ t ∧ t < 12) ∨ (12 ≤ t ∧ t < 14) ∨ t = 14 ∨ t = 15 ∨ (16 ≤ t ∧ t < 24) ∨ (24 ≤ t ∧ t < 32) ∨ (32 ≤ t ∧ t < 48) ∨ 48 ≤ t) with
      e | e | e | e | e | e | e | e | e <;> pick
set_option maxHeartbeats 2000000 in
theorem back_to : M10 c m = F c m := by
  have z4 : Zero m (c.x0 + 0x4) 2 := of_ld16 h.id
  have z8 : Zero m (c.x0 + 0x8) 8 := of_ld64 h.owner
  refine mem_ext rfl fun p => ?_
  have x := cross h p
  have v7 : (p - c.x0).toNat = 7 → m.byte p = ((rest c m).extractLsb' 8 8).extractLsb' (8 * (p - (c.x0 + 0x7)).toNat) 8 := fun e => by
    have e : p = c.x0 + 0x7 := by bv_omega
    subst e; unfold rest; rw [high_ld16, BitVec.sub_self, show c.x0 + 0x6 + 1 = c.x0 + 0x7 by bv_omega]; simp
  have v6 : (p - c.x0).toNat = 6 → m.byte p = ((rest c m).extractLsb' 0 8).extractLsb' (8 * (p - (c.x0 + 0x6)).toNat) 8 := fun e => by
    have e : p = c.x0 + 0x6 := by bv_omega
    subst e; unfold rest; rw [low_ld16, BitVec.sub_self]; simp
  have v4 : 4 ≤ (p - c.x0).toNat ∧ (p - c.x0).toNat < 6 → m.byte p = 0#8 := fun e => z4 p ((within _ _ 0x4 2 (by decide)).mpr e)
  have v8 : 8 ≤ (p - c.x0).toNat ∧ (p - c.x0).toNat < 16 → m.byte p = 0#8 := fun e => z8 p ((within _ _ 0x8 8 (by decide)).mpr e)
  have v0 : (p - c.x0).toNat < 4 → m.byte p = (count c m).extractLsb' (8 * (p - c.x0).toNat) 8 := fun e => by
    unfold count; rw [byte_ld32 _ _ _ e]; congr 1; bv_omega
  clear z4 z8
  tests
  generalize ((rest c m).extractLsb' 8 8).extractLsb' (8 * (p - (c.x0 + 0x7)).toNat) 8 = b7 at *
  generalize ((rest c m).extractLsb' 0 8).extractLsb' (8 * (p - (c.x0 + 0x6)).toNat) 8 = b6 at *
  generalize (count c m).extractLsb' (8 * (p - c.x0).toNat) 8 = b0 at *
  generalize (rest c m).extractLsb' _ 8 = r0
  generalize (count c m).extractLsb' _ 8 = c0
  generalize (of64 c.x29 c.x30).extractLsb' _ 8 = p1
  generalize m.byte p = o at *
  generalize (p - S c).toNat = t at *
  generalize (p - c.x0).toNat = u at *
  exact layout t u o b0 b6 b7 r0 c0 p1 x v0 v4 v6 v7 v8

def gone (c : Ctx) : Ctx := { c with x0 := 0#64, x8 := 0#64, x9 := 0#64, x10 := 0#64, x11 := 0#64 }
theorem epilogue (k : Ctx) (r : Linear.R) (rs : r.sp = S c) (r0 : r.x0 = 0#64) (r10 : r.x10 = 0#64) (r11 : r.x11 = 0#64) (r8 : r.x8 = 0#64) (r19 : r.x19 = c.x0) (r9 : r.x9 = (count c m).setWidth 64) :
    Linear.Old.L134 ⟨k, E c m, r⟩ = .goto .L178 ⟨k, F c m, { r with x10 := 0#64, x8 := 0#64, x9 := 0#64 }⟩ := by
  have pi {w : Nat} (x : Mem) (a : U64) (n : Nat) (v : BitVec w) (b : U64) (k j : Nat) : inside (put x a n v) b k j = inside x b k j := rfl
  have pe (b : U64) (k j : Nat) : inside (E c m) b k j = inside m b k j := rfl
  have p1 (b : U64) (k j : Nat) : inside (M1 c m) b k j = inside m b k j := rfl
  have p2 (b : U64) (k j : Nat) : inside (M2 c m) b k j = inside m b k j := rfl
  have p4 (b : U64) (k j : Nat) : inside (M4 c m) b k j = inside m b k j := rfl
  have p5 (b : U64) (k j : Nat) : inside (M5 c m) b k j = inside m b k j := rfl
  have p7 (b : U64) (k j : Nat) : inside (M7 c m) b k j = inside m b k j := rfl
  have w1 (x : U32) : (x.setWidth 64).setWidth 32 = x := by simp
  have w2 (x : U8) : (((x.setWidth 32).setWidth 64).setWidth 32).setWidth 8 = x := by simp
  have w3 : ((0#64).setWidth 32).setWidth 16 = 0#16 := rfl
  have w4 : (0#64).setWidth 32 = 0#32 := rfl
  have w5 : (((0#8).setWidth 32).setWidth 64) = 0#64 := rfl
  have w6 : ((0#64).setWidth 32).setWidth 8 = 0#8 := rfl
  have w7 : (0#32).setWidth 16 = 0#16 := rfl
  have w8 : (0#32).setWidth 8 = 0#8 := rfl
  have d1 : put (E c m) c.x0 4 (count c m) = M1 c m := rfl
  have d2 : put (M1 c m) (c.x0 + 0x4) 2 0#16 = M2 c m := rfl
  have d4 : put (put (M2 c m) (S c + 0xc) 2 0#16) (S c + 0x8) 4 0#32 = M4 c m := rfl
  have d5 : put (M4 c m) (c.x0 + 0x6) 1 ((rest c m).extractLsb' 0 8) = M5 c m := rfl
  have d7 : put (put (M5 c m) (S c + 0xe) 1 0#8) (c.x0 + 0x7) 1 ((rest c m).extractLsb' 8 8) = M7 c m := rfl
  have d10 : put (put (put (M7 c m) (S c + 0xf) 1 0#8) (c.x0 + 0x8) 8 0#64) (S c + 0x10) 8 0#64 = F c m := back_to h
  have hs := h.s; have ha := h.ia
  unfold Linear.Old.L134; dsimp only; rw [rs, r0, r10, r11, r8, r19, r9]
  simp only [st64, st32, st16, st8, pi, pe, p1, p2, p4, p5, p7, h.sa, h.aa, ha 0 4 (by decide) (by decide), ha 6 1 (by decide) (by decide), ha 4 2 (by decide) (by decide), ha 7 1 (by decide) (by decide), ha 8 8 (by decide) (by decide),
    hs 14 1 (by decide) (by decide), hs 12 2 (by decide) (by decide), hs 8 4 (by decide) (by decide), hs 15 1 (by decide) (by decide), hs 16 8 (by decide) (by decide), Bool.not_true, Bool.false_eq_true, ite_false,
    w1, w3, w4, w7, w8, show ∀ x : U8, (x.setWidth 32).setWidth 8 = x from fun x => by simp, d1, r1 h, w5, w6, d2, r2 h, r3 h, d4, w2, d5, r4 h, d7, r5 h, d10, bne_self_eq_false, Bool.not_false, ite_true]

theorem insert {σ : Type} {call : World σ} (is : Is call 0x2705ea8 Linear.Old.step Linear.Old.entry) (w : σ) :
    call w (.guest 0x2705ea8) c m = .ret w (gone c) (F c m) 0 := by
  let c1 : Ctx := { c with x29 := S c + 0x20#64, sp := S c }
  let r1 := { linearR c m with x0 := 0#64 }
  have l : ld128 (F c m) (S c + 0x20) = of64 c.x29 c.x30 := (ld128_far (by apart)).trans ld128_put
  have p1 (b : U64) (k j : Nat) : inside (F c m) b k j = inside m b k j := rfl
  have back : S c + 0x40#64 = c.sp := by show c.sp - 0x40#64 + 0x40#64 = c.sp; bv_omega
  have r : Runs call Linear.Old.step (Linear.Old.entry c m) w (.ret w (gone c) (F c m) 0) := by
    refine Runs.eval (l := .L44) (by rw [entry_eq h]; rfl) ?_
    refine Runs.eval (l := .L134) (s := ⟨c1, E c m, r1⟩) (by show (Linear.Old.L44 _).eval call w = _; rfl) ?_
    refine Runs.eval (l := .L178) (by show (Linear.Old.L134 _).eval call w = _; rw [epilogue h _ _ rfl rfl rfl rfl rfl rfl rfl]; rfl) ?_
    refine Runs.eval (l := .L190) (s := ⟨gone c1, F c m, { r1 with x10 := 0#64, x8 := 0#64, x9 := 0#64 }⟩) (by show (Linear.Old.L178 _).eval call w = _; rfl) ?_
    refine Runs.now ?_
    show (Linear.Old.L190 _).eval call w = _
    unfold Linear.Old.L190; dsimp only [r1, c1, linearR, gone]
    simp only [p1, h.sa, h.s 32 16 (by decide) (by decide), Bool.not_true, Bool.false_eq_true, ite_false, l, lane_of64_0, lane_of64_1, back]
    rfl
  have r := is w c m _ r
  simp only [Step.eval, Sum.inr.injEq] at r
  revert r
  cases call w (.guest 0x2705ea8) c m <;> simp only [Answer.final, reduceCtorEq, false_implies, Final.ret.injEq, and_imp]
  rintro rfl rfl rfl rfl; rfl
end Lin

section
open Insert
namespace Ins

theorem sub64 (a : U64) : (add64 a 0xffffffffffffffe7#64 1#32).1 = a - 0x18#64 := by
  unfold add64 addc; dsimp only; rw [show (1#32).setWidth 64 = 1#64 from rfl]; bv_omega
theorem size_lt (m : Mem) : (m.size <<< 16).toNat < 2 ^ 64 := BitVec.isLt _

/-! `z` is the state at the head of the loop. The n-th record from here, and the bytes left before it: -/
section
variable (z : St R)
def rcd (n : Nat) : U64 := z.r.x22 + BitVec.ofNat 64 (24 * n)
def bytes (n : Nat) : U64 := z.r.x20 - BitVec.ofNat 64 (24 * n)
def clear (n : Nat) : Prop := BitVec.ule 0x18#64 (bytes z n) = true ∧ (((ld16 z.m (rcd z n + 0x4)).setWidth 64 ||| ld64 z.m (rcd z n + 0x8)) != 0#64) = false
structure Ready : Prop where
  sp0 : 64 < z.r.sp.toNat
  sp1 : z.r.sp.toNat + 144 ≤ (z.m.size <<< 16).toNat
  csp : z.c.sp = z.r.sp
  some_ : 24 ≤ z.r.x20.toNat
  top : z.r.x22.toNat + z.r.x20.toNat ≤ (z.m.size <<< 16).toNat
  far : z.r.x22.toNat + z.r.x20.toNat ≤ z.r.sp.toNat - 64 ∨ z.r.sp.toNat + 144 ≤ z.r.x22.toNat
  bytes_ : z.r.bytes_ = 0
  p_ : z.r.p_ = 0
def mark : U64 := 0x27051c4#64
def callCtx (c : Ctx) (n : Nat) : Ctx :=
  { c with
    x0 := rcd z n, x20 := bytes z n, x21 := z.r.x21, x22 := rcd z n, x30 := mark
    x23 := z.r.x23, x24 := z.r.x24, x25 := z.r.x25, x26 := z.r.x26, x27 := z.r.x27, x28 := z.r.x28
    v8 := z.r.v8, v9 := z.r.v9, v10 := z.r.v10, v11 := z.r.v11, v12 := z.r.v12, v13 := z.r.v13, v14 := z.r.v14, v15 := z.r.v15 }
def after (n : Nat) := Lin.gone (callCtx z z.c n)
def stop (n : Nat) : St R := ⟨after z n, Lin.F (after z n) z.m, { z.r with x0 := rcd z n, x20 := bytes z (n + 1), x22 := rcd z (n + 1) }⟩
structure At (n : Nat) (t : St R) : Prop where
  m : t.m = z.m ∨ ∃ d : Ctx, d.sp = z.r.sp ∧ t.m = Lin.F d z.m
  c : ∀ j, Lin.gone (callCtx z t.c j) = after z j
  r : ∃ x0, t.r = { z.r with x0 := x0, x20 := bytes z n, x22 := rcd z n }
end
theorem F_again (c d : Ctx) (m : Mem) (e : d.sp = c.sp) : Lin.F c (Lin.F d m) = Lin.F c m := by
  have z (i : Nat) : (0#192).extractLsb' i 8 = 0#8 := by apply BitVec.eq_of_getLsbD_eq; intro j hj; simp
  unfold Lin.F Lin.P Lin.S; rw [e]; generalize c.sp - 0x40#64 = s
  simp only [put, Mem.mk.injEq, and_true, z]
  funext p
  by_cases a : (p - (s + 0x8)).toNat < 24 <;> by_cases b : (p - (s + 0x20)).toNat < 16 <;> simp only [a, b, ite_true, ite_false]
theorem F_same (c : Ctx) (m : Mem) : Same (Lin.S c) 64 m (Lin.F c m) := (Same.refl.put (by bv_omega)).put (by bv_omega)
theorem stop_at {z : St R} (h : Ready z) (n : Nat) : At z (n + 1) (stop z n) :=
  ⟨.inr ⟨after z n, h.csp, rfl⟩, fun _ => rfl, ⟨_, rfl⟩⟩
theorem at_0 (z : St R) : At z 0 z := by
  refine ⟨.inl rfl, fun _ => rfl, ⟨z.r.x0, ?_⟩⟩
  have a : rcd z 0 = z.r.x22 := by unfold rcd; simp
  have b : bytes z 0 = z.r.x20 := by unfold bytes; simp
  rw [a, b]

variable {z : St R} (h : Ready z)
include h
theorem span {n : Nat} (g : ∀ j, j < n → clear z j) : 24 * n ≤ z.r.x20.toNat ∧ (rcd z n).toNat = z.r.x22.toNat + 24 * n ∧ (bytes z n).toNat = z.r.x20.toNat - 24 * n := by
  have t := h.top; have E := size_lt z.m
  induction n with
  | zero => unfold rcd bytes; simp
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih fun j hj => g j (by omega)
    have q := (g n (by omega)).1
    simp only [BitVec.ule, decide_eq_true_eq] at q
    have q : 24 ≤ (bytes z n).toNat := q
    have k : 24 * (n + 1) ≤ z.r.x20.toNat := by omega
    refine ⟨k, ?_, ?_⟩
    · unfold rcd; exact (add_nat (by rw [BitVec.toNat_ofNat]; omega)).trans (by rw [BitVec.toNat_ofNat]; omega)
    · unfold bytes; exact (sub_ge (by rw [BitVec.toNat_ofNat]; omega)).trans (by rw [BitVec.toNat_ofNat]; omega)
omit h in
theorem next (n : Nat) : rcd z n + 0x18#64 = rcd z (n + 1) ∧ bytes z n - 0x18#64 = bytes z (n + 1) := by unfold rcd bytes; constructor <;> bv_omega

theorem inside_range {a : U64} {k n : Nat} (hn : 0 < n) (hi : a.toNat + k + n ≤ z.r.x22.toNat + z.r.x20.toNat) : inside z.m a k n = true ∧ at' a = a :=
  near (by have := h.top; omega) hn
theorem apart_frame {a : U64} {n : Nat} (l : z.r.x22.toNat ≤ a.toNat) (hi : a.toNat + n ≤ z.r.x22.toNat + z.r.x20.toNat) (hn : 0 < n := by decide) : Apart a n (z.r.sp - 0x40#64) 64 := by
  have s0 := h.sp0; have s1 := h.sp1; have t := h.top; have E := size_lt z.m; have f := h.far
  have : (z.r.sp - 0x40#64).toNat = z.r.sp.toNat - 64 := sub_ge (by show 64 ≤ _; omega)
  exact apart_nat (by omega) (by have := z.r.sp.isLt; omega) hn

variable {σ : Type} {call : World σ} (is : Is call 0x2705ea8 Linear.Old.step Linear.Old.entry) (w : σ)
include is
-- the original's way round for one empty stack: back to the head, or out behind the last one
theorem one_record {n : Nat} (g : ∀ j, j ≤ n → clear z j) {t : St R} (a : At z n t) : (Old.L138 t).eval call w =
    if (bytes z (n + 1) != 0#64) = true then .inl (w, .L138, stop z n) else .inl (w, .L15c, ⟨after z n, (stop z n).m, (stop z n).r⟩) := by
  obtain ⟨k0, l0, b0⟩ := span h (n := n) fun j hj => g j (by omega)
  obtain ⟨k1, l1, b1⟩ := span h (n := n + 1) fun j hj => g j (by omega)
  have E := size_lt z.m; have tp := h.top; have s0 := h.sp0; have s1 := h.sp1
  obtain ⟨tc, tm, tr⟩ := t
  obtain ⟨fm, ec, ⟨x0, er⟩⟩ := a
  dsimp only at fm ec er; subst er
  have sm : Same (z.r.sp - 0x40#64) 64 z.m tm := by
    rcases fm with e | ⟨d, e, f⟩
    · rw [e]; exact Same.refl
    · rw [f, ← e]; exact F_same d z.m
  have ins (p : U64) (k j : Nat) : inside tm p k j = inside z.m p k j := by
    rcases fm with e | ⟨d, _, f⟩
    · rw [e]
    · rw [f]; rfl
  have q := (g n (Nat.le_refl _)).2
  have q : ((ld16 z.m (rcd z n + 0x4)).setWidth 64 ||| ld64 z.m (rcd z n + 0x8)) = 0#64 := by simpa using q
  rw [BitVec.or_eq_zero_iff] at q
  have n4 : (rcd z n + 0x4).toNat = (rcd z n).toNat + 4 := add_nat (by show _ + 4 < _; omega)
  have n8 : (rcd z n + 0x8).toNat = (rcd z n).toNat + 8 := add_nat (by show _ + 8 < _; omega)
  have se : z.c.sp - 0x40#64 = z.r.sp - 0x40#64 := by rw [h.csp]
  have sn : (z.r.sp - 0x40#64).toNat = z.r.sp.toNat - 64 := sub_ge (by show 64 ≤ _; omega)
  let c1 := callCtx z tc n
  have done : Lin.gone c1 = after z n := ec n
  have sp : c1.sp = z.c.sp := by have e := congrArg Ctx.sp done; exact e
  have cl : Lin.Clear c1 tm := by
    constructor
    · show ld16 tm (rcd z n + 0x4) = 0#16
      rw [← sm.ld16 (apart_frame h (by omega) (by omega))]
      exact wide16 q.1
    · show ld64 tm (rcd z n + 0x8) = 0#64
      rw [← sm.ld64 (apart_frame h (by omega) (by omega))]; exact q.2
    · show Apart (rcd z n) 16 (c1.sp - 0x40#64) 64
      rw [sp, se]; exact apart_frame h (by omega) (by omega)
    · intro k j hj hk; show inside tm (c1.sp - 0x40#64) k j = true; rw [sp, se, ins]; exact (near (by omega) hj).1
    · intro k j hj hk; show inside tm (rcd z n) k j = true; rw [ins]; exact (inside_range h (a := rcd z n) hj (by omega)).1
    · show at' (c1.sp - 0x40#64) = c1.sp - 0x40#64
      rw [sp, se]; exact (near (m := z.m) (k := 0) (n := 1) (by omega) (by decide)).2
    · exact (inside_range h (a := rcd z n) (k := 0) (n := 1) (by decide) (by omega)).2
  have fe : Lin.F c1 tm = Lin.F (after z n) z.m := by
    change Lin.F (Lin.gone c1) tm = _
    rw [done]
    rcases fm with e | ⟨d, e1, e2⟩
    · rw [e]
    · rw [e2, F_again _ _ _ (by show d.sp = z.c.sp; rw [e1, h.csp])]
  have ca := Lin.insert cl is w
  rw [fe, done] at ca
  have cnd : csub64 (bytes z n) 0x18#64 1 = (bytes z (n + 1) != 0#64) := by
    show (bytes z n != 0x18#64) = _
    rw [← (next n).2]
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    constructor <;> intro x y <;> apply x <;> bv_omega
  delta Old.L138; dsimp only
  simp only [BitVec.zero_or, lane_of64_0, lane_of64_1, Step.eval]
  dsimp only [c1, callCtx, mark] at ca
  rw [ca]
  simp only [sub64, cnd, (next n).1, (next n).2]
  split
  · rfl
  · rfl
end Ins
end

section
open Insert
namespace Ins

abbrev scratch (l : L) (r : R) : R :=
  match l with
  | .Lb8 | .L304 | .L384 => r
  | .L28c => { r with x11 := 0#64 }
  | _ => { r with x10 := 0#64, x11 := 0#64 }

variable {σ : Type} {call : World σ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem old_scratch (l : L) (s : St R) : Alike call scratch (Old.step l s) (Old.step l { s with r := scratch l s.r }) := by
  cases l <;> first | with_reducible exact alike_same | skip
  all_goals as_aux_lemma => compare_blocks

def inner : L → Bool | .L138_1 | .L138_3 | .L138_4 => true | _ => false
abbrev Clean (r : R) : Prop := r.bytes_ = 0 ∧ r.p_ = 0
structure I (l : L) (s : St R) : Prop where
  out : inner l = false
  clean : Clean s.r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem keeps (w : σ) (l : L) (s : St R) (h : I l s) : Leads call (fun _ => I) (fun _ => True) (Old.step l s) w := by
  cases l <;> first | exact absurd h.out (by decide) | skip
  all_goals as_aux_lemma =>
    have k := h.clean
    leads
    all_goals exact ⟨rfl, k⟩
theorem entry_keeps (c : Ctx) (m : Mem) (w : σ) : Leads call (fun _ => I) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem cleaned (r : R) (a : r.bytes_ = 0) (b : r.p_ = 0) : ({ r with bytes_ := 0, p_ := 0 } : R) = r := by
  cases r; dsimp only at a b; subst a; subst b; rfl
def scan (z : St R) (n : Nat) : St R := ⟨z.c, z.m, { z.r with bytes_ := bytes z n, p_ := rcd z n }⟩
theorem enters (z : St R) (l : Clean z.r) : New.L138 z = .goto .L138_1 z ∨ (New.L138 z = .goto .L138_4 (scan z 0) ∧ Ready z) := by
  have E := size_lt z.m
  delta New.L138; dsimp only
  split
  · exact .inl rfl
  · rename_i c
    right
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, bne_eq_false_iff_eq, bne_iff_ne, BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩ := c
    generalize he : (z.m.size <<< 16) = e at *
    have k1 : (0x400#64).toNat = 1024 := rfl; have k2 : (0x40#64).toNat = 64 := rfl; have k3 : (0x90#64).toNat = 144 := rfl; have k4 : (0x18#64).toNat = 24 := rfl
    have t10 : z.r.x22.toNat ≤ e.toNat - z.r.x20.toNat := by have := sub_ge (b := e) (f := z.r.x20) (by omega); omega
    have t5 : z.r.sp.toNat + 144 ≤ e.toNat := by have := sub_ge (b := e) (f := 0x90#64) (by omega); omega
    refine ⟨?_, ⟨by omega, by rw [he]; exact t5, by simpa using c3, by omega, by rw [he]; omega, ?_, l.1, l.2⟩⟩
    · unfold scan rcd bytes; simp
    · have s1 : (z.r.sp - 0x40#64).toNat = z.r.sp.toNat - 64 := sub_ge (by omega)
      have s2 : (z.r.sp + 0x90#64).toNat = z.r.sp.toNat + 144 := add_nat (by omega)
      have s3 : (z.r.x22 + z.r.x20).toNat = z.r.x22.toNat + z.r.x20.toNat := add_nat (by omega)
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at c11
      rw [s1, s2, s3] at c11
      omega

variable {z : St R} (h : Ready z)
include h
theorem scans {n : Nat} (g : ∀ j, j < n → clear z j) : (clear z n → New.L138_4 (scan z n) = .goto .L138_4 (scan z (n + 1))) ∧
    (¬clear z n → New.L138_4 (scan z n) = .goto .L138_3 (scan z n)) := by
  obtain ⟨a, b, c⟩ := span h g
  have tp := h.top; have E := size_lt z.m
  by_cases q : BitVec.ule 0x18#64 (bytes z n) = true
  · have q' : 24 ≤ (bytes z n).toNat := by simp only [BitVec.ule, decide_eq_true_eq] at q; exact q
    have i1 := inside_range h (a := rcd z n) (k := 4) (n := 2) (by decide) (by omega)
    have i2 := (inside_range h (a := rcd z n) (k := 8) (n := 8) (by decide) (by omega)).1
    delta New.L138_4; dsimp only [scan]
    simp only [q, i1.1, i1.2, i2, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, (next n).1, (next n).2]
    constructor
    · intro k; rw [if_neg (by rw [k.2]; decide)]
    · intro k; rw [if_pos]
      cases e : (((ld16 z.m (rcd z n + 0x4)).setWidth 64 ||| ld64 z.m (rcd z n + 0x8)) != 0#64)
      · exact absurd ⟨q, e⟩ k
      · rfl
  · constructor
    · intro k; exact absurd k.1 q
    · intro _; delta New.L138_4; dsimp only [scan]; rw [if_neg q]
theorem leaves_0 : New.L138_3 (scan z 0) = .goto .L138_1 z := by
  have e : rcd z 0 = z.r.x22 := by unfold rcd; simp
  delta New.L138_3; dsimp only [scan]
  rw [e, beq_self_eq_true, if_pos rfl]
  exact congrArg (fun r => Step.goto L.L138_1 ⟨z.c, z.m, r⟩) (cleaned z.r h.bytes_ h.p_)
def last (z : St R) (n : Nat) : St R :=
  ⟨{ z.c with x10 := 0#64, x11 := 0#64 }, z.m, { scratch .L138 z.r with x20 := bytes z n, x22 := rcd z n }⟩

-- An empty run at the end still calls the helper on its last record.
omit h in
example (c : Ctx) (m : Mem) (r : R) :
    New.L138_3 ⟨c, m, { r with x22 := 64, x20 := 48, p_ := 112, bytes_ := 0 }⟩ =
    .goto .L138_1 ⟨{ c with x10 := 0, x11 := 0 }, m, { r with x22 := 88, x20 := 24, x10 := 0, x11 := 0, p_ := 0, bytes_ := 0 }⟩ := by simp [New.L138_3]

theorem leaves_n {n : Nat} (g : ∀ j, j ≤ n → clear z j) :
    New.L138_3 (scan z (n + 1)) = .goto .L138_1 (last z n) := by
  obtain ⟨k1, l1, b1⟩ := span h (n := n + 1) fun j hj => g j (by omega)
  have ne : (rcd z (n + 1) == z.r.x22) = false := by rw [beq_eq_false_iff_ne]; intro e; rw [e] at l1; omega
  have rb : rcd z (n + 1) - 0x18#64 = rcd z n := by rw [← (next n).1]; bv_omega
  have bb : bytes z (n + 1) + 0x18#64 = bytes z n := by rw [← (next n).2]; bv_omega
  delta New.L138_3; dsimp only [scan]
  rw [ne, ite_eq_right (by decide), rb, bb]
  exact congrArg (fun r => Step.goto L.L138_1 ⟨(last z n).c, z.m, r⟩) (cleaned (last z n).r h.bytes_ h.p_)

theorem new_chain (w : σ) {N : Nat} (all : ∀ j, j < N → clear z j) (no : ¬clear z N) (k : Nat) :
    ∀ n, n + k = N → ∃ a, Comes call New.step a (New.L138_4 (scan z n)) w w .L138_3 (scan z N) := by
  induction k with
  | zero => intro n e; obtain rfl : n = N := by omega
            exact ⟨0, by rw [(scans h all).2 no]; rfl⟩
  | succ k ih =>
    intro n e
    obtain ⟨a, q⟩ := ih (n + 1) (by omega)
    exact ⟨a + 1, w, .L138_4, _, by rw [(scans h fun j hj => all j (by omega)).1 (all n (by omega))]; rfl, q⟩
-- the original after record N, where the last step leaves the loop if no byte is left
theorem old_chain (is : Is call 0x2705ea8 Linear.Old.step Linear.Old.entry) (w : σ) {N : Nat} (all : ∀ j, j ≤ N → clear z j) {l' : L} {z' : St R}
    (last : (if (bytes z (N + 1) != 0#64) = true then (.inl (w, .L138, stop z N) : σ × L × St R ⊕ Final σ L R) else .inl (w, .L15c, ⟨after z N, (stop z N).m, (stop z N).r⟩)) = .inl (w, l', z')) (k : Nat) :
    ∀ n t, At z n t → n + k = N → ∃ a, Comes call Old.step a (Old.L138 t) w w l' z' := by
  induction k with
  | zero => intro n t a e; obtain rfl : n = N := by omega
            exact ⟨0, by show (Old.L138 t).eval call w = _; rw [one_record h is w all a]; exact last⟩
  | succ k ih =>
    intro n t a e
    obtain ⟨b, q⟩ := ih (n + 1) _ (stop_at h n) (by omega)
    have o := one_record h is w (fun j hj => all j (by omega)) a
    have m : (bytes z (n + 1) != 0#64) = true := by
      have c := (all (n + 1) (by omega)).1
      simp only [BitVec.ule, decide_eq_true_eq] at c
      rw [bne_iff_ne]; intro e; rw [e] at c; exact absurd c (by decide)
    rw [if_pos m] at o
    exact ⟨b + 1, w, .L138, _, o, q⟩
omit h

theorem shared (l : L) (s : St R) (h : inner l = false) (n : l ≠ .L138) : Old.step l s = New.step l s := by
  cases l <;> first | exact absurd rfl n | exact absurd h (by decide) | rfl
theorem meets (is : Is call 0x2705ea8 Linear.Old.step Linear.Old.entry) (w : σ) (l : L) (s : St R) (h : I l s) : Join call Old.step New.step I l s w := by
  by_cases el : l = .L138
  case neg => apply joined; exact .same (shared l s h.out el) fun _ _ _ e => (keeps w l s h).next e
  subst el
  have text (z : St R) : Old.step .L138 z = New.step .L138_1 z := rfl
  rcases enters s h.clean with e | ⟨e, rd⟩
  · apply joined; exact meet_here (b := 0) (ly := .L138_1) (by show (New.L138 s).eval call w = _; rw [e]; rfl) (text s) (keeps w _ _ h)
  · obtain ⟨N0, n0⟩ : ∃ N, ¬clear s N := Classical.byContradiction fun no => by
      have := (span rd (n := s.r.x20.toNat + 1) fun j _ => Classical.not_not.mp fun q => no ⟨j, q⟩).1; omega
    obtain ⟨N, -, no, before⟩ := least (fun n => ¬clear s n) N0 n0
    have all (j : Nat) (hj : j < N) : clear s j := Classical.not_not.mp (before j hj)
    obtain ⟨a, y⟩ := new_chain (call := call) rd w all no N 0 (by omega)
    have y : Comes call New.step (a + 1) (New.step .L138 s) w w .L138_3 (scan s N) := ⟨w, .L138_4, _, by show (New.L138 s).eval call w = _; rw [e]; rfl, y⟩
    cases N with
    | zero => apply joined; exact meet_here (ly := .L138_1) (y.goto (k := 0) (by show (New.L138_3 _).eval call w = _; rw [leaves_0 rd]; rfl)) (text s) (keeps w _ _ h)
    | succ N =>
      have al : ∀ j, j ≤ N → clear s j := fun j hj => all j (by omega)
      have y := y.goto (k := 0) (l' := .L138_1) (s' := last s N) (w'' := w)
        (by show (New.L138_3 _).eval call w = _; rw [leaves_n rd al]; rfl)
      let z := { s with r := scratch .L138 s.r }
      have hz : Ready z := ⟨rd.sp0, rd.sp1, rd.csp, rd.some_, rd.top, rd.far, rd.bytes_, rd.p_⟩
      have a' : At z N (last s N) := ⟨.inl rfl, fun _ => rfl, ⟨_, rfl⟩⟩
      have lv := one_record hz is w (n := N) al a'
      change (New.L138_1 (last s N)).eval call w =
        if (bytes s (N + 1) != 0#64) = true then .inl (w, .L138, stop z N) else .inl (w, .L15c, stop z N) at lv
      cases m : (bytes s (N + 1) != 0#64)
      · rw [m, ite_eq_right (by decide)] at lv
        obtain ⟨b, x⟩ := old_chain rd is w al (l' := .L15c) (by rw [m]; rfl) N 0 s (at_0 s) (by omega)
        exact .inr ⟨_, _, w, .L15c, stop s N, stop z N, x, y.goto (k := 0) lv, ⟨rfl, h.clean⟩,
          fun n => same_run old_scratch n _ _ (old_scratch .L15c (stop s N)) w⟩
      · rw [m, ite_eq_left rfl] at lv
        obtain ⟨b, x⟩ := old_chain rd is w al (l' := .L138) (by rw [m]; rfl) N 0 s (at_0 s) (by omega)
        exact .inr ⟨_, _, w, .L138, stop s N, stop z N, x, y.goto (k := 0) lv, ⟨rfl, h.clean⟩,
          fun n => same_run old_scratch n _ _ (old_scratch .L138 (stop s N)) w⟩

/- Inventory::sortRange with runs of empty stacks stepped over in the final insertion pass does what it does without: for all registers,
all memory and all that its callees do, one ends exactly when the other does, in the same way (return, exception, trap), with the same
Ctx, memory and other calls. std::__unguarded_linear_insert<ItemStack*> is taken from its own emitted code. -/
theorem insertion {σ : Type} (call : World σ) (is : Is call 0x2705ea8 Linear.Old.step Linear.Old.entry) (w : σ) (c : Ctx) (m : Mem) (f : Final σ L R) :
    Runs call Old.step (Old.entry c m) w f ↔ Runs call New.step (New.entry c m) w f :=
  together I (fun w l s h => meets is w l s h) (fun _ _ _ e => (entry_keeps c m w).next e) f
end Ins
end

-- the hypotheses can be met
theorem swap_met : ∃ call : World Unit, Is call 0x27064b4 Swap.Old.step Swap.Old.entry :=
  Rt.met (fun _ l _ => by cases l <;> (as_aux_lemma => stays)) (fun _ _ _ => by stays)
theorem insert_met : ∃ call : World Unit, Is call 0x2705ea8 Linear.Old.step Linear.Old.entry :=
  Rt.met (fun _ l _ => by cases l <;> (as_aux_lemma => stays)) (fun _ _ _ => by stays)
end EmptyProof

theorem Proof.same : Spec.same :=
  ⟨EmptyProof.swap_met, EmptyProof.insert_met, fun call is w c m f => EmptyProof.partition call is w c m f,
    fun call is w c m f => EmptyProof.Ins.insertion call is w c m f⟩

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
