prelude
import Expected
import Accessed
import Spec
import Twin
import Linked
import Tiles
import GetTile
noncomputable section
open Rt Tiles
namespace TilesProof
attribute [local irreducible] add32 add64

section
theorem high_bit : ∀ i, i < 64 → (0xffffffff00000000#64).getLsbD i = decide (32 ≤ i) := by decide
theorem low_bits : ∀ i, i < 64 → (0xffffffff#64).getLsbD i = decide (i < 32) := by decide

theorem flip (x : U32) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
  show (x.toNat.testBit i ^^ (decide (i < 32) && (2 ^ 31).testBit i)) = (x + 0x80000000#32).toNat.testBit i
  rw [BitVec.toNat_add, Nat.testBit_mod_two_pow, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.add_comm, Nat.testBit_two_pow]
  by_cases e : i = 31
  · subst e; rw [Nat.testBit_two_pow_add_eq]; simp
  · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hi, show ¬31 = i by omega]

-- a pair of 32-bit halves
theorem pair_low (a : U64) (b : U32) : ((a &&& 0xffffffff00000000#64) ||| b.setWidth 64).setWidth 32 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, high_bit i (by omega), hi, show ¬32 ≤ i by omega]
theorem pair_high (a : U64) (b : U32) : ((a &&& 0xffffffff00000000#64) ||| b.setWidth 64) >>> 32 = a >>> 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h : 32 + i < 64
  · simp [high_bit _ h, BitVec.getLsbD_of_ge b (32 + i) (by omega)]
  · simp [BitVec.getLsbD_of_ge _ (32 + i) (show 64 ≤ 32 + i by omega)]
theorem pair_mask (a : U64) (b : U32) : ((a &&& 0xffffffff00000000#64) ||| b.setWidth 64) &&& 0xffffffff00000000#64 = a &&& 0xffffffff00000000#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, high_bit i hi]
  by_cases h : 32 ≤ i
  · simp [h, BitVec.getLsbD_of_ge b i h]
  · simp [h]
theorem pair_self (a : U64) : (a &&& 0xffffffff00000000#64) ||| (a.setWidth 32).setWidth 64 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, high_bit i hi]
  by_cases h : 32 ≤ i
  · simp [h, show ¬i < 32 by omega]
  · simp [h, show i < 32 by omega, hi]
theorem half_mask (a : U64) : (a >>> 32) &&& 0xffffffff#64 = a >>> 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, low_bits i hi]
  by_cases h : i < 32
  · simp [h]
  · simp [BitVec.getLsbD_of_ge a (32 + i) (by omega)]
theorem joined (a : U32) (b : U64) : (a.setWidth 64 ||| (b <<< 32)) >>> 32 = (b.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h, BitVec.getLsbD_of_ge a (32 + i) (by omega), hi]; intro; omega
  · simp [h, BitVec.getLsbD_of_ge a (32 + i) (by omega)]; intro; omega

theorem low5 (a : U64) : (a &&& 0x1f#64).toNat = a.toNat % 32 := by
  rw [BitVec.toNat_and, show (0x1f#64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem low5' (a : U32) : (a &&& 0x1f#32).toNat = a.toNat % 32 := by
  rw [BitVec.toNat_and, show (0x1f#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

-- a chunk is 32 wide: the shifted coordinate is the same all over it
theorem same_chunk (a : U32) (n : Nat) (h : a.toNat % 32 + n ≤ 31) : (a + BitVec.ofNat 32 n).sshiftRight 5 = a.sshiftRight 5 := by
  have ha := a.isLt
  have e : (a + BitVec.ofNat 32 n).toNat = a.toNat + n := by bv_omega
  have key (j : Nat) (hj : 5 ≤ j) : (a + BitVec.ofNat 32 n).getLsbD j = a.getLsbD j := by
    show (a + BitVec.ofNat 32 n).toNat.testBit j = a.toNat.testBit j
    rw [e, show j = (j - 5) + 5 by omega, Nat.testBit_add, Nat.testBit_add, show (a.toNat + n) / 2 ^ 5 = a.toNat / 2 ^ 5 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, key _ (show 5 ≤ 5 + i by omega), key _ (show 5 ≤ 32 - 1 by omega)]
theorem high_shift (a : U64) : (a.sshiftRight 37).setWidth 32 = ((a >>> 32).setWidth 32).sshiftRight 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, hi]
  by_cases h : 5 + i < 32
  · simp [h, show 37 + i < 64 by omega, show 32 + (5 + i) = 37 + i by omega, show ¬64 ≤ i by omega, show ¬32 ≤ i by omega]
  · simp [h, show ¬37 + i < 64 by omega, show ¬64 ≤ i by omega, show ¬32 ≤ i by omega]

-- what the range check computes
def outside (a b : U32) : U32 :=
  let p := (0x10000000#32 + (a <<< 8)).setWidth 64
  let q := (0x10000000#32 + (b <<< 8)).setWidth 64
  let v := (p.setWidth 32 ||| q.setWidth 32).setWidth 64
  let u := ((v.setWidth 32) >>> 29).setWidth 64 &&& 7#64
  ((u.setWidth 32).setWidth 64).setWidth 32
theorem outside_iff (a b : U32) : outside a b = 0 ↔ (0x10000000#32 + a <<< 8).toNat < 2 ^ 29 ∧ (0x10000000#32 + b <<< 8).toNat < 2 ^ 29 := by
  unfold outside; dsimp only
  generalize 0x10000000#32 + a <<< 8 = p; generalize 0x10000000#32 + b <<< 8 = q
  have hp := p.isLt; have hq := q.isLt
  have e (x : U32) : (x.setWidth 64).setWidth 32 = x := by simp
  simp only [e]
  have o : (p ||| q).toNat = p.toNat ||| q.toNat := BitVec.toNat_or ..
  have ho := (p ||| q).isLt
  have z : (((p ||| q) >>> 29).setWidth 64 &&& 7#64).setWidth 32 = (p ||| q) >>> 29 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [z]
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, o] at h
    have h : (p.toNat ||| q.toNat) / 2 ^ 29 = 0 := h
    have := Nat.left_le_or (n := p.toNat) (m := q.toNat); have := Nat.right_le_or (n := p.toNat) (m := q.toNat)
    omega
  · intro ⟨x, y⟩
    have := Nat.or_lt_two_pow x y
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, o]
    exact Nat.div_eq_of_lt this
theorem stays (a b : U32) (n : Nat) (h : b.toNat % 32 + n ≤ 31) (z : outside a b = 0) : outside a (b + BitVec.ofNat 32 n) = 0 := by
  rw [outside_iff] at *
  refine ⟨z.1, ?_⟩
  have := z.2; have := b.isLt
  bv_omega

-- the tag read as one word and as two
theorem ld32_low (m : Mem) (a : U64) : ld32 m a = (ld64 m a).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k : i / 8 < 4 := by omega
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, show i = 8 * (i / 8) + i % 8 by omega, ld64_bit _ _ _ _ (by omega) (by omega)]
  generalize i / 8 = q at *; have : i % 8 < 8 := by omega
  generalize i % 8 = t at *
  simp only [ld32, BitVec.getLsbD_append]
  match q, k with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    try (congr 1; omega)
theorem ld32_high (m : Mem) (a : U64) : ld32 m (a + 4) = (ld64 m a >>> 32).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ld32_low, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and, Bool.true_and,
    show 32 + i = 8 * (i / 8 + 4) + i % 8 by omega, ld64_bit _ _ _ _ (by omega) (by omega)]
  conv => lhs; rw [show i = 8 * (i / 8) + i % 8 by omega, ld64_bit _ _ _ _ (by omega) (by omega)]
  congr 2
  bv_omega
theorem tag_low (a b : U32) : (a.setWidth 64 ||| (b.setWidth 64 <<< 32)).setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi]
theorem tag_high (a b : U32) : ((a.setWidth 64 ||| (b.setWidth 64 <<< 32)) >>> 32).setWidth 32 = b := by rw [joined]; simp
end

section

/-! The two ways to test a tile's mask against the query's -/
theorem merge (V : V128) : setLane (V ||| of64 (lane 64 V 1) (lane 64 V 0)) 1 0#64 = of64 (lane 64 V 0 ||| lane 64 V 1) 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [setLane, lane, of64, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi]
  by_cases h : i < 64
  · simp [h, show 64 + i < 128 by omega]
  · simp [h, show i - 64 < 64 by omega]; omega
theorem zero_pair {a b : U64} (h : (a ||| b) = 0) : of64 b a = 0#128 := by
  have := BitVec.or_eq_zero_iff.mp h
  rw [this.1, this.2]; rfl

/-! The getter with its page already in the proxy: its frame, tile address and scratch registers -/
def frame (m : Mem) (sp : U64) (a : V128) : Mem := put m (sp - 0x40#64 + 0x10) 16 a
theorem frame_again (m : Mem) (sp : U64) (a b : V128) : frame (frame m sp a) sp b = frame m sp b := by
  unfold frame
  simp only [put, Mem.mk.injEq, and_true]
  funext p
  by_cases x : (p - (sp - 0x40#64 + 0x10)).toNat < 16 <;> simp only [x, ite_true, ite_false]
theorem frame_same (m : Mem) (sp : U64) (a : V128) : Same (sp - 0x40#64) 64 m (frame m sp a) := Same.refl.put (by bv_omega)

theorem below64 {sp : U64} (h : 64 < sp.toNat) : (sp - 0x40#64).toNat = sp.toNat - 64 := by bv_omega
theorem above {sp : U64} {n : Nat} (k : U64) (h : sp.toNat + 176 ≤ n) (l : n < 2 ^ 64) (hk : k.toNat < 176) : (sp + k).toNat = sp.toNat + k.toNat := by bv_omega
theorem apart_10 (sp : U64) : Apart (sp + 0x28) 4 (sp - 0x40#64) 64 := by apart
theorem apart_14 (sp : U64) : Apart (sp + 0x2c) 4 (sp - 0x40#64) 64 := by apart
theorem apart_8 (sp : U64) : Apart (sp + 0x20) 8 (sp - 0x40#64) 64 := by apart
theorem add_10 (sp : U64) : sp + 0x18#64 + 0x10 = sp + 0x28 := by bv_omega
theorem add_14 (sp : U64) : sp + 0x18#64 + 0x14 = sp + 0x2c := by bv_omega
theorem add_8 (sp : U64) : sp + 0x18#64 + 0x8 = sp + 0x20 := by bv_omega
theorem back (sp : U64) : sp - 0x40#64 + 0x40#64 = sp := by bv_omega
theorem inside_put {w : Nat} (m : Mem) (a : U64) (n : Nat) (v : BitVec w) (b : U64) (k j : Nat) : inside (put m a n v) b k j = inside m b k j := rfl
theorem low5_small (a : U64) : ((a &&& 0x1f#64).setWidth 32).setWidth 64 = a &&& 0x1f#64 := by
  apply BitVec.eq_of_toNat_eq
  have := low5 a
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, this]; omega

variable {σ : Type} {call : World σ}
section
variable (c : Ctx) (m : Mem)
-- the getter's frame, and where it goes when the proxy has the page
def saved : Mem := frame m c.sp (of64 c.x29 c.x30)
def kept : St GetTile.R :=
  ⟨c, saved c m, {
    sp := c.sp - 0x40#64, x0 := c.sp + 0x18#64, x19 := c.x1, x20 := c.sp + 0x18#64, x22 := ld64 m (c.sp + 0x20)
    x23 := c.x23, x24 := c.x24, x25 := c.x25, x26 := c.x26, x27 := c.x27, x28 := c.x28, x29 := c.sp - 0x40#64 + 0x10#64
    x8 := c.x1.sshiftRight 37, x9 := ((c.x1.setWidth 32).sshiftRight 5).setWidth 64, x10 := ((c.x1.sshiftRight 37).setWidth 32).setWidth 64
    v8 := c.v8, v9 := c.v9, v10 := c.v10, v11 := c.v11, v12 := c.v12, v13 := c.v13, v14 := c.v14, v15 := c.v15 }⟩
def gone : Ctx :=
  let x10 := (c.x1 >>> 32) &&& 0x1f#64
  let x9 := x10 + (x10 <<< 1)
  let x8 := ld64 m (c.sp + 0x20) + (c.x1 &&& 0x1f#64) * 0x60#64 + x9
  { c with x0 := x8 + 0x20#64, x8 := x8, x9 := x9, x10 := x10 }
structure Safe : Prop where
  a : inside m (c.sp - 0x40#64) 16 16 = true ∧ at' (c.sp - 0x40#64) = c.sp - 0x40#64
  e : inside m (c.sp + 0x18#64) 16 4 = true ∧ at' (c.sp + 0x18#64) = c.sp + 0x18#64
  f : inside m (c.sp + 0x18#64) 20 4 = true
  g : inside m (c.sp + 0x18#64) 8 8 = true
theorem safe {c : Ctx} {m : Mem} (g : BitVec.ult (m.size <<< 16) 0x200000#64 = false) (lo : 64 < c.sp.toNat) (hi : c.sp.toNat + 176 ≤ (m.size <<< 16).toNat) : Safe c m := by
  have x := below64 lo
  have y := above 0x18#64 hi (BitVec.isLt _) (by decide)
  have y : (c.sp + 0x18#64).toNat = c.sp.toNat + 24 := y
  exact ⟨near (by omega) (by decide), near (by omega) (by decide), (near (by omega) (by decide)).1, (near (by omega) (by decide)).1⟩

theorem enters {c : Ctx} {m : Mem} (s : Safe c m) (x0 : c.x0 = c.sp + 0x18#64) (tag0 : ld32 m (c.sp + 0x28) = (c.x1.setWidth 32).sshiftRight 5)
    (tag1 : ld32 m (c.sp + 0x2c) = ((c.x1 >>> 32).setWidth 32).sshiftRight 5) : GetTile.Old.entry c m = .goto .Ldc (kept c m) := by
  have fs := frame_same m c.sp (of64 c.x29 c.x30)
  have t1 := (fs.ld32 (apart_10 c.sp)).symm.trans tag0
  have t2 := (fs.ld32 (apart_14 c.sp)).symm.trans (tag1.trans (high_shift c.x1).symm)
  have t3 := (fs.ld64 (apart_8 c.sp)).symm
  unfold frame at t1 t2 t3
  unfold GetTile.Old.entry; dsimp only
  simp only [x0, BitVec.zero_or, lane_of64_0, lane_of64_1, st128, inside_put, s.a.1, s.a.2, s.e.1, s.e.2, s.f, s.g, Bool.not_true,
    ite_false, Bool.false_eq_true, add_10, add_14, add_8, t1, t2, t3, BitVec.shiftLeft_zero, csub_1, bne_self_eq_false, BitVec.setWidth_setWidth_of_le,
    BitVec.setWidth_eq, show (32 : Nat) ≤ 64 by decide]
  rfl

theorem leaves_ {c : Ctx} {m : Mem} (s : Safe c m) : GetTile.Old.Ldc (kept c m) = .ret (gone c m) (saved c m) 0 := by
  have l : ld128 (saved c m) (c.sp - 0x40#64 + 0x10) = of64 c.x29 c.x30 := ld128_put
  have i (p k j) : inside (saved c m) p k j = inside m p k j := rfl
  unfold GetTile.Old.Ldc; dsimp only [kept, gone]
  simp only [i, show BitVec.setWidth 64 (BitVec.setWidth 32 96#64) = 0x60#64 from rfl, s.a.1, s.a.2, Bool.not_true, ite_false, Bool.false_eq_true, l, lane_of64_0, lane_of64_1, back, low5_small]
end

theorem getter (is : Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry) (w : σ) (c : Ctx) (m : Mem) (s : Safe c m)
    (x0 : c.x0 = c.sp + 0x18#64) (tag0 : ld32 m (c.sp + 0x28) = (c.x1.setWidth 32).sshiftRight 5)
    (tag1 : ld32 m (c.sp + 0x2c) = ((c.x1 >>> 32).setWidth 32).sshiftRight 5) :
    call w (.guest 0x28fadb4) c m = .ret w (gone c m) (saved c m) 0 := by
  have r := is w c m (.ret w (gone c m) (saved c m) 0) ⟨2, by simp only [run, enters s x0 tag0 tag1, Step.eval, GetTile.Old.step, leaves_ s]⟩
  simp only [Step.eval, Sum.inr.injEq] at r
  revert r
  cases call w (.guest 0x28fadb4) c m <;> simp only [Answer.final, reduceCtorEq, false_implies, Final.ret.injEq, and_imp]
  rintro rfl rfl rfl rfl; rfl
end

section

/-! `z` is the state behind the first getter call and its loads. The n-th tile to the right, as both versions see it: -/
section
variable (z : St R)
def mark : U64 := 0x297d30c#64
def page : U64 := ld64 z.m (z.r.sp + 0x20)
def row : U32 := (z.r.x19 >>> 32).setWidth 32
def col (n : Nat) : U32 := z.r.x19.setWidth 32 + BitVec.ofNat 32 n
def xy (n : Nat) : U64 := (z.r.x19 &&& 0xffffffff00000000#64) ||| (col z n).setWidth 64
def cell (n : Nat) : U64 := z.r.x0 + BitVec.ofNat 64 (96 * n)
def tile (n : Nat) : U64 := (ld16 z.m (cell z n)).setWidth 64
def entry_ (n : Nat) : U64 := z.r.x22 + tile z n <<< 5
def lo (n : Nat) : V128 := ld128 z.m (entry_ z n)
def hi (n : Nat) : V128 := ld128 z.m (entry_ z n + 0x10)
def over (n : Nat) : V128 := (ld128 z.m z.r.x20 &&& lo z n) ||| (ld128 z.m (z.r.x20 + 0x10) &&& hi z n)
def hit (n : Nat) : U64 := lane 64 (over z n) 0 ||| lane 64 (over z n) 1
def start : U32 := z.r.x26.setWidth 32 ^^^ 0x80000000#32
def axis (n : Nat) : U32 := start z + BitVec.ofNat 32 n
def bound : U32 := z.r.x25.setWidth 32 ^^^ 0x80000000#32
def more (n : Nat) : Bool := BitVec.ult (axis z n) (bound z) && BitVec.ult (axis z n &&& 0x1f#32) 0x1f#32

-- what the guard and the loads before it establish
structure Ready : Prop where
  big : BitVec.ult (z.m.size <<< 16) 0x200000#64 = false
  sp0 : 64 < z.r.sp.toNat
  sp1 : z.r.sp.toNat + 176 ≤ (z.m.size <<< 16).toNat
  csp : z.c.sp = z.r.sp
  page0 : (page z).toNat + 3104 ≤ (z.m.size <<< 16).toNat
  page1 : (page z).toNat + 3104 ≤ z.r.sp.toNat - 64 ∨ z.r.sp.toNat + 176 ≤ (page z).toNat
  query0 : z.r.x20.toNat + 32 ≤ (z.m.size <<< 16).toNat
  query1 : z.r.x20.toNat + 32 ≤ z.r.sp.toNat - 64 ∨ z.r.sp.toNat + 176 ≤ z.r.x20.toNat
  table0 : z.r.x22.toNat + 2097152 ≤ (z.m.size <<< 16).toNat
  table1 : z.r.x22.toNat + 2097152 ≤ z.r.sp.toNat - 64 ∨ z.r.sp.toNat + 176 ≤ z.r.x22.toNat
  tag : ld64 z.m (z.r.sp + 0x28) = ((z.r.x19.setWidth 32).sshiftRight 5).setWidth 64 ||| (((row z).sshiftRight 5).setWidth 64) <<< 32
  x0 : z.r.x0 = page z + 0x20#64 + (((z.r.x19.setWidth 32) &&& 0x1f#32) * 0x60#32).setWidth 64 + (((row z) &&& 0x1f#32) * 3#32).setWidth 64
  x26 : (z.r.x19.setWidth 32).setWidth 64 = z.r.x26
  left : BitVec.ult (start z) (z.r.x24.setWidth 32 ^^^ 0x80000000#32) = false
  x21 : z.r.x21 = 0x10000000#64
  near : outside (row z) (col z 0) = 0

theorem size_lt (m : Mem) : (m.size <<< 16).toNat < 2 ^ 64 := BitVec.isLt _
end

variable {z : St R} (h : Ready z)
include h
theorem start_eq : start z = col z 0 + 0x80000000#32 := by
  unfold start col; rw [flip, ← h.x26]; simp
theorem span {n : Nat} (g : ∀ j, j < n → more z j = true) :
    (z.r.x19.setWidth 32).toNat % 32 + n ≤ 31 ∨ n = 0 := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    left
    have a := ih fun j hj => g j (by omega)
    have b := g n (by omega)
    unfold more at b
    rw [Bool.and_eq_true] at b
    have b := b.2
    simp only [BitVec.ult, decide_eq_true_eq, low5', show (0x1f#32).toNat = 31 from rfl] at b
    unfold axis at b; rw [start_eq h] at b; unfold col at b
    generalize z.r.x19.setWidth 32 = x at *
    have := x.isLt
    have e : (x + BitVec.ofNat 32 0 + 0x80000000#32 + BitVec.ofNat 32 n).toNat = (x.toNat + 2147483648 + n) % 4294967296 := by bv_omega
    rw [e] at b
    omega
theorem fits_right {n : Nat} (g : ∀ j, j < n → more z j = true) : (start z).toNat + n ≤ (bound z).toNat ∨ n = 0 := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    left
    have a := ih fun j hj => g j (by omega)
    have b := g n (by omega)
    unfold more at b
    rw [Bool.and_eq_true] at b
    have b := b.1
    simp only [BitVec.ult, decide_eq_true_eq] at b
    unfold axis at b
    have := (bound z).isLt; have := (start z).isLt
    generalize start z = x at *; generalize bound z = y at *
    bv_omega

-- where tile n lies
theorem cell_nat {n : Nat} (s : (z.r.x19.setWidth 32).toNat % 32 + n ≤ 31) :
    (cell z n).toNat = (page z).toNat + 32 + ((z.r.x19.setWidth 32).toNat % 32 + n) * 96 + (row z).toNat % 32 * 3 := by
  unfold cell; rw [h.x0]
  have p := h.page0; have := size_lt z.m
  have a := low5' (z.r.x19.setWidth 32); have b := low5' (row z)
  generalize z.r.x19.setWidth 32 &&& 0x1f#32 = u at *; generalize row z &&& 0x1f#32 = v at *
  have hu : u.toNat < 32 := by omega
  have hv : v.toNat < 32 := by omega
  generalize (z.r.x19.setWidth 32).toNat % 32 = i at *
  have e1 : ((u * 0x60#32).setWidth 64).toNat = u.toNat * 96 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul]; show u.toNat * 96 % 4294967296 % 18446744073709551616 = _; rw [Nat.mod_eq_of_lt (show u.toNat * 96 < 4294967296 by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : ((v * 3#32).setWidth 64).toNat = v.toNat * 3 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul]; show v.toNat * 3 % 4294967296 % 18446744073709551616 = _; rw [Nat.mod_eq_of_lt (show v.toNat * 3 < 4294967296 by omega), Nat.mod_eq_of_lt (by omega)]
  generalize (u * 0x60#32).setWidth 64 = u' at *; generalize (v * 3#32).setWidth 64 = v' at *
  generalize page z = q at *
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e1, e2]
  omega

-- the getter computes the same place
theorem place {n : Nat} (s : (z.r.x19.setWidth 32).toNat % 32 + n ≤ 31) :
    page z + (xy z n &&& 0x1f#64) * 0x60#64 + (((xy z n >>> 32) &&& 0x1f#64) + (((xy z n >>> 32) &&& 0x1f#64) <<< 1)) + 0x20#64 = cell z n := by
  apply BitVec.eq_of_toNat_eq
  rw [cell_nat h s]
  have p := h.page0; have := size_lt z.m
  have a : (xy z n &&& 0x1f#64).toNat = (z.r.x19.setWidth 32).toNat % 32 + n := by
    rw [low5]
    have e : (xy z n).toNat % 2 ^ 32 = (col z n).toNat := by rw [← pair_low z.r.x19 (col z n), BitVec.toNat_setWidth]; rfl
    have : (col z n).toNat = (z.r.x19.setWidth 32).toNat + n := by
      unfold col; have := (z.r.x19.setWidth 32).isLt; generalize z.r.x19.setWidth 32 = x at *; bv_omega
    omega
  have b : ((xy z n >>> 32) &&& 0x1f#64).toNat = (row z).toNat % 32 := by
    unfold xy; rw [low5, pair_high]; unfold row; rw [BitVec.toNat_setWidth]; omega
  generalize xy z n &&& 0x1f#64 = u at *; generalize (xy z n >>> 32) &&& 0x1f#64 = v at *
  generalize page z = q at *
  have c : (v + v <<< 1).toNat = v.toNat * 3 := by bv_omega
  have d : (u * 0x60#64).toNat = u.toNat * 96 := by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (show u.toNat * 96 < 18446744073709551616 by omega)
  generalize v + v <<< 1 = v' at *; generalize u * 0x60#64 = u' at *
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, show (0x20#64).toNat = 32 from rfl]
  omega
end

section

theorem apart_of {b sp : U64} {k E : Nat} (h0 : 64 < sp.toNat) (hb : b.toNat + k ≤ sp.toNat - 64 ∨ sp.toNat ≤ b.toNat) (he : b.toNat + k ≤ E)
    (hE : E < 2 ^ 64) (hk : 0 < k := by decide) : Apart b k (sp - 0x40#64) 64 := by
  have := below64 h0; exact apart_nat (by omega) (by have := sp.isLt; omega) hk

-- guest memory as the getter's calls leave it
def Framed (z : St R) (μ : Mem) : Prop := μ = z.m ∨ ∃ a, μ = frame z.m z.r.sp a
theorem Framed.same {z : St R} {μ : Mem} : Framed z μ → Same (z.r.sp - 0x40#64) 64 z.m μ
  | .inl e => e ▸ Same.refl
  | .inr ⟨_, e⟩ => e ▸ frame_same _ _ _
theorem Framed.inside {z : St R} {μ : Mem} (p k n) : Framed z μ → inside μ p k n = inside z.m p k n
  | .inl e => e ▸ rfl
  | .inr ⟨_, e⟩ => e ▸ rfl
theorem Framed.again {z : St R} {μ : Mem} (a : V128) : Framed z μ → frame μ z.r.sp a = frame z.m z.r.sp a
  | .inl e => e ▸ rfl
  | .inr ⟨_, e⟩ => e ▸ frame_again _ _ _ _
theorem Framed.size {z : St R} {μ : Mem} : Framed z μ → μ.size = z.m.size
  | .inl e => e ▸ rfl
  | .inr ⟨_, e⟩ => e ▸ rfl

-- what is loaded for tile n lies inside the memory, at its own address, and outside the getter's frame
structure Reads (z : St R) (μ : Mem) (n : Nat) : Prop where
  c : inside μ (cell z n) 0 2 = true ∧ at' (cell z n) = cell z n
  q0 : inside μ z.r.x20 0 16 = true ∧ at' z.r.x20 = z.r.x20
  q1 : inside μ z.r.x20 16 16 = true
  e0 : inside μ (entry_ z n) 0 16 = true ∧ at' (entry_ z n) = entry_ z n
  e1 : inside μ (entry_ z n) 16 16 = true
  lc : (ld16 μ (cell z n)).setWidth 64 = tile z n
  lq0 : ld128 μ z.r.x20 = ld128 z.m z.r.x20
  lq1 : ld128 μ (z.r.x20 + 0x10) = ld128 z.m (z.r.x20 + 0x10)
  l0 : ld128 μ (entry_ z n) = lo z n
  l1 : ld128 μ (entry_ z n + 0x10) = hi z n
  p : ld64 μ (z.r.sp + 0x20) = page z
  t : ld64 μ (z.r.sp + 0x28) = ld64 z.m (z.r.sp + 0x28)

theorem plus16 {a : U64} {E : Nat} (h : a.toNat + 32 ≤ E) (l : E < 2 ^ 64) : (a + 0x10).toNat = a.toNat + 16 := by bv_omega
theorem entry_nat {z : St R} (h : Ready z) (n : Nat) : z.r.x22.toNat ≤ (entry_ z n).toNat ∧ (entry_ z n).toNat + 32 ≤ z.r.x22.toNat + 2097152 := by
  have a := h.table0; have b := size_lt z.m
  have tl : (tile z n).toNat < 65536 := by
    unfold tile; have := (ld16 z.m (cell z n)).isLt; rw [BitVec.toNat_setWidth]; omega
  unfold entry_
  generalize tile z n = t at *; generalize z.r.x22 = x at *; generalize (z.m.size <<< 16).toNat = E at *
  have : (t <<< 5).toNat = t.toNat * 32 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, this]; omega

theorem reads {z : St R} (h : Ready z) {n : Nat} (s : (z.r.x19.setWidth 32).toNat % 32 + n ≤ 31) {μ : Mem} (f : Framed z μ) : Reads z μ n := by
  have E := size_lt z.m
  have cn := cell_nat h s; have p0 := h.page0; have p1 := h.page1
  have rn : (row z).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have en := entry_nat h n; have t0 := h.table0; have t1 := h.table1
  have q0 := h.query0; have q1 := h.query1; have sp0 := h.sp0; have sp1 := h.sp1
  have qq := plus16 q0 E
  have ee := plus16 (a := entry_ z n) (E := (z.m.size <<< 16).toNat) (by omega) E
  have sm := f.same
  constructor
  · rw [f.inside]; exact near (by omega) (by decide)
  · rw [f.inside]; exact near (by omega) (by decide)
  · rw [f.inside]; exact (near (by omega) (by decide)).1
  · rw [f.inside]; exact near (by omega) (by decide)
  · rw [f.inside]; exact (near (by omega) (by decide)).1
  · rw [← sm.ld16 (apart_of sp0 (by omega) (by omega) E)]; rfl
  · exact (sm.ld128 (apart_of sp0 (by omega) (by omega) E)).symm
  · exact (sm.ld128 (apart_of sp0 (by omega) (by omega) E)).symm
  · exact (sm.ld128 (apart_of sp0 (by omega) (by omega) E)).symm
  · exact (sm.ld128 (apart_of sp0 (by omega) (by omega) E)).symm
  · exact (sm.ld64 (apart_8 _)).symm
  · exact (sm.ld64 (by apart)).symm

/-! The block L20c: range check, getter, loads, and what follows -/
def range (s : St R) : U64 :=
  let q := ((s.r.x21.setWidth 32) + ((s.r.x26.setWidth 32) <<< 8)).setWidth 64
  let p := ((s.r.x21.setWidth 32) + ((s.r.x8.setWidth 32) <<< 8)).setWidth 64
  let v := (p.setWidth 32 ||| q.setWidth 32).setWidth 64
  let u := ((v.setWidth 32) >>> 29).setWidth 64 &&& 7#64
  (u.setWidth 32).setWidth 64
def passed (c : Ctx) (r : R) : Ctx :=
  { c with
    x22 := r.x22
    x23 := lane 64 (of64 r.x23 r.x24) 0, x24 := lane 64 (of64 r.x23 r.x24) 1
    x25 := lane 64 (of64 r.x25 r.x26) 0, x26 := lane 64 (of64 r.x25 r.x26) 1
    x27 := lane 64 (of64 r.x27 r.x28) 0, x28 := lane 64 (of64 r.x27 r.x28) 1
    v8 := r.v8, v9 := r.v9, v10 := r.v10, v11 := r.v11, v12 := r.v12, v13 := r.v13, v14 := r.v14, v15 := r.v15 }
def called (s : St R) : Ctx :=
  { (passed s.c s.r) with x0 := s.r.sp + 0x18#64, x1 := 0#64 ||| s.r.x19, x30 := mark }
def loads (s : St R) (c : Ctx) (m : Mem) (k : Step L R) : Step L R :=
  if !inside m c.x0 0 2 then .trap else if !inside m s.r.x20 0 16 then .trap else if !inside m s.r.x20 16 16 then .trap else
  if !inside m (s.r.x22 + ((ld16 m (at' c.x0)).setWidth 32).setWidth 64 <<< 5) 0 16 then .trap else
  if !inside m (s.r.x22 + ((ld16 m (at' c.x0)).setWidth 32).setWidth 64 <<< 5) 16 16 then .trap else k
def mix (a b d e : V128) : V128 := (a &&& b) ||| (d &&& e)
def land (s : St R) (c : Ctx) (m : Mem) : St R :=
  let x28 := ((ld16 m (at' c.x0)).setWidth 32).setWidth 64
  let x9 := s.r.x22 + x28 <<< 5
  let V := (ld128 m (at' x9) &&& ld128 m (at' s.r.x20)) ||| (ld128 m (at' x9 + 0x10) &&& ld128 m (at' s.r.x20 + 0x10))
  let v0 := setLane (V ||| of64 (lane 64 V 1) (lane 64 V 0)) 1 0#64
  ⟨c, m, { s.r with v0 := v0, v1 := of64 (lane 64 V 1) (lane 64 V 0), v2 := ld128 m (at' x9), v3 := ld128 m (at' x9 + 0x10), x0 := c.x0, x1 := 0#64 ||| s.r.x19, x28 := x28, x8 := range s, x9 := lane 64 v0 0 }⟩
def off (s : St R) : Step L R :=
  .goto .L290 ⟨s.c, s.m, { s.r with x8 := range s, x9 := ((s.r.x21.setWidth 32) + ((s.r.x26.setWidth 32) <<< 8)).setWidth 64 }⟩
def lookup (s : St R) (k : St R → Step L R) : Step L R :=
  if (range s).setWidth 32 != 0#32 then off s else
  .call (.guest 0x28fadb4) (called s) s.m (fun c m => .throw c m) fun c m _ => loads s c m (k (land s c m))
theorem old_shape (s : St R) : Old.L20c s = lookup s New.L20c_1 := by
  delta Old.L20c New.L20c_1
  rfl

-- the guard, as New has it; the equation below ties it to the text
def check (z : St R) : Step L R :=
  let c := z.c
  let m := z.m
  let r := z.r
  let axis_ := (r.x26.setWidth 32) ^^^ 0x80000000#32
  let bound_ := (r.x25.setWidth 32) ^^^ 0x80000000#32
  if ((!((BitVec.ult axis_ bound_) && (BitVec.ult (axis_ &&& 0x1f#32) 0x1f#32))) || (((r.x19.setWidth 32).setWidth 64) != r.x26)) || (BitVec.ult axis_ ((r.x24.setWidth 32) ^^^ 0x80000000#32)) then
    .goto .L20c_1 ⟨c, m, { r with axis_ := 0, bound_ := 0 }⟩
  else
  let end_ := m.size <<< 16
  let ctx_ := c.self
  let sp := r.sp
  if (((((BitVec.ult end_ 0x200000#64) || (BitVec.ult (end_ - 0x400#64) ctx_)) || (c.sp != sp)) || (BitVec.ule sp 0x40#64)) || (BitVec.ult (end_ - 0xb0#64) sp)) || (!((BitVec.ule (sp + 0xb0#64) ctx_) || (BitVec.ule (ctx_ + 0x400#64) (sp - 0x40#64)))) then
    .goto .L20c_1 ⟨c, m, { r with axis_ := 0, bound_ := 0 }⟩
  else
  if !inside m sp 32 8 then .trap else
  let page_ := ld64 m ((at' sp) + 0x20)
  let x20 := r.x20
  let x22 := r.x22
  if ((!((((page_ != 0#64) && (BitVec.ule page_ (end_ - 0xc20#64))) && ((BitVec.ule (page_ + 0xc20#64) (sp - 0x40#64)) || (BitVec.ule (sp + 0xb0#64) page_))) && ((BitVec.ule (page_ + 0xc20#64) ctx_) || (BitVec.ule (ctx_ + 0x400#64) page_)))) || (!((((x20 != 0#64) && (BitVec.ule x20 (end_ - 0x20#64))) && ((BitVec.ule (x20 + 0x20#64) (sp - 0x40#64)) || (BitVec.ule (sp + 0xb0#64) x20))) && ((BitVec.ule (x20 + 0x20#64) ctx_) || (BitVec.ule (ctx_ + 0x400#64) x20))))) || (!((((x22 != 0#64) && (BitVec.ule x22 (end_ - 0x200000#64))) && ((BitVec.ule (x22 + 0x200000#64) (sp - 0x40#64)) || (BitVec.ule (sp + 0xb0#64) x22))) && ((BitVec.ule (x22 + 0x200000#64) ctx_) || (BitVec.ule (ctx_ + 0x400#64) x22)))) then
    .goto .L20c_1 ⟨c, m, { r with axis_ := 0, bound_ := 0 }⟩
  else
  let x_ := r.x19.setWidth 32
  let y_ := (r.x19 >>> 32).setWidth 32
  let tag_ := ((x_.sshiftRight 5).setWidth 64) ||| (((y_.sshiftRight 5).setWidth 64) <<< 32)
  if !inside m sp 40 8 then .trap else
  if ((ld64 m ((at' sp) + 0x28)) != tag_) || (r.x0 != (((page_ + 0x20#64) + (((x_ &&& 0x1f#32) * 0x60#32).setWidth 64)) + (((y_ &&& 0x1f#32) * 3#32).setWidth 64))) then
    .goto .L20c_1 ⟨c, m, { r with axis_ := 0, bound_ := 0 }⟩
  else .goto .L20c_4 ⟨c, m, { r with axis_ := axis_, bound_ := bound_ }⟩
def after (s : St R) : Step L R := if !(s.r.x9 != 0#64) then check s else .goto .L20c_1 s
theorem new_shape (s : St R) : New.L20c s = lookup s after := by
  delta New.L20c after check
  rfl
end

section

/-! One tile further -/
section
variable (z : St R)
-- Slots overwritten by the next clear step and lookup may still come from an earlier tile.
def prior (c : Ctx) : Ctx :=
  { z.c with
    x0 := c.x0, x1 := c.x1, x8 := c.x8, x9 := c.x9, x10 := c.x10, x11 := c.x11, x30 := c.x30
    x22 := c.x22, x23 := c.x23, x24 := c.x24, x25 := c.x25, x26 := c.x26, x27 := c.x27, x28 := c.x28
    v0 := c.v0, v1 := c.v1, v2 := c.v2, v3 := c.v3
    v8 := c.v8, v9 := c.v9, v10 := c.v10, v11 := c.v11, v12 := c.v12, v13 := c.v13, v14 := c.v14, v15 := c.v15 }
structure At (n : Nat) (t : St R) : Prop where
  m : Framed z t.m
  c : t.c = prior z t.c
  r : ∃ x0 x1 x10, t.r = { z.r with x0 := x0, x1 := x1, x10 := x10, x19 := xy z n, x26 := (col z n).setWidth 64, x28 := tile z n, x8 := 0, x9 := hit z n, v0 := of64 (hit z n) 0, v1 := of64 (lane 64 (over z n) 1) (lane 64 (over z n) 0), v2 := lo z n, v3 := hi z n }
def advance (n : Nat) (c : Ctx) (m : Mem) (x0 x1 x9 : U64) : St R :=
  ⟨{ (prior z c) with x10 := xy z (n + 1), x11 := z.r.x24 ||| 0x100000000#64, v0 := 0, v1 := 0, v2 := lo z n, v3 := hi z n },
    m, { z.r with
      x0 := x0, x1 := x1, x8 := z.r.x19 >>> 32, x9 := x9, x10 := xy z (n + 1), x19 := xy z (n + 1)
      x26 := (col z (n + 1)).setWidth 64, x28 := tile z n, v0 := 0, v1 := 0, v2 := lo z n, v3 := hi z n }⟩
-- The caller keeps the packed position locally. The getter returns the row within the chunk in its x10 slot.
def stop (n : Nat) : St R :=
  let x10 := (xy z (n + 1) >>> 32) &&& 0x1f#64
  let x9 := x10 + (x10 <<< 1)
  let x8 := page z + (xy z (n + 1) &&& 0x1f#64) * 0x60#64 + x9
  let c := passed z.c { z.r with x26 := (col z (n + 1)).setWidth 64, x28 := tile z n }
  ⟨{ c with x0 := cell z (n + 1), x1 := xy z (n + 1), x8 := x8, x9 := x9, x10 := x10, x11 := z.r.x24 ||| 0x100000000#64, x30 := mark, v0 := 0, v1 := 0, v2 := lo z n, v3 := hi z n },
    frame z.m z.r.sp (of64 z.c.x29 mark),
    { z.r with
      x0 := cell z (n + 1), x1 := xy z (n + 1), x10 := xy z (n + 1), x19 := xy z (n + 1), x26 := (col z (n + 1)).setWidth 64
      x28 := tile z (n + 1), x8 := 0, x9 := hit z (n + 1), v0 := of64 (hit z (n + 1)) 0
      v1 := of64 (lane 64 (over z (n + 1)) 1) (lane 64 (over z (n + 1)) 0), v2 := lo z (n + 1), v3 := hi z (n + 1) }⟩
theorem stop_at (n : Nat) : At z (n + 1) (stop z n) := ⟨.inr ⟨_, rfl⟩, rfl, ⟨_, _, _, rfl⟩⟩
def scan (n : Nat) : St R :=
  ⟨z.c, z.m, { z.r with axis_ := axis z n, bound_ := bound z, x0 := cell z n, x28 := tile z n, v2 := lo z n, v3 := hi z n }⟩
def finish (n : Nat) : St R := ⟨z.c, z.m, { (scan z n).r with axis_ := axis z (n + 1) }⟩
end

theorem slt_flip (x y : U32) : BitVec.slt x y = BitVec.ult (x ^^^ 0x80000000#32) (y ^^^ 0x80000000#32) := by
  have hx := x.isLt; have hy := y.isLt
  have a (z : U32) : (z ^^^ 0x80000000#32).toNat = (z.toNat + 2147483648) % 4294967296 := by rw [flip, BitVec.toNat_add]; rfl
  have b (z : U32) (h : z.toNat < 4294967296) : z.toInt = ((z.toNat + 2147483648) % 4294967296 : Nat) - 2147483648 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  unfold BitVec.slt BitVec.ult
  rw [a, a, b x hx, b y hy]
  exact decide_eq_decide.mpr (by omega)

variable {z : St R} (h : Ready z)
include h
theorem col_next (n : Nat) : col z n + 1#32 = col z (n + 1) := by unfold col; bv_omega
theorem col_axis (n : Nat) : col z n ^^^ 0x80000000#32 = axis z n := by
  unfold axis; rw [start_eq h, flip]; unfold col; bv_omega
theorem axis_col (n : Nat) : axis z n ^^^ 0x80000000#32 = col z n := by rw [← col_axis h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

-- the original goes on to the tile right of a clear one
theorem moves_on {n : Nat} {t : St R} (a : At z n t) (clear : hit z n = 0#64) (g : ∀ j, j ≤ n → more z j = true) :
    ∃ y9, New.L20c_1 t = .goto .L20c (advance z n t.c t.m t.r.x0 t.r.x1 y9) := by
  have ec := a.c
  obtain ⟨c, m, r⟩ := t
  obtain ⟨x0, x1, x10, e⟩ := a.r
  dsimp only at ec e; subst e
  refine ⟨(xy z n &&& 0xffffffff00000000#64) + (z.r.x24 ||| 0x100000000#64), ?_⟩
  have fr := (fits_right h (n := n + 1) fun j hj => g j (by omega)).resolve_right (by omega)
  have st := (start z).isLt; have bd := (bound z).isLt
  have ax : (axis z (n + 1)).toNat = (start z).toNat + (n + 1) := by
    unfold axis; generalize start z = s at *; bv_omega
  have c1 : csub32 (col z (n + 1)) (z.r.x25.setWidth 32) 12 = false := by
    show BitVec.slt (z.r.x25.setWidth 32) (col z (n + 1)) = false
    rw [slt_flip, col_axis h]
    show BitVec.ult (bound z) _ = false
    simp only [BitVec.ult, decide_eq_false_iff_not]; omega
  have c2 : csub32 (z.r.x24.setWidth 32) (col z (n + 1)) 1 = true := by
    show (z.r.x24.setWidth 32 != col z (n + 1)) = true
    rw [bne_iff_ne]; intro e
    have l := h.left
    rw [e, col_axis h] at l
    simp only [BitVec.ult, decide_eq_false_iff_not] at l; omega
  have hz : of64 (hit z n) 0#64 = 0#128 := by rw [clear]; rfl
  have hv : of64 (lane 64 (over z n) 1) (lane 64 (over z n) 0) = 0#128 := zero_pair clear
  have ma : (xy z n &&& 0xffffffff00000000#64) ||| (col z (n + 1)).setWidth 64 = xy z (n + 1) := by unfold xy; rw [pair_mask]
  have lw : (xy z (n + 1)).setWidth 32 = col z (n + 1) := pair_low _ _
  have hg : (xy z (n + 1) >>> 32) &&& 0xffffffff#64 = z.r.x19 >>> 32 := by unfold xy; rw [half_mask, pair_high]
  have nr (x : U32) : (x.setWidth 64).setWidth 32 = x := by simp
  delta New.L20c_1; dsimp only
  conv => lhs; rw [ec]
  simp only [clear, bne_self_eq_false, Bool.false_eq_true, ite_false, nr, col_next h, c1, c2, ma, lw, hg, BitVec.zero_or, ite_true, hz, hv]
  rfl

theorem tags {n : Nat} (s : (z.r.x19.setWidth 32).toNat % 32 + n ≤ 31) {μ : Mem} (rd : Reads z μ n) :
    ld32 μ (z.r.sp + 0x28) = ((xy z n).setWidth 32).sshiftRight 5 ∧ ld32 μ (z.r.sp + 0x2c) = ((xy z n >>> 32).setWidth 32).sshiftRight 5 := by
  constructor
  · rw [ld32_low, rd.t, h.tag, tag_low]; unfold xy; rw [pair_low]; exact (same_chunk _ _ s).symm
  · rw [show z.r.sp + 0x2c = z.r.sp + 0x28 + 4 by bv_omega, ld32_high, rd.t, h.tag, tag_high]; unfold xy; rw [pair_high]; rfl

variable {σ : Type} {call : World σ} (is : Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry) (w : σ)
include is
theorem next_tile {n : Nat} {tm : Mem} (fm : Framed z tm) (c : Ctx) (x0 x1 y9 : U64)
    (g : ∀ j, j ≤ n → more z j = true) (k : St R → Step L R) :
    (lookup (advance z n c tm x0 x1 y9) k).eval call w = (k (stop z n)).eval call w := by
  have s := (span h (n := n + 1) fun j hj => g j (by omega)).resolve_right (by omega)
  have rd := reads h s fm
  have hs := size_lt z.m
  have col0 : col z (n + 1) = col z 0 + BitVec.ofNat 32 (n + 1) := by unfold col; bv_omega
  have c0 : (col z 0).toNat = (z.r.x19.setWidth 32).toNat := by unfold col; simp
  have rg : outside (row z) (col z (n + 1)) = 0 := by rw [col0]; exact stays _ _ _ (by rw [c0]; exact s) h.near
  unfold lookup
  generalize hp : advance z n c tm x0 x1 y9 = p
  have rp : (range p).setWidth 32 = 0#32 := by
    rw [← hp]; unfold range; dsimp only [advance]
    rw [h.x21, show (0x10000000#64).setWidth 32 = 0x10000000#32 from rfl]
    simpa [outside, row] using rg
  have rz : range p = 0 := by
    have : range p = ((range p).setWidth 32).setWidth 64 := by unfold range; simp
    rw [this, rp]; rfl
  rw [rp]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Step.eval]
  have sf : Safe (called p) p.m := by
    rw [← hp]; refine safe ?_ ?_ ?_
    · show BitVec.ult (tm.size <<< 16) _ = _; rw [fm.size]; exact h.big
    · show 64 < z.c.sp.toNat; rw [h.csp]; exact h.sp0
    · show z.c.sp.toNat + 176 ≤ (tm.size <<< 16).toNat; rw [fm.size, h.csp]; exact h.sp1
  have tg := tags h s rd
  have cs : (called p).sp = z.r.sp := by rw [← hp]; exact h.csp
  have cx : (called p).x1 = xy z (n + 1) := by rw [← hp]; exact BitVec.zero_or
  have pm : p.m = tm := by rw [← hp]; rfl
  rw [getter is w (called p) p.m sf (by rw [cs, ← hp]; rfl) (by rw [cs, cx, pm]; exact tg.1) (by rw [cs, cx, pm]; exact tg.2)]
  have pl : ld64 p.m ((called p).sp + 0x20) = page z := by rw [cs, pm]; exact rd.p
  dsimp only [gone]
  rw [pl, cx, place h s]
  have sv : saved (called p) p.m = (stop z n).m := by
    unfold saved; rw [cs, pm, ← hp]; exact fm.again _
  rw [sv]
  have rs := reads h s (stop_at z n).m
  have nr (x : BitVec 16) : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by simp
  have ps : p.r.x20 = z.r.x20 ∧ p.r.x22 = z.r.x22 := by rw [← hp]; exact ⟨rfl, rfl⟩
  congr 1
  unfold loads land; dsimp only
  simp only [ps.1, ps.2, nr, rs.c.1, rs.c.2, rs.lc, rs.q0.1, rs.q0.2, rs.q1, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [show z.r.x22 + tile z (n + 1) <<< 5 = entry_ z (n + 1) from rfl]
  simp only [rs.e0.1, rs.e0.2, rs.e1, rs.lq0, rs.lq1, rs.l0, rs.l1, Bool.not_true, Bool.false_eq_true, ite_false]
  have ov : (lo z (n + 1) &&& ld128 z.m z.r.x20) ||| (hi z (n + 1) &&& ld128 z.m (z.r.x20 + 0x10)) = over z (n + 1) := by
    unfold over; rw [BitVec.and_comm, BitVec.and_comm (hi z (n + 1))]
  simp only [ov, merge, lane_of64_0, rz]
  rw [← hp]
  congr 1
  simp only [advance, called, stop, BitVec.zero_or]
  rfl

theorem one_tile {n : Nat} {t : St R} (a : At z n t) (clear : hit z n = 0#64) (g : ∀ j, j ≤ n → more z j = true) :
    ∃ p, New.L20c_1 t = .goto .L20c p ∧ (Old.L20c p).eval call w = (New.L20c_1 (stop z n)).eval call w := by
  obtain ⟨y9, e⟩ := moves_on h a clear g
  refine ⟨_, e, ?_⟩
  rw [old_shape]
  exact next_tile h is w a.m _ _ _ y9 g _
end

section

-- what the loads behind the getter leave in the registers
structure Landed (z : St R) : Prop where
  axis_ : z.r.axis_ = 0
  bound_ : z.r.bound_ = 0
  x8 : z.r.x8 = 0
  x28 : z.r.x28 = tile z 0
  v2 : z.r.v2 = lo z 0
  v3 : z.r.v3 = hi z 0
  x9 : z.r.x9 = hit z 0
  v0 : z.r.v0 = of64 (hit z 0) 0
  v1 : z.r.v1 = of64 (lane 64 (over z 0) 1) (lane 64 (over z 0) 0)

theorem col_0 (z : St R) : col z 0 = z.r.x19.setWidth 32 := by unfold col; simp
theorem xy_0 (z : St R) : xy z 0 = z.r.x19 := by unfold xy; rw [col_0, pair_self]
theorem cell_0 (z : St R) : cell z 0 = z.r.x0 := by unfold cell; simp
theorem cell_next (z : St R) (n : Nat) : cell z n + 0x60#64 = cell z (n + 1) := by unfold cell; bv_omega
theorem axis_0 (z : St R) : axis z 0 = start z := by unfold axis; simp
theorem axis_next (z : St R) (n : Nat) : axis z n + 1#32 = axis z (n + 1) := by unfold axis; bv_omega

theorem Landed.at {z : St R} (l : Landed z) (h : Ready z) : At z 0 z := by
  refine ⟨.inl rfl, rfl, z.r.x0, z.r.x1, z.r.x10, ?_⟩
  have e : (col z 0).setWidth 64 = z.r.x26 := by rw [col_0]; exact h.x26
  rw [xy_0, e, ← l.x28, ← l.v2, ← l.v3, ← l.x9, ← l.v1, ← l.x8]
  have : of64 z.r.x9 0 = z.r.v0 := by rw [l.v0, l.x9]
  rw [l.x8, this]
  conv => rhs; rw [← l.x8]

theorem cleaned (r : R) (a : r.axis_ = 0) (b : r.bound_ = 0) : ({ r with axis_ := 0, bound_ := 0 } : R) = r := by
  cases r; dsimp only at a b; subst a; subst b; rfl
-- Only clear tiles strictly inside both limits are skipped.
theorem scans {z : St R} (h : Ready z) (n : Nat) (g : ∀ j, j ≤ n → more z j = true) :
    New.L20c_4 (scan z n) = if (!(hit z (n + 1) != 0#64) && more z (n + 1)) = true
      then .goto .L20c_4 (scan z (n + 1)) else .goto .L20c_3 (finish z n) := by
  have s := (span h (n := n + 1) fun j hj => g j (by omega)).resolve_right (by omega)
  have rd := reads h s (.inl rfl)
  have q : (ld128 z.m z.r.x20 &&& lo z (n + 1)) ||| (ld128 z.m (z.r.x20 + 0x10) &&& hi z (n + 1)) = over z (n + 1) := rfl
  have q2 : lane 64 (over z (n + 1)) 0 ||| lane 64 (over z (n + 1)) 1 = hit z (n + 1) := rfl
  have q3 : z.r.x22 + tile z (n + 1) <<< 5 = entry_ z (n + 1) := rfl
  have q4 : (BitVec.ult (axis z (n + 1)) (bound z) && BitVec.ult (axis z (n + 1) &&& 0x1f#32) 0x1f#32) = more z (n + 1) := rfl
  delta New.L20c_4; dsimp only [scan]
  simp only [cell_next, axis_next, rd.c.1, rd.c.2, rd.lc, q3, rd.q0.1, rd.q0.2, rd.q1, rd.e0.1, rd.e0.2, rd.e1, rd.l0, rd.l1, q, q2, q4,
    Bool.not_true, Bool.false_eq_true, ite_false]
  cases more z (n + 1) <;> cases (hit z (n + 1) != 0#64) <;> rfl

theorem resumes {z : St R} (h : Ready z) (l : Landed z) (n : Nat) :
    New.L20c_3 (finish z n) = .goto .L20c (advance z n z.c z.m (cell z n) z.r.x1 z.r.x9) := by
  delta New.L20c_3; dsimp only [finish, scan]
  rw [axis_col h]
  exact congrArg (fun r => Step.goto L.L20c ⟨(advance z n z.c z.m (cell z n) z.r.x1 z.r.x9).c, z.m, r⟩)
    (cleaned (advance z n z.c z.m (cell z n) z.r.x1 z.r.x9).r l.axis_ l.bound_)

theorem last_tile {z : St R} (h : Ready z) (l : Landed z) {n : Nat} (last : ¬(!(hit z (n + 1) != 0#64) && more z (n + 1)) = true) :
    after (stop z n) = .goto .L20c_1 (stop z n) := by
  unfold after
  split
  · rename_i clear
    have no : more z (n + 1) = false := by
      change (!(hit z (n + 1) != 0#64)) = true at clear
      simpa only [clear, Bool.true_and, Bool.not_eq_true] using last
    have ax : (stop z n).r.x26.setWidth 32 ^^^ 0x80000000#32 = axis z (n + 1) := by
      change ((col z (n + 1)).setWidth 64).setWidth 32 ^^^ 0x80000000#32 = _
      rw [show ((col z (n + 1)).setWidth 64).setWidth 32 = col z (n + 1) by simp, col_axis h]
    have bd : (stop z n).r.x25.setWidth 32 ^^^ 0x80000000#32 = bound z := rfl
    have cl := cleaned (stop z n).r l.axis_ l.bound_
    unfold check; dsimp only
    rw [ax, bd]
    unfold more at no
    rw [no, cl]
    rfl
  · rfl

theorem three {a b c : Bool} (h : ¬((!a || !b) || !c) = true) : a = true ∧ b = true ∧ c = true := by cases a <;> cases b <;> cases c <;> simp_all
theorem two {a b : Bool} (h : ¬(a || b) = true) : a = false ∧ b = false := by cases a <;> cases b <;> simp_all
-- READABLE of the C
theorem readable {p e sp ctx n : U64} (h : (((p != 0#64 && BitVec.ule p (e - n)) && (BitVec.ule (p + n) (sp - 0x40#64) || BitVec.ule (sp + 0xb0#64) p)) &&
    (BitVec.ule (p + n) ctx || BitVec.ule (ctx + 0x400#64) p)) = true) (hn : n.toNat ≤ e.toNat) (s0 : 64 < sp.toNat) (s1 : sp.toNat + 176 ≤ e.toNat) :
    p.toNat + n.toNat ≤ e.toNat ∧ (p.toNat + n.toNat ≤ sp.toNat - 64 ∨ sp.toNat + 176 ≤ p.toNat) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, BitVec.ule, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, a⟩, b⟩, -⟩ := h
  have := e.isLt
  rw [sub_ge hn] at a
  have q : (p + n).toNat = p.toNat + n.toNat := add_nat (by omega)
  have r : (sp + 0xb0#64).toNat = sp.toNat + 176 := add_nat (by show _ + 176 < _; omega)
  rw [q, r, below64 s0] at b
  exact ⟨by omega, b⟩
-- New's guard: either it goes on as the original does, or everything the scan relies on holds
theorem checks {z : St R} (l : z.r.axis_ = 0 ∧ z.r.bound_ = 0) (x21 : z.r.x21 = 0x10000000#64) (nr : outside (row z) (z.r.x26.setWidth 32) = 0) :
    check z = .goto .L20c_1 z ∨ (check z = .goto .L20c_4 ⟨z.c, z.m, { z.r with axis_ := start z, bound_ := bound z }⟩ ∧ Ready z ∧ more z 0 = true) := by
  have e1 : ({ z.r with axis_ := 0, bound_ := 0 } : R) = z.r := by
    show ({ z.r with axis_ := 0, bound_ := 0 } : R) = { z.r with axis_ := z.r.axis_, bound_ := z.r.bound_ }; rw [l.1, l.2]
  have E := size_lt z.m
  unfold check; dsimp only
  rw [e1]
  split
  · exact .inl rfl
  rename_i c1
  split
  · exact .inl rfl
  rename_i c2
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq, BitVec.ult, BitVec.ule,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_iff, Bool.and_eq_false_imp] at c1 c2
  obtain ⟨⟨m1, xe⟩, lf⟩ := c1
  obtain ⟨⟨⟨⟨⟨g1, -⟩, cs⟩, s0⟩, s1⟩, -⟩ := c2
  obtain ⟨ma, mb⟩ := Classical.not_imp.mp m1
  have mb := Classical.not_not.mp mb
  have g1 : 2097152 ≤ (z.m.size <<< 16).toNat := Nat.not_lt.mp g1
  have s0 : 64 < z.r.sp.toNat := Nat.not_le.mp s0
  have s1 : z.r.sp.toNat + 176 ≤ (z.m.size <<< 16).toNat := by
    rw [sub_ge (by show 176 ≤ _; omega)] at s1; have : (0xb0#64).toNat = 176 := rfl; omega
  have big : BitVec.ult (z.m.size <<< 16) 0x200000#64 = false := decide_eq_false (Nat.not_lt.mpr g1)
  have i1 := near (m := z.m) (a := z.r.sp) (k := 32) (n := 8) (by omega) (by decide)
  have i2 := (near (m := z.m) (a := z.r.sp) (k := 40) (n := 8) (by omega) (by decide)).1
  simp only [i1.1, i1.2, i2, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · exact .inl rfl
  rename_i c3
  split
  · exact .inl rfl
  rename_i c4
  obtain ⟨a1, a2, a3⟩ := three c3
  obtain ⟨b1, b2⟩ := two c4
  rw [bne_eq_false_iff_eq] at b1 b2
  have p := readable a1 (by show 3104 ≤ _; omega) s0 s1
  have q := readable a2 (by show 32 ≤ _; omega) s0 s1
  have r := readable a3 (by show 2097152 ≤ _; omega) s0 s1
  have ce : col z 0 = z.r.x26.setWidth 32 := by rw [col_0, ← xe]; simp
  refine .inr ⟨rfl, ⟨big, s0, s1, cs, p.1, p.2, q.1, q.2, r.1, r.2, b1, b2, xe, decide_eq_false lf, x21, by rw [ce]; exact nr⟩, ?_⟩
  unfold more; rw [axis_0, Bool.and_eq_true]
  exact ⟨decide_eq_true ma, decide_eq_true mb⟩

-- after the guard the loaded registers are those of tile 0
theorem landed {s : St R} {c : Ctx} {m : Mem} (h : Ready (land s c m)) (l : s.r.axis_ = 0 ∧ s.r.bound_ = 0) (rz : range s = 0) :
    Landed (land s c m) := by
  have rd := reads h (n := 0) (by have := Nat.mod_lt ((land s c m).r.x19.setWidth 32).toNat (show 32 > 0 by decide); omega) (.inl rfl)
  have nr (x : BitVec 16) : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by simp
  have a0 : at' c.x0 = c.x0 := by have := rd.c.2; rw [cell_0] at this; exact this
  have t0 : ((ld16 m (at' c.x0)).setWidth 32).setWidth 64 = tile (land s c m) 0 := by rw [nr, a0]; unfold tile; rw [cell_0]; rfl
  have e0 : s.r.x22 + ((ld16 m (at' c.x0)).setWidth 32).setWidth 64 <<< 5 = entry_ (land s c m) 0 := by rw [t0]; rfl
  have e1 : at' (entry_ (land s c m) 0) = entry_ (land s c m) 0 := rd.e0.2
  have q0 : at' s.r.x20 = s.r.x20 := rd.q0.2
  have V : (ld128 m (entry_ (land s c m) 0) &&& ld128 m s.r.x20) ||| (ld128 m (entry_ (land s c m) 0 + 0x10) &&& ld128 m (s.r.x20 + 0x10)) = over (land s c m) 0 := by
    rw [BitVec.and_comm, BitVec.and_comm (ld128 m (entry_ (land s c m) 0 + 0x10))]; rfl
  refine ⟨l.1, l.2, rz, t0, ?_, ?_, ?_, ?_, ?_⟩
  · show ld128 m (at' _) = _; rw [e0, e1]; rfl
  · show ld128 m (at' _ + 0x10) = _; rw [e0, e1]; rfl
  · show lane 64 (setLane _ 1 0#64) 0 = _; rw [e0, e1, q0, V, merge, lane_of64_0]; rfl
  · show setLane _ 1 0#64 = _; rw [e0, e1, q0, V, merge]; rfl
  · show of64 _ _ = _; rw [e0, e1, q0, V]

/-! What holds at every label of the original -/
def inner : L → Bool | .L20c_1 | .L20c_3 | .L20c_4 => true | _ => false
def top : L → Bool | .L1f4 => true | _ => false
def loop : L → Bool | .L20c => true | _ => false
abbrev Clean (r : R) : Prop := r.axis_ = 0 ∧ r.bound_ = 0
structure I (l : L) (r : R) : Prop where
  out : inner l = false
  clean : Clean r
  top : top l = true → (r.x26.setWidth 32).setWidth 64 = r.x19 >>> 32
  x8 : loop l = true → r.x8 = r.x19 >>> 32
  x21 : loop l = true → r.x21 = 0x10000000#64

variable {σ : Type} {call : World σ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem keeps (w : σ) (l : L) (s : St R) (h : I l s.r) : Leads call (fun _ l s => I l s.r) (fun _ => True) (Old.step l s) w := by
  cases l <;> first | exact absurd h.out (by decide) | skip
  all_goals as_aux_lemma =>
    have k := h.clean
    leads
    all_goals refine ⟨rfl, k, ?_, ?_, ?_⟩
    all_goals first
      | exact fun h => absurd h (by decide)
      | exact fun _ => (joined _ _).symm
      | exact fun _ => half_mask _
      | exact fun _ => h.x21 rfl
      | exact fun _ => rfl
      | exact fun _ => (congrArg (BitVec.setWidth 64) BitVec.zero_or).trans (h.top rfl)
theorem entry_keeps (c : Ctx) (m : Mem) (w : σ) : Leads call (fun _ l s => I l s.r) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact ⟨rfl, ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem lands (t : St R) (k : Clean t.r) (x21 : t.r.x21 = 0x10000000#64) : ∃ l z, New.L20c_1 t = .goto l z ∧ I l z.r := by
  unfold New.L20c_1; dsimp only
  refine goto_ite ⟨.L298, _, rfl, rfl, k, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ ?_
  refine goto_ite ⟨.L20c, _, rfl, rfl, k, fun h => absurd h (by decide), fun _ => half_mask _, fun _ => x21⟩ ?_
  exact goto_ite ⟨.L20c, _, rfl, rfl, k, fun h => absurd h (by decide), fun _ => half_mask _, fun _ => x21⟩
    ⟨.L28c, _, rfl, rfl, k, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! Both come to the tile where the scan stops -/
section
variable {z : St R} (h : Ready z) (w : σ) {K : Nat} {l' : L} {z' : St R} (e : New.L20c_1 (stop z K) = .goto l' z')
include h e
theorem old_chain (is : Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry) (hm : ∀ j, j ≤ K → more z j = true) (hc : ∀ j, j ≤ K → hit z j = 0#64) (k : Nat) :
    ∀ n t, At z n t → n + k = K → ∃ a, Comes call Old.step a (New.L20c_1 t) w w l' z' := by
  induction k with
  | zero =>
    intro n t a eq; obtain rfl : n = K := by omega
    obtain ⟨p, e1, e2⟩ := one_tile h is w a (hc n (Nat.le_refl _)) hm
    refine ⟨1, w, .L20c, p, by rw [e1]; rfl, ?_⟩
    show (Old.L20c p).eval call w = _
    rw [e2, e]; rfl
  | succ k ih =>
    intro n t a eq
    obtain ⟨p, e1, e2⟩ := one_tile h is w a (hc n (by omega)) fun j hj => hm j (by omega)
    obtain ⟨b, g⟩ := ih (n + 1) _ (stop_at z n) (by omega)
    exact ⟨b + 1, w, .L20c, p, by rw [e1]; rfl, Comes.of_eval (X := Old.step) (t := Old.L20c p) e2 g⟩
theorem new_chain (is : Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry) (l : Landed z)
    (hm : ∀ j, j ≤ K → more z j = true) (hs : ∀ j, j < K → (!(hit z (j + 1) != 0#64) && more z (j + 1)) = true)
    (last : ¬(!(hit z (K + 1) != 0#64) && more z (K + 1)) = true) (k : Nat) :
    ∀ n, n + k = K → ∃ a, Comes call New.step a (New.L20c_4 (scan z n)) w w l' z' := by
  induction k with
  | zero =>
    intro n eq; obtain rfl : n = K := by omega
    refine ⟨3, w, .L20c_3, finish z n, by rw [scans h n hm, if_neg last]; rfl,
      w, .L20c, advance z n z.c z.m (cell z n) z.r.x1 z.r.x9, ?_, w, .L20c_1, stop z n, ?_, ?_⟩
    · show (New.L20c_3 _).eval call w = _
      rw [resumes h l]; rfl
    · show (New.L20c _).eval call w = _
      rw [new_shape, next_tile h is w (.inl rfl) _ _ _ _ hm, last_tile h l last]; rfl
    · show (New.L20c_1 (stop z n)).eval call w = _
      rw [e]; rfl
  | succ k ih =>
    intro n eq
    obtain ⟨b, g⟩ := ih (n + 1) (by omega)
    exact ⟨b + 1, w, .L20c_4, _, by rw [scans h n fun j hj => hm j (by omega), if_pos (hs n (by omega))]; rfl, g⟩
end

theorem loads_or (s : St R) (c : Ctx) (m : Mem) : (∀ k, loads s c m k = .trap) ∨ ∀ k, loads s c m k = k := by
  unfold loads
  repeat' split
  all_goals first | exact .inl fun _ => rfl | exact .inr fun _ => rfl

theorem shared (l : L) (s : St R) (h : inner l = false) (n : l ≠ .L20c) : Old.step l s = New.step l s := by
  cases l <;> first | exact absurd rfl n | exact absurd h (by decide) | rfl
theorem meets (is : Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry) (w : σ) (l : L) (s : St R) (h : I l s.r) :
    Meet call Old.step New.step (fun l s => I l s.r) l s w := by
  have same (e : Old.step l s = New.step l s) : Meet call Old.step New.step (fun l s => I l s.r) l s w := .same e fun _ _ _ e => (keeps w l s h).next e
  by_cases el : l = .L20c
  case neg => exact same (shared l s h.out el)
  subst el
  by_cases r : ((range s).setWidth 32 != 0#32) = true
  · exact same (by show Old.L20c s = New.L20c s; rw [old_shape, new_shape]; simp only [lookup, if_pos r])
  have o := old_shape s
  have n := new_shape s
  simp only [lookup, if_neg r, after] at o n
  change Old.step .L20c s = _ at o
  change New.step .L20c s = _ at n
  cases a : call w (.guest 0x28fadb4) (called s) s.m with
  | trap => exact .done (f := .trap) (Runs.now (by rw [o]; simp only [Step.eval, a])) (Runs.now (by rw [n]; simp only [Step.eval, a]))
  | throw w' c m => exact .done (f := .throw w' c m) (Runs.now (by rw [o]; simp only [Step.eval, a])) (Runs.now (by rw [n]; simp only [Step.eval, a]))
  | ret w' c m v =>
    have eo : (Old.step .L20c s).eval call w = (loads s c m (New.L20c_1 (land s c m))).eval call w' := by rw [o]; simp only [Step.eval, a]
    have en : (New.step .L20c s).eval call w = (loads s c m (if !((land s c m).r.x9 != 0#64) then check (land s c m) else .goto .L20c_1 (land s c m))).eval call w' := by
      rw [n]; simp only [Step.eval, a]
    rcases loads_or s c m with t | t
    · rw [t] at eo en; exact .done (f := .trap) (Runs.now eo) (Runs.now en)
    rw [t] at eo en
    obtain ⟨l1, z1, e1, i1⟩ := lands (land s c m) h.clean (h.x21 rfl)
    have x : Comes call Old.step 0 (Old.step .L20c s) w w' l1 z1 := by rw [e1] at eo; exact eo
    have plain (g : (New.step .L20c s).eval call w = .inl (w', .L20c_1, land s c m)) : Meet call Old.step New.step (fun l s => I l s.r) .L20c s w :=
      .again x (k := 1) ⟨w', .L20c_1, land s c m, g, by show (New.L20c_1 _).eval call w' = _; rw [e1]; rfl⟩ i1
    by_cases hit0 : (!((land s c m).r.x9 != 0#64)) = true
    · rw [if_pos hit0] at en
      have r0 : (range s).setWidth 32 = 0 := by simpa using r
      have rz : range s = 0 := by
        have : range s = ((range s).setWidth 32).setWidth 64 := by unfold range; simp
        rw [this, r0]; rfl
      have nr : outside (row (land s c m)) ((land s c m).r.x26.setWidth 32) = 0 := by
        rw [← r0]; unfold range outside row; dsimp only [land]; rw [h.x21 rfl, h.x8 rfl]; rfl
      rcases checks (z := land s c m) h.clean (h.x21 rfl) nr with g | ⟨g, rd, m0⟩
      · exact plain (by rw [en, g]; rfl)
      · have ld := landed rd h.clean rz
        generalize land s c m = z at *
        have fin : ∃ K, ¬(!(hit z (K + 1) != 0#64) && more z (K + 1)) = true := by
          refine Classical.byContradiction fun no => ?_
          have all (j : Nat) : more z j = true := by
            match j with
            | 0 => exact m0
            | j + 1 => have := Classical.not_not.mp (fun q => no ⟨j, q⟩); rw [Bool.and_eq_true] at this; exact this.2
          have := span rd (n := 40) fun j _ => all j; omega
        obtain ⟨K0, p0⟩ := fin
        obtain ⟨K, -, last, before⟩ := least (fun K => ¬(!(hit z (K + 1) != 0#64) && more z (K + 1)) = true) K0 p0
        have hs (j : Nat) (hj : j < K) : (!(hit z (j + 1) != 0#64) && more z (j + 1)) = true := Classical.not_not.mp (before j hj)
        have hm (j : Nat) (hj : j ≤ K) : more z j = true := by
          match j with
          | 0 => exact m0
          | j + 1 => have := hs j (by omega); rw [Bool.and_eq_true] at this; exact this.2
        have hc (j : Nat) (hj : j ≤ K) : hit z j = 0#64 := by
          match j with
          | 0 => rw [← ld.x9]; simpa using hit0
          | j + 1 => have := hs j (by omega); rw [Bool.and_eq_true] at this; simpa using this.1
        obtain ⟨l2, z2, e2, i2⟩ := lands (stop z K) (by exact ⟨ld.axis_, ld.bound_⟩) rd.x21
        obtain ⟨a1, c1⟩ := old_chain rd w' e2 is hm hc K 0 z (ld.at rd) (by omega)
        obtain ⟨a2, c2⟩ := new_chain rd w' e2 is ld hm hs last K 0 (by omega)
        have st : (⟨z.c, z.m, { z.r with axis_ := start z, bound_ := bound z }⟩ : St R) = scan z 0 := by
          unfold scan; rw [axis_0, cell_0, ← ld.x28, ← ld.v2, ← ld.v3]
        rw [g, st] at en
        exact .again (Comes.of_eval eo c1) (k := a2 + 1) ⟨w', .L20c_4, _, en, c2⟩ i2
    · rw [if_neg hit0] at en; exact plain (by rw [en]; rfl)

/- Surface::collideWithTileCommon with the scan does what it does without: for all registers, all memory and all that its callees do,
one ends exactly when the other does, in the same way (return, exception, trap), with the same Ctx, memory and calls of anything but
TileProxy::getTile. That one is taken from its own emitted code. -/
theorem tiles {σ : Type} (call : World σ) (is : Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry) (w : σ) (c : Ctx) (m : Mem) (f : Final σ L R) :
    Runs call Old.step (Old.entry c m) w f ↔ Runs call New.step (New.entry c m) w f :=
  twins (fun l s => I l s.r) (fun w l s h => meets is w l s h) (fun _ _ _ e => (entry_keeps c m w).next e) f
end

-- the hypothesis can be met
theorem met : ∃ call : World Unit, Is call 0x28fadb4 GetTile.Old.step GetTile.Old.entry :=
  Rt.met (fun _ l _ => by cases l <;> (as_aux_lemma => stays)) (fun _ _ _ => by stays)
end TilesProof

theorem Proof.same : Spec.same := ⟨TilesProof.met, fun call is w c m f => TilesProof.tiles call is w c m f⟩

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
