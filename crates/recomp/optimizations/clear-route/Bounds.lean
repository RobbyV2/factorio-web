prelude
import Twin
import Route
open Rt
noncomputable section
namespace Route

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def distance (i : Nat) := f64_u (BitVec.ofNat 32 i * 2#32)

theorem exactSteps : ∀ i : Fin 128,
    fadd64 (distance i.val) 0x4000000000000000#64 = distance (i.val + 1) := by
  decide +kernel

theorem exactDistances : ∀ j : Fin 127,
    let i := j.val + 1
    let d := (distance i).toNat
    Fmt.D.key d = (Fmt.D.mag d : Int) ∧
    1024 ≤ Fmt.D.mag d / 2^52 ∧ Fmt.D.mag d / 2^52 ≤ 1030 ∧
    Fmt.D.sig d = (2 * i) * 2 ^ (-Fmt.D.ex d).toNat := by
  decide +kernel

theorem reachable {x : U64} {i : Nat}
    (lo : (0 : Int) ≤ Fmt.D.key x.toNat)
    (mag : Fmt.D.mag x.toNat < 1031 * 2^52)
    (sig : Fmt.D.sig x.toNat < 2^53)
    (h : 2 * i ≤ Fmt.D.sig x.toNat >>> (-Fmt.D.ex x.toNat).toNat)
    (cap : i < 128) : flt64 x (distance i) = false := by
  suffices Fmt.D.key (distance i).toNat ≤ Fmt.D.key x.toNat by
    simp only [flt64, Fmt.lt, decide_eq_false (Int.not_lt.mpr this), Bool.and_false]
  cases i with
  | zero => exact lo
  | succ i =>
    obtain ⟨key, low, high, eq⟩ := exactDistances ⟨i, by omega⟩
    let d := (distance (i+1)).toNat
    change Fmt.D.key d = (Fmt.D.mag d : Int) at key
    change 1024 ≤ Fmt.D.mag d / 2^52 at low
    change Fmt.D.mag d / 2^52 ≤ 1030 at high
    change Fmt.D.sig d = (2*(i+1)) * 2 ^ (-Fmt.D.ex d).toNat at eq
    rw [key]
    have kx : Fmt.D.key x.toNat = (Fmt.D.mag x.toNat : Int) := by
      unfold Fmt.key at lo ⊢
      split at lo <;> rename_i neg <;> simp only [neg, ite_true, ite_false, Bool.false_eq_true] <;> omega
    rw [kx]
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at h
    have sd : Fmt.D.sig d = Fmt.D.mag d % 2^52 + 2^52 := by
      simp only [Fmt.sig, show Fmt.D.man = 52 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
      split <;> omega
    by_cases q : Fmt.D.mag x.toNat / 2^52 < Fmt.D.mag d / 2^52
    · have e : (-Fmt.D.ex d).toNat+1 ≤ (-Fmt.D.ex x.toNat).toNat := by
        simp only [Fmt.ex, show Fmt.D.man = 52 from rfl, Nat.shiftRight_eq_div_pow, show Fmt.D.low = -1074 from rfl]
        omega
      have p := Nat.mul_le_mul_left (2*(i+1)) (Nat.pow_le_pow_right (n := 2) (by decide) e)
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← eq] at p
      omega
    · by_cases u : Fmt.D.mag x.toNat / 2^52 = Fmt.D.mag d / 2^52
      · have e : Fmt.D.ex x.toNat = Fmt.D.ex d := by
          simp only [Fmt.ex, show Fmt.D.man = 52 from rfl, Nat.shiftRight_eq_div_pow, u]
        rw [e, ← eq] at h
        have sx : Fmt.D.sig x.toNat = Fmt.D.mag x.toNat % 2^52 + 2^52 := by
          simp only [Fmt.sig, show Fmt.D.man = 52 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
          split <;> omega
        omega
      · omega

theorem budget {x : U64} (lo : fle64 (f64_s 0#32) x = true)
    (hi : flt64 x (f64_s 0xfe#32) = true) : (trunc_u_i32_f64 x).toNat < 256 ∧
    ∀ i, 2 * i ≤ (trunc_u_i32_f64 x).toNat → flt64 x (distance i) = false := by
  have mag : Fmt.D.mag x.toNat < 1031 * 2^52 := by
    have a := of_decide_eq_true (Bool.and_eq_true_iff.mp lo).2
    have b := of_decide_eq_true (Bool.and_eq_true_iff.mp hi).2
    change (0 : Int) ≤ Fmt.D.key x.toNat at a
    change Fmt.D.key x.toNat < (0x406fc00000000000 : Int) at b
    unfold Fmt.key at a b
    split at a <;> rename_i s <;> simp only [s, Bool.false_eq_true, ite_true, ite_false] at b <;> omega
  have ne : Fmt.D.isInf x.toNat = false := by
    simp only [Fmt.isInf, show Fmt.D.inf = 2047 * 2^52 from rfl, beq_eq_false_iff_ne]
    omega
  have ex : Fmt.D.ex x.toNat ≤ -45 := by
    unfold Fmt.ex
    rw [show Fmt.D.man = 52 from rfl, Nat.shiftRight_eq_div_pow, show Fmt.D.low = -1074 from rfl]
    omega
  have sig : Fmt.D.sig x.toNat < 2 ^ 53 := by
    unfold Fmt.sig
    simp only [show Fmt.D.man = 52 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    split <;> omega
  have sh : Fmt.D.sig x.toNat >>> (-Fmt.D.ex x.toNat).toNat < 256 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 45 ≤ (-Fmt.D.ex x.toNat).toNat by omega)
    omega
  let z := Fmt.D.toInt 0 (2^32 - 1) x.toNat
  have hz : 0 ≤ z ∧ z ≤ (Fmt.D.sig x.toNat >>> (-Fmt.D.ex x.toNat).toNat : Nat) := by
    unfold z Fmt.toInt
    simp only [ne, Bool.false_eq_true, ite_false, ite_eq_right (show ¬0 ≤ Fmt.D.ex x.toNat by omega)]
    split
    · exact ⟨Int.le_refl 0, Int.natCast_nonneg _⟩
    · have nonneg := Int.natCast_nonneg (Fmt.D.sig x.toNat >>> (-Fmt.D.ex x.toNat).toNat)
      split <;> omega
  change (BitVec.ofInt 32 z).toNat < 256 ∧ ∀ i, 2 * i ≤ (BitVec.ofInt 32 z).toNat → flt64 x (distance i) = false
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hz.1 (by omega)]
  refine ⟨by omega, fun i h => reachable (x := x) ?_ mag sig (by omega) (by omega)⟩
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp lo).2

structure Span (m : Mem) (f a : U64) (lo hi : Nat) : Prop where
  stack : f.toNat + 16 ≤ (m.size <<< 16).toNat
  bound : a.toNat + hi ≤ (m.size <<< 16).toNat
  sep : f.toNat + 16 ≤ a.toNat + lo ∨ a.toNat + hi ≤ f.toNat

theorem span {m : Mem} {f a lo hi : U64} (hf : f.toNat + 16 ≤ (m.size <<< 16).toNat)
    (ord : lo.toNat ≤ hi.toNat) (len : hi.toNat ≤ (m.size <<< 16).toNat)
    (h : ((m.size <<< 16) - hi).ult a = false)
    (sep : ((a + lo).ult (f + 16#64) && f.ult (a + hi)) = false) :
    Span m f a lo.toNat hi.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Bool.and_eq_false_iff] at h sep
  have := (m.size <<< 16).isLt
  constructor <;> bv_omega

theorem Span.slice {m : Mem} {f a : U64} {lo hi : Nat} (h : Span m f a lo hi)
    (b : U64) (k n : Nat) (left : a.toNat + lo ≤ b.toNat + k)
    (right : b.toNat + k + n ≤ a.toNat + hi) (some : 0 < n := by decide) :
    inside m b k n = true ∧ Apart (at' b + BitVec.ofNat 64 k) n f 16 := by
  obtain ⟨stack, bound, sep⟩ := h
  obtain ⟨ins, eq⟩ := near (m := m) (a := b) (k := k) (n := n) (by omega) some
  have := (m.size <<< 16).isLt
  have q : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [eq]
  exact ⟨ins, by constructor <;> bv_omega⟩

theorem Span.read {m : Mem} {f a : U64} {lo hi : Nat} (h : Span m f a lo hi)
    (k n : Nat) (left : lo ≤ k := by decide) (right : k + n ≤ hi := by decide) (some : 0 < n := by decide) :
    inside m a k n = true ∧ Apart (at' a + BitVec.ofNat 64 k) n f 16 :=
  h.slice a k n (by omega) (by omega) some

namespace Batch

set_option maxHeartbeats 2000000

theorem packed (x y z w span : U64) (ok : (x ||| y ||| z ||| w) ≤ span) :
    x ≤ span ∧ y ≤ span ∧ z ≤ span ∧ w ≤ span := by
  have left (a b : U64) : a ≤ (a ||| b) := by
    rw [BitVec.le_def, BitVec.toNat_or]
    exact Nat.left_le_or
  have right (a b : U64) : b ≤ (a ||| b) := by
    rw [BitVec.le_def, BitVec.toNat_or]
    exact Nat.right_le_or
  have h := BitVec.le_trans (left _ w) ok
  have g := BitVec.le_trans (left _ z) h
  exact ⟨BitVec.le_trans (left x y) g, BitVec.le_trans (right x y) g,
         BitVec.le_trans (right _ z) h, BitVec.le_trans (right _ w) ok⟩

def safe (p sp bytes : U64) := sp.toNat ≤ p.toNat ∧ p.toNat + 384 ≤ bytes.toNat

theorem safePtr (p sp bytes : U64) (mem : 384 ≤ bytes)
    (room : sp ≤ bytes - 384) (ok : p - sp ≤ bytes - 384 - sp) :
    safe p sp bytes := by
  have limit := bytes.isLt
  have sub := BitVec.toNat_sub_of_le mem
  have small : (384 : U64).toNat = 384 := by decide
  rw [BitVec.le_def, BitVec.toNat_sub_of_le room, sub, small] at ok
  rw [BitVec.le_def, sub, small] at room
  rw [BitVec.le_def, small] at mem
  unfold safe
  by_cases forward : sp ≤ p
  · rw [BitVec.toNat_sub_of_le forward] at ok
    rw [BitVec.le_def] at forward
    omega
  · have below : p < sp := BitVec.not_le.mp forward
    rw [BitVec.toNat_sub_of_lt below] at ok
    rw [BitVec.lt_def] at below
    omega

theorem group (a b c d sp bytes : U64) (mem : 65536 ≤ bytes)
    (room : sp ≤ bytes - 384)
    (ok : ((a-sp) ||| (b-sp) ||| (c-sp) ||| (d-sp)) ≤ bytes - 384 - sp) :
    safe a sp bytes ∧ safe b sp bytes ∧ safe c sp bytes ∧ safe d sp bytes := by
  obtain ⟨ha,hb,hc,hd⟩ := packed _ _ _ _ _ ok
  have h : 384 ≤ bytes := BitVec.le_trans (by decide : (384 : U64) ≤ 65536) mem
  exact ⟨safePtr _ _ _ h room ha, safePtr _ _ _ h room hb, safePtr _ _ _ h room hc, safePtr _ _ _ h room hd⟩

theorem same (a b c d ref : BitVec 128)
    (ok : (((a ^^^ ref) ||| (b ^^^ ref)) ||| ((c ^^^ ref) ||| (d ^^^ ref))) = 0#128) :
    a = ref ∧ b = ref ∧ c = ref ∧ d = ref := by
  simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2.1, ok.2.2⟩

def path (r : Route.R) := r.start_ + (r.i_ * 32#32).setWidth 64
def rail (s : St Route.R) (k : U64) := ld64 s.m (path s.r + k)
def identical (s : St Route.R) (k : U64) :=
  safe (rail s k) s.r.sp s.r.bytes_ ∧ ld128 s.m (rail s k + 368) = s.r.row_

def valid (s : St Route.R) (next : Step Route.L Route.R) : Prop :=
    next = .goto .L60_4_2 s ∨
    next = .goto .L60_4_3 ⟨s.c,s.m,{ s.r with i_ := s.r.i_ + 4#32 }⟩ ∧
    s.r.i_.toNat + 5 ≤ s.r.n_.toNat ∧
    identical s 32 ∧ identical s 64 ∧ identical s 96 ∧ identical s 128

theorem emitted (s : St Route.R)
    (actual : s.r.bytes_ = s.m.size <<< 16)
    (mem : 65536 ≤ s.r.bytes_)
    (room : s.r.sp ≤ s.r.bytes_ - 384)
    (cap : s.r.n_.toNat ≤ 128)
    (index : s.r.i_.toNat ≤ s.r.n_.toNat)
    (extent : s.r.start_.toNat + s.r.n_.toNat * 32 + 8 ≤ s.r.bytes_.toNat) :
    valid s (Route.New.L60_4_3 s) := by
  unfold Route.New.L60_4_3
  dsimp only
  by_cases accepted : BitVec.ule (s.r.i_ + 5#32) s.r.n_ = true
  · rw [ite_eq_left accepted]
    have h : s.r.i_.toNat + 5 ≤ s.r.n_.toNat := by
      rw [BitVec.ule, decide_eq_true_eq] at accepted
      rw [BitVec.toNat_add_of_lt (x := s.r.i_) (y := 5#32)
        (by change s.r.i_.toNat + 5 < 2^32; omega)] at accepted
      exact accepted
    have q : (path s.r).toNat = s.r.start_.toNat + s.r.i_.toNat * 32 := by
      have lim := s.r.bytes_.isLt
      have idx : ((s.r.i_ * 32#32).setWidth 64).toNat = s.r.i_.toNat * 32 := by
        rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
        exact BitVec.toNat_mul_of_lt (x := s.r.i_) (y := 32#32)
          (by change s.r.i_.toNat * 32 < 2^32; omega)
      unfold path
      rw [BitVec.toNat_add_of_lt (x := s.r.start_) (y := (s.r.i_ * 32#32).setWidth 64)
        (by rw [idx]; omega),idx]
    have fit (k : Nat) (hk : k ≤ 128) :=
      near (m := s.m) (a := path s.r) (k := k) (n := 8) (by rw [q,←actual]; omega) (by decide)
    have p := fit 128 (by decide)
    simp only [← show path s.r = s.r.start_ + (s.r.i_ * 32#32).setWidth 64 from rfl,
      (fit 32 (by decide)).1,(fit 64 (by decide)).1,(fit 96 (by decide)).1,p.1,p.2,
      Bool.not_true,Bool.false_eq_true,↓reduceIte]
    let offsets := ((rail s 32 - s.r.sp) ||| (rail s 64 - s.r.sp) |||
        (rail s 96 - s.r.sp) ||| (rail s 128 - s.r.sp))
    by_cases addresses : BitVec.ult (s.r.bytes_ - 384#64 - s.r.sp) offsets = true
    · unfold offsets rail at addresses
      rw [ite_eq_left addresses]
      exact Or.inl rfl
    · unfold offsets rail at addresses
      rw [ite_eq_right addresses]
      have within : (((rail s 32 - s.r.sp) ||| (rail s 64 - s.r.sp) |||
        (rail s 96 - s.r.sp) ||| (rail s 128 - s.r.sp))) ≤ s.r.bytes_ - 384 - s.r.sp := by
        exact BitVec.not_lt.mp (fun x => addresses (decide_eq_true x))
      obtain ⟨a,b,c,d⟩ := group _ _ _ _ _ _ mem room within
      have read (k : U64) (valid : safe (rail s k) s.r.sp s.r.bytes_) :=
        near (m := s.m) (a := rail s k) (k := 368) (n := 16) (by rw [←actual]; have := valid.2; omega) (by decide)
      have ra := read _ a
      have rb := read _ b
      have rc := read _ c
      have rd := read _ d
      unfold rail at ra rb rc rd
      simp only [ra.1,rb.1,rc.1,rd.1,ra.2,rb.2,rc.2,rd.2,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      let check (k : U64) := ld128 s.m (rail s k + 368) ^^^ s.r.row_
      let combined := (check 32 ||| check 64) ||| (check 96 ||| check 128)
      by_cases miss : (combined != 0#128) = true
      · unfold combined check rail at miss
        rw [ite_eq_left miss]
        exact Or.inl rfl
      · unfold combined check rail at miss
        rw [ite_eq_right miss]
        have hit := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr miss)
        obtain ⟨ma,mb,mc,md⟩ := same _ _ _ _ _ hit
        exact Or.inr ⟨rfl,h,⟨a,ma⟩,⟨b,mb⟩,⟨c,mc⟩,⟨d,md⟩⟩
  · rw [ite_eq_right accepted]
    exact Or.inl rfl

end Batch
end Route
