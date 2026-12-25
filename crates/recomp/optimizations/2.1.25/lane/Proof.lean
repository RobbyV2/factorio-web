prelude
import Expected
import Accessed
import Spec
import Twin
import Lane
noncomputable section
open Rt Lane
namespace LaneProof
attribute [local irreducible] add32 add64

-- the scan's own locals have no value outside it, and the loop's cursors are 32-bit
abbrev Clean (r : R) : Prop :=
  r.begin_ = 0 ∧ r.last_ = 0 ∧ r.p_ = 0 ∧ r.delta_ = 0 ∧ r.first_ = 0 ∧ r.limit_ = 0 ∧ r.next_ = 0 ∧ r.pos_ = 0
def small (x : U64) : Prop := (x.setWidth 32).setWidth 64 = x
def inner : L → Bool | .L140_1 | .L140_1_1 | .lane_done => true | _ => false
def loop : L → Bool | .L140 | .L19c | .L1bc => true | _ => false
def before : L → Bool | .L118 => true | _ => false
structure I (l : L) (r : R) : Prop where
  out : inner l = false
  clean : Clean r
  x11 : (loop l || before l) = true → small r.x11
  x15 : loop l = true → small r.x15
  x21 : loop l = true → small r.x21

theorem small_mk (x : U32) : small (x.setWidth 64) := by simp [small]
theorem small_0 : small 0#64 := rfl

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
      | exact fun _ => small_mk _
      | exact fun _ => small_0
      | exact fun _ => h.x11 rfl
      | exact fun _ => h.x15 rfl
      | exact fun _ => h.x21 rfl

@[simp] theorem narrow (x : U32) : (x.setWidth 64).setWidth 32 = x := by simp

-- the n-th item from here: its slot, its address, its distance, and the position before it
section
variable (s : St R)
def slot (n : Nat) : U32 :=
  let raw := s.r.x14.setWidth 32 + (s.r.x21.setWidth 32 + BitVec.ofNat 32 n)
  raw - if csub32 raw (s.r.x15.setWidth 32) 3 then 0#32 else s.r.x15.setWidth 32
def addr (n : Nat) : U64 := s.r.x12 + ((slot s n).setWidth 64) <<< 5
def gap (n : Nat) : U32 := ld32 s.m (at' (addr s n))
def pos : Nat → U32
  | 0 => s.r.x11.setWidth 32
  | n + 1 => gap s n + pos n
def last : Nat → U64
  | 0 => s.r.x18
  | n + 1 => (pos s n).setWidth 64

-- what New computes before the scan
def raw : U32 := s.r.x14.setWidth 32 + s.r.x21.setWidth 32
def first : U32 := if BitVec.ult ((raw s).setWidth 64) s.r.x15 then raw s else raw s - s.r.x15.setWidth 32
def room : U32 := if BitVec.ult ((raw s).setWidth 64) s.r.x15 then s.r.x15.setWidth 32 - raw s else 0#32 - raw s
def stop : U32 :=
  if BitVec.ult (room s - 1#32) (s.r.x13.setWidth 32 - s.r.x21.setWidth 32 - 1#32) then room s - 1#32
  else s.r.x13.setWidth 32 - s.r.x21.setWidth 32 - 1#32
def base : U64 := s.r.x12 + ((first s).setWidth 64) <<< 5
def limit : U32 := s.r.x2.setWidth 32 - 0x40#32

theorem slt_nat (x y : U32) : BitVec.slt x y = decide ((x + 0x80000000#32).toNat < (y + 0x80000000#32).toNat) := by
  have hx := x.isLt; have hy := y.isLt
  have a (z : U32) : (z + 0x80000000#32).toNat = (z.toNat + 2147483648) % 4294967296 := by rw [BitVec.toNat_add]; rfl
  have b (z : U32) (h : z.toNat < 4294967296) : z.toInt = ((z.toNat + 2147483648) % 4294967296 : Nat) - 2147483648 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  unfold BitVec.slt
  rw [a, a, b x hx, b y hy]
  exact decide_eq_decide.mpr (by omega)

variable {s} (hx : small s.r.x15)
include hx
theorem cap : BitVec.ult ((raw s).setWidth 64) s.r.x15 = true ↔ (raw s).toNat < (s.r.x15.setWidth 32).toNat := by
  rw [← hx]; simp only [BitVec.ult, narrow, BitVec.toNat_setWidth, decide_eq_true_eq]
  have := (raw s).isLt; have := (BitVec.setWidth 32 s.r.x15).isLt
  omega

theorem slots {n : Nat} (h : n ≤ (stop s).toNat) : slot s n = first s + BitVec.ofNat 32 n ∧ (first s).toNat + n < 2 ^ 32 := by
  have hr : n ≤ (room s - 1#32).toNat := by
    unfold stop at h; split at h
    · exact h
    · rename_i g; simp only [BitVec.ult, decide_eq_true_eq] at g; omega
  have hn : n < 2 ^ 32 := by have := (room s - 1#32).isLt; omega
  have e : s.r.x14.setWidth 32 + (s.r.x21.setWidth 32 + BitVec.ofNat 32 n) = raw s + BitVec.ofNat 32 n := by
    unfold raw; rw [BitVec.add_assoc]
  unfold slot first; simp only [e, csub_3]
  unfold room at hr
  have := cap hx
  by_cases g : (raw s).toNat < (s.r.x15.setWidth 32).toNat
  · rw [if_pos (this.mpr g)] at hr ⊢
    generalize raw s = a at *; generalize s.r.x15.setWidth 32 = b at *
    have : BitVec.ule b (a + BitVec.ofNat 32 n) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not]; bv_omega
    rw [this]; constructor <;> simp <;> bv_omega
  · have g' : ¬BitVec.ult ((raw s).setWidth 64) s.r.x15 = true := fun x => g (this.mp x)
    rw [if_neg g'] at hr ⊢
    generalize raw s = a at *; generalize s.r.x15.setWidth 32 = b at *
    have : BitVec.ule b (a + BitVec.ofNat 32 n) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]; bv_omega
    rw [this]; constructor <;> simp <;> bv_omega

theorem places {n : Nat} (h : n ≤ (stop s).toNat) : addr s n = base s + BitVec.ofNat 64 (32 * n) := by
  obtain ⟨a, b⟩ := slots hx h
  unfold addr base; rw [a]
  generalize first s = f at *
  bv_omega
end

theorem mask (x : U32) : x.setWidth 64 &&& 0xffffffff#64 = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
    show 0xffffffff % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
theorem sub32 (a b : U32) : (add32 a (~~~b) 1#32).1 = a - b := by
  unfold add32
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable (s : St R)
-- the state in which both leave the loop at item n
def found (n : Nat) : R := { s.r with
  x3 := (gap s n).setWidth 64, x8 := (pos s n + 0x40#32 - s.r.x2.setWidth 32).setWidth 64, x11 := (pos s n).setWidth 64
  x16 := (slot s n).setWidth 64, x17 := (pos s n + 0x40#32).setWidth 64, x18 := last s n
  x21 := (s.r.x21.setWidth 32 + BitVec.ofNat 32 n).setWidth 64, x22 := (pos s (n + 1)).setWidth 64 }
-- the original at item n, whatever the item before left
def turn (n : Nat) (x3 x8 x16 x17 x22 fa_ fb_ : U64) : St R := ⟨s.c, s.m, { s.r with
  x3 := x3, x8 := x8, x16 := x16, x17 := x17, x22 := x22, fa_ := fa_, fb_ := fb_, x11 := (pos s n).setWidth 64
  x18 := last s n, x21 := (s.r.x21.setWidth 32 + BitVec.ofNat 32 n).setWidth 64 }⟩
-- New at item n
def scan (n : Nat) (d x : U32) : St R := ⟨s.c, s.m, { s.r with
  begin_ := base s, first_ := first s, last_ := base s + ((stop s).setWidth 64) <<< 5, limit_ := limit s, delta_ := d, next_ := x
  p_ := base s + BitVec.ofNat 64 (32 * n), pos_ := pos s n, x18 := last s n }⟩
end

theorem pos_next (s : St R) (n : Nat) : pos s n + gap s n = pos s (n + 1) := BitVec.add_comm _ _

-- what an item's test leads to
theorem old_140 (s : St R) (n : Nat) (a b d e f g h : U64) (le : csub32 (pos s n + 0x40#32) (s.r.x2.setWidth 32) 13 = true) :
    Old.L140 (turn s n a b d e f g h) = if !inside s.m (addr s n) 0 4 then .trap else .goto .L1bc ⟨s.c, s.m, { found s n with
      fa_ := (pos s n + 0x40#32).setWidth 64, fb_ := (s.r.x2.setWidth 32).setWidth 64 }⟩ := by
  unfold Old.L140; dsimp only [turn]
  simp only [narrow, sub32, mask, le, ite_true]
  rfl

theorem old_1bc (s : St R) (n : Nat) (fa fb : U64) (le : csub32 (s.r.x2.setWidth 32) (pos s (n + 1)) 11 = false)
    (ne : csub32 (s.r.x13.setWidth 32) (s.r.x21.setWidth 32 + BitVec.ofNat 32 (n + 1)) 1 = true) :
    Old.L1bc ⟨s.c, s.m, { found s n with fa_ := fa, fb_ := fb }⟩ = .goto .L140 (turn s (n + 1) ((gap s n).setWidth 64) 0#64
      ((slot s n).setWidth 64) ((pos s n + 0x40#32).setWidth 64) ((pos s (n + 1)).setWidth 64) ((s.r.x13.setWidth 32).setWidth 64)
      ((s.r.x21.setWidth 32 + BitVec.ofNat 32 (n + 1)).setWidth 64)) := by
  have e : s.r.x21.setWidth 32 + BitVec.ofNat 32 n + 1#32 = s.r.x21.setWidth 32 + BitVec.ofNat 32 (n + 1) := by bv_omega
  unfold Old.L1bc; dsimp only [found]
  simp only [narrow, e, le, ne, ite_true, BitVec.zero_or]
  rfl

theorem new_tail (s : St R) (n : Nat) (d x : U32) (at_ : addr s n = base s + BitVec.ofNat 64 (32 * n)) :
    New.L140_1_1 (scan s n d x) = if !inside s.m (addr s n) 0 4 then .trap else
      if BitVec.slt (limit s) (pos s (n + 1)) || (base s + BitVec.ofNat 64 (32 * n) == base s + ((stop s).setWidth 64) <<< 5)
      then .goto .lane_done (scan s n (gap s n) (pos s (n + 1)))
      else .goto .L140_1_1 (scan s (n + 1) (gap s n) (pos s (n + 1))) := by
  have e : base s + BitVec.ofNat 64 (32 * n) + 0x20#64 = base s + BitVec.ofNat 64 (32 * (n + 1)) := by bv_omega
  unfold New.L140_1_1; dsimp only [scan]
  have i : inside s.m (base s + BitVec.ofNat 64 (32 * n)) 0 4 = inside s.m (addr s n) 0 4 := by rw [at_]
  have g : ld32 s.m (at' (base s + BitVec.ofNat 64 (32 * n))) = gap s n := by rw [← at_]; rfl
  simp only [e, i, g, pos_next]
  rfl

theorem new_done (s : St R) (n : Nat) (h : n ≤ (stop s).toNat) (hx : small s.r.x15) (k : Clean s.r) :
    New.lane_done (scan s n (gap s n) (pos s (n + 1))) = .goto .L1bc ⟨s.c, s.m, found s n⟩ := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
  have := (stop s).isLt
  have e : ((base s + BitVec.ofNat 64 (32 * n) - base s) >>> 5).setWidth 32 = BitVec.ofNat 32 n := by bv_omega
  unfold New.lane_done; dsimp only [scan, found]
  simp only [e, ← (slots hx h).1, k1, k2, k3, k4, k5, k6, k7, k8]

theorem least (p : Nat → Prop) (k : Nat) : p k → ∃ n, n ≤ k ∧ p n ∧ ∀ j, j < n → ¬p j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    by_cases g : ∃ j, j < k ∧ p j
    · obtain ⟨j, a, b⟩ := g; obtain ⟨n, c, d⟩ := ih j a b; exact ⟨n, by omega, d⟩
    · exact ⟨k, Nat.le_refl _, h, fun j a b => g ⟨j, a, b⟩⟩

variable {w : σ} {s : St R} {N : Nat}
def stops (s : St R) (n : Nat) : Prop :=
  inside s.m (addr s n) 0 4 = false ∨ BitVec.slt (limit s) (pos s (n + 1)) = true ∨ n = (stop s).toNat
-- N is the item both stop at
structure Stop (s : St R) (N : Nat) : Prop where
  le : N ≤ (stop s).toNat
  here : stops s N
  before : ∀ j, j < N → ¬stops s j
  x15 : small s.r.x15
  clean : Clean s.r

-- a run that traps at item N, or leaves the loop there
def Ends (call : World σ) (w : σ) (s : St R) (N : Nat) (X : L → St R → Step L R) (r : R) (t : Step L R) : Prop :=
  if inside s.m (addr s N) 0 4 = true then ∃ a, Comes call X a t w w .L1bc ⟨s.c, s.m, r⟩ else Runs call X t w .trap
theorem Ends.goto {X : L → St R → Step L R} {r l z} (h : Ends call w s N X r (X l z)) : Ends call w s N X r (.goto l z) := by
  unfold Ends at *; split at h
  · rw [ite_eq_left ‹_›]; exact ⟨_, Comes.goto (n := 0) (by simp only [Comes, Step.eval]) h.choose_spec⟩
  · rw [ite_eq_right ‹_›]; exact Runs.eval rfl h

theorem Stop.moves (h : Stop s N) {n : Nat} (lt : n < N) :
    inside s.m (addr s n) 0 4 = true ∧ BitVec.slt (limit s) (pos s (n + 1)) = false ∧ n < (stop s).toNat := by
  have := h.before n lt; have := h.le
  simp only [stops, not_or, Bool.not_eq_false, Bool.not_eq_true] at *
  exact ⟨by simp_all, by simp_all, by omega⟩

theorem done_ends (h : Stop s N) : Ends call w s N New.step (found s N) (.goto .lane_done (scan s N (gap s N) (pos s (N + 1)))) ∨
    inside s.m (addr s N) 0 4 = false := by
  cases i : inside s.m (addr s N) 0 4
  · exact .inr rfl
  · left; unfold Ends; rw [ite_eq_left i]
    refine ⟨1, w, .lane_done, _, rfl, ?_⟩
    show (New.lane_done _).eval call w = _
    rw [new_done s N h.le h.x15 h.clean]; rfl

theorem tail_ends (h : Stop s N) (k : Nat) : ∀ n d x, n + k = N → Ends call w s N New.step (found s N) (New.L140_1_1 (scan s n d x)) := by
  induction k with
  | zero =>
    intro n d x e; obtain rfl : n = N := by omega
    rw [new_tail s n d x (places h.x15 h.le)]
    rcases done_ends (call := call) (w := w) h with g | g
    · cases i : inside s.m (addr s n) 0 4
      · unfold Ends; rw [ite_eq_right (by simp [i])]; exact Runs.now rfl
      · have c : (BitVec.slt (limit s) (pos s (n + 1)) || (base s + BitVec.ofNat 64 (32 * n) == base s + ((stop s).setWidth 64) <<< 5)) = true := by
          rcases h.here with a | a | a
          · rw [i] at a; exact absurd a (by decide)
          · rw [a]; rfl
          · have : base s + BitVec.ofNat 64 (32 * n) = base s + ((stop s).setWidth 64) <<< 5 := by
              have := (stop s).isLt; bv_omega
            rw [this]; simp
        rw [c]; exact g
    · unfold Ends; rw [ite_eq_right (by simp [g]), g]; exact Runs.now rfl
  | succ k ih =>
    intro n d x e
    obtain ⟨a, b, c⟩ := h.moves (n := n) (by omega)
    rw [new_tail s n d x (places h.x15 (by omega)), a, b]
    have : (base s + BitVec.ofNat 64 (32 * n) == base s + ((stop s).setWidth 64) <<< 5) = false := by
      have := (stop s).isLt; simp only [beq_eq_false_iff_ne]; bv_omega
    rw [this]
    exact Ends.goto (ih (n + 1) _ _ (by omega))

def item (s : St R) (n : Nat) (rest : Step L R) : Step L R :=
  if !inside s.m (addr s n) 0 4 then .trap else
    if BitVec.slt (limit s) (pos s (n + 1)) then .goto .lane_done (scan s n (gap s n) (pos s (n + 1))) else rest
theorem item_ends (h : Stop s N) {n rest} (le : n ≤ N) (lt : n < (stop s).toNat) (r : n < N → Ends call w s N New.step (found s N) rest) :
    Ends call w s N New.step (found s N) (item s n rest) := by
  unfold item
  by_cases e : n < N
  · obtain ⟨a, b, _⟩ := h.moves e; rw [a, b]; exact r e
  · obtain rfl : n = N := by omega
    rcases done_ends (call := call) (w := w) h with g | g
    · cases i : inside s.m (addr s n) 0 4
      · unfold Ends; rw [ite_eq_right (by simp [i])]; exact Runs.now rfl
      · rcases h.here with a | a | a
        · rw [i] at a; exact absurd a (by decide)
        · rw [a]; exact g
        · omega
    · unfold Ends; rw [ite_eq_right (by simp [g]), g]; exact Runs.now rfl

theorem new_group (hx : small s.r.x15) (n : Nat) (d x : U32) (h : n + 4 ≤ (stop s).toNat) :
    New.L140_1 (scan s n d x) = item s n (item s (n + 1) (item s (n + 2) (item s (n + 3)
      (.goto .L140_1 (scan s (n + 4) (gap s (n + 3)) (pos s (n + 4))))))) := by
  have := (stop s).isLt
  have g : BitVec.ule 0x80#64 (base s + ((stop s).setWidth 64) <<< 5 - (base s + BitVec.ofNat 64 (32 * n))) = true := by
    simp only [BitVec.ule, decide_eq_true_eq]; bv_omega
  have e (n : Nat) : base s + BitVec.ofNat 64 (32 * n) + 0x20#64 = base s + BitVec.ofNat 64 (32 * (n + 1)) := by bv_omega
  have i (k : Nat) (h : k ≤ (stop s).toNat) : inside s.m (base s + BitVec.ofNat 64 (32 * k)) 0 4 = inside s.m (addr s k) 0 4 := by rw [places hx h]
  have l (k : Nat) (h : k ≤ (stop s).toNat) : ld32 s.m (at' (base s + BitVec.ofNat 64 (32 * k))) = gap s k := by rw [← places hx h]; rfl
  unfold New.L140_1 item; dsimp only [scan]
  simp only [g, ite_true, e, pos_next, i n (by omega), i (n + 1) (by omega), i (n + 1 + 1) (by omega), i (n + 1 + 1 + 1) (by omega),
    l n (by omega), l (n + 1) (by omega), l (n + 1 + 1) (by omega), l (n + 1 + 1 + 1) (by omega)]
  rfl
theorem new_rest (n : Nat) (d x : U32) (le : n ≤ (stop s).toNat) (h : ¬n + 4 ≤ (stop s).toNat) :
    New.L140_1 (scan s n d x) = .goto .L140_1_1 (scan s n d x) := by
  have := (stop s).isLt
  have g : BitVec.ule 0x80#64 (base s + ((stop s).setWidth 64) <<< 5 - (base s + BitVec.ofNat 64 (32 * n))) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not]; bv_omega
  unfold New.L140_1; dsimp only [scan]
  rw [g]; rfl

theorem group_ends (h : Stop s N) (k : Nat) : ∀ n d x, n + k = N → Ends call w s N New.step (found s N) (New.L140_1 (scan s n d x)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n d x e
    have := h.le
    by_cases g : n + 4 ≤ (stop s).toNat
    · rw [new_group h.x15 n d x g]
      refine item_ends h (by omega) (by omega) fun _ => item_ends h (by omega) (by omega) fun _ =>
        item_ends h (by omega) (by omega) fun _ => item_ends h (by omega) (by omega) fun _ => Ends.goto ?_
      exact ih (k - 4) (by omega) (n + 4) _ _ (by omega)
    · rw [new_rest n d x (by omega) g]; exact Ends.goto (tail_ends h k n d x e)

-- where 64 fits behind the position without passing the bound, as signed numbers
def fits (s : St R) (n : Nat) : Prop := (pos s n + 0x80000000#32).toNat + 64 ≤ (s.r.x2.setWidth 32 + 0x80000000#32).toNat
theorem fits_0 (g : BitVec.sle ((s.r.x11.setWidth 32).signExtend 64 + 0x40#64) ((s.r.x2.setWidth 32).signExtend 64) = true) : fits s 0 := by
  unfold fits pos
  generalize s.r.x11.setWidth 32 = a at *; generalize s.r.x2.setWidth 32 = b at *
  have ha := a.isLt; have hb := b.isLt
  have t (z : U32) (h : z.toNat < 2 ^ 32) : (z.signExtend 64).toInt = ((z.toNat + 2147483648) % 4294967296 : Nat) - 2147483648 := by
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond]; split <;> omega
  have u (z : U32) : (z + 0x80000000#32).toNat = (z.toNat + 2147483648) % 4294967296 := by rw [BitVec.toNat_add]; rfl
  simp only [BitVec.sle, decide_eq_true_eq, BitVec.toInt_add, t a ha, t b hb] at g
  rw [show (0x40#64).toInt = 64 from rfl, Int.bmod_eq_of_le (by omega) (by omega)] at g
  rw [u, u]; omega
theorem limits (n : Nat) (h : fits s 0) : BitVec.slt (limit s) (pos s n) = false ↔ fits s n := by
  rw [slt_nat, decide_eq_false_iff_not]
  unfold fits limit at *; generalize pos s n = a at *; generalize pos s 0 = c at *; generalize s.r.x2.setWidth 32 = b at *
  constructor <;> intro <;> bv_omega
theorem Stop.fits (h : Stop s N) (f : fits s 0) : ∀ n, n ≤ N → fits s n
  | 0, _ => f
  | n + 1, le => (limits _ f).mp (h.moves (n := n) (by omega)).2.1
theorem below {n : Nat} (h : fits s n) : csub32 (pos s n + 0x40#32) (s.r.x2.setWidth 32) 13 = true ∧ csub32 (s.r.x2.setWidth 32) (pos s n) 11 = false := by
  unfold fits at h; generalize pos s n = a at *; generalize s.r.x2.setWidth 32 = b at *
  simp only [csub_13, csub_11, BitVec.sle_eq_not_slt, slt_nat, Bool.not_not]
  constructor <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not] <;> bv_omega

theorem old_ends (h : Stop s N) (f : LaneProof.fits s 0) (k : Nat) : ∀ n a b c d e g i, n + k = N →
    Ends call w s N Old.step { found s N with fa_ := (pos s N + 0x40#32).setWidth 64, fb_ := (s.r.x2.setWidth 32).setWidth 64 }
      (Old.L140 (turn s n a b c d e g i)) := by
  induction k with
  | zero =>
    intro n a b c d e g i eq; obtain rfl : n = N := by omega
    rw [old_140 s n _ _ _ _ _ _ _ (below (h.fits f n (Nat.le_refl _))).1]
    unfold Ends
    cases inside s.m (addr s n) 0 4
    · exact Runs.now rfl
    · exact ⟨0, by simp only [Comes, Step.eval, Bool.not_true, ite_false, Bool.false_eq_true]⟩
  | succ k ih =>
    intro n a b c d e g i eq
    obtain ⟨x, _, z⟩ := h.moves (n := n) (by omega)
    rw [old_140 s n _ _ _ _ _ _ _ (below (h.fits f n (by omega))).1, x]
    refine Ends.goto (X := Old.step) (l := .L1bc) ?_
    show Ends call w s N Old.step _ (Old.L1bc _)
    rw [old_1bc s n _ _ (below (h.fits f (n + 1) (by omega))).2 ?_]
    · exact Ends.goto (X := Old.step) (l := .L140) (ih (n + 1) _ _ _ _ _ _ _ (by omega))
    · have : (stop s).toNat ≤ (s.r.x13.setWidth 32 - s.r.x21.setWidth 32 - 1#32).toNat := by
        unfold stop; split
        · rename_i q; simp only [BitVec.ult, decide_eq_true_eq] at q; omega
        · exact Nat.le_refl _
      simp only [csub_1, bne_iff_ne]
      generalize s.r.x13.setWidth 32 = p at *; generalize s.r.x21.setWidth 32 = q at *
      intro eq; bv_omega

theorem new_140 (s : St R) (g : BitVec.sle ((s.r.x11.setWidth 32).signExtend 64 + 0x40#64) ((s.r.x2.setWidth 32).signExtend 64) = true) :
    New.L140 s = .goto .L140_1 (scan s 0 s.r.delta_ s.r.next_) := by
  unfold New.L140; dsimp only [scan]
  simp only [g, ite_true]
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rfl

-- L1bc reads neither flag operand and always goes on
theorem from_1bc (r : R) (c : Ctx) (m : Mem) (a b : U64) : ∃ l z, Old.L1bc ⟨c, m, r⟩ = .goto l z ∧ Old.L1bc ⟨c, m, { r with fa_ := a, fb_ := b }⟩ = .goto l z := by
  unfold Old.L1bc; dsimp only
  split
  · exact ⟨_, _, rfl, rfl⟩
  · split <;> exact ⟨_, _, rfl, rfl⟩

theorem other (s : St R) (g : BitVec.sle ((s.r.x11.setWidth 32).signExtend 64 + 0x40#64) ((s.r.x2.setWidth 32).signExtend 64) = false) :
    New.L140 s = Old.L140 s := by
  delta New.L140
  exact ite_eq_right (by rw [g]; decide)

theorem meets (l : L) (s : St R) (h : I l s.r) : Meet call Old.step New.step (fun l s => I l s.r) l s w := by
  have next {l z} (h : I l z.r) {w' l' s'} (e : (Old.step l z).eval call w = .inl (w', l', s')) : I l' s'.r := (keeps w l z h).next e
  have same (e : Old.step l s = New.step l s) : Meet call Old.step New.step (fun l s => I l s.r) l s w := .same e fun _ _ _ e => next h e
  cases l <;> first | exact absurd h.out (by decide) | exact same rfl | skip
  cases g : BitVec.sle ((s.r.x11.setWidth 32).signExtend 64 + 0x40#64) ((s.r.x2.setWidth 32).signExtend 64)
  · exact same (other s g).symm
  · obtain ⟨N, le, here, before⟩ := least (stops s) (stop s).toNat (.inr (.inr rfl))
    have st : Stop s N := ⟨le, here, before, h.x15 rfl, h.clean⟩
    have x := old_ends (call := call) (w := w) st (fits_0 g) N 0 s.r.x3 s.r.x8 s.r.x16 s.r.x17 s.r.x22 s.r.fa_ s.r.fb_ (by omega)
    have start : turn s 0 s.r.x3 s.r.x8 s.r.x16 s.r.x17 s.r.x22 s.r.fa_ s.r.fb_ = s := by
      have a := h.x11 rfl; have b := h.x21 rfl
      unfold small at a b
      simp only [turn, pos, last, a, BitVec.ofNat_eq_ofNat, BitVec.add_zero, b]
    rw [start] at x
    have y := group_ends (call := call) (w := w) st N 0 s.r.delta_ s.r.next_ (by omega)
    have y : Ends call w s N New.step (found s N) (New.L140 s) := new_140 s g ▸ Ends.goto (X := New.step) (l := .L140_1) y
    unfold Ends at x y
    split at x
    · rename_i i; rw [ite_eq_left i] at y
      obtain ⟨a, x⟩ := x; obtain ⟨b, y⟩ := y
      obtain ⟨l', z, p, q⟩ := from_1bc (found s N) s.c s.m ((pos s N + 0x40#32).setWidth 64) ((s.r.x2.setWidth 32).setWidth 64)
      have hi : I .L1bc (found s N) := ⟨rfl, h.clean, fun _ => small_mk _, fun _ => h.x15 rfl, fun _ => small_mk _⟩
      refine .again (w' := w) (l' := l') (s' := z) (x.goto (k := 0) (?_ : _ = _)) (y.goto (k := 0) (?_ : _ = _)) (next (l := .L1bc) (z := ⟨s.c, s.m, found s N⟩) hi (l' := l') (s' := z) (w' := w) ?_)
      · show (Old.L1bc _).eval call w = _; rw [q]; rfl
      · show (Old.L1bc _).eval call w = _; rw [p]; rfl
      · show (Old.L1bc _).eval call w = _; rw [p]; rfl
    · rename_i i; rw [ite_eq_right i] at y; exact .done x y

theorem entry (c : Ctx) (m : Mem) (w : σ) : Leads call (fun _ l s => I l s.r) (fun _ => True) (Old.entry c m) w := by
  leads
  all_goals exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/- TransportLine::tryToInsert with the scan does what it does without: for all registers, all memory and all that its callees do,
one ends exactly when the other does, in the same way (return, exception, trap), with the same Ctx, memory and calls. -/
theorem lane {σ : Type} (call : World σ) (w : σ) (c : Ctx) (m : Mem) (f : Final σ L R) :
    Runs call Old.step (Old.entry c m) w f ↔ Runs call New.step (New.entry c m) w f :=
  twins (fun l s => I l s.r) (fun _ l s h => meets l s h) (fun _ _ _ e => (entry c m w).next e) f
end LaneProof

theorem Proof.same : Spec.same := fun call w c m f => LaneProof.lane call w c m f

theorem Proof.verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Accessed.safe _, Accessed.holds, Proof.same⟩
