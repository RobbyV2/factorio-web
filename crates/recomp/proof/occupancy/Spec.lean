prelude
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

def keep (present selected : Bool) := present && !selected
def issue (present selected : Bool) := present && selected
def gate (charge available : Nat) := decide (charge ≤ available)

-- A key identifies a single allocation lifetime by pool, block and lane.
-- The allocator may reuse the same address after that lifetime ends.
abbrev Key := Nat × Nat × Nat
abbrev Width := Nat → Nat
def address (w : Width) (p rank : Nat) : Key := (p, rank/w p, rank%w p)

noncomputable def count (q : Key) (log : List Key) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun k _ n => if k=q then n+1 else n) log

-- The allocator may leave any subset of lanes empty, including attempted
-- ranks, a partial final block and the suffix after an allocation failure.
def insert (p b : Nat) (log : List Key) (n : Nat) (filled : Nat → Bool) :=
  Nat.rec (motive := fun _ => List Key) log
    (fun i xs => if filled i then (p,b,i) :: xs else xs) n

structure Ledger where
  opened : Nat → Nat → Bool
  reserved : Key → Bool
  allocated : List Key
  given : List Key

def blank : Ledger := ⟨fun _ _ => false, fun _ => false, [], []⟩

def populate (s : Ledger) (p b n : Nat) (filled : Nat → Bool) : Ledger :=
  if s.opened p b then s else
    { s with
      opened := fun i j => if i = p ∧ j = b then true else s.opened i j
      reserved := fun q =>
        if q.1 = p ∧ q.2.1 = b ∧ q.2.2 < n ∧ filled q.2.2 then true else s.reserved q
      allocated := insert p b s.allocated n filled }

def offer (s : Ledger) (k : Key) (eligible : Bool) :=
  if issue (s.reserved k) eligible then some k else none

def obtainSlot (s : Ledger) (k : Key) (eligible : Bool) : Ledger :=
  { s with
    reserved := fun q => keep (s.reserved q) (eligible && decide (q = k))
    given := if issue (s.reserved k) eligible then k :: s.given else s.given }

inductive Action where
  | skip
  | allocate (pool block : Nat) (filled : Nat → Bool)
  | request (pool rank : Nat) (eligible : Bool)

def applyAction (w : Width) (s : Ledger) (a : Action) : Ledger :=
  match a with
  | .skip => s
  | .allocate p b filled => populate s p b (w p) filled
  | .request p rank ok => obtainSlot s (address w p rank) ok

def history (w : Width) (actions : Nat → Action) (n : Nat) : Ledger :=
  Nat.rec (motive := fun _ => Ledger) blank (fun i s => applyAction w s (actions i)) n

-- Traversal includes null slots. free is only called for nonnull slots.
noncomputable def cleanup (s : Ledger) (traversal : List Key) :=
  List.rec (motive := fun _ => List Key) [] (fun k _ xs => if s.reserved k then k :: xs else xs) traversal

def weight (b : Bool) : Nat := if b then 1 else 0

-- Each lifetime is owned by the pool or by exactly one caller.
def conservation (s : Ledger) : Prop := ∀ q,
  count q s.allocated ≤ 1 ∧
  count q s.given + weight (s.reserved q) = count q s.allocated ∧
  (count q s.allocated = 1 → s.opened q.1 q.2.1 = true)

def released (s : Ledger) (xs : List Key) := ∀ q,
  count q (cleanup s xs) = weight (s.reserved q) ∧
  count q s.given + count q (cleanup s xs) = count q s.allocated

def ownership : Prop :=
  (∀ w : Width, (∀ p, 0 < w p) → ∀ p r p' r',
    address w p r = address w p' r' → p = p' ∧ r = r') ∧
  ∀ (w : Width) (actions : Nat → Action) (n : Nat),
    let s := history w actions n
    conservation s ∧ released s s.allocated ∧
    (∀ xs, (∀ q, count q s.allocated = 1 → count q xs = 1) → released s xs) ∧
    ∀ k ok, offer s k ok = some k →
      let t := obtainSlot s k ok
      count k s.allocated = 1 ∧ s.reserved k = true ∧ count k s.given = 0 ∧
      t.reserved k = false ∧ count k t.given = 1 ∧
      (∀ again, offer t k again = none) ∧
      (∀ xs, count k (cleanup t xs) = 0)

def permanent : Prop :=
  ∀ (w : Width) (actions : Nat → Action) (n extra : Nat) (k : Key),
    count k (history w actions n).given = 1 →
    let later := history w actions (n + extra)
    count k later.given = 1 ∧ later.reserved k = false ∧
      (∀ ok, offer later k ok = none) ∧
      ∀ xs, count k (cleanup later xs) = 0

def slotSafety : Prop :=
  ownership ∧ permanent ∧
  ∀ (w : Width) (p rank total : Nat), 0 < w p → rank < total →
    (address w p rank).2.2 < w p ∧
    (address w p rank).2.1 < (total + w p - 1) / w p ∧
    w p * (address w p rank).2.1 + (address w p rank).2.2 = rank

noncomputable def word (x : BitVec 64) : Val := .scalar ⟨.i64, false, bvZeroExtend 128 x⟩

-- Meter one stream of usable charges. The same theorem applies to metadata
-- and payload, with independent limits. No minimum charge is required.
abbrev Cost := Key → Nat
noncomputable def total (cost : Cost) (xs : List Key) :=
  List.rec (motive := fun _ => Nat) 0 (fun k _ n => cost k + n) xs
noncomputable def removeOne (k : Key) (xs : List Key) :=
  List.rec (motive := fun _ => List Key) [] (fun q rest removed =>
    if q=k then rest else q::removed) xs

-- The runtime holds available bytes. The ledger also tracks the current
-- and peak charges so that neither arithmetic direction can wrap.
structure Meter where
  available : Nat
  pending : List Key
  used : Nat
  peak : Nat
  tried : Nat → Bool

def empty (cap : Nat) : Meter := ⟨cap,[],0,0,fun _ => false⟩
def within (cost : Cost) (cap : Nat) (s : Meter) :=
  s.used = total cost s.pending ∧ s.used ≤ s.peak ∧ s.peak ≤ cap ∧ s.available + s.used = cap

inductive Change where
  | skip
  | reserve (k : Key)
  | request (rank : Nat) (k : Key) (valid : Bool)
  | release (k : Key)

-- Each successful malloc is checked by usable bytes before insertion.
-- A rejected candidate is immediately freed and never enters pending.
def reserve (cost : Cost) (s : Meter) (k : Key) :=
  if gate (cost k) s.available then
    let next := s.used + cost k
    {s with available := s.available - cost k, pending := k::s.pending, used := next,
            peak := if next > s.peak then next else s.peak}
  else s

noncomputable def remove (cost : Cost) (s : Meter) (k : Key) (allowed : Bool) :=
  if issue (decide (count k s.pending ≠ 0)) allowed then
    {s with available := s.available + cost k, pending := removeOne k s.pending,
            used := s.used - cost k}
  else s

noncomputable def change (cost : Cost)
    (s : Meter) (op : Change) :=
  match op with
  | .skip => s
  | .reserve k => reserve cost s k
  | .release k => remove cost s k true
  | .request rank k valid =>
    let t := remove cost s k (keep valid (s.tried rank))
    {t with tried := fun i => if i=rank then valid || s.tried i else s.tried i}

noncomputable def meter (cost : Cost) (cap : Nat)
    (ops : Nat → Change) (n : Nat) :=
  Nat.rec (motive := fun _ => Meter) (empty cap)
    (fun i s => change cost s (ops i)) n

-- The final traversal may visit remaining reservations in any order.
noncomputable def drain (cost : Cost) (xs : List Key) :=
  List.rec (motive := fun _ => Nat → Nat) (fun n => n)
    (fun k _ go n => go (n-cost k)) xs

-- A valid attempt consumes the rank even on an allocation failure.
def bounded : Prop :=
  ∀ (cost : Cost) cap (ops : Nat → Change) n,
    let s := meter cost cap ops n
    within cost cap s ∧
    (∀ xs, total cost xs = total cost s.pending → drain cost xs s.used = 0) ∧
    (∀ k, count k s.pending ≠ 0 → cost k ≤ s.used ∧ s.available + cost k ≤ cap) ∧
    (∀ k, gate (cost k) s.available = true → s.used + cost k ≤ cap) ∧
    ∀ rank k, ops n = .request rank k true → ∀ extra,
      let later := meter cost cap ops (n+1+extra)
      later.tried rank = true ∧
      ∀ k' ok, (change cost later (.request rank k' ok)).pending = later.pending ∧
        (change cost later (.request rank k' ok)).available = later.available

-- A single bit per rank covers every size in that window.
abbrev Marks := Nat → Nat
def wasTried (w : Nat) (m : Marks) (r : Nat) := (m (r/w)).testBit (r%w)
def mark (w : Nat) (m : Marks) (r row : Nat) :=
  if row = r/w then Nat.lor (m row) (2^(r%w)) else m row

def bitGate : Prop :=
  ∀ w, 0 < w → ∀ (m : Marks), (∀ row, m row < 2^w) → ∀ rank,
    (∀ row, mark w m rank row < 2^w) ∧
    (Nat.land (m (rank/w)) (2^(rank%w)) = 0 ↔ wasTried w m rank = false) ∧
    ∀ q, wasTried w (mark w m rank) q = (if q=rank then true else wasTried w m q)

-- Generated C++ uses the same Rust expressions for a 32-bit window.
noncomputable def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      slotSafety ∧ bounded ∧ bitGate ∧
      (∀ mask slot, mask < 2^32 → slot < 32 →
        Behavior (entryProgForBody program 0) { args := [u32Val mask,u32Val slot] }
          (.returned ⟨.bool (mask.testBit slot), ⟨[]⟩⟩) ∧
        Behavior (entryProgForBody program 1) { args := [u32Val mask,u32Val slot] }
          (.returned ⟨u32Val (Nat.lor mask (2^slot)), ⟨[]⟩⟩)) ∧
      ∀ charge available : BitVec 64,
        Behavior (entryProgForBody program 2) { args := [word charge,word available] }
          (.returned ⟨.bool (gate charge.toNat available.toNat), ⟨[]⟩⟩) }

end Spec
