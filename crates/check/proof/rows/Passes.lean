prelude
import Simulation
import Starts
import Begin
import Pass1
import Pass2
import Pass3
import Pass4

namespace Proof
open Spec

section Loops
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.SccSharding Anneal.LoopInvV2

theorem allFrom_step {f : Nat → Bool} {k n : Nat} (h : k < n) : allFrom f k n = (f k && allFrom f (k + 1) n) := by
  unfold allFrom
  obtain ⟨m, e⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  have e' : n - (k + 1) = m := by omega
  rw [e, e', List.range_succ_eq_map, List.all_cons, List.all_map, Nat.add_zero]
  apply congrArg (f k && ·)
  apply congrArg (List.all (List.range m))
  funext j
  show f (k + (j + 1)) = f (k + 1 + j)
  rw [show k + (j + 1) = k + 1 + j by omega]

theorem allFrom_done {f : Nat → Bool} {k n : Nat} (h : ¬ k < n) : allFrom f k n = true := by
  unfold allFrom
  rw [show n - k = 0 by omega]; rfl

structure Table.Small (t : Table) : Prop where
  row : ∀ k, k < t.rows.length → Row.Small (Table.row t k)
  contract : ∀ k, k < t.contracts.length → Contract.Small (Table.contract t k)

-- The two slices in memory are the table.
structure Given (base : MemoryState) (t : Table) (p : PtrVal) (n : UInt64) (q : PtrVal) (m : UInt64) : Prop where
  rows : ∀ args k, Ev args base (.arg 0) (.slicePtr p n) → k < t.rows.length → Reads args base Captured.ty_0 0 k (rowVal (Table.row t k))
  contracts : ∀ args k, Ev args base (.arg 1) (.slicePtr q m) → k < t.contracts.length →
    Reads args base Captured.ty_1 1 k (contractVal (Table.contract t k))
  count : n.toNat = t.rows.length
  others : m.toNat = t.contracts.length
  first : (D.list true p n).Fits base
  second : (D.list false q m).Fits base
  small : Table.Small t

variable {pr : Program} {cm : CallerMemory} (hb : Trusted.MirSemantics.getElem? pr.bodies 0 = some Captured.body_0)
  (valid : validCallerMemory cm = true) {t : Table} {p : PtrVal} {n : UInt64} {q : PtrVal} {m : UInt64}
  (g : Given (entryMemoryWithCaller cm) t p n q m)

def Result (cm : CallerMemory) (t : Table) (o : TerminalOut) : Prop := o = .returned ⟨.bool (accept t), cm⟩

abbrev Holds' (pr : Program) (cm : CallerMemory) (t : Table) (env : List D) (o : Out) : Prop :=
  o.holds pr Captured.body_0 cm (Result cm t) used env

-- The machine at the head of a loop.
def here1 (past : Bool) (p : PtrVal) (n : UInt64) (q : PtrVal) (m : UInt64) (t : Table) (k : Nat) : Live D :=
  shown (env1 p n q m (Table.row t 0) (Table.contract t 0) k noContract noRow 0) (head1 past (.arg 4))
def here2 (past later : Bool) (p : PtrVal) (n : UInt64) (q : PtrVal) (m : UInt64) (t : Table) (k j : Nat) : Live D :=
  shown (env2 p n q m (Table.row t 0) (Table.contract t 0) k j noRow noRow noRow noContract noContract 0) (head2 past later (.arg 4) (.arg 5))

include hb valid in
theorem run_ok {env : List D} (fits : ∀ d ∈ env, d.Fits (entryMemoryWithCaller cm)) {ks : List K} (kinds : env.map D.kind = ks) {plan : List Nat} {b i : Nat}
    {l : Live SymValV2} {o : Out} (checked : (known ks l && agree (outcome ks plan b i l) o) = true) (h : Holds' pr cm t env o) :
    At pr Captured.body_0 cm (Result cm t) used (shown env l) b i := by
  subst kinds
  rw [Bool.and_eq_true] at checked
  have e := agree_ok checked.2
  unfold outcome at e
  split at e
  · rename_i bb hbb
    split at e
    · rename_i le
      exact block_ok (lt := types) (cut := cuts) (n := 8000) (plan := plan) fits hb valid rfl hbb checked.1 (Nat.le_of_ble_eq_true le) (by rw [e]; exact h)
    · subst e; exact h.elim
  · subst e; exact h.elim

-- One stretch ends where the next begins.
theorem stop_ok' {env env' : List D} {b i : Nat} {l l' : Live SymValV2} (e : shown env l = shown env' l')
    (h : At pr Captured.body_0 cm (Result cm t) used (shown env' l') b i) : Holds' pr cm t env (.stop b i l) := by
  show At _ _ _ _ _ (shown env l) b i
  rw [e]; exact h

theorem test_ok {env : List D} {e : SymValV2} {x : Bool} {a b : Out} (d : den env 64 e = some (.truth x)) (ha : x = false → Holds' pr cm t env a)
    (hb : x = true → Holds' pr cm t env b) : Holds' pr cm t env (.test e a b) := by
  intro y h; rw [d] at h; cases h; exact ⟨ha, hb⟩

theorem ret_ok {env : List D} {x : Bool} (h : x = accept t) : Holds' pr cm t env (.ret (.conc (.bool x))) := by
  intro y d; cases d; subst h; rfl

theorem tests_ok {env : List D} {o : Out} : ∀ {es : List SymValV2} {xs : List Bool}, es.map (den env 64) = xs.map (fun x => some (.truth x)) →
    (xs.all id = false → Holds' pr cm t env no) → (xs.all id = true → Holds' pr cm t env o) → Holds' pr cm t env (tests es o)
  | [], [], _, _, good => good rfl
  | [], _ :: _, d, _, _ => by cases d
  | _ :: _, [], d, _, _ => by cases d
  | _ :: _, x :: xs, d, bad, good => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at d
    refine test_ok d.1 (fun e => bad (by rw [List.all_cons, e]; rfl)) (fun e => tests_ok d.2 (fun h => bad ?_) (fun h => good ?_)) <;>
      rw [List.all_cons, e, h] <;> rfl

include g in
theorem take_row {env : List D} {i : SymValV2} {k v : Nat} {o : Out} (d : den env 63 i = some (.word .isize k)) (d' : den env 64 i = some (.word .isize k))
    (at0 : at? env 0 = some (.list true p n)) (here : at? env v = some (.row (Table.row t k))) (l : k < t.rows.length)
    (h : Holds' pr cm t env o) : Holds' pr cm t env (take true i v o) := by
  refine ⟨?_, k, _, d', here, g.rows _ k (ev_arg (by rw [← at_get, at_map, at0]; rfl)) l, h⟩
  show (match den env 63 i, den env 63 (size 0) with | some x, some y => binD .lt x y | _, _ => none) = _
  rw [d, show den env 63 (size 0) = some (.word .isize n.toNat) by show (match at? env 0 with | some (.list _ _ m) => _ | _ => _) = _; rw [at0]]
  show some (D.truth (Nat.blt k n.toNat)) = _
  rw [Nat.blt_eq.mpr (g.count ▸ l)]

include g in
theorem take_contract {env : List D} {i : SymValV2} {k v : Nat} {o : Out} (d : den env 63 i = some (.word .isize k)) (d' : den env 64 i = some (.word .isize k))
    (at1 : at? env 1 = some (.list false q m)) (here : at? env v = some (.contract (Table.contract t k))) (l : k < t.contracts.length)
    (h : Holds' pr cm t env o) : Holds' pr cm t env (take false i v o) := by
  refine ⟨?_, k, _, d', here, g.contracts _ k (ev_arg (by rw [← at_get, at_map, at1]; rfl)) l, h⟩
  show (match den env 63 i, den env 63 (size 1) with | some x, some y => binD .lt x y | _, _ => none) = _
  rw [d, show den env 63 (size 1) = some (.word .isize m.toNat) by show (match at? env 1 with | some (.list _ _ m) => _ | _ => _) = _; rw [at1]]
  show some (D.truth (Nat.blt k m.toNat)) = _
  rw [Nat.blt_eq.mpr (g.others ▸ l)]

theorem small_no : Row.Small noRow := by constructor <;> decide
theorem small_none : Contract.Small noContract := by
  constructor <;> first | decide | exact fun _ => (by decide : (0 : Nat) < 18446744073709551616)

include g in
theorem fits_row (k : Nat) : (D.row (Table.row t k)).Fits (entryMemoryWithCaller cm) := by
  by_cases l : k < t.rows.length
  · exact g.small.row k l
  · have : Table.row t k = noRow := by unfold Table.row; rw [List.getElem?_eq_none (Nat.le_of_not_lt l)]; rfl
    rw [this]; exact small_no

include g in
theorem fits_contract (k : Nat) : (D.contract (Table.contract t k)).Fits (entryMemoryWithCaller cm) := by
  by_cases l : k < t.contracts.length
  · exact g.small.contract k l
  · have : Table.contract t k = noContract := by unfold Table.contract; rw [List.getElem?_eq_none (Nat.le_of_not_lt l)]; rfl
    rw [this]; exact small_none

theorem below (n : UInt64) : n.toNat < limit := n.toBitVec.isLt

theorem all_fit {base : MemoryState} : ∀ {l : List D}, l.foldr (fun d q => d.Fits base ∧ q) True → ∀ d ∈ l, d.Fits base
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ m => all_fit h.2 _ m

-- The conditions on a row, by the stretches of the code that test them.
theorem stretches (r next other : Row) (own callee : Contract) : rowOk r next other own callee =
    ((asked 0 1 r next other own callee).all id && ((asked 1 8 r next other own callee).all id && ((asked 9 9 r next other own callee).all id &&
      ((asked 18 4 r next other own callee).all id && ((asked 22 3 r next other own callee).all id && ((asked 25 6 r next other own callee).all id &&
        (maskTests r next other own callee).all id)))))) := by
  unfold rowOk
  rw [show frameTests r next other own callee = asked 0 1 r next other own callee ++ (asked 1 8 r next other own callee ++ (asked 9 9 r next other own callee ++
    (asked 18 4 r next other own callee ++ (asked 22 3 r next other own callee ++ asked 25 6 r next other own callee)))) from rfl]
  simp only [List.all_append, Bool.and_assoc]

set_option maxRecDepth 100000 in
include hb valid g in
theorem rows_pass (later : Bool) {k j : Nat} (hk : k < limit) (hj : j < limit)
    (known : accept t = allFrom (Table.rowAccepted t) j t.rows.length)
    (again : j < t.rows.length → accept t = allFrom (Table.rowAccepted t) (j + 1) t.rows.length →
      At pr Captured.body_0 cm (Result cm t) used (here2 true true p n q m t k (j + 1)) 18 0) :
    At pr Captured.body_0 cm (Result cm t) used (here2 true later p n q m t k j) 18 0 := by
  let r := Table.row t j
  let next := Table.row t r.next
  let other := Table.row t r.other
  let own := Table.contract t r.owner
  let callee := Table.contract t r.callee
  let z := if j < t.rows.length then j + 1 else 0
  have hz : z < limit := by
    show (if _ then _ else _) < _
    split
    · rename_i l; exact Nat.lt_of_le_of_lt l (g.count ▸ below n)
    · decide
  have two : ∀ d ∈ env2 p n q m (Table.row t 0) (Table.contract t 0) k j r next other own callee z, d.Fits (entryMemoryWithCaller cm) :=
    all_fit ⟨g.first, g.second, fits_row g 0, fits_contract g 0, ⟨rfl, hk⟩, ⟨rfl, hj⟩, fits_row g _, fits_row g _, fits_row g _,
      fits_contract g _, fits_contract g _, ⟨rfl, hz⟩, trivial⟩
  have three : ∀ d ∈ env3 p n q m (Table.row t 0) (Table.contract t 0) k j r next other own callee z, d.Fits (entryMemoryWithCaller cm) :=
    all_fit ⟨g.first, g.second, fits_row g 0, fits_contract g 0, ⟨rfl, hk⟩, ⟨rfl, hj⟩, fits_row g _, fits_row g _, fits_row g _,
      fits_contract g _, fits_contract g _, ⟨rfl, hz⟩, ⟨rfl, word_lt _⟩, ⟨rfl, first_lt _⟩, ⟨rfl, second_lt _⟩, ⟨rfl, moved_lt r⟩, ⟨rfl, and_lt (word_lt _)⟩,
      ⟨rfl, puts_lt r⟩, ⟨rfl, held_lt r⟩, ⟨rfl, saved_lt r⟩, ⟨rfl, and_lt (nt_lt _)⟩, ⟨rfl, Nat.mod_lt _ (by decide)⟩, trivial, trivial, ⟨rfl, word_lt _⟩, trivial, trivial,
      trivial, ⟨rfl, or_lt (word_lt _) (nt_lt _)⟩, trivial, trivial, ⟨rfl, first_lt _⟩, ⟨rfl, second_lt _⟩, trivial⟩
  have run := run_ok (t := t) hb valid two rfl (pass2_ok later)
  have same : shown (env2 p n q m (Table.row t 0) (Table.contract t 0) k j r next other own callee z) (head2 true later (.arg 4) (.arg 5)) =
      here2 true later p n q m t k j := by
    cases later <;> rfl
  rw [same] at run
  refine run ?_
  refine test_ok (x := Nat.blt j n.toNat) rfl (fun h => ret_ok ?_) (fun h => ?_)
  · have : ¬ j < t.rows.length := fun l => by rw [Nat.blt_eq.mpr (g.count ▸ l)] at h; cases h
    rw [known, allFrom_done this]
  have l : j < t.rows.length := g.count ▸ Nat.blt_eq.mp h
  refine take_row g (k := j) rfl rfl rfl rfl l ?_
  refine test_ok (x := Nat.blt r.next n.toNat && Nat.blt r.other n.toNat && Nat.blt r.owner m.toNat && Nat.blt r.callee m.toNat) rfl
    (fun far => ret_ok ?_) (fun near => ?_)
  · have : Table.rowAccepted t j = false := by
      unfold Table.rowAccepted; dsimp only; rw [← g.count, ← g.others]; rw [show _ = false from far]; rfl
    rw [known, allFrom_step l, this]; rfl
  rw [g.count, g.others] at near
  have verdict : accept t = (rowOk r next other own callee && allFrom (Table.rowAccepted t) (j + 1) t.rows.length) := by
    rw [known, allFrom_step l]
    apply congrArg (· && _)
    unfold Table.rowAccepted; dsimp only; rw [ite_eq_left near]
  simp only [Bool.and_eq_true, Nat.blt_eq] at near
  have fails : rowOk r next other own callee = false → false = accept t := fun h => by rw [verdict, h]; rfl
  refine take_row g (k := r.next) rfl rfl rfl rfl near.1.1.1 <| take_row g (k := r.other) rfl rfl rfl rfl near.1.1.2 <|
    take_contract g (k := r.owner) rfl rfl rfl rfl near.1.2 ⟨?_, ?_⟩
  · show some (D.truth (Nat.blt r.callee m.toNat)) = _
    rw [Nat.blt_eq.mpr (g.others ▸ near.2)]
  refine stop_ok' rfl <| run_ok hb valid two rfl pass3_ok ⟨r.callee, .contract callee, rfl, rfl, g.contracts _ _ rfl near.2, ?_⟩
  refine tests_ok (frame0_means ..) (fun bad => ret_ok (fails (by rw [stretches, bad]; rfl))) fun a0 => ?_
  refine stop_ok' (link1 ..) <| run_ok hb valid three rfl pass4_ok <| tests_ok (frame1_means ..) (fun bad => ret_ok (fails (by rw [stretches, bad, Bool.false_and, Bool.and_false]))) fun a1 => ?_
  refine stop_ok' rfl <| run_ok hb valid three rfl pass5_ok <| tests_ok (frame2_means ..) (fun bad => ret_ok (fails (by simp only [stretches, bad, Bool.false_and, Bool.and_false]))) fun a2 => ?_
  refine stop_ok' (link2 ..) <| run_ok hb valid three rfl pass6_ok <| tests_ok (frame3_means ..) (fun bad => ret_ok (fails (by simp only [stretches, bad, Bool.false_and, Bool.and_false]))) fun a3 => ?_
  refine stop_ok' (link3 ..) <| run_ok hb valid three rfl pass7_ok <| tests_ok (frame4_means ..) (fun bad => ret_ok (fails (by simp only [stretches, bad, Bool.false_and, Bool.and_false]))) fun a4 => ?_
  refine stop_ok' rfl <| run_ok hb valid three rfl pass8_ok <| tests_ok (frame5_means ..) (fun bad => ret_ok (fails (by simp only [stretches, bad, Bool.false_and, Bool.and_false]))) fun a5 => ?_
  refine stop_ok' (link4 ..) <| run_ok hb valid two rfl pass9_ok <| tests_ok (masks_mean ..) (fun bad => ret_ok (fails (by simp only [stretches, bad, Bool.and_false]))) fun a6 => ?_
  have good : rowOk r next other own callee = true := by rw [stretches, a0, a1, a2, a3, a4, a5, a6]; rfl
  refine ⟨j, rfl, Nat.lt_of_le_of_lt l (g.count ▸ below n), ?_, ?_⟩
  · show some (D.word .isize z) = _; rw [show z = j + 1 from ite_eq_left l]
  · have on := again l (by rw [verdict, good]; rfl)
    have same : shown (env2 p n q m (Table.row t 0) (Table.contract t 0) k j r next other own callee (j + 1)) (head2 true true (.arg 4) (.arg 11)) =
        here2 true true p n q m t k (j + 1) := rfl
    rw [← same] at on
    show At _ _ _ _ _ (shown (env2 _ _ _ _ _ _ _ _ _ _ _ _ _ z) _) _ _
    rw [show z = j + 1 from ite_eq_left l]; exact on

include hb valid g in
theorem contracts_pass (past : Bool) {k : Nat} (hk : k < limit)
    (known : accept t = (allFrom (Table.contractAccepted t) k t.contracts.length && allFrom (Table.rowAccepted t) 1 t.rows.length))
    (first : past = false → k < t.contracts.length)
    (rows : accept t = allFrom (Table.rowAccepted t) 1 t.rows.length → At pr Captured.body_0 cm (Result cm t) used (here2 true false p n q m t k 1) 18 0)
    (again : k < t.contracts.length →
      accept t = (allFrom (Table.contractAccepted t) (k + 1) t.contracts.length && allFrom (Table.rowAccepted t) 1 t.rows.length) →
      At pr Captured.body_0 cm (Result cm t) used (here1 true p n q m t (k + 1)) 9 0) :
    At pr Captured.body_0 cm (Result cm t) used (here1 past p n q m t k) 9 0 := by
  let c := Table.contract t k
  let z := if k < t.contracts.length then k + 1 else 0
  have hz : z < limit := by
    show (if _ then _ else _) < _
    split
    · rename_i l; exact Nat.lt_of_le_of_lt l (g.others ▸ below m)
    · decide
  have run := run_ok (t := t) hb valid (env := env1 p n q m (Table.row t 0) (Table.contract t 0) k c (Table.row t c.entry) z)
    (all_fit ⟨g.first, g.second, fits_row g 0, fits_contract g 0, ⟨rfl, hk⟩, fits_contract g _, fits_row g _, ⟨rfl, hz⟩, trivial⟩) rfl (pass1_ok past)
  have same : shown (env1 p n q m (Table.row t 0) (Table.contract t 0) k c (Table.row t c.entry) z) (head1 past (.arg 4)) =
      here1 past p n q m t k := by cases past <;> rfl
  rw [same] at run
  refine run ?_
  refine test_ok (x := Nat.blt k m.toNat) rfl (fun h => ?_) (fun h => ?_)
  · have over : ¬ k < t.contracts.length := fun l => by rw [Nat.blt_eq.mpr (g.others ▸ l)] at h; cases h
    have next := rows (by rw [known, allFrom_done over]; rfl)
    cases past with
    | false => exact absurd (first rfl) over
    | true => exact next
  have l : k < t.contracts.length := g.others ▸ Nat.blt_eq.mp h
  refine take_contract g (k := k) rfl rfl rfl rfl l ?_
  refine test_ok (x := Nat.ble n.toNat c.entry) rfl (fun near => ?_) (fun far => ret_ok ?_)
  · have near : c.entry < t.rows.length := Nat.lt_of_not_le (fun l => by rw [g.count, Nat.ble_eq.mpr l] at near; cases near)
    have step : Table.contractAccepted t k = contractOk c k (Table.row t c.entry) := by
      unfold Table.contractAccepted; dsimp only; rw [ite_eq_left (Nat.blt_eq.mpr near)]
    refine take_row g (k := c.entry) rfl rfl rfl rfl near ?_
    refine test_ok (contract_means _ _ _ _ _ _ _ _ _ _) (fun bad => ret_ok ?_) (fun good => ?_)
    · rw [known, allFrom_step l, step, bad]; rfl
    · refine ⟨k, rfl, Nat.lt_of_le_of_lt l (g.others ▸ below m), ?_, ?_⟩
      · show some (D.word .isize z) = _; rw [show z = k + 1 from ite_eq_left l]
      · have next := again l (by rw [known, allFrom_step l, step, good]; rfl)
        have same : shown (env1 p n q m (Table.row t 0) (Table.contract t 0) k c (Table.row t c.entry) (k + 1)) (head1 true (.arg 7)) =
            here1 true p n q m t (k + 1) := rfl
        rw [← same] at next
        show At _ _ _ _ _ (shown (env1 _ _ _ _ _ _ _ _ _ z) _) _ _
        rw [show z = k + 1 from ite_eq_left l]; exact next
  · rw [g.count] at far
    have : Table.contractAccepted t k = false := by
      unfold Table.contractAccepted; dsimp only
      rw [ite_eq_right (fun h => Nat.not_lt_of_le (Nat.le_of_ble_eq_true far) (Nat.blt_eq.mp h))]
    rw [known, allFrom_step l, this]; rfl

include hb valid g in
theorem rows_run (d : Nat) : ∀ (later : Bool) (k j : Nat), t.rows.length - j ≤ d → k < limit → j < limit →
    accept t = allFrom (Table.rowAccepted t) j t.rows.length →
    At pr Captured.body_0 cm (Result cm t) used (here2 true later p n q m t k j) 18 0 := by
  induction d with
  | zero =>
    intro later k j fuel hk hj known
    exact rows_pass hb valid g later hk hj known (fun l => absurd l (by omega))
  | succ d ih =>
    intro later k j fuel hk hj known
    exact rows_pass hb valid g later hk hj known (fun l known => ih true k (j + 1) (by omega) hk
      (Nat.lt_of_le_of_lt l (g.count ▸ below n)) known)

include hb valid g in
theorem contracts_run (d : Nat) : ∀ (past : Bool) (k : Nat), t.contracts.length - k ≤ d → k < limit → (past = false → k < t.contracts.length) →
    accept t = (allFrom (Table.contractAccepted t) k t.contracts.length && allFrom (Table.rowAccepted t) 1 t.rows.length) →
    At pr Captured.body_0 cm (Result cm t) used (here1 past p n q m t k) 9 0 := by
  have rows := fun k (h : k < limit) => rows_run hb valid g t.rows.length false k 1 (Nat.sub_le _ _) h (by decide)
  induction d with
  | zero =>
    intro past k fuel hk first known
    exact contracts_pass hb valid g past hk known first (rows k hk) (fun l => absurd l (by omega))
  | succ d ih =>
    intro past k fuel hk first known
    exact contracts_pass hb valid g past hk known first (rows k hk) (fun l known => ih true (k + 1) (by omega)
      (Nat.lt_of_le_of_lt l (g.others ▸ below m)) (fun e => by cases e) known)

include hb valid g in
theorem start_run : At pr Captured.body_0 cm (Result cm t) used (shown (env0 p n q m (Table.row t 0) (Table.contract t 0)) entry) 2 0 := by
  have some_rows : 0 < t.rows.length → t.rows.isEmpty = false := fun h => by
    cases e : t.rows with
    | nil => rw [e] at h; cases h
    | cons _ _ => rfl
  refine run_ok hb valid (env := env0 p n q m (Table.row t 0) (Table.contract t 0))
    (all_fit ⟨g.first, g.second, fits_row g 0, fits_contract g 0, trivial⟩) rfl begins_ok ?_
  refine test_ok (x := n.toNat == 0 || Nat.blt m.toNat 2) rfl (fun h => ?_) (fun h => ret_ok ?_)
  · rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, g.count, g.others] at h
    have n0 := Nat.pos_of_ne_zero h.1
    have m1 : 1 < t.contracts.length := Nat.lt_of_not_le fun l => by rw [Nat.blt_eq.mpr (Nat.lt_succ_of_le l)] at h; cases h.2
    have m0 := Nat.lt_trans Nat.zero_lt_one m1
    refine take_row g (k := 0) rfl rfl rfl rfl n0 (take_contract g (k := 0) rfl rfl rfl rfl m0 ?_)
    refine test_ok (reserved_means _ _ _ _ _ _) (fun odd => ret_ok ?_) (fun fine => ?_)
    · unfold accept; rw [some_rows n0, Nat.blt_eq.mpr m1, odd]; rfl
    · refine contracts_run hb valid g t.contracts.length false 1 (Nat.sub_le _ _) (by decide) (fun _ => m1) ?_
      unfold accept; rw [some_rows n0, Nat.blt_eq.mpr m1, fine]; rfl
  · rw [Bool.or_eq_true, beq_iff_eq, g.count, g.others] at h
    unfold accept
    rcases h with h | h
    · rw [List.length_eq_zero_iff.mp h]; rfl
    · have few : Nat.blt 1 t.contracts.length = false := Bool.eq_false_iff.mpr fun l => by
        have := Nat.blt_eq.mp h; have := Nat.blt_eq.mp l; omega
      rw [few, Bool.and_false]; rfl
end Loops

section Entry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.MirWp.V2Memory.Internal

theorem word_typed {x : Nat} (h : x < 18446744073709551616) : checkValV2 (word x) (.int .i64 false) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_of_toNat_lt (show (BitVec.ofNat 128 x).toNat < 18446744073709551616 by
    rw [BitVec.toNat_ofNat]; omega)⟩

theorem mask_typed (x : Mask) : checkValV2 (mask x) (.int .i128 false) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, trunc_mask x⟩

theorem typed_cons {v : Val} {ty : MirTy} {vs : List Val} {ts : List MirTy} (h : checkValV2 v ty = true)
    (g : checkValV2List vs ts = true) : checkValV2List (v :: vs) (ty :: ts) = true := by
  show (checkValV2 v ty && checkValV2List vs ts) = true
  rw [h, g]; rfl

theorem row_typed {r : Row} (s : Row.Small r) : checkValV2 (rowVal r) Captured.ty_0 = true :=
  typed_cons (word_typed s.kind) <| typed_cons (word_typed s.next) <| typed_cons (word_typed s.other) <|
  typed_cons (word_typed s.callee) <| typed_cons (word_typed s.owner) <| typed_cons (word_typed s.address) <| typed_cons (mask_typed _) <|
  typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <|
  typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <|
  typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <|
  typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (word_typed s.base) <| typed_cons (word_typed s.made) <| typed_cons (word_typed s.low) <|
  typed_cons (word_typed s.high) <| typed_cons (word_typed s.moves) <| typed_cons (word_typed s.a) <| typed_cons (word_typed s.b) <|
  typed_cons (word_typed s.c) <| typed_cons (word_typed s.d) <| typed_cons (word_typed s.bank) <| rfl

theorem contract_typed {c : Contract} (s : Contract.Small c) : checkValV2 (contractVal c) Captured.ty_1 = true :=
  typed_cons (word_typed s.entry) <| typed_cons (word_typed s.kind) <| typed_cons (word_typed s.never) <|
  typed_cons (word_typed s.early) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <|
  typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (mask_typed _) <| typed_cons (word_typed s.undef) <| typed_cons (word_typed s.saves) <|
  typed_cons (word_typed s.part) <| typed_cons (word_typed s.lands) <| typed_cons (word_typed s.quiet) <| typed_cons (word_typed (s.home _)) <|
  typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <|
  typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <|
  typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <|
  typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <|
  typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <|
  typed_cons (word_typed (s.home _)) <| typed_cons (word_typed (s.home _)) <| rfl

theorem slice_only {ty : MirTy} {v : Val} {vs : List Val} {ts : List MirTy}
    (h : checkArgsMatchV2 (v :: vs) (.ref .shared (.slice ty) :: ts) = true) :
    (∃ p n, v = .slicePtr p n) ∧ checkValV2 v (.ref .shared (.slice ty)) = true ∧ checkArgsMatchV2 vs ts = true := by
  have h : (checkValV2 v (.ref .shared (.slice ty)) && checkArgsMatchV2 vs ts) = true := h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, h.1, h.2⟩
  have g := h.1
  clear h
  cases v <;> first
    | exact ⟨_, _, rfl⟩
    | exact absurd (show false = true from g) (by decide)
    | (rename_i a; cases a <;> exact absurd (show false = true from g) (by decide))
    | (rename_i a _; cases a <;> exact absurd (show false = true from g) (by decide))

theorem absent : ¬ false = true := by decide

theorem two_slices {ty0 ty1 : MirTy} : ∀ {args : List Val},
    checkArgsMatchV2 args [.ref .shared (.slice ty0), .ref .shared (.slice ty1)] = true →
    ∃ p n s m, args = [.slicePtr p n, .slicePtr s m] ∧ checkValV2 (.slicePtr p n) (.ref .shared (.slice ty0)) = true ∧
      checkValV2 (.slicePtr s m) (.ref .shared (.slice ty1)) = true
  | [], h => absurd (show false = true from h) absent
  | [_], h => absurd (show false = true from (slice_only h).2.2) absent
  | [_, _], h => by
    obtain ⟨⟨p, n, e⟩, a, h⟩ := slice_only h
    obtain ⟨⟨s, m, f⟩, b, _⟩ := slice_only h
    subst e; subst f
    exact ⟨p, n, s, m, rfl, a, b⟩
  | _ :: _ :: _ :: _, h => absurd (show false = true from (slice_only (slice_only h).2.2).2.2) absent

theorem ref_valid {m : MemoryState} {ty : MirTy} {p : PtrVal} {n : UInt64} {vs : List Val} {ts : List MirTy}
    (h : refsValidInMemList m (.ref .shared ty :: ts) (.slicePtr p n :: vs) = true) :
    refValidInMem m .shared ty (.slicePtr p n) = .ok () ∧ refsValidInMemList m ts vs = true := by
  unfold refsValidInMemList at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  have g := h.1
  unfold refsValidInMem at g
  split at g
  · assumption
  · cases g

-- Valid arguments of `check` are a table.
set_option maxRecDepth 100000 in
theorem given {q : Query} (h : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ t p n s m, Holds Captured.body_0 q t ∧ q.args = [.slicePtr p n, .slicePtr s m] ∧ Given (entryMemoryWithCaller q.callerMem) t p n s m := by
  obtain ⟨memory, match', refs, _⟩ := h
  have match' : checkArgsMatchV2 q.args [.ref .shared (.slice Captured.ty_0), .ref .shared (.slice Captured.ty_1)] = true := match'
  have refs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
    [.ref .shared (.slice Captured.ty_0), .ref .shared (.slice Captured.ty_1)] q.args = true := refs
  have small' : ∀ aid a, findAllocation aid (entryMemoryWithCaller q.callerMem).allocations = some a →
      a.bytes.length < 9223372036854775808 := fun _ _ f => found_small memory f
  generalize hb : entryMemoryWithCaller q.callerMem = base at *
  obtain ⟨args, cm⟩ := q
  dsimp only at *
  obtain ⟨p, n, s, m, rfl, type0, type1⟩ := two_slices match'
  obtain ⟨ref0, refs⟩ := ref_valid refs
  obtain ⟨ref1, _⟩ := ref_valid refs
  obtain ⟨rows, len0, all0⟩ := collect (P := fun k (r : Row) => (Row.Small r ∧ ∀ args, Ev args base (.arg 0) (.slicePtr p n) →
      Reads args base Captured.ty_0 0 k (rowVal r)) ∧ ∃ a, p.allocId = some a ∧
      loadIndirectV2 base Captured.ty_0 ⟨a, p.offsetBytes.toNat + k * 368⟩ = .ok (some (rowVal r))) (n := n.toNat) (by
    intro k l
    obtain ⟨a, v, id, fits, load, addr⟩ := slice_get (size := 368) (al := 4) small' rfl (by decide) rfl rfl rfl rfl ref0 l
    obtain ⟨bs, dec⟩ := loaded_value load
    obtain ⟨r, sm, rfl⟩ := row_value dec
    exact ⟨r, ⟨sm, fun _ arg => reads_of arg rfl rfl rfl id fits load addr (row_typed sm) rfl⟩, a, id, load⟩)
  obtain ⟨contracts, len1, all1⟩ := collect (P := fun k (c : Contract) => (Contract.Small c ∧ ∀ args, Ev args base (.arg 1) (.slicePtr s m) →
      Reads args base Captured.ty_1 1 k (contractVal c)) ∧ ∃ a, s.allocId = some a ∧
      loadIndirectV2 base Captured.ty_1 ⟨a, s.offsetBytes.toNat + k * 320⟩ = .ok (some (contractVal c))) (n := m.toNat) (by
    intro k l
    obtain ⟨a, v, id, fits, load, addr⟩ := slice_get (size := 320) (al := 4) small' rfl (by decide) rfl rfl rfl rfl ref1 l
    obtain ⟨bs, dec⟩ := loaded_value load
    obtain ⟨c, sm, rfl⟩ := contract_value dec
    exact ⟨c, ⟨sm, fun _ arg => reads_of arg rfl rfl rfl id fits load addr (contract_typed sm) rfl⟩, a, id, load⟩)
  -- the memory of a slice, as the specification asks for it
  have slice : ∀ {α : Type} {l : List α} {f : α → Val} {k : Nat} {v : Val}, (l.map f)[k]? = some v → ∃ x, l[k]? = some x ∧ v = f x := by
    intro α l f k v h
    rw [List.getElem?_map] at h
    cases e : l[k]? with
    | none => rw [e] at h; cases h
    | some x => rw [e] at h; cases h; exact ⟨x, rfl, rfl⟩
  refine ⟨⟨rows, contracts⟩, p, n, s, m, ⟨p, s, n, m, rfl, ⟨by rw [List.length_map]; exact len0.symm, fun k v h => ?_⟩,
    by rw [List.length_map]; exact len1.symm, fun k v h => ?_⟩, rfl, ?_⟩
  · obtain ⟨r, e, rfl⟩ := slice h
    rw [hb]; exact (all0 k r e).2
  · obtain ⟨r, e, rfl⟩ := slice h
    rw [hb]; exact (all1 k r e).2
  · exact {
      rows := fun args k arg l => (all0 k _ (row_some (t := ⟨rows, contracts⟩) l)).1.2 args arg
      contracts := fun args k arg l => (all1 k _ (contract_some (t := ⟨rows, contracts⟩) l)).1.2 args arg
      count := len0.symm
      others := len1.symm
      first := ⟨ref0, type0⟩
      second := ⟨ref1, type1⟩
      small := ⟨fun k l => (all0 k _ (row_some (t := ⟨rows, contracts⟩) l)).1.1,
        fun k l => (all1 k _ (contract_some (t := ⟨rows, contracts⟩) l)).1.1⟩ }

theorem ptr_load {m : MemoryState} {ty : MirTy} {size al : Nat} {p : PtrVal} (lay : layoutOfTyV2 ty = some ⟨size, al⟩)
    (pos : Nat.beq size 0 = false) (more : Nat.blt 0 size = true) (known : (!isSupportedV2PointeeTy ty && !isOwnedDataTyV2 ty) = false)
    (cell : tyContainsUnsafeCellOrAtomic ty = false) (plain : isRefTy ty = false) (sized : isUnsizedTy ty = false)
    (h : refPtrBody m .shared ty p = .ok ()) :
    ∃ v bs, readMemPtrV2 m ty p = .ok v ∧ decodeValV2 profileV2TargetEndian ty bs = .ok (some v) := by
  unfold refPtrBody at h
  rw [known, lay] at h
  dsimp only at h
  cases id : p.allocId with
  | none => rw [id] at h; dsimp only at h; rw [more, Bool.or_true] at h; cases h
  | some aid =>
    rw [id] at h
    dsimp only at h
    cases found : findAllocation aid m.allocations with
    | none => rw [found] at h; cases h
    | some a =>
      rw [found] at h
      dsimp only at h
      cases ok : (!a.live || !isInBounds a p.offsetBytes.toNat size || !isAligned a p.offsetBytes.toNat al) with
      | true => rw [ok] at h; cases h
      | false =>
        rw [ok, cell] at h
        have h : (match decodeValV2 profileV2TargetEndian ty ((a.bytes.drop p.offsetBytes.toNat).take size) with
          | .ok (some decVal) => recOwnedValidFromV2 m (Mutability.beq .shared .mut) [aid] ty decVal
          | .ok none => .error .undefined
          | .error k => .error k) = .ok () := h
        split at h
        · rename_i v dec
          have load : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ = .ok (some v) := by
            unfold loadIndirectV2 readBytes
            rw [lay]
            dsimp only
            rw [found]
            dsimp only
            rw [pos, ok]
            exact dec
          refine ⟨v, _, ?_, dec⟩
          unfold readMemPtrV2
          rw [sized, lay]
          dsimp only
          rw [id]
          dsimp only
          rw [load, plain]
          rfl
        · cases h
        · cases h
end Entry

section Whole
open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2 Anneal.MirWp Anneal.MirWp.V2Memory.Internal Anneal.SccSharding Anneal.LoopInvV2

-- The compiled `check` returns `accept` of the table it is given.
set_option maxRecDepth 100000 in
theorem check_runs {q : Query} (h : ValidEntryArgsV2 Captured.body_0 q) : ∃ t, Holds Captured.body_0 q t ∧
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    BehaviorV2 (entryProgForBody Captured.program 0) q (.returned ⟨.bool (accept t), q.callerMem⟩) := by
  obtain ⟨t, p, n, s, m, holds, args, g⟩ := given h
  refine ⟨t, holds, ?_⟩
  have ok := begun_ok
  generalize tree : symExecTreeV2 Captured.body_0 ⟨[2], [], []⟩ 40 (initSymFrameV2 0 Captured.body_0) [] = r at ok
  unfold begun at ok
  split at ok
  case h_2 => cases ok
  rename_i l os
  rw [Bool.and_eq_true] at ok
  obtain ⟨clean, ok⟩ := ok
  split at ok
  case h_2 => cases ok
  rename_i live e
  rw [Bool.and_eq_true] at ok
  have same := eqL_ok ok.2
  subst same
  let env : List D := [.list true p n, .list false s m]
  have fits : ∀ d ∈ env, d.Fits (entryMemoryWithCaller q.callerMem) := all_fit ⟨g.first, g.second, trivial⟩
  have vals : q.args = env.map D.val := args
  have conc : concretizeLocalsV2From q.args (entryMemoryWithCaller q.callerMem) l =
      some (cellsOf used (shown env entry) 0 Captured.body_0.locals) := by
    unfold concretizeLocalsV2From
    rw [binTreeToListMapOpt_eq_listMapOpt]
    change listMapOpt _ (BinChunkTree.toList l) = _
    rw [← (strip_ok used e).1, vals]
    exact cells_ok used fits _ _ 0 ok.1
  have run := start_run (pr := entryProgForBody Captured.program 0) rfl h.1 g
  have res := symExecV2_exact_of_tree (p := Captured.program) (defId := 0) (body := Captured.body_0) (q := q) (cuts := ⟨[2], [], []⟩) (fuel := 40)
    (out := .returned ⟨.bool (accept t), q.callerMem⟩)
    (onCutBlock := fun _ fr m => RunsV2 (entryProgForBody Captured.program 0) (fun o => o = .returned ⟨.bool (accept t), q.callerMem⟩)
      (stateV2 fr q.callerMem m)) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl admitted h rfl
    (fun k l => by
      rw [args]
      match k with
      | 0 => exact ⟨_, rfl⟩
      | 1 => exact ⟨_, rfl⟩
      | k + 2 => exact absurd l (by show ¬ k + 2 < 2; omega))
    tree (fun _ _ _ x => x) (fun _ _ _ _ _ _ x => x.elim)
    ⟨by rw [vals]; exact all_hold _ (fun o m => clear_ok fits (all_mem clean o m)), entryMemoryWithCaller q.callerMem, frameV2 0 2 0 _, rfl,
      by unfold SymFrameV2.concretizeFrom; rw [conc]; rfl, run⟩
  exact ⟨res.1, res.2.1⟩
end Whole

end Proof
