prelude
import Scan
import Linked

open Rt
noncomputable section
namespace Route

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

variable {σ : Type} {call : World σ}

def Gates (call : World σ) : Prop :=
  ∀ w c m, Runs call Gate.Old.step (Gate.Old.entry c m) w (call w (.guest 0x29499b0) c m).final

def returnsTo (x : U64) : Final σ Gate.L Gate.R → Prop
  | .ret _ d _ _ => d.sp = x
  | _ => True

theorem gate_stack (w : σ) (c : Ctx) (m : Mem) (f : Final σ Gate.L Gate.R)
    (runGate : Runs call Gate.Old.step (Gate.Old.entry c m) w f) : returnsTo c.sp f := by
  let I := fun (_ : σ) (_ : Gate.L) (s : St Gate.R) => s.r.sp + 96#64 = c.sp
  apply runGate.inv (I := I)
  · intro w l s h
    cases l <;> as_aux_lemma =>
      repeat' first
        | refine leads_ite (fun _ => ?_) (fun _ => ?_)
        | refine leads_any (fun _ _ _ _ => ?_) (fun _ _ _ => ?_) True.intro
        | exact leads_goto h
        | exact leads_ret h
        | exact True.intro
  · have sp : c.sp + 0xffffffffffffffa0#64 + 96#64 = c.sp := by bv_omega
    leads
    all_goals first | exact sp | exact True.intro

private theorem sameAnswer {a b : Answer σ}
    (h : (a.final : Final σ Gate.L Gate.R) = b.final) : a = b := by
  cases a <;> cases b <;> simp_all [Answer.final]

def Again : L → St R → Prop
  | .L60, s => Ready s ∧ base s = s
  | .Lb0, _ | .Ldc, _ | .Le4, _ => True
  | _, _ => False

abbrev Next (call : World σ) := Leads call (fun _ => Again) (fun _ => True)

theorem afterGate (g : Gates call) (w : σ) (c : Ctx) (m : Mem)
    (k : Ctx → Mem → V128 → Step L R)
    (normal : ∀ w' d n v, d.sp = c.sp → Next call (k d n v) w') :
    Next call (.call (.guest 0x29499b0) c m (fun d n => .throw d n) k) w := by
  have stack := gate_stack w c m _ (g w c m)
  unfold Next Leads
  rw [Step.eval]
  cases e : call w (.guest 0x29499b0) c m with
  | ret w' d n v => rw [e] at stack; exact normal w' d n v stack
  | throw => exact True.intro
  | trap => exact True.intro

theorem index_bound (x y : U64) (lt : csub64 x (((y.setWidth 32).setWidth 64) <<< 0) 3 = true) :
    x.toNat < 2^32 := by
  simp only [csub64, csub_3, BitVec.ule, Bool.not_eq_true', decide_eq_false_iff_not,
    BitVec.shiftLeft_zero, BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide)] at lt
  have := (y.setWidth 32).isLt
  omega

theorem reenters (g : Gates call) (s : St R) (pre : Ready s) (w : σ) :
    Next call (Old.L60 (base s)) w := by
  unfold Old.L60
  dsimp only [base, R.out]
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine afterGate g _ _ _ _ fun _ d m _ sp => ?_
  refine leads_ite (fun _ => True.intro) fun _ => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun last => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun less => ?_) (fun _ => True.intro)
  exact leads_goto ⟨⟨pre.sp.trans sp.symm, index_bound _ _ less, by simpa using last, rfl⟩, rfl⟩

def Together (call : World σ) (w : σ) (a b : Step L R) : Prop :=
  (∃ f, Runs call Old.step a w f ∧ Runs call New.step b w f) ∨
  ∃ i j w' l s, Comes call Old.step i a w w' l s ∧ Comes call New.step j b w w' l s ∧ Again l s

theorem matching (g : Gates call) (w : σ) {a b : Step L R} (rel : Align a b)
    (ok : Next call a w) : Together call w a b := by
  induction rel with
  | trap => exact .inl ⟨.trap, Runs.now rfl, Runs.now rfl⟩
  | @gate c m n p k same =>
    have right := g w c n
    rw [same_gate.1, ← same] at right
    have eq := sameAnswer (Runs.unique (g w c m) right)
    have e : (Step.call (.guest 0x29499b0) c m p k).eval call w =
        (Step.call (.guest 0x29499b0) c n p k).eval call w := by simp only [Step.eval, eq]
    cases t : (Step.call (.guest 0x29499b0) c m p k).eval call w with
    | inr f => exact .inl ⟨f, Runs.now t, Runs.now (e.symm.trans t)⟩
    | inl z =>
      obtain ⟨w', l, s⟩ := z
      exact .inr ⟨0,0,w',l,s,t,e.symm.trans t,ok.next t⟩
  | @scan l s a _ ih =>
    rcases ih ok with ⟨f,x,y⟩ | ⟨i,j,w',l',s',x,y,good⟩
    · exact .inl ⟨f,x,y.goto⟩
    · exact .inr ⟨i,j+1,w',l',s',x,⟨w,l,s,rfl,y⟩,good⟩
  | @skip c m p k s b zero go _ ih =>
    have ans : call w (.guest 0x29499b0) c m = .ret w {c with x0 := 0, x8 := 0} (save c m) 0 :=
      sameAnswer (Runs.unique (g w c m) ⟨3,zero.2 call w⟩)
    have jump : (Step.call (.guest 0x29499b0) c m p k).eval call w = .inl (w, L.L60, s) := by
      simp only [Step.eval, ans, go]
    have next := ok.next jump
    have holds := reenters g s next.1 w
    rw [next.2] at holds
    rcases ih holds with ⟨f,x,y⟩ | ⟨i,j,w',l',s',x,y,good⟩
    · exact .inl ⟨f,Runs.eval jump x,y⟩
    · exact .inr ⟨i+1,j,w',l',s',⟨w,.L60,s,jump,x⟩,y,good⟩

theorem start (call : World σ) (w : σ) (c : Ctx) (m : Mem) :
    Next call (Old.entry c m) w := by
  unfold Old.entry
  dsimp only
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun _ => leads_goto True.intro) fun _ => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun valid => ?_
  refine leads_ite (fun _ => leads_trap trivial) fun _ => ?_
  refine leads_ite (fun _ => leads_goto True.intro) fun _ => ?_
  refine leads_ite (fun _ => leads_goto True.intro) fun _ => ?_
  refine leads_goto ⟨⟨rfl, ?_, ?_, rfl⟩, rfl⟩
  · rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact BitVec.isLt _
  · simpa using valid

theorem region (g : Gates call) : Twins call Old.step New.step Old.entry New.entry := by
  intro w c m f
  rw [show New.entry c m = Old.entry c m by rfl]
  apply twins Again
  · intro w' l z live
    cases l
    case L60 =>
      obtain ⟨ready,clean⟩ := live
      have eq := matching g w' (handoff z ready) (reenters g z ready w')
      rw [clean] at eq
      rcases eq with ⟨f',x,y⟩ | ⟨i,j,v,l,t,x,y,good⟩
      · exact .done x y
      · exact .again x y good
    all_goals as_aux_lemma => first
      | exact False.elim live
      | refine .same rfl ?_
        apply Leads.next (Q := fun _ => True) (I := fun _ => Again)
        leads <;> trivial
  · exact fun _ _ _ e => (start call w c m).next e


def listWords : Gate.L → St Gate.R → Prop
  | .La0, _ | .La4, _ => True
  | _, s => s.r.x22.toNat % 8 = 0

def work (l : Gate.L) (s : St Gate.R) : Nat :=
  let remaining := (s.r.x22 - 8#64).toNat
  match l with
  | .La4 => 0
  | .La0 => 1
  | .Lc4 => remaining + 4
  | .L168 | .L140 => remaining + 3
  | .L188 | .Lec => remaining + 2
  | .L134 | .L17c | .L4c => remaining + 1

theorem fewer (a : U64) (ok : a.toNat % 8 = 0) (ne : a ≠ 8#64) :
    let b := (add64 a 0xfffffffffffffff7#64 1#32).1
    b.toNat % 8 = 0 ∧ (b - 8#64).toNat + 3 < (a - 8#64).toNat := by
  have sub : (add64 a 0xfffffffffffffff7#64 1#32).1 = a - 8#64 := by
    change a + 0xfffffffffffffff7#64 + 1#64 = a - 8#64
    bv_omega
  have n : a.toNat ≠ 8 := fun eq => ne (BitVec.eq_of_toNat_eq eq)
  simp only [sub, BitVec.toNat_sub, show (8#64).toNat = 8 from rfl]
  omega

private theorem drops {a b : Nat} (h : a+3 < b) (k : Nat) (small : k ≤ 3) :
    a+k < b+1 := by omega

theorem decreases (call : World σ) (w : σ) (l : Gate.L) (s : St Gate.R)
    (valid : listWords l s) :
    Leads call (fun _ j t => listWords j t ∧ work j t < work l s) (fun _ => True)
      (Gate.Old.step l s) w := by
  cases l
  case L134 | L17c | L4c =>
    leads
    all_goals dsimp only [listWords, work] at valid ⊢
    all_goals try (refine ⟨?_, Nat.zero_lt_succ _⟩; trivial)
    all_goals
      rename_i cmp
      have ne : s.r.x22 ≠ 8#64 := by
        simpa only [csub64, csub_0, csub_1, bne_iff_ne, beq_iff_eq] using cmp
      obtain ⟨keep, lt⟩ := fewer s.r.x22 valid ne
      exact ⟨keep, drops lt _ (by decide)⟩
  all_goals leads
  all_goals dsimp only [listWords, work] at valid ⊢
  all_goals refine ⟨by first | assumption | trivial, ?_⟩
  all_goals first | exact Nat.lt_succ_self _ | exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)

theorem gate_finite (call : World σ) (w : σ) (c : Ctx) (m : Mem) :
    ∃ f, Runs call Gate.Old.step (Gate.Old.entry c m) w f := by
  have go : ∀ n (v : σ) (l : Gate.L) (s : St Gate.R), listWords l s → work l s = n →
      ∃ f, Runs call Gate.Old.step (Gate.Old.step l s) v f := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v l s ok eq
      cases e : (Gate.Old.step l s).eval call v with
      | inr f => exact ⟨f,Runs.now e⟩
      | inl z =>
        obtain ⟨u,j,t⟩ := z
        obtain ⟨valid,lt⟩ := (decreases call v l s ok).next e
        obtain ⟨f,run⟩ := ih (work j t) (by omega) u j t valid rfl
        exact ⟨f,Runs.eval e run⟩
  have entry : Leads call (fun _ => listWords) (fun _ => True) (Gate.Old.entry c m) w := by
    have aligned (x : U64) : (x <<< 3).toNat % 8 = 0 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    leads
    all_goals first | exact True.intro | exact aligned _
  cases e : (Gate.Old.entry c m).eval call w with
  | inr f => exact ⟨f,Runs.now e⟩
  | inl z =>
    obtain ⟨v,l,s⟩ := z
    obtain ⟨f,run⟩ := go _ v l s (entry.next e) rfl
    exact ⟨f,Runs.eval e run⟩

theorem requests (gate : Is call 0x29499b0 Gate.Old.step Gate.Old.entry) :
    Twins call Old.step New.step Old.entry New.entry := by
  apply region
  intro v c m
  obtain ⟨z,run⟩ := gate_finite call v c m
  have eq : (call v (.guest 0x29499b0) c m).final = z :=
    Sum.inr.inj (show (Sum.inr (call v (.guest 0x29499b0) c m).final :
      σ × Gate.L × St Gate.R ⊕ Final σ Gate.L Gate.R) = .inr z from gate v c m z run)
  rwa [eq]


theorem realized : ∃ call : World Unit, Is call 0x29499b0 Gate.Old.step Gate.Old.entry :=
  Rt.met (fun _ l _ => by cases l <;> (as_aux_lemma => stays)) (fun _ _ _ => by stays)

end Route
