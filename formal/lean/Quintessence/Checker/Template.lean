import Quintessence.C6.Core6
import Quintessence.C5.ObsGen
import Quintessence.Bench.EvalIxEq6

/-!
# A0–A6 checker (1/4): template record, bounded explorer, soundness, invariant route

Status: **Machine-checked** (definitions and theorems below; no `sorry`, no `native_decide`, no
added axiom). Plan: `Bench/BENCH.md` §3, items 1, 3, 4.

* `TSys` — a specification S given as a Lean transition system: states, operations (with their
  arguments), observers, a finite list of outcomes per (state, operation) (`SRes.ok s' ret` or
  `SRes.fail ℓ`; more than one outcome = nondeterminism), total observers, entities.
* `Template6 S` — a C-6 template for S: the installed Core6 state `σ₀`, the principal, `V_K`,
  `τ(o)` (program Ident), `in_o` (argument list), `W_K`, the allocator choice `zf`, the observer
  queries `Q_q` with `in_q` and `dec_q`, `dec_o`, the label map `λ_o`, the abstraction `α`
  (partial: `none` = undefined), and the finite argument domains `dom`, `obsDom` that the checker
  enumerates (functions of the abstract state).
* `inv L K σ o` — the Core6 invocation `C5.invoke L σ p τ(o) in_o W_K(σ,o) zf(σ,o)`.
* `ClausesAt L K σ` — the restricted A1(ii)/A2/A3/A4/A5 clauses at one Core6 state σ (see the
  docstring of `ClausesAt` for what is and is not covered).
* `stateCheck`, **`stateCheck_sound`**; `Runs L K σ n σ'` (σ' reached from σ by `n` template
  invocations of operations in `dom`); `explore`, **`explore_sound`**, **`checker_sound`**:
  `explore L K d K.σ₀ = true → ∀ n ≤ d, Runs L K K.σ₀ n σ → ClausesAt L K σ`.
* Kernel splitting: `exploreAt`, `exploreRange`, `explore_succ_of_range`, `exploreRange_append`.
* Invariant route: **`invariant_sound`** (user invariant + per-step obligations ⇒ clauses on every
  run, unbounded) and **`closed_sound`** (a finite state list closed under the checked steps,
  decided by `closedCheck`, ⇒ clauses on every run, unbounded).
* Evaluator swap: `L6E H c` is `L6 H c` with `evalQE6`; **`L6E_eq : L6E H c = L6 H c`**, so
  every check decided on `L6E` is a statement about the C-6 model's reference `L6`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.Checker

open Quintessence.C43 (Val Str Struct)
open Quintessence.C5 (Logic5 State Fact Res invoke progS AVal Params obsParams)
open Quintessence.C6

abbrev St6 := State Formula6 Query6
abbrev Res6 := Res Formula6 Query6
abbrev Outs := List (List (List Val))

/-- One outcome of a specification operation. -/
inductive SRes (St Ret Lab : Type) where
  | ok (s : St) (r : Ret)
  | fail (l : Lab)
  deriving DecidableEq, Repr

/-- **A specification S as a Lean transition system.** -/
structure TSys where
  St : Type
  Op : Type
  Ob : Type
  Ret : Type
  Ans : Type
  Lab : Type
  decSt : DecidableEq St
  decRet : DecidableEq Ret
  decAns : DecidableEq Ans
  /-- the outcomes of `o` at `s` (finite; a deterministic S has exactly one) -/
  step : St → Op → List (SRes St Ret Lab)
  obs : St → Ob → Ans
  ents : St → List Nat
  init : St

instance (S : TSys) : DecidableEq S.St := S.decSt
instance (S : TSys) : DecidableEq S.Ret := S.decRet
instance (S : TSys) : DecidableEq S.Ans := S.decAns

/-- **A C-6 template for S** (the parts the checker reads). -/
structure Template6 (S : TSys) where
  /-- the installed state (`A0.lean` checks it is the script's result) -/
  σ₀ : St6
  /-- the principal of the checked invocations -/
  p : Nat
  VK : List Nat
  tau : S.Op → Nat
  inp : S.Op → List AVal
  WK : St6 → S.Op → List (Nat × List Val)
  /-- the allocator choice used for the checked invocations -/
  zf : St6 → S.Op → (Nat × List Val → Nat)
  qry : S.Ob → Query6
  inpQ : S.Ob → List AVal
  decQ : S.Ob → List (List Val) → Option S.Ans
  decO : S.Op → Outs → Option S.Ret
  lam : S.Op → S.Lab → Res6 → Bool
  alpha : St6 → Option S.St
  /-- the operations (with arguments) enumerated at abstract state `s` -/
  dom : S.St → List S.Op
  /-- the observer calls (with arguments) enumerated at abstract state `s` -/
  obsDom : S.St → List S.Ob

variable {S : TSys} (L : Logic5 Formula6 Query6) (K : Template6 S)

/-- The checked Core6 invocation of `τ(o)` at σ. -/
def inv (σ : St6) (o : S.Op) : Res6 :=
  invoke L σ K.p (K.tau o) (K.inp o) (K.WK σ o) (K.zf σ o)

/-- The decoded observer answer at σ (FS-14 A4's left side, M-obs parameters). -/
def obsAns (σ : St6) (q : S.Ob) : Option S.Ans :=
  K.decQ q (L.evalQ (K.qry q) (progS σ.F K.VK) (obsParams (K.inpQ q)))

/-- **The restricted clauses at one Core6 state σ.** For the operations and observer calls the
checker enumerates (`dom (α σ)`, `obsDom (α σ)`), the principal `K.p`, the witness list `W_K`
and the allocator choice `K.zf`:
* `defined` — A1(ii): α is defined at σ;
* `a2` — A2 for template invocations: an `ok` invocation's post-state abstracts to a success
  outcome of S, and `dec_o(outs)` is that outcome's return value;
* `a3ok` — A3(a), strengthened: if S has a success outcome, the invocation returns `ok` (not
  merely `ok`-or-inadmissible);
* `a3fail` — A3(b), with witness `W_K` only: every failure outcome ℓ of S has the invocation's
  result in `λ_o(ℓ)`;
* `a4` — A4: the decoded observer answer equals S's observer;
* `a5` — A5 for template invocations: a new entity after an `ok` invocation belongs to the
  realised S outcome.
Not covered: commits that are not invocations of `τ(o)` for `o ∈ dom` (other programs, other
principals, meta-commits, other witnesses, other allocator choices), arguments outside `dom`,
A1(i)/(iii)/(iv), A3(c), T1/T2. -/
structure ClausesAt (σ : St6) : Prop where
  defined : ∃ s, K.alpha σ = some s
  a2 : ∀ s, K.alpha σ = some s → ∀ o ∈ K.dom s, ∀ σ' Z outs, inv L K σ o = .ok σ' Z outs →
    ∃ s' ret, SRes.ok s' ret ∈ S.step s o ∧ K.alpha σ' = some s' ∧ K.decO o outs = some ret
  a3ok : ∀ s, K.alpha σ = some s → ∀ o ∈ K.dom s, (∃ s' ret, SRes.ok s' ret ∈ S.step s o) →
    ∃ σ' Z outs, inv L K σ o = .ok σ' Z outs
  a3fail : ∀ s, K.alpha σ = some s → ∀ o ∈ K.dom s, ∀ ℓ, SRes.fail ℓ ∈ S.step s o →
    K.lam o ℓ (inv L K σ o) = true
  a4 : ∀ s, K.alpha σ = some s → ∀ q ∈ K.obsDom s, obsAns L K σ q = some (S.obs s q)
  a5 : ∀ s, K.alpha σ = some s → ∀ o ∈ K.dom s, ∀ σ' Z outs, inv L K σ o = .ok σ' Z outs →
    ∀ s', K.alpha σ' = some s' → ∀ e ∈ S.ents s', e ∉ S.ents s →
      ∃ s'' ret, SRes.ok s'' ret ∈ S.step s o ∧ s'' = s' ∧ e ∈ S.ents s''

/-! ## The per-state check -/

/-- Some success outcome of S matches the post-state and the decoded outputs. -/
def okMatch (s : S.St) (o : S.Op) (σ' : St6) (outs : Outs) : Bool :=
  (S.step s o).any fun x => match x with
    | .ok s' ret => decide (K.alpha σ' = some s') && decide (K.decO o outs = some ret)
    | .fail _ => false

/-- Every failure outcome of S has the result `r` in `λ_o(ℓ)`. -/
def failsOK (s : S.St) (o : S.Op) (r : Res6) : Bool :=
  (S.step s o).all fun x => match x with
    | .ok _ _ => true
    | .fail ℓ => K.lam o ℓ r

/-- The check of one operation against one invocation result. -/
def opCheckR (s : S.St) (o : S.Op) : Res6 → Bool
  | .ok σ' Z outs => okMatch K s o σ' outs && failsOK K s o (.ok σ' Z outs)
  | r => (S.step s o).all fun x => match x with
    | .ok _ _ => false
    | .fail ℓ => K.lam o ℓ r

def stateCheck (σ : St6) : Bool :=
  match K.alpha σ with
  | none => false
  | some s => (K.obsDom s).all (fun q => decide (obsAns L K σ q = some (S.obs s q))) &&
      (K.dom s).all (fun o => opCheckR K s o (inv L K σ o))

theorem okMatch_sound {s : S.St} {o : S.Op} {σ' : St6} {outs : Outs} (h : okMatch K s o σ' outs = true) :
    ∃ s' ret, SRes.ok s' ret ∈ S.step s o ∧ K.alpha σ' = some s' ∧ K.decO o outs = some ret := by
  unfold okMatch at h
  obtain ⟨x, hx, hm⟩ := List.any_eq_true.1 h
  cases x with
  | ok s' ret =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ⟨s', ret, hx, hm.1, hm.2⟩
  | fail _ => simp at hm

theorem failsOK_sound {s : S.St} {o : S.Op} {r : Res6} (h : failsOK K s o r = true) :
    ∀ ℓ, SRes.fail ℓ ∈ S.step s o → K.lam o ℓ r = true := by
  intro ℓ hℓ
  have := List.all_eq_true.1 h _ hℓ
  simpa using this

/-- What `opCheckR` gives, for any result `r`. -/
theorem opCheckR_sound {s : S.St} {o : S.Op} {r : Res6} (h : opCheckR K s o r = true) :
    (∀ σ' Z outs, r = .ok σ' Z outs →
      ∃ s' ret, SRes.ok s' ret ∈ S.step s o ∧ K.alpha σ' = some s' ∧ K.decO o outs = some ret) ∧
    ((∃ s' ret, SRes.ok s' ret ∈ S.step s o) → ∃ σ' Z outs, r = .ok σ' Z outs) ∧
    (∀ ℓ, SRes.fail ℓ ∈ S.step s o → K.lam o ℓ r = true) := by
  cases r
  case ok σ' Z outs =>
    simp only [opCheckR, Bool.and_eq_true] at h
    refine ⟨fun a b c he => ?_, fun _ => ⟨σ', Z, outs, rfl⟩, failsOK_sound K h.2⟩
    cases he; exact okMatch_sound K h.1
  all_goals
    refine ⟨fun a b c he => (by cases he), fun ⟨s', ret, hm⟩ => ?_, fun ℓ hℓ => ?_⟩
    · have := List.all_eq_true.1 h _ hm; simp at this
    · have := List.all_eq_true.1 h _ hℓ; simpa using this

/-- **Soundness of the per-state check.** -/
theorem stateCheck_sound {σ : St6} (h : stateCheck L K σ = true) : ClausesAt L K σ := by
  unfold stateCheck at h
  split at h
  · cases h
  · rename_i s hs
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, ho⟩ := h
    have key : ∀ s', K.alpha σ = some s' → s' = s := fun s' h' => by rw [hs] at h'; cases h'; rfl
    refine ⟨⟨s, hs⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro s' h' o hoM σ' Z outs hI
      obtain rfl := key s' h'
      exact (opCheckR_sound K (ho o hoM)).1 σ' Z outs hI
    · intro s' h' o hoM hex
      obtain rfl := key s' h'
      exact (opCheckR_sound K (ho o hoM)).2.1 hex
    · intro s' h' o hoM ℓ hℓ
      obtain rfl := key s' h'
      exact (opCheckR_sound K (ho o hoM)).2.2 ℓ hℓ
    · intro s' h' q hqM
      obtain rfl := key s' h'
      exact hq q hqM
    · intro s' h' o hoM σ' Z outs hI s1 h1 e he hne
      obtain rfl := key s' h'
      obtain ⟨s2, ret, hm, ha, -⟩ := (opCheckR_sound K (ho o hoM)).1 σ' Z outs hI
      rw [h1] at ha; cases ha
      exact ⟨s1, ret, hm, rfl, he⟩

/-! ## Runs and the bounded explorer -/

/-- `Runs L K σ n σ'`: σ' is reached from σ by `n` `ok` invocations of `τ(o)`, each `o` in
`dom` of the current abstract state (α defined along the way). -/
inductive Runs : St6 → Nat → St6 → Prop
  | nil (σ : St6) : Runs σ 0 σ
  | cons {σ σ₁ σ' : St6} {s : S.St} {o : S.Op} {Z} {outs : Outs} {n : Nat} :
      K.alpha σ = some s → o ∈ K.dom s → inv L K σ o = .ok σ₁ Z outs →
      Runs σ₁ n σ' → Runs σ (n + 1) σ'

/-- The successors' check below σ (one entry per enumerated operation). -/
def succOK (f : St6 → Bool) (σ : St6) (o : S.Op) : Bool :=
  match inv L K σ o with
  | .ok σ' _ _ => f σ'
  | _ => true

/-- **The bounded explorer**: the per-state check at every state of every run of length `≤ d`. -/
def explore : Nat → St6 → Bool
  | 0, σ => stateCheck L K σ
  | d + 1, σ => stateCheck L K σ && (match K.alpha σ with
      | none => false
      | some s => (K.dom s).all (succOK L K (explore d) σ))

theorem explore_state {d : Nat} {σ : St6} (h : explore L K d σ = true) : stateCheck L K σ = true := by
  cases d with
  | zero => exact h
  | succ d => simp only [explore, Bool.and_eq_true] at h; exact h.1

/-- **Soundness of the explorer**, from any start state. -/
theorem explore_sound {σ σ' : St6} {n : Nat} (hr : Runs L K σ n σ') :
    ∀ d, n ≤ d → explore L K d σ = true → ClausesAt L K σ' := by
  induction hr with
  | nil σ => intro d _ h; exact stateCheck_sound L K (explore_state L K h)
  | @cons σ σ₁ σ' s o Z outs n ha ho hi _ ih =>
    intro d hd h
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [explore, Bool.and_eq_true] at h
    rw [ha] at h
    have := List.all_eq_true.1 h.2 o ho
    simp only [succOK, hi] at this
    exact ih d (by omega) this

/-- **Checker soundness (bounded).** If the explorer accepts at bound `d`, the restricted
clauses `ClausesAt` hold at every state reached from `σ₀` by at most `d` checked invocations. -/
theorem checker_sound {d : Nat} (h : explore L K d K.σ₀ = true) :
    ∀ n σ, n ≤ d → Runs L K K.σ₀ n σ → ClausesAt L K σ :=
  fun n σ hn hr => explore_sound L K hr d hn h

/-! ## Splitting a check for the kernel -/

/-- The exploration below the `i`-th enumerated operation at σ. -/
def exploreAt (d : Nat) (σ : St6) (i : Nat) : Bool :=
  match K.alpha σ with
  | none => false
  | some s => match (K.dom s)[i]? with
    | some o => succOK L K (explore L K d) σ o
    | none => true

def exploreRange (d : Nat) (σ : St6) (lo n : Nat) : Bool :=
  (List.range' lo n).all (exploreAt L K d σ)

theorem exploreRange_append {d : Nat} {σ : St6} {lo m n : Nat}
    (h1 : exploreRange L K d σ lo m = true) (h2 : exploreRange L K d σ (lo + m) n = true) :
    exploreRange L K d σ lo (m + n) = true := by
  unfold exploreRange at *
  rw [← List.range'_append_1]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

theorem explore_succ_of_range {d : Nat} {σ : St6} {s : S.St} (ha : K.alpha σ = some s)
    (hs : stateCheck L K σ = true) (hr : exploreRange L K d σ 0 (K.dom s).length = true) :
    explore L K (d + 1) σ = true := by
  simp only [explore, hs, ha, Bool.true_and]
  apply List.all_eq_true.2
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have := List.all_eq_true.1 hr i (by simp [List.mem_range']; omega)
  simpa [exploreAt, ha, hi] using this

/-! ## Invariant route (unbounded) -/

/-- **Invariant route.** A user invariant that holds at `σ₀`, is preserved by every checked
invocation, and implies the per-state check, gives the clauses on every run, of any length. -/
theorem invariant_sound (Inv : St6 → Prop) (h0 : Inv K.σ₀)
    (hstep : ∀ σ s o σ' Z outs, Inv σ → K.alpha σ = some s → o ∈ K.dom s →
      inv L K σ o = .ok σ' Z outs → Inv σ')
    (hloc : ∀ σ, Inv σ → stateCheck L K σ = true) :
    ∀ n σ, Runs L K K.σ₀ n σ → ClausesAt L K σ := by
  have gen : ∀ σ n σ', Runs L K σ n σ' → Inv σ → Inv σ' := by
    intro σ n σ' hr
    induction hr with
    | nil => exact id
    | cons ha ho hi _ ih => exact fun hI => ih (hstep _ _ _ _ _ _ hI ha ho hi)
  exact fun n σ hr => stateCheck_sound L K (hloc σ (gen _ _ _ hr h0))

/-- A finite list of states, containing `σ₀`, closed under the checked invocations, on each of
which the per-state check passes. Decidable. -/
def closedCheck (Reps : List St6) : Bool :=
  decide (K.σ₀ ∈ Reps) && Reps.all fun σ => stateCheck L K σ && (match K.alpha σ with
    | none => false
    | some s => (K.dom s).all (succOK L K (fun σ' => decide (σ' ∈ Reps)) σ))

/-- **Finite-closure route (unbounded, decidable).** -/
theorem closed_sound {Reps : List St6} (h : closedCheck L K Reps = true) :
    ∀ n σ, Runs L K K.σ₀ n σ → ClausesAt L K σ := by
  simp only [closedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  refine invariant_sound L K (· ∈ Reps) h0 ?_ (fun σ hσ => ((hall σ hσ).1))
  intro σ s o σ' Z outs hσ ha ho hi
  have := (hall σ hσ).2
  rw [ha] at this
  have := List.all_eq_true.1 this o ho
  simpa [succOK, hi] using this

/-! ## A5 from A2 -/

/-- A5 for template invocations follows from A2 (it is a field of `ClausesAt`; this is the
derivation, stated separately). -/
theorem a5_of_a2 {s : S.St} {o : S.Op} {σ' : St6} {outs : Outs} {s' : S.St}
    (h2 : ∃ s' ret, SRes.ok s' ret ∈ S.step s o ∧ K.alpha σ' = some s' ∧ K.decO o outs = some ret)
    (h' : K.alpha σ' = some s') : ∀ e ∈ S.ents s', ∃ s'' ret, SRes.ok s'' ret ∈ S.step s o ∧ s'' = s' ∧ e ∈ S.ents s'' := by
  obtain ⟨s1, ret, hm, ha, -⟩ := h2
  rw [h'] at ha; cases ha
  exact fun e he => ⟨s', ret, hm, rfl, he⟩

/-! ## Evaluator swap -/

/-- `L6 H c` with the equality-guarded evaluator `evalQE6` (`Bench/EvalIxEq6.lean`). -/
def L6E (H : Str → Str) (c : Formula6 → Struct → Params → Nat) : Logic5 Formula6 Query6 :=
  { L6 H c with evalQ := Quintessence.Bench.IxEq.evalQE6 H }

theorem L6E_eq (H : Str → Str) (c : Formula6 → Struct → Params → Nat) : L6E H c = L6 H c := by
  have : Quintessence.Bench.IxEq.evalQE6 H = evalQ6 H :=
    funext fun q => funext fun S => funext fun P => Quintessence.Bench.IxEq.evalQE6_eq_evalQ6 H q S P
  unfold L6E L6
  rw [this]

end Quintessence.Checker
