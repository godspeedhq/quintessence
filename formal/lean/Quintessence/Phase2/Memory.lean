/-!
# Phase 2, WP1: memory machines, observational equivalence, preservation schemes

Status: **Definition** + machine-checked lemmas. Lean 4 core only.

The middle layer of the phase-2 diagram ("State · Operations · Invariants") is
modelled as a deterministic, total **memory machine** `(State, Op, Obs, step,
obs, init)`: a Moore machine whose input alphabet is `Op` and whose output
alphabet is `Obs`. Nothing here is new; the point is to fix established notions
in one place so WP2–WP4 can reuse them.

* `run` is the left fold of `step` over an operation list (event sourcing:
  state = fold of the event log), `run_eq_foldl`.
* `ObsEq s t` (future-observation equivalence) is the Myhill–Nerode right
  congruence of the machine: `s` and `t` agree on every future observation.
  For deterministic machines it coincides with the greatest bisimulation
  (`bisim_obsEq`, `obsEq_isBisim`).
* A **preservation scheme** is `encode : State → D` with `decode : D → State`
  (snapshot style), or a behaviour-level variant `recon : D → List Op → Obs`,
  or a history-level variant (record the operation history; restore by `run`,
  the log scheme). **Faithful** means: reconstruction is observationally
  equivalent to the original on every reachable state.
* Invariants: inductive invariants hold on reachable states. A faithful scheme
  preserves an invariant if the invariant is observational (closed under
  `ObsEq`) or if decode lands in reachable states; it need **not** preserve a
  non-observational invariant (`faithful_not_preserves_inv`).

Simplifications (recorded, not hidden): operations are total and
deterministic; there is a single observation function (a query family can be
encoded in `Obs` by making queries operations whose effect is the identity, or
by taking `Obs` to be a function type); no cost, crash or concurrency here
(WP3/WP4).
-/

namespace Quintessence.Phase2

/-- A memory machine: deterministic, total state machine with an observation
(a Moore machine). -/
structure MemM where
  State : Type
  Op : Type
  Obs : Type
  step : Op → State → State
  obs : State → Obs
  init : State

namespace MemM

variable (M : MemM)

/-- Run an operation list from a state (left fold of `step`). -/
def run : List M.Op → M.State → M.State
  | [], s => s
  | o :: os, s => run os (M.step o s)

/-- A state is reachable if some operation list leads to it from `init`. -/
def Reachable (s : M.State) : Prop := ∃ ops : List M.Op, M.run ops M.init = s

/-- The behaviour of a state: the observation after every future op list. -/
def behaviour (s : M.State) : List M.Op → M.Obs := fun ops => M.obs (M.run ops s)

/-- Observational (future-observation, Myhill–Nerode) equivalence. -/
def ObsEq (s t : M.State) : Prop := ∀ ops : List M.Op, M.obs (M.run ops s) = M.obs (M.run ops t)

/-- A relation is a bisimulation: related states have equal observations and
related successors. -/
def IsBisim (R : M.State → M.State → Prop) : Prop :=
  (∀ s t, R s t → M.obs s = M.obs t) ∧ (∀ s t o, R s t → R (M.step o s) (M.step o t))

/-- An invariant is inductive (preserved by every operation). -/
def Inductive (Inv : M.State → Prop) : Prop := ∀ o s, Inv s → Inv (M.step o s)

/-- An invariant is observational: closed under `ObsEq`. -/
def Observational (Inv : M.State → Prop) : Prop := ∀ s t, M.ObsEq s t → Inv s → Inv t

/-- Snapshot-style preservation scheme. -/
structure Scheme (D : Type) where
  encode : M.State → D
  decode : D → M.State

/-- Behaviour-level preservation scheme: reconstruct the observations only. -/
structure BScheme (D : Type) where
  encode : M.State → D
  recon : D → List M.Op → M.Obs

/-- History-level preservation scheme: record something about the op history
from `init`, restore a state. -/
structure HScheme (D : Type) where
  record : List M.Op → D
  restore : D → M.State

variable {M}

/-! ## Runs -/

@[simp] theorem run_nil (s : M.State) : M.run [] s = s := rfl

@[simp] theorem run_cons (o : M.Op) (os : List M.Op) (s : M.State) :
    M.run (o :: os) s = M.run os (M.step o s) := rfl

/-- `run` is the left fold of `step` (event sourcing). -/
theorem run_eq_foldl (ops : List M.Op) (s : M.State) :
    M.run ops s = ops.foldl (fun s o => M.step o s) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons o os ih => exact ih (M.step o s)

/-- Runs compose: `run (l1 ++ l2) s = run l2 (run l1 s)`. -/
theorem run_append (l1 l2 : List M.Op) (s : M.State) :
    M.run (l1 ++ l2) s = M.run l2 (M.run l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons o os ih => exact ih (M.step o s)

theorem run_snoc (l : List M.Op) (o : M.Op) (s : M.State) :
    M.run (l ++ [o]) s = M.step o (M.run l s) := by
  rw [run_append]; rfl

theorem reachable_init : M.Reachable M.init := ⟨[], rfl⟩

theorem reachable_run {s : M.State} (h : M.Reachable s) (l : List M.Op) :
    M.Reachable (M.run l s) :=
  let ⟨ops, hops⟩ := h
  ⟨ops ++ l, by rw [run_append, hops]⟩

theorem reachable_step {s : M.State} (h : M.Reachable s) (o : M.Op) :
    M.Reachable (M.step o s) :=
  reachable_run h [o]

/-! ## Observational equivalence -/

theorem obsEq_iff_behaviour {s t : M.State} : M.ObsEq s t ↔ M.behaviour s = M.behaviour t :=
  ⟨fun h => funext h, fun h ops => congrFun h ops⟩

theorem obsEq_refl (s : M.State) : M.ObsEq s s := fun _ => rfl

theorem obsEq_symm {s t : M.State} (h : M.ObsEq s t) : M.ObsEq t s := fun ops => (h ops).symm

theorem obsEq_trans {s t u : M.State} (h1 : M.ObsEq s t) (h2 : M.ObsEq t u) : M.ObsEq s u :=
  fun ops => (h1 ops).trans (h2 ops)

theorem obsEq_equivalence : Equivalence M.ObsEq :=
  ⟨obsEq_refl, obsEq_symm, obsEq_trans⟩

/-- Equivalent states have equal current observations. -/
theorem obsEq_obs {s t : M.State} (h : M.ObsEq s t) : M.obs s = M.obs t := h []

/-- Congruence: `ObsEq` is preserved by every operation (right congruence). -/
theorem obsEq_step (o : M.Op) {s t : M.State} (h : M.ObsEq s t) :
    M.ObsEq (M.step o s) (M.step o t) :=
  fun ops => h (o :: ops)

/-- Congruence for runs. -/
theorem obsEq_run (l : List M.Op) {s t : M.State} (h : M.ObsEq s t) :
    M.ObsEq (M.run l s) (M.run l t) := by
  intro ops
  have := h (l ++ ops)
  rwa [run_append, run_append] at this

/-- Coinduction: every bisimulation is contained in `ObsEq`. -/
theorem bisim_obsEq {R : M.State → M.State → Prop} (hR : M.IsBisim R) {s t : M.State}
    (h : R s t) : M.ObsEq s t := by
  intro ops
  induction ops generalizing s t with
  | nil => exact hR.1 s t h
  | cons o os ih => exact ih (hR.2 s t o h)

/-- `ObsEq` is itself a bisimulation, hence the greatest one; equivalently the
coarsest right congruence refining equality of observations (Myhill–Nerode). -/
theorem obsEq_isBisim : M.IsBisim M.ObsEq :=
  ⟨fun _ _ h => obsEq_obs h, fun _ _ o h => obsEq_step o h⟩

/-! ## Invariants -/

theorem inv_run {Inv : M.State → Prop} (hI : M.Inductive Inv) (l : List M.Op) {s : M.State}
    (hs : Inv s) : Inv (M.run l s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons o os ih => exact ih (hI o s hs)

/-- An inductive invariant that holds initially holds on every reachable state. -/
theorem inv_reachable {Inv : M.State → Prop} (h0 : Inv M.init) (hI : M.Inductive Inv)
    {s : M.State} (hs : M.Reachable s) : Inv s := by
  obtain ⟨ops, rfl⟩ := hs
  exact inv_run hI ops h0

/-! ## Preservation schemes and faithfulness -/

/-- Faithful: decoding the encoding of a reachable state is observationally
equivalent to it. -/
def Scheme.Faithful {D : Type} (σ : M.Scheme D) : Prop :=
  ∀ s, M.Reachable s → M.ObsEq (σ.decode (σ.encode s)) s

/-- Decode of an encoded reachable state is reachable. -/
def Scheme.ReachableDecode {D : Type} (σ : M.Scheme D) : Prop :=
  ∀ s, M.Reachable s → M.Reachable (σ.decode (σ.encode s))

/-- Faithful behaviour scheme: all future observations are reconstructed. -/
def BScheme.Faithful {D : Type} (β : M.BScheme D) : Prop :=
  ∀ s, M.Reachable s → ∀ ops, β.recon (β.encode s) ops = M.obs (M.run ops s)

/-- Faithful history scheme: the restored state is observationally equivalent
to the state the history produces. -/
def HScheme.Faithful {D : Type} (η : M.HScheme D) : Prop :=
  ∀ h : List M.Op, M.ObsEq (η.restore (η.record h)) (M.run h M.init)

/-- A snapshot scheme induces a behaviour scheme (decode, then run). -/
def Scheme.toB {D : Type} (σ : M.Scheme D) : M.BScheme D :=
  ⟨σ.encode, fun d ops => M.obs (M.run ops (σ.decode d))⟩

theorem Scheme.toB_faithful {D : Type} {σ : M.Scheme D} (h : σ.Faithful) : σ.toB.Faithful :=
  fun s hs ops => h s hs ops

/-- The **log scheme**: preserve the whole op history; restore by `run` from
`init` (event sourcing / redo log from the beginning). -/
def logScheme : M.HScheme (List M.Op) := ⟨id, fun h => M.run h M.init⟩

theorem logScheme_faithful : (logScheme : M.HScheme (List M.Op)).Faithful :=
  fun h => obsEq_refl (M.run h M.init)

/-- The log scheme restores exactly (not only up to `ObsEq`). -/
theorem logScheme_exact (h : List M.Op) :
    (logScheme : M.HScheme (List M.Op)).restore ((logScheme : M.HScheme _).record h) =
      M.run h M.init := rfl

/-- A snapshot scheme, viewed as a history scheme (encode the current state). -/
def Scheme.toH {D : Type} (σ : M.Scheme D) : M.HScheme D :=
  ⟨fun h => σ.encode (M.run h M.init), σ.decode⟩

theorem Scheme.toH_faithful {D : Type} {σ : M.Scheme D} (hσ : σ.Faithful) : σ.toH.Faithful :=
  fun h => hσ _ ⟨h, rfl⟩

/-- Identity snapshot (store the raw state) is faithful, trivially. -/
def idScheme : M.Scheme M.State := ⟨id, id⟩

theorem idScheme_faithful : (idScheme : M.Scheme M.State).Faithful :=
  fun s _ => obsEq_refl s

/-! ## What faithfulness preserves about invariants -/

/-- If decode lands in reachable states, every inductive invariant that holds
initially holds after reconstruction. -/
theorem Scheme.inv_of_reachableDecode {D : Type} {σ : M.Scheme D} (hR : σ.ReachableDecode)
    {Inv : M.State → Prop} (h0 : Inv M.init) (hI : M.Inductive Inv) {s : M.State}
    (hs : M.Reachable s) : Inv (σ.decode (σ.encode s)) :=
  inv_reachable h0 hI (hR s hs)

/-- A faithful scheme preserves every observational invariant. -/
theorem Scheme.inv_of_observational {D : Type} {σ : M.Scheme D} (hσ : σ.Faithful)
    {Inv : M.State → Prop} (hO : M.Observational Inv) {s : M.State} (hs : M.Reachable s)
    (hInv : Inv s) : Inv (σ.decode (σ.encode s)) :=
  hO s _ (obsEq_symm (hσ s hs)) hInv

/-- Counterexample machine: one observable bit, one hidden bit, identity steps.
Used to show that "a faithful scheme preserves every inductive invariant" is
false in general. -/
abbrev hiddenBit : MemM where
  State := Bool × Bool
  Op := Unit
  Obs := Bool
  step := fun _ s => s
  obs := Prod.fst
  init := (false, false)

theorem hiddenBit_run (ops : List hiddenBit.Op) (s : hiddenBit.State) :
    hiddenBit.run ops s = s := by
  induction ops generalizing s with
  | nil => rfl
  | cons o os ih => exact ih s

/-- **Limit.** A faithful scheme need not preserve an inductive invariant that
holds initially, when the invariant constrains unobservable state: faithfulness
is about observations only. -/
theorem faithful_not_preserves_inv :
    ∃ (σ : hiddenBit.Scheme Bool) (Inv : hiddenBit.State → Prop),
      Inv hiddenBit.init ∧ hiddenBit.Inductive Inv ∧ σ.Faithful ∧
      ¬ Inv (σ.decode (σ.encode hiddenBit.init)) := by
  refine ⟨⟨Prod.fst, fun b => (b, true)⟩, fun s => s.2 = false, rfl, fun _ _ h => h, ?_, ?_⟩
  · intro s _ ops
    show (hiddenBit.run ops (s.1, true)).1 = (hiddenBit.run ops s).1
    rw [hiddenBit_run, hiddenBit_run]
  · intro h
    exact Bool.noConfusion h

end MemM

end Quintessence.Phase2
