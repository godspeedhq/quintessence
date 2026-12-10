/-!
# Behavioural specifications (candidate-neutral)

Status: **Definition**. This file fixes *no* foundational candidate. It gives a
deliberately minimal vocabulary for stating what a structure *is* behaviourally:
states, partial operations, observations and an invariant. Candidate
foundations and challenge structures are both expected to be presentable as a
`Spec`, so that accommodation can be stated between them.

Known simplifications (recorded as limitations, not hidden):
* observations have a single result type `Out` (no dependent result types);
* operations are deterministic (`step` returns `Option`, not a set of states);
* failure is a single undistinguished `none` (no error taxonomy);
* there is no notion of cost, concurrency, durability or crash.
Each simplification may need to be lifted once a challenge exposes it.
-/

namespace Quintessence

/-- A structure presented as a deterministic, partial state-transition system
with observations and a state invariant. -/
structure Spec where
  /-- Abstract states. -/
  State : Type
  /-- Operations (requests to change state). -/
  Op : Type
  /-- Observation queries. -/
  Obs : Type
  /-- Observation results. -/
  Out : Type
  /-- The initial state. -/
  init : State
  /-- Partial transition: `none` means the operation is rejected and the
  state is unchanged. -/
  step : State → Op → Option State
  /-- Observation is total and side-effect free. -/
  observe : State → Obs → Out
  /-- The structure's declared invariant. -/
  inv : State → Prop

namespace Spec

variable (S : Spec)

/-- Run a sequence of operations; the whole run fails if any step fails. -/
def run : S.State → List S.Op → Option S.State
  | s, [] => some s
  | s, o :: os =>
    match S.step s o with
    | none => none
    | some s' => run s' os

/-- A state is reachable if some successful run from `init` produces it. -/
def Reachable (s : S.State) : Prop :=
  ∃ os : List S.Op, S.run S.init os = some s

/-- The invariant is *inductive*: it holds initially and every accepted
operation preserves it. -/
def InvInductive : Prop :=
  S.inv S.init ∧ ∀ s o s', S.inv s → S.step s o = some s' → S.inv s'

theorem run_inv (h : S.InvInductive) :
    ∀ (os : List S.Op) (s s' : S.State), S.inv s → S.run s os = some s' → S.inv s' := by
  intro os
  induction os with
  | nil =>
    intro s s' hs hr
    simp [run] at hr
    exact hr ▸ hs
  | cons o os ih =>
    intro s s' hs hr
    simp only [run] at hr
    cases hst : S.step s o with
    | none => rw [hst] at hr; exact absurd hr (by simp)
    | some s₁ =>
      rw [hst] at hr
      exact ih s₁ s' (h.2 s o s₁ hs hst) hr

/-- **Theorem.** An inductive invariant holds in every reachable state. -/
theorem reachable_inv (h : S.InvInductive) {s : S.State} (hr : S.Reachable s) :
    S.inv s := by
  obtain ⟨os, hos⟩ := hr
  exact S.run_inv h os S.init s h.1 hos

end Spec

end Quintessence
