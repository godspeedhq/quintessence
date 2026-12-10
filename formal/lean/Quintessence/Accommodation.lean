import Quintessence.Spec

/-!
# Baseline accommodation relation `Accommodation₀`

Status: **Definition** (a baseline, explicitly *not* the final notion).

`Accommodation₀ S T` says: structure `S` is realised on host `T` by
* translating each `S`-operation to a single atomic `T`-operation,
* translating each `S`-observation to a `T`-observation plus a decoder,
* and exhibiting a representation relation `R` that is preserved by steps,
  agrees on failure, and makes decoded observations agree.

This is a functional-simulation / data-refinement condition in the tradition of
Hoare-style abstraction relations. It preserves *observable behaviour*
(theorem `observe_after_run`) and composes (theorem `comp`).

`Vacuity.lean` proves that this baseline is **too weak on its own**: a host
whose operations are arbitrary functions accommodates every structure. Any
non-trivial notion of accommodation must therefore also constrain what host
operations, decoders and observation translations are *permitted*.
-/

namespace Quintessence

/-- Relating two optional results by a relation: both fail, or both succeed
with related states. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- Baseline accommodation of `S` on host `T`. -/
structure Accommodation₀ (S T : Spec) where
  opMap : S.Op → T.Op
  obsMap : S.Obs → T.Obs
  dec : T.Out → S.Out
  R : S.State → T.State → Prop
  init_rel : R S.init T.init
  step_fail : ∀ s t o, R s t →
    ((S.step s o).isNone ↔ (T.step t (opMap o)).isNone)
  step_rel : ∀ s t o s' t', R s t →
    S.step s o = some s' → T.step t (opMap o) = some t' → R s' t'
  obs_rel : ∀ s t q, R s t → dec (T.observe t (obsMap q)) = S.observe s q

namespace Accommodation₀

variable {S T U : Spec}

/-- **Theorem.** Related states stay related along any operation sequence, and
runs fail in exactly the same places. -/
theorem run_rel (A : Accommodation₀ S T) :
    ∀ (os : List S.Op) (s : S.State) (t : T.State), A.R s t →
      OptRel A.R (S.run s os) (T.run t (os.map A.opMap)) := by
  intro os
  induction os with
  | nil => intro s t h; simpa [Spec.run, OptRel] using h
  | cons o os ih =>
    intro s t h
    have hf := A.step_fail s t o h
    cases hs : S.step s o with
    | none =>
      have ht : T.step t (A.opMap o) = none := by
        rw [hs] at hf; simpa using hf
      simp [Spec.run, hs, ht, OptRel]
    | some s' =>
      cases ht : T.step t (A.opMap o) with
      | none => rw [hs, ht] at hf; simp at hf
      | some t' =>
        have hr := A.step_rel s t o s' t' h hs ht
        simp only [Spec.run, List.map_cons, hs, ht]
        exact ih s' t' hr

/-- **Theorem (observational preservation).** Whenever a run of `S` succeeds,
the translated run on the host succeeds, and every decoded host observation
equals the corresponding `S` observation. -/
theorem observe_after_run (A : Accommodation₀ S T) (os : List S.Op) (s : S.State)
    (hs : S.run S.init os = some s) :
    ∃ t, T.run T.init (os.map A.opMap) = some t ∧
      ∀ q, A.dec (T.observe t (A.obsMap q)) = S.observe s q := by
  have h := A.run_rel os S.init T.init A.init_rel
  rw [hs] at h
  cases ht : T.run T.init (os.map A.opMap) with
  | none => rw [ht] at h; exact absurd h (by simp [OptRel])
  | some t =>
    rw [ht] at h
    exact ⟨t, rfl, fun q => A.obs_rel s t q h⟩

/-- **Theorem.** Translated runs fail exactly when source runs fail. -/
theorem run_fail_iff (A : Accommodation₀ S T) (os : List S.Op) :
    (S.run S.init os).isNone ↔ (T.run T.init (os.map A.opMap)).isNone := by
  have h := A.run_rel os S.init T.init A.init_rel
  cases hs : S.run S.init os <;> cases ht : T.run T.init (os.map A.opMap) <;>
    simp_all [OptRel]

/-- **Theorem (compositionality).** Accommodation composes: a structure built
on a structure built on a host is built on the host. -/
def comp (A : Accommodation₀ S T) (B : Accommodation₀ T U) : Accommodation₀ S U where
  opMap o := B.opMap (A.opMap o)
  obsMap q := B.obsMap (A.obsMap q)
  dec r := A.dec (B.dec r)
  R s u := ∃ t, A.R s t ∧ B.R t u
  init_rel := ⟨T.init, A.init_rel, B.init_rel⟩
  step_fail := by
    intro s u o ⟨t, hst, htu⟩
    exact (A.step_fail s t o hst).trans (B.step_fail t u (A.opMap o) htu)
  step_rel := by
    intro s u o s' u' ⟨t, hst, htu⟩ hs hu
    have hf := A.step_fail s t o hst
    cases ht : T.step t (A.opMap o) with
    | none => rw [hs, ht] at hf; simp at hf
    | some t' =>
      exact ⟨t', A.step_rel s t o s' t' hst hs ht,
        B.step_rel t u (A.opMap o) t' u' htu ht hu⟩
  obs_rel := by
    intro s u q ⟨t, hst, htu⟩
    show A.dec (B.dec (U.observe u (B.obsMap (A.obsMap q)))) = S.observe s q
    rw [B.obs_rel t u (A.obsMap q) htu]
    exact A.obs_rel s t q hst

/-- Every structure accommodates itself. -/
def refl (S : Spec) : Accommodation₀ S S where
  opMap := id
  obsMap := id
  dec := id
  R := Eq
  init_rel := rfl
  step_fail := by intro s t o h; subst h; exact Iff.rfl
  step_rel := by
    intro s t o s' t' h hs ht; subst h
    have ht' : S.step s o = some t' := ht
    rw [hs] at ht'; exact Option.some.inj ht'
  obs_rel := by intro s t q h; subst h; rfl

end Accommodation₀

end Quintessence
