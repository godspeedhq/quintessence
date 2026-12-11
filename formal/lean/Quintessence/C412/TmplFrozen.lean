import Quintessence.C47.Block.Frozen
import Quintessence.C410.Machine
import Quintessence.C410.KMap

/-!
# C-4.12 item 28, row B-T8f-cor: `frozen_guards_constant` on the corrected machine

C47's `frozen_guards_constant` / `_acc` / `_acc₂` restated on L0C (`C410.Steps`,
`C410.Reachable`, `instantiateL L0C (metaCommitRL L0C)`, `KReachRL L0C`), same shape: the
reachable-Γ hypothesis is kept, as in the cited lemma. Proof as in C47 from C410's
`inv_consent`, `inv_frozen`, `frozen_steps`, `frozen_noninterference`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C412.Frozen

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48 (L0C)
open Quintessence.C49 (metaCommitRL runScriptL instantiateL KReachRL StepL StepsL)
open Quintessence.C410 (Step Steps Reachable inv_consent inv_frozen frozen_steps frozen_noninterference
  reachable_steps steps_of_kreach)

theorem self_guard_persistsC {σ₀ σ : St} (hr : Reachable σ₀) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ₀.F) (hs : Steps σ₀ σ) {c q : Nat} {κ : Formula}
    (hh : h ∈ scope L0 κ) (hm : Fact.guard c q SELF κ ∈ σ₀.F) : Fact.guard c q SELF κ ∈ σ.F := by
  induction hs with
  | refl => exact hm
  | @tail σ1 σ2 h1 h2 ih =>
    have hr1 : Reachable σ1 := reachable_steps hr h1
    have hrel1 := (frozen_steps hr hrel h1).1
    exact ((inv_frozen hr1 h2 hrel1).2.1 c q κ hh).2 ih

/-- **`frozen_guards_constant` on L0C** (state form). -/
theorem frozen_guards_constantC {σ₀ σ : St} (hr : Reachable σ₀) {pK : Nat} {VK : List Nat}
    (hvk : ∀ h ∈ VK, ∃ s, Fact.rel h pK .frozen s ∈ σ₀.F)
    (hstrict : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F → ∀ h ∈ H, h ∉ VK)
    (hs : Steps σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ VK, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧
      (Fact.guard c q g κ ∈ σ.F → g = SELF) := by
  intro c q g κ ⟨h, hV, hh⟩
  obtain ⟨s, hrel⟩ := hvk h hV
  have self0 : Fact.guard c q g κ ∈ σ₀.F → g = SELF := by
    intro hm
    rcases inv_consent hr c q g κ hm with ⟨hg, _⟩ | ⟨_, e, he, _, hsub⟩
    · exact hg
    · exact absurd hV (hstrict g e.a e.b e.H e.kind e.b0 e.b1 e.rev (grantOf_mem he) h (hsub h hh))
  have fwd : Fact.guard c q g κ ∈ σ.F → Fact.guard c q g κ ∈ σ₀.F := by
    intro hm
    rcases frozen_noninterference hr hrel hs c q g κ hm hh with ⟨_, h0⟩ | ⟨_, a, H, k, b0, b1, rev, hgr, hH⟩
    · exact h0
    · exact absurd hV (hstrict g a q H k b0 b1 rev hgr h hH)
  refine ⟨⟨fwd, fun hm => ?_⟩, fun hm => self0 (fwd hm)⟩
  have hg := self0 hm
  subst hg
  exact self_guard_persistsC hr hrel hs hh hm

/-- Script runs on L0C are L0C runs. -/
theorem runScriptC_steps {A : Allocator} {slots : List (Nat × Nat × Nat)} :
    ∀ (cs : List SCommit) (σ : St) (θ θ' : Theta) (σ' : St),
    runScriptL L0C (metaCommitRL L0C) A slots σ θ cs = some (θ', σ') → Steps σ σ' := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' h
    simp only [runScriptL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact .refl _
  | cons c cs ih =>
    intro σ θ θ' σ' h
    simp only [runScriptL] at h
    split at h
    · cases h
    split at h
    · rename_i p ops _
      split at h
      · rename_i σ1 M1 hM
        have e := (Quintessence.C410.metaCommitR_ok hM).choose_spec.2.2.1
        subst e
        exact Quintessence.C410.Steps.trans (Quintessence.C410.Steps.single (.mc p ops _ hM)) (ih _ _ _ _ h)
      · cases h
    · rename_i p o args w _
      split at h
      · rename_i σ1 Z outs hI
        exact Quintessence.C410.Steps.trans (Quintessence.C410.Steps.single (.inv p o args w _ Z outs hI))
          (ih _ _ _ _ h)
      · cases h

/-- **`frozen_guards_constant_acc` on L0C**: A0 with τ = frozen, ν = strict, reachable Γ,
every allocator's instantiation, every K-reachable state of the corrected machine. -/
theorem frozen_guards_constant_accC {S : P2.Spec} {K : Tmpl S} {Γ : St} (hΓ : Reachable Γ)
    {A : Allocator} {θ : Theta} {σ₀ : St} (hI : instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀))
    (h0 : A0 K θ Γ σ₀ .frozen .strict) {σ : St}
    (hσ : KReachRL L0C (metaCommitRL L0C) A .frozen K.pK (K.VKθ θ) σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ K.VKθ θ, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧
      (Fact.guard c q g κ ∈ σ.F → g = SELF) :=
  frozen_guards_constantC (reachable_steps hΓ (runScriptC_steps K.script Γ [] θ σ₀ hI))
    (fun h hV => (h0.vk h hV).1) (fun g a b H k b0 b1 rev hm => h0.strictG rfl g a b H k b0 b1 rev hm)
    (steps_of_kreach hσ)

theorem frozen_guards_constant_accC₂ {S : P2.Spec} {K : Tmpl S} {Γ : St} (hΓ : Reachable Γ)
    {A : Allocator} {θ : Theta} {σ₀ : St} (hI : instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀))
    (h0 : A0 K θ Γ σ₀ .frozen .strict) {σ₁ σ₂ : St}
    (h1 : KReachRL L0C (metaCommitRL L0C) A .frozen K.pK (K.VKθ θ) σ₀ σ₁)
    (h2 : KReachRL L0C (metaCommitRL L0C) A .frozen K.pK (K.VKθ θ) σ₀ σ₂) :
    ∀ c q g κ, (∃ h ∈ K.VKθ θ, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ₁.F ↔ Fact.guard c q g κ ∈ σ₂.F) := fun c q g κ hk =>
  ((frozen_guards_constant_accC hΓ hI h0 h1 c q g κ hk).1).trans
    ((frozen_guards_constant_accC hΓ hI h0 h2 c q g κ hk).1).symm

/-- **Non-vacuity**: `K_map`'s instantiation on L0C from `σ_g` (every `AdmAlloc` allocator)
satisfies the hypotheses, A0 with τ = frozen, ν = strict. -/
theorem frozen_guards_constantC_nonvacuous {A : Allocator} (hA : AdmAlloc A) :
    ∃ θ σ₀, instantiateL L0C (metaCommitRL L0C) genesis Quintessence.C44.Acc.KMap A = some (θ, σ₀) ∧
      A0 Quintessence.C44.Acc.KMap θ genesis σ₀ .frozen .strict ∧ Reachable σ₀ := by
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := Quintessence.C410.Acc.instantiateC_KMap hA
  exact ⟨_, _, hI, Quintessence.C44.Acc.a0_kmap hg, Quintessence.C410.Acc.kmap_r0 hrun⟩

end Quintessence.C412.Frozen
