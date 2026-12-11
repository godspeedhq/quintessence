import Quintessence.C45.Core
import Quintessence.C45.Acc.Defs
import Quintessence.C44.Accommodation.KMapAcc

/-!
# MC-T8′(f) corollary `frozen_guards_constant` (F-019)

Status: **Machine-checked** (C-4.7 §4.3 item 10, row B-T8f-cor).

* **`frozen_guards_constant`**: from a reachable σ₀ in which every head of `V_K` is
  frozen and owned by `p_K`, and no `GRANT` has `H ∩ V_K ≠ ∅` (A0(v)), along every
  run `σ₀ →* σ` (any principals, any commits): a guard whose scope meets `V_K` is in
  `F_σ` iff it is in `F_{σ₀}`; every such guard is a `SELF` guard.
* **`frozen_guards_constant_acc`**: the A0(v) corollary as C-4.7 states it: under
  A0 with τ = frozen and ν = strict, the set of guards whose scope meets `V_K[θ]` is
  the same on every K-reachable state (Model-C4.5 `KReachR mrun5`), for every
  admissible allocator, when the context Γ is reachable (Γ = σ_g in particular).
* `kreachR5_steps`, `runScript5_steps`: K-runs and script runs are Model-C4.5 runs.
* Non-vacuity: `frozen_guards_constant_nonvacuous` (a reachable state with a frozen
  head and a guard over it).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C47.Block

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C45

/-- A guard over a frozen head, with `g = SELF`, survives every step from a reachable
state (`inv_frozen`). -/
theorem self_guard_persists {σ₀ σ : St} (hr : Reachable σ₀) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ₀.F) (hs : Steps σ₀ σ) {c q : Nat} {κ : Formula}
    (hh : h ∈ scope L0 κ) (hm : Fact.guard c q SELF κ ∈ σ₀.F) : Fact.guard c q SELF κ ∈ σ.F := by
  induction hs with
  | refl => exact hm
  | @tail σ1 σ2 h1 h2 ih =>
    have hr1 : Reachable σ1 := reachable_iff_c44.2 (C44.reachable_steps (r44 hr) (ss44 h1))
    have hrel1 := (frozen_steps hr hrel h1).1
    exact ((inv_frozen hr1 h2 hrel1).2.1 c q κ hh).2 ih

/-- **`frozen_guards_constant`** (MC-T8′(f) corollary, state form). -/
theorem frozen_guards_constant {σ₀ σ : St} (hr : Reachable σ₀) {pK : Nat} {VK : List Nat}
    (hvk : ∀ h ∈ VK, ∃ s, Fact.rel h pK .frozen s ∈ σ₀.F)
    (hstrict : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F → ∀ h ∈ H, h ∉ VK)
    (hs : Steps σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ VK, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧
      (Fact.guard c q g κ ∈ σ.F → g = SELF) := by
  intro c q g κ ⟨h, hV, hh⟩
  obtain ⟨s, hrel⟩ := hvk h hV
  -- every guard over `h` at σ₀ is a SELF guard (Inv-CONSENT and A0(v))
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
  exact self_guard_persists hr hrel hs hh hm

/-! ## K-runs and script runs are Model-C4.5 runs -/

theorem runC5_step {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runC mrun5 A σ κ = some (σ', outs)) : Step σ σ' := by
  rw [runC_mrun5] at h
  exact step_iff_c44.2 (C44.Acc.step_of_admC (C44.Acc.admC_of_runC h))

theorem kreachR5_steps {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {σ₀ σ : St}
    (h : KReachR mrun5 A τ pK VK σ₀ σ) : Steps σ₀ σ := by
  induction h with
  | refl => exact .refl _
  | step _ _ hr ih => exact .tail ih (runC5_step hr)

theorem runScript5_steps {A : Allocator} {slots : List (Nat × Nat × Nat)} :
    ∀ (cs : List SCommit) (σ : St) (θ θ' : Theta) (σ' : St),
    runScript mrun5 A slots σ θ cs = some (θ', σ') → Steps σ σ' := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' h
    simp only [runScript, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact .refl _
  | cons c cs ih =>
    intro σ θ θ' σ' h
    simp only [runScript] at h
    split at h
    · cases h
    split at h
    · rename_i p ops _
      split at h
      · rename_i σ1 M1 hM
        have hs : Step σ σ1 := runC5_step (κ := .mc p ops) (outs := []) (A := A)
          (by show (match mrun5 σ p ops (A.mc σ p ops) with | .ok σ' _ => some (σ', []) | _ => none) = _
              rw [hM])
        exact steps_trans (Steps.tail (.refl _) hs) (ih _ _ _ _ h)
      · cases h
    · rename_i p o args w _
      split at h
      · rename_i σ1 Z outs hI
        exact steps_trans (Steps.tail (.refl _) (.inv p o args w _ Z outs hI)) (ih _ _ _ _ h)
      · cases h
where
  steps_trans {a b c : St} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
    induction h2 with
    | refl => exact h1
    | tail _ s ih => exact .tail ih s

theorem instantiate5_steps {S : P2.Spec} {Γ : St} {K : Tmpl S} {A : Allocator} {θ : Theta} {σ₀ : St}
    (h : instantiate mrun5 Γ K A = some (θ, σ₀)) : Steps Γ σ₀ :=
  runScript5_steps K.script Γ [] θ σ₀ h

theorem reachable_of_steps {σ σ' : St} (hr : Reachable σ) (hs : Steps σ σ') : Reachable σ' :=
  reachable_iff_c44.2 (C44.reachable_steps (reachable_iff_c44.1 hr) (ss44 hs))

/-- **`frozen_guards_constant`** (MC-T8′(f) corollary, as C-4.7 states it): under A0
with τ = frozen and ν = strict, from a reachable context Γ, for every admissible
allocator's instantiation, the guards whose scope meets `V_K[θ]` are the same at every
K-reachable state as at σ₀, and all are `SELF` guards. -/
theorem frozen_guards_constant_acc {S : P2.Spec} {K : Tmpl S} {Γ : St} (hΓ : Reachable Γ)
    {A : Allocator} {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    (h0 : A0 K θ Γ σ₀ .frozen .strict) {σ : St}
    (hσ : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ K.VKθ θ, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧
      (Fact.guard c q g κ ∈ σ.F → g = SELF) :=
  frozen_guards_constant (reachable_of_steps hΓ (instantiate5_steps hI))
    (fun h hV => (h0.vk h hV).1) (fun g a b H k b0 b1 rev hm => h0.strictG rfl g a b H k b0 b1 rev hm)
    (kreachR5_steps hσ)

/-- Two K-reachable states have the same guards over `V_K[θ]`. -/
theorem frozen_guards_constant_acc₂ {S : P2.Spec} {K : Tmpl S} {Γ : St} (hΓ : Reachable Γ)
    {A : Allocator} {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    (h0 : A0 K θ Γ σ₀ .frozen .strict) {σ₁ σ₂ : St}
    (h1 : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ₁) (h2 : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ₂) :
    ∀ c q g κ, (∃ h ∈ K.VKθ θ, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ₁.F ↔ Fact.guard c q g κ ∈ σ₂.F) := fun c q g κ hk =>
  ((frozen_guards_constant_acc hΓ hI h0 h1 c q g κ hk).1).trans
    ((frozen_guards_constant_acc hΓ hI h0 h2 c q g κ hk).1).symm

/-! ## Non-vacuity -/

open Quintessence.C43.P2.KMapRun in
/-- **Non-vacuity of `frozen_guards_constant`**: `K_map`'s installed state σK is
reachable, its head `7` is frozen and owned by `p_K = 1`, σK has no `GRANT` (so A0(v)
holds for `V_K = [7]`), and the guard `T_KV` (`c = 10`, `g = SELF`) has `7` in its scope;
hence that guard is present at every state reachable from σK. -/
theorem frozen_guards_constant_nonvacuous :
    Reachable σK ∧ Fact.rel 7 1 .frozen [.str, .str] ∈ σK.F ∧
    (∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∉ σK.F) ∧
    Fact.guard 10 1 SELF (Formula.ren (substF [(MAPS, 7)]) TKV) ∈ σK.F ∧
    7 ∈ scope L0 (Formula.ren (substF [(MAPS, 7)]) TKV) ∧
    ∀ σ, Steps σK σ → Fact.guard 10 1 SELF (Formula.ren (substF [(MAPS, 7)]) TKV) ∈ σ.F := by
  have hrel : Fact.rel 7 1 .frozen [.str, .str] ∈ σK.F := by decide
  have hng : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∉ σK.F := by
    have hb : σK.F.all (fun f => match f with | .grant .. => false | _ => true) = true := by decide
    intro g a b H k b0 b1 rev hm
    have := List.all_eq_true.1 hb _ hm
    simp at this
  have hgd : Fact.guard 10 1 SELF (Formula.ren (substF [(MAPS, 7)]) TKV) ∈ σK.F := by decide
  have hsc : 7 ∈ scope L0 (Formula.ren (substF [(MAPS, 7)]) TKV) := by decide
  refine ⟨C45.Cex.σK_reachable, hrel, hng, hgd, hsc, fun σ hs => ?_⟩
  exact ((frozen_guards_constant C45.Cex.σK_reachable (pK := 1) (VK := [7])
    (fun h hh => ⟨_, by simp at hh; subst hh; exact hrel⟩)
    (fun g a b H k b0 b1 rev hm => absurd hm (hng g a b H k b0 b1 rev)) hs) 10 1 SELF _
    ⟨7, by simp, hsc⟩).1.2 hgd

end Quintessence.C47.Block
