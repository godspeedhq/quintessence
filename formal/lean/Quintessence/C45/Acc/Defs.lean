import Quintessence.C45.Alloc
import Quintessence.C44.Accommodation2.ThG

/-!
# Model-C4.5 accommodation relations with history allocators, and the per-template
# body of `AccR` (F-017)

Status: **Definitions + machine-checked transport lemmas.**

* `runCH5`-based history runs on Model-C4.5 (`runScriptH5`, `KReachHR`), with the
  resolved owner-mode exclusions evaluated at the history allocator's own choice
  (`allowedCRH`, C-4.5 S17). `AccHR` is FS-14's relation with FS-0's history-based
  allocators on Model-C4.5.
* `accHR_frozen_iff`: in frozen mode `AccHR` is F-013's `AccH` (Model-C4.4), so
  every `AccH` result of F-013/F-015 is a Model-C4.5 result.
* `AccRK`: the body of `AccR` for a fixed template (`AccR ↔ ∃ K, AccRK`, by `rfl`),
  and `accRK_frozen_iff`: frozen `AccRK mrun5` is F-015's `ThG.AccK mrunR`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C45.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc (HAllocator HAdm Hist A2On A5On)

/-! ## Frozen K-reachability on Model-C4.5 is Model-C4.4's -/

theorem kreach5_frozen_iff {A : Allocator} {pK : Nat} {VK : List Nat} {σ₀ σ : St} :
    KReachR mrun5 A .frozen pK VK σ₀ σ ↔ KReach mrunR A .frozen pK VK σ₀ σ :=
  kreachR_mrun5_iff.trans kreach_frozen_iff

theorem kreach5_frozen_eq {A : Allocator} {pK : Nat} {VK : List Nat} {σ₀ : St} :
    KReachR mrun5 A .frozen pK VK σ₀ = KReach mrunR A .frozen pK VK σ₀ :=
  funext fun _ => propext kreach5_frozen_iff

/-! ## The per-template body of `AccR` -/

/-- The body of `AccR` for a fixed template K. -/
def AccRK (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiate mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2R K θ mr A τ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4 K θ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5R K θ mr A τ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem accR_iff_accRK (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) :
    AccR mr τ κ ν Γ S ↔ ∃ K, AccRK mr τ κ ν Γ S K := Iff.rfl

/-- **Frozen `AccRK` on Model-C4.5 is F-015's `AccK` on Model-C4.4.** -/
theorem accRK_frozen_iff {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} {K : Tmpl S} :
    AccRK mrun5 .frozen κ ν Γ S K ↔ C44.ThG.AccK mrunR .frozen κ ν Γ S K := by
  unfold AccRK C44.ThG.AccK A2R A5R
  simp only [instantiate_mrun5, runC_mrun5, kreach5_frozen_eq]
  constructor
  · intro hK A hA
    obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK A hA
    exact ⟨θ, σ₀, h1, h2, h3, fun σ hσ κ σ' outs _ hr => h4 σ hσ κ σ' outs allowedCR_frozen hr, h5, h6,
      fun σ hσ κ σ' outs _ hr => h7 σ hσ κ σ' outs allowedCR_frozen hr, h8, h9, h10⟩
  · intro hK A hA
    obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK A hA
    exact ⟨θ, σ₀, h1, h2, h3, fun σ hσ κ σ' outs _ hr => h4 σ hσ κ σ' outs allowedC_frozen hr, h5, h6,
      fun σ hσ κ σ' outs _ hr => h7 σ hσ κ σ' outs allowedC_frozen hr, h8, h9, h10⟩

/-! ## History-based allocators on Model-C4.5 -/

/-- FS-11.1 instantiation under a history-based allocator, on Model-C4.5
(`metaCommitR5`). -/
def runScriptH5 (A : HAllocator) (slots : List (Nat × Nat × Nat)) :
    Hist → St → Theta → List SCommit → Option (Theta × St × Hist)
  | h, σ, θ, [] => some (θ, σ, h)
  | h, σ, θ, c :: cs =>
    if !slotsOK slots θ c.idents then none else
    match SCommit.ren (instS slots θ) c with
    | .mc p ops => match metaCommitR5 σ p ops (A.mc h σ p ops) with
      | .ok σ' M => runScriptH5 A slots (h ++ [(σ, .mc p ops)]) σ' (θ ++ [M.map some]) cs
      | _ => none
    | .inv p o args w => match invoke L0 σ p o args w (A.inv h σ p o args w) with
      | .ok σ' Z _ => runScriptH5 A slots (h ++ [(σ, .inv p o args w)]) σ'
          (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
      | _ => none

theorem runScriptH5_eq (A : HAllocator) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta),
      runScriptH5 A slots h σ θ cs = C44.Acc.runScriptH A slots h σ θ cs := by
  intro cs
  induction cs with
  | nil => intro h σ θ; rfl
  | cons c cs ih =>
    intro h σ θ
    simp only [runScriptH5, C44.Acc.runScriptH]
    split
    · rfl
    · generalize SCommit.ren (instS slots θ) c = c'
      cases c' with
      | mc p ops =>
        simp only
        refine (match_ok_eq σ p ops (A.mc h σ p ops)
          (fun σ' M => runScriptH5 A slots (h ++ [(σ, .mc p ops)]) σ' (θ ++ [M.map some]) cs) none).trans ?_
        cases metaCommitR σ p ops (A.mc h σ p ops) <;> simp only [ih]
      | inv p o args w =>
        simp only
        cases invoke L0 σ p o args w (A.inv h σ p o args w) <;> simp only [ih]

/-- Resolved owner-mode exclusions (C-4.5 S17) at the history allocator's choice. -/
def allowedCRH (τ : Mode) (pK : Nat) (VK : List Nat) (A : HAllocator) (h : Hist) (σ : St) : Commit → Prop
  | .mc p ops => τ = .frozen ∨ p ≠ pK ∨ ¬ opExcludedR VK σ ops (A.mc h σ p ops)
  | .inv .. => True

/-- K-reachable states with their histories, on Model-C4.5. -/
inductive KReachHR (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) :
    Hist → St → Prop
  | refl : KReachHR A τ pK VK h₀ σ₀ h₀ σ₀
  | step {h : Hist} {σ σ' : St} {κ : Commit} {outs : Outs} : KReachHR A τ pK VK h₀ σ₀ h σ →
      allowedCRH τ pK VK A h σ κ → runCH5 A h σ κ = some (σ', outs) →
      KReachHR A τ pK VK h₀ σ₀ (h ++ [(σ, κ)]) σ'

/-- The K-reachable states under a history allocator. -/
def reachHR (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) (σ : St) : Prop :=
  ∃ h, KReachHR A τ pK VK h₀ σ₀ h σ

/-- The commit relation of `Runs_τ` under a history allocator. -/
def stepHR (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St)
    (σ : St) (κ : Commit) (σ' : St) (outs : Outs) : Prop :=
  ∃ h, KReachHR A τ pK VK h₀ σ₀ h σ ∧ allowedCRH τ pK VK A h σ κ ∧ runCH5 A h σ κ = some (σ', outs)

/-- **FS-14 correctness relation on Model-C4.5 with FS-0's history-based
allocators** (resolved owner-mode exclusions). -/
def AccHR (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : HAllocator, HAdm A →
    ∃ θ σ₀ h₀, runScriptH5 A K.slots [] Γ [] K.script = some (θ, σ₀, h₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (reachHR A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A2On K θ (stepHR A τ K.pK (K.VKθ θ) h₀ σ₀) (reachHR A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A3 K θ ν (reachHR A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A4 K θ (reachHR A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A5On K θ (stepHR A τ K.pK (K.VKθ θ) h₀ σ₀) (reachHR A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      (κ ≠ .opaque → T1 K θ (reachHR A τ K.pK (K.VKθ θ) h₀ σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem kreachHR_frozen_iff {A : HAllocator} {pK : Nat} {VK : List Nat} {h₀ h : Hist} {σ₀ σ : St} :
    KReachHR A .frozen pK VK h₀ σ₀ h σ ↔ C44.Acc.KReachH A .frozen pK VK h₀ σ₀ h σ := by
  constructor
  · intro hk; induction hk with
    | refl => exact .refl
    | step _ _ hr ih => exact .step ih allowedC_frozen (by rw [← runCH5_eq]; exact hr)
  · intro hk; induction hk with
    | refl => exact .refl
    | step _ _ hr ih => exact .step ih (by cases ‹Commit› <;> simp [allowedCRH]) (by rw [runCH5_eq]; exact hr)

/-- **In frozen mode `AccHR` (Model-C4.5) is F-013's `AccH` (Model-C4.4).** -/
theorem accHR_frozen_iff {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccHR .frozen κ ν Γ S ↔ C44.Acc.AccH .frozen κ ν Γ S := by
  have er : ∀ A pK VK h₀ σ₀, reachHR A .frozen pK VK h₀ σ₀ =
      fun σ => ∃ h, C44.Acc.KReachH A .frozen pK VK h₀ σ₀ h σ :=
    fun _ _ _ _ _ => funext fun _ => propext ⟨fun ⟨h, hk⟩ => ⟨h, kreachHR_frozen_iff.1 hk⟩,
      fun ⟨h, hk⟩ => ⟨h, kreachHR_frozen_iff.2 hk⟩⟩
  have es : ∀ A pK VK h₀ σ₀, stepHR A .frozen pK VK h₀ σ₀ =
      fun σ κ σ' outs => allowedC .frozen pK VK σ κ ∧
        ∃ h, C44.Acc.KReachH A .frozen pK VK h₀ σ₀ h σ ∧ C44.Acc.runCH A h σ κ = some (σ', outs) := by
    intro A pK VK h₀ σ₀
    funext σ κ σ' outs
    apply propext
    constructor
    · rintro ⟨h, hk, -, hr⟩
      exact ⟨allowedC_frozen, h, kreachHR_frozen_iff.1 hk, by rw [← runCH5_eq]; exact hr⟩
    · rintro ⟨-, h, hk, hr⟩
      exact ⟨h, kreachHR_frozen_iff.2 hk, by cases κ <;> simp [allowedCRH], by rw [runCH5_eq]; exact hr⟩
  unfold AccHR C44.Acc.AccH
  simp only [er, es, runScriptH5_eq]

end Quintessence.C45.Acc
