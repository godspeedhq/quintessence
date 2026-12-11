import Quintessence.C45.Acc.AllocHist
import Quintessence.C45.Acc.Port

/-!
# `accH_acc`: FS-14's history relation implies Lean's state-based relation (F-019)

Status: **Machine-checked** (C-4.7 §4.3 item 8′, row B-ALLOC-conv; R7 T6).

* `toH A`: a state-based `Allocator` read as an FS-0 history allocator that ignores
  the history; `hadm_toH : AdmAlloc A → HAdm (toH A)`.
* Under `toH A`, the history-based script run, K-reachability and the commit relation
  of `Runs_τ` coincide with the state-based ones (`runScriptH5_toH`,
  `kreachHR_toH`, `kreachR_toH`, `reachHR_toH`, `stepHR_toH`), for **every** τ (the
  owner-mode exclusions are evaluated at the same choice).
* **`accHRK_accRK`**: for a fixed template K, the body of `AccHR` implies the body of
  `AccR mrun5` (`AccRK`), for every τ, κ, ν, Γ, S.
* **`accH_acc`**: `AccHR τ κ ν Γ S → AccR mrun5 τ κ ν Γ S`, every τ, κ, ν, Γ, S.
  With `acc_alloc_history` (F-017): **`accHR_iff_accR`**, the two relations are equal.
* Frozen and Model-C4.4 forms: `accH_acc_frozen` (`C44.Acc.AccH → AccR mrun5`),
  `accH_acc_c44` (`C44.Acc.AccH → P2.Acc mrunR`, F-013's relations).
* **MC-T10b(b), MC-T10c(b), MC-T11 transfer**: `thG_obs_H5`, `thG_obs_clean_H5`
  (Th-G with the history relation, per template), `not_accHR_cl5`, `not_accH_cl5`
  (the separator against FS-14's relation).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C47.Block

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C45
open Quintessence.C45.Acc
open Quintessence.C44.Acc (HAllocator HAdm Hist A2On A5On)

/-- A state-based allocator, read as an FS-0 history allocator that ignores the history. -/
def toH (A : Allocator) : HAllocator :=
  ⟨fun _ σ p ops => A.mc σ p ops, fun _ σ p o args w => A.inv σ p o args w⟩

theorem hadm_toH {A : Allocator} (hA : AdmAlloc A) : HAdm (toH A) :=
  ⟨fun _ σ p ops => hA.1 σ p ops, fun _ σ p o args w => hA.2 σ p o args w⟩

theorem runCH5_toH (A : Allocator) (h : Hist) (σ : St) (κ : Commit) :
    runCH5 (toH A) h σ κ = runC mrun5 A σ κ := by
  cases κ <;> rfl

theorem allowedCRH_toH (τ : Mode) (pK : Nat) (VK : List Nat) (A : Allocator) (h : Hist) (σ : St)
    (κ : Commit) : allowedCRH τ pK VK (toH A) h σ κ ↔ allowedCR τ pK VK A σ κ := by
  cases κ <;> exact Iff.rfl

/-- The history-based script run under `toH A` is the state-based one (forgetting the
history). -/
theorem runScriptH5_toH (A : Allocator) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta),
      (runScriptH5 (toH A) slots h σ θ cs).map (fun x => (x.1, x.2.1)) = runScript mrun5 A slots σ θ cs := by
  intro cs
  induction cs with
  | nil => intro h σ θ; rfl
  | cons c cs ih =>
    intro h σ θ
    simp only [runScriptH5, runScript]
    split
    · rfl
    · generalize SCommit.ren (instS slots θ) c = c'
      cases c' with
      | mc p ops =>
        show Option.map _ (match metaCommitR5 σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScriptH5 (toH A) slots (h ++ [(σ, .mc p ops)]) σ' (θ ++ [M.map some]) cs
            | _ => none) =
          (match mrun5 σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none)
        show _ = (match metaCommitR5 σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none)
        cases metaCommitR5 σ p ops (A.mc σ p ops) <;> simp only [ih, Option.map_none]
      | inv p o args w =>
        show Option.map _ (match invoke L0 σ p o args w (A.inv σ p o args w) with
            | .ok σ' Z _ => runScriptH5 (toH A) slots (h ++ [(σ, .inv p o args w)]) σ'
                (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
            | _ => none) =
          (match invoke L0 σ p o args w (A.inv σ p o args w) with
            | .ok σ' Z _ =>
              runScript mrun5 A slots σ' (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
            | _ => none)
        cases invoke L0 σ p o args w (A.inv σ p o args w) <;> simp only [ih, Option.map_none]

theorem instantiate_of_runScriptH5_toH {S : P2.Spec} {K : Tmpl S} {A : Allocator} {Γ σ₀ : St}
    {θ : Theta} {h₀ : Hist}
    (hI : runScriptH5 (toH A) K.slots [] Γ [] K.script = some (θ, σ₀, h₀)) :
    instantiate mrun5 Γ K A = some (θ, σ₀) := by
  have := runScriptH5_toH A K.slots K.script [] Γ []
  rw [hI] at this
  exact this.symm

theorem kreachHR_toH {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {h₀ h : Hist} {σ₀ σ : St}
    (hk : KReachHR (toH A) τ pK VK h₀ σ₀ h σ) : KReachR mrun5 A τ pK VK σ₀ σ := by
  induction hk with
  | refl => exact .refl
  | step _ ha hr ih =>
    exact .step ih ((allowedCRH_toH _ _ _ _ _ _ _).1 ha) (by rw [← runCH5_toH A]; exact hr)

theorem kreachR_toH {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {h₀ : Hist} {σ₀ σ : St}
    (hk : KReachR mrun5 A τ pK VK σ₀ σ) : ∃ h, KReachHR (toH A) τ pK VK h₀ σ₀ h σ := by
  induction hk with
  | refl => exact ⟨h₀, .refl⟩
  | step _ ha hr ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, .step hh ((allowedCRH_toH _ _ _ _ h _ _).2 ha) (by rw [runCH5_toH A]; exact hr)⟩

theorem reachHR_toH (A : Allocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) :
    reachHR (toH A) τ pK VK h₀ σ₀ = KReachR mrun5 A τ pK VK σ₀ :=
  funext fun _ => propext ⟨fun ⟨_, hk⟩ => kreachHR_toH hk, fun hk => kreachR_toH hk⟩

theorem stepHR_toH {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {h₀ : Hist} {σ₀ σ σ' : St}
    {κ : Commit} {outs : Outs} :
    stepHR (toH A) τ pK VK h₀ σ₀ σ κ σ' outs ↔
      KReachR mrun5 A τ pK VK σ₀ σ ∧ allowedCR τ pK VK A σ κ ∧ runC mrun5 A σ κ = some (σ', outs) := by
  constructor
  · rintro ⟨h, hk, ha, hr⟩
    exact ⟨kreachHR_toH hk, (allowedCRH_toH _ _ _ _ _ _ _).1 ha, by rw [← runCH5_toH A h]; exact hr⟩
  · rintro ⟨hk, ha, hr⟩
    obtain ⟨h, hh⟩ := kreachR_toH (h₀ := h₀) hk
    exact ⟨h, hh, (allowedCRH_toH _ _ _ _ _ _ _).2 ha, by rw [runCH5_toH A]; exact hr⟩

/-- The body of `AccHR` for a fixed template K. -/
def AccHRK (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : HAllocator, HAdm A →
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

theorem accHR_iff_accHRK (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) :
    AccHR τ κ ν Γ S ↔ ∃ K, AccHRK τ κ ν Γ S K := Iff.rfl

/-- **Per-template converse E-Alloc**: if K works for every admissible FS-0 history
allocator, it works for every admissible state-based allocator (every τ). -/
theorem accHRK_accRK {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} {K : Tmpl S}
    (hK : AccHRK τ κ ν Γ S K) : AccRK mrun5 τ κ ν Γ S K := by
  intro A hA
  obtain ⟨θ, σ₀, h₀, hI, h0, h1, h2, h3, h4, h5, hT, hS, hL⟩ := hK (toH A) (hadm_toH hA)
  rw [reachHR_toH] at h1 h2 h3 h4 h5 hT
  refine ⟨θ, σ₀, instantiate_of_runScriptH5_toH hI, h0, h1, ?_, h3, h4, ?_, hT, hS, hL⟩
  · intro σ hσ κ' σ' outs ha hr
    exact h2 σ hσ κ' σ' outs (stepHR_toH.2 ⟨hσ, ha, hr⟩)
  · intro σ hσ κ' σ' outs ha hr
    exact h5 σ hσ κ' σ' outs (stepHR_toH.2 ⟨hσ, ha, hr⟩)

/-- **`accH_acc`** (C-4.7 §1.4 E-Alloc converse, B-ALLOC-conv; R7 T6): FS-14's
relation with FS-0 history allocators implies Lean's state-based relation, on
Model-C4.5, for every τ, κ, ν, Γ, S. -/
theorem accH_acc {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccHR τ κ ν Γ S → AccR mrun5 τ κ ν Γ S := by
  rintro ⟨K, hK⟩
  exact ⟨K, accHRK_accRK hK⟩

/-- **E-Alloc, both directions**: on Model-C4.5 the state-based and the history-based
FS-14 relations coincide (`acc_alloc_history`, F-017, and `accH_acc`). -/
theorem accHR_iff_accR {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccHR τ κ ν Γ S ↔ AccR mrun5 τ κ ν Γ S :=
  ⟨accH_acc, acc_alloc_history⟩

/-- Frozen form in F-013's relation (`AccH`, Model-C4.4 history runs). -/
theorem accH_acc_frozen {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    C44.Acc.AccH .frozen κ ν Γ S → AccR mrun5 .frozen κ ν Γ S :=
  fun h => accH_acc (accHR_frozen_iff.2 h)

/-- Model-C4.4 form: F-013's `AccH .frozen ⇒ Acc mrunR .frozen`. -/
theorem accH_acc_c44 {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    C44.Acc.AccH .frozen κ ν Γ S → P2.Acc mrunR .frozen κ ν Γ S :=
  fun h => accR_frozen_iff.1 (accR_mrun5_iff.1 (accH_acc_frozen h))

/-! ## Transfers: MC-T10b(b), MC-T10c(b) -/

variable {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat}

/-- **MC-T10b(b)** (Th-G, observer half, τ = frozen) with FS-14's history relation as
the hypothesis (per template). -/
theorem thG_obs_H5 {κ : Kap} {ν : Nu} {Γ : St} (hK : AccHRK .frozen κ ν Γ S K)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : C44.ThG.KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (C44.ThG.thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obs5 (accHRK_accRK hK) hA hI hσ hP hG hΓ hF q arg hin hs ha

/-- **MC-T10b(b), clean form.** -/
theorem thG_obs_clean_H5 {κ : Kap} {ν : Nu} {Γ : St} (hK : AccHRK .frozen κ ν Γ S K)
    (hO : C44.ThG.ObsResp S)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ)
    (hF : C44.ThG.KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q ((K.alpha θ σ).ren π) (arg.map (Val.ren π))) (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obs_clean5 (accHRK_accRK hK) hO hA hI hσ hP hfix hΓ hF q arg hin hs ha

/-- **MC-T10c(b)**: the separator against FS-14's history relation (Model-C4.5). -/
theorem not_accHR_cl5 {srt : List Nat → List Nat} (hs : C44.ThG.ListFn srt) (κ : Kap) :
    ¬ AccHR .frozen κ .strict genesis (C44.ThG.SCl srt) :=
  fun h => not_acc_cl5 hs κ (accH_acc h)

/-- **MC-T10c(b)** in F-013's relation `AccH`. -/
theorem not_accH_cl5 {srt : List Nat → List Nat} (hs : C44.ThG.ListFn srt) (κ : Kap) :
    ¬ C44.Acc.AccH .frozen κ .strict genesis (C44.ThG.SCl srt) :=
  fun h => not_acc_cl5 hs κ (accH_acc_frozen h)

theorem not_accH_cl_lt5 (κ : Kap) : ¬ C44.Acc.AccH .frozen κ .strict genesis (C44.ThG.SCl C44.ThG.srtLt) :=
  not_accH_cl5 C44.ThG.listFn_lt κ

/-- Non-vacuity of `accH_acc`: its hypothesis is inhabited (F-013's `acc_kv_kmap_hist`),
and its conclusion then agrees with F-014's direct state-based proof. -/
theorem accH_acc_nonvacuous :
    AccHR .frozen .strict .strict genesis SKV ∧ AccR mrun5 .frozen .strict .strict genesis SKV :=
  ⟨accHR_frozen_iff.2 C44.Acc.acc_kv_kmap_hist, accH_acc (accHR_frozen_iff.2 C44.Acc.acc_kv_kmap_hist)⟩

end Quintessence.C47.Block
