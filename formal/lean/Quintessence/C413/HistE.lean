import Quintessence.C413.DepE
import Quintessence.C413.PersistL
import Quintessence.C412.AccEAlloc
import Quintessence.C411.AllocHist

/-!
# F-026, part 4: E-Alloc on the **L0E machine** (`accH_accE`, `acc_alloc_historyE`) and the history
# forms of the four accommodations (closes L-89)

Status: **Machine-checked.** Port of `C411/AllocHist.lean` (F-024) with `L0E` for `L0C`.

FS-14 with FS-0's **history-based** allocators, on the L0E machine:
* `HAdmE` (history allocators whose invocation choices are admissible for `invoke L0E`), `runCHE`,
  `runScriptHE`, `KReachHRE`, `reachHRE`, `stepHRE`, **`AccHRE`**;
* `AccRCW := AccRLA L0E (metaCommitRL L0E) WC.AdmAllocE`, equal to F-025's `C412.AccRCE`
  (`accRCW_eq`, through `C412.AccRCE_eq`/`WC.admAllocE_eq`);
* **`accH_accE : AccHRE → AccRCW`** (`toH` route), **`acc_alloc_historyE : AccRCW → AccHRE`**
  (realisation route, core lemma **`realiseE`**, `invoke_zf_congrE`), **`accHRE_iff_accRCW`**;
* history forms **`acc_kv_kmap_histE`**, `acc_tb_histE`, `acc_gr_histE`, `acc_tr_histE` (from
  F-025's `acc_kv_kmapE`, `acc_tbE`, `acc_grE`, `acc_trE`);
* non-vacuity: `hadmE_toH_A0`, `acc_kv_kmap_histE_nonvacuous`.

The logic enters only through `invoke_ok_allocE`, `invoke_zf_congrE` (now via `DepE.invoke_coreE`:
step 9 with the corrected cost reads the allocator only through `Tof`), `mcE_ok_M` and the class.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C413.HistE

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48
open Quintessence.C44.Acc (HAllocator Hist A2On A5On)
open Quintessence.C45 (allowedCR Ch)
open Quintessence.C45.Acc (allowedCRH)
open Quintessence.C49 (metaCommitRL runCL runScriptL instantiateL KReachRL A2RL A3L A4L A5RL)
open Quintessence.C412.E (Step Steps)
open Quintessence.C411 (AccRLA Alloc0C)
open Quintessence.C412 (L0E)
open Quintessence.C412.WC (AdmAllocE)

abbrev mrE : MRun := metaCommitRL L0E

/-- FS-14 on the L0E machine over the class read with `invoke L0E` (`= C412.AccRCE`, `accRCW_eq`). -/
abbrev AccRCW : Mode → Kap → Nu → St → P2.Spec → Prop := AccRLA L0E mrE AdmAllocE

theorem accRCW_eq : AccRCW = Quintessence.C412.AccRCE := Quintessence.C412.AccRCE_eq.symm

theorem admAllocE_A0 : AdmAllocE Alloc0C := (Quintessence.C412.WC.admAllocE_iff _).2 Quintessence.C411.admAllocC_A0C

/-! ## Invocation lemmas over `L0E` -/

theorem invoke_ok_allocE {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    σ'.alloc = σ.alloc ++ Quintessence.C411.Dep.zsOf code p args w zf σ.F ∧
      admissible L0C σ (litsI o args w) (Quintessence.C411.Dep.zsOf code p args w zf σ.F) = true := by
  have hc := DepE.invoke_coreE code p o args w zf σ hop
  rw [h] at hc
  refine ⟨(Quintessence.C45.core9_ok hc.symm).1, ?_⟩
  cases hfr : admissible L0C σ (litsI o args w) (Quintessence.C411.Dep.zsOf code p args w zf σ.F)
  · exfalso
    rw [hfr] at hc
    unfold core9 at hc
    repeat' split at hc
    all_goals first | (cases hc; done) | simp_all
  · rfl

theorem zsOf_eqE (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (F : List FactL) :
    Quintessence.C411.Dep.zsOf code p args w zf F = (Quintessence.C411.Dep.Tof code p args w F).map zf := by
  simp [Quintessence.C411.Dep.zsOf, Quintessence.C411.Dep.Zof]

theorem invoke_zf_congrE {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf zf' : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : ∀ e ∈ Quintessence.C411.Dep.Tof code p args w σ.F, zf e = zf' e) :
    invoke L0E σ p o args w zf = invoke L0E σ p o args w zf' := by
  have hZ : Quintessence.C411.Dep.Zof code p args w zf σ.F = Quintessence.C411.Dep.Zof code p args w zf' σ.F := by
    unfold Quintessence.C411.Dep.Zof; exact List.map_congr_left (fun e he => by rw [h e he])
  have hzs : Quintessence.C411.Dep.zsOf code p args w zf σ.F = Quintessence.C411.Dep.zsOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.zsOf; rw [hZ]
  have hP1 : Quintessence.C411.Dep.P1of code p args w zf σ.F = Quintessence.C411.Dep.P1of code p args w zf' σ.F := by unfold Quintessence.C411.Dep.P1of; rw [hZ]
  have hdel : Quintessence.C411.Dep.delOf code p args w zf σ.F = Quintessence.C411.Dep.delOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.delOf; rw [hP1]
  have hins : Quintessence.C411.Dep.insOf code p args w zf σ.F = Quintessence.C411.Dep.insOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.insOf; rw [hP1]
  have hFp : Quintessence.C411.Dep.FpOf code p args w zf σ.F = Quintessence.C411.Dep.FpOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.FpOf; rw [hdel, hins]
  have hdm : Quintessence.C411.Dep.dmOf code p args w zf σ.F = Quintessence.C411.Dep.dmOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.dmOf; rw [hFp]
  have hdp : Quintessence.C411.Dep.dpOf code p args w zf σ.F = Quintessence.C411.Dep.dpOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.dpOf; rw [hFp]
  have hH : Quintessence.C411.Dep.HOf code p o args w zf σ.F = Quintessence.C411.Dep.HOf code p o args w zf' σ.F := by unfold Quintessence.C411.Dep.HOf; rw [hdm, hdp]
  have hI : Quintessence.C411.Dep.IOf code p args w zf σ.F = Quintessence.C411.Dep.IOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.IOf; rw [hdp, hzs]
  have hB : DepE.BOfE code p o args w zf σ.F = DepE.BOfE code p o args w zf' σ.F := by unfold DepE.BOfE; rw [hFp, hdm, hdp]
  have hV : DepE.VOfE code p o args w zf σ.F = DepE.VOfE code p o args w zf' σ.F := by unfold DepE.VOfE; rw [hFp, hdm, hdp]
  have ho : Quintessence.C411.Dep.outsOf code p args w zf σ.F = Quintessence.C411.Dep.outsOf code p args w zf' σ.F := by unfold Quintessence.C411.Dep.outsOf; rw [hFp, hP1]
  rw [DepE.invoke_coreE code p o args w zf σ hop, DepE.invoke_coreE code p o args w zf' σ hop, hzs, hH, hI, hB, hV,
    hFp, hZ, ho]

theorem mcE_ok_M {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (hm : mrE σ p ops M = .ok σ' M') : M' = M :=
  by obtain ⟨_, _, _, h, _⟩ := Quintessence.C412.E.metaCommitR_ok hm; exact h

/-! ## History allocators on the corrected machine -/

def HAdmE (A : HAllocator) : Prop :=
  (∀ h σ p ops, admissibleMR σ ops (A.mc h σ p ops) = true) ∧
  ∀ h σ p o args w, invoke L0E σ p o args w (A.inv h σ p o args w) ≠ .inadmissible

def runCHE (A : HAllocator) (h : Hist) (σ : St) : Commit → Option (St × Outs)
  | .inv p o args w => match invoke L0E σ p o args w (A.inv h σ p o args w) with
    | .ok σ' _ outs => some (σ', outs)
    | _ => none
  | .mc p ops => match mrE σ p ops (A.mc h σ p ops) with
    | .ok σ' _ => some (σ', [])
    | _ => none

def runScriptHE (A : HAllocator) (slots : List (Nat × Nat × Nat)) :
    Hist → St → Theta → List SCommit → Option (Theta × St × Hist)
  | h, σ, θ, [] => some (θ, σ, h)
  | h, σ, θ, c :: cs =>
    if !slotsOK slots θ c.idents then none else
    match SCommit.ren (instS slots θ) c with
    | .mc p ops => match mrE σ p ops (A.mc h σ p ops) with
      | .ok σ' M => runScriptHE A slots (h ++ [(σ, .mc p ops)]) σ' (θ ++ [M.map some]) cs
      | _ => none
    | .inv p o args w => match invoke L0E σ p o args w (A.inv h σ p o args w) with
      | .ok σ' Z _ => runScriptHE A slots (h ++ [(σ, .inv p o args w)]) σ'
          (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
      | _ => none

inductive KReachHRE (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) :
    Hist → St → Prop
  | refl : KReachHRE A τ pK VK h₀ σ₀ h₀ σ₀
  | step {h : Hist} {σ σ' : St} {κ : Commit} {outs : Outs} : KReachHRE A τ pK VK h₀ σ₀ h σ →
      allowedCRH τ pK VK A h σ κ → runCHE A h σ κ = some (σ', outs) →
      KReachHRE A τ pK VK h₀ σ₀ (h ++ [(σ, κ)]) σ'

def reachHRE (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) (σ : St) : Prop :=
  ∃ h, KReachHRE A τ pK VK h₀ σ₀ h σ

def stepHRE (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St)
    (σ : St) (κ : Commit) (σ' : St) (outs : Outs) : Prop :=
  ∃ h, KReachHRE A τ pK VK h₀ σ₀ h σ ∧ allowedCRH τ pK VK A h σ κ ∧ runCHE A h σ κ = some (σ', outs)

/-- The body of `AccHRE` for a fixed template. -/
def AccHRKE (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : HAllocator, HAdmE A →
    ∃ θ σ₀ h₀, runScriptHE A K.slots [] Γ [] K.script = some (θ, σ₀, h₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (reachHRE A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A2On K θ (stepHRE A τ K.pK (K.VKθ θ) h₀ σ₀) (reachHRE A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A3L K L0E θ ν (reachHRE A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A4L K L0E θ (reachHRE A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      A5On K θ (stepHRE A τ K.pK (K.VKθ θ) h₀ σ₀) (reachHRE A τ K.pK (K.VKθ θ) h₀ σ₀) ∧
      (κ ≠ .opaque → T1 K θ (reachHRE A τ K.pK (K.VKθ θ) h₀ σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

/-- **FS-14 on the corrected machine with FS-0's history-based allocators.** -/
def AccHRE (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, AccHRKE τ κ ν Γ S K

/-- The body of `AccRCW` for a fixed template. -/
def AccRKE (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : Allocator, AdmAllocE A →
    ∃ θ σ₀, instantiateL L0E mrE Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L0E θ mrE A τ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L0E θ ν (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L0E θ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L0E θ mrE A τ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem accRCW_iff (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) :
    AccRCW τ κ ν Γ S ↔ ∃ K, AccRKE τ κ ν Γ S K := Iff.rfl

/-! ## `accH_accE` (the `toH` route) -/

open Quintessence.C47.Block (toH allowedCRH_toH)

theorem hadmE_toH {A : Allocator} (hA : AdmAllocE A) : HAdmE (toH A) :=
  ⟨fun _ σ p ops => hA.1 σ p ops, fun _ σ p o args w => hA.2 σ p o args w⟩

/-- Non-vacuity: an `HAdmE` history allocator exists. -/
theorem hadmE_toH_A0 : HAdmE (toH Alloc0C) := hadmE_toH admAllocE_A0

theorem runCHE_toH (A : Allocator) (h : Hist) (σ : St) (κ : Commit) :
    runCHE (toH A) h σ κ = runCL L0E mrE A σ κ := by
  cases κ <;> rfl

theorem runScriptHE_toH (A : Allocator) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta),
      (runScriptHE (toH A) slots h σ θ cs).map (fun x => (x.1, x.2.1)) = runScriptL L0E mrE A slots σ θ cs := by
  intro cs
  induction cs with
  | nil => intro h σ θ; rfl
  | cons c cs ih =>
    intro h σ θ
    simp only [runScriptHE, runScriptL]
    split
    · rfl
    · generalize SCommit.ren (instS slots θ) c = c'
      cases c' with
      | mc p ops =>
        show Option.map _ (match mrE σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScriptHE (toH A) slots (h ++ [(σ, .mc p ops)]) σ' (θ ++ [M.map some]) cs
            | _ => none) =
          (match mrE σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScriptL L0E mrE A slots σ' (θ ++ [M.map some]) cs | _ => none)
        cases mrE σ p ops (A.mc σ p ops) <;> simp only [ih, Option.map_none]
      | inv p o args w =>
        show Option.map _ (match invoke L0E σ p o args w (A.inv σ p o args w) with
            | .ok σ' Z _ => runScriptHE (toH A) slots (h ++ [(σ, .inv p o args w)]) σ'
                (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
            | _ => none) =
          (match invoke L0E σ p o args w (A.inv σ p o args w) with
            | .ok σ' Z _ =>
              runScriptL L0E mrE A slots σ' (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
            | _ => none)
        cases invoke L0E σ p o args w (A.inv σ p o args w) <;> simp only [ih, Option.map_none]

theorem instantiate_of_runScriptHE_toH {S : P2.Spec} {K : Tmpl S} {A : Allocator} {Γ σ₀ : St}
    {θ : Theta} {h₀ : Hist}
    (hI : runScriptHE (toH A) K.slots [] Γ [] K.script = some (θ, σ₀, h₀)) :
    instantiateL L0E mrE Γ K A = some (θ, σ₀) := by
  have := runScriptHE_toH A K.slots K.script [] Γ []
  rw [hI] at this
  exact this.symm

theorem kreachHRE_toH {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {h₀ h : Hist} {σ₀ σ : St}
    (hk : KReachHRE (toH A) τ pK VK h₀ σ₀ h σ) : KReachRL L0E mrE A τ pK VK σ₀ σ := by
  induction hk with
  | refl => exact .refl
  | step _ ha hr ih =>
    exact .step ih ((allowedCRH_toH _ _ _ _ _ _ _).1 ha) (by rw [← runCHE_toH A]; exact hr)

theorem kreachRE_toH {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {h₀ : Hist} {σ₀ σ : St}
    (hk : KReachRL L0E mrE A τ pK VK σ₀ σ) : ∃ h, KReachHRE (toH A) τ pK VK h₀ σ₀ h σ := by
  induction hk with
  | refl => exact ⟨h₀, .refl⟩
  | step _ ha hr ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, .step hh ((allowedCRH_toH _ _ _ _ h _ _).2 ha) (by rw [runCHE_toH A]; exact hr)⟩

theorem reachHRE_toH (A : Allocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) :
    reachHRE (toH A) τ pK VK h₀ σ₀ = KReachRL L0E mrE A τ pK VK σ₀ :=
  funext fun _ => propext ⟨fun ⟨_, hk⟩ => kreachHRE_toH hk, fun hk => kreachRE_toH hk⟩

theorem stepHRE_toH {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {h₀ : Hist} {σ₀ σ σ' : St}
    {κ : Commit} {outs : Outs} :
    stepHRE (toH A) τ pK VK h₀ σ₀ σ κ σ' outs ↔
      KReachRL L0E mrE A τ pK VK σ₀ σ ∧ allowedCR τ pK VK A σ κ ∧ runCL L0E mrE A σ κ = some (σ', outs) := by
  constructor
  · rintro ⟨h, hk, ha, hr⟩
    exact ⟨kreachHRE_toH hk, (allowedCRH_toH _ _ _ _ _ _ _).1 ha, by rw [← runCHE_toH A h]; exact hr⟩
  · rintro ⟨hk, ha, hr⟩
    obtain ⟨h, hh⟩ := kreachRE_toH (h₀ := h₀) hk
    exact ⟨h, hh, (allowedCRH_toH _ _ _ _ _ _ _).2 ha, by rw [runCHE_toH A]; exact hr⟩

theorem accHRKE_accRKE {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} {K : Tmpl S}
    (hK : AccHRKE τ κ ν Γ S K) : AccRKE τ κ ν Γ S K := by
  intro A hA
  obtain ⟨θ, σ₀, h₀, hI, h0, h1, h2, h3, h4, h5, hT, hS, hL⟩ := hK (toH A) (hadmE_toH hA)
  rw [reachHRE_toH] at h1 h2 h3 h4 h5 hT
  refine ⟨θ, σ₀, instantiate_of_runScriptHE_toH hI, h0, h1, ?_, h3, h4, ?_, hT, hS, hL⟩
  · intro σ hσ κ' σ' outs ha hr
    exact h2 σ hσ κ' σ' outs (stepHRE_toH.2 ⟨hσ, ha, hr⟩)
  · intro σ hσ κ' σ' outs ha hr
    exact h5 σ hσ κ' σ' outs (stepHRE_toH.2 ⟨hσ, ha, hr⟩)

/-- **`accH_accE`** (E-Alloc converse on the corrected machine). -/
theorem accH_accE {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccHRE τ κ ν Γ S → AccRCW τ κ ν Γ S := by
  rintro ⟨K, hK⟩
  exact ⟨K, accHRKE_accRKE hK⟩

/-! ## Events and their realisation (corrected machine) -/

abbrev Ev := St × Commit × Ch

def Realises (A : Allocator) : Ev → Prop
  | (σ, .inv p o args w, .inv zf) => invoke L0E σ p o args w (A.inv σ p o args w) = invoke L0E σ p o args w zf
  | (σ, .mc p ops, .mc M) => A.mc σ p ops = M
  | _ => True

def AdmEv : Ev → Prop
  | (σ, .inv p o args w, .inv zf) => invoke L0E σ p o args w zf ≠ .inadmissible
  | (σ, .mc _ ops, .mc M) => admissibleMR σ ops M = true
  | _ => False

def runWith (σ : St) : Commit → Ch → Option St
  | .inv p o args w, .inv zf => match invoke L0E σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops, .mc M => if admissibleMR σ ops M = true then
      (match mrE σ p ops M with
        | .ok σ' _ => some σ'
        | _ => none)
    else none
  | _, _ => none

inductive Chain : St → List Ev → St → Prop
  | nil (σ : St) : Chain σ [] σ
  | cons {σ σ1 σf : St} {κ : Commit} {c : Ch} {l : List Ev} :
      runWith σ κ c = some σ1 → Chain σ1 l σf → Chain σ ((σ, κ, c) :: l) σf

theorem Chain.append {a b c : St} {l1 l2 : List Ev} (h1 : Chain a l1 b) (h2 : Chain b l2 c) :
    Chain a (l1 ++ l2) c := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr (ih h2)

theorem runWith_step {σ σ1 : St} {κ : Commit} {c : Ch} (h : runWith σ κ c = some σ1) : Step σ σ1 := by
  cases κ with
  | inv p o args w =>
    cases c with
    | mc => simp [runWith] at h
    | inv zf =>
      simp only [runWith] at h
      split at h
      · rename_i hi; cases h; exact .inv p o args w _ _ _ hi
      · cases h
  | mc p ops =>
    cases c with
    | inv => simp [runWith] at h
    | mc M =>
      simp only [runWith] at h
      split at h
      · split at h
        · rename_i hm; cases h; have := mcE_ok_M hm; subst this; exact .mc p ops _ hm
        · cases h
      · cases h

theorem Chain.steps {σ σf : St} {l : List Ev} (h : Chain σ l σf) :
    (∀ e ∈ l, Steps σ e.1) ∧ Steps σ σf := by
  induction h with
  | nil σ => exact ⟨fun e he => by simp at he, .refl _⟩
  | @cons σ σ1 σf κ c l hr _ ih =>
    have s1 : Steps σ σ1 := .single (runWith_step hr)
    refine ⟨fun e he => ?_, s1.trans ih.2⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .refl _
    · exact s1.trans (ih.1 e he)

theorem realises_congr {A A' : Allocator} {e : Ev} (h1 : A.mc e.1 = A'.mc e.1) (h2 : A.inv e.1 = A'.inv e.1)
    (h : Realises A' e) : Realises A e := by
  obtain ⟨σ, κ, c⟩ := e
  cases κ with
  | inv p o args w =>
    cases c with
    | inv zf => simp only [Realises] at h ⊢; rw [h2]; exact h
    | mc => trivial
  | mc p ops =>
    cases c with
    | mc M => simp only [Realises] at h ⊢; rw [h1]; exact h
    | inv => trivial

open Classical in
noncomputable def overrideAt (A : Allocator) (σ : St) : Commit → Ch → Allocator
  | .inv p o args w, .inv zf =>
    { mc := A.mc
      inv := fun s p' o' args' w' => if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf
        else A.inv s p' o' args' w' }
  | .mc p ops, .mc M =>
    { mc := fun s p' ops' => if s = σ ∧ p' = p ∧ ops' = ops then M else A.mc s p' ops'
      inv := A.inv }
  | _, _ => A

open Classical in
theorem overrideAt_away {A : Allocator} {σ s : St} (κ : Commit) (c : Ch) (hs : s ≠ σ) :
    (overrideAt A σ κ c).mc s = A.mc s ∧ (overrideAt A σ κ c).inv s = A.inv s := by
  cases κ <;> cases c <;> simp only [overrideAt] <;> refine ⟨?_, ?_⟩ <;> (try rfl) <;> funext <;>
    simp [hs]

open Classical in
theorem overrideAt_adm {A : Allocator} (hA : AdmAllocE A) {e : Ev} (he : AdmEv e) :
    AdmAllocE (overrideAt A e.1 e.2.1 e.2.2) := by
  obtain ⟨σ, κ, c⟩ := e
  cases κ with
  | inv p o args w =>
    cases c with
    | inv zf =>
      refine ⟨hA.1, fun s p' o' args' w' => ?_⟩
      show invoke L0E s p' o' args' w' (if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf
        else A.inv s p' o' args' w') ≠ .inadmissible
      split
      · rename_i hh; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh; exact he
      · exact hA.2 s p' o' args' w'
    | mc => exact he.elim
  | mc p ops =>
    cases c with
    | mc M =>
      refine ⟨fun s p' ops' => ?_, hA.2⟩
      show admissibleMR s ops' (if s = σ ∧ p' = p ∧ ops' = ops then M else A.mc s p' ops') = true
      split
      · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact he
      · exact hA.1 s p' ops'
    | inv => exact he.elim

open Classical in
theorem overrideAt_realises (A : Allocator) (e : Ev) : Realises (overrideAt A e.1 e.2.1 e.2.2) e := by
  obtain ⟨σ, κ, c⟩ := e
  cases κ with
  | inv p o args w =>
    cases c with
    | inv zf =>
      show invoke L0E σ p o args w (if σ = σ ∧ p = p ∧ o = o ∧ args = args ∧ w = w then zf
        else A.inv σ p o args w) = _
      rw [if_pos ⟨rfl, rfl, rfl, rfl, rfl⟩]
    | mc => trivial
  | mc p ops =>
    cases c with
    | mc M =>
      show (if σ = σ ∧ p = p ∧ ops = ops then M else A.mc σ p ops) = M
      rw [if_pos ⟨rfl, rfl, rfl⟩]
    | inv => trivial

/-- **Realisation** on the corrected machine. -/
theorem realiseE {σ σf : St} {l : List Ev} (h : Chain σ l σf) (Ab : Allocator) (hAb : AdmAllocE Ab) :
    ∃ A, AdmAllocE A ∧ (∀ e ∈ l, Realises A e) ∧ A.mc σf = Ab.mc σf ∧ A.inv σf = Ab.inv σf := by
  induction h with
  | nil σ => exact ⟨Ab, hAb, fun e he => by simp at he, rfl, rfl⟩
  | @cons σ σ1 σf κ c l hrun hch ih =>
    obtain ⟨A', hA', hR', hf1, hf2⟩ := ih
    have hst := hch.steps
    have away : ∀ z, z ∉ σ.alloc → z ∈ σ1.alloc → ∀ (A : Allocator),
        (∀ s, s ≠ σ → A.mc s = A'.mc s ∧ A.inv s = A'.inv s) →
        (∀ e ∈ l, Realises A e) ∧ A.mc σf = Ab.mc σf ∧ A.inv σf = Ab.inv σf := by
      intro z hz hz1 A hA
      have hne : ∀ s, Steps σ1 s → s ≠ σ := fun s hs e =>
        hz (e ▸ Quintessence.C413.PersistL.stepsL_alloc_mono hs z hz1)
      refine ⟨fun e he => ?_, ?_, ?_⟩
      · obtain ⟨a1, a2⟩ := hA e.1 (hne _ (hst.1 e he))
        exact realises_congr a1 a2 (hR' e he)
      · rw [(hA σf (hne _ hst.2)).1, hf1]
      · rw [(hA σf (hne _ hst.2)).2, hf2]
    cases κ with
    | inv p o args w =>
      cases c with
      | mc M => simp [runWith] at hrun
      | inv zf =>
        simp only [runWith] at hrun
        split at hrun
        · rename_i σ1' Z outs hi
          cases hrun
          cases hop : findOp σ.F o with
          | none =>
            have : invoke L0E σ p o args w zf = .unknown := by unfold invoke; rw [hop]
            rw [this] at hi; cases hi
          | some code =>
            obtain ⟨hal, hadm⟩ := invoke_ok_allocE hop hi
            by_cases hT : Quintessence.C411.Dep.Tof code p args w σ.F = []
            · refine ⟨A', hA', fun e he => ?_, hf1, hf2⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact invoke_zf_congrE hop (fun e he => by rw [hT] at he; cases he)
              · exact hR' e he
            · obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hT
              have hz0 : zf e0 ∈ Quintessence.C411.Dep.zsOf code p args w zf σ.F := by
                rw [zsOf_eqE]; exact List.mem_map.2 ⟨e0, he0, rfl⟩
              have hzn : zf e0 ∉ σ.alloc := ((admissible_iff.1 hadm).2 _ hz0).1
              have hz1 : zf e0 ∈ σ1.alloc := by rw [hal]; exact List.mem_append_right _ hz0
              let A := overrideAt A' σ (.inv p o args w) (.inv zf)
              have hadmE : AdmEv (σ, .inv p o args w, .inv zf) := by
                show invoke L0E σ p o args w zf ≠ .inadmissible; rw [hi]; intro h; cases h
              obtain ⟨h1, h2, h3⟩ := away (zf e0) hzn hz1 A (fun s hs => overrideAt_away _ _ hs)
              refine ⟨A, overrideAt_adm hA' hadmE, fun e he => ?_, h2, h3⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact overrideAt_realises A' (σ, .inv p o args w, .inv zf)
              · exact h1 e he
        · cases hrun
    | mc p ops =>
      cases c with
      | inv zf => simp [runWith] at hrun
      | mc M =>
        simp only [runWith] at hrun
        split at hrun
        · rename_i hadm
          split at hrun
          · rename_i σ1' M' hm
            cases hrun
            have hMM : M' = M := mcE_ok_M hm
            subst hMM
            by_cases hM : M' = []
            · subst hM
              have hlen := (admissibleMR_iff.1 hadm).2
              have hA'0 : A'.mc σ p ops = [] := by
                have := (admissibleMR_iff.1 (hA'.1 σ p ops)).2
                rw [← hlen] at this
                exact List.eq_nil_of_length_eq_zero (by simpa using this)
              refine ⟨A', hA', fun e he => ?_, hf1, hf2⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact hA'0
              · exact hR' e he
            · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hM
              obtain ⟨hzn, hz1⟩ := (Quintessence.C413.PersistL.minted_once_metaL hm).2 z hz
              let A := overrideAt A' σ (.mc p ops) (.mc M')
              obtain ⟨h1, h2, h3⟩ := away z hzn hz1 A (fun s hs => overrideAt_away _ _ hs)
              refine ⟨A, overrideAt_adm hA' (e := (σ, .mc p ops, .mc M')) hadm, fun e he => ?_, h2, h3⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact overrideAt_realises A' (σ, .mc p ops, .mc M')
              · exact h1 e he
          · cases hrun
        · cases hrun

/-! ## History allocators: their choices as events -/

def chOf (A : HAllocator) (h : Hist) (σ : St) : Commit → Ch
  | .inv p o args w => .inv (A.inv h σ p o args w)
  | .mc p ops => .mc (A.mc h σ p ops)

theorem admEv_chOf {A : HAllocator} (hA : HAdmE A) (h : Hist) (σ : St) (κ : Commit) :
    AdmEv (σ, κ, chOf A h σ κ) := by
  cases κ with
  | inv p o args w => exact hA.2 h σ p o args w
  | mc p ops => exact hA.1 h σ p ops

theorem runWith_of_runCHE {A : HAllocator} (hA : HAdmE A) {h : Hist} {σ σ' : St} {κ : Commit} {outs : Outs}
    (hr : runCHE A h σ κ = some (σ', outs)) : runWith σ κ (chOf A h σ κ) = some σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runCHE] at hr
    simp only [runWith, chOf]
    split at hr
    · rename_i σ1 Z o1 hi; cases hr; simp [hi]
    · cases hr
  | mc p ops =>
    simp only [runCHE] at hr
    simp only [runWith, chOf, hA.1 h σ p ops, ↓reduceIte]
    split at hr
    · rename_i σ1 M hi; cases hr; simp [hi]
    · cases hr

theorem runC_of_realises {A : Allocator} {Ah : HAllocator} {h : Hist} {σ : St} {κ : Commit}
    (hR : Realises A (σ, κ, chOf Ah h σ κ)) : runCL L0E mrE A σ κ = runCHE Ah h σ κ := by
  cases κ with
  | inv p o args w =>
    simp only [Realises, chOf] at hR
    show (match invoke L0E σ p o args w (A.inv σ p o args w) with
      | .ok σ' _ outs => some (σ', outs) | _ => none) = _
    rw [hR]; rfl
  | mc p ops =>
    simp only [Realises, chOf] at hR
    show (match mrE σ p ops (A.mc σ p ops) with
      | .ok σ' _ => some (σ', []) | _ => none) = _
    rw [hR]; rfl

theorem allowedCR_of_realises {A : Allocator} {Ah : HAllocator} {h : Hist} {σ : St} {κ : Commit}
    {τ : Mode} {pK : Nat} {VK : List Nat}
    (hR : Realises A (σ, κ, chOf Ah h σ κ)) (hal : allowedCRH τ pK VK Ah h σ κ) : allowedCR τ pK VK A σ κ := by
  cases κ with
  | inv => trivial
  | mc p ops =>
    simp only [Realises, chOf] at hR
    simp only [allowedCRH] at hal
    simp only [allowedCR, hR]
    exact hal

theorem kreachHRE_chain {Ah : HAllocator} (hAh : HAdmE Ah) {τ : Mode} {pK : Nat} {VK : List Nat}
    {h₀ h : Hist} {σ₀ σ : St} (hk : KReachHRE Ah τ pK VK h₀ σ₀ h σ) :
    ∃ evs, Chain σ₀ evs σ ∧ ∀ A, (∀ e ∈ evs, Realises A e) → KReachRL L0E mrE A τ pK VK σ₀ σ := by
  induction hk with
  | refl => exact ⟨[], .nil _, fun A _ => .refl⟩
  | @step h σ σ' κ outs _ hal hr ih =>
    obtain ⟨evs, hch, hK⟩ := ih
    refine ⟨evs ++ [(σ, κ, chOf Ah h σ κ)], hch.append (.cons (runWith_of_runCHE hAh hr) (.nil _)), fun A hA => ?_⟩
    have hRe : Realises A (σ, κ, chOf Ah h σ κ) := hA _ (List.mem_append_right _ (List.mem_singleton_self _))
    exact .step (hK A (fun e he => hA e (List.mem_append_left _ he))) (allowedCR_of_realises hRe hal)
      (by rw [runC_of_realises hRe]; exact hr)

theorem script_someE {Ah : HAllocator} (hAh : HAdmE Ah) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta) {θ' : Theta} {σ' : St} {h' : Hist},
      runScriptHE Ah slots h σ θ cs = some (θ', σ', h') →
      ∃ evs, Chain σ evs σ' ∧ ∀ A, (∀ e ∈ evs, Realises A e) → runScriptL L0E mrE A slots σ θ cs = some (θ', σ') := by
  intro cs
  induction cs with
  | nil =>
    intro h σ θ θ' σ' h' hr
    simp only [runScriptHE, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨[], .nil _, fun A _ => rfl⟩
  | cons c cs ih =>
    intro h σ θ θ' σ' h' hr
    simp only [runScriptHE] at hr
    split at hr
    · cases hr
    · rename_i hsl
      generalize hc : SCommit.ren (instS slots θ) c = c' at hr
      cases c' with
      | mc p ops =>
        simp only at hr
        split at hr
        · rename_i σ1 M hm
          obtain ⟨evs, hch, hA⟩ := ih _ _ _ hr
          have hrw : runWith σ (.mc p ops) (.mc (Ah.mc h σ p ops)) = some σ1 := by
            simp only [runWith, hAh.1 h σ p ops, ↓reduceIte, hm]
          refine ⟨(σ, .mc p ops, .mc (Ah.mc h σ p ops)) :: evs, .cons hrw hch, fun A hR => ?_⟩
          have h0 : A.mc σ p ops = Ah.mc h σ p ops := hR _ List.mem_cons_self
          simp only [runScriptL, hsl, ↓reduceIte, hc]
          show (match mrE σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScriptL L0E mrE A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [h0, hm]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he))
        · cases hr
      | inv p o args w =>
        simp only at hr
        split at hr
        · rename_i σ1 Z outs hi
          obtain ⟨evs, hch, hA⟩ := ih _ _ _ hr
          have hrw : runWith σ (.inv p o args w) (.inv (Ah.inv h σ p o args w)) = some σ1 := by
            simp only [runWith, hi]
          refine ⟨(σ, .inv p o args w, .inv (Ah.inv h σ p o args w)) :: evs, .cons hrw hch, fun A hR => ?_⟩
          have h0 : invoke L0E σ p o args w (A.inv σ p o args w) = invoke L0E σ p o args w (Ah.inv h σ p o args w) :=
            hR _ List.mem_cons_self
          simp only [runScriptL, hsl, ↓reduceIte, hc]
          rw [h0, hi]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he))
        · cases hr

theorem script_noneE {Ah : HAllocator} (hAh : HAdmE Ah) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta),
      runScriptHE Ah slots h σ θ cs = none →
      ∃ evs σf, Chain σ evs σf ∧ ∃ ex : Option (Commit × Ch), (∀ x ∈ ex, AdmEv (σf, x.1, x.2)) ∧
        ∀ A, (∀ e ∈ evs, Realises A e) → (∀ x ∈ ex, Realises A (σf, x.1, x.2)) →
          runScriptL L0E mrE A slots σ θ cs = none := by
  intro cs
  induction cs with
  | nil => intro h σ θ hr; cases hr
  | cons c cs ih =>
    intro h σ θ hr
    simp only [runScriptHE] at hr
    by_cases hsl : (!slotsOK slots θ c.idents) = true
    · refine ⟨[], σ, .nil _, none, fun x hx => by simp at hx, fun A _ _ => ?_⟩
      simp only [runScriptL, hsl, ↓reduceIte]
    · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hr
      generalize hc : SCommit.ren (instS slots θ) c = c' at hr
      cases c' with
      | mc p ops =>
        simp only at hr
        cases hm : mrE σ p ops (Ah.mc h σ p ops) with
        | ok σ1 M =>
          rw [hm] at hr
          simp only at hr
          obtain ⟨evs, σf, hch, ex, hex, hA⟩ := ih _ _ _ hr
          have hrw : runWith σ (.mc p ops) (.mc (Ah.mc h σ p ops)) = some σ1 := by
            simp only [runWith, hAh.1 h σ p ops, ↓reduceIte, hm]
          refine ⟨(σ, .mc p ops, .mc (Ah.mc h σ p ops)) :: evs, σf, .cons hrw hch, ex, hex, fun A hR hX => ?_⟩
          have h0 : A.mc σ p ops = Ah.mc h σ p ops := hR _ List.mem_cons_self
          simp only [runScriptL, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          show (match mrE σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScriptL L0E mrE A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [h0, hm]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he)) hX
        | _ =>
          refine ⟨[], σ, .nil _, some (.mc p ops, .mc (Ah.mc h σ p ops)),
            fun x hx => by simp at hx; subst hx; exact hAh.1 h σ p ops, fun A _ hX => ?_⟩
          have h0 : A.mc σ p ops = Ah.mc h σ p ops := hX _ rfl
          simp only [runScriptL, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          show (match mrE σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScriptL L0E mrE A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [h0, hm]
      | inv p o args w =>
        simp only at hr
        cases hi : invoke L0E σ p o args w (Ah.inv h σ p o args w) with
        | ok σ1 Z outs =>
          rw [hi] at hr
          simp only at hr
          obtain ⟨evs, σf, hch, ex, hex, hA⟩ := ih _ _ _ hr
          have hrw : runWith σ (.inv p o args w) (.inv (Ah.inv h σ p o args w)) = some σ1 := by
            simp only [runWith, hi]
          refine ⟨(σ, .inv p o args w, .inv (Ah.inv h σ p o args w)) :: evs, σf, .cons hrw hch, ex, hex,
            fun A hR hX => ?_⟩
          have h0 : invoke L0E σ p o args w (A.inv σ p o args w) = invoke L0E σ p o args w (Ah.inv h σ p o args w) :=
            hR _ List.mem_cons_self
          simp only [runScriptL, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          rw [h0, hi]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he)) hX
        | _ =>
          refine ⟨[], σ, .nil _, some (.inv p o args w, .inv (Ah.inv h σ p o args w)),
            fun x hx => by simp at hx; subst hx; exact hAh.2 h σ p o args w, fun A _ hX => ?_⟩
          have h0 : invoke L0E σ p o args w (A.inv σ p o args w) = invoke L0E σ p o args w (Ah.inv h σ p o args w) :=
            hX _ rfl
          simp only [runScriptL, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          rw [h0, hi]

/-! ## `acc_alloc_historyE` -/

section Main
variable {S : P2.Spec} {K : Tmpl S} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St}

theorem script_runsE (hK : AccRKE τ κ ν Γ S K) {Ah : HAllocator} (hAh : HAdmE Ah) :
    ∃ θ σ₀ h₀, runScriptHE Ah K.slots [] Γ [] K.script = some (θ, σ₀, h₀) := by
  cases hs : runScriptHE Ah K.slots [] Γ [] K.script with
  | some r => exact ⟨r.1, r.2.1, r.2.2, rfl⟩
  | none =>
    exfalso
    obtain ⟨evs, σf, hch, ex, hex, hA⟩ := script_noneE hAh K.slots K.script [] Γ [] hs
    cases ex with
    | none =>
      obtain ⟨A, hAd, hR, -⟩ := realiseE hch Alloc0C admAllocE_A0
      obtain ⟨θ, σ₀, hI, -⟩ := hK A hAd
      have := hA A hR (fun x hx => by simp at hx)
      unfold instantiateL at hI; rw [this] at hI; cases hI
    | some x =>
      have hx : AdmEv (σf, x.1, x.2) := hex x rfl
      obtain ⟨A, hAd, hR, hm, hi⟩ := realiseE hch _ (overrideAt_adm admAllocE_A0 hx)
      have hRx : Realises A (σf, x.1, x.2) :=
        realises_congr hm hi (overrideAt_realises Alloc0C (σf, x.1, x.2))
      obtain ⟨θ, σ₀, hI, -⟩ := hK A hAd
      have := hA A hR (fun y hy => by simp at hy; subst hy; exact hRx)
      unfold instantiateL at hI; rw [this] at hI; cases hI

theorem reach_realisedE {Ah : HAllocator} (hAh : HAdmE Ah) {θ : Theta} {σ₀ : St} {h₀ : Hist}
    (hs : runScriptHE Ah K.slots [] Γ [] K.script = some (θ, σ₀, h₀))
    {h : Hist} {σ : St} (hk : KReachHRE Ah τ K.pK (K.VKθ θ) h₀ σ₀ h σ) (x : Commit × Ch)
    (hx : AdmEv (σ, x.1, x.2)) :
    ∃ A, AdmAllocE A ∧ instantiateL L0E mrE Γ K A = some (θ, σ₀) ∧
      KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀ σ ∧ Realises A (σ, x.1, x.2) := by
  obtain ⟨evs0, hch0, hA0⟩ := script_someE hAh K.slots K.script [] Γ [] hs
  obtain ⟨evs1, hch1, hA1⟩ := kreachHRE_chain hAh hk
  obtain ⟨A, hAd, hR, hm, hi⟩ := realiseE (hch0.append hch1) _ (overrideAt_adm admAllocE_A0 hx)
  refine ⟨A, hAd, hA0 A (fun e he => hR e (List.mem_append_left _ he)),
    hA1 A (fun e he => hR e (List.mem_append_right _ he)),
    realises_congr hm hi (overrideAt_realises Alloc0C (σ, x.1, x.2))⟩

theorem admEv_dummyE (σ : St) : AdmEv (σ, .inv 0 0 [] [], .inv (Alloc0C.inv σ 0 0 [] [])) :=
  admAllocE_A0.2 σ 0 0 [] []

theorem accRKE_accHRKE (hK : AccRKE τ κ ν Γ S K) : AccHRKE τ κ ν Γ S K := by
  intro Ah hAh
  obtain ⟨θ, σ₀, h₀, hs⟩ := script_runsE hK hAh
  have get : ∀ A, AdmAllocE A → instantiateL L0E mrE Γ K A = some (θ, σ₀) →
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L0E θ mrE A τ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L0E θ ν (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L0E θ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L0E θ mrE A τ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint := by
    intro A hA hI
    obtain ⟨θ', σ', hI', rest⟩ := hK A hA
    rw [hI] at hI'
    simp only [Option.some.injEq, Prod.mk.injEq] at hI'
    obtain ⟨rfl, rfl⟩ := hI'
    exact rest
  obtain ⟨As, hAs, hIs, -, -⟩ := reach_realisedE (τ := τ) hAh hs .refl
    (.inv 0 0 [] [], .inv (Alloc0C.inv σ₀ 0 0 [] [])) (admEv_dummyE σ₀)
  obtain ⟨g0, g1, -, -, -, -, g7, g8, g9⟩ := get As hAs hIs
  have atR : ∀ σ, reachHRE Ah τ K.pK (K.VKθ θ) h₀ σ₀ σ → ∃ A, AdmAllocE A ∧
      instantiateL L0E mrE Γ K A = some (θ, σ₀) ∧ KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀ σ := by
    rintro σ ⟨h, hk⟩
    obtain ⟨A, hA, hI, hk', -⟩ := reach_realisedE hAh hs hk
      (.inv 0 0 [] [], .inv (Alloc0C.inv σ 0 0 [] [])) (admEv_dummyE σ)
    exact ⟨A, hA, hI, hk'⟩
  have atS : ∀ σ κ' σ' outs, stepHRE Ah τ K.pK (K.VKθ θ) h₀ σ₀ σ κ' σ' outs → ∃ A, AdmAllocE A ∧
      instantiateL L0E mrE Γ K A = some (θ, σ₀) ∧ KReachRL L0E mrE A τ K.pK (K.VKθ θ) σ₀ σ ∧
      allowedCR τ K.pK (K.VKθ θ) A σ κ' ∧ runCL L0E mrE A σ κ' = some (σ', outs) := by
    rintro σ κ' σ' outs ⟨h, hk, hal, hr⟩
    obtain ⟨A, hA, hI, hk', hRe⟩ := reach_realisedE hAh hs hk (κ', chOf Ah h σ κ') (admEv_chOf hAh h σ κ')
    exact ⟨A, hA, hI, hk', allowedCR_of_realises hRe hal, by rw [runC_of_realises hRe]; exact hr⟩
  refine ⟨θ, σ₀, h₀, hs, g0, ?_, ?_, ?_, ?_, ?_, ?_, g8, g9⟩
  · refine ⟨g1.local_, fun σ hσ => ?_, g1.equiv, fun σ hσ => ?_⟩
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact (get A hA hI).2.1.defined σ hk
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact (get A hA hI).2.1.ents σ hk
  · intro σ hσ κ' σ' outs hR
    obtain ⟨A, hA, hI, hk, hal, hr⟩ := atS σ κ' σ' outs hR
    exact (get A hA hI).2.2.1 σ hk κ' σ' outs hal hr
  · intro σ hσ
    obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
    exact (get A hA hI).2.2.2.1 σ hk
  · intro σ hσ
    obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
    exact (get A hA hI).2.2.2.2.1 σ hk
  · intro σ hσ κ' σ' outs hR
    obtain ⟨A, hA, hI, hk, hal, hr⟩ := atS σ κ' σ' outs hR
    exact (get A hA hI).2.2.2.2.2.1 σ hk κ' σ' outs hal hr
  · intro hκ
    obtain ⟨t1, t2⟩ := g7 hκ
    refine ⟨⟨t1.inj, t1.sub, fun σ hσ => ?_, fun E j hE => ⟨(t1.ent E j hE).1, fun σ hσ => ?_⟩, t1.entNeeded⟩, t2⟩
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact ((get A hA hI).2.2.2.2.2.2.1 hκ).1.rel σ hk
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact (((get A hA hI).2.2.2.2.2.2.1 hκ).1.ent E j hE).2 σ hk

end Main

/-- **`acc_alloc_historyE`** (E-Alloc on the corrected machine), every τ, κ, ν, Γ, S. -/
theorem acc_alloc_historyE {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccRCW τ κ ν Γ S → AccHRE τ κ ν Γ S := by
  rintro ⟨K, hK⟩
  exact ⟨K, accRKE_accHRKE hK⟩

/-- **E-Alloc, both directions, on the corrected machine.** -/
theorem accHRE_iff_accRCW {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccHRE τ κ ν Γ S ↔ AccRCW τ κ ν Γ S :=
  ⟨accH_accE, acc_alloc_historyE⟩

/-! ## History forms of the four accommodations -/

theorem acc_kv_kmap_histE : AccHRE .frozen .strict .strict genesis P2.SKV :=
  acc_alloc_historyE (accRCW_eq ▸ Quintessence.C412.E.Acc.acc_kv_kmapE)

theorem acc_tb_histE : AccHRE .frozen .transparent .strict genesis C44.Acc2.STB :=
  acc_alloc_historyE (accRCW_eq ▸ Quintessence.C412.E.Acc2.acc_tbE)

theorem acc_gr_histE : AccHRE .frozen .strict .strict genesis C44.AccGR.SGR :=
  acc_alloc_historyE (accRCW_eq ▸ Quintessence.C412.E.AccGR.acc_grE)

theorem acc_tr_histE : AccHRE .frozen .strict .strict genesis C44.AccTR.STR :=
  acc_alloc_historyE (accRCW_eq ▸ Quintessence.C412.E.AccTR.acc_trE)

/-- Non-vacuity: the history relation's `∀ Ah, HAdmE Ah → …` has an instance, and the
accommodating template's script runs under it. -/
theorem acc_kv_kmap_histC_nonvacuous :
    HAdmE (toH Alloc0C) ∧ ∃ (K : Tmpl P2.SKV) (θ : Theta) (σ₀ : St) (h₀ : Hist),
      runScriptHE (toH Alloc0C) K.slots [] genesis [] K.script = some (θ, σ₀, h₀) := by
  obtain ⟨K, hK⟩ := acc_kv_kmap_histE
  obtain ⟨θ, σ₀, h₀, hs, -⟩ := hK (toH Alloc0C) hadmE_toH_A0
  exact ⟨hadmE_toH_A0, K, θ, σ₀, h₀, hs⟩

end Quintessence.C413.HistE
