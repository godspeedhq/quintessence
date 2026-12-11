import Quintessence.C411.Dep
import Quintessence.C410.KMap
import Quintessence.C410.TB
import Quintessence.C410.GR
import Quintessence.C410.TR

/-!
# F-024, part 6a: the corrected machine's allocator class and the four accommodations under it

Status: **Machine-checked.**

F-022's `AccRL` (and hence F-023's `AccRC`) quantifies over C43's `AdmAlloc`, whose invocation
clause reads `invoke L0`. On the corrected machine FS-0's class reads `invoke L0C`:

* `AdmAllocC A` — every meta-commit choice admissible (logic-free) and
  `invoke L0C σ p o args w (A.inv σ p o args w) ≠ inadmissible`;
* `Alloc0C`, `admAllocC_A0C` — non-vacuity (C43's `Alloc0` with `Dep.Tof` over `L0C`);
* `AccRLA L mr Adm` — FS-14's relation over a logic **and an allocator class**;
  `accRLA_admAlloc : AccRLA L mr AdmAlloc = AccRL L mr` (rfl); `AccRCC := AccRLA L0C (metaCommitRL L0C) AdmAllocC`;
* `acc_kv_kmapCC`, `acc_tbCC`, `acc_grCC`, `acc_trCC` — the four F-023 results for the
  `L0C`-relative class, at the same parameters.

Route: the C410 proofs use the allocator hypothesis only to instantiate. For `K_map`, `K_tb`,
`K_gr` (one meta-commit scripts) the run depends on `A.mc` only, so it equals the run under the
mixed allocator `⟨A.mc, Alloc0.inv⟩ ∈ AdmAlloc` (`instantiateL_mcOnly`). For `K_tr` the script's
`init` invocation at `σ0tr` reads the same verdict under both logics (`invoke_congr_ok`), so the
`L0C` clause gives the `L0` clause there.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C411

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48
open Quintessence.C49 (runScriptL instantiateL KReachRL A2RL A3L A4L A5RL AccRL metaCommitRL)

/-! ## The allocator class -/

/-- **FS-0 admissibility on the corrected machine** (`invoke L0C`). -/
def AdmAllocC (A : Allocator) : Prop :=
  (∀ σ p ops, admissibleMR σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L0C σ p o args w (A.inv σ p o args w) ≠ .inadmissible

theorem invoke_inadmissibleC {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} (h : invoke L0C σ p o args w zf = .inadmissible) :
    ∃ code, findOp σ.F o = some code ∧
      admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F) = false := by
  cases hop : findOp σ.F o with
  | none => unfold invoke at h; rw [hop] at h; cases h
  | some code =>
    rw [Dep.invoke_core code p o args w zf σ hop] at h
    obtain ⟨_, _, _, _, h6⟩ := core9_inadmissible h
    exact ⟨code, rfl, h6⟩

/-- Step-6 requests over `L0C`. -/
def reqsOfC (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) : List (Nat × List Val) :=
  match findOp σ.F o with
  | some code => Dep.Tof code p args w σ.F
  | none => []

/-- **`Alloc0C`**: C43's `Alloc0` with the corrected machine's request list. -/
def Alloc0C : Allocator where
  mc := Alloc0.mc
  inv := fun σ p o args w e => bnd (σ.alloc ++ live L0C σ.F ++ litsI o args w) + (reqsOfC σ p o args w).idxOf e

/-- **Non-vacuity of `∀ A, AdmAllocC A → …`**. -/
theorem admAllocC_A0C : AdmAllocC Alloc0C := by
  refine ⟨fun σ p ops => admAlloc_A0.1 σ p ops, fun σ p o args w h => ?_⟩
  obtain ⟨code, hop, hadm⟩ := invoke_inadmissibleC h
  have hT : reqsOfC σ p o args w = Dep.Tof code p args w σ.F := by simp [reqsOfC, hop]
  have hz : Dep.zsOf code p args w (Alloc0C.inv σ p o args w) σ.F =
      (Dep.Tof code p args w σ.F).map (fun e => bnd (σ.alloc ++ live L0C σ.F ++ litsI o args w) +
        (Dep.Tof code p args w σ.F).idxOf e) := by
    simp only [Dep.zsOf, Dep.Zof, List.map_map, Alloc0C, hT]; rfl
  have hnd : (Dep.Tof code p args w σ.F).Nodup := by
    unfold Dep.Tof mintReqs; exact nodup_dedup _
  have : admissible L0C σ (litsI o args w) (Dep.zsOf code p args w (Alloc0C.inv σ p o args w) σ.F) = true := by
    rw [admissible_iff, hz]
    refine ⟨Quintessence.C43.P2.nodup_map_idxOf _ hnd, fun z hz' => ?_⟩
    simp only [List.mem_map] at hz'
    obtain ⟨e, _, rfl⟩ := hz'
    have key : ∀ x, x ∈ σ.alloc ∨ x ∈ live L0C σ.F ∨ x ∈ litsI o args w →
        x < bnd (σ.alloc ++ live L0C σ.F ++ litsI o args w) := by
      intro x hx; apply lt_bnd; simp only [List.mem_append]; rcases hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := key _ (Or.inl h); omega
    · have := key _ (Or.inr (Or.inl h)); omega
    · have := key _ (Or.inr (Or.inr h)); omega
  rw [this] at hadm; cases hadm

/-! ## FS-14 over a logic and an allocator class -/

/-- **FS-14's relation over `L`, `mr` and an allocator class `Adm`.** -/
def AccRLA (L : Logic Formula Query) (mr : Quintessence.C43.P2.MRun) (Adm : Allocator → Prop)
    (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Quintessence.C43.P2.Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : Allocator, Adm A →
    ∃ θ σ₀, instantiateL L mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L θ ν (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem accRLA_admAlloc (L : Logic Formula Query) (mr : Quintessence.C43.P2.MRun) :
    AccRLA L mr AdmAlloc = AccRL L mr := rfl

/-- **FS-14's relation on the corrected machine with the corrected allocator class.** -/
abbrev AccRCC : Mode → Kap → Nu → St → Quintessence.C43.P2.Spec → Prop := AccRLA L0C (metaCommitRL L0C) AdmAllocC

/-! ## Scripts made of meta-commits read only `A.mc` -/

theorem runScriptL_mcOnly {L : Logic Formula Query} {mr : Quintessence.C43.P2.MRun} {A A' : Allocator}
    (hm : A.mc = A'.mc) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (σ : St) (θ : Theta), (∀ c ∈ cs, ∃ p ops, c = .mc p ops) →
      runScriptL L mr A slots σ θ cs = runScriptL L mr A' slots σ θ cs := by
  intro cs
  induction cs with
  | nil => intro σ θ _; rfl
  | cons c cs ih =>
    intro σ θ hc
    obtain ⟨p, ops, rfl⟩ := hc c (List.mem_cons_self ..)
    have hc' : ∀ c ∈ cs, ∃ p ops, c = .mc p ops := fun c h => hc c (List.mem_cons_of_mem _ h)
    simp only [runScriptL, SCommit.ren, hm]
    split
    · rfl
    · cases mr σ p (ops.map (Quintessence.C43.P2.MetaOpR.ren (instS slots θ)))
          (A'.mc σ p (ops.map (Quintessence.C43.P2.MetaOpR.ren (instS slots θ)))) <;>
        simp only [ih _ _ hc']

theorem instantiateL_mcOnly {S : Quintessence.C43.P2.Spec} {L : Logic Formula Query} {mr : Quintessence.C43.P2.MRun}
    {Γ : St} {K : Tmpl S} {A A' : Allocator} (hm : A.mc = A'.mc)
    (hK : ∀ c ∈ K.script, ∃ p ops, c = .mc p ops) :
    instantiateL L mr Γ K A = instantiateL L mr Γ K A' :=
  runScriptL_mcOnly hm K.slots K.script Γ [] hK

/-- The mixed allocator: `A`'s meta-commit choices, `Alloc0`'s invocation choices. -/
def mixA (A : Allocator) : Allocator := ⟨A.mc, Alloc0.inv⟩

theorem admAlloc_mixA {A : Allocator} (hA : AdmAllocC A) : AdmAlloc (mixA A) :=
  ⟨hA.1, admAlloc_A0.2⟩

end Quintessence.C411

/-! ## MC-T12′ -/

namespace Quintessence.C410.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL AccRC)
open Quintessence.C411 (AdmAllocC AccRCC mixA admAlloc_mixA instantiateL_mcOnly)

theorem instantiateCC_KMap {A : Allocator} (hA : AdmAllocC A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      P2.metaCommitR genesis pK KMapRun.script [m, o1, o2, c] = .ok (σ0 m o1 o2 c) [m, o1, o2, c] ∧
      instantiateL L0C (metaCommitRL L0C) genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) := by
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateC_KMap (admAlloc_mixA hA)
  refine ⟨m, o1, o2, c, hg, hrun, ?_⟩
  rw [instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩)]
  exact hI

/-- **MC-T12′ on the corrected machine, `L0C` allocator class.** -/
theorem acc_kv_kmapCC : AccRCC .frozen .strict .strict genesis SKV := by
  refine ⟨KMap, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateCC_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := kmap_r0 hrun
  have hsub : ∀ σ, KReachRL L0C (metaCommitRL L0C) A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub,
    a4L_of_a4 ((kmap_tcAgree m o1 o2 c).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ _ κ σ' outs _ _ e he
    simp [SKV] at he

end Quintessence.C410.Acc

/-! ## MC-T23 -/

namespace Quintessence.C410.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc
open Quintessence.C44.Acc2
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL AccRC)
open Quintessence.C411 (AdmAllocC AccRCC mixA admAlloc_mixA instantiateL_mcOnly)

/-- **MC-T23 on the corrected machine, `L0C` allocator class.** -/
theorem acc_tbCC : AccRCC .frozen .transparent .strict genesis STB := by
  refine ⟨KTB, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiate_KTB (admAlloc_mixA hA)
  have hI' : instantiateL L0C (metaCommitRL L0C) genesis KTB A =
      some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3) := by
    rw [instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩),
      instantiateL_KTB_eq (admAlloc_mixA hA), Quintessence.C49.instantiateL_L0]
    show instantiate Quintessence.C45.mrun5 genesis KTB (mixA A) = _
    rw [Quintessence.C45.instantiate_mrun5]; exact hI
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := tb_r0 hrun
  have hsub : ∀ σ, KReachRL L0C (metaCommitRL L0C) A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3))
      (σTB R T oI oU oD g1 g2 g3) σ → R0 R T oI oU oD g1 g2 g3 σ := fun σ h => steps_of_kreach h
  refine ⟨thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, hI', a0_tb hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((ktb_tcAgree R T oI oU oD g1 g2 g3).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_tb⟩, (by intro h; cases h), lam_tb⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C410.Acc2

/-! ## MC-T20 -/

namespace Quintessence.C410.AccGR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 (StepsG MetaInv_reachableG)
open Quintessence.C44.Acc (pK srt_str rows_setEq)
open Quintessence.C44.Acc2 hiding a1_core a2_core a3_core a4_core a5_core absentL alpha_seq alphaO domS_id
  ents_alpha ents_seq evalQ_qNew gd_ne qNew qOutZ R0 rz_inv rz_mc script_ren sigma_fn sigma_of slots_ok t1_core
  user_unchanged VK_eq VS_eq ws_false
open Quintessence.C44.AccGR
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL AccRC)
open Quintessence.C411 (AdmAllocC AccRCC mixA admAlloc_mixA instantiateL_mcOnly)

/-- **MC-T20 on the corrected machine, `L0C` allocator class.** -/
theorem acc_grCC : AccRCC .frozen .strict .strict genesis SGR := by
  refine ⟨KGr, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiateC_KGr (admAlloc_mixA hA)
  rw [← instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩)] at hI
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := kgr_r0 hrun
  have hsub : ∀ σ, KReachRL L0C (metaCommitRL L0C) A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2))
      (σG v e aV rV aE rE c1 c2) σ → R0 v e aV rV aE rE c1 c2 σ := fun σ h => steps_of_kreach h
  refine ⟨thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, hI, a0_gr hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((kgr_tcAgree v e aV rV aE rE c1 c2).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_gr⟩, fun _ => strict_gr, lam_gr⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C410.AccGR

/-! ## MC-T24 -/

namespace Quintessence.C410.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc2 hiding a1_core a2_core a3_core a4_core a5_core absentL alpha_seq alphaO alphaR codeDel
  codeIns ents_alpha gd_ne invoke_ins_inadm RS rz_inv rz_mc SR t1_core TF Tof_ins TS VK_eq VS_eq
open Quintessence.C44.AccTR
open Quintessence.C44.Acc (rows_setEq)
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL AccRC)
open Quintessence.C411 (AdmAllocC AccRCC)

/-- `instantiateC_KTR` for the `L0C` allocator class: at `σ0tr` the `init` invocation reads the
same result under both logics, so the `L0C` clause gives the `L0` clause there. -/
theorem instantiateCC_KTR {A : Allocator} (hA : AdmAllocC A) :
    ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
      GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc ∧
      metaCommitRL L0C genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      invoke L0C (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) =
        .ok (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) [(0, [], z)] [] ∧
      instantiateL L0C (metaCommitRL L0C) genesis KTR A =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) := by
  have hadm := hA.1 genesis pK batchTR
  obtain ⟨hnd, h7, hl⟩ := adm_genesis hadm
  rw [nMints_batch] at hl
  match hM : A.mc genesis pK batchTR, hl, hnd, h7, hadm with
  | [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8], _, hnd, h7, hadm =>
    have hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := ⟨hnd, h7, rfl⟩
    have hrun := tr_installR hadm
    have hrunC : metaCommitRL L0C genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := by
      rw [metaCommitRL_congr (resolve_batchTR n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)
          (ktr_tcAgree n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).1,
        Quintessence.C49.metaCommitRL_L0, Quintessence.C45.metaCommitR5_eq, hrun]
      simp only [Quintessence.C45.liftIdxR, resolve_batchTR, Quintessence.C45.liftIdx]
    have hcong : ∀ zf, invoke L0C (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf =
        invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf :=
      fun zf => invoke_congr_ok (findOp_init hg) rfl hT0
    have hne : invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) ≠ .inadmissible := by
      rw [← hcong]; exact hA.2 _ pK oI [] []
    have hinv := tr_init_all hg hne
    refine ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, _, hg, init_fresh hg hne, hrunC,
      by rw [hcong]; exact hinv, ?_⟩
    unfold instantiateL
    simp only [KTR, runScriptL, slots_ok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren1]
    rw [hM, hrunC]
    simp only [runScriptL]
    rw [show slotsOK trSlots ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some])
        (SCommit.idents (.inv pK SINIT [] [])) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    show (match invoke L0C (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) with
      | .ok σ' Z _ => runScriptL L0C (metaCommitRL L0C) A trSlots σ'
          ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some] ++
            [clauseIds Z (((findOp (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F oI).map
              (fun (c : Code Formula Query) => c.N.length)).getD 0)]) []
      | _ => none) = _
    rw [hcong, hinv, findOp_init hg]
    rfl

/-- **MC-T24 on the corrected machine, `L0C` allocator class.** -/
theorem acc_trCC : AccRCC .frozen .strict .strict genesis STR := by
  refine ⟨KTR, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ := instantiateCC_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  have hsub : ∀ σ, KReachRL L0C (metaCommitRL L0C) A .frozen KTR.pK
      (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
      (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ →
      Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ := fun σ h => steps_of_kreach h
  refine ⟨thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
    hI, a0_tr hg hz, a1_core hg hr1 hsub hz, ?_, a3_core hg hr1 hsub,
    a4L_of_a4 ((ktr_tcAgree n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).2.1 _) (a4_core hg hr1 hsub), ?_,
    fun _ => ⟨t1_core hg hr1 hsub, t2_tr⟩, fun _ => by rw [vs_KTR]; exact SetEq.refl _, lam_KTR⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C410.AccTR
