import Quintessence.C412.AccEKMap
import Quintessence.C412.AccETB
import Quintessence.C412.AccEGR
import Quintessence.C412.AccETR

/-!
# M10-1 transfer, part 3: the four accommodations on the corrected-cost machine over FS-0's class

Status: **Machine-checked.**

`AccRCE := C411.AccRLA L0E (metaCommitRL L0E) C411.AdmAllocC` — FS-14 on the L0C′ machine
(`L0E`, corrected cost `costC`), with FS-0's allocator class; by `WC.admAllocE_eq` that class is
the one read with `invoke L0E` (`AccRCE_eq`). Port of `C411/Alloc.lean`'s second half:
**`acc_kv_kmapE`**, **`acc_tbE`**, **`acc_grE`**, **`acc_trE`** (MC-T12′, MC-T23, MC-T20, MC-T24 at
C411's parameters), non-vacuous because `C411.admAllocC_A0C : AdmAllocC Alloc0C`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412

open Quintessence.C43.P2 (Allocator)

/-- **FS-14 on the corrected-cost machine (M10-1), FS-0's class.** -/
abbrev AccRCE :=
  C411.AccRLA L0E (Quintessence.C49.metaCommitRL L0E) C411.AdmAllocC

/-- The class read with `invoke L0E` is the same. -/
theorem AccRCE_eq : AccRCE = C411.AccRLA L0E (Quintessence.C49.metaCommitRL L0E) WC.AdmAllocE := by
  rw [WC.admAllocE_eq]

end Quintessence.C412

/-! ## MC-T12′ -/

namespace Quintessence.C412.E.Acc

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
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC mixA admAlloc_mixA instantiateL_mcOnly)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)

theorem instantiateCE_KMap {A : Allocator} (hA : AdmAllocC A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      P2.metaCommitR genesis pK KMapRun.script [m, o1, o2, c] = .ok (σ0 m o1 o2 c) [m, o1, o2, c] ∧
      instantiateL L0E (metaCommitRL L0E) genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) := by
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateC_KMap (admAlloc_mixA hA)
  refine ⟨m, o1, o2, c, hg, hrun, ?_⟩
  rw [instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩)]
  exact hI

/-- **MC-T12′ on the corrected-cost machine `L0E` (M10-1), FS-0 class `AdmAllocC` (= `AdmAllocE`).** -/
theorem acc_kv_kmapE : AccRCE .frozen .strict .strict genesis SKV := by
  refine ⟨KMap, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateCE_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := kmap_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub,
    a4L_of_a4 ((kmap_tcAgree m o1 o2 c).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ _ κ σ' outs _ _ e he
    simp [SKV] at he

end Quintessence.C412.E.Acc

/-! ## MC-T23 -/

namespace Quintessence.C412.E.Acc2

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
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC mixA admAlloc_mixA instantiateL_mcOnly)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)

/-- **MC-T23 on the corrected-cost machine `L0E` (M10-1), FS-0 class `AdmAllocC` (= `AdmAllocE`).** -/
theorem acc_tbE : AccRCE .frozen .transparent .strict genesis STB := by
  refine ⟨KTB, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiate_KTB (admAlloc_mixA hA)
  have hI' : instantiateL L0E (metaCommitRL L0E) genesis KTB A =
      some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3) := by
    rw [instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩),
      instantiateL_KTB_eq (admAlloc_mixA hA), Quintessence.C49.instantiateL_L0]
    show instantiate Quintessence.C45.mrun5 genesis KTB (mixA A) = _
    rw [Quintessence.C45.instantiate_mrun5]; exact hI
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := tb_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3))
      (σTB R T oI oU oD g1 g2 g3) σ → R0 R T oI oU oD g1 g2 g3 σ := fun σ h => steps_of_kreach h
  refine ⟨thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, hI', a0_tb hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((ktb_tcAgree R T oI oU oD g1 g2 g3).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_tb⟩, (by intro h; cases h), lam_tb⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.Acc2

/-! ## MC-T20 -/

namespace Quintessence.C412.E.AccGR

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
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC mixA admAlloc_mixA instantiateL_mcOnly)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)

/-- **MC-T20 on the corrected-cost machine `L0E` (M10-1), FS-0 class `AdmAllocC` (= `AdmAllocE`).** -/
theorem acc_grE : AccRCE .frozen .strict .strict genesis SGR := by
  refine ⟨KGr, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiateC_KGr (admAlloc_mixA hA)
  rw [← instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩)] at hI
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := kgr_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2))
      (σG v e aV rV aE rE c1 c2) σ → R0 v e aV rV aE rE c1 c2 σ := fun σ h => steps_of_kreach h
  refine ⟨thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, hI, a0_gr hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((kgr_tcAgree v e aV rV aE rE c1 c2).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_gr⟩, fun _ => strict_gr, lam_gr⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.AccGR

/-! ## MC-T24 -/

namespace Quintessence.C412.E.AccTR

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
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)

/-- `instantiateC_KTR` for the `L0E` allocator class: at `σ0tr` the `init` invocation reads the
same result under both logics, so the `L0E` clause gives the `L0` clause there. -/
theorem instantiateCE_KTR {A : Allocator} (hA : AdmAllocC A) :
    ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
      GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc ∧
      metaCommitRL L0E genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      invoke L0E (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) =
        .ok (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) [(0, [], z)] [] ∧
      instantiateL L0E (metaCommitRL L0E) genesis KTR A =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) := by
  have hadm := hA.1 genesis pK batchTR
  obtain ⟨hnd, h7, hl⟩ := adm_genesis hadm
  rw [nMints_batch] at hl
  match hM : A.mc genesis pK batchTR, hl, hnd, h7, hadm with
  | [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8], _, hnd, h7, hadm =>
    have hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := ⟨hnd, h7, rfl⟩
    have hrun := tr_installR hadm
    have hrunC : metaCommitRL L0E genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := by
      rw [metaCommitRL_congr (resolve_batchTR n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)
          (ktr_tcAgree n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).1,
        Quintessence.C49.metaCommitRL_L0, Quintessence.C45.metaCommitR5_eq, hrun]
      simp only [Quintessence.C45.liftIdxR, resolve_batchTR, Quintessence.C45.liftIdx]
    have hcong : ∀ zf, invoke L0E (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf =
        invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf :=
      fun zf => invoke_congr_ok (findOp_init hg) rfl hT0 hS0
    have hne : invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) ≠ .inadmissible := by
      rw [← hcong]; exact fun h => hA.2 _ pK oI [] [] (invoke_inadmissible_L0E.1 h)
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
    show (match invoke L0E (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) with
      | .ok σ' Z _ => runScriptL L0E (metaCommitRL L0E) A trSlots σ'
          ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some] ++
            [clauseIds Z (((findOp (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F oI).map
              (fun (c : Code Formula Query) => c.N.length)).getD 0)]) []
      | _ => none) = _
    rw [hcong, hinv, findOp_init hg]
    rfl

/-- **MC-T24 on the corrected-cost machine `L0E` (M10-1), FS-0 class `AdmAllocC` (= `AdmAllocE`).** -/
theorem acc_trE : AccRCE .frozen .strict .strict genesis STR := by
  refine ⟨KTR, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ := instantiateCE_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KTR.pK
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

end Quintessence.C412.E.AccTR
