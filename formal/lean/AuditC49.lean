import Quintessence.C49.KMapAlloc
import Quintessence.C49.GradeObs
import Quintessence.C49.Driver
import Quintessence.C49.LamLabels
import Quintessence.C49.UtvGuard
import Quintessence.C49.MachineL

/-! F-022 axiom audit: every theorem declared in `Quintessence/C49/`. -/

-- KMapAlloc
#print axioms Quintessence.C49.kmapTA_7
#print axioms Quintessence.C49.HIA.findOp_eq
#print axioms Quintessence.C49.findOp_FK1
#print axioms Quintessence.C49.findOp_FK2
#print axioms Quintessence.C49.HIA.kf
#print axioms Quintessence.C49.SimA.fn
#print axioms Quintessence.C49.hi_putA
#print axioms Quintessence.C49.sim_putA
#print axioms Quintessence.C49.hi_removeA
#print axioms Quintessence.C49.sim_removeA
#print axioms Quintessence.C49.trig_HIA
#print axioms Quintessence.C49.s9All_leA
#print axioms Quintessence.C49.cellsF_userA
#print axioms Quintessence.C49.delta_put_subA
#print axioms Quintessence.C49.put_wAllA
#print axioms Quintessence.C49.delta_remove_subA
#print axioms Quintessence.C49.remove_wAllA
#print axioms Quintessence.C49.put_wbitsA
#print axioms Quintessence.C49.remove_wbitsA
#print axioms Quintessence.C49.space_leA
#print axioms Quintessence.C49.obs_get_leA
#print axioms Quintessence.C49.obs_keys_leA
#print axioms Quintessence.C49.event_putA
#print axioms Quintessence.C49.present_iffA
#print axioms Quintessence.C49.event_remA
#print axioms Quintessence.C49.event_getA
#print axioms Quintessence.C49.event_keysA
#print axioms Quintessence.C49.event_okA
#print axioms Quintessence.C49.hi_initA
#print axioms Quintessence.C49.sim_initA
#print axioms Quintessence.C49.induced_eqA
#print axioms Quintessence.C49.good_allA
#print axioms Quintessence.C49.kmap_grade_coopA
#print axioms Quintessence.C49.space_allA
#print axioms Quintessence.C49.kmap_space_coopA
#print axioms Quintessence.C49.fpOf_put_zf
#print axioms Quintessence.C49.fpOf_remove_zf
#print axioms Quintessence.C49.kmap_invoke_zf
#print axioms Quintessence.C49.kmap_grade_coop_all
#print axioms Quintessence.C49.kmapTA_other_nonvacuous
-- GradeObs
#print axioms Quintessence.C49.gradeCoopS_sound
#print axioms Quintessence.C49.gradeCoopS_gradeCoop
#print axioms Quintessence.C49.kmap_obsSpaceA
#print axioms Quintessence.C49.kmap_grade_coopS
#print axioms Quintessence.C49.kmap_grade_coopS_all
#print axioms Quintessence.C49.kmap_grade_coopS_7
#print axioms Quintessence.C49.obsSpace_ρ1_c0
#print axioms Quintessence.C49.obsSpace_ρ1
-- Driver
#print axioms Quintessence.C49.driver_zero_fails
#print axioms Quintessence.C49.driver_zero_unauthorized
#print axioms Quintessence.C49.driverCommit_zero
#print axioms Quintessence.C49.driverCommit_pos
#print axioms Quintessence.C49.driver_pos_ok
#print axioms Quintessence.C49.skv_first_event_defined
-- LamLabels
#print axioms Quintessence.C49.toRes_label
#print axioms Quintessence.C49.label_toRes
#print axioms Quintessence.C49.lam_labels
#print axioms Quintessence.C49.tmplVL_forb
#print axioms Quintessence.C49.ofTmplV_toTmplV
#print axioms Quintessence.C49.labelTyped_iff_view
#print axioms Quintessence.C49.accRV_of_accRVL
#print axioms Quintessence.C49.accR_of_accRVL
#print axioms Quintessence.C49.accRVL_of_accRK
#print axioms Quintessence.C49.kmap_labelTyped
#print axioms Quintessence.C49.ktb_labelTyped
#print axioms Quintessence.C49.kgr_labelTyped
#print axioms Quintessence.C49.ktr_labelTyped
#print axioms Quintessence.C49.acc_lam_corrected
#print axioms Quintessence.C49.not_acc_clVL
#print axioms Quintessence.C49.Cex.lam_reads_alloc_not_view
-- UtvGuard
#print axioms Quintessence.C49.NewOK.mono
#print axioms Quintessence.C49.Tr.refl
#print axioms Quintessence.C49.Tr.trans
#print axioms Quintessence.C49.applyOp_tr
#print axioms Quintessence.C49.applyOps_tr
#print axioms Quintessence.C49.metaCommitR5_tr
#print axioms Quintessence.C49.invoke_tr
#print axioms Quintessence.C43.P2.SCommit.prin_ren
#print axioms Quintessence.C49.runScript_tr
#print axioms Quintessence.C49.utv_sigma0_no_granted_guard
#print axioms Quintessence.C49.accR_of_accRO
#print axioms Quintessence.C49.thnv_regFI_utv_owner
#print axioms Quintessence.C49.kmap_scriptByOwner
#print axioms Quintessence.C49.ktb_scriptByOwner
#print axioms Quintessence.C49.kgr_scriptByOwner
#print axioms Quintessence.C49.ktr_scriptByOwner
#print axioms Quintessence.C49.Cex.foreign_script_guard
-- MachineL
#print axioms Quintessence.C49.metaCommitRL_L0
#print axioms Quintessence.C49.stepL_L0_iff
#print axioms Quintessence.C49.stepsL_L0_iff
#print axioms Quintessence.C49.reachableL_L0_iff
#print axioms Quintessence.C49.stepL_stepG
#print axioms Quintessence.C49.stepsL_stepsG
#print axioms Quintessence.C49.reachL_reachG
#print axioms Quintessence.C49.runCL_L0
#print axioms Quintessence.C49.runScriptL_L0
#print axioms Quintessence.C49.instantiateL_L0
#print axioms Quintessence.C49.kreachRL_L0_iff
#print axioms Quintessence.C49.accRL_L0_iff
#print axioms Quintessence.C49.L0C_qsound
#print axioms Quintessence.C49.reachC_good
#print axioms Quintessence.C49.reachC_typed
#print axioms Quintessence.C49.reachC_consent
#print axioms Quintessence.C49.reachC_frozen
#print axioms Quintessence.C49.Cex.l0c_admission_differs
#print axioms Quintessence.C49.Cex.sV_reachable
#print axioms Quintessence.C49.kmap_noGrantedGuard
