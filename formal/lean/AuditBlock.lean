import Quintessence.C47.Block.AccHAcc
import Quintessence.C47.Block.Trace
import Quintessence.C47.Block.Frozen
import Quintessence.C47.Block.ThNV

/-! Axiom audit for the C-4.7 blocking items (F-019). Run: `lake env lean AuditBlock.lean`. -/

#print axioms Quintessence.C47.Block.toH
#print axioms Quintessence.C47.Block.hadm_toH
#print axioms Quintessence.C47.Block.runCH5_toH
#print axioms Quintessence.C47.Block.allowedCRH_toH
#print axioms Quintessence.C47.Block.runScriptH5_toH
#print axioms Quintessence.C47.Block.instantiate_of_runScriptH5_toH
#print axioms Quintessence.C47.Block.kreachHR_toH
#print axioms Quintessence.C47.Block.kreachR_toH
#print axioms Quintessence.C47.Block.reachHR_toH
#print axioms Quintessence.C47.Block.stepHR_toH
#print axioms Quintessence.C47.Block.AccHRK
#print axioms Quintessence.C47.Block.accHR_iff_accHRK
#print axioms Quintessence.C47.Block.accHRK_accRK
#print axioms Quintessence.C47.Block.accH_acc
#print axioms Quintessence.C47.Block.accHR_iff_accR
#print axioms Quintessence.C47.Block.accH_acc_frozen
#print axioms Quintessence.C47.Block.accH_acc_c44
#print axioms Quintessence.C47.Block.thG_obs_H5
#print axioms Quintessence.C47.Block.thG_obs_clean_H5
#print axioms Quintessence.C47.Block.not_accHR_cl5
#print axioms Quintessence.C47.Block.not_accH_cl5
#print axioms Quintessence.C47.Block.not_accH_cl_lt5
#print axioms Quintessence.C47.Block.accH_acc_nonvacuous
#print axioms Quintessence.C47.Block.trace_sysReach
#print axioms Quintessence.C47.Block.trace_sysReach_full
#print axioms Quintessence.C47.Block.traceE_sysReach
#print axioms Quintessence.C47.Block.serial_D2E
#print axioms Quintessence.C47.Block.trace_traceE
#print axioms Quintessence.C47.Block.serial_D2_eq
#print axioms Quintessence.C47.Block.trace_sysReach5
#print axioms Quintessence.C47.Block.serial_D2_eq_nonvacuous
#print axioms Quintessence.C47.Block.self_guard_persists
#print axioms Quintessence.C47.Block.frozen_guards_constant
#print axioms Quintessence.C47.Block.runC5_step
#print axioms Quintessence.C47.Block.kreachR5_steps
#print axioms Quintessence.C47.Block.runScript5_steps
#print axioms Quintessence.C47.Block.instantiate5_steps
#print axioms Quintessence.C47.Block.reachable_of_steps
#print axioms Quintessence.C47.Block.frozen_guards_constant_acc
#print axioms Quintessence.C47.Block.frozen_guards_constant_acc₂
#print axioms Quintessence.C47.Block.frozen_guards_constant_nonvacuous
#print axioms Quintessence.C47.Block.Spec.withInv
#print axioms Quintessence.C47.Block.Tmpl.castInv
#print axioms Quintessence.C47.Block.sigma_withInv
#print axioms Quintessence.C47.Block.acc_inv_weaken
#print axioms Quintessence.C47.Block.accHR_inv_weaken
#print axioms Quintessence.C47.Block.invReg1
#print axioms Quintessence.C47.Block.invReg2
#print axioms Quintessence.C47.Block.invReg3
#print axioms Quintessence.C47.Block.invRegF
#print axioms Quintessence.C47.Block.RegFI
#print axioms Quintessence.C47.Block.regF_eq
#print axioms Quintessence.C47.Block.sReg
#print axioms Quintessence.C47.Block.invRegF_init
#print axioms Quintessence.C47.Block.invRegF_empty
#print axioms Quintessence.C47.Block.invRegF_two
#print axioms Quintessence.C47.Block.invRegF_neg
#print axioms Quintessence.C47.Block.traj_kreachR
#print axioms Quintessence.C47.Block.thnv_alphaR
#print axioms Quintessence.C47.Block.thnv_trajR
#print axioms Quintessence.C47.Block.thnv_traj_existsR
#print axioms Quintessence.C47.Block.thnv_coreR
#print axioms Quintessence.C47.Block.thnv_regFI
#print axioms Quintessence.C47.Block.thnv_regFI_H
#print axioms Quintessence.C47.Block.invoke_veto_ne
#print axioms Quintessence.C47.Block.NoGrantedGuard
#print axioms Quintessence.C47.Block.noGrantedGuard_invoke
#print axioms Quintessence.C47.Block.noGrantedGuard_traj
#print axioms Quintessence.C47.Block.not_vetoByGrant
#print axioms Quintessence.C47.Block.thnv_traj_exists_utv
#print axioms Quintessence.C47.Block.thnv_regFI_utv
