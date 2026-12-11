import Quintessence.C412.Cost
import Quintessence.C412.Gen
import Quintessence.C412.CostSpec
import Quintessence.C412.CostInv
import Quintessence.C412.Swap
import Quintessence.C412.CostCex
import Quintessence.C412.CostVec
import Quintessence.C412.CoopE
import Quintessence.C412.CoopEKMap
import Quintessence.C412.CoopESpec
import Quintessence.C412.FuelE
import Quintessence.C412.CoreInv
import Quintessence.C412.CoreRen
import Quintessence.C412.CoreLogic
import Quintessence.C412.VecC
import Quintessence.C412.AccEMachine
import Quintessence.C412.AccEMach
import Quintessence.C412.AccEKMap
import Quintessence.C412.AccETB
import Quintessence.C412.AccEGR
import Quintessence.C412.AccETR
import Quintessence.C412.AccEAlloc
import Quintessence.C412.AccEM103
import Quintessence.C412.RespPersist
import Quintessence.C412.Resp
import Quintessence.C412.Tmpl
import Quintessence.C412.TmplUtv
import Quintessence.C412.TmplThNV
import Quintessence.C412.TmplFrozen

/-! F-025 axiom audit: every public theorem declared in `Quintessence/C412/`. -/

-- Cost
#print axioms Quintessence.C412.L0E_eval
#print axioms Quintessence.C412.L0E_evalQ
#print axioms Quintessence.C412.L0E_cost
-- Gen
#print axioms Quintessence.C412.invoke_coreL
#print axioms Quintessence.C412.FpOfL_L0C
#print axioms Quintessence.C412.zsOfL_L0C
#print axioms Quintessence.C412.ZofL_L0C
#print axioms Quintessence.C412.TofL_L0C
#print axioms Quintessence.C412.HOfL_L0C
#print axioms Quintessence.C412.IOfL_L0C
#print axioms Quintessence.C412.P1ofL_L0C
#print axioms Quintessence.C412.invoke_inadmissible_iffL
#print axioms Quintessence.C412.invoke_outsL
#print axioms Quintessence.C412.invoke_sealed_specL
#print axioms Quintessence.C412.invoke_dead_specL
#print axioms Quintessence.C412.invoke_outsC
-- CostSpec
#print axioms Quintessence.C412.costEC_A1
#print axioms Quintessence.C412.costEC_A1_wit
#print axioms Quintessence.C412.costEC_A1_xrel
#print axioms Quintessence.C412.costEC_A2_ground
#print axioms Quintessence.C412.costEC_A2_bare
#print axioms Quintessence.C412.costEC_A2_else
#print axioms Quintessence.C412.costEC_A3
#print axioms Quintessence.C412.costEC_A4
#print axioms Quintessence.C412.costEC_N
#print axioms Quintessence.C412.costEC_C
#print axioms Quintessence.C412.costEC_D_eq
#print axioms Quintessence.C412.costEC_D_ne
#print axioms Quintessence.C412.costEC_E
#print axioms Quintessence.C412.costEC_F
#print axioms Quintessence.C412.costEC_IFP
#print axioms Quintessence.C412.costEC_CNT
#print axioms Quintessence.C412.costEC_SUM
#print axioms Quintessence.C412.costEC_TC
#print axioms Quintessence.C412.costEC_TC_i
#print axioms Quintessence.C412.costEC_TC_ii
#print axioms Quintessence.C412.costEC_TC_iii
#print axioms Quintessence.C412.costEC_TC_iv
#print axioms Quintessence.C412.costUC_spec
#print axioms Quintessence.C412.costQUC_spec
#print axioms Quintessence.C412.costEC_total
#print axioms Quintessence.C412.L0E_cost_spec
#print axioms Quintessence.C412.evalDC_fun_of_tcFree
#print axioms Quintessence.C412.costEC_eq_of_tcFree
#print axioms Quintessence.C412.costUC_eq_of_tcFree
#print axioms Quintessence.C412.costC_eq_of_tcFree
#print axioms Quintessence.C412.costQUC_eq_of_tcFree
#print axioms Quintessence.C412.L0E_cost_eq_of_tcFree
#print axioms Quintessence.C412.Cex.costC_differs
-- CostInv
#print axioms Quintessence.C412.costEC_inv
#print axioms Quintessence.C412.costUC_inv
#print axioms Quintessence.C412.costQUC_inv
#print axioms Quintessence.C412.costUC_congr
#print axioms Quintessence.C412.costQUC_congr
#print axioms Quintessence.C412.frameE
#print axioms Quintessence.C412.L0E_cost_inv
-- Swap
#print axioms Quintessence.C412.costSwap_L0E_L0C
#print axioms Quintessence.C412.costSwap_symm
#print axioms Quintessence.C412.costSwap_eq
#print axioms Quintessence.C412.scope_costSwap
#print axioms Quintessence.C412.live_costSwap
#print axioms Quintessence.C412.applyOp_costSwap
#print axioms Quintessence.C412.applyOps_costSwap
#print axioms Quintessence.C412.admissible_costSwap
#print axioms Quintessence.C412.installFails_costSwap
#print axioms Quintessence.C412.trig_costSwap
#print axioms Quintessence.C412.firstFail_costSwap
#print axioms Quintessence.C412.mintReqs_costSwap
#print axioms Quintessence.C412.deltaFacts_costSwap
#print axioms Quintessence.C412.metaCommit_costSwap
#print axioms Quintessence.C412.metaCommitRL_costSwap
#print axioms Quintessence.C412.TofL_costSwap
#print axioms Quintessence.C412.ZofL_costSwap
#print axioms Quintessence.C412.zsOfL_costSwap
#print axioms Quintessence.C412.P1ofL_costSwap
#print axioms Quintessence.C412.FpOfL_costSwap
#print axioms Quintessence.C412.dmOfL_costSwap
#print axioms Quintessence.C412.dpOfL_costSwap
#print axioms Quintessence.C412.HOfL_costSwap
#print axioms Quintessence.C412.IOfL_costSwap
#print axioms Quintessence.C412.outsOfL_costSwap
#print axioms Quintessence.C412.core9_BV
#print axioms Quintessence.C412.core9_BV_ok
#print axioms Quintessence.C412.invoke_costSwap_kind
#print axioms Quintessence.C412.invoke_costSwap_ok
#print axioms Quintessence.C412.invoke_inadmissible_costSwap
#print axioms Quintessence.C412.vetoB_costSwap
#print axioms Quintessence.C412.vetoV_costSwap
#print axioms Quintessence.C412.invoke_costSwap
#print axioms Quintessence.C412.metaCommit_L0E
#print axioms Quintessence.C412.metaCommitRL_L0E
#print axioms Quintessence.C412.scope_L0E
#print axioms Quintessence.C412.live_L0E
#print axioms Quintessence.C412.invoke_L0E_of_tcFree
#print axioms Quintessence.C412.admAllocE_iff
#print axioms Quintessence.C412.admAllocE_A0C
-- CostCex
#print axioms Quintessence.C412.Cex.o1_step
#print axioms Quintessence.C412.Cex.o2_step
#print axioms Quintessence.C412.Cex.o3_step
#print axioms Quintessence.C412.Cex.o3_reachableC
#print axioms Quintessence.C412.Cex.o3_reachableE
#print axioms Quintessence.C412.Cex.costs_o4
#print axioms Quintessence.C412.Cex.uncorrected_cost_vetoes
-- CostVec
#print axioms Quintessence.C412.Cex.tc_cost_checkC
#print axioms Quintessence.C412.Cex.p8_instanceC
-- CoopE
#print axioms Quintessence.C412.CostE.gradeCoopE_sound
#print axioms Quintessence.C412.CostE.gradeCoopSE_sound
#print axioms Quintessence.C412.CostE.guardsRunC_mem
#print axioms Quintessence.C412.CostE.BOfL_L0E
#print axioms Quintessence.C412.CostE.VOfL_L0E
#print axioms Quintessence.C412.CostE.workHE_eq
#print axioms Quintessence.C412.CostE.invokeE_eq
#print axioms Quintessence.C412.CostE.wbitsHE_eq
#print axioms Quintessence.C412.CostE.hT_NU
#print axioms Quintessence.C412.CostE.coopStepE_eq
#print axioms Quintessence.C412.CostE.coopStepE_eq0
#print axioms Quintessence.C412.CostE.evChargesE_eq
#print axioms Quintessence.C412.CostE.coopStatesE_eq
#print axioms Quintessence.C412.CostE.inducedE_eq
#print axioms Quintessence.C412.CostE.coopRecordsE_eq
#print axioms Quintessence.C412.CostE.gradeCoopE_eq
#print axioms Quintessence.C412.CostE.obsSpaceRecsE_eq
#print axioms Quintessence.C412.CostE.gradeCoopSE_eq
-- CoopEKMap
#print axioms Quintessence.C412.CostE.ctc_of
#print axioms Quintessence.C412.CostE.kmapTA_ktc
#print axioms Quintessence.C412.CostE.ksft_ktc
#print axioms Quintessence.C412.CostE.kmap_grade_coop_allE
#print axioms Quintessence.C412.CostE.kmap_grade_coop_allE'
#print axioms Quintessence.C412.CostE.kmapTA_other_nonvacuousE
#print axioms Quintessence.C412.CostE.slowfail_work_violationE
#print axioms Quintessence.C412.CostE.slowfail_grade_falseE
#print axioms Quintessence.C412.CostE.slowfail_large_NE
#print axioms Quintessence.C412.CostE.slowfail_instanceE
#print axioms Quintessence.C412.CostE.slowfail_instance_kmapE
#print axioms Quintessence.C412.CostE.scriptSF_runE
#print axioms Quintessence.C412.CostE.toCoopT_WKFactOnly
#print axioms Quintessence.C412.CostE.WKFactOnly_view
#print axioms Quintessence.C412.CostE.kmapTA_WKFactOnly
#print axioms Quintessence.C412.CostE.kmapT_WKFactOnly
#print axioms Quintessence.C412.CostE.ksft_WKFactOnly
#print axioms Quintessence.C412.CostE.kmapTA_view
-- CoopESpec
#print axioms Quintessence.C412.CostE.execSteps_specC
#print axioms Quintessence.C412.CostE.workHE_s1
#print axioms Quintessence.C412.CostE.workHE_s24
#print axioms Quintessence.C412.CostE.workHE_s5
#print axioms Quintessence.C412.CostE.workHE_s6
#print axioms Quintessence.C412.CostE.workHE_s7
#print axioms Quintessence.C412.CostE.workHE_s9
#print axioms Quintessence.C412.CostE.workHE_s10
#print axioms Quintessence.C412.CostE.wbitsHE_spec
#print axioms Quintessence.C412.CostE.obsHE_spec
-- FuelE
#print axioms Quintessence.C412.costC_ren
#print axioms Quintessence.C412.budgetHit_renE
#print axioms Quintessence.C412.violHit_renE
#print axioms Quintessence.C412.trig_L0E
#print axioms Quintessence.C412.vetoB_renE
#print axioms Quintessence.C412.vetoV_renE
#print axioms Quintessence.C412.FpOfL_L0E
#print axioms Quintessence.C412.dmOfL_L0E
#print axioms Quintessence.C412.dpOfL_L0E
#print axioms Quintessence.C412.fuelMintInvariantE
-- CoreInv
#print axioms Quintessence.C412.metaCommitRL_ok_meta
#print axioms Quintessence.C412.inv_metaL
#print axioms Quintessence.C412.frozen_writer_set_fixedL
#print axioms Quintessence.C412.perm_grant_irrevL
#print axioms Quintessence.C412.step_rel_monoL
#print axioms Quintessence.C412.steps_rel_monoL
#print axioms Quintessence.C412.lt_succ_fold'
#print axioms Quintessence.C412.no_store_wide_brickL
#print axioms Quintessence.C412.inv_metaC
#print axioms Quintessence.C412.frozen_writer_set_fixedC
#print axioms Quintessence.C412.perm_grant_irrevC
#print axioms Quintessence.C412.step_rel_monoC
#print axioms Quintessence.C412.no_store_wide_brickC
-- CoreRen
#print axioms Quintessence.C412.metaCommitRL_slot_alphaL
#print axioms Quintessence.C412.metaCommitRL_renC
#print axioms Quintessence.C412.step_renC
#print axioms Quintessence.C412.steps_renC
#print axioms Quintessence.C412.reachable_renC
#print axioms Quintessence.C412.mintRenamingRC
#print axioms Quintessence.C412.mint_requests_fixedC
#print axioms Quintessence.C412.mintRenamingC
#print axioms Quintessence.C412.mintRenamingC_equiv
#print axioms Quintessence.C412.vetoB_subL
#print axioms Quintessence.C412.vetoV_subL
#print axioms Quintessence.C412.fuelMintInvariantC
-- CoreLogic
#print axioms Quintessence.C412.metaCommitRL_install_iffL
#print axioms Quintessence.C412.instantiateL_spec
#print axioms Quintessence.C412.fuel_exhaustionL
#print axioms Quintessence.C412.frameC
#print axioms Quintessence.C412.eval_total_illsortedC
#print axioms Quintessence.C412.atom_illsorted_falseDC
#print axioms Quintessence.C412.Cex.p9_checksC
-- VecC
#print axioms Quintessence.C412.Cex.τ1_stepC
#print axioms Quintessence.C412.Cex.τ2_stepC
#print axioms Quintessence.C412.Cex.τ2_reachableC
#print axioms Quintessence.C412.Cex.inv_id_attack_blocked_RC
#print axioms Quintessence.C412.Cex.nores_attack_blocked_RC
#print axioms Quintessence.C412.Cex.nores_code_constant_blocked_RC
#print axioms Quintessence.C412.Cex.kmap_stepC
#print axioms Quintessence.C412.Cex.frozen_sealed_reachableC
#print axioms Quintessence.C412.Cex.ρF_stepC
#print axioms Quintessence.C412.Cex.ρF_reachableC
#print axioms Quintessence.C412.Cex.r2t1_blocked_repairedC
#print axioms Quintessence.C412.Cex.s1_stepC
#print axioms Quintessence.C412.Cex.inv_state_attack_blocked_RC
#print axioms Quintessence.C412.Cex.ρ1_stepC
#print axioms Quintessence.C412.Cex.dep_step2C
#print axioms Quintessence.C412.Cex.dep_step3C
#print axioms Quintessence.C412.Cex.ρ1_reachable_RC
#print axioms Quintessence.C412.Cex.σA_reachable_RC
#print axioms Quintessence.C412.Cex.σB_reachable_RC
#print axioms Quintessence.C412.Cex.p11_second_guard_RC
#print axioms Quintessence.C412.Cex.p11_second_guardC
#print axioms Quintessence.C412.Cex.e_step0C
#print axioms Quintessence.C412.Cex.e_step1C
#print axioms Quintessence.C412.Cex.e_step2C
#print axioms Quintessence.C412.Cex.ρE2_reachableC
#print axioms Quintessence.C412.Cex.e_vetoC
#print axioms Quintessence.C412.Cex.exposure_every_invocation_false_RC
#print axioms Quintessence.C412.Cex.fuel_exhaustion_instance_RC
#print axioms Quintessence.C412.Cex.classify_capped_instanceC
#print axioms Quintessence.C412.Cex.n1_meta_literal_RC
#print axioms Quintessence.C412.Cex.c13C
#print axioms Quintessence.C412.Cex.install_label_indicesC
#print axioms Quintessence.C412.Cex.s1_no_remintC
#print axioms Quintessence.C412.Cex.mint_renaming_repairedC
#print axioms Quintessence.C412.Cex.reachable_ren_instanceC
#print axioms Quintessence.C412.Cex.no_brick_instanceC
#print axioms Quintessence.C412.Cex.choice_dependence_inadmissibleC
#print axioms Quintessence.C412.Cex.mint_renaming_checkC
-- AccEMachine
#print axioms Quintessence.C412.WC.L0E_wc
#print axioms Quintessence.C412.WC.applyOp_wc
#print axioms Quintessence.C412.WC.applyOps_wc
#print axioms Quintessence.C412.WC.installFails_wc
#print axioms Quintessence.C412.WC.metaCommit_wc
#print axioms Quintessence.C412.WC.metaCommitRL_wc
#print axioms Quintessence.C412.WC.live_wc
#print axioms Quintessence.C412.WC.scope_wc
#print axioms Quintessence.C412.WC.admissible_wc
#print axioms Quintessence.C412.WC.trig_wc
#print axioms Quintessence.C412.WC.budgetHit_self
#print axioms Quintessence.C412.WC.budgetHit_wc
#print axioms Quintessence.C412.WC.vetoB_wc
#print axioms Quintessence.C412.WC.vetoV_wc
#print axioms Quintessence.C412.WC.invoke_wc
#print axioms Quintessence.C412.WC.invoke_inadmissible_wc
#print axioms Quintessence.C412.WC.metaCommitRL_L0E
#print axioms Quintessence.C412.WC.metaCommit_L0E
#print axioms Quintessence.C412.WC.applyOps_L0E
#print axioms Quintessence.C412.WC.scope_L0E
#print axioms Quintessence.C412.WC.live_L0E
#print axioms Quintessence.C412.WC.admissible_L0E
#print axioms Quintessence.C412.WC.invoke_inadmissible_L0E
#print axioms Quintessence.C412.WC.admAllocE_iff
#print axioms Quintessence.C412.WC.admAllocE_eq
#print axioms Quintessence.C412.WC.invoke_E_C
#print axioms Quintessence.C412.WC.invoke_congr_okE
#print axioms Quintessence.C412.WC.L0E_qsound
#print axioms Quintessence.C412.WC.reachE_good
#print axioms Quintessence.C412.WC.reachE_typed
-- AccEMach
#print axioms Quintessence.C412.E.metaCommitR_ok
#print axioms Quintessence.C412.E.step_stepG
#print axioms Quintessence.C412.E.steps_stepsG
#print axioms Quintessence.C412.E.reach_reachG
#print axioms Quintessence.C412.E.Steps.trans
#print axioms Quintessence.C412.E.Steps.single
#print axioms Quintessence.C412.E.Reachable.step
#print axioms Quintessence.C412.E.reachable_steps
#print axioms Quintessence.C412.E.reachable_genesis
#print axioms Quintessence.C412.E.good_of_reach
#print axioms Quintessence.C412.E.inv_type
#print axioms Quintessence.C412.E.inv_uniq
#print axioms Quintessence.C412.E.inv_type'
#print axioms Quintessence.C412.E.inv_typedFact
#print axioms Quintessence.C412.E.inv_id
#print axioms Quintessence.C412.E.inv_ent
#print axioms Quintessence.C412.E.defined_of_present
#print axioms Quintessence.C412.E.never_reminted
#print axioms Quintessence.C412.E.inv_seal
#print axioms Quintessence.C412.E.inv_frozen
#print axioms Quintessence.C412.E.frozen_steps
#print axioms Quintessence.C412.E.frozen_noninterference
#print axioms Quintessence.C412.E.perm_op
#print axioms Quintessence.C412.E.steps_perm_op
#print axioms Quintessence.C412.E.steps_perm_grant_irrev
#print axioms Quintessence.C412.E.inv_consent
#print axioms Quintessence.C412.E.admC_of_runC
#print axioms Quintessence.C412.E.step_of_admC
#print axioms Quintessence.C412.E.steps_of_kreach
#print axioms Quintessence.C412.E.meta_rows
#print axioms Quintessence.C412.E.wellShaped_of_okG
#print axioms Quintessence.C412.E.invoke_congr_ok
#print axioms Quintessence.C412.E.metaCommit_congr_ops
#print axioms Quintessence.C412.E.metaCommitRL_congr
#print axioms Quintessence.C412.E.runScriptL_mc1
#print axioms Quintessence.C412.E.a4L_of_a4
-- AccEKMap
#print axioms Quintessence.C412.E.Acc.kmap_hT
#print axioms Quintessence.C412.E.Acc.kmap_hS
#print axioms Quintessence.C412.E.Acc.invC_put
#print axioms Quintessence.C412.E.Acc.invC_remove
#print axioms Quintessence.C412.E.Acc.invoke_put
#print axioms Quintessence.C412.E.Acc.invoke_remove_present
#print axioms Quintessence.C412.E.Acc.invoke_remove_absent
#print axioms Quintessence.C412.E.Acc.invoke_malformed
#print axioms Quintessence.C412.E.Acc.typed_of
#print axioms Quintessence.C412.E.Acc.kinv
#print axioms Quintessence.C412.E.Acc.inv_effect
#print axioms Quintessence.C412.E.Acc.func_inv
#print axioms Quintessence.C412.E.Acc.a2_core
#print axioms Quintessence.C412.E.Acc.a3_core
#print axioms Quintessence.C412.E.Acc.a4_core
#print axioms Quintessence.C412.E.Acc.a1_core
#print axioms Quintessence.C412.E.Acc.t1_core
#print axioms Quintessence.C412.E.Acc.instantiateL_KMap_eq
#print axioms Quintessence.C412.E.Acc.instantiateC_KMap
#print axioms Quintessence.C412.E.Acc.kmap_r0
#print axioms Quintessence.C412.E.Acc.acc_kv_kmapRE
-- AccETB
#print axioms Quintessence.C412.E.Acc2.inv_meta
#print axioms Quintessence.C412.E.Acc2.inv_state_agree
#print axioms Quintessence.C412.E.Acc2.inv_state_holdsA
#print axioms Quintessence.C412.E.Acc2.tb_hT
#print axioms Quintessence.C412.E.Acc2.tb_hS
#print axioms Quintessence.C412.E.Acc2.invC_I
#print axioms Quintessence.C412.E.Acc2.invC_U
#print axioms Quintessence.C412.E.Acc2.invC_D
#print axioms Quintessence.C412.E.Acc2.invoke_ins
#print axioms Quintessence.C412.E.Acc2.invoke_upd
#print axioms Quintessence.C412.E.Acc2.invoke_del
#print axioms Quintessence.C412.E.Acc2.invoke_upd_absent
#print axioms Quintessence.C412.E.Acc2.invoke_del_absent
#print axioms Quintessence.C412.E.Acc2.invoke_ins_dup
#print axioms Quintessence.C412.E.Acc2.invoke_ins_any
#print axioms Quintessence.C412.E.Acc2.invoke_eq_malformed
#print axioms Quintessence.C412.E.Acc2.rel_new_meta
#print axioms Quintessence.C412.E.Acc2.guard_persist
#print axioms Quintessence.C412.E.Acc2.sorted_of
#print axioms Quintessence.C412.E.Acc2.guard_FTB
#print axioms Quintessence.C412.E.Acc2.grant_FTB
#print axioms Quintessence.C412.E.Acc2.relR0
#print axioms Quintessence.C412.E.Acc2.relT0
#print axioms Quintessence.C412.E.Acc2.R_in_C1
#print axioms Quintessence.C412.E.Acc2.R_in_C2
#print axioms Quintessence.C412.E.Acc2.R_in_cTot
#print axioms Quintessence.C412.E.Acc2.gd_ne
#print axioms Quintessence.C412.E.Acc2.tinv
#print axioms Quintessence.C412.E.Acc2.allA_of_ok
#print axioms Quintessence.C412.E.Acc2.user_unchanged
#print axioms Quintessence.C412.E.Acc2.rel_invoke
#print axioms Quintessence.C412.E.Acc2.tb_effect
#print axioms Quintessence.C412.E.Acc2.rid
#print axioms Quintessence.C412.E.Acc2.a2_core
#print axioms Quintessence.C412.E.Acc2.a5_core
#print axioms Quintessence.C412.E.Acc2.a3_core
#print axioms Quintessence.C412.E.Acc2.a4_core
#print axioms Quintessence.C412.E.Acc2.a1_core
#print axioms Quintessence.C412.E.Acc2.t1_core
#print axioms Quintessence.C412.E.Acc2.instantiateL_KTB_eq
#print axioms Quintessence.C412.E.Acc2.tb_r0
#print axioms Quintessence.C412.E.Acc2.acc_tbRE
-- AccEGR
#print axioms Quintessence.C412.E.AccGR.inv_fresh_meta
#print axioms Quintessence.C412.E.AccGR.rel_new_meta
#print axioms Quintessence.C412.E.AccGR.guard_persist
#print axioms Quintessence.C412.E.AccGR.inv_meta
#print axioms Quintessence.C412.E.AccGR.inv_stateC
#print axioms Quintessence.C412.E.AccGR.inv_state_holds
#print axioms Quintessence.C412.E.AccGR.gr_hT
#print axioms Quintessence.C412.E.AccGR.gr_hS
#print axioms Quintessence.C412.E.AccGR.invC_gr
#print axioms Quintessence.C412.E.AccGR.invoke_addV
#print axioms Quintessence.C412.E.AccGR.invoke_addV_inadm
#print axioms Quintessence.C412.E.AccGR.invoke_remV_present
#print axioms Quintessence.C412.E.AccGR.invoke_remV_absent
#print axioms Quintessence.C412.E.AccGR.invoke_addE_ok
#print axioms Quintessence.C412.E.AccGR.invoke_addE_absent
#print axioms Quintessence.C412.E.AccGR.invoke_remE_present
#print axioms Quintessence.C412.E.AccGR.invoke_remE_absent
#print axioms Quintessence.C412.E.AccGR.invoke_eq_malformed
#print axioms Quintessence.C412.E.AccGR.argIds_of_ok
#print axioms Quintessence.C412.E.AccGR.gd_ne
#print axioms Quintessence.C412.E.AccGR.relV0
#print axioms Quintessence.C412.E.AccGR.relE0
#print axioms Quintessence.C412.E.AccGR.typedV
#print axioms Quintessence.C412.E.AccGR.typedE
#print axioms Quintessence.C412.E.AccGR.ginv
#print axioms Quintessence.C412.E.AccGR.user_unchanged
#print axioms Quintessence.C412.E.AccGR.gr_effect
#print axioms Quintessence.C412.E.AccGR.rowsV_step
#print axioms Quintessence.C412.E.AccGR.vnorel
#print axioms Quintessence.C412.E.AccGR.a2_core
#print axioms Quintessence.C412.E.AccGR.a5_core
#print axioms Quintessence.C412.E.AccGR.a3_core
#print axioms Quintessence.C412.E.AccGR.a4_core
#print axioms Quintessence.C412.E.AccGR.a1_core
#print axioms Quintessence.C412.E.AccGR.t1_core
#print axioms Quintessence.C412.E.AccGR.instantiateL_KGr_eq
#print axioms Quintessence.C412.E.AccGR.instantiateC_KGr
#print axioms Quintessence.C412.E.AccGR.kgr_r0
#print axioms Quintessence.C412.E.AccGR.acc_grRE
-- AccETR
#print axioms Quintessence.C412.E.AccTR.inv_meta
#print axioms Quintessence.C412.E.AccTR.inv_fresh_meta
#print axioms Quintessence.C412.E.AccTR.rel_new_meta
#print axioms Quintessence.C412.E.AccTR.guard_persist
#print axioms Quintessence.C412.E.AccTR.inv_state_agree
#print axioms Quintessence.C412.E.AccTR.inv_state_holds
#print axioms Quintessence.C412.E.AccTR.vetoV_sound
#print axioms Quintessence.C412.E.AccTR.grd_agree
#print axioms Quintessence.C412.E.AccTR.tr_hT
#print axioms Quintessence.C412.E.AccTR.tr_hS
#print axioms Quintessence.C412.E.AccTR.invC_tr
#print axioms Quintessence.C412.E.AccTR.init_no_ok
#print axioms Quintessence.C412.E.AccTR.invoke_del_ok
#print axioms Quintessence.C412.E.AccTR.invoke_del_fail
#print axioms Quintessence.C412.E.AccTR.invoke_ins_ok
#print axioms Quintessence.C412.E.AccTR.invoke_ins_inadm
#print axioms Quintessence.C412.E.AccTR.invoke_ins_fail
#print axioms Quintessence.C412.E.AccTR.invoke_mv_ok
#print axioms Quintessence.C412.E.AccTR.invoke_mv_fail
#print axioms Quintessence.C412.E.AccTR.invoke_eq_malformed
#print axioms Quintessence.C412.E.AccTR.root_step
#print axioms Quintessence.C412.E.AccTR.typedN
#print axioms Quintessence.C412.E.AccTR.typedR
#print axioms Quintessence.C412.E.AccTR.typedC
#print axioms Quintessence.C412.E.AccTR.gd_ne
#print axioms Quintessence.C412.E.AccTR.s1_mem
#print axioms Quintessence.C412.E.AccTR.rows_s1
#print axioms Quintessence.C412.E.AccTR.tf_of
#print axioms Quintessence.C412.E.AccTR.root_inv
#print axioms Quintessence.C412.E.AccTR.trinv
#print axioms Quintessence.C412.E.AccTR.core9_ok2
#print axioms Quintessence.C412.E.AccTR.userU
#print axioms Quintessence.C412.E.AccTR.tr_effect
#print axioms Quintessence.C412.E.AccTR.hd6
#print axioms Quintessence.C412.E.AccTR.rowsN_step
#print axioms Quintessence.C412.E.AccTR.nnorel
#print axioms Quintessence.C412.E.AccTR.sigma_alpha
#print axioms Quintessence.C412.E.AccTR.a2_core
#print axioms Quintessence.C412.E.AccTR.a5_core
#print axioms Quintessence.C412.E.AccTR.a3_core
#print axioms Quintessence.C412.E.AccTR.a4_core
#print axioms Quintessence.C412.E.AccTR.a1_core
#print axioms Quintessence.C412.E.AccTR.t1_core
#print axioms Quintessence.C412.E.AccTR.hT0
#print axioms Quintessence.C412.E.AccTR.hS0
#print axioms Quintessence.C412.E.AccTR.instantiateC_KTR
#print axioms Quintessence.C412.E.AccTR.acc_trRE
-- AccEAlloc
#print axioms Quintessence.C412.AccRCE_eq
#print axioms Quintessence.C412.E.Acc.instantiateCE_KMap
#print axioms Quintessence.C412.E.Acc.acc_kv_kmapE
#print axioms Quintessence.C412.E.Acc2.acc_tbE
#print axioms Quintessence.C412.E.AccGR.acc_grE
#print axioms Quintessence.C412.E.AccTR.instantiateCE_KTR
#print axioms Quintessence.C412.E.AccTR.acc_trE
-- AccEM103
#print axioms Quintessence.C412.M103.termOK_ren
#print axioms Quintessence.C412.M103.startOK_ren
#print axioms Quintessence.C412.M103.tcFree_ren
#print axioms Quintessence.C412.M103.safe_ren
#print axioms Quintessence.C412.M103.sigmaC_iff
#print axioms Quintessence.C412.M103.a1C_of_a1
#print axioms Quintessence.C412.M103.t2C_of_t2
#print axioms Quintessence.C412.M103.agree_of_list
#print axioms Quintessence.C412.M103.SKV_inv_safe
#print axioms Quintessence.C412.M103.STB_inv_safe
#print axioms Quintessence.C412.M103.SGR_inv_safe
#print axioms Quintessence.C412.M103.STR_inv_safe
#print axioms Quintessence.C412.M103.STR_inv_not_tcFree
#print axioms Quintessence.C412.E.Acc.acc_kv_kmapEE
#print axioms Quintessence.C412.E.Acc2.acc_tbEE
#print axioms Quintessence.C412.E.AccGR.acc_grEE
#print axioms Quintessence.C412.E.AccTR.acc_trEE
-- RespPersist
#print axioms Quintessence.C412.Persist.tReg_adm
#print axioms Quintessence.C412.Persist.tReg_apply
#print axioms Quintessence.C412.Persist.sV_alloc
#print axioms Quintessence.C412.Persist.genesis_not_after_sV
#print axioms Quintessence.C412.Persist.rollback_loses_ackC
#print axioms Quintessence.C412.Persist.background_loses_ackC
#print axioms Quintessence.C412.Persist.rollback_loses_ackC_instance
-- Resp
#print axioms Quintessence.C412.Resp.mint_requests_fixedC
#print axioms Quintessence.C412.Resp.mintRenamingC
#print axioms Quintessence.C412.Resp.HOf_liveC
#print axioms Quintessence.C412.Resp.vetoB_subL
#print axioms Quintessence.C412.Resp.vetoV_subL
#print axioms Quintessence.C412.Resp.veto_liveL
#print axioms Quintessence.C412.Resp.IOf_not_zsC
#print axioms Quintessence.C412.Resp.invoke_label_genericC
#print axioms Quintessence.C412.Resp.invoke_fail_label_boundC
#print axioms Quintessence.C412.Resp.resp_idents_allocC
#print axioms Quintessence.C412.Resp.resp_idents_alloc_metaC
#print axioms Quintessence.C412.Resp.admissible_iffC
#print axioms Quintessence.C412.Resp.relabelC
#print axioms Quintessence.C412.Resp.fail_label_choice_indepC
#print axioms Quintessence.C412.Resp.metaCommitRL_renC
#print axioms Quintessence.C412.Resp.mintRenamingRC
#print axioms Quintessence.C412.Resp.relabel_metaC
#print axioms Quintessence.C412.Resp.fail_label_choice_indep_metaC
#print axioms Quintessence.C412.Resp.gen_allocC
#print axioms Quintessence.C412.Resp.evalQC_idents_closed
#print axioms Quintessence.C412.Resp.facts_fix_allocC
#print axioms Quintessence.C412.Resp.obs_idents_allocC
#print axioms Quintessence.C412.Resp.obs_idents_alloc_stC
#print axioms Quintessence.C412.Resp.Cex.install_label_indicesC
#print axioms Quintessence.C412.Resp.Cex.s1_no_remintC
#print axioms Quintessence.C412.Resp.Cex.fail_meta_instanceC
#print axioms Quintessence.C412.Resp.Cex.observer_repaired_instanceC
-- Tmpl
#print axioms Quintessence.C412.Tmpl.KReachL_spec
#print axioms Quintessence.C412.Tmpl.runs_KReachRL
#print axioms Quintessence.C412.Tmpl.runs_frozenL
#print axioms Quintessence.C412.Tmpl.A2L_def
#print axioms Quintessence.C412.Tmpl.A3L_def
#print axioms Quintessence.C412.Tmpl.A4L_def
#print axioms Quintessence.C412.Tmpl.A5L_def
#print axioms Quintessence.C412.Tmpl.A4L_L0C_def
-- TmplUtv
#print axioms Quintessence.C412.Utv.applyOp_newL
#print axioms Quintessence.C412.Utv.applyOp_freshL
#print axioms Quintessence.C412.Utv.Old.mono
#print axioms Quintessence.C412.Utv.winv_init
#print axioms Quintessence.C412.Utv.applyOp_uinv
#print axioms Quintessence.C412.Utv.applyOps_uinv
#print axioms Quintessence.C412.Utv.metaCommitRL_uinv
#print axioms Quintessence.C412.Utv.invoke_uinv
#print axioms Quintessence.C412.Utv.runScriptL_uinv
#print axioms Quintessence.C412.Utv.utv_sigma0_no_granted_guardL
#print axioms Quintessence.C412.Utv.utv_sigma0_no_granted_guardC
#print axioms Quintessence.C412.Utv.utv_sigma0_no_granted_guard5
-- TmplThNV
#print axioms Quintessence.C412.ThNV.trajL_L0
#print axioms Quintessence.C412.ThNV.trajL_kreach
#print axioms Quintessence.C412.ThNV.thnv_alphaRL
#print axioms Quintessence.C412.ThNV.thnv_trajRL
#print axioms Quintessence.C412.ThNV.invoke_veto_neL
#print axioms Quintessence.C412.ThNV.noGrantedGuard_invokeL
#print axioms Quintessence.C412.ThNV.noGrantedGuard_trajL
#print axioms Quintessence.C412.ThNV.not_vetoByGrantL
#print axioms Quintessence.C412.ThNV.thnv_traj_existsRL
#print axioms Quintessence.C412.ThNV.thnv_coreRL
#print axioms Quintessence.C412.ThNV.accRKC_castInv
#print axioms Quintessence.C412.ThNV.thnv_regFIC
#print axioms Quintessence.C412.ThNV.thnv_regFI_HC
#print axioms Quintessence.C412.ThNV.thnv_regFI_utv_ownerC
#print axioms Quintessence.C412.ThNV.kmapC_noGrantedGuard
#print axioms Quintessence.C412.ThNV.kmapC_noGrantedGuard_A0C
-- TmplFrozen
#print axioms Quintessence.C412.Frozen.self_guard_persistsC
#print axioms Quintessence.C412.Frozen.frozen_guards_constantC
#print axioms Quintessence.C412.Frozen.runScriptC_steps
#print axioms Quintessence.C412.Frozen.frozen_guards_constant_accC
#print axioms Quintessence.C412.Frozen.frozen_guards_constant_accC₂
#print axioms Quintessence.C412.Frozen.frozen_guards_constantC_nonvacuous
