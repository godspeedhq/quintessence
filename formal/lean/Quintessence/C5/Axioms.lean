import Quintessence.C5.Conservative
import Quintessence.C5.Run
import Quintessence.C5.ObsGen
import Quintessence.C5.Cost5
import Quintessence.C5.WF
import Quintessence.C5.InvokeEq
import Quintessence.C5.Mint
import Quintessence.C5.Anti5
import Quintessence.C5.MetaUp
import Quintessence.C5.SetExt
import Quintessence.C5.Perm
import Quintessence.C5.Fuel
import Quintessence.C5.ThG
import Quintessence.C5.ThGA
import Quintessence.C5.ThGOp
import Quintessence.C5.Good
import Quintessence.C5.Frozen
import Quintessence.C5.Exposure
import Quintessence.C5.ThNV
import Quintessence.C5.InvType
import Quintessence.C5.Vec5
import Quintessence.C5.Utv5
import Quintessence.C5.Resp5
import Quintessence.C5.RespI5
import Quintessence.C5.FrozenCor5
import Quintessence.C5.Safe5
import Quintessence.C5.MetaUpR
import Quintessence.C5.ThGW5
import Quintessence.C5.Lemmas5
import Quintessence.C5.Vec9
import Quintessence.C5.Cost5Rows
import Quintessence.C5.AllocWF5
import Quintessence.C5.Slot5
import Quintessence.C5.ThGCl5
import Quintessence.C5.Persist5
import Quintessence.C5.MetaSetext5
import Quintessence.C5.WRho5
import Quintessence.C5.KMapNV5
import Quintessence.C5.Coop5KMap
import Quintessence.C5.Reg5

/-! Axiom audit for the C-5 phase-1 to phase-12 key theorems (expected: at most `propext`,
`Classical.choice`, `Quot.sound`; no `sorryAx`). -/

open Quintessence.C5

#print axioms Quintessence.C5.leVal_total
#print axioms Quintessence.C5.leVal_antisymm
#print axioms Quintessence.C5.ltVal_trans
#print axioms Quintessence.C5.ops_ren_invariant
#print axioms Quintessence.C5.eval_up_L0E
#print axioms Quintessence.C5.evalQ_up_L0E
#print axioms Quintessence.C5.eval_generic
#print axioms Quintessence.C5.evalQ_generic
#print axioms Quintessence.C5.inC_inj
#print axioms Quintessence.C5.inArgs_inj
#print axioms Quintessence.C5.inC_ren
#print axioms Quintessence.C5.inC_matches
#print axioms Quintessence.C5.d1_equivariant
#print axioms Quintessence.C5.Run.run_invoke
#print axioms Quintessence.C5.Run.run_reachable
#print axioms Quintessence.C5.Run.run_dup_shape
#print axioms Quintessence.C5.Run.e7_conj

-- phase 2
#print axioms Quintessence.C5.catAgg_setEq
#print axioms Quintessence.C5.catOf_setEq
#print axioms Quintessence.C5.sumOf_perm
#print axioms Quintessence.C5.ltVal_eq_ltV_key
#print axioms Quintessence.C5.mixed_sorts_order_dependent
#print axioms Quintessence.C5.equal_keys_order_dependent
#print axioms Quintessence.C5.evalD_rel
#print axioms Quintessence.C5.eval_generic_set
#print axioms Quintessence.C5.evalQ_generic_set
#print axioms Quintessence.C5.set_extensionality5
#print axioms Quintessence.C5.set_extensionalityQ5
#print axioms Quintessence.C5.observe_generic
#print axioms Quintessence.C5.g1b_observer
#print axioms Quintessence.C5.observe_setext
#print axioms Quintessence.C5.Emb.invoke_up
#print axioms Quintessence.C5.Emb.step_up
#print axioms Quintessence.C5.invoke_up_L0E
#print axioms Quintessence.C5.costE5_up
#print axioms Quintessence.C5.cost5_up
#print axioms Quintessence.C5.costQU5_up
#print axioms Quintessence.C5.invoke_up_L0E5
#print axioms Quintessence.C5.hc_antitone
#print axioms Quintessence.C5.eval_congr5
#print axioms Quintessence.C5.evalQ_congr5
#print axioms Quintessence.C5.locality5
#print axioms Quintessence.C5.query_locality5

-- phase 3
#print axioms Quintessence.C5.letOK_noShadow
#print axioms Quintessence.C5.letOK_prefix
#print axioms Quintessence.C5.query_prefix_distinct
#print axioms Quintessence.C5.wfSeq_letOK
#print axioms Quintessence.C5.rebind_rejected
#print axioms Quintessence.C5.Run.run_commitB
#print axioms Quintessence.C5.dropB_self
#print axioms Quintessence.C5.costE5_rel
#print axioms Quintessence.C5.costU5_rel
#print axioms Quintessence.C5.costQU5_rel
#print axioms Quintessence.C5.cost5_generic
#print axioms Quintessence.C5.costU5_congr
#print axioms Quintessence.C5.costQU5_congr
#print axioms Quintessence.C5.cost_locality5
#print axioms Quintessence.C5.cost_setext5
#print axioms Quintessence.C5.LRen.invoke_ren
#print axioms Quintessence.C5.LRen.stepInv_ren
#print axioms Quintessence.C5.invoke_ren_L5E
#print axioms Quintessence.C5.stepInv_ren_L5E
#print axioms Quintessence.C5.LRen.applyOp_ren
#print axioms Quintessence.C5.LRen.metaCommitP_ren
#print axioms Quintessence.C5.LRen.step_ren
#print axioms Quintessence.C5.LRen.steps_ren
#print axioms Quintessence.C5.LRen.reachable_ren
#print axioms Quintessence.C5.metaOK_L5
#print axioms Quintessence.C5.metaCommitP_ren_L5E
#print axioms Quintessence.C5.steps_ren_L5E
#print axioms Quintessence.C5.reachable_ren_L5E
#print axioms Quintessence.C5.LRen.mintRenaming
#print axioms Quintessence.C5.LRen.mintRenamingMeta
#print axioms Quintessence.C5.mintRenaming_L5E
#print axioms Quintessence.C5.mintRenamingMeta_L5E
#print axioms Quintessence.C5.costE5_anti
#print axioms Quintessence.C5.costU5_anti
#print axioms Quintessence.C5.costQU5_anti
#print axioms Quintessence.C5.cost5_le
#print axioms Quintessence.C5.Emb.codeOK_up
#print axioms Quintessence.C5.Emb.applyOp_up
#print axioms Quintessence.C5.Emb.metaCommitP_up
#print axioms Quintessence.C5.Emb.step_up_any
#print axioms Quintessence.C5.Emb.reachable_up
#print axioms Quintessence.C5.metaOK_L0E
#print axioms Quintessence.C5.metaCommitP_up_L0E5
#print axioms Quintessence.C5.reachable_up_L0E5
#print axioms Quintessence.C5.LSet.outcome_dependence
#print axioms Quintessence.C5.LSet.invoke_setext
#print axioms Quintessence.C5.LSet.same_state_same_result
#print axioms Quintessence.C5.LSet.frame
#print axioms Quintessence.C5.LSet.frame_progS
#print axioms Quintessence.C5.lsetL5E
#print axioms Quintessence.C5.outcome_dependence_L5E
#print axioms Quintessence.C5.invoke_setext_L5E
#print axioms Quintessence.C5.same_state_same_result_L5E
#print axioms Quintessence.C5.frame_L5E
#print axioms Quintessence.C5.invoke_ok5
#print axioms Quintessence.C5.invoke_nonuser5
#print axioms Quintessence.C5.meta_user5
#print axioms Quintessence.C5.perm_op5
#print axioms Quintessence.C5.perm_grant_irrev5
#print axioms Quintessence.C5.steps_perm_op5
#print axioms Quintessence.C5.steps_perm_grant_irrev5
#print axioms Quintessence.C5.sovereignty5
#print axioms Quintessence.C5.fuel_exhaustion5
#print axioms Quintessence.C5.fuel_respected5
#print axioms Quintessence.C5.foreign_verdict_dependence5
#print axioms Quintessence.C5.fuel_exhaustion_L5E
#print axioms Quintessence.C5.fuel_respected_L5E
#print axioms Quintessence.C5.foreign_verdict_dependence_L5E
#print axioms Quintessence.C5.fuel_mint_invariant_L5E
#print axioms Quintessence.C5.LRen.runC5_conj
#print axioms Quintessence.C5.LRen.kreach5_conj
#print axioms Quintessence.C5.LRen.runScript5_conj
#print axioms Quintessence.C5.thG_obs5
#print axioms Quintessence.C5.thG_obs5_L5E

-- phase 6
#print axioms Quintessence.C5.LInv.conj5
#print axioms Quintessence.C5.LInv.adm5_conj
#print axioms Quintessence.C5.adm5_Alloc05
#print axioms Quintessence.C5.thG_obsA5
#print axioms Quintessence.C5.thG_obsA5_L5E
#print axioms Quintessence.C5.thG_obs_cleanA5
#print axioms Quintessence.C5.thG_obs_cleanA5_L5E
#print axioms Quintessence.C5.thG_obsD5
#print axioms Quintessence.C5.thG_obsD5_L5E
#print axioms Quintessence.C5.domD1_closed
#print axioms Quintessence.C5.accObsA5_K1
#print axioms Quintessence.C5.k1_run
#print axioms Quintessence.C5.thG_nonvacuous5
#print axioms Quintessence.C5.AccK5.toObs
#print axioms Quintessence.C5.thG_op5
#print axioms Quintessence.C5.thG_op5_L5E
#print axioms Quintessence.C5.G.invoke_ok
#print axioms Quintessence.C5.G.metaCommitP_ok
#print axioms Quintessence.C5.G.good_reachable
#print axioms Quintessence.C5.G.MetaInv_reachable
#print axioms Quintessence.C5.G.typed_reachable
#print axioms Quintessence.C5.G.meta_user
#print axioms Quintessence.C5.G.invoke_nonuser
#print axioms Quintessence.C5.G.inv_id
#print axioms Quintessence.C5.G.inv_ent
#print axioms Quintessence.C5.G.inv_uniq
#print axioms Quintessence.C5.G.never_reminted
#print axioms Quintessence.C5.G.no_resurrection
#print axioms Quintessence.C5.G.inv_seal
#print axioms Quintessence.C5.G.inv_frozen
#print axioms Quintessence.C5.G.frozen_steps
#print axioms Quintessence.C5.G.frozen_writer_set_fixed
#print axioms Quintessence.C5.G.frozen_noninterference
#print axioms Quintessence.C5.G.inv_consent
#print axioms Quintessence.C5.G.no_orphaned_veto
#print axioms Quintessence.C5.G.foreign_verdict_dependence
#print axioms Quintessence.C5.G.exposure_bound
#print axioms Quintessence.C5.G.classify_capped_guard
#print axioms Quintessence.C5.G.classify_capped
#print axioms Quintessence.C5.local_L5E
#print axioms Quintessence.C5.good_reachable_L5E
#print axioms Quintessence.C5.inv_consent_L5E
#print axioms Quintessence.C5.foreign_verdict_dependence_reach_L5E
#print axioms Quintessence.C5.exposure_bound_L5E
#print axioms Quintessence.C5.inv_frozen_L5E
#print axioms Quintessence.C5.frozen_writer_set_fixed_L5E
#print axioms Quintessence.C5.thnv_alpha5
#print axioms Quintessence.C5.thnv_traj5
#print axioms Quintessence.C5.thnv_traj_exists5
#print axioms Quintessence.C5.thnv_core5
#print axioms Quintessence.C5.thnv_core5_L5E
-- phase 7
#print axioms Quintessence.C5.qsound_L5
#print axioms Quintessence.C5.typed_reachable_L5E
#print axioms Quintessence.C5.typed_reachable_L5
#print axioms Quintessence.C5.eval_prin5
#print axioms Quintessence.C5.G.meta_new_guards
#print axioms Quintessence.C5.G.inv_state
#print axioms Quintessence.C5.inv_state_L5E
#print axioms Quintessence.C5.Vec.inv_id_attack_blocked5
#print axioms Quintessence.C5.Vec.nores_attack_blocked5
#print axioms Quintessence.C5.Vec.nores_code_constant_blocked5
#print axioms Quintessence.C5.Vec.inv_state_attack_blocked5
#print axioms Quintessence.C5.Vec.dep_pair_agrees5
#print axioms Quintessence.C5.Vec.p11_second_guard5
#print axioms Quintessence.C5.Vec.exposure_every_invocation_false5
#print axioms Quintessence.C5.Vec.fuel_exhaustion_instance5
#print axioms Quintessence.C5.Vec.z4_blocked5
#print axioms Quintessence.C5.Vec.eval_total5
#print axioms Quintessence.C5.Vec.atom_illsorted_false5
#print axioms Quintessence.C5.Vec.p9_checks5
#print axioms Quintessence.C5.utv_sigma0_no_granted_guard5
#print axioms Quintessence.C5.thnv_utv_owner5
#print axioms Quintessence.C5.thnv_utv_owner5_L5E
#print axioms Quintessence.C5.installIdx_ne_nil_iff
#print axioms Quintessence.C5.metaCommit_eq_liftIdx
#print axioms Quintessence.C5.guardIdx_lt
#print axioms Quintessence.C5.guardIdx_congr
#print axioms Quintessence.C5.metaCommitP45_ok
#print axioms Quintessence.C5.Emb.guardIdx_up
#print axioms Quintessence.C5.Emb.metaCommit_up
#print axioms Quintessence.C5.LRen.guardIdx_ren
#print axioms Quintessence.C5.LRen.metaCommit_ren
#print axioms Quintessence.C5.G.metaCommit_ok
#print axioms Quintessence.C5.Resp.resp_idents_alloc_meta5
#print axioms Quintessence.C5.Resp.relabel_meta5
#print axioms Quintessence.C5.Resp.fail_label_choice_indep_meta5
#print axioms Quintessence.C5.Resp.hasRen_L5E
#print axioms Quintessence.C5.Resp.fail_label_choice_indep_meta_L5E
#print axioms Quintessence.C5.Resp.gen_alloc5
#print axioms Quintessence.C5.Resp.obs_idents_alloc5
#print axioms Quintessence.C5.Resp.install_label_choice_indep5
#print axioms Quintessence.C5.Resp.install_label_indices5
#print axioms Quintessence.C5.Resp.s1_no_remint5
#print axioms Quintessence.C5.Resp.fail_meta_instance5
#print axioms Quintessence.C5.Vec.q1_checks5
#print axioms Quintessence.C5.Vec.q1_frozen_sealed5
#print axioms Quintessence.C5.Vec.rel_arg_run5
-- phase 9
#print axioms Quintessence.C5.LRen.code_subst_ren
#print axioms Quintessence.C5.LRen.resolveP_ren
#print axioms Quintessence.C5.LRen.resolveOne_fix
#print axioms Quintessence.C5.LRen.metaCommitP_slot_alpha
#print axioms Quintessence.C5.Vec.q1_setup_stepR5
#print axioms Quintessence.C5.Vec.Q1s_reachable5
#print axioms Quintessence.C5.Resp.invoke_label_generic5
#print axioms Quintessence.C5.Resp.invoke_fail_label_bound5
#print axioms Quintessence.C5.Resp.resp_idents_alloc_inv5
#print axioms Quintessence.C5.Resp.relabel5
#print axioms Quintessence.C5.Resp.fail_label_choice_indep_inv5
#print axioms Quintessence.C5.Resp.resp_idents_alloc_inv_L5E
#print axioms Quintessence.C5.Resp.fail_label_choice_indep_inv_L5E
#print axioms Quintessence.C5.Resp.fail_inv_instance5
#print axioms Quintessence.C5.G.self_guard_persists5
#print axioms Quintessence.C5.G.frozen_guards_constant5
#print axioms Quintessence.C5.runScript5_steps
#print axioms Quintessence.C5.kreach5_steps
#print axioms Quintessence.C5.frozen_guards_constant_acc5
#print axioms Quintessence.C5.frozen_guards_constant_acc5₂
#print axioms Quintessence.C5.Vec.frozen_self_guard_literal5
#print axioms Quintessence.C5.Vec.frozen_guards_constant_nonvacuous5
#print axioms Quintessence.C5.let_transfer5
#print axioms Quintessence.C5.letCat_transfer5
#print axioms Quintessence.C5.stateC_letSum5
#print axioms Quintessence.C5.evalD_eq_of_safe5
#print axioms Quintessence.C5.safe_of_tcFree5
#print axioms Quintessence.C5.eval_eq_of_safe5
#print axioms Quintessence.C5.eval_eq_of_tcFree5
#print axioms Quintessence.C5.wfSeq_safe5
#print axioms Quintessence.C5.safe5_let_start
#print axioms Quintessence.C5.Emb.metaCommitR_up
#print axioms Quintessence.C5.Emb.metaCommitRL_base
#print axioms Quintessence.C5.Emb.metaCommitR_up_base
#print axioms Quintessence.C5.Emb.stepR_up
#print axioms Quintessence.C5.Emb.reachableR_up
#print axioms Quintessence.C5.slotOK_L0E
#print axioms Quintessence.C5.metaCommitR_up_L0E5
#print axioms Quintessence.C5.reachableR_up_L0E5
#print axioms Quintessence.C5.Formula.up_ren
#print axioms Quintessence.C5.AccKFull5.toAccK5
#print axioms Quintessence.C5.thG_op5_full
#print axioms Quintessence.C5.invoke_code0
#print axioms Quintessence.C5.evalQ_q0
#print axioms Quintessence.C5.kid_mc_ok
#print axioms Quintessence.C5.findOp_Kid
#print axioms Quintessence.C5.accKFull5_Kid
#print axioms Quintessence.C5.thG_op_nonvacuous5
#print axioms Quintessence.C5.thnv_nonvacuous5
#print axioms Quintessence.C5.invoke_inadmissible_iff5
#print axioms Quintessence.C5.invoke_outs5
#print axioms Quintessence.C5.invoke_ctx5
#print axioms Quintessence.C5.invoke_sealed_spec5
#print axioms Quintessence.C5.invoke_dead_spec5
#print axioms Quintessence.C5.installFails_spec5
#print axioms Quintessence.C5.guardAuth_iff5
#print axioms Quintessence.C5.KReach5_spec
#print axioms Quintessence.C5.runs_frozen5
#print axioms Quintessence.C5.runC5_spec
#print axioms Quintessence.C5.instantiate5_spec
#print axioms Quintessence.C5.instantiate5_reachable
#print axioms Quintessence.C5.kreach5_reachable
#print axioms Quintessence.C5.allowedR5_frozen
#print axioms Quintessence.C5.allowedR5_owner
#print axioms Quintessence.C5.A2_5_def
#print axioms Quintessence.C5.A3_5_def
#print axioms Quintessence.C5.A4_5_def
#print axioms Quintessence.C5.A4D_5_def
#print axioms Quintessence.C5.A5_5_def
#print axioms Quintessence.C5.ctx_o_instance5
#print axioms Quintessence.C5.Vec.ρG1_reachable
#print axioms Quintessence.C5.Vec.t9_vectors5
#print axioms Quintessence.C5.Vec.t9a_generic5
#print axioms Quintessence.C5.Vec.t9b_generic5
#print axioms Quintessence.C5.tcost5_mul
#print axioms Quintessence.C5.tcost5_cat
#print axioms Quintessence.C5.tcost5_ser
#print axioms Quintessence.C5.tcost5_hash_str
#print axioms Quintessence.C5.hcU_pos
#print axioms Quintessence.C5.costE5_argRel
#print axioms Quintessence.C5.costE5_letSum
#print axioms Quintessence.C5.costE5_letCat
#print axioms Quintessence.C5.catCharge_ge_out
#print axioms Quintessence.C5.mem_litsI_rel
#print axioms Quintessence.C5.admissible_lit_false
#print axioms Quintessence.C5.adm5_iff
#print axioms Quintessence.C5.adm5_cost_indep
#print axioms Quintessence.C5.sigOK_iff
#print axioms Quintessence.C5.argctx_prog5
#print axioms Quintessence.C5.argctx_query5
#print axioms Quintessence.C5.argctx_constraint5

-- phase 11
#print axioms Quintessence.C5.Commit5.subst_congr5
#print axioms Quintessence.C5.LRen.commit_subst5
#print axioms Quintessence.C5.instS5_ren
#print axioms Quintessence.C5.STmpl5.kfix
#print axioms Quintessence.C5.STmpl5.uniform
#print axioms Quintessence.C5.STmpl5.uniform_L5E
#print axioms Quintessence.C5.adm5_AllocB5
#print axioms Quintessence.C5.allocB5_step
#print axioms Quintessence.C5.add_step5
#print axioms Quintessence.C5.not_acc_cl5
#print axioms Quintessence.C5.not_acc_cl_syn5
#print axioms Quintessence.C5.not_acc_cl_synK5
#print axioms Quintessence.C5.not_acc_cl_lt5
#print axioms Quintessence.C5.Persist5.step_iff_tx5
#print axioms Quintessence.C5.Persist5.committed_iff_reachable5
#print axioms Quintessence.C5.Persist5.tsys5_preserves
#print axioms Quintessence.C5.Persist5.persist_safe5
#print axioms Quintessence.C5.Persist5.persist_ack_durable5
#print axioms Quintessence.C5.Persist5.persist_no_reABA5
#print axioms Quintessence.C5.Persist5.persist_minted_fresh5
#print axioms Quintessence.C5.Persist5.persist_no_resurrection5
#print axioms Quintessence.C5.Persist5.persist_reachable_iff5
#print axioms Quintessence.C5.Persist5.persist_backend_independent5
#print axioms Quintessence.C5.Persist5.persist_cow_instance5
#print axioms Quintessence.C5.Persist5.persist_redo_instance5
#print axioms Quintessence.C5.Persist5.persist_crash_event5
#print axioms Quintessence.C5.Persist5.serial_D25
#print axioms Quintessence.C5.Persist5.trace_sysReach5
#print axioms Quintessence.C5.Persist5.tsys5_respects
#print axioms Quintessence.C5.Persist5.persist_safe_eq5
#print axioms Quintessence.C5.Persist5.persist_no_reABA_eq5
#print axioms Quintessence.C5.Persist5.persist_crash_event_eq5
#print axioms Quintessence.C5.Persist5.serial_D2_eq5
#print axioms Quintessence.C5.Persist5.rollback_loses_ack5
#print axioms Quintessence.C5.Persist5.background_loses_ack5
#print axioms Quintessence.C5.Persist5.rollback_loses_ack5_instance
#print axioms Quintessence.C5.Persist5.meta_setext5
#print axioms Quintessence.C5.Persist5.setext5_L5E
#print axioms Quintessence.C5.Persist5.persist_safe_eq5_L5E
#print axioms Quintessence.C5.Persist5.serial_D2_eq5_L5E
#print axioms Quintessence.C5.WRho.TR5_antitone
#print axioms Quintessence.C5.WRho.wRep5_spec
#print axioms Quintessence.C5.WRho.wRep5_spec_fix39
#print axioms Quintessence.C5.WRho.wRep5_unique
#print axioms Quintessence.C5.WRho.TR5_single
#print axioms Quintessence.C5.WRho.x4_narrowing
#print axioms Quintessence.C5.KM.invoke_put5
#print axioms Quintessence.C5.KM.invoke_remove_present5
#print axioms Quintessence.C5.KM.invoke_remove_absent5
#print axioms Quintessence.C5.KM.invoke_malformed5
#print axioms Quintessence.C5.KM.mc_script5
#print axioms Quintessence.C5.KM.instantiate_KMap5
#print axioms Quintessence.C5.KM.kinv5
#print axioms Quintessence.C5.KM.func_inv5
#print axioms Quintessence.C5.KM.accKFull5_KMap
#print axioms Quintessence.C5.KM.accK5_KMap
#print axioms Quintessence.C5.KM.kmap_run05
#print axioms Quintessence.C5.KM.thG_op_nonvacuous_KMap
#print axioms Quintessence.C5.Coop.workH5_up
#print axioms Quintessence.C5.Coop.wbitsH5_up
#print axioms Quintessence.C5.Coop.spaceH5_up
#print axioms Quintessence.C5.Coop.inAllow_up
#print axioms Quintessence.C5.Coop.coopStep5_up
#print axioms Quintessence.C5.Coop.coopStates5_up
#print axioms Quintessence.C5.Coop.induced5_up
#print axioms Quintessence.C5.Coop.evCharges5_up
#print axioms Quintessence.C5.Coop.coopRecords5_up
#print axioms Quintessence.C5.Coop.gradeCoop5_sound
#print axioms Quintessence.C5.Coop.gradeCoop5_of_SE
#print axioms Quintessence.C5.Coop.rec_up_mem
#print axioms Quintessence.C5.Coop.gradeCoopE_of_5_zero
#print axioms Quintessence.C5.Coop.kmapT5_ok
#print axioms Quintessence.C5.Coop.kmapT5_tau
#print axioms Quintessence.C5.Coop.kmap_grade_coop5
#print axioms Quintessence.C5.Coop.kmap_coop5_nonvacuous
#print axioms Quintessence.C5.Coop.σsf5_op
#print axioms Quintessence.C5.Coop.scriptSF_run5
#print axioms Quintessence.C5.Coop.ksft5_ok
#print axioms Quintessence.C5.Coop.slowfail_work_violation5
#print axioms Quintessence.C5.Coop.slowfail_grade_false5
#print axioms Quintessence.C5.Coop.slowfail_large_N5
#print axioms Quintessence.C5.Coop.slowfail_instance5
#print axioms Quintessence.C5X.SlowfailCa.slowfail_work_violation_ca
#print axioms Quintessence.C5X.RegEval.mem_qAll
#print axioms Quintessence.C5X.RegEval.mem_qInc
#print axioms Quintessence.C5X.RegEval.mem_qOne
#print axioms Quintessence.C5X.RegEval.mem_qGetR
#print axioms Quintessence.C5.Reg.invoke_step5
#print axioms Quintessence.C5.Reg.rows_step5
#print axioms Quintessence.C5.Reg.regVal_step5
#print axioms Quintessence.C5.Reg.getR5
-- C-5.6 freeze conditions: M-16 (query cost under the let prefix), M-17 (MO5 let test)
#print axioms Quintessence.C5.constraint_letOK5
#print axioms Quintessence.C5.LetCostEx.evalQ_q
#print axioms Quintessence.C5.LetCostEx.costQU5_q
#print axioms Quintessence.C5.LetCostEx.costQU5_q_gt
