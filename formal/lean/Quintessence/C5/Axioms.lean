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

/-! Axiom audit for the C-5 phase-1 to phase-5 key theorems (expected: at most `propext`,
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
