import Quintessence.C44.Accommodation2.TRCheck
import Quintessence.C44.Accommodation2.TRHist

/-! F-015 axiom audit, S_TR (MC-T24). Every target must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). -/

-- FS-13 obligations of S_TR
#print axioms Quintessence.C44.AccTR.STR_total
#print axioms Quintessence.C44.AccTR.STR_detFail
#print axioms Quintessence.C44.AccTR.STR_closedA
#print axioms Quintessence.C44.AccTR.STR_entsOK
#print axioms Quintessence.C44.AccTR.STR_permClosed
#print axioms Quintessence.C44.AccTR.STR_init
-- semantics of the tree operations and of Inv_TR
#print axioms Quintessence.C44.AccTR.tinv_ins
#print axioms Quintessence.C44.AccTR.tinv_del
#print axioms Quintessence.C44.AccTR.tinv_mv
#print axioms Quintessence.C44.AccTR.tc_anc
#print axioms Quintessence.C44.AccTR.evals_iff
#print axioms Quintessence.C44.AccTR.eval_TRoot
-- the template, its queries and guards
#print axioms Quintessence.C44.AccTR.tr_installR
#print axioms Quintessence.C44.AccTR.tr_init_all
#print axioms Quintessence.C44.AccTR.instantiate_KTR
#print axioms Quintessence.C44.AccTR.mem_qInsC
#print axioms Quintessence.C44.AccTR.mem_qDelC
#print axioms Quintessence.C44.AccTR.mem_qMvC
#print axioms Quintessence.C44.AccTR.eval_gCyc
#print axioms Quintessence.C44.AccTR.eval_gMvPos
#print axioms Quintessence.C44.AccTR.invoke_ins_ok
#print axioms Quintessence.C44.AccTR.invoke_del_ok
#print axioms Quintessence.C44.AccTR.invoke_mv_ok
#print axioms Quintessence.C44.AccTR.obs_children
-- run invariant and effect
#print axioms Quintessence.C44.AccTR.init_no_ok
#print axioms Quintessence.C44.AccTR.root_step
#print axioms Quintessence.C44.AccTR.trinv
#print axioms Quintessence.C44.AccTR.tr_effect
#print axioms Quintessence.C44.AccTR.nnorel
-- conditions and MC-T24
#print axioms Quintessence.C44.AccTR.a0_tr
#print axioms Quintessence.C44.AccTR.a1_core
#print axioms Quintessence.C44.AccTR.a2_core
#print axioms Quintessence.C44.AccTR.a3_core
#print axioms Quintessence.C44.AccTR.a4_core
#print axioms Quintessence.C44.AccTR.a5_core
#print axioms Quintessence.C44.AccTR.t1_core
#print axioms Quintessence.C44.AccTR.t2_tr
#print axioms Quintessence.C44.AccTR.lam_KTR
#print axioms Quintessence.C44.AccTR.acc_tr
#print axioms Quintessence.C44.AccTR.acc_tr_hist
#print axioms Quintessence.C44.AccTR.tr_nonvacuous
