import Quintessence.C44.Accommodation2.TBMain
import Quintessence.C44.Accommodation2.GRHist
import Quintessence.C44.Accommodation2.ThGRen
import Quintessence.C44.Accommodation2.ThGDec
import Quintessence.C44.Accommodation2.ThG
import Quintessence.C44.Accommodation2.ThGKV
import Quintessence.C44.Accommodation2.ThGOp
import Quintessence.C44.Accommodation2.ThGCl

/-! F-015 axiom audit (Accommodation2). Every target must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). -/

-- Common
#print axioms Quintessence.C44.Acc2.script_transport
#print axioms Quintessence.C44.Acc2.zetaL_inj
-- S_TB
#print axioms Quintessence.C44.Acc2.metaCommit_TB7
#print axioms Quintessence.C44.Acc2.script_runTB
#print axioms Quintessence.C44.Acc2.eval_cTot_iff
#print axioms Quintessence.C44.Acc2.invoke_ins
#print axioms Quintessence.C44.Acc2.invoke_upd
#print axioms Quintessence.C44.Acc2.invoke_del
#print axioms Quintessence.C44.Acc2.tinv
#print axioms Quintessence.C44.Acc2.tb_effect
#print axioms Quintessence.C44.Acc2.rid
#print axioms Quintessence.C44.Acc2.a0_tb
#print axioms Quintessence.C44.Acc2.a1_core
#print axioms Quintessence.C44.Acc2.a2_core
#print axioms Quintessence.C44.Acc2.a3_core
#print axioms Quintessence.C44.Acc2.a4_core
#print axioms Quintessence.C44.Acc2.a5_core
#print axioms Quintessence.C44.Acc2.t1_core
#print axioms Quintessence.C44.Acc2.t2_tb
#print axioms Quintessence.C44.Acc2.lam_tb
#print axioms Quintessence.C44.Acc2.acc_tb
#print axioms Quintessence.C44.Acc2.acc_tb_hist
#print axioms Quintessence.C44.Acc2.tb_not_strict
#print axioms Quintessence.C44.Acc2.tb_nonvacuous
#print axioms Quintessence.C44.Acc2.STB_total
#print axioms Quintessence.C44.Acc2.STB_detFail
#print axioms Quintessence.C44.Acc2.STB_entsOK
#print axioms Quintessence.C44.Acc2.STB_closedA
#print axioms Quintessence.C44.Acc2.STB_permClosed
-- S_GR
#print axioms Quintessence.C44.AccGR.acc_gr
#print axioms Quintessence.C44.AccGR.acc_gr_hist
#print axioms Quintessence.C44.AccGR.gr_absent
#print axioms Quintessence.C44.AccGR.gr_nonvacuous
#print axioms Quintessence.C44.AccGR.SGR_total
#print axioms Quintessence.C44.AccGR.SGR_closedA
#print axioms Quintessence.C44.AccGR.SGR_detFail
#print axioms Quintessence.C44.AccGR.SGR_entsOK
#print axioms Quintessence.C44.AccGR.SGR_permClosed
#print axioms Quintessence.C44.AccGR.SGR_init
#print axioms Quintessence.C44.AccGR.scriptG_run
-- Th-G (MC-T10b/c)
#print axioms Quintessence.C44.ThG.metaCommitR_ren
#print axioms Quintessence.C44.ThG.admAlloc_conj
#print axioms Quintessence.C44.ThG.runC_conj
#print axioms Quintessence.C44.ThG.kreach_conj
#print axioms Quintessence.C44.ThG.runScript_conj
#print axioms Quintessence.C44.ThG.instantiate_conj
#print axioms Quintessence.C44.ThG.Dec.runQ_ren
#print axioms Quintessence.C44.ThG.thG_obs
#print axioms Quintessence.C44.ThG.thG_obs_clean
#print axioms Quintessence.C44.ThG.accK_kmap
#print axioms Quintessence.C44.ThG.thG_kv
#print axioms Quintessence.C44.ThG.thG_kv_nonvacuous
#print axioms Quintessence.C44.ThG.thG_op_ok
#print axioms Quintessence.C44.ThG.thG_op_kv_nonvacuous
#print axioms Quintessence.C44.ThG.admAlloc_B
#print axioms Quintessence.C44.ThG.listFn_lt
#print axioms Quintessence.C44.ThG.cl_not_equivariant
#print axioms Quintessence.C44.ThG.not_acc_cl
#print axioms Quintessence.C44.ThG.not_acc_cl_lt
