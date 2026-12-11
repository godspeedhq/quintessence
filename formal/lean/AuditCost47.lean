import Quintessence.C47Cost.RHash
import Quintessence.C47Cost.CostLemmas
import Quintessence.C47Cost.KMapSym
import Quintessence.C47Cost.Slowfail
import Quintessence.C47Cost.GradeAM

/-! F-020 axiom audit (C-4.7 cost theorems). Every target must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). -/

#print axioms Quintessence.C47Cost.RHash7_antitone
#print axioms Quintessence.C47Cost.wRep7_spec
#print axioms Quintessence.C47Cost.t1_old_fails
#print axioms Quintessence.C47Cost.t1_new_ok
#print axioms Quintessence.C47Cost.put_wAll
#print axioms Quintessence.C47Cost.remove_wAll
#print axioms Quintessence.C47Cost.put_wbits
#print axioms Quintessence.C47Cost.remove_wbits
#print axioms Quintessence.C47Cost.space_le
#print axioms Quintessence.C47Cost.obs_get_le
#print axioms Quintessence.C47Cost.obs_keys_le
#print axioms Quintessence.C47Cost.kmap_grade_coop
#print axioms Quintessence.C47Cost.kmap_space_coop
#print axioms Quintessence.C47Cost.t1_family
#print axioms Quintessence.C47Cost.kmap_grade_ρ1_amended
#print axioms Quintessence.C47Cost.kmap_grade_ρ1_c0
#print axioms Quintessence.C47Cost.t1_old_fails_cMap
#print axioms Quintessence.C47Cost.gamma_ge
#print axioms Quintessence.C47Cost.eval_gamma_false
#print axioms Quintessence.C47Cost.domS_gamma_len
#print axioms Quintessence.C47Cost.workH_rem_sf_ge
#print axioms Quintessence.C47Cost.run_sf
#print axioms Quintessence.C47Cost.slowfail_work_violation
#print axioms Quintessence.C47Cost.slowfail_grade_false
#print axioms Quintessence.C47Cost.slowfail_large_N
#print axioms Quintessence.C47Cost.scriptSF_run
#print axioms Quintessence.C47Cost.slowfail_instance
#print axioms Quintessence.C47Cost.slowfail_instance_kmap
#print axioms Quintessence.C47Cost.junk_ge
#print axioms Quintessence.C47Cost.junk_dom_len
#print axioms Quintessence.C47Cost.junk_cost_all
#print axioms Quintessence.C47Cost.gradeAMCoop_prefix
#print axioms Quintessence.C47Cost.t1_old_am_ok
#print axioms Quintessence.C47Cost.t1_new_am_ok
#print axioms Quintessence.C47Cost.t1_am_c0
#print axioms Quintessence.C47Cost.driverScript_zero
