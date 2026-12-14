import Quintessence.C5.Conservative
import Quintessence.C5.Run
import Quintessence.C5.ObsGen
import Quintessence.C5.Cost5

/-! Axiom audit for the C-5 phase-1 and phase-2 key theorems (expected: at most `propext`,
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
