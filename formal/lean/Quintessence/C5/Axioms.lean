import Quintessence.C5.Conservative
import Quintessence.C5.Run

/-! Axiom audit for the C-5 phase-1 key theorems (expected: at most `propext`,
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
