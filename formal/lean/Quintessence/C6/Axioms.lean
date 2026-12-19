import Quintessence.C6.WF6
import Quintessence.C6.Cost6
import Quintessence.C6.Vec6

/-!
# C-6.2: axioms of the main M6-1, M6-2 and M6-7 theorems

Expected for every theorem: a subset of `[propext, Classical.choice, Quot.sound]` (Lean's standard
axioms). No `sorryAx`, no added axiom, no `native_decide` (`Lean.ofReduceBool`).
The `C6/NotInScope/` files (draft 1's `iser` and `MIN`/`MAX`) are deliberately not imported.
-/

-- M6-1: Β₆ (Δ-A1)
#print axioms Quintessence.C6.modV_range_pos
#print axioms Quintessence.C6.modV_range_neg
#print axioms Quintessence.C6.divV_mod_recompose
#print axioms Quintessence.C6.divV_natAbs_le
#print axioms Quintessence.C6.modV_natAbs_lt
#print axioms Quintessence.C6.build_bot_of_identPrin6
#print axioms Quintessence.C6.ops_ren_invariant6
-- M6-1: the embedding L₅ → L₆
#print axioms Quintessence.C6.evalD6_up
#print axioms Quintessence.C6.letEnv6_up
#print axioms Quintessence.C6.eval6_up
#print axioms Quintessence.C6.evalQ6_up
#print axioms Quintessence.C6.eval6_up_L0E
#print axioms Quintessence.C6.evalQ6_up_L0E
#print axioms Quintessence.C6.Formula6.up_inj
#print axioms Quintessence.C6.Query6.up_inj
#print axioms Quintessence.C6.letOK6_up
#print axioms Quintessence.C6.cvocab6_up
#print axioms Quintessence.C6.stateC6_up
-- M6-2: E₆
#print axioms Quintessence.C6.tcost6_div
#print axioms Quintessence.C6.costE6_up
#print axioms Quintessence.C6.costU6_up
#print axioms Quintessence.C6.cost6_up
#print axioms Quintessence.C6.costQU6_up
#print axioms Quintessence.C6.cost6_up_L0E
-- M6-7: indexed evaluator
#print axioms Quintessence.C6.Ix.evalIx6_eq_evalD6
#print axioms Quintessence.C6.Ix.letEnvIx6_eq_letEnv6
#print axioms Quintessence.C6.Ix.evalIxS6_eq_eval6
#print axioms Quintessence.C6.Ix.evalQIx6_eq_evalQ6
-- RC-28 vectors
#print axioms Quintessence.C6.Vec.qOdd_ans
#print axioms Quintessence.C6.Vec.divZero_false
