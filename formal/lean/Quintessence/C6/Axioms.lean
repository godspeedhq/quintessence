import Quintessence.C6.WF6
import Quintessence.C6.Cost6
import Quintessence.C6.Vec6
import Quintessence.C6.Anti6
import Quintessence.C6.Cost6Gen
import Quintessence.C6.Core6
import Quintessence.C6.NcRun6
import Quintessence.C6.NcKMapGrade6

/-!
# C-6.2: axioms of the main M6-1, M6-2, M6-3, M6-5 and M6-7 theorems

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
-- M6-2: MC-T14′ properties of E₆ (antitone in u, 𝓛1 genericity, 𝓛6′ set-extensionality, 𝓛6 locality)
#print axioms Quintessence.C6.costE6_anti
#print axioms Quintessence.C6.costU6_anti
#print axioms Quintessence.C6.costQU6_anti
#print axioms Quintessence.C6.cost6_le
#print axioms Quintessence.C6.costE6_rel
#print axioms Quintessence.C6.costU6_generic
#print axioms Quintessence.C6.costQU6_generic
#print axioms Quintessence.C6.cost6_generic
#print axioms Quintessence.C6.cost_setext6
#print axioms Quintessence.C6.cost_locality6
#print axioms Quintessence.C6.costQ_locality6
-- L₆ evaluation: 𝓛1 / 𝓛6′ / 𝓛6 (needed by the E₆ properties)
#print axioms Quintessence.C6.evalD6_rel
#print axioms Quintessence.C6.eval6_generic_set
#print axioms Quintessence.C6.evalQ6_generic_set
#print axioms Quintessence.C6.set_extensionality6
#print axioms Quintessence.C6.set_extensionalityQ6
#print axioms Quintessence.C6.locality6
#print axioms Quintessence.C6.query_locality6
-- M6-3: the generic core morphism
#print axioms Quintessence.C6.Mor.invoke_up
#print axioms Quintessence.C6.Mor.applyOp_up
#print axioms Quintessence.C6.Mor.metaCommit_up
#print axioms Quintessence.C6.Mor.metaCommitP_up
#print axioms Quintessence.C6.Mor.reachable_up
-- M6-3: Core6 = C-5 core over L6 H E₆^64; conservativity
#print axioms Quintessence.C6.mor56
#print axioms Quintessence.C6.invoke_up_C56
#print axioms Quintessence.C6.metaCommit_up_C56
#print axioms Quintessence.C6.metaCommitP_up_C56
#print axioms Quintessence.C6.reachable_up_C56
#print axioms Quintessence.C6.invoke_up_L0E6
#print axioms Quintessence.C6.metaCommitP_up_L0E6
#print axioms Quintessence.C6.metaCommitR_up_L0E6
#print axioms Quintessence.C6.reachable_up_L0E6
#print axioms Quintessence.C6.reachableR_up_L0E6
-- M6-5: Coop6 (FS-12.6/FS-12.9 on Core6, χ = coop)
#print axioms Quintessence.C6.Mor.FpOf_up
#print axioms Quintessence.C6.Coop.workH6_up
#print axioms Quintessence.C6.Coop.wbitsH6_up
#print axioms Quintessence.C6.Coop.spaceH6_up
#print axioms Quintessence.C6.Coop.evCharges6_up
#print axioms Quintessence.C6.Coop.coopRecords6_up
#print axioms Quintessence.C6.Coop.gradeCoop6_up
#print axioms Quintessence.C6.Coop.gradeCoop6_sound
#print axioms Quintessence.C6.Coop.mc_script6
#print axioms Quintessence.C6.Coop.instantiate_KMap6
#print axioms Quintessence.C6.Coop.kmap_grade_coop6
#print axioms Quintessence.C6.Coop.kmap_coop6_nonvacuous
#print axioms Quintessence.C6.Coop.scriptSF_run6
#print axioms Quintessence.C6.Coop.slowfail_work_violation6
#print axioms Quintessence.C6.Coop.slowfail_grade_false6
#print axioms Quintessence.C6.Coop.slowfail_large_N6
#print axioms Quintessence.C6.Coop.slowfail_instance6
-- M6-5 / C6-K3: χ = nc (encoding; negative half)
#print axioms Quintessence.C6.Coop.ncInduced6_coop
#print axioms Quintessence.C6.Coop.ncHon6_coop
#print axioms Quintessence.C6.Coop.coop_rec_mem_nc
#print axioms Quintessence.C6.Coop.slowfail_grade_false_nc6
#print axioms Quintessence.C6.Coop.slowfail_large_N_nc6
#print axioms Quintessence.C6.Coop.slowfail_instance_nc6
-- M6-5 / C6-K3: χ = nc (positive half: MC-T22(a-nc), U-17 answered positively for K_map)
#print axioms Quintessence.C6.qsound_L6
#print axioms Quintessence.C6.typed_reachable_L6
#print axioms Quintessence.C6.Coop.invoke_put6
#print axioms Quintessence.C6.Coop.invoke_remove_present6
#print axioms Quintessence.C6.Coop.invoke_remove_absent6
#print axioms Quintessence.C6.Coop.inv_effect6
#print axioms Quintessence.C6.Coop.kinv6
#print axioms Quintessence.C6.Coop.func_inv6
#print axioms Quintessence.C6.Coop.workH6_ok
#print axioms Quintessence.C6.Coop.workH6_fail
#print axioms Quintessence.C6.Coop.workH6_malformed
#print axioms Quintessence.C6.Coop.workOk_put_cong
#print axioms Quintessence.C6.Coop.workOk_rem_cong
#print axioms Quintessence.C6.Coop.spaceH6_cong
#print axioms Quintessence.C6.Coop.kvSize6_cong
#print axioms Quintessence.C6.Coop.coopStep6_cong
#print axioms Quintessence.C6.Coop.evCharges6_cong
#print axioms Quintessence.C6.Coop.coopStep6_KV
#print axioms Quintessence.C6.Coop.nc_one
#print axioms Quintessence.C6.Coop.nc_sim
#print axioms Quintessence.C6.Coop.kmap_coop6_at
#print axioms Quintessence.C6.Coop.kmap_grade_nc6
-- M6-7: indexed evaluator
#print axioms Quintessence.C6.Ix.evalIx6_eq_evalD6
#print axioms Quintessence.C6.Ix.letEnvIx6_eq_letEnv6
#print axioms Quintessence.C6.Ix.evalIxS6_eq_eval6
#print axioms Quintessence.C6.Ix.evalQIx6_eq_evalQ6
-- RC-28 vectors
#print axioms Quintessence.C6.Vec.qOdd_ans
#print axioms Quintessence.C6.Vec.divZero_false
