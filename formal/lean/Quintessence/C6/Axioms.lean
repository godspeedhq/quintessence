import Quintessence.C6.WF6
import Quintessence.C6.Cost6
import Quintessence.C6.Vec6
import Quintessence.C6.Anti6
import Quintessence.C6.Cost6Gen
import Quintessence.C6.Core6
import Quintessence.C6.NcRun6
import Quintessence.C6.NcKMapGrade6
import Quintessence.C6.PRed6
import Quintessence.C6.PNs6
import Quintessence.C6.PTrD6
import Quintessence.C6.PD8_6
import Quintessence.C6.PRedo6
import Quintessence.C6.PInst6
import Quintessence.C6.PTime6Inv
import Quintessence.C6.PInstD6
import Quintessence.C6.NcTau6
import Quintessence.C6.RunLen6
import Quintessence.C6.ProbeEv6
import Quintessence.C6.ProbeVec6

/-!
# C-6.2: axioms of the main M6-1, M6-2, M6-3, M6-5, M6-6 and M6-7 theorems

Expected for every theorem: a subset of `[propext, Classical.choice, Quot.sound]` (Lean's standard
axioms). No `sorryAx`, no added axiom, no `native_decide` (`Lean.ofReduceBool`).
The `C6/NotInScope/` files (draft 1's `iser` and `MIN`/`MAX`) are deliberately not imported.
-/

-- M6-1: Β₆ (Δ-A1). C-6.6 moves Δ-A1 to the ledger: these `div`/`mod` lemmas are ledger evidence
-- (NotInScope in FAITH6.md, row F-72), kept and still audited; they are not F₆ clauses.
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
-- M6-6 (C6-P): persistence model
-- (i) per-file devices, FA-EX, FA-1′ ((e) = `RPH6` parameter), SC-8/SC-9 reductions, SC-DR, SC-RM
#print axioms Quintessence.C6.P.errFault_reduces6
#print axioms Quintessence.C6.P.vis_out6
#print axioms Quintessence.C6.P.fa1_b6
#print axioms Quintessence.C6.P.err_only_if6
#print axioms Quintessence.C6.P.fail_reported6
#print axioms Quintessence.C6.P.procSync_reduces6
#print axioms Quintessence.C6.P.rph_needed6
#print axioms Quintessence.C6.P.stale_vis6
#print axioms Quintessence.C6.P.wlog_eq_wlogH
#print axioms Quintessence.C6.P.converge6
-- (i) FA-NS: dependency-closed durability, sticky namespace errors
#print axioms Quintessence.C6.P.ns_closed6
#print axioms Quintessence.C6.P.ns_sticky6
#print axioms Quintessence.C6.P.ns_remount6
#print axioms Quintessence.C6.P.dsync_err_if6
#print axioms Quintessence.C6.P.dsync_err_only_if6
-- (ii), (iv) `TraceC6`: D1, κ-durability, D3′/D4′, D2′ (durable components), MC-T26(a)
#print axioms Quintessence.C6.P.prefixAtomic_durable6
#print axioms Quintessence.C6.P.tinv_step
#print axioms Quintessence.C6.P.trace_inv6
#print axioms Quintessence.C6.P.rec_index
#print axioms Quintessence.C6.P.durable_survives6
#print axioms Quintessence.C6.P.release_durable6
#print axioms Quintessence.C6.P.trace_reachable6
#print axioms Quintessence.C6.P.persist_safe6
-- (iii) D8′
#print axioms Quintessence.C6.P.persist_no_reABA_res6
#print axioms Quintessence.C6.P.reABA_without_res6
-- (v) cow / redo instances (durable classes)
#print axioms Quintessence.C6.P.persist_cow_instance6
#print axioms Quintessence.C6.P.persist_redo_instance6
-- (vi) delayed backend
#print axioms Quintessence.C6.P.redoGroup6_contract
#print axioms Quintessence.C6.P.redoGroup6_correct
-- (ii) D2′ for delayed components under strict binding (Fix 106); SF-1
#print axioms Quintessence.C6.P.tinvT_step
#print axioms Quintessence.C6.P.release_delayed6
#print axioms Quintessence.C6.P.closed_binding_fails6
-- F-87: cow / redo lifted to `DMech`
#print axioms Quintessence.C6.P.prefixAtomic_none6
#print axioms Quintessence.C6.P.cowD6_correct
#print axioms Quintessence.C6.P.redoD6_correct
#print axioms Quintessence.C6.P.trace_reachable_cow6
#print axioms Quintessence.C6.P.trace_reachable_redo6
-- F-86: A2's τ-clause
#print axioms Quintessence.C6.Coop.rz_tau6
#print axioms Quintessence.C6.Coop.kmap_grade_nc6_tau
-- F-85: FS-12.1 run length (Fix 99) on the grade checks
#print axioms Quintessence.C6.Coop.runLenOK_iff
#print axioms Quintessence.C6.Coop.gradeCoop6L_sound
#print axioms Quintessence.C6.Coop.gradeNc6L_sound
#print axioms Quintessence.C6.Coop.coopRecords6_nilRef
#print axioms Quintessence.C6.Coop.gradeCoop6_nilRef
#print axioms Quintessence.C6.Coop.gradeCoop6L_nilRef
#print axioms Quintessence.C6.Coop.gradeNc6L_nilRef
#print axioms Quintessence.C6.Coop.runLen_rhash7
#print axioms Quintessence.C6.Coop.kmap_grade_coop6L
#print axioms Quintessence.C6.Coop.kmap_grade_nc6L
#print axioms Quintessence.C6.Coop.slowfail_grade_false6L
#print axioms Quintessence.C6.Coop.slowfail_grade_false_nc6L
-- C6-FT: cited by FAITH6.md (F-76.co) and not printed above
#print axioms Quintessence.C6.P.fate_iff
-- F-74: `probe_𝔅` (Δ-K8, Fix 108)
#print axioms Quintessence.C6.probe6_nil
#print axioms Quintessence.C6.probe6_mono
#print axioms Quintessence.C6.probeU6_nil
#print axioms Quintessence.C6.probeQU6_nil
#print axioms Quintessence.C6.probeU6_mono
#print axioms Quintessence.C6.probeQU6_mono
#print axioms Quintessence.C6.probe6_le_costE6
#print axioms Quintessence.C6.probeU6_le_costU6
#print axioms Quintessence.C6.probe6_rel
#print axioms Quintessence.C6.probeU6_rel
#print axioms Quintessence.C6.probeQU6_rel
#print axioms Quintessence.C6.probe_setext6
#print axioms Quintessence.C6.probeQ_setext6
#print axioms Quintessence.C6.probeU6_generic
#print axioms Quintessence.C6.tcProbe6_inv
#print axioms Quintessence.C6.levNodes6_rel
#print axioms Quintessence.C6.atomProbe6_rel
#print axioms Quintessence.C6.Coop.probeH6_nil
#print axioms Quintessence.C6.Coop.probeH6_mono
#print axioms Quintessence.C6.Coop.probeObs6_nil
#print axioms Quintessence.C6.Coop.probeObs6_mono
#print axioms Quintessence.C6.Coop.probeH6_grantAll_mono
#print axioms Quintessence.C6.ProbeVec.probe_q4
#print axioms Quintessence.C6.ProbeVec.probe_q5
#print axioms Quintessence.C6.ProbeVec.probe_q4_undeclared
-- F-74: Fix 109 (C-6.8) per-event instance
#print axioms Quintessence.C6.Coop.grantAll_filter_all
#print axioms Quintessence.C6.Coop.grantFalse_filter
#print axioms Quintessence.C6.Coop.probeH6F109_nil
#print axioms Quintessence.C6.Coop.probeH6F109_mono
#print axioms Quintessence.C6.Coop.probeH6_le_F109
