import Quintessence.C47.Faith.Values
import Quintessence.C47.Faith.Core
import Quintessence.C47.Faith.Cost
import Quintessence.C47.Faith.Tmpl
import Quintessence.C47.Faith.Ifp

/-! Axiom audit for F-018 (C-4.7 faithfulness lemmas, `Quintessence.C47.Faith`).
Every declaration below must depend on no axiom beyond `propext`, `Quintessence.C43`'s
standard set (`propext`, `Quot.sound`, `Classical.choice`): no `sorryAx`. -/

-- Values
#print axioms Quintessence.C47.Faith.storable_iff
#print axioms Quintessence.C47.Faith.srt_ctors
#print axioms Quintessence.C47.Faith.ltV_int
#print axioms Quintessence.C47.Faith.StrLexLt
#print axioms Quintessence.C47.Faith.lex_iff_strLexLt
#print axioms Quintessence.C47.Faith.ltV_str
#print axioms Quintessence.C47.Faith.ltV_num
#print axioms Quintessence.C47.Faith.ltV_else
#print axioms Quintessence.C47.Faith.ltV_prefix
#print axioms Quintessence.C47.Faith.addV_int
#print axioms Quintessence.C47.Faith.addV_else
#print axioms Quintessence.C47.Faith.subV_int
#print axioms Quintessence.C47.Faith.subV_else
#print axioms Quintessence.C47.Faith.lenV_str
#print axioms Quintessence.C47.Faith.lenV_else
#print axioms Quintessence.C47.Faith.cellsV_int
#print axioms Quintessence.C47.Faith.cellsV_str
#print axioms Quintessence.C47.Faith.cellsV_else
#print axioms Quintessence.C47.Faith.bitlen_spec
#print axioms Quintessence.C47.Faith.bitlen_floor
#print axioms Quintessence.C47.Faith.cellsT_spec
#print axioms Quintessence.C47.Faith.wCells_spec
#print axioms Quintessence.C47.Faith.rdCells_spec
#print axioms Quintessence.C47.Faith.fact_ctors
#print axioms Quintessence.C47.Faith.meta_ctor_arity
#print axioms Quintessence.C47.Faith.ref_ctors
#print axioms Quintessence.C47.Faith.term_ctors
#print axioms Quintessence.C47.Faith.formula_ctors
#print axioms Quintessence.C47.Faith.cvocab_iff
#print axioms Quintessence.C47.Faith.outSorts_some
#print axioms Quintessence.C47.Faith.progOK_iff
#print axioms Quintessence.C47.Faith.witRel_spec
#print axioms Quintessence.C47.Faith.evalT_arg
#print axioms Quintessence.C47.Faith.evalT_arg_oob
#print axioms Quintessence.C47.Faith.env0_bot
#print axioms Quintessence.C47.Faith.bindL_other
#print axioms Quintessence.C47.Faith.atomIn_spec
#print axioms Quintessence.C47.Faith.noBot_iff
#print axioms Quintessence.C47.Faith.numBound_spec
#print axioms Quintessence.C47.Faith.mem_domS
#print axioms Quintessence.C47.Faith.evalT_unrestricted
#print axioms Quintessence.C47.Faith.tcReach_iff_stmt
#print axioms Quintessence.C47.Faith.tcReach_iff_false
#print axioms Quintessence.C47.Faith.Cex.tc_start_bot
#print axioms Quintessence.C47.Faith.Cex.tc_start_outside_D
#print axioms Quintessence.C47.Faith.stateC_iff
#print axioms Quintessence.C47.Faith.code_fields

-- Core
#print axioms Quintessence.C47.Faith.litsR_spec
#print axioms Quintessence.C47.Faith.litIdents_spec
#print axioms Quintessence.C47.Faith.Cex.n1_meta_literal_R
#print axioms Quintessence.C47.Faith.applyOp_regc
#print axioms Quintessence.C47.Faith.regc_spec
#print axioms Quintessence.C47.Faith.regc_spec_commit
#print axioms Quintessence.C47.Faith.mints_register
#print axioms Quintessence.C47.Faith.mints_installOp
#print axioms Quintessence.C47.Faith.mints_installGuard
#print axioms Quintessence.C47.Faith.mints_grant
#print axioms Quintessence.C47.Faith.mints_other
#print axioms Quintessence.C47.Faith.nMints_other
#print axioms Quintessence.C47.Faith.H1_iff
#print axioms Quintessence.C47.Faith.H2_iff
#print axioms Quintessence.C47.Faith.metaCommit_spec
#print axioms Quintessence.C47.Faith.metaCommit5_spec
#print axioms Quintessence.C47.Faith.applyOp_grant_iff
#print axioms Quintessence.C47.Faith.applyOp_grant_eff
#print axioms Quintessence.C47.Faith.matchSome_iff
#print axioms Quintessence.C47.Faith.sortsMatch_spec
#print axioms Quintessence.C47.Faith.wellShaped_iff
#print axioms Quintessence.C47.Faith.tooBig_iff
#print axioms Quintessence.C47.Faith.tooBig_spec
#print axioms Quintessence.C47.Faith.ident?_eq
#print axioms Quintessence.C47.Faith.argIdents_spec
#print axioms Quintessence.C47.Faith.firstFail_spec
#print axioms Quintessence.C47.Faith.firstFail_none
#print axioms Quintessence.C47.Faith.progS_spec
#print axioms Quintessence.C47.Faith.rows_spec
#print axioms Quintessence.C47.Faith.applyΔ_spec
#print axioms Quintessence.C47.Faith.fuel_spec
#print axioms Quintessence.C47.Faith.res_ctors
#print axioms Quintessence.C47.Faith.respOf_fail
#print axioms Quintessence.C47.Faith.respOfI_ok
#print axioms Quintessence.C47.Faith.respOfI_fail
#print axioms Quintessence.C47.Faith.resp_no_state
#print axioms Quintessence.C47.Faith.no_repr_fields

-- Cost
#print axioms Quintessence.C47.Faith.bitsRun_spec
#print axioms Quintessence.C47.Faith.execSteps_spec
#print axioms Quintessence.C47.Faith.cellsF_user
#print axioms Quintessence.C47.Faith.workH_s1
#print axioms Quintessence.C47.Faith.workH_s24
#print axioms Quintessence.C47.Faith.workH_s5
#print axioms Quintessence.C47.Faith.workH_s6
#print axioms Quintessence.C47.Faith.workH_s7
#print axioms Quintessence.C47.Faith.workH_s9
#print axioms Quintessence.C47.Faith.workH_s10
#print axioms Quintessence.C47.Faith.wbitsH_spec
#print axioms Quintessence.C47.Faith.witH_spec
#print axioms Quintessence.C47.Faith.spaceH_spec
#print axioms Quintessence.C47.Faith.obsH_spec
#print axioms Quintessence.C47.Faith.costE_TC_step1
#print axioms Quintessence.C47.Faith.costE_TC_step2

-- Tmpl
#print axioms Quintessence.C47.Faith.resolveS_meta
#print axioms Quintessence.C47.Faith.resolveS_inv
#print axioms Quintessence.C47.Faith.runScript_slot_fail
#print axioms Quintessence.C47.Faith.instantiate_spec
#print axioms Quintessence.C47.Faith.lookup_isSome
#print axioms Quintessence.C47.Faith.inst_lits
#print axioms Quintessence.C47.Faith.run_unit
#print axioms Quintessence.C47.Faith.run_out
#print axioms Quintessence.C47.Faith.run_set
#print axioms Quintessence.C47.Faith.run_proj
#print axioms Quintessence.C47.Faith.run_single
#print axioms Quintessence.C47.Faith.one_tuple_ident
#print axioms Quintessence.C47.Faith.run_bool
#print axioms Quintessence.C47.Faith.run_seq
#print axioms Quintessence.C47.Faith.run_sort
#print axioms Quintessence.C47.Faith.charge_nestMap
#print axioms Quintessence.C47.Faith.charge_comp
#print axioms Quintessence.C47.Faith.clog2_spec
#print axioms Quintessence.C47.Faith.run_nestMap_vec
#print axioms Quintessence.C47.Faith.run_nestMap_setext_stmt
#print axioms Quintessence.C47.Faith.run_nestMap_setext_false
#print axioms Quintessence.C47.Faith.run_nestSet_setext_stmt
#print axioms Quintessence.C47.Faith.run_nestSet_vec
#print axioms Quintessence.C47.Faith.run_nestSet_setext_false
#print axioms Quintessence.C47.Faith.tmpl_reads_alloc
#print axioms Quintessence.C47.Faith.Sigma_def
#print axioms Quintessence.C47.Faith.runs_frozen
#print axioms Quintessence.C47.Faith.runs_owner
#print axioms Quintessence.C47.Faith.runs_owner_ops
#print axioms Quintessence.C47.Faith.Cex.noPost7'
#print axioms Quintessence.C47.Faith.Cex.σMO6
#print axioms Quintessence.C47.Faith.Cex.runs_owner_mo6
#print axioms Quintessence.C47.Faith.KReach_spec
#print axioms Quintessence.C47.Faith.A0i
#print axioms Quintessence.C47.Faith.A0ii
#print axioms Quintessence.C47.Faith.A0iii
#print axioms Quintessence.C47.Faith.A0iv
#print axioms Quintessence.C47.Faith.A0v
#print axioms Quintessence.C47.Faith.A0_iff
#print axioms Quintessence.C47.Faith.A1i
#print axioms Quintessence.C47.Faith.A1ii
#print axioms Quintessence.C47.Faith.A1iii
#print axioms Quintessence.C47.Faith.A1iv
#print axioms Quintessence.C47.Faith.A1_iff
#print axioms Quintessence.C47.Faith.A2_def
#print axioms Quintessence.C47.Faith.A3ac
#print axioms Quintessence.C47.Faith.A3b
#print axioms Quintessence.C47.Faith.A3_def
#print axioms Quintessence.C47.Faith.A4_def
#print axioms Quintessence.C47.Faith.A5_def
#print axioms Quintessence.C47.Faith.T1_def
#print axioms Quintessence.C47.Faith.T2state
#print axioms Quintessence.C47.Faith.T2trans
#print axioms Quintessence.C47.Faith.T2trans_def
#print axioms Quintessence.C47.Faith.SKV_inv
#print axioms Quintessence.C47.Faith.SKV_ops
#print axioms Quintessence.C47.Faith.STB_insert_dup
#print axioms Quintessence.C47.Faith.SGR_addEdge_absent
#print axioms Quintessence.C47.Faith.SGR_addEdge_idem
#print axioms Quintessence.C47.Faith.eq_of_perm_of_pairwise
#print axioms Quintessence.C47.Faith.sortBy
#print axioms Quintessence.C47.Faith.listFn_sort

-- Ifp
#print axioms Quintessence.C47.Faith.ifpNew
#print axioms Quintessence.C47.Faith.ifpStage
#print axioms Quintessence.C47.Faith.mem_ifpStage_succ
#print axioms Quintessence.C47.Faith.ifpStage_fixed_iff
#print axioms Quintessence.C47.Faith.ifpStage_sub
#print axioms Quintessence.C47.Faith.ifpIter_ne_nil
#print axioms Quintessence.C47.Faith.getLastD_indep
#print axioms Quintessence.C47.Faith.ifpIter_stage
#print axioms Quintessence.C47.Faith.nodup_length_le
#print axioms Quintessence.C47.Faith.ifpStage_grow
#print axioms Quintessence.C47.Faith.ifpLoop_first_fixed
#print axioms Quintessence.C47.Faith.evalD_ifp_first