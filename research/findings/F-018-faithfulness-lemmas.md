# F-018: faithfulness lemmas for the `MATCH-PENDING-LEMMA` rows of C-4.7

Status: **Machine-checked** (Lean 4.36 core; no `sorry`, `admit`, `axiom`, `native_decide`).
Scope: the 80 part-A rows of `foundations/candidates/C-4.7.md` §4.0 whose status is
`MATCH-PENDING-LEMMA`. Each lemma is stated against Model-C4.5 (`Quintessence/C45/` and
what it imports) from the row's FS clause text, not from the row's abbreviated statement.

## Files (new only)

| File | Rows |
|---|---|
| `formal/lean/Quintessence/C47/Faith/Values.lean` | FS-1 … FS-5 (values, cells, syntax, evaluator) |
| `formal/lean/Quintessence/C47/Faith/Core.lean` | FS-0, FS-3, FS-6, FS-7, FS-16 responses, C-2.6 signature |
| `formal/lean/Quintessence/C47/Faith/Cost.lean` | FS-12.3, FS-12.6, FS-12.7 (TC) |
| `formal/lean/Quintessence/C47/Faith/Ifp.lean` | C-4.3-IFP |
| `formal/lean/Quintessence/C47/Faith/Tmpl.lean` | FS-11, FS-13, FS-14, §3 subjects |
| `formal/lean/AuditFaith.lean` | `#print axioms` for all 174 declarations |

All lemmas are in namespace `Quintessence.C47.Faith` (counterexamples in
`Quintessence.C47.Faith.Cex`), so `scripts/check_table.py` resolves the row names by suffix
**once the files are git-tracked** (the checker reads tracked files only).

Axiom audit (`lake env lean AuditFaith.lean`): 174 declarations; 62 `[propext]`,
26 `[propext, Quot.sound]`, 74 `[propext, Classical.choice, Quot.sound]`, 12 none. No `sorryAx`.

## Summary

- PROVED: 69 rows (all cited names present; for 2 of them, C-12.7-BIND and C-12.7-TC, every
  cited lemma already existed in `C43/Costs.lean`).
- PROVED, Lean part only, audit part open: 5 rows (C-2.6-REPR, C-6-RESULT, C-7-LAB,
  C-16.2-RESP, C-16.6-NOOBS): the audits `no-repr-in-logic` / `resp-no-alloc` / `adm-only`
  are grep/import audits, not Lean statements.
- FALSE (faithfulness defect, Lean counterexample): 3 rows (C-4.3-TC, C-11.2-OUT for
  `nest_map`/`nest_set` only, C-11.2-FORB).
- NOT-ATTEMPTED: 3 rows (C-1.1-REPR, C-12.3-W, C-16.3-D7a).

## Defects

1. **C-4.3-TC** (`tcReach_iff_false`, `Cex.tc_start_bot`, `Cex.tc_start_outside_D`). FS-4.3
   requires a path `ā₀ … ā_k` in `D_{s̄}` with `ā₀ = val(s̄)`. The model's `tcReach` starts
   from `val(s̄)` without checking `ā₀ ∈ D_{s̄}`: `[TC_{x,y} y=y]($0, 5)` with no arguments
   (start `⊥`) evaluates `true`; with `D = {"ab", 5}`, `[TC](len("ab"), 5)` evaluates `true`
   although `2 ∉ D`. `tcReach_iff_stmt` is the clause; `tcReach_iff_false : ¬ tcReach_iff_stmt`
   (cands `[[int 5]]`, all edges, start `[int 2]`).
2. **C-11.2-OUT, `nest_map`/`nest_set`** (`run_nestMap_setext_false`,
   `run_nestSet_setext_false`, vectors `run_nestMap_vec`, `run_nestSet_vec`). FS-11.2's input
   is a finite *relation*; the model's outputs depend on the list order. `nest_map [0]` of
   `{(a,1),(b,2)}` listed in two orders gives two maps that `OutEq` (list equality on maps)
   distinguishes; `nest_set [0]` of `{(a,1),(a,2)}` gives `set {[1,2]}` vs `set {[2,1]}`
   (a group is encoded as the *concatenation* of its tuples, which also identifies
   `{(1),(2)}` with `{(1,2)}`). All other decoders (`unit`, `out`, `set`, `proj`, `single`,
   `bool`, `seq`, `sort`, charges, `comp`) are proved as stated.
3. **C-11.2-FORB** (`tmpl_reads_alloc`). "By typing, `Tmpl.α`, `Tmpl.rz`, `Tmpl.Q`, `Dec`
   take no `alloc` argument" is false for `α` and `rz` (and `W_K`): they take `St`, which
   carries `alloc`; functions of that type that read `alloc` are exhibited. A1(i) constrains
   `α` on K-reachable states; nothing constrains `rz`/`W_K`. `Q` and `Dec` are fine.

## Notes (statements that differ from the row's abbreviation, not defects)

- C-6-MO7 `applyOp_grant_iff` has the extra hypothesis `g ∉ ws.alloc` (freshness of the
  minted grant id, enforced by admissibility, not by MO7).
- C-13-SIG `Sigma_def`: `Spec.Sigma` also requires no tuples outside `τ_S`'s relations and
  correctly sorted tuples; that is §3's "finite `τ_S`-structure", so it matches the clause.
- C-11.1-OBJ `inst_lits` needs the hypotheses "non-slot literals are in `Alloc(Γ)`" and
  "the slot is defined" (`slotsOK`); without them the clause's conclusion is not about the
  same object.
- C-14-RUNS `runs_owner` is stated over every resolved batch for A's choice; `runs_owner_ops`
  lists the excluded operations.

## Renames (row name → Lean name)

`tcReach_iff` → `tcReach_iff_stmt` (clause) + `tcReach_iff_false`; `evalD_ifp` (row asks the
first-fixed-stage form; existing `evalD_ifp` is the loop clause) → `evalD_ifp_first`,
`ifpLoop_first_fixed`; `resolveS` (no such def; slots are resolved by `thetaGet`/`instS`) →
`resolveS_meta`, `resolveS_inv` about `thetaGet`/`clauseIds`; C-14-KR → `KReach_spec`;
C-14-A0/A1 items → `A0i`…`A0v` + `A0_iff`, `A1i`…`A1iv` + `A1_iff`; A3 → `A3ac`, `A3b`,
`A3_def`; A4/A5/T1 → `A4_def`, `A5_def`, `T1_def`; S-TB → `STB_insert_dup`; S-GR →
`SGR_addEdge_absent`, `SGR_addEdge_idem`; S-CL → `sortBy`, `listFn_sort`; C-11.2-OUT
nest charges → `charge_nestMap`; C-11.2-FORB → `tmpl_reads_alloc`; C-2.6-REPR signature
half → `no_repr_fields`; `resp-no-alloc` Lean half → `resp_no_state`.

## Table

| Row | Lean name(s) | Status |
|---|---|---|
| C-0-LITS | `litsR_spec`, `litIdents_spec` | PROVED |
| C-0-ADM-META | `Cex.n1_meta_literal_R` | PROVED |
| C-1.1-REPR | — | NOT-ATTEMPTED (grep audit `repr-order-confined` over a `C44.Persist.enc` that does not exist; not a Lean statement) |
| C-1.2-SORTS | `storable_iff`, `srt_ctors` | PROVED |
| C-1.3-LT | `ltV_int`, `ltV_str` (+ `StrLexLt`, `lex_iff_strLexLt`), `ltV_num`, `ltV_else`, `ltV_prefix` | PROVED |
| C-1.3-ARITH | `addV_int`, `addV_else`, `subV_int`, `subV_else` | PROVED |
| C-1.3-LEN | `lenV_str`, `lenV_else` | PROVED |
| C-1.4-CELLS | `cellsV_int`, `cellsV_str`, `cellsV_else`, `bitlen_spec`, `bitlen_floor` | PROVED |
| C-1.4-TUPLE | `cellsT_spec` | PROVED |
| C-1.4-ARGS | `tooBig_spec` | PROVED |
| C-1.4-W | `wCells_spec` | PROVED |
| C-1.4-FX | `rdCells_spec` | PROVED |
| C-2.1-FACT | `fact_ctors` | PROVED |
| C-2.6-REPR | `no_repr_fields` | PROVED (signature half); import audit NOT-ATTEMPTED |
| C-3-FACTS | `meta_ctor_arity` | PROVED |
| C-3-REGC | `regc_spec`, `regc_spec_commit`, `applyOp_regc` | PROVED |
| C-4.1-REFS | `ref_ctors` | PROVED |
| C-4.1-PARAMS | `term_ctors`, `formula_ctors` | PROVED |
| C-4.1-CTX-C | `cvocab_iff` | PROVED |
| C-4.2-ATOMS | `formula_ctors` | PROVED |
| C-4.2-FORMS | `formula_ctors` | PROVED |
| C-4.2-QUERY | `outSorts_some` | PROVED |
| C-4.2-WF | `progOK_iff` | PROVED |
| C-4.3-WIT | `witRel_spec` | PROVED |
| C-4.3-UARG | `evalT_arg`, `evalT_arg_oob` | PROVED |
| C-4.3-UVAR | `env0_bot`, `bindL_other` | PROVED |
| C-4.3-SERR | `atomIn_spec`, `noBot_iff` | PROVED |
| C-4.3-SORTED | `numBound_spec`, `mem_domS` | PROVED |
| C-4.3-IFP | `evalD_ifp_first`, `ifpLoop_first_fixed`, `ifpStage` | PROVED |
| C-4.3-TC | `tcReach_iff_stmt`, `tcReach_iff_false`, `Cex.tc_start_bot`, `Cex.tc_start_outside_D` | FALSE (defect 1) |
| C-4.3-OUTD | `evalT_unrestricted` | PROVED |
| C-4.5-STATEC | `stateC_iff` | PROVED |
| C-5.1-CODE | `code_fields` | PROVED |
| C-6-MINTS | `mints_register`, `mints_installOp`, `mints_installGuard`, `mints_grant`, `mints_other`, `nMints_other` | PROVED |
| C-6-H1 | `H1_iff` | PROVED |
| C-6-H2 | `H2_iff` | PROVED |
| C-6-NOOTHER | `metaCommit_spec`, `metaCommit5_spec` | PROVED |
| C-6-RESULT | `respOf_ok` (exists), `resp_no_state` | PROVED; grep audit `resp-no-alloc` NOT-ATTEMPTED |
| C-6-MO7 | `applyOp_grant_iff` (extra hyp. `g ∉ ws.alloc`), `applyOp_grant_eff` | PROVED |
| C-7-2 | `wellShaped_iff`, `sortsMatch_spec`, `matchSome_iff` | PROVED |
| C-7-3 | `tooBig_iff` | PROVED |
| C-7-4 | `argIdents_spec`, `ident?_eq` | PROVED |
| C-7-5 | `firstFail_spec`, `firstFail_none`, `progS_spec`, `rows_spec` | PROVED |
| C-7-7 | `applyΔ_spec` | PROVED |
| C-7-9 | `fuel_spec` (+ existing `mem_trig`, `mem_vetoB`, `mem_vetoV`) | PROVED |
| C-7-LAB | `res_ctors` | PROVED; audits `adm-only`, `resp-no-alloc` NOT-ATTEMPTED |
| C-11.1-SPH | `resolveS_meta`, `resolveS_inv`, `runScript_slot_fail` | PROVED |
| C-11.1-INST | `instantiate_spec` | PROVED |
| C-11.1-OBJ | `inst_lits` (hypotheses noted) | PROVED |
| C-11.2-OUT | `run_unit`, `run_out`, `run_set`, `run_proj`, `run_single`, `one_tuple_ident`, `run_bool`, `run_seq`, `run_sort`, `charge_nestMap`, `charge_comp`, `clog2_spec`; `run_nestMap_setext_false`, `run_nestSet_setext_false` | FALSE for `nest_map`/`nest_set` (defect 2); rest PROVED |
| C-11.2-FORB | `tmpl_reads_alloc` | FALSE (defect 3) |
| C-12.3-BITS | `bitsRun_spec` | PROVED |
| C-12.3-W | — | NOT-ATTEMPTED (row's own "to write" needs `RefModel.antitone` as a field and the nc rule, i.e. a model change; cited `wRep_spec`, `wRhoSpec_unique`, `wrho_*` already exist) |
| C-12.6-EXEC | `execSteps_spec` | PROVED |
| C-12.6-WORK | `workH_s1`, `workH_s24`, `workH_s5`, `workH_s6`, `workH_s7`, `workH_s9`, `workH_s10`, `cellsF_user` | PROVED |
| C-12.6-WBITS | `wbitsH_spec` | PROVED |
| C-12.6-SPACE | `spaceH_spec` | PROVED |
| C-12.6-WIT | `witH_spec` | PROVED |
| C-12.6-OBS | `obsH_spec` | PROVED |
| C-12.7-BIND | `mem_unboundV`, `groundT_iff`, `isBare_iff` (all pre-existing, `C43/Costs.lean`) | PROVED |
| C-12.7-TC | `tcost_*` (all pre-existing, `C43/Costs.lean`) | PROVED |
| C-12.7-TCR | `costE_TC_step1`, `costE_TC_step2` (+ existing `costE_TC_i` … `_iv`) | PROVED |
| C-13-SIG | `Sigma_def` | PROVED |
| C-14-RUNS | `runs_frozen`, `runs_owner`, `runs_owner_ops`, `Cex.runs_owner_mo6` | PROVED |
| C-14-KR | `KReach_spec` | PROVED |
| C-14-A0 | `A0i` … `A0v`, `A0_iff` | PROVED |
| C-14-A1 | `A1i` … `A1iv`, `A1_iff` | PROVED |
| C-14-A2 | `A2_def` | PROVED |
| C-14-A3 | `A3ac`, `A3b`, `A3_def` | PROVED |
| C-14-A4 | `A4_def` | PROVED |
| C-14-A5 | `A5_def` | PROVED |
| C-14-T1 | `T1_def` | PROVED |
| C-14-T2 | `T2state`, `T2trans`, `T2trans_def` | PROVED |
| S-KV | `SKV_inv`, `SKV_ops` | PROVED |
| S-TB | `STB_insert_dup` | PROVED |
| S-GR | `SGR_addEdge_absent`, `SGR_addEdge_idem` | PROVED |
| S-CL | `sortBy`, `listFn_sort`, `eq_of_perm_of_pairwise` | PROVED |
| C-16.2-RESP | `respOf_fail`, `respOfI_ok`, `respOfI_fail` | PROVED; grep audit `resp-no-alloc` NOT-ATTEMPTED |
| C-16.3-D7a | — | NOT-ATTEMPTED (audit `no-fault-label` and `SysReach`/`recover` property; no Lean lemma named) |
| C-16.6-NOOBS | `res_ctors`, `resp_no_state`, `no_repr_fields` | PROVED; grep audits NOT-ATTEMPTED |
