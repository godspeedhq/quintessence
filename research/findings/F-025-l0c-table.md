# F-025: the L0-only, NO and CHANGE rows of C-4.10 on the corrected-cost machine `L0E` (= C-4.10's L0C′)

Status: **Machine-checked.** Lean 4.36 core, with no `sorry`, `admit`, `axiom` or `native_decide`.
- `formal/lean/AuditC412.lean` runs `#print axioms` on all 546 public theorems under `Quintessence/C412/`.
- Each theorem uses a subset of `propext`, `Classical.choice` and `Quot.sound`; 7 use no axioms at all.

Inputs:
- C-4.10, specifically §4.0.1, §4.3 items 24 and 26–32, M10-1, M10-3, and every row carrying an -L0, NO or CHANGE token.
- R10, specifically W-1, O-1 and the M10-3 note on `AccRCC`.
- The Lean under `C48/`, `C49/`, `C410/` and `C411/`.

The sealed repository was not read. No existing file was edited; `Quintessence.lean` and the existing `Audit*.lean` files are untouched. Nothing was committed.

## 1. Key results

1. **M10-1 is a real model change.**
   - `C412.costEC` is `C43.costE` with every satisfaction call replaced by `evalDC`. On top of it:
     - `costUC`, `costC := costUC 64` and `costQUC` are defined;
     - **`L0E := {L0C with cost := costC}`** is C-4.10's L0C′.
   - The change is non-vacuous: `Cex.costC_differs` gives a sentence whose cost changes.
   - On TC-free formulas the two costs agree: `costC_eq_of_tcFree` and `L0E_cost_eq_of_tcFree`.
2. **R10 O-1 is now a Lean counterexample: the uncorrected cost vetoes where the corrected one admits.** `Cex.uncorrected_cost_vetoes` (`CostCex.lean`) gives a state `o3` reachable on both machines (`o3_reachableC`, `o3_reachableE`), built in three meta-commits:
   - an owner registers and seals an operation;
   - an operation grant with `b0 = 8` is issued;
   - the grantee installs `κo := ¬(tcOut ∧ ∃x. V^post(x))` under that grant.

   At `o3`:
   - `invoke L0C o3 1 9 [5] [] z0 = veto [11]`, because the uncorrected cost is 11 > 8;
   - `invoke L0E … = ok`, because the corrected cost is 8 and the guard holds (`costs_o4`).

   So the run classes of L0C and L0E differ. Every "for every run" result therefore had to be re-run, not transferred by congruence.
3. **R10 W-1: the cost-free shape relation is `CostSwap` (`Swap.lean`).** It holds when every `Logic` field except `cost` is equal (`costSwap_L0E_L0C`). The following parts of the machine never read cost:
   - meta-commits, scope, live, admissibility, trig, and the `*OfL` step functions;
   - the verdicts other than `ok`/`veto`: `invoke_costSwap_kind`, and in particular `inadmissible` (`invoke_inadmissible_costSwap`).

   Consequences:
   - **The FS-0 allocator class is unchanged**: `admAllocE_iff : AdmAllocE A ↔ AdmAllocC A`.
   - `invoke_costSwap` gives equal results when every non-SELF guard meeting `W` has equal cost.
   - `invoke_L0E_of_tcFree` covers the TC-free case.
4. **All four accommodations were re-run on `L0E`, both on the FS-14 relation and with M10-3** (fork A: `AccE*.lean`, `AccEM103.lean`).
   - On the FS-14 relation: `E.Acc.acc_kv_kmapE`, `E.Acc2.acc_tbE`, `E.AccGR.acc_grE` and `E.AccTR.acc_trE`, over `AccRCE := AccRLA L0E (metaCommitRL L0E) AdmAllocC`.
   - With M10-3, where A1(ii) and T2 are read with `evalC` (`AccRLE`): `…_kv_kmapEE`, `acc_tbEE`, `acc_grEE` and `acc_trEE`.
   - The proofs show that every guard over a template relation is SELF (`kmap_hS`, `tb_hS`, `gr_hS`, `tr_hS`), so the budget check never fires.
5. **A false statement in C-4.10.** §1.0 and rows C-13-SIG, S-CONV and the M10-3 notes say "the four visible subjects' Inv_S are TC-free". This is false: S_TR's I8 contains a TC atom (`M103.STR_inv_not_tcFree`).
   - Minimal repair: replace "TC-free" with **`safe`**, which all four subjects satisfy (`SKV_inv_safe`, `STB_inv_safe`, `SGR_inv_safe`, `STR_inv_safe`).
   - The M10-3 bridges (`sigmaC_iff`, `a1C_of_a1`, `t2C_of_t2`) are stated under `safe`, so no result is lost.
6. **MC-T22(a-coop) and (c) on the corrected machine, items 24 and 31** (`CoopE.lean`, `CoopEKMap.lean`, `CoopESpec.lean`).
   - Cost model:
     - `coopStepE` runs `invoke L0E` and charges with `costUC`/`costQUC`; that is, it uses FS-12.7's corrected E₀.
     - `gradeCoopSE := gradeCoopE && gradeObsSpaceE` is M8-4 on this machine.
     - `gradeCoopSE_sound` is the soundness lemma.
   - **`kmap_grade_coop_allE`** quantifies over **`C411.AdmAllocC`**, FS-0's class on the corrected machine; `kmap_grade_coop_allE'` states the same with `AdmAllocE`. It gives:
     - K_map instantiates on `L0E` at some `Gd` choice;
     - `gradeCoopSE … = true` for every `c_w ≥ 1` and every `S_KV` run, with `c = 32`.
     - Non-vacuity: `kmapTA_other_nonvacuousE` (passes at 32, fails at 0). The class is non-empty by `admAllocC_A0C`.
   - MC-T22(c): `slowfail_work_violationE`, `slowfail_grade_falseE`, `slowfail_large_NE`, `slowfail_instanceE`, `slowfail_instance_kmapE` and `scriptSF_runE`.
   - Bridge: `gradeCoopSE_eq` (`= C49.gradeCoopS`) under `KAgree` plus `KTC`, where every chargeable guard or query is TC-free (`kmapTA_ktc`, `ksft_ktc`).
   - **M8-3**: `CoopTV` is a template whose `WK` reads the fact set only, with `toCoopT`. `WKFactOnly`, `WKFactOnly_view`, `kmapTA_WKFactOnly` and `kmapTA_view` show that K_map's (and K_slowfail's) `WK` reads no state, in particular not `Alloc`.
7. **B-T11-utv: the "Γ reachable" narrowing is unnecessary** (fork C, R9 V-8 proved).
   - `Utv.utv_sigma0_no_granted_guardL` holds for every logic, every Γ and every allocator, given `ScriptByOwner` and A0(iii).
   - `ScriptByOwner` stays necessary: `C49.Cex.foreign_script_guard`.
   - `ThNV.thnv_regFI_utv_ownerC` gives MC-T11(ii) on L0C for every ν and every Γ.

## 2. Row table

Abbreviations:
- "every L" means the statement is proved for every logic, which machine rule (b) accepts.
- "E" means the statement is on `L0E`.
- "C" means it is on `L0C`, the evaluator-corrected machine. Its results transfer to `L0E` wherever the row reads no cost (`CostSwap`).

All names are under `Quintessence.C412` unless qualified.

### Part A

| Row | Old | L0C/L0E Lean name(s) | New token |
|---|---|---|---|
| C-0-ADM-INV | MATCH-L0 | `invoke_inadmissible_iffL` (every L), `Cex.choice_dependence_inadmissibleC`; `invoke_inadmissible_costSwap` (cost-free) | MATCH |
| C-0-ADM-META | MATCH-L0 | `admissibleMR_iff` (logic-free), `Cex.n1_meta_literal_RC`, `C411.Cex.q1_blocked_repairedC` | MATCH |
| C-4.1-CTX-O | MATCH-L0 | `invoke_outsL` (every L), `invoke_outsC` | MATCH |
| C-6-IC | MATCH-L0 | `metaCommitRL_install_iffL` (every L), `Cex.c13C`, `Cex.install_label_indicesC`, `Cex.s1_no_remintC` | MATCH |
| C-6-MO5 | MATCH-L0 | `guardAuth_iff` (every L), `Cex.p11_second_guardC` | MATCH |
| C-7-7S | MATCH-L0 | `invoke_sealed_specL` (every L) | MATCH |
| C-7-8 | MATCH-L0 | `invoke_dead_specL` (every L) | MATCH |
| C-7-10 | MATCH-L0 | `invoke_outsL`, `invoke_outsC` | MATCH |
| C-11.1-INST | MATCH-L0 | `instantiateL_spec` (every L) | MATCH |
| C-12.6-EXEC | MATCH-L0 | `CostE.execSteps_specC` (`guardsRunC`, `evalC`) | MATCH |
| C-12.6-WORK | CHANGE | M10-1 done. `CostE.workHE` with `CostE.workHE_s1`, `_s24`, `_s5`, `_s6`, `_s7`, `_s9`, `_s10` (charges `costUC`/`costQUC`, step-9 sets `BOfL L0E`/`VOfL L0E`) | MATCH (E) |
| C-12.6-WBITS | MATCH-L0 | `CostE.wbitsHE_spec` (Δ read from `invoke L0E`) | MATCH (E) |
| C-12.6-OBS | CHANGE | M10-1 done. `CostE.obsHE_spec` (`costQUC`, `evalQC`) | MATCH (E) |
| C-12.7-C | CHANGE | `costEC_C` (M10-1) | MATCH |
| C-12.7-TCR | CHANGE | `costEC_TC`, `costEC_TC_i`…`_iv`, `tcEdgeC`/`tcFxC`/`tcBxC`/`tcStep3C` | MATCH |
| C-12.7-IFPR | CHANGE | `costEC_IFP` | MATCH |
| C-12.7-CNT | CHANGE | `costEC_CNT` | MATCH |
| C-12.7-SUM | CHANGE | `costEC_SUM` | MATCH |
| C-12.7-Q | CHANGE | `costQUC_spec` | MATCH |
| C-12.9-WC | ENC-DONE-L0 | `CostE.gradeCoopSE`, `CostE.gradeCoopSE_sound`, `CostE.gradeObsSpaceE`; non-vacuity `CostE.kmapTA_other_nonvacuousE` | ENC-DONE (E) |
| C-13-SIG | MATCH-L0 | M10-3: `M103.SigmaC`, `M103.holdsSC`, `M103.sigmaC_iff` (under `safe`); `SKV/STB/SGR/STR_inv_safe` | MATCH. The note's "TC-free" must read "safe" (`M103.STR_inv_not_tcFree`) |
| C-14-RUNS | MATCH-L0 | `Tmpl.runs_KReachRL`, `Tmpl.runs_frozenL` (every L) | MATCH |
| C-14-KR | MATCH-L0 | `Tmpl.KReachL_spec` (every L) | MATCH |
| C-14-A2 | MATCH-L0 | `Tmpl.A2L_def` (every L) | MATCH |
| C-14-A3 | MATCH-L0 | `Tmpl.A3L_def` (every L); the open side-check is now `Utv.utv_sigma0_no_granted_guardL` | MATCH |
| C-14-A4 | MATCH-L0 | `Tmpl.A4L_def`, `Tmpl.A4L_L0C_def` | MATCH |
| C-14-A5 | MATCH-L0 | `Tmpl.A5L_def` (every L) | MATCH |
| C-14-T2 | MATCH-L0 | M10-3: `M103.T2C`, `M103.t2C_of_t2`, `M103.AccRLE` | MATCH |
| S-CONV | MATCH-L0 | `M103.SigmaC`, `M103.sigmaC_iff` | MATCH ("safe", not "TC-free") |
| S-KMAP | MATCH-L0 | `E.Acc.acc_kv_kmapE`, `E.Acc.acc_kv_kmapEE`, `E.Acc.instantiateCE_KMap`, `CostE.kmap_grade_coop_allE` | MATCH |
| S-KSLOW | MATCH-L0 | `CostE.scriptSF_runE`, `CostE.ksft_ktc` | MATCH |
| C-16.3-D4 | ENC-DONE-L0 | `Resp.resp_idents_allocC`, `resp_idents_alloc_metaC`, `obs_idents_allocC`, `fail_label_choice_indepC`, `fail_label_choice_indep_metaC` | ENC-DONE |
| C-16.4-SERIAL | ENC-DONE-L0 | `Persist.background_loses_ackC` (on `C411.tsysC`) | ENC-DONE |
| C-16.5-FA7 | ENC-DONE-L0 | `Persist.rollback_loses_ackC`, `rollback_loses_ackC_instance` | ENC-DONE |

### Part B

| Row | Old | L0C/L0E Lean name(s) | New token |
|---|---|---|---|
| B-T1a | YES-L0 | `inv_metaL` (every L), `inv_metaC`; also existing `C410.AccTR.inv_meta`, which already states the full conjunction | YES |
| B-T2-chk | CHECK-L0 | `Cex.inv_id_attack_blocked_RC`, `Cex.nores_attack_blocked_RC`, `Cex.nores_code_constant_blocked_RC` | CHECK |
| B-T2b-a-inv | YES-L0 | `mintRenamingC`, `mintRenamingC_equiv`, `Cex.mint_renaming_checkC` | YES |
| B-T2b-a-meta | YES+-L0 | `mintRenamingRC`, `metaCommitRL_slot_alphaL` (every L), `Cex.mint_renaming_repairedC` | YES+ |
| B-T2c-reach | YES-L0 | `reachable_renC`, `step_renC`, `steps_renC`, `metaCommitRL_renC`, `Cex.reachable_ren_instanceC` | YES |
| B-T3-frz | YES-L0 | `frozen_writer_set_fixedL`/`C` | YES |
| B-T3-nv | YES-L0 | `Cex.frozen_sealed_reachableC` | YES |
| B-T3-perm | YES-L0 | `perm_grant_irrevL`/`C`, `step_rel_monoL`/`C` | YES |
| B-T3-r2 | CHECK-L0 | `Cex.r2t1_blocked_repairedC` | CHECK |
| B-T5a | YES+-L0 | `frameC` (L0C); **`frameE`** (`evalC` and `costUC`, L0E); `costUC_congr`, `costQUC_congr`, `costEC_inv` | YES+ |
| B-T5c | CHECK-L0 | `Cex.inv_state_attack_blocked_RC` | CHECK |
| B-T6-chk | CHECK-L0 | `Cex.ρ1_reachable_RC`, `Cex.σA_reachable_RC`, `Cex.σB_reachable_RC` | CHECK |
| B-T8f-cor | YES-L0 | `Frozen.frozen_guards_constantC`, `_accC`, `_accC₂` (reachable Γ, as in the original) | YES |
| B-T8g-i | YES-L0 | `C410.inv_gpg`, `Cex.p11_second_guard_RC` | YES |
| B-T8g-neg | CHECK-L0 | `Cex.exposure_every_invocation_false_RC` | CHECK |
| B-T8g-iii | YES+-L0 | `C44.classify_capped`/`_guard` (every L), `Cex.classify_capped_instanceC` | YES+ |
| B-T9c | YES-L0 | `no_store_wide_brickL`/`C`, `Cex.no_brick_instanceC` | YES |
| B-T10b | YES-L0 | none. This needs a port of C44's Th-G observer half (like `C411.ThGOpC.thG_op_okG`) to `AccRCC`/`AccRCE` | **stays** YES-L0 |
| B-T10c | YES+-L0 | none. Same reason as B-T10b | **stays** YES+-L0 |
| B-T11 | YES-L0 | `ThNV.thnv_regFIC`, `ThNV.thnv_regFI_HC`; core `thnv_coreRL` (every L) | YES |
| B-T11-utv | **NO** | `Utv.utv_sigma0_no_granted_guardL` (every L, **every Γ**), `…C`, `…5`; `ThNV.thnv_regFI_utv_ownerC` (every ν, every Γ); non-vacuity `ThNV.kmapC_noGrantedGuard`, `kmapC_noGrantedGuard_A0C` | **YES** (target not narrowed) |
| B-T14c | YES-L0 | `fuel_exhaustionL` (every L, so it covers L0E), `Cex.fuel_exhaustion_instance_RC` | YES |
| B-T14d | YES-L0 | `fuelMintInvariantC` (L0C); **`fuelMintInvariantE`** (L0E: corrected cost, `budgetHit L0E`, `BOfL`/`VOfL L0E`); `costC_ren`, `budgetHit_renE`, `vetoB_renE`, `vetoV_renE` | YES |
| B-T14e | YES-L0 | `costEC_*` row lemmas, `costEC_total`, `costUC_spec`, `costQUC_spec`, `L0E_cost_spec`; vectors `Cex.tc_cost_checkC` (57/84), `Cex.p8_instanceC` (260) | YES |
| B-T25 | YES-L0 | `eval_total_illsortedC`, `atom_illsorted_falseDC`, `C411.atom_illsorted_false_reachableDC`, `Cex.p9_checksC` | YES |
| B-FA7 | CHECK-L0 | `Persist.rollback_loses_ackC` | CHECK |
| B-S4 | CHECK-L0 | `Persist.background_loses_ackC` | CHECK |
| B-T28a | YES-L0 | `Resp.resp_idents_allocC`, `Resp.resp_idents_alloc_metaC` | YES |
| B-T28a-obs | YES-L0 | `Resp.obs_idents_allocC`, `Resp.obs_idents_alloc_stC` | YES |
| B-T28b | YES-L0 | `Resp.fail_label_choice_indepC` | YES |
| B-T28b-meta | YES+-L0 | `Resp.fail_label_choice_indep_metaC` | YES+ |
| B-T28c | CHECK-L0 | `Resp.Cex.install_label_indicesC`, `Resp.Cex.s1_no_remintC`, `Resp.Cex.fail_meta_instanceC`, `Resp.Cex.observer_repaired_instanceC` | CHECK |
| B-M8-xfer | YES-L0 | none. Its cited transfer lemmas were not re-proved; the direct accommodations (`acc_*E`, `acc_*EE`, `C411.acc_*CC`) supersede them | **stays** YES-L0 (or retire the row in favour of B-T12/T20/T23/T24) |
| B-T22a-coop | **NO** | **`CostE.kmap_grade_coop_allE`** (class `C411.AdmAllocC`, instantiation on `L0E`, corrected charges, M8-4 `gradeCoopSE`), `kmap_grade_coop_allE'`; non-vacuity `kmapTA_other_nonvacuousE` | **YES**. It is not YES+ because R9's residue `workH_zf_indep` is not stated |
| B-T22c-coop | **NO** | `CostE.slowfail_work_violationE`, **`slowfail_grade_falseE`**, `slowfail_large_NE`, `scriptSF_runE`; instances `slowfail_instanceE`, `slowfail_instance_kmapE` | **YES+** (any values, explicit threshold) |

**Count:** 66 of the 69 rows can be raised: all 34 in part A and 32 of 35 in part B. Three stay: B-T10b, B-T10c and B-M8-xfer.

## 3. §4.3 items

| Item | Status |
|---|---|
| 24 (MC-T22 on L0C, AdmAllocC, gradeCoopS, M10-1) | done, except `workH_zf_indep` |
| 26 (core invariants) | done (fork B) |
| 27 (invocation and fuel lemmas, costE rows after M10-1) | done |
| 28 (template/run-class spec rows) | done (fork C) |
| 29 (Th-G, MC-T10/11, MC-T28) | MC-T11 including utv, MC-T28 and persistence are done. **MC-T10b/c (Th-G observer half) are open** |
| 30 (vectors) | done |
| 31 (cost model on L0C/L0E) | done |
| 32 (M10-3) | done (`M103`, with the safe repair) |

## 4. Files (new, `formal/lean/Quintessence/C412/`)

- Mine:
  - `Cost.lean` and `CostSpec.lean`: M10-1 definitions and row lemmas;
  - `Gen.lean`: generic step functions and every-L invocation lemmas;
  - `Swap.lean`: `CostSwap`, W-1;
  - `CostCex.lean`: O-1;
  - `CostInv.lean`: `costEC_inv`, congruence, `frameE`;
  - `CostVec.lean`;
  - `FuelE.lean`;
  - `CoopE.lean`, `CoopEKMap.lean` and `CoopESpec.lean`: items 24, 31, M8-3 and M8-4.
- Fork B: `CoreInv`, `CoreRen`, `CoreLogic`, `VecC`.
- Fork A: `AccEMachine`, `AccEMach`, `AccEKMap`, `AccETB`, `AccEGR`, `AccETR`, `AccEAlloc`, `AccEM103`.
- Fork C: `RespPersist`, `Resp`, `Tmpl`, `TmplUtv`, `TmplThNV`, `TmplFrozen`.
- `formal/lean/AuditC412.lean`: imports all 29 modules and prints the axioms of 546 theorems.
