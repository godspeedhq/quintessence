# RECHECK6: Lean model of candidate C-6 (target: draft 3, `foundations/candidates/C-6.3.md`; M6-0 to M6-3 were built against draft 2)

Status: M6-0 to M6-3, M6-6 (C6-P, against C-6.5) and M6-7 done; M6-5 coop done, χ = nc encoded with its negative half (C6-K3 positive half open, see below). Draft 3 moved Δ-K9 (`wout_R`) to the ledger: not built (A6-w is C-5.6's). `probe6` deferred (R17-N8; draft 3 repairs the TC charge). This lists the C6 modules, the names proved, and what waits for later phases.
Phase numbers are draft 2's (§1.0F6 plan). Draft 2 renumbered the phases: draft 1's M6-8 (the
evaluator port) is draft 2's M6-7.

Every file was checked alone with `scripts/leancheck.ps1` (a copy that keeps the full output; same
watchdog), under `formal/lean/.leanlock`. None has `sorry`, `admit`, an added axiom or `native_decide`.
`C6/Axioms.lean` prints the axioms: each main theorem uses a subset of `[propext, Classical.choice, Quot.sound]`.
The C6 modules are not imported by `Quintessence.lean`. No C5 file was changed.

## Modules

| File | Phase | Contents | Check (peak) |
|---|---|---|---|
| `Values6.lean` | M6-1 | `divV`, `modV` (Fix 63); `modV_range_pos/neg`, `divV_mod_recompose`, `divV_eq_fdiv`, `divV_natAbs_le`, `modV_natAbs_lt` (𝓛2 claim), `build_bot_of_identPrin6`, `ops_ren_invariant6`, `divV_ren`, `modV_ren` | 0 errors, 264 MB |
| `L6.lean` | M6-1 | `Term6` (= L₅ + `div`, `mod`), `Formula6`, `Query6`, syntax functions, `evalT6`, `evalD6`, `letEnv6`, `dom6`, `numBound6`, `eval6`, `evalQ6` | 0 errors, 305 MB |
| `Up6.lean` | M6-1 | `Term6.up`, `Formula6.up`, `Query6.up`; `evalT6_up`, `evalD6_up`, `letEnv6_up`, `dom6_up`, `numBound6_up`, **`eval6_up`**, **`evalQ6_up`**, `eval6_up_L0E`, `evalQ6_up_L0E`, `Term6/Formula6/Query6.up_inj` | 0 errors, 342 MB |
| `WF6.lean` | M6-1 | `Term6.sortOf6`, `Formula6.binders6`, `Formula6.letOK6`, `stateC6`, `cvocab6`; `sortOf6_up`, `binders6_up`, **`letOK6_up`**, `stateC6_up`, `cvocab6_up` | 0 errors, 307 MB |
| `Cost6.lean` | M6-2 | E₆: `tcost6`, `atomCost6`, `costE6`, `costU6`, `cost6` (= E₆^{64}), `costQU6`; `tcost6_div`, `tcost6_mod`, `tcost6_up`, `atomCost6_up`, **`costE6_up`**, `costU6_up`, `cost6_up`, `costQU6_up`, `cost6_up_L0E`, `hcost6_L0E` | 0 errors, 323 MB |
| `EvalIx6.lean` | M6-7 | port of E1: `evalIx6`, `letEnvIx6`, `evalIxS6`, `evalQIx6`; `gd_sound`, `tuplesG_filter`, **`evalIx6_eq_evalD6`**, `letEnvIx6_eq_letEnv6`, `evalIxS6_eq_eval6`, **`evalQIx6_eq_evalQ6`** (no hypotheses) | 0 errors, 345 MB |
| `Vec6.lean` | RC-28 | kernel checks through `evalQIx6`/`evalIxS6`: `qOdd_ans` (floor `div`/`mod` on `-3`), `divZero_false`, `divStr_false`, `value_checks` | 0 errors, 245 MB |
| `Anti6.lean` | M6-2 | MC-T14′: `tcost6_anti`, `atomCost6_anti`, **`costE6_anti`** (every row, `1 ≤ u ≤ u′`), `costU6_anti`, `costQU6_anti`, `cost6_le` (port of `C5/Anti5`; the `div`/`mod` row is antitone like `·`'s) | 0 errors, 259 MB |
| `GenericSet6.lean` | M6-2 (support) | port of `C5/GenericSet`: `Formula6.ren` syntax lemmas, `sumOf6_perm`, `catOf6_setEq`, `evalT6_rel` (new `div`/`mod` cases via `divV_ren`/`modV_ren`), **`evalD6_rel`**, `letEnv6_rel`, `dom6_relS`, **`eval6_generic_set`**, **`evalQ6_generic_set`**, `set_extensionality6`, `set_extensionalityQ6`, `eval6_congr`, `evalQ6_congr`, `locality6`, `query_locality6` | 0 errors, 322 MB |
| `Cost6Gen.lean` | M6-2 | port of `C5/Cost5Gen`: `tcost6_rel`, `atomCost6_rel`, `catPa6_perm`, **`costE6_rel`**, `costU6_rel`, `costQU6_rel`, **`costU6_generic`**, `costQU6_generic`, **`cost6_generic`**, `costU6_congr`, `costQU6_congr`, **`cost_setext6`**, **`cost_locality6`**, `costQ_locality6` | 0 errors, 324 MB |
| `Mor.lean` | M6-3 | `Mor L L′`: a morphism between two `C5.Logic5` instances (injective on formulas and queries, preserves `eval`, `cost`, `evalQ`, `refs`, `refsQ`, `idents`, `identsQ`, `arity`, `outSorts`, `progOK`, `progOKQ`, `cvocab`, `stateC`, commutes with `renF`/`renQ`). Generic naturality of the C-5 core: **`Mor.invoke_up`** (every argument list, atoms and `Rel`), `Mor.applyOp_up`, `Mor.metaCommit_up`, `Mor.resolveOne_up`, **`Mor.metaCommitP_up`** (placeholders in codes and constraints included), `Mor.step_up`, `Mor.steps_up`, **`Mor.reachable_up`** | 0 errors, 347 MB |
| `Core6.lean` | M6-3 | `L6 H cost : Logic5 Formula6 Query6` (Core6 = the C-5 core functions over `L6 H (cost6 H)`); `Formula6.idents`, `Query6.idents`, `argRelAr6`, `letSorts6`, `Query6.outSorts6`, `Formula6.progOK6`, `Query6.progOK6`, `Term6/Formula6/Query6.ren`; `mor56 H : Mor (L5 H (cost5 H)) (L6 H (cost6 H))`; **`invoke_up_C56`**, `metaCommit_up_C56`, **`metaCommitP_up_C56`**, **`reachable_up_C56`**; composed with [MC-C5] (no cost hypothesis): **`invoke_up_L0E6`**, `metaCommitP_up_L0E6`, **`metaCommitR_up_L0E6`**, `reachable_up_L0E6`, **`reachableR_up_L0E6`** | 0 errors, 325 MB |
| `Coop6.lean` | M6-5 | `Mor.Tof_up` … `Mor.VOf_up` (FS-7 step functions natural under every core morphism); Core6 charges `workH6`, `wbitsH6`, `spaceH6`, `obsH6` (E₆ at `u = w_H`); coop run `CoopT6`, `coopStep6`, `induced6`, `coopRecords6`, **`gradeCoop6`** (FS-12.9 μ = wc, χ = coop, Δ7 allowance, A6-w as C-5.6, M8-4 observer `space_H`); transfer through `mor56`: **`workH6_up`**, `wbitsH6_up`, `spaceH6_up`, `evCharges6_up` (equal, every `u`, ν, `Rel` args), `coopRecords6_up` (equal lists), **`gradeCoop6_up`** (`gradeCoop6 (upK6 K) = gradeCoop5 K`) | 0 errors, 359 MB |
| `Coop6KMap.lean` | M6-5 | `script6`, `σK6`, `mc_script6`, `instantiate_KMap6` (every allocator of `Adm5 (L6 H E₆)`); **`kmap_grade_coop6`** (MC-T22(a-coop), `c = 32`, every `c_w ≥ 1`, every `S_KV` run), `kmap_coop6_nonvacuous`; `scriptSF_run6`, **`slowfail_work_violation6`**, **`slowfail_grade_false6`**, `slowfail_large_N6`, `slowfail_instance6` (MC-T22(c)) | 0 errors, 288 MB |
| `NcRun6.lean` | M6-5, C6-K3 | χ = nc: `NcEv` (attempted commit by any principal: any invocation with any `zf`, any meta-commit batch with any `M`; or honest event), `NcT6` (+ `rz`), `ncStep6`, `ncInduced6` (ρ̂), `ncHon6`, `ncSizes6`, `ncRecords6`, **`gradeNc6`**; `ncInduced6_coop`, `ncHon6_coop`, `ncSizes6_coop`, **`coop_rec_mem_nc`** (a coop run is an nc host run; its coop records are nc records); **`slowfail_grade_false_nc6`** (MC-T22(c-nc)), `slowfail_large_N_nc6`, `slowfail_instance_nc6`. (`kmap_grade_nc6`: see `NcKMapGrade6.lean`) | 0 errors, 286 MB |
| `NcQS6.lean` | C6-K3 (+) piece 1 | `term_sound6`, `mapM_sound6`, `var_sound6`; **`qsound_L6`** (`G.QSound (L6 H c)`: `evalQ6` sound against `outSorts6`), **`typed_reachable_L6`** (`G.typed_reachable` for L₆) | 0 errors, 343 MB |
| `NcKMap6.lean` | C6-K3 (+) piece 1 | Core6 codes `codePut6`/`codeRemove6`/`TKV6`; `KF6` (K's facts, typed `Map` rows, guards meeting `Map` are K's); row lemmas `rows_put6`, `rows_remove6`; **`invoke_put6`**, `invoke_remove_present6`, `invoke_remove_absent6`; **`inv_effect6`** (every admitted invocation on a `KF6` state is a put by τ(put), a present remove by τ(remove), or leaves `Map` rows unchanged) | 0 errors, 355 MB |
| `NcInv6.lean` | C6-K3 (+) piece 1 | `Inv6` (reach, `KF6`, rel, seals, guard count 1); `count_applyOp`, `count_meta`; **`kinv6`** (the `K_map` run invariant over every Core6 step sequence from σK6), `func_inv6` | 0 errors, 288 MB |
| `NcWork6.lean` | C6-K3 (+) piece 2 | closed forms `workH6_ok`, `workH6_fail`, `workH6_malformed` | 0 errors, 291 MB |
| `NcCong6.lean` | C6-K3 (+) piece 2 | `AgreeM` (same `Map` facts); `trig_K6`, closed forms of P1/w5/w6/w10; **`workOk_put_cong`**, **`workOk_rem_cong`** | 0 errors, 293 MB (first version killed at 11993 MB, rewritten with closed forms) |
| `NcStep6.lean` | C6-K3 (+) piece 2 | `spaceH6_cong`, `kvSize6_cong`, **`coopStep6_cong`** (same flag, agreeing post-states), **`evCharges6_cong`** (work, wbits, space, wit, obs, osp equal at agreeing `KF6` states with guard count 1) | 0 errors, 291 MB |
| `NcKMapGrade6.lean` | C6-K3 (+) piece 3 | `kRz6`, `KMapNc6`; `coopStep6_KV`; **`nc_one`**, **`nc_sim`** (record alignment: ρ̂ fully induced in coop from σK6, `S_KV` steps, equal `size(α)` list, every honest record equals the coop record at its index); `kmap_coop6_at`; **`kmap_grade_nc6`** (MC-T22(a-nc), `c = 32`, every `c_w ≥ 1`, every host run with `S_KV` honest events) | 0 errors, 362 MB |
| `PFs6.lean` | M6-6, C6-P(i) | per-file device (FA-EX): `Fs` (durable/visible images, dirty blocks, errseq `es`/`rp`, handles `hf`/`seen`/`isOpen`), events `write`, `wb` (writeback; `ok`, `land`, `keep`), `flush` (per-handle error report, FA-1′), `openH`, `close`, `crashProc`, `crashPower` (outcome must be a `Fate` of pending writes), `forget` (FA-1′(e) forgetting); `RPH6` (FA-1′(e) as an explicit parameter, L-124); `Fate`, `fate_iff` (= `reorderCrash`), cell lemmas | 0 errors, 233 MB |
| `PRed6.lean` | M6-6, C6-P(i) | **`errFault_reduces6`** (err/power recovery ⇒ a FA-2 outcome: a crash-model image over the logged writes), **`procSync_reduces6`** (proc recovery + SC-9's `ok` flush ⇒ every write landed, under `RPH6`), `fa1_b6`, `err_only_if6`, **`fail_reported6`** (per-handle reporting), `rph_needed6` (concrete trace: without FA-1′(e) the SC-9 flush is `ok` though a write was lost), `stale_vis6` (visible ≠ logical image), **`wlog_eq_wlogH`** (SC-RM: the logical image depends only on writes, for programs and observers), **`converge6`** (SC-DR) | 0 errors, 280 MB |
| `PNs6.lean` | M6-6, C6-P(i) | FA-NS: namespace actions `create`/`unlink`/`rename` (atomic), dependency order `NDep`, pending queue with `promote`; **`ns_closed6`** (durable namespace is dependency-closed), **`ns_sticky6`** (namespace errors sticky until remount), `ns_remount6`, `dsync_err_if6`, `dsync_err_only_if6` | 0 errors, 266 MB |
| `PSC1m6.lean` | M6-6, C6-P(ii)/(vi) | `DMech` (C-4.12 `Mechanism` over indexed states + delayed program `progD`), `segW` (per-commit writes on the logical image, Fix 90), `Issued` (complete commits + strict prefix of the next), **`PrefixAtomic6`** (SC-1m (a) power, (b) flush, (c) proc), `prefixAtomic_durable6` | 0 errors, 235 MB |
| `PTr6.lean` | M6-6, C6-P(ii) | `Cls`, `CP`, `Kind`, log entries `Ent`, `Cfg`, `top`, `dIdx`, `logical`, **`TStep`** (`TraceC6`: `commitP` only with nothing pending (Fix 93), `commitD` (SC-2p), `issue`, `sync`, `release` (durable-class rule), `recover κ` (implementation-owned outcome: proc = all issued writes land; power = crash-model outcome; mid-commit prefixes included), `crashP`), `Exe`, `cfg0` | 0 errors, 234 MB |
| `PTr6Inv.lean` | M6-6, C6-P(ii)/(iv) | `TInv`; `tinv_step`; **`trace_inv6`** (D1: durable image clean and recovering `(base, σ_base)`, lineage committed), `rec_core` | 0 errors, 288 MB |
| `PTrD6.lean` | M6-6, C6-P(ii) | `live`, `cdur`, `step_shape`, `EpI`, **`rec_index`** (recovery of kind ρ resumes at `≥ dIdx ρ`), `Trk`, **`durable_survives6`** (D3′/D4′), **`release_durable6`** (D2′, durable components) | 0 errors, 235 MB |
| `PD8_6.lean` | M6-6, C6-P(iii) | allocator model with a power-durable reservation record; **`persist_no_reABA_res6`** (D8′ with Fix 103 ⇒ an Ident revealed by containment or by naming is never re-minted), **`reABA_without_res6`** (concrete trace without the guard) | 0 errors, 246 MB |
| `PRedo6.lean` | M6-6, C6-P(vi) | `redoGroup6` (header + generation-tagged records; delayed commit = one block write; durable commit/repair = new header + flush); **`redoGroup6_contract`** (C-4.12 `Correct` under `HonestFlush` ∧ `CrashSubset`), **`redoGroup6_correct`** (SC-1m) | 0 errors, 303 MB |
| `PInst6.lean` | M6-6, C6-P(iv)/(v) | **`persist_safe6`** (MC-T26(a) on Core6), **`persist_cow_instance6`**, **`persist_redo_instance6`** (durable classes), **`trace_reachable6`** (MC-T26(a) on `TraceC6`) | 0 errors, 282 MB |
| `PTime6.lean` | M6-6, C6-P(ii) | timed index-level refinement of `TraceC6`: clock, flush in flight, FA-8 and SC-10 as `tick` guards, minimum delay `λ ≤ δ` at release, recoveries as in `rec_index`; `Gr`, `TC`, `TEv`, `TEnabled`, `tstep`, `TRun`, `TLive`, `Covered`; `live_app`, `live_trec`, `fresh_step`, `tbase_step` | 0 errors, 229 MB |
| `PTime6Inv.lean` | M6-6, C6-P(ii) | `OW`, `OP`, `TInvT`; `tinvT_step`, `tinvT_run`; **`release_delayed6`** (D2′ for delayed and durable components, both kinds, strict binding, Fix 106); **`closed_binding_fails6`** (SF-1: closed binding fails for a compliant run) | 0 errors, 249 MB |
| `PInstD6.lean` | M6-6, F-87 | `enc6`/`dec6` (index as one more block), `cowD6`, `redoD6` (`DMech`, empty `progD`), `prefixAtomic_none6`; **`cowD6_correct`**, **`redoD6_correct`**; **`trace_reachable_cow6`**, **`trace_reachable_redo6`** (MC-T26(a) on `TraceC6`, Core6, all classes durable) | 0 errors, 295 MB |
| `NcTau6.lean` | C6-K3, F-86 | **`RzTau6`** (A2's τ-clause as a hypothesis on nc templates); **`rz_tau6`** (`KMapNc6` satisfies it on every `S_KV` step, `o₁ ≠ o₂`); **`kmap_grade_nc6_tau`** (`kmap_grade_nc6` with the τ-clause in its conclusion) | 0 errors, 292 MB |
| `RunLen6.lean` | C6-FT, F-85 | FS-12.1 run length (Fix 99): **`RunLenOK`** (R's step charges on ρ̂, at `wRep`, number exactly the steps of ρ̂), `gradeCoop6L`, `gradeNc6L` (the grade checks with the test), `gradeCoop6L_sound`, `gradeNc6L_sound`; the gap: `nilRef`, `coopRecords6_nilRef` (`Z6` truncates), `gradeCoop6_nilRef`, **`gradeCoop6L_nilRef`**, **`gradeNc6L_nilRef`**; `runLen_rhash7`; **`kmap_grade_coop6L`**, **`kmap_grade_nc6L`**, `slowfail_grade_false6L`, `slowfail_grade_false_nc6L` | 0 errors, 286 MB |
| `Probe6.lean` | C6-FT, F-74 | `probe_𝔅` (C-6.7 Δ-K8, Fix 108) over device heads `B`: `devRef`, `matchCnt6`, `atomProbe6` (max(1, size of M) per probe), (TC)(i) per Fix 81 (`best6` max over orders, `lvlWalk6`, `levNodes6`, `tcProbe6`), **`probe6`**, `probeU6`, `probeQU6`; **`probe6_nil`**, **`probe6_mono`**, **`probe6_rel`**/`probeU6_rel`/`probeQU6_rel` (𝓛1, set form, 𝔅 renamed), **`probe_setext6`**, `probeQ_setext6`, `probeU6_generic`, **`probe6_le_costE6`** (TC-free only) | 0 errors, 370 MB |
| `ProbeEv6.lean` | C6-FT, F-74 | per event: `PItem`, `chargedItems6` (`workH6`'s formulas and queries, its control flow), **`probeH6`** = Σ `probe_𝔅` over them (flag `grantAll` for grant members under ν = up-to-veto), `probeObs6`; `probeH6_nil`, `probeH6_mono`, **`probeH6_grantAll_mono`**; Fix 109 instance **`probeH6F109`** (`grantAll = true`), `grantAll_filter_all`, `grantFalse_filter`, `probeH6F109_nil`, `probeH6F109_mono`, `probeH6_le_F109` | 0 errors, 335 MB |
| `ProbeVec6.lean` | C6-FT, F-74 | `decide +kernel` checks: LET-Σ over a free base sequence probes the device head once per `D_Int` value: `probe_q4` (12 = 3·4), `probe_q5` (15 = 3·5), `probe_q4_undeclared` (0) | 0 errors, 275 MB |
| `Axioms.lean` | M6-8 | `#print axioms` of the theorems above (108 lines + 29 M6-6 theorems + 11 C-6.6-phase theorems + 12 F-85 theorems + `fate_iff`, cited by FAITH6, + 25 F-74 theorems + 5 Fix 109 theorems; 190 lines: 167 on `[propext, Classical.choice, Quot.sound]`, 17 on `[propext, Quot.sound]`, 6 on `[propext]`; no `sorryAx`, no `Lean.ofReduceBool`). The `div`/`mod` lines are kept and marked ledger (C-6.6 Δ-A1) | 0 errors, 288 MB |
| `NotInScope/Iser6.lean` | — | **not in C-6.2 scope** (draft 1 Δ-A2): `iserV`, `leb_prefix`, `serIser_prefix`, `ser_ne_iser`, `iserV_inj`, `codes_unique` | 0 errors, 236 MB |
| `NotInScope/Ext6.lean` | — | **not in C-6.2 scope** (draft 1 Δ-K5): `extAgg`, `extAgg_spec`, `extAgg_setEq` (draft 1's `minOf_setEq`), `extAgg_identPrin` | 0 errors, 244 MB |

## Status of the proposed names (draft 2)

| Name | Status |
|---|---|
| `divV`, `modV`, `tcost6_div` (F-72) | done |
| `evalD6_up` (M6-1) | done, with `eval6_up`, `evalQ6_up` |
| `costE6_up` (M6-2, C6-1) | done, for every `u` and every let-bound set `Bl`; `cost6_up_L0E` is the composed `hcost` |
| MC-T14′ properties of E₆ (`costE6_anti`, genericity, set-extensionality) | done: `costE6_anti`/`costU6_anti`/`costQU6_anti`/`cost6_le`; `costU6_generic`/`costQU6_generic`/`cost6_generic` (set form, `PRelS`); `cost_setext6`, `cost_locality6`, `costQ_locality6` |
| `evalIx6`, `evalQIx6_eq_evalQ6` (M6-7, C6-E1) | done, no hypotheses, every L₆ constructor |
| `invoke_up_C56`, `metaCommit_up_C56`, `reachable_up_C56`, `invoke_up_L0E6`, `metaCommitR_up_L0E6` (M6-3) | done (`Core6.lean`), every `H`, no hypothesis; also `metaCommitP_up_C56`, `metaCommitP_up_L0E6`, `reachable_up_L0E6`, `reachableR_up_L0E6`. C5's `Emb` has a C-4.12 source, so the C-5 → C-6 step uses the new generic `Mor` (both sides `Logic5`); `cost6_up` is its cost field |
| `build_bot_of_identPrin`, `ops_ren_invariant` extended (F-7) | done (`…6`) |
| Coop6: `kmap_grade_coop6`, `slowfail_grade_false6`, `gradeCoop6` (M6-5, RC-22 coop) | done, by exact transfer from C-5 (`gradeCoop6_up`) |
| `wout_R` (draft 2 Δ-K9) | **dropped** (draft 3 moves it to the ledger). Not built; nothing to move to `NotInScope/` |
| `NcRun6` (F-73), `slowfail_grade_false_nc6` (C6-K3 negative half) | done |
| `kmap_grade_nc6` (C6-K3 positive half, U-17) | **done** (U-17 answered positively for `K_map`). See "C6-K3 status" below |
| `probe6` (F-74) | **done** against C-6.8 Fix 109 (was C-6.7 Fix 108; `Probe6`, `ProbeEv6`, `ProbeVec6`); see "C6-FT status" |
| M6-6 (C6-P) | built; see "C6-P status" below |
| M6-4 | open (K1 is gone; nothing planned) |
| M6-8 table (C6-FT) | **done**: `FAITH6.md`; see "C6-FT status" below |

## C6-K3 status (χ = nc) and U-17

* Encoded: FS-12.12 host runs (every attempted commit of every principal, failed ones leave the state
  and ρ̂ unchanged, admitted ones contribute `rz`), honest events with `W_K`, ρ̂, `n^H` over the
  events realising induced steps, `w = w_{ρ̂}`, FS-12.9's exclusion of honest events with no induced
  step, non-honest commits uncharged (`NcRun6.lean`).
* Negative half: proved (`slowfail_grade_false_nc6`), by the coop-to-nc transfer of negative claims
  (Δ-K3's [IA] reasoning): the coop run is itself an nc host run, and every coop record is an nc
  record (`coop_rec_mem_nc`).
* Positive half (`kmap_grade_nc6`): **proved** (`NcQS6` … `NcKMapGrade6`), statement unchanged from
  Δ-K3. The three pieces listed below as missing are now `kinv6`/`typed_reachable_L6`,
  `evCharges6_cong`/`coopStep6_cong`, and `nc_sim`. The original note follows. The informal argument for it:
  foreign commits cannot write `Map` except through `τ(put)`/`τ(remove)` (frozen; `G.frozen_steps`),
  cannot add a guard whose scope meets `Map` (`G.frozen_noninterference`), and every admitted foreign
  `put`/`remove` is an `rz` step of ρ̂ that R also executes. So at each honest event the host's `Map`
  rows (as a list) equal those of the coop run of ρ̂, and every charge of a `K_map` event reads only
  those rows, K's fixed facts, and (step 9) `T_KV` over `conS`, which is local to `Map`
  (`cost_locality6`, `locality6`). What is missing in Lean: (1) the `K_map` run invariant over
  **Core6** steps from `σK6` (the C-5 one, `KM.kinv5`, is over C-5 steps; foreign Core6 batches can
  install L₆ codes, so states leave `mor56`'s image; the port needs `G.typed_reachable` for L₆, i.e.
  query soundness of `evalQ6` against `outSorts6`); (2) a charge congruence: `workH6`, `wbitsH6`,
  `spaceH6`, `obsH6` and the honest label are equal at two states with the same `Map` rows and K's
  facts (list-level reasoning through `applyΔ`, `dmOf`/`dpOf`, `trig`, `conS`); (3) the alignment of
  the honest records with the coop records of ρ̂ (the converse of `coop_rec_mem_nc`).

Single-module builds used for imports (under the lock): `C6.Mor` (369 MB), `C6.WF6`, `C6.Cost6`, `C6.Core6` (333 MB),
`C6.GenericSet6` (337 MB), `C6.Anti6` (257 MB), `C6.Cost6Gen` (332 MB); `C5.Cost5Gen` was already built.
M6-5: `C6.Coop6` (367 MB), `C6.Coop6KMap` (287 MB), `C6.NcRun6` (281 MB); `C5.Coop5KMap` was already built.
C6-K3 (+): `C6.NcQS6` (352 MB), `C6.NcKMap6` (357 MB), `C6.NcInv6` (282 MB), `C6.NcWork6` (123 MB), `C6.NcCong6` (282 MB),
`C6.NcStep6` (284 MB), `C6.NcKMapGrade6` (368 MB).

## C6-P status (M6-6, persistence; target C-6.5 §0.7)

* (i) Recovery lemmas: FA-EX per-file devices (`PFs6`); FA-1′ (a)–(d) as model rules, (e) as the
  parameter `RPH6` (`procSync_reduces6` needs it; `rph_needed6` shows it is needed); SC-8 as the
  reductions `errFault_reduces6`/`procSync_reduces6`; SC-9's flush in `procSync_reduces6`; SC-DR
  `converge6`; SC-RM `wlog_eq_wlogH` and `logical` in `TraceC6` (programs and observers read the same
  image). FA-NS in `PNs6`.
* (ii) D1 (`trace_inv6`), D3′/D4′ (`durable_survives6`), D2′ for durable-class components
  (`release_durable6` + `durable_survives6`), on `TraceC6` with the logical image, Fix 93 (`commitP`
  requires `iss = buf = []`), implementation-owned `err`/crash outcomes (`recover`). Fix 102 is
  modelled by omission: maintenance writes touch only data `M.recover` does not read (the D8′ record,
  `PD8_6`), so they do not appear in `TraceC6`'s image. **Not formalised:** D2′ for delayed-class
  components via SC-10 (grace deadlines; see spec finding SF-1). **C-6.6 update:** done under Fix 106 in the timed refinement `PTime6`/`PTime6Inv` (`release_delayed6`); SF-1 is `closed_binding_fails6`.
* (iii) D8′: `persist_no_reABA_res6` at the Ident-set level (allocator model, not linked to `tsys5`'s
  `Alloc`); necessity `reABA_without_res6`.
* (iv) MC-T26(a): `persist_safe6`, `trace_reachable6`.
* (v) `persist_cow_instance6`, `persist_redo_instance6` (C-4.12 `SysReach` instances); lifted to
  `DMech` in `PInstD6` (F-87: `cowD6_correct`, `redoD6_correct`, `trace_reachable_cow6/redo6`).
* (vi) `redoGroup6_correct` (+ `redoGroup6_contract`).

Spec findings: **SF-1** (SC-10 + FA-8 with a closed deadline does not give D2′ at the boundary
`t_r + γ = t_c`); **SF-2** (SC-1m (a)/(c) silent on crashes in the middle of a commit's writes;
`PrefixAtomic6` states them).

M6-6 single-module builds (under the lock): `C6.PFs6` (237 MB), `C6.PSC1m6` (235 MB), `C6.PTr6` (235 MB),
`C6.PTr6Inv` (308 MB), `C6.PRed6` (228 MB), `C6.PNs6` (247 MB), `C6.PTrD6` (235 MB), `C6.PD8_6` (233 MB),
`C6.PRedo6` (327 MB), `C6.PInst6` (206 MB).

C-6.6 phase single-module builds (under the lock): `C6.PTime6` (234 MB), `C6.PTime6Inv` (235 MB), `C6.PInstD6` (226 MB),
`C6.NcTau6` (283 MB). F-79 (D8′ linked to `tsys5`'s `Alloc`) is not done: it needs an implementation allocator inside `TraceC6`.

## C6-FT status (faithfulness table; target C-6.6 §0.7)

* Table: `C6/FAITH6.md`, 36 rows in C-4.12's checkable format (Status column from `check_table.py`'s
  closed vocabulary; a separate Fidelity column with C-5.6's EXACT / DEV / NOT-MODELLED, plus
  NotInScope (ledger)). Status: 28 MATCH, 1 PARTIAL, 7 NOT-MODELLED. Fidelity: 20 EXACT, 8 DEV, 1
  inherited, 5 NOT-MODELLED, 2 NotInScope (ledger). Every Lean name is cited namespace-qualified.
* `div`/`mod` (C-6.6 Δ-A1, ledger): row F-72 is NOT-MODELLED / NotInScope (ledger). `Values6`, `Vec6`,
  `tcost6_div`, `tcost6_mod` are kept and still audited; no Lean was deleted or moved. L6 is a strict
  superset of F₆'s logic, recorded once as row F-L6 (DEV).
* F-85 (Fix 99): added to the model (`RunLen6.lean`). The committed checks (`gradeCoop6`'s `Z6` zip,
  `gradeNc6`'s `getD` zeros, C-5's `coopRecords5`) are unchanged; the residue is stated in the row.
* `python scripts/check_table.py formal/lean/Quintessence/C6/FAITH6.md --strict`:
  - on the working tree with `RunLen6.lean` indexed (the checker unchanged; its `git ls-files` list
    extended by the untracked `.lean` files): "checked 28 claiming rows; 0 fail (0 vacuous); 0
    ambiguous and 0 older-model citations (warnings)", exit 0;
  - on the git-tracked tree before `RunLen6.lean` is committed: 5 rows fail (F-54, F-73, F-73.n,
    F-73.p, F-85), every failure a `RunLen6` name; it exits 0 once `RunLen6.lean` is tracked.
* Axioms audit: every theorem cited on a MATCH row (96) is printed by `Axioms.lean` within
  `[propext, Classical.choice, Quot.sound]`. `fate_iff` was the one cited theorem not printed; added.
* Open or stated, for freeze: F-88 (`PTime6` → `TraceC6` link, PARTIAL); DEV rows F-79 (D8′ not linked
  to `Alloc`), F-83.m (Fix 102 by omission), F-77 (FA-NS not composed with the store), F-78.4 (D2′
  delayed on the timed model), F-73/F-54 (μ = wc; Core6 host runs over L6); NOT-MODELLED F-81 (FA-6′/SC-INT), F-82 (FA-2T, C6-2T carried), F-84 (Fix 96: `wlive_R`
  is a reference input).

C6-FT single-module build (under the lock): `C6.RunLen6` (284 MB).

**F-74 update (`probe_𝔅`, after C6-G1′ `51f9fde`).** `Probe6`, `ProbeEv6`, `ProbeVec6` model C-6.7 Fix 108;
FAITH6 row F-74 is now MATCH / EXACT (Status 29 MATCH, 1 PARTIAL, 6 NOT-MODELLED; Fidelity 21 EXACT,
8 DEV, 1 inherited, 4 NOT-MODELLED, 2 NotInScope). `check_table.py --strict`: "checked 29 claiming rows;
0 fail" with the three new files indexed; on the tracked tree only row F-74 fails until they are
committed. Axioms: 185 lines, all within `[propext, Classical.choice, Quot.sound]`; every cited theorem
(108) printed. Spec observation: `probe_𝔅 ≤ E` holds without TC (`probe6_le_costE6`) but not in general
((TC)(i)'s crossing level). Builds (under the lock): `C6.Probe6` (373 MB), `C6.ProbeEv6` (337 MB),
`C6.ProbeVec6` (268 MB).

**F-74 against C-6.8 Fix 109.** Fix 109 replaces Fix 108. Row F-74 is re-checked clause by clause and
stays MATCH / EXACT (counts unchanged). The per-event sum now includes the step-9 grant members excluded
under ν = up-to-veto: `probeH6F109` := `probeH6` with `grantAll = true` (`grantAll_filter_all`: the filter
keeps every triggered member). (R4)'s written-out P_F + P_B is `tcProbe6` (`levNodes6`, `best6`,
`lvlWalk6`). Fix 57 and Fix 58 quantifiers: the measure is invariant (`probe_setext6`, `probeQ_setext6`,
`probeU6_generic`, `probe6_rel`). Event-level invariance of `probeH6F109` is not proved. Hash indexes:
charge 0, not references. Spec note: FS-12.9's "upper bound for any evaluator that realises E₅'s plan"
holds for (TC)(i) only for alternating or m-step one-sided evaluators (see the F-74 row). `check_table.py
--strict`: 29 claiming rows, 0 fail. Axioms: 190 lines, all within `[propext, Classical.choice,
Quot.sound]`. Under the lock: `ProbeEv6` check 335 MB, build `C6.ProbeEv6` 337 MB, `Axioms` 288 MB.
