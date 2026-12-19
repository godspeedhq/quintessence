# RECHECK6: Lean model of candidate C-6 (target: draft 3, `foundations/candidates/C-6.3.md`; M6-0 to M6-3 were built against draft 2)

Status: M6-0 to M6-3 and M6-7 done; M6-5 coop done, χ = nc encoded with its negative half (C6-K3 positive half open, see below). Draft 3 moved Δ-K9 (`wout_R`) to the ledger: not built (A6-w is C-5.6's). `probe6` deferred (R17-N8; draft 3 repairs the TC charge). This lists the C6 modules, the names proved, and what waits for later phases.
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
| `Axioms.lean` | M6-8 | `#print axioms` of the theorems above (108 lines) | 0 errors, 288 MB |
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
| `probe6` (F-74) | deferred (R17-N8; draft 3 repairs the TC charge) |
| M6-4, M6-6, M6-8 table | open |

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
