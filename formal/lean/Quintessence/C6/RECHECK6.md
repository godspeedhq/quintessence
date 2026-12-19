# RECHECK6: Lean model of candidate C-6 (target: draft 2, `foundations/candidates/C-6.2.md`)

Status: M6-0 to M6-3 and M6-7 done. This lists the C6 modules, the names proved, and what waits for later phases.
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
| `Axioms.lean` | M6-8 | `#print axioms` of the theorems above (63 lines) | 0 errors, 271 MB |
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
| M6-4 to M6-6, M6-8 table | open |

Single-module builds used for imports (under the lock): `C6.Mor` (369 MB), `C6.WF6`, `C6.Cost6`, `C6.Core6` (333 MB),
`C6.GenericSet6` (337 MB), `C6.Anti6` (257 MB), `C6.Cost6Gen` (332 MB); `C5.Cost5Gen` was already built.
