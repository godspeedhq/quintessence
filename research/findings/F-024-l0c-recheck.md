# F-024: the rows F-023 left unchecked, re-established on the corrected machine (`L0C`)

Status: **Machine-checked** (Lean 4.36 core; no `sorry`, `admit`, `axiom` or `native_decide`), except where a row below says OPEN.
Inputs: F-023 (and its Lean under `C410/`), F-022 (`C49/MachineL.lean`), F-021 (`C48/TC.lean`: `evalC`, `L0C`), C-4.9 R9 §rule (4) list, and the Lean under `C43/`, `C44/`, `C45/`, `C47/`, `C49/`. The sealed repository was not read. No existing file was edited, `Quintessence.lean` and the existing `Audit*.lean` were not touched, and nothing was committed.

## Files (new only)

| File | Lines | Content |
|---|---|---|
| `formal/lean/Quintessence/C411/EvalC.lean` | 293 | `tcReachC_rel`, **`evalDC_inv`**, `evalC_inv`, `evalQC_inv`, **`evalC_congr`**, **`evalQC_congr`**, `evalC_generic`, `evalQC_generic`, `set_extensionalityC`, **`L0C_local`**, `evalDC_params`, **`evalC_params`** |
| `…/C411/InvState.lean` | 145 | **`inv_stateCG`**, **`inv_stateC`**, `inv_state_holdsC`, `holdsC`, `holds_idSC`, `inv_state_holdsC'`, `inv_state_tcFree`, `Cex.inv_stateC_nonvacuous`, `Cex.inv_state_forms_differ` |
| `…/C411/Dep.lean` | 575 | `C43/Dependence.lean` over `L0C` (script copy): `Dep.outcome_dependence` (MC-T6′), **`Dep.invoke_setext`**, `Dep.invoke_core`, … |
| `…/C411/Setext.lean` | 118 | `installFails_congrC`, `metaCommit_setextC`, **`meta_setextRC`**, `meta_setextRC_install_eq`, **`same_state_same_resultC`**, **`same_state_same_result_metaC`** |
| `…/C411/Persist.lean` | 414 | `tsysC`, `step_iff_txC`, `committed_iff_reachableC`, MC-T26 (a)–(h′) (`persist_*C`, `serial_D2C`, `serial_D2_eqC`, `trace_sysReachC`), `tsysC_respects`, `Cex.tsysC_ne_tsys5`, `Cex.tsysC_run_sS` |
| `…/C411/Targets.lean` | 183 | `foreign_verdict_dependenceC`, `exposure_boundCG`, **`exposure_boundC`**, `atom_illsorted_false_reachableC`/`…DC`, `Cex.q1_blocked_repairedC`, `Cex.z4_blockedC` |
| `…/C411/Alloc.lean` | 373 | **`AdmAllocC`**, `Alloc0C`, `admAllocC_A0C`, `AccRLA`, `accRLA_admAlloc`, **`AccRCC`**, `instantiateL_mcOnly`, `mixA`, `admAlloc_mixA`, **`acc_kv_kmapCC`**, **`acc_tbCC`**, **`acc_grCC`**, **`acc_trCC`** |
| `…/C411/AllocHist.lean` | 823 | `HAdmC`, `runCHC`, `runScriptHC`, `KReachHRC`, `AccHRC`, **`accH_accC`**, **`acc_alloc_historyC`**, `accHRC_iff_accRCC`, `acc_*_histC` (four), non-vacuity |
| `…/C411/CostDefs.lean` | 402 | **`coopStepC`** (calls `invoke L0C`), `coopStatesC`, `inducedC`, `coopRecordsC`, `gradeCoopC`, `gradeCoopC_sound`, `CAgree`/`NUInv`/`KAgree`, **`gradeCoopC_eq`** |
| `…/C411/CostKMap.lean` | 175 | **`kmap_grade_coop_allC`**, `slowfail_work_violationC`, **`slowfail_grade_falseC`**, `slowfail_large_NC`, `scriptSF_runC`, non-vacuity |
| `…/C411/EquivC.lean` | 342 | `C43/EquivInvoke.lean` over `L0C`: `evalC_ren`, `evalQC_ren`, **`invoke_renC`** |
| `…/C411/ThGRenC.lean` | 206 | `metaCommit_renC`, `metaCommitRL_ok_renC`, `runCL_conjC`, `kreachRL_conjC`, `instantiateL_conjC` |
| `…/C411/ThGOpC.lean` | 243 | `AccKC`, `accRC_iff`, `thG_op_okG`, **`thG_op_okC`** (with `hnad`), `AdmC`, `admC_conj`, **`thG_op_okCC`**, `thG_op_kv_nonvacuousC` |
| `formal/lean/AuditC411.lean` | — | `#print axioms` for all 273 theorems |

Imports to add to `Quintessence.lean`:
```
import Quintessence.C411.EvalC
import Quintessence.C411.InvState
import Quintessence.C411.Dep
import Quintessence.C411.Setext
import Quintessence.C411.Persist
import Quintessence.C411.Targets
import Quintessence.C411.Alloc
import Quintessence.C411.AllocHist
import Quintessence.C411.CostDefs
import Quintessence.C411.CostKMap
import Quintessence.C411.EquivC
import Quintessence.C411.ThGRenC
import Quintessence.C411.ThGOpC
```
Namespaces:
- `Quintessence.C411`: EvalC, InvState, Setext, Targets, `AdmAllocC`/`AccRCC`. Counterexamples and non-vacuity are in `.Cex`.
- `Quintessence.C411.Dep`: Dep, EquivC.
- `.Persist`: Persist, with its own `.Cex`.
- `.Hist`: AllocHist.
- `.Cost`: CostDefs, CostKMap.
- `.ThGC`: ThGRenC, ThGOpC. The KV instance is in `.ThGKVC`.
- The four `acc_*CC` are declared in F-023's namespaces `Quintessence.C410.{Acc, Acc2, AccGR, AccTR}`. They are new names in a new file; no existing file was edited.

Axiom audit (`lake env lean AuditC411.lean`): 273 declarations. 268 use `[propext, Classical.choice, Quot.sound]`, 3 use `[propext, Quot.sound]` and 2 use none. There is no `sorryAx` and no error. Build: `lake build Quintessence.C411.<Mod>` succeeds for all 13 modules together (259 jobs).

## Summary

| # | Question | Result |
|---|---|---|
| 1 | Inv-STATE with `evalC` for every guard | **PROVED** (`inv_stateC`). F-023's OPEN row is closed. The `eval` form stays false (`C410.Cex.inv_state_fails_C`). |
| 2 | MC-T26 (a)–(h) on the corrected machine | **PROVED** on `tsysC` (`T44` over `L0C`) |
| 3 | `accH_acc`, `acc_alloc_history`, `L0C` allocator class, history forms | **PROVED**, with `AdmAllocC` (reads `invoke L0C`) |
| 4 | `kmap_grade_coop_all`, slowfail on an `L0C` `coopStep` | **PROVED** |
| 5 | exposure bound, MC-T8′(b), (e), MC-T21(b), MC-T25(b), MC-T2b(b′, c), MC-T6′, MC-T10b′(i) | **PROVED**. MC-T10b′(i) is proved for the `L0C` allocator class. For F-023's `AccRC`, which uses the `L0` class `AdmAlloc`, it is proved only with an extra hypothesis, and the unconditional form is OPEN (§5). |

No statement turned out false, so this finding has no new counterexample. The only false statement in scope is F-023's `eval` form of Inv-STATE, and its repair is the `evalC` reading proved here.

## Per-theorem table

| Original (Model-C4.5 / `L0`) | On the corrected machine | Status |
|---|---|---|
| `eval_congr`, `evalQ_congr` (MC-T4(a–d)) | `evalC_congr`, `evalQC_congr`, `set_extensionalityC`, `L0C_local` | PROVED |
| `eval_generic`, `evalQ_generic` (MC-T10a′) | `evalC_generic`, `evalQC_generic` | PROVED |
| `eval_params` | `evalC_params` | PROVED |
| `inv_state`, `inv_state_holds` (MC-T5(b), MC-T21(c)) | `inv_stateC`, `inv_state_holdsC` (read with `evalC`/`L0C.eval`); generic `inv_stateCG` | PROVED. The `eval` form is FALSE (`C410.Cex.inv_state_fails_C`) |
| `inv_state_holds'` (`holds` form) | `inv_state_holdsC'` (`holdsC` := `evalC` on `postS`) | PROVED |
| — | `inv_state_tcFree` (TC-free constraints: the `eval` form holds) | PROVED |
| `exposure_bound` (MC-T8′(g)(ii)) | `exposure_boundC`, `exposure_boundCG` | PROVED |
| `foreign_verdict_dependence_L0` (MC-T8′(b)) | `foreign_verdict_dependenceC` | PROVED |
| `atom_illsorted_false_reachable` (MC-T25(b)) | `atom_illsorted_false_reachableC` (`evalD`), `…DC` (`evalDC`) | PROVED |
| `same_state_same_result` (MC-T2b(c)) | `same_state_same_resultC`, via `Dep.invoke_setext` | PROVED |
| `same_state_same_result_meta`, `meta_setextR` (MC-T2b(b′, c)) | `same_state_same_result_metaC`, `meta_setextRC`, `meta_setextRC_install_eq` | PROVED |
| `outcome_dependence` (MC-T6′) | `Dep.outcome_dependence` | PROVED |
| `persist_safe` (MC-T26(a)) | `Persist.persist_safeC` | PROVED |
| `persist_ack_durable` (b) | `Persist.persist_ack_durableC` | PROVED |
| `persist_no_reABA`, `persist_minted_fresh`, `persist_no_resurrection` (c) | `persist_no_reABAC`, `persist_minted_freshC`, `persist_no_resurrectionC` | PROVED |
| `persist_reachable_iff`, `persist_backend_independent` (d) | `persist_reachable_iffC`, `persist_backend_independentC` | PROVED |
| (e) mechanisms `cowSt`/`redoSt`, `correct_comap` | machine-free, so they hold verbatim; instances `persist_cow_instanceC`, `persist_redo_instanceC` | PROVED |
| `persist_crash_event` (f) | `persist_crash_eventC` | PROVED |
| `persist_safe_eq`, `persist_no_reABA_eq`, `persist_crash_event_eq` (g)(ii) | `…_eqC`, via `tsysC_respects` | PROVED |
| `serial_D2`, `trace_sysReach` (h, projection) | `serial_D2C`, `trace_sysReachC` | PROVED |
| `serial_D2_eq` (h′) | `serial_D2_eqC` | PROVED |
| `q1_blocked_repaired` (MC-T8′(e)) | `Cex.q1_blocked_repairedC` | PROVED |
| `z4_blocked` (MC-T21(b)) | `Cex.z4_blockedC` (from a corrected-machine-reachable `z4sC`) | PROVED |
| `AdmAlloc` (reads `invoke L0`) | `AdmAllocC` (reads `invoke L0C`); witness `admAllocC_A0C` | DEFINED, non-vacuous |
| `acc_kv_kmapC`, `acc_tbC`, `acc_grC`, `acc_trC` over `AdmAllocC` | `Acc.acc_kv_kmapCC`, `Acc2.acc_tbCC`, `AccGR.acc_grCC`, `AccTR.acc_trCC` : `AccRCC …` | PROVED |
| `accH_acc` (E-Alloc converse) | `Hist.accH_accC : AccHRC → AccRCC` | PROVED |
| `acc_alloc_history` (E-Alloc) | `Hist.acc_alloc_historyC : AccRCC → AccHRC`; `accHRC_iff_accRCC` | PROVED |
| `acc_kv_kmap_hist5'`, `acc_tb_hist5`, `acc_gr_hist5`, `acc_tr_hist5` | `Hist.acc_kv_kmap_histC`, `acc_tb_histC`, `acc_gr_histC`, `acc_tr_histC` | PROVED |
| `coopStep` (MC-T22 cost model) | `Cost.coopStepC`; `gradeCoopC_eq` (equals `gradeCoop` under `KAgree`) | DEFINED + PROVED |
| `kmap_grade_coop_all` (MC-T22(a-coop)) | `Cost.kmap_grade_coop_allC` | PROVED |
| `slowfail_*` (MC-T22(c)) | `Cost.slowfail_work_violationC`, `slowfail_grade_falseC`, `slowfail_large_NC` | PROVED |
| `thG_op_ok5` (MC-T10b′(i)), `L0C` allocator class | `ThGC.thG_op_okCC` (`AccKC AdmC`, `AdmC` = `AdmAllocC`) | PROVED |
| `thG_op_ok5` over F-023's `AccRC` (class `AdmAlloc`) | `ThGC.thG_op_okC`, with extra hypothesis `hnad` (the run's invocation is not `inadmissible` under `invoke L0C`) | PROVED with `hnad`; without it **OPEN** |

## 1. Inv-STATE

`evalDC_inv` is C43's `evalD_inv` induction run again for `evalDC`. The only new case is TC. `tcReachC` first tests whether the start tuple is a candidate, and under an injective π the renamed start is a candidate exactly when the original is (`tcReachC_rel`). From this, `evalC_congr` (locality and set-extensionality) and `evalC_params` (independence from principal and `invoked`) follow. `inv_stateCG` is then C44's `inv_stateG` with these lemmas substituted. The other lemmas it uses (`fuel_respected`, `meta_new_guards`, `meta_user`, `invoke_nonuser`) were already logic-generic.

Non-vacuity: at F-023's state `sS` a `self` state constraint is installed. There the `evalC` form holds and the `eval` form is false (`Cex.inv_stateC_nonvacuous`, `Cex.inv_state_forms_differ`).

**Suggested row:** B-T5b / MC-T21(c) on the corrected text: **YES**, read with `evalC` (`inv_stateC`, `inv_state_holdsC'`). The `eval` reading is false (`C410.Cex.inv_state_fails_C`), and it coincides with the `evalC` reading on TC-free constraints (`inv_state_tcFree`).

## 2. MC-T26

`tsysC` is `tsys5` with the result computed by `invoke L0C` and `metaCommitRL L0C`, and with `Valid := C410.Reachable`. `step_iff_txC` shows that one `tsysC` transition is exactly one corrected-machine step. The generic F-010, C45 and C47 theorems then give (a)–(h′).

For (g), the transition system has to respect set equality of states (`tsysC_respects`). That needs MC-T2b(b′) for `L0C`, obtained by copying `C43/Dependence.lean` into `Dep.lean` and porting the meta-commit half in `Setext.lean`.

Non-vacuity:
- `Cex.tsysC_ne_tsys5`: one transaction (installing `gTC` at `sV`) is admissible in `tsys5` and not in `tsysC`, so the two transition systems differ.
- `Cex.tsysC_run_sS`: a copy-on-write run under FM-R reaches `sS`, a state where the two machines' Inv-STATE readings differ.

## 3. Allocator class and E-Alloc

`AdmAllocC` replaces the invocation clause `invoke L0 … ≠ inadmissible` with `invoke L0C … ≠ inadmissible`; the meta-commit clause is unchanged. `AccRCC` is C49's `AccRL L0C (metaCommitRL L0C)` quantified over `AdmAllocC`. F-023's `AccRC` still quantifies over `AdmAlloc`.

The four accommodations carry over to `AccRCC`:
- `K_map`, `K_tb` and `K_gr` have scripts made only of meta-commits. Allocators that agree on `.mc` give the same instantiation (`instantiateL_mcOnly`), so the C410 instantiation lemmas apply through the mixed allocator `⟨A.mc, Alloc0.inv⟩`.
- For `K_tr`, the one invocation in its script happens at `σ0tr`, where `invoke L0C = invoke L0`.

`acc_alloc_historyC` is C45's realisation argument re-run over `L0C`. `accH_accC` is C47's `toH` route. Non-vacuity: `hadmC_toH_A0C` (an admissible history allocator exists) and `acc_kv_kmap_histC_nonvacuous` (`K_map`'s script runs under it).

## 4. Cost

`coopStepC` calls `invoke L0C`. A coop run invokes only the template's own codes, so every state along it keeps the template's non-user facts (`coopStep_NU`). For `K_map` and `K_slowfail` all of those facts (codes, `T_KV`, `qGetM`/`qKeysM`) agree between `L0C` and `L0` (`kmapTA_agree`, `ksft_agree`). Therefore `gradeCoopC = gradeCoop` on every S-run, and the original proofs carry over.

`kmap_grade_coop_allC` replaces `instantiate mrun5` with `instantiateL L0C (metaCommitRL L0C)`. Non-vacuity: `kmapTA_other_nonvacuousC` (the grade is `true` at `cMap` and `false` at `c = 0`), `slowfail_instanceC` and `slowfail_instance_kmapC`.

## 5. MC-T10b′(i): the one OPEN item

The equivariance chain is ported:
- `invoke_renC` (C43's `EquivInvoke` over `L0C`, using `evalC_generic`);
- `metaCommit_renC`;
- `kreachRL_conjC`, `instantiateL_conjC`.

With these, `thG_op_okCC` is proved for the allocator class `AdmC` (= `AdmAllocC`), which is closed under conjugation (`admC_conj`).

For F-023's `AccRC`, whose class `AdmAlloc` reads `invoke L0`, C44's proof needs to exclude the result `inadmissible` under `invoke L0C`. `AdmAlloc` does not give that: the step-5 check `firstFail L0C` can differ from `firstFail L0` on TC guards. `thG_op_okC` therefore carries this as the hypothesis `hnad`. Whether `hnad` can be dropped under `AdmAlloc` is **OPEN**; no counterexample was constructed. Non-vacuity: `thG_op_kv_nonvacuousC` (`S_KV`, π = (7 5000), `put`, `Alloc0`) is proved through `thG_op_okC`, with `hnad` discharged by `invoke_put`.

**Recommendation:** read FS-0's allocator class on the corrected machine with `invoke L0C`, i.e. use `AdmAllocC`/`AccRCC`. Every row above is then unconditional, including MC-T10b′(i) (`thG_op_okCC`), and E-Alloc holds in both directions (`accHRC_iff_accRCC`).

## Suggested table rows

| Row | From | To | Names |
|---|---|---|---|
| B-T5b / MC-T21(c), corrected machine | `evalC` form OPEN (F-023) | YES (`evalC`) | `inv_stateC`, `inv_state_holdsC'` |
| MC-T26 (a)–(h′), corrected machine | not re-checked | YES | `Persist.*C` |
| MC-T2b(b′, c), MC-T6′, MC-T8′(b, e, g(ii)), MC-T21(b), MC-T25(b), corrected machine | not re-checked | YES | §Per-theorem table |
| E-Alloc (`accH_acc`, `acc_alloc_history`), corrected machine | not re-checked | YES, class `AdmAllocC` | `accH_accC`, `acc_alloc_historyC`, `acc_*CC`, `acc_*_histC` |
| MC-T22(a-coop), (c), corrected machine | not re-checked | YES | `kmap_grade_coop_allC`, `slowfail_*C` |
| MC-T10b′(i), corrected machine | not re-checked | YES for `AdmAllocC`; with `AdmAlloc` conditional on `hnad` (OPEN without it) | `thG_op_okCC`, `thG_op_okC` |
