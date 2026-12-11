# F-014: Model-C4.5 in Lean (C-4.5 edits, Part B re-established, MC-T26(f)/(g), MC-T28, E-Alloc)

**Subject.** Candidate C-4.5 (`foundations/candidates/C-4.5.md`), its §4 targets and its Part B table.
**Lean.** `formal/lean/Quintessence/C45/` (new files only): `Model.lean`, `Core.lean`, `Checks.lean`,
`Persist.lean`, `Responses.lean`, `Alloc.lean`; axiom audit `formal/lean/AuditC45.lean`.
**Toolchain.** Lean 4 core (no Mathlib), no `sorry`, `admit`, `axiom` or `native_decide`.
Each module builds with `lake build Quintessence.C45.<Mod>`. The audit runs with `lake env lean AuditC45.lean`.
**Not done.** No edits to `C44/`, `C43/`, `Persistence/`, `Quintessence.lean` or `Audit.lean`. Nothing is committed.

## 1. Summary

1. **Model-C4.5 is defined** (`C45/Model.lean`):
   - `install(I)` carries 0-based operation indices (`guardIdx`, `metaCommit5`, `metaCommitR5`).
   - Response projections: `respOf`, `respOfI`, `MResp`, `Resp`, with `idents` and `isFail`.
   - Resolved owner-mode exclusions: `opExcludedR`, `allowedCR`, `KReachR`, `AccR`.
   - Slot disjointness: `Tmpl.slotsDisjoint`, `batchSlotsDisjoint`.
   - Admission and post-states equal Model-C4.4's: `metaCommitR5_ok_iff`, `step_iff_c44`, `reachable_eq`.
2. **Every Part B YES/YES+/CHECK row is re-established on Model-C4.5** (`Core.lean`). The three RECHECK rows are re-proved, not transported (§3).
3. **MC-T26(f) is proved** (`persist_crash_event`, blocking) for every `Correct` backend and every `SysReach` configuration, idle crashes included. It excludes the R6 §3.5 trace (`Cex.r6_trace_excluded`). That trace's configuration exists for copy-on-write under FM-R (`Cex.r6_trace_run_exists`).
4. **Index-level D2 for serial implementations is proved** (`Trace`, `serial_D2`). This replaces the [IA] step from (f) to D2.
5. **MC-T26(g) is proved** (blocking): `CorrectE`, `CorrectEq`, `correct_correctEq`, `persist_safe_eq`, `persist_no_reABA_eq`, `persist_crash_event_eq`.
6. **MC-T28 status**:
   - (a) is proved for invocations and meta-commits.
   - (b) is proved for invocations, on states with `Gen ⊆ Alloc`.
   - (c) audit and checks are done.
   - The meta half of (b) is OPEN.
   - **The observer clause of (a) is false as stated** (Lean counterexample; minimal repair in §5).
7. **E-Alloc's core lemma `state_alloc_realises` is proved.** `acc_alloc_history` is OPEN. F-013's `acc_kv_kmap` is ported to Model-C4.5 (`acc_kv_kmap5`), and the history form carries over unchanged (`runCH5_eq`).
8. **FA-7 and the FS-16.4 fifth bullet (S4) are each shown necessary**, by Lean counterexamples valid for every `Correct` backend: `Cex.rollback_loses_ack` and `Cex.background_loses_ack`.

## 2. The model (C-4.5 edits → Lean)

| C-4.5 edit | Lean (namespace `Quintessence.C45`) |
|---|---|
| S1 `install(I)`, I = operation indices | `guardIdx`, `metaCommit5` (= `liftIdx ops (metaCommit …)`, `metaCommit5_eq`), `metaCommitR5`, `metaCommitR5_eq`, `metaCommitR5_install_iff`, `installIdx_ne_nil_iff` |
| admission unchanged | `metaCommitR5_ok_iff`, `metaCommitR5_unauthorized_iff`, `metaCommitR5_inadmissible_iff`, `match_ok_eq` |
| Step / Reachable | `Step`, `Steps`, `Reachable`; `step_iff_c44`, `steps_iff_c44`, `reachable_iff_c44`, `reachable_eq` |
| S2 response projection | `respOf` (`ok(M)` / `unauthorized(i)` / `install(I)`), `respOfI`; `respOf_ok` |
| S17 resolved owner-mode exclusions | `opExcludedR` (on `resolveR`'s output), `allowedCR`, `KReachR`, `A2R`, `A5R`, `AccR`; frozen mode: `accR_frozen_iff`; `accR_mrun5_iff` |
| S9/S18 `slots_disjoint` | `Tmpl.slotsDisjoint` (`P2.Tmpl.slotsDisjoint`), `batchSlotsDisjoint` |

## 3. Part B status on Model-C4.5 (C-4.5 closed vocabulary)

"carries" means the theorem is about `invoke`/logic objects that C-4.5 does not change. It holds of Model-C4.5 as stated.

| Row | Status | Lean (Model-C4.5) |
|---|---|---|
| B-T1a | YES | `C45.inv_meta` |
| B-T1b | YES | `C45.inv_type'`, `C45.inv_typedFact`, `C45.inv_type` |
| B-T2-id | YES | `C45.inv_id`, `C45.good_of_reach` |
| B-T2-ent | YES+ | `C45.inv_ent`, `C45.defined_of_present` |
| B-T2-uniq | YES | `C45.inv_uniq` |
| B-T2-fresh | YES | `C45.inv_fresh_meta` (on `metaCommitR5`, every state); `inv_fresh_invoke` carries |
| B-T2-noaba | YES | `C45.never_reminted`, `C45.minted_once_meta`; `minted_once_invoke` carries |
| B-T2-nores | YES | `C45.no_resurrection` |
| B-T2-chk | CHECK | `C45.Cex.inv_id_attack_blocked_R`, `nores_attack_blocked_R`, `nores_code_constant_blocked_R` |
| B-T2b-a-inv | YES | `mintRenaming` (carries) |
| B-T2b-a-meta | OPEN | needs `resolveR_slot_alpha` (unchanged) |
| B-T2b-b | YES | `invoke_setext` (carries) |
| B-T2b-bm | **YES+** (was RECHECK) | `C45.meta_setextR` via `liftIdxR_equiv`. Stronger: `meta_setextR_install_eq`, which gives **equal** index lists on set-equal states |
| B-T2b-c | **YES** (was RECHECK) | `C45.same_state_same_result`, `C45.same_state_same_result_meta` |
| B-T2c-inv | YES | `coreEquivariant` (carries) |
| B-T2c-meta, B-T2c-reach | OPEN | unchanged |
| B-T3-seal | YES+ | `C45.inv_seal` |
| B-T3-frz | YES | `C45.inv_frozen`, `C45.frozen_writer_set_fixed`, `C45.frozen_steps` |
| B-T3-nv | YES | `C45.Cex.frozen_sealed_reachable` |
| B-T3-perm | YES | `C45.perm_op`, `perm_grant_irrev`, `steps_perm_op`, `steps_perm_grant_irrev`, `step_rel_mono` |
| B-T3-r2 | CHECK | `C45.Cex.r2t1_blocked_repaired` |
| B-T4, B-T5a, B-T6, B-T10a, B-T14a/b/d/e, B-T21a | YES/YES+ as in C-4.5 | carry (invocation/logic level) |
| B-T5b | YES | `C45.inv_state`, `inv_state_holds`, `inv_state_holds'` |
| B-T5c | CHECK | `C45.Cex.inv_state_attack_blocked_R` |
| B-T6-chk | CHECK | `C45.Cex.ρ1_reachable_R`, `σA_reachable_R`, `σB_reachable_R` (the `dep_*` checks carry) |
| B-T6b | OPEN-SHOULD | — |
| B-T7 | **YES+** (was RECHECK) | `C45.sovereignty`: admitted, **response `respOf … = .okM []`**, exact post-state, same `Alloc` |
| B-T8a | YES | `C45.inv_consent`, `C45.no_orphaned_veto` |
| B-T8b | YES | `C45.foreign_verdict_dependence_L0` |
| B-T8e | CHECK | `C45.Cex.q1_blocked_repaired`, `Q0_reachable`, `Q1_reachable` |
| B-T8f | YES+ | `C45.frozen_noninterference` |
| B-T8f-cor | OPEN | — |
| B-T8g-i | YES | `C45.inv_gpg`, `C45.Cex.p11_second_guard_R` |
| B-T8g-ii | YES | `C45.exposure_bound`; instance state `C45.Cex.ρX2_reachable_R` |
| B-T8g-neg | CHECK | `C45.Cex.exposure_every_invocation_false_R` |
| B-T8g-iii | YES+ | `classify_capped*` (carries) |
| B-T9a/b/c | YES | `C45.removal_admitted`, `C45.removal_by_grantor`, `C45.no_store_wide_brick` |
| B-T10b, B-T10c, B-T15 | OPEN | — |
| B-T11 | NO | unchanged (C-4.5) |
| B-T14c | YES | `fuel_exhaustion`; `C45.Cex.fuel_exhaustion_instance_R` |
| B-T21b | CHECK | `C45.Cex.z4_blocked_R` |
| B-T21c | YES | `C45.inv_state_holds` |
| B-T25 | YES | `C45.atom_illsorted_false_reachable` (+ carried logic lemmas) |
| B-T26a | YES | `C45.Persist.persist_safe` |
| B-T26b | YES (value level) | `C45.Persist.persist_ack_durable` |
| B-T26c | YES | `C45.Persist.persist_no_reABA`, `persist_minted_fresh`, `persist_no_resurrection` |
| B-T26d | YES | `C45.Persist.persist_reachable_iff`, `persist_backend_independent` |
| B-T26e | YES | F-012 instances apply: `tsys5` has `C44.Persist.tsys`'s fields (`sysReach5_iff`); `C45.Persist.Cex.r6_trace_run_exists` |
| **B-T26f** | **YES** (was OPEN, blocking) | `C45.Persist.persist_crash_event` (+ generic `sys_crash_event`); index level: `serial_D2` |
| **B-T26g** | **YES** (was OPEN, blocking) | `CorrectE`, `CorrectEq`, `correct_correctEq`, `persist_safe_eq`, `persist_no_reABA_eq`, `persist_crash_event_eq` (+ `sys_safeE`, `crash_eventE`, `tsys5_respects`) |
| B-T26g-iii | OPEN-SHOULD | — |
| B-T27 | OPEN-SHOULD | — |
| **B-T28a** | **YES** for commits; **NO** for the observer clause as written (§5) | `C45.resp_idents_alloc` (invocations), `C45.resp_idents_alloc_meta`; core `invoke_label_generic`, `invoke_fail_label_bound` |
| **B-T28b** | **YES** (invocation half, states with `Gen ⊆ Alloc`); meta half OPEN | `C45.fail_label_choice_indep` (+ `relabel`, `permOf`, `invoke_zf_congr`) |
| **B-T28c** | **CHECK** | `C45.Cex.install_label_indices`, `C45.Cex.s1_no_remint`; audit `resp-no-alloc`: no field of `MResp`/`Resp` has type `St` or is an `alloc` list (`Model.lean` §S2) |
| B-PH | CHECK (vectors) / OPEN (`resolveR_slot_alpha`) | `C45.Cex.dep_step1_onebatch`, `C45.Cex.placeholder_ill_defined_code`; S17 vector `C45.Cex.opExcludedR_slot_literal` |
| **B-ALLOC** | OPEN (partial) | **YES:** `state_alloc_realises`, `invoke_zf_congr` (= `invoke_zf_irrelevant`). The `mint_pre_unique` argument is inside `state_alloc_realises`'s proof. HAllocator/AccH are from F-013. **OPEN:** `acc_alloc_history`, `accH_acc` |
| **B-T12** | **YES** | `C45.acc_kv_kmap5 : AccR mrun5 .frozen .strict .strict genesis SKV`. History form: `C45.acc_kv_kmap_hist5` (F-013 `AccH`, unchanged on Model-C4.5 by `runCH5_eq`), with `SKV.closedA` and `KMap.slotsDisjoint` (`Cex.kmap_slotsDisjoint`) |
| B-T13, B-T16, B-T17–19, B-T20, B-T22, B-T23, B-T24 | OPEN / OPEN-SHOULD as in C-4.5 | — |

## 4. The blocking items

### MC-T26(f) `persist_crash_event`
This is the general lift of `crash_event`: `sys_safe` gives a clean image recovering σ at every `SysReach` configuration.
- **(i) Crash during a commit.** The result is clean, the state is σ or `apply t σ`, and it is `apply t σ` if `ackAt ≤ k`. This covers early acknowledgement. The resumed configuration is `.crash`-reachable and its state is reachable.
- **(ii) Idle crash.** Derived from `Correct.idle` and `recovery_completes`. Recovery returns σ, and the configuration is `.idleCrash`-reachable.

### R6 §3.5 trace
`Cex.r6_trace_excluded` replays put(k,v₁), put(k,v₂), put(k,v₁), with v₁ = "v" and v₂ = "w". After the third put, the state returns to σ₁ **as a value** (`tV1_apply`).
- For every `Correct` backend, every crash during the third put at `k ≥ ackAt`, and every idle crash after it completes, resume at σ₁ and **not** at σ₂.
- The value-level (b) admits the bad trace: `Steps σv1 σv2` holds.

### Index-level D2 (`serial_D2`)
`Trace` is a serial system with a ghost committed sequence `hist` and a largest released index `a`. It has four kinds of event:
- commits, with an optional `release` of the `ok`;
- quiescent releases;
- crashes, with an optional released `ok`, allowed only when `ackAt ≤ k` (FS-16.4);
- idle crashes.

Every configuration recovers exactly the head of `hist` (D1). The head is committed, and `a ≤ |hist|-1`. So no resumption is at an index below a released one (D2, D3).

### MC-T26(g)
`CorrectE E` is the seven SC clauses with `recover = some s` read up to `E`.
- `correct_correctE` holds for any reflexive `E`.
- `sys_safeE` needs `Equivalence E` and `Respects T E`.
- `tsys5_respects` is proved from `invoke_setext` and the RECHECKed `meta_setextR`.
- `StEq` is set equality on `F` and on `Alloc`.

### MC-T28
- **(a)** Genericity argument (`invoke_label_generic`): every Ident of an invocation response lies in `Gen ∪ Alloc ∪ live(F) ∪ lits ∪ zs`, in every state.
  - `sealed` and `veto` lie in `live(F)` (`HOf_live`, `veto_live`).
  - `dead` excludes `zs` (`IOf_not_zs`).
  - In reachable states, after the `forged` check, this gives `⊆ Alloc_σ` for failures and `⊆ Alloc_σ′` for `ok`.
  - Meta-commit failure labels carry no Ident. `ok(M)` has `M ⊆ Alloc_σ′`.
- **(b)** Proof route for invocations:
  1. Two admissible choices are each relabelled onto one canonical fresh choice `g e = N + idxOf e`.
  2. The relabelling uses a product of disjoint transpositions (`permOf`, `permOf_map`, `permOf_perm`) that fixes `Alloc ∪ live ∪ lits`.
  3. `mintRenaming` and `invoke_zf_congr` then apply.
  4. A failure label is fixed by the permutation (`ren_fail_fix`, using `invoke_fail_label_bound`).
- **Hypothesis `Gen ⊆ Alloc`** (true in every reachable state). Without it, an admissible choice may mint a genesis Ident, which no `PermFixGen` can move. Whether (b) holds on such states is OPEN. This narrows C-4.5's "every state" wording; it does not weaken any reachable-state claim.

### E-Alloc `state_alloc_realises`
Statement: every finite `ChRun` from any σ₀, with arbitrary (history-dependent) admissible choices, is the `runA` of some `A` with `AdmAlloc A`.

The proof is by induction. At each step, `A` is overridden at the first state with that step's choice. A commit with no mint needs no override (`invoke_zf_congr`; an admissible empty-mint meta-commit list is `[]`). Otherwise the minted `z ∉ Alloc_σ` lies in every later `Alloc` (`step_alloc_mono`), so the override is never consulted again (`runA_congr`).

## 5. Counterexamples and repairs

1. **MC-T28(a), observer clause: false as written.**
   - Counterexample: `C45.Cex.observer_const_not_alloc`. At reachable `genesis`, with `args = []`, the query `qConst` answers `[[id 999]]`, and `999 ∉ Alloc`.
   - Minimal clause repair: add the premise `idents(Q) ⊆ Alloc_σ` (constants named by the query). The repaired clause is **OPEN** in Lean; the route is `evalQ_ren` with `exists_fresh`, as in `invoke_label_generic`.
   - FS-16.7(3) for commits does not depend on this clause: responses to commits are covered by `resp_idents_alloc`.
2. **FA-7 is needed** (`C45.Persist.Cex.rollback_loses_ack`). For every `Correct` backend: after `K_map` is committed and acknowledged, restoring the initial image `d₀` recovers `genesis`, and `¬ Steps σK genesis`. D2, MC-T26(b) and (f) all fail under rollback. `SysReach` has no rollback event.
3. **FS-16.4 fifth bullet (S4) is needed** (`C45.Persist.Cex.background_loses_ack`). For every `Correct` backend, one device program outside `M.prog`/`M.repair` loses an acknowledged state with no crash: a background re-publication of an older state, which `Correct.complete` permits. `sysReach_cases` audits that `SysReach` issues only `M.prog` of admitted commits, `[]` and `M.repair`.
4. **R6 S1 resolved** (`Cex.install_label_indices`, `Cex.s1_no_remint`). R6 §3.1's batch:
   - Model-C4.4 gives `install([8])`, the rolled-back guard Ident, which `q` then mints.
   - Model-C4.5 gives `install([1])` (C-4.5's `install({2})`). The response carries no Ident.
5. **S17 vector** (`Cex.opExcludedR_slot_literal`). The unresolved `opExcluded` misses a guard whose slot is bound to a `V_K` head; `opExcludedR` excludes it.
6. **S18 vector** (`Cex.slots_clash_detected`). A batch-slot key equal to a script slot is rejected.

## 6. Non-vacuity

- **(f) and the R6 trace.** `Cex.r6_trace_run_exists` gives a `SysReach` configuration at σ₂ for copy-on-write (`C44.Persist.cowSt`, FM-R). F-012's `cowSt_correct` makes the hypotheses of `r6_trace_excluded` satisfiable. Admission of each put is by kernel evaluation (`tV1_adm_K`, `tV2_adm`, `tV1_adm`). `σv1_ne_σv2`, `rows_v1` and `rows_v2` show that the two states differ in `Map`.
- **(g).** `correct_correctEq` turns every F-012 `Correct` instance (cow, redo) into a `CorrectEq` instance.
- **`serial_D2`.** `Trace.init` and the `commit` rule are instantiated by `exec_exists` under FA-3, as for `SysReach`.
- **MC-T28(a)/(b).** Every reachable state with an admitted minting invocation is an instance; for example `C43.Cex.mint_renaming_instance` on `σC`.
- **`state_alloc_realises`.** The empty run gives `Alloc0`. The F-013 `K_map` script is a one-step instance.
- **FA-7 and S4 counterexamples.** Their premises (`Exec` of `M.prog`) exist for cow under FM-R by `exec_exists`.

## 7. Axiom audit

`AuditC45.lean` prints axioms for all **201** theorems in `C45/`. Results:
- 167 depend on `[propext, Classical.choice, Quot.sound]`;
- 7 depend on `[propext, Quot.sound]`;
- 10 depend on `[propext]`;
- 17 depend on no axioms.

No `sorryAx` and no user axiom. A grep of `C45/` finds no `sorry`, `admit`, `axiom` declaration or `native_decide`; the only matches are in comments.

## 8. Remaining OPEN (Model-C4.5)

- MC-T28(b) meta half (needs `resolveR_slot_alpha`, B-T2b-a-meta).
- MC-T28(a) repaired observer clause.
- (b) on states without `Gen ⊆ Alloc`.
- `acc_alloc_history` / `accH_acc`.
- B-T2c-meta/reach, B-T8f-cor, B-T10b/c, B-T13–24 (except B-T12), B-T26g-iii, B-T27.
- C-4.5's [IA] step to the FS-0 allocator class, for positive rows other than B-T12 (B-T12 has a direct history-allocator proof).

## 9. Import lines for `Quintessence.lean`

```
import Quintessence.C45.Model
import Quintessence.C45.Core
import Quintessence.C45.Checks
import Quintessence.C45.Persist
import Quintessence.C45.Responses
import Quintessence.C45.Alloc
```
