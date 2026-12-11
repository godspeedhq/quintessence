# F-026: closing C-4.11's L0-only rows on the L0E machine (L-87 to L-95)

Status: **Machine-checked.** Lean 4.36 core, with no `sorry`, `admit`, `axiom` or `native_decide`.
- `formal/lean/AuditC413.lean` runs `#print axioms` on all 230 public theorems under `Quintessence/C413/`.
- Every one depends on exactly `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).
- Build: `lake build Quintessence.C413.<Mod>` for each of the 11 modules below (325 jobs, all succeed); audit: `lake env lean AuditC413.lean`.

Inputs: C-4.11 (§4.0.1, §4.3.2, §5 L-87 to L-102, every row carrying a `-L0` token); the Lean under `C411/`, `C412/`.
The sealed repository was not read. No existing file was edited: `Quintessence.lean` and the existing `Audit*.lean` are untouched; all new Lean is under `formal/lean/Quintessence/C413/` plus `formal/lean/AuditC413.lean`. Nothing was committed.

## 1. Key results

1. **No statement is false on L0E.** Every L0C statement cited by an `-L0` row of C-4.11 that was attempted was re-proved, same shape, at `L0E = {L0C with cost := costC}` (corrected cost). No counterexample, no weakened statement. Where the L0C statement quantified over `AdmAllocC`, the L0E statement quantifies over `WC.AdmAllocE` (equal by `C412.WC.admAllocE_iff`).
2. **An L0E transition system now exists (L-91).** `PersistL.tsysL L` is the generic transition system over `invoke L` / `metaCommitRL L` for **every logic L** (`Valid := ReachableL L`), with every MC-T26 theorem proved generically. `tsysL L0C = C411.Persist.tsysC` by `rfl` (`tsysL_L0C`), so the L0C results are an instance. `PersistE.tsysE := tsysL L0E`.
3. **tsysE is not tsysC (non-vacuity of the port).** `PersistE.Cex.tsysE_ne_tsysC`: at F-025's state `o3` the honest `put(5)` is admissible in `tsysE` and not in `tsysC` (the uncorrected cost vetoes, R10 O-1); `tsysE_run_o4` is a cow/FM-R run that commits it. `tsysE_run_sS` runs to the Inv-STATE witness `sS`.
4. **E-Alloc holds on L0E (L-89).** `HistE.accHRE_iff_accRCW` (history-based FS-14 relation = state-based relation over FS-0's class read on L0E), with both directions `acc_alloc_historyE` and `accH_accE`, core lemma `realiseE`, and `accRCW_eq : AccRCW = C412.AccRCE`. History forms `acc_kv_kmap_histE`, `acc_tb_histE`, `acc_gr_histE`, `acc_tr_histE`.
5. **The cost-reading results hold with the corrected cost (L-90).** `DepE.outcome_dependenceE` (MC-T6′ with `L0E.cost`, `costUC 64`, `costQUC`), `foreign_verdict_dependenceE` (MC-T8′(b)), `exposure_boundE` / `exposure_boundEG` (MC-T8′(g)(ii)).
6. **Th-G is on L0E (L-94, partly).** `ThGE.thG_obsE`, `thG_obs_cleanE` (observer half, every allocator of FS-0's class on L0E, via `EquivE.invoke_renE` and `C411.Dep.evalQC_ren`), `thG_op_okEE` (MC-T10b′(i)); non-vacuity `thG_kv_nonvacuousE`, `thG_op_kv_nonvacuousE` (S_KV/K_map, `A₀ᶜ`, π = (7 5000)).
7. **MC-T11 under up-to-veto is on L0E (L-95).** `ThNVE.thnv_regFI_utv_ownerE` on `AccROE` (owner scripts, FS-0's class on L0E), every τ, κ, ν, Γ; σ₀ premise for K_map on L0E: `kmapE_noGrantedGuard`, `kmapE_noGrantedGuard_A0C`.

## 2. New modules

| Module | Content |
|---|---|
| `C413.PersistL` | generic `tsysL L` and all MC-T26 theorems for every L |
| `C413.PersistE` | `tsysE`, MC-T26 (a)–(h′) on L0E, B-FA7/B-S4 vectors, non-vacuity |
| `C413.DepE` | MC-T6′ on L0E; MC-T2b(b) set-extensionality of `invoke L0E` |
| `C413.EquivE` | MC-T2c invocation equivariance and reachability renaming on L0E; mint renaming |
| `C413.FrozenE` | MC-T8f corollary on L0E |
| `C413.InvStateE` | general Inv-STATE on L0E |
| `C413.HistE` | E-Alloc on L0E, history forms |
| `C413.TargetsE` | MC-T8′(b), (g)(ii) on L0E; L0E vectors of the CHECK-L0 rows |
| `C413.RespE` | MC-T28(a), (a-obs), (b) on L0E |
| `C413.ThGE` | Th-G observer half and operation half on L0E |
| `C413.ThNVE` | MC-T11(ii) up-to-veto on L0E |

## 3. Per-row table

Names are relative to `Quintessence` (as in C-4.11's table). "New token" is the token the row may carry once its Lean cell is replaced by the names given (rule: `YES-L0 → YES`, `CHECK-L0 → CHECK`, `MATCH-L0 → MATCH`, `ENC-DONE-L0 → ENC-DONE`).

### Part B

| Row | Lim. | L0E Lean names | New token |
|---|---|---|---|
| B-T2b-a-inv | L-87 | `C413.RespE.mintRenamingE`, `C413.EquivE.mintRenamingE`, `C413.EquivE.mintRenamingE_equiv`, `C413.Cex.mint_renaming_checkE` | YES |
| B-T2b-b | L-87 | `C413.DepE.invoke_setextE` | YES |
| B-T2b-c | L-87 | `C413.PersistE.same_state_same_resultE`, `C413.PersistE.same_state_same_result_metaE` | YES |
| B-T2c-inv | L-87 | `C413.EquivE.invoke_renE` (with `C411.Dep.evalC_ren`, `C411.Dep.evalQC_ren`, which are cost-free) | YES |
| B-T2c-reach | L-87 | `C413.EquivE.reachable_renE`, `step_renE`, `steps_renE`, `C413.EquivE.Cex.reachable_ren_instanceE` | YES |
| B-T5b | L-88 | `C413.inv_stateE`, `C413.inv_state_holdsE`, `C413.inv_state_holdsE'`, `C413.Cex.inv_stateE_nonvacuous` | YES |
| B-T5c | L-93 | `C413.Cex.inv_state_attack_blocked_RE` | CHECK |
| B-T6 | L-90 | `C413.DepE.outcome_dependenceE`, `C413.DepE.outcome_dependence0E` | YES |
| B-T6-chk | L-93 | `C413.Cex.ρ1_reachable_RE`, `C413.Cex.σA_reachable_RE`, `C413.Cex.σB_reachable_RE` | CHECK |
| B-T8b | L-90 | `C413.foreign_verdict_dependenceE` | YES |
| B-T8e | L-93 | `C413.Cex.q1_blocked_repairedE`, `C413.Cex.Q1_reachableE` | CHECK |
| B-T8f-cor | L-87 | `C413.FrozenE.frozen_guards_constantE`, `frozen_guards_constant_accE`, `frozen_guards_constant_accE₂`, `frozen_guards_constantE_nonvacuous` | YES |
| B-T8g-ii | L-90 | `C413.exposure_boundE`, `C413.exposure_boundEG` | YES |
| B-T8g-neg | L-93 | `C413.Cex.exposure_every_invocation_false_RE` | CHECK |
| B-T10b | L-94 | `C413.ThGE.thG_obsE`, `thG_obs_cleanE`, `thG_obsGE`, `kreachRL_conjE`, `instantiateL_conjE`, `thG_kv_nonvacuousE` | YES (state-based; FS-14 history form follows from `HistE.accHRE_iff_accRCW`) |
| B-T10b-op | L-94 | `C413.ThGE.thG_op_okEE`, `C413.ThGE.AdmE`, `C413.ThGE.thG_op_kv_nonvacuousE` | YES |
| B-T10c | L-94 | **not ported** | stays YES+-L0 |
| B-T11-utv | L-95 | `C412.Utv.utv_sigma0_no_granted_guardL`; `C413.ThNVE.thnv_regFI_utv_ownerE`, `C413.ThNVE.kmapE_noGrantedGuard` | YES |
| B-T21c | L-88 | `C413.inv_state_holdsE` | YES |
| B-T26a | L-91 | `C413.PersistE.persist_safeE` (on `tsysE`); generic `C413.PersistL.persist_safeL` | YES |
| B-T26b | L-91 | `C413.PersistE.persist_ack_durableE` | YES |
| B-T26c | L-91 | `C413.PersistE.persist_no_reABAE`, `persist_minted_freshE`, `persist_no_resurrectionE` | YES |
| B-T26d | L-91 | `C413.PersistE.persist_reachable_iffE`, `persist_backend_independentE` | YES |
| B-T26e | L-91 | machine-free names unchanged; `C413.PersistE.persist_cow_instanceE`, `persist_redo_instanceE`, `C413.PersistE.Cex.tsysE_run_sS`, `C413.PersistE.Cex.tsysE_run_o4` | YES |
| B-T26f | L-91 | `C413.PersistE.persist_crash_eventE` | YES |
| B-T26g | L-91 | machine-free names unchanged; `C413.PersistE.persist_safe_eqE`, `persist_no_reABA_eqE`, `persist_crash_event_eqE`, `tsysE_respects` | YES |
| B-T26h | L-91 | `C413.PersistE.serial_D2E'` | YES |
| B-T26h-eq | L-91 | generic `serial_D2E`; `C413.PersistE.serial_D2_eqE` | YES |
| B-T26-proj | L-91 | generic `trace_sysReach`, `traceE_sysReach`; `C413.PersistE.trace_sysReachE` | YES |
| B-FA7 | L-91 | `C413.PersistE.rollback_loses_ackE`, `C413.PersistE.rollback_loses_ackE_instance` | CHECK |
| B-S4 | L-91 | `C413.PersistE.background_loses_ackE` | CHECK |
| B-T28a | L-92 | `C413.RespE.resp_idents_allocE`, `C413.RespE.resp_idents_alloc_metaE` | YES |
| B-T28a-obs | L-92 | `C413.RespE.obs_idents_allocE`, `obs_idents_alloc_stE`, `evalQC_idents_closedE`; `C413.RespE.Cex.observer_repaired_instanceE` | YES |
| B-T28b | L-92 | `C413.RespE.fail_label_choice_indepE`, `relabelE`, `fail_label_choice_indep_metaE`; non-vacuity on a budget veto `C413.RespE.Cex.fail_inv_instanceE` | YES |
| B-ALLOC-core | L-89 | `C413.HistE.realiseE`, `C413.HistE.invoke_zf_congrE`; class `C412.WC.admAllocE_iff` | YES |
| B-ALLOC | L-89 | `C413.HistE.acc_alloc_historyE`, `C413.HistE.AccHRE`, `C413.HistE.hadmE_toH_A0` | YES |
| B-ALLOC-conv | L-89 | `C413.HistE.accH_accE`, `C413.HistE.accHRE_iff_accRCW`, `C413.HistE.acc_kv_kmap_histC_nonvacuous` | YES |
| B-M8-xfer | L-94 | not re-checked; superseded for the four accommodations (B-T12/20/23/24 on L0E); its MC-T10c part follows B-T10c | stays YES-L0 |
| B-T12/20/23/24 (history form) | L-89 | `C413.HistE.acc_kv_kmap_histE`, `acc_tb_histE`, `acc_gr_histE`, `acc_tr_histE` | history form signable (B-T24 still with S-TR, L-100) |

Also: C-0-ADM-INV's vector on L0E is `C413.Cex.choice_dependence_inadmissibleE`; F-025's fuel vector on L0E `C413.Cex.fuel_exhaustion_instance_RE`.

### Part A

| Row | Lim. | L0E evidence | New token |
|---|---|---|---|
| C-0-ALLOC-HIST | L-89 | `C413.HistE.acc_alloc_historyE`, `accH_accE`, `accHRE_iff_accRCW`; core `realiseE` | ENC-DONE |
| C-14-ACC | L-89 | `C413.HistE.accHRE_iff_accRCW` | ENC-DONE |
| C-2.8-TRANS | L-87 | set-function half: B-T2b-b on L0E (`C413.DepE.invoke_setextE`) | MATCH |
| C-16.1-SEQ | L-91 | `C413.PersistE.tsysE`, `committed_iff_stepsE`, `committed_iff_reachableE` | MATCH |
| C-16.1-DUR | L-91 | B-T26 rows on `tsysE` | ENC-DONE |
| C-16.2-EV | L-92 | B-T28a, -obs, -b on L0E | ENC-DONE |
| C-16.3-D2 | L-91 | `C413.PersistE.serial_D2E'` | ENC-DONE |
| C-16.3-D3 | L-91 | `C413.PersistE.persist_ack_durableE` (rule (f)) | ENC-DONE |
| C-16.3-D4 | L-91, L-92 | B-T26 + B-T28 on L0E | ENC-DONE |
| C-16.3-D5 | L-91 | spec on `tsysE` (`C413.PersistE.step_iff_txE`) | MATCH |
| C-16.4-SERIAL | L-91 | necessity vector on `tsysE` (`C413.PersistE.Cex.tsysE_run_sS`, `tsysE_ne_tsys5`) | ENC-DONE |
| C-16.4-TRACE | L-91 | `C413.PersistE.trace_sysReachE` | ENC-DONE |
| C-16.4-D2EQ | L-91 | `C413.PersistE.serial_D2_eqE` | ENC-DONE |
| C-16.5-FA7 | L-91 | `C413.PersistE.rollback_loses_ackE_instance` | ENC-DONE |

## 4. Limitations

**Can be removed** (every row they cover now has L0E evidence): **L-87, L-88, L-89, L-90, L-91, L-92, L-93, L-95.**

**L-94 can be narrowed, not removed:** B-T10b and B-T10b-op are on L0E. Still open:
- B-T10c (MC-T10c, `not_acc_cl` for S_cl on L0E): not ported. The C44 proof uses Model-C4.4's `good_step`/`kreach_good` invariants of the L0 machine; a port needs the L0E analogues (Inv-ID/Inv-ENT on `C412.E.Reachable`, which F-025 has) and is mechanical but long.
- B-M8-xfer: superseded for its accommodation part; its MC-T10c part follows B-T10c.

**L-99 is not touched:** `workH_zf_indep` is still not stated (a strengthening only).

L-96, L-97, L-98, L-100 to L-102 are out of scope (not Lean ports).

## 5. Caveats for R11

- `thG_obsE` / `thG_op_okEE` are stated on the per-template body `AccKE AdmE` (= C412's `AccRCE` body; `accRE_iff` is `Iff.rfl`), as C-4.10's L0C versions were on `AccKC`.
- `thnv_regFI_utv_ownerE` is on `AccROE` (owner scripts), as the L0C version was on `AccROC`.
- The persistence theorems are about `tsysE := tsysL L0E`, which uses `C412.E.Reachable` (FS¹¹'s machine) as `Valid`; that `tsysL L0C` is literally `C411.Persist.tsysC` (`rfl`) shows the construction is the one C-4.10 signed, instantiated at the other machine.
- The table edits above are proposed only; C-4.11 was not edited, and `check_table.py --strict` was not re-run against a modified table.
