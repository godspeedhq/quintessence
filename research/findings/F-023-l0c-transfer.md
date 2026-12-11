# F-023: the four accommodation results on the corrected machine (`AccRC`); core-theorem audit for `L0C`

Status: **Machine-checked** (Lean 4.36 core; no `sorry`, `admit`, `axiom` or `native_decide`), except where a row below says OPEN.
Inputs: F-021 (`L0C`, template-level TC agreement), F-022 §2 (`AccRL`/`AccRC`, `Cex.l0c_admission_differs`, the 3-step route), C-4.8/C-4.9 (the text's TC is authoritative), and the Lean under `C44/Accommodation*`, `C45/`, `C48/`, `C49/MachineL.lean`. The sealed repository was not read. No existing file was edited, and nothing was committed.

## Files (new only)

| File | Lines | Content |
|---|---|---|
| `formal/lean/Quintessence/C410/Congr.lean` | 269 | `SameShape`, `sameShape_L0C`, `scope_L0C`, `applyOp_shape`/`admissible_shape`/`vetoB_shape`/`budgetHit_shape`/`trig_shape`, `applyOps_L0C`, **`metaCommit_congr`**, `metaCommit_ok_shape`, `deltaFacts_head`, `dmdp_head`, `vetoV_congr`, `vetoV_congrD`, **`invoke_congr`** |
| `formal/lean/Quintessence/C410/Machine.lean` | 290 | The corrected machine under Model-C4.4's names: `Step`/`Steps`/`Reachable`/`metaCommitR` := F-022's `StepL L0C`/…/`metaCommitRL L0C`; `inv_uniq`, `inv_type'`, `inv_id`, `inv_ent`, `inv_frozen`, `frozen_steps`, `frozen_noninterference`, `steps_perm_op`, `inv_consent`, … (all from C44's `…G` lemmas); `AdmC`, `admC_of_runC`, `steps_of_kreach`, `meta_rows`, `wellShaped_of_okG`, `invoke_congr_ok`, `metaCommit_congr_ops`, `metaCommitRL_congr`, `runScriptL_mc1`, **`a4L_of_a4`** |
| `formal/lean/Quintessence/C410/KMap.lean` | 464 | `S_KV`: `invC_put`, `invC_remove`, L0C `invoke_*`; C44's `kinv`, `inv_effect`, `func_inv`, `a1/a2/a3/a4/t1_core` re-run; `instantiateL_KMap_eq`, `kmap_r0`; **`acc_kv_kmapC`** |
| `formal/lean/Quintessence/C410/TB.lean` | 810 | `S_TB`: `inv_state_agree`, `inv_state_holdsA`, `invC_I/U/D`, L0C `invoke_*`; `tinv`, `tb_effect`, `rid`, `a1–a5/t1_core` re-run; **`acc_tbC`** |
| `formal/lean/Quintessence/C410/GR.lean` | 901 | `S_GR`: `inv_stateC` (TC-free constraints), `invC_gr`, L0C `invoke_*`; `ginv`, `gr_effect`, `a1–a5/t1_core` re-run; **`acc_grC`** |
| `formal/lean/Quintessence/C410/TR.lean` | 1149 | `S_TR`: `inv_state_agree`, `vetoV_sound`, `invC_tr` (incl. `gCyc`, TC, `Asig` proviso), L0C `invoke_*`; `trinv`, `tr_effect`, `a1–a5/t1_core` re-run; `instantiateC_KTR` (script with an invocation); **`acc_trC`** |
| `formal/lean/Quintessence/C410/Core.lean` | 143 | §3: `metaCommitRL_congr_noGuard`, `sovereigntyC`, `removal_admittedC`, `removal_by_grantorC`, `no_orphaned_veto`, `inv_gpg`, `no_resurrection`; **`Cex.inv_state_fails_C`** |
| `formal/lean/AuditC410.lean` | — | `#print axioms` for all 216 theorems |

Imports to add to `Quintessence.lean`:
```
import Quintessence.C410.Congr
import Quintessence.C410.Machine
import Quintessence.C410.Core
import Quintessence.C410.KMap
import Quintessence.C410.TB
import Quintessence.C410.GR
import Quintessence.C410.TR
```
Namespaces: `Quintessence.C410` (Congr, Machine, Core; counterexample in `Quintessence.C410.Cex`), `Quintessence.C410.Acc` (KMap), `.Acc2` (TB), `.AccGR` (GR), `.AccTR` (TR).

Axiom audit (`lake env lean AuditC410.lean`): 216 declarations. 197 use `[propext, Classical.choice, Quot.sound]`, 3 use `[propext, Quot.sound]`, 14 use `[propext]` and 2 use none. There is no `sorryAx`. Build: `lake build Quintessence.C410.{Congr,Machine,Core,KMap,TB,GR,TR}` succeeds (205 jobs).

## Summary

| # | Question | Result |
|---|---|---|
| 1 | `acc_kv_kmap5` on the corrected machine | **PROVED**: `acc_kv_kmapC : AccRC .frozen .strict .strict genesis SKV` |
| 2 | `acc_tb5` on the corrected machine | **PROVED**: `acc_tbC : AccRC .frozen .transparent .strict genesis STB` |
| 3 | `acc_gr5` on the corrected machine | **PROVED**: `acc_grC : AccRC .frozen .strict .strict genesis SGR` |
| 4 | `acc_tr5` on the corrected machine | **PROVED**: `acc_trC : AccRC .frozen .strict .strict genesis STR` |
| 5 | Does the divergence affect a core theorem the table uses? | **Yes, one family**: Inv-STATE as stated (`inv_state`, `inv_state_holds`, `inv_state_holds'`, read with `eval`) is **false** on the corrected machine (`Cex.inv_state_fails_C`). Its TC-agreeing instance is proved and is all the four ports need. The other core rows hold verbatim or were not re-checked (§3) |

No accommodation result fails under `L0C`, so there is no counterexample or repair for §1–§4. All four hold at the same (τ, κ, ν, Γ) as the Model-C4.5 results, for every admissible allocator (with F-022's `AdmAlloc`; see §4, remark 1).

---

## 1. Route

F-022's route needed one correction. The K-reachable sets of the two machines are **not** equal, even from a template's σ₀. A foreign principal may register a relation and install a guard whose verdict differs, exactly as in `Cex.l0c_admission_differs`: K-runs admit any foreign commit. That instance starts at σ_g; the same pair applies from σ₀, but this was not mechanised separately. So "the L0 and L0C machines coincide on K-reachable runs" is false as a run-class statement. What does hold, and suffices:

1. **Logic-shape lemmas** (`Congr.lean`). `L0C` and `L0` differ only in `eval`/`evalQ`.
   - Every other component of the machine is shown equal by destructuring abstract logics (`SameShape`): `applyOps`, `admissible`, `trig`, `budgetHit`, `vetoB`, `scope`, `live`.
   - Comparing `L0C` with `L0` by `rfl` sends the elaborator into unfolding both evaluators. One attempt used about 8 GB; it was killed.
2. **Congruences.**
   - `metaCommit_congr`: only `installFails` reads `eval`, and only on the batch's **new** guards.
   - `invoke_congr`: `invoke L0C σ … = invoke L0 σ …` if three things agree:
     - the code's guards, on `Asig`-matching arguments (`AgreeF`);
     - the code's queries (`AgreeQ`);
     - the guards in σ whose scope meets `code.W` (`AgreeF0`).
   - Step 9 evaluates only guards triggered by Δ, and `heads(Δ) ⊆ W` (`deltaFacts_head`, `dmdp_head`). So other principals' guards over other relations are never read.
3. **The corrected machine under Model-C4.4's names** (`Machine.lean`).
   - `Step`, `Steps`, `Reachable` and `metaCommitR` are bound to F-022's `StepL L0C`, `StepsL L0C`, `ReachableL L0C` and `metaCommitRL L0C`.
   - Every core lemma the C44 accommodation proofs call is restated with C44's exact statement (`scope L0`, `live L0`) and derived from C44's logic-generic `…G` invariants.
   - In a namespace where these names resolve first, the C44 run invariants and A-condition proofs were **re-run over the corrected step relation**. That relation covers every commit by any principal with any choice, including foreign commits whose admission differs. The only changes were:
     - `invoke L0` became `invoke L0C`;
     - the template's own `invoke_*` computations became their `L0C` forms, obtained by `invoke_congr` on the template invariant (`KF`, `TF`, `GF`, the TR invariant);
     - Inv-STATE became its agreeing form (§3).

     Foreign steps enter only through the frame lemmas (frozen non-interference, `inv_seal`, `meta_user`), which are logic-generic.
4. **A4** transfers by `a4L_of_a4` with F-021's `TmplTCAgree`: every renamed observer query is TC-free.
5. **Instantiation.**
   - `K_map`, `K_tb` and `K_gr` each have a one-meta-commit script. It runs identically on both machines (`runScriptL_mc1`, `metaCommitRL_congr`) because the batch's installed guards agree (F-021).
   - `K_tr`'s script also invokes `init` at `σ0tr`. There `invoke_congr_ok` applies, since every guard in `FKtr` is safe.
6. **Unchanged.** A0, T2, `lamDisjoint` and `strict` are the C44 lemmas, because they read no machine. A5 for `S_KV` is vacuous, as in C44.

## 2. Results

| Model-C4.5 | Corrected machine (`AccRC := AccRL L0C (metaCommitRL L0C)`) | Template-specific agreement used |
|---|---|---|
| `acc_kv_kmap5` | `Acc.acc_kv_kmapC` | `put`/`remove` codes TC-free; only guard over `Map` is `T_KV` (`kmap_hT`) |
| `acc_tb5` | `Acc2.acc_tbC` | `insert`/`update`/`delete` TC-free; guards over `R`,`T` are `C1`,`C2`,`C_tot` (`tb_hT`); Inv-STATE for them via `inv_state_agree` |
| `acc_gr5` | `AccGR.acc_grC` | GR codes TC-free; guards `c1F`,`c2F` TC-free (`gr_hT`); Inv-STATE via `inv_stateC` |
| `acc_tr5` | `AccTR.acc_trC` | TR has TC: `gCyc` (start `$1`, `Ident` by `Asig`, discharged by `invoke`'s step 2) and `Inv_TR(8)`; all eight `grdTR` guards safe (`grd_agree`); `instantiateC_KTR` |

All four hold for every admissible allocator, at the Model-C4.5 parameters, with no hypothesis absent from the Model-C4.5 statements.

## 3. Core theorems on the corrected machine (question 5)

| C44/C45 theorem(s) | On the corrected machine | Lean |
|---|---|---|
| `inv_meta` (REL/OP parts), `inv_type`, `inv_uniq`, `inv_type'`, `inv_typedFact`, `inv_id`, `inv_ent`, `defined_of_present`, `never_reminted`, `inv_seal`, `inv_frozen`, `frozen_steps`, `frozen_noninterference`, `perm_op`, `steps_perm_op`, `steps_perm_grant_irrev`, `inv_consent` | **Verbatim** (same statement, `scope L0`/`live L0`) | `C410.*` in `Machine.lean`; F-022 `reachC_good`, `reachC_typed`, `reachC_frozen` |
| `no_orphaned_veto`, `inv_gpg`, `no_resurrection` | **Verbatim** | `Core.lean` |
| `sovereignty` (MC-T7), `removal_admitted`, `removal_by_grantor` (MC-T9′) | **Verbatim**: guard-free batches run identically (`metaCommitRL_congr_noGuard`) | `sovereigntyC`, `removal_admittedC`, `removal_by_grantorC` |
| `inv_fresh_meta`, `minted_once_meta` | **Verbatim** (`admissibleMR` reads no `eval`; GR/TR re-state `inv_fresh_meta`) | `AccGR.inv_fresh_meta`, `AccTR.inv_fresh_meta` |
| **`inv_state`, `inv_state_holds`, `inv_state_holds'`** (MC-T5(b), MC-T21(c)) | **FALSE as stated** (`eval`): `Cex.inv_state_fails_C` | See below |
| same, for guards whose verdict agrees | **PROVED** | `Acc2.inv_state_agree`, `AccTR.inv_state_agree`, `AccGR.inv_stateC` |
| same, read with `evalC` for every guard | **OPEN** | Needs `evalC` analogues of `eval_congr`/`eval_params` |
| `exposure_bound` (MC-T8′(g)(ii)), `foreign_verdict_dependence_L0`, `atom_illsorted_false_reachable`, `same_state_same_result(_meta)`, `meta_setextR` | **Not re-checked.** Each is proved for `L0` only (`ReachG L0`, `L0_local`, `eval_congr`, `invoke_setext`/`metaCommit_setext` over `eval`). None is used by the four ports | — |
| `persist_*` (C45/Persist) | **Not re-checked.** The generic theorems are parametric in the transition system, but `tsys5` is built on the `L0` `Step`. A `tsysC` is not built. None is used by the four ports | — |
| `accH_acc` (C47) | **Not re-checked.** It relates `AccHR` and `AccR` on the `L0` machine; the `L0C` history relation is not defined. The four `AccRC` results are proved directly and do not use it | — |

**The Inv-STATE counterexample** (`Cex.inv_state_fails_C`, kernel-checked by `rfl`):
- From F-022's `sV` (principal 1 has registered `V = 7`; reachable on both machines), principal 1 installs the `self` state constraint `κs := ¬[TC_{x,y} y = y](len("ab"), 5) ∧ ¬∃x. V′(x)`.
- The corrected machine admits it, because `evalC tcOut = false`. Model-C4.5 refuses it with `install([0])` (`κs_admission`).
- On the resulting `L0C`-reachable state, `κs.stateC = true`, `eval κs (idS F) (metaParams 1) = false` and `evalC κs … = true` (`κs_facts`).

So the invariant itself survives the correction, but only when read with the machine's own evaluator. The table rows that cite `inv_state`/`inv_state_holds` for the corrected text should cite them as "Model-C4.5 (`L0`)". For `L0C`, cite the agreeing instance, or leave the `evalC` form OPEN.

## 4. Remarks for the editor

1. **`AdmAlloc` reads `invoke L0`.** F-022's `AccRL` quantifies over C43's `AdmAlloc`, whose second clause reads `invoke L0 σ p o args w (A.inv …) ≠ inadmissible`. On the corrected machine, FS-0's allocator class would naturally be read with `invoke L0C`.
   - The four proofs use only the meta-commit clause, which is logic-free. `K_tr` also uses the invocation clause at `σ0tr`, where `invoke L0C = invoke L0` (`invoke_congr_ok`).
   - So the results should also hold for the `L0C`-relative class. This is **not mechanised**: `AccRL` fixes `AdmAlloc`.
2. **Spec sentences** (`Σ_S`, T2) are still evaluated with `eval`, as F-022 noted. All four templates' invariants agree (F-021), so nothing changes.
3. **History-allocator forms** (`acc_*_hist5`, `AccHR`) were not ported. The state-based forms above are FS-14's relation as F-022 instantiated it.

## Suggested table rows

| Row | From | To | Names |
|---|---|---|---|
| M8-1 / §4.3 item 22 (accommodation transfer) | OPEN (F-022) | PROVED on `AccRC` | `acc_kv_kmapC`, `acc_tbC`, `acc_grC`, `acc_trC`, `invoke_congr`, `metaCommit_congr` |
| B-T12 / B-T23 / B-T20 and the `S_TR` row (corrected machine) | — | YES (`AccRC`) | as above |
| B-T5b / MC-T21(c) (Inv-STATE) on the corrected text | implied by C45 | **Model-C4.5 only as stated**; corrected machine: agreeing guards (YES), `evalC` form OPEN | `Cex.inv_state_fails_C`, `inv_state_agree`, `inv_stateC` |
| B-T7 / B-T9 on the corrected machine | — | YES, verbatim | `sovereigntyC`, `removal_admittedC`, `removal_by_grantorC` |
