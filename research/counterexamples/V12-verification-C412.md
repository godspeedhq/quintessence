# V-12: verification of C-4.12 against "C-4.11 + R11 E-1..E-9 + honest F-026 upgrades"

**Role:** independent, adversarial verifier. **Date:** 2026-12-11. **Tree:** HEAD `dab58b6` (C-4.12), F-026 at `6022327`, checker at `8a8cd53`. Working tree clean; all 11 `C413/*.lean` files and `AuditC413.lean` are git-tracked.
**Isolation:** `quintessence-sealed` was not read. Nothing was edited except this file. Nothing was committed.
**Read:** C-4.11 and C-4.12 (by full `-U0` diff, 91 hunks, plus §0.1, §4.0.1, §4.3, §5 of C-4.12), R11 §8–§9, F-026 (all), `scripts/check_table.py` (run only). In Lean I read the statements, and where noted the proofs, of: `C413/HistE` (definitions `HAdmE`, `AccHRKE`, `AccHRE`, `AccRKE`; `accH_accE`, `accRKE_accHRKE`, `acc_alloc_historyE`, `accHRE_iff_accRCW`, `acc_*_histE`, `acc_kv_kmap_histC_nonvacuous`), `DepE` (`invoke_setextE`, `outcome_dependence0E`, `outcome_dependenceE`), `EquivE` (`invoke_renE`, `mintRenamingE`, `mintRenamingE_equiv`, `reachable_renE`), `InvStateE` (all), `TargetsE` (all), `FrozenE` (all), `ThGE` (`AccKE`, `AdmE`, `thG_obsGE` with proof, `thG_obsE`, `thG_obs_cleanE`, `thG_op_okEE`, both non-vacuity lemmas), `ThNVE` (all), `PersistL` (`resultL`, `tsysL`, `tsysL_L0C`), `PersistE` (`tsysE`, the B-T2b-c lemmas, `persist_safeE`, `persist_ack_durableE`, `serial_D2E'`, `trace_sysReachE`, the FA-7/S4 vectors), `RespE` (`resp_idents_allocE`, `resp_idents_alloc_metaE`, `obs_idents_allocE`, `fail_label_choice_indepE`, `fail_label_choice_indep_metaE`, `fail_inv_instanceE`). For comparison I read: `C412/AccEM103.lean` (`A1C`, `T2C`, `AccRLE`, `a1C_of_a1`, `t2C_of_t2`, `acc_kv_kmapEE`), `C412/TmplThNV.lean` (`thnv_coreRL`, `thnv_regFI_HC`, `thnv_regFI_utv_ownerC`), `C412/CoreRen.lean` and `Resp.lean` (`mintRenamingC`), `C411/EquivC.lean` (`invoke_renC`), `C411/Persist.lean` (`persist_safeC`), `C412/CostSpec.lean` (`costEC_TC`), `C43/Costs.lean` (`tcU`).

---

## 1. Mechanical results [Script]

| Check | Result |
|---|---|
| `lake build Quintessence` (PowerShell, elan's lake) | **Build completed successfully (502 jobs)**, exit 0. Only deprecation warnings (`if_pos`/`if_neg`) |
| `lake env lean AuditC413.lean` | 230 `#print axioms` lines, 230 outputs. Every one is exactly `[propext, Classical.choice, Quot.sound]`. **No `sorryAx`**, no other axiom. `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern` in `C412/` or `C413/` |
| `python scripts/check_table.py foundations/candidates/C-4.12.md --strict` | "checked 271 claiming rows; 0 fail (0 vacuous); 0 ambiguous and 0 older-model citations (warnings)", **exit 0** |
| Same on C-4.11 (control) | 3 fail (C-4.3-EVAL, C-12.7-FREE, C-14-STRICT) and 3 warnings, exit 1. This matches C-4.12's "Before" paragraph exactly |
| Every `` `C412.…` `` / `` `C413.…` `` name anywhere in C-4.12, **Notes included** (326 distinct) | I `#check`ed each one in a scratch file outside the repo. 320 elaborate. The 6 failures are bare namespace mentions (`C412.M103`, `C413.EquivE`, `.HistE`, `.PersistL`, `.RespE`, `.ThGE`), not declarations. So Note-only names such as `C413.PersistE.Cex.tsysE_ne_tsysC`, `C413.PersistL.tsysL_L0C` and `C413.Cex.q1_blocked_repairedE` exist too |
| Token counts | Part B: YES 61, YES+ 9, CHECK 11, YES-L0 1, YES+-L0 1, CHECK-L0 0, OPEN 7, OPEN-SHOULD 7, which matches the file. Part A: ENC-DONE 21, ENC-DONE-L0 0, MATCH-L0 0. MATCH moved by +3 from C-4.11 under the same parser, which matches the stated 164 → 167. Raised rows: 16 in part A (3 MATCH, 13 ENC-DONE, counting C-2.1-STATE and C-14-STRICT) and 36 in part B (30 YES, 6 CHECK). The counts 204/270 and 81/97 hold |

## 2. Diff accounting (task 1)

I read all 91 hunks. Each one falls into one of the permitted classes:
- the R11 E-edits;
- F-026 token raises and re-citations;
- the three checker fixes and the B-T14d note;
- the status block, title, header and §1.000;
- removed or narrowed limitations, and annotations that point to them.

**FS core text.** The only hunks inside FS¹¹ are evidence sentences:
- FS-0's allocator bullet: an appended "Superseded" sentence;
- FS-8 Inv-STATE: evidence column only;
- FS-15 G1a and G1b: evidence column only.

No requirement, admission rule, transition, result, E₀ value or hypothesis column changed. FS-1 to FS-7, FS-9 to FS-11, FS-13, FS-14 and FS-16 have no hunks. The §2 heading gains "(in C-4.12 only evidence sentences change)", which is editorial.

**Hunks not listed in §1.000.** All are harmless, but §1.000 says "Every change from C-4.11", so they are recorded here:
- U-1. Note-only pointer annotations on rows that were **not** re-tokened: C-0-ADM-META (adds `C413.Cex.q1_blocked_repairedE` in the Note), C-1.1-ORD, C-4.5-HOLDS, C-16.4-SETEQ, C-16.4-MECH. No token or checked cell changed.
- U-2. **B-T10b's §4-target column** changed from "on Lean's state-based `AccR`" to "on the state-based relation". The change is necessary, because `AccR` is the L0 machine's relation, and it is accurate, because `thG_obsE` is on `C413.ThGE.AccKE`, the body of `C412.AccRCE`. But it edits a target column, it is not listed, and "the state-based relation" does not say which one. See edit V-7.
- U-3. **L-71** (a live limitation) still says "(L-87 to L-94)" with no C-4.12 annotation. §1.000 annotated L-80, L-83, L-84 and L-85, but not L-71. This is stale only. See edit V-8.

No unaccounted hunk changes a claim's substance.

## 3. E-edits (task 2)

| Edit | Applied? | Note |
|---|---|---|
| E-1 | **Amended, justified.** | The row shows R11's ENC-DONE-L0 wording as history, then ENC-DONE by rule (f). B-T2b-b is now YES on L0E (`C413.DepE.invoke_setextE`, which I read: `SetEq` F, `SetEq` alloc, `ResEquiv` of the two `invoke L0E` results). B-T4 and B-T2b-bm were already signable on L0E. E-1's "add to L-87" is correctly moot |
| E-2 | **Amended, justified.** | The checked cell is R11's verbatim (the strict conjunct of `C412.M103.AccRLE`; the conjunct exists, line 82 of `AccEM103.lean`), and the same conjunct is in `AccRKE` and `AccHRKE`. The token follows C-14-ACC to ENC-DONE. This clears the checker failure. The strict conjunct reads no evaluator, so the M10-3 caveat of §5 does not touch it |
| E-3 | **Verbatim.** | Rule (d′), D-5 and B-T3-r2 all match R11 §8 character for character, including the unbackticked ok/veto |
| E-4 | **Amended, justified.** | All four sites carry the "state-based" wording. In claim 4, E-4's "on L0C only, L-89" is kept struck through, followed by "on L0E" and the F-026 names. D-2 and M10-2 carry E-4's text verbatim, then a C-4.12 correction sentence |
| E-5 | **Verbatim.** | Both additions are at the specified positions |
| E-6 | **Amended, justified.** | The row is added. Eight of the nine listed rows are struck through, and C-15 remains. I checked that every part-B row named by C-7-DET, C-8, C-9.2-THM, C-9.5, C-10.2, C-10.2-8, C-16.3-D1 and C-16.7 now reads YES, YES+ or CHECK. C-16.7's "(g)" includes the should-target (g)(iii) (OPEN-SHOULD, L-102), which R11's own list already accepted. C-15's remaining limitations (L-94 for G1b′, L-96 for G1c, L-97 for G8) are correct |
| E-7 | **Verbatim**, plus "of these, only L-94 (narrowed) and L-101 remain". | |
| E-8 | **Verbatim.** | "(13 rows)"; the C412-on-L0C bullet; claim 6 now says "checked cells" |
| E-9 | **Amended, justified.** | R11's recount (188; 8/13; 16; 217 + 54; §1.00.4 → 10) is recorded at every site R11 named, as "C-4.11 after E-1 and E-2", beside the post-F-026 counts |

## 4. Raised rows against their Lean statements (task 3)

Every raised row's cited declaration exists, is on L0E (`invoke L0E`, `metaCommitRL L0E`, `C412.E.Reachable` = `ReachableL L0E`, `L0E.cost` = corrected E₀, `tsysE := tsysL L0E` with `Valid := ReachableL L0E`), and has the same shape as the L0C statement it replaces. Where I compared them side by side, the L0E and L0C statements are identical apart from the machine:
- `mintRenamingE` / `mintRenamingC`;
- `invoke_renE` / `invoke_renC`;
- `thnv_regFI_utv_ownerE` / `…C`;
- `persist_safeE` / `persist_safeC`.

Row-specific findings:
- **B-T6.** `outcome_dependenceE` concludes `LabelEquiv`, the two `SetEq`s, equal `L0E.cost` for triggered guards, equal `costUC 64` and equal `costQUC u`, as the Note says. The hypothesis `C411.Dep.DepHyp` reads `mintReqs L0C` (cost-free, `mintReqs_costSwap`), as the Note says. **Supported.**
- **B-T8b.** `foreign_verdict_dependenceE`: `C44.foreign_verdict_dependenceG` (for every L) applied with `C413.L0E_local`, which states `Local L0E`; the E₀ conjunct is the corrected `L0E.cost`. **Supported.**
- **B-T8g-ii.** The summed cost is `L0E.cost`. **Supported.**
- **B-T5b, B-T21c.** `inv_stateE` covers every state constraint of every L0E-reachable state, with `evalC`. The non-vacuity vector shows `evalC` true and `eval` false at a reachable `sS`. **Supported.**
- **CHECK rows (B-T5c, B-T6-chk, B-T8e, B-T8g-neg, B-FA7, B-S4).** Each invocation step is a `rfl` on `invoke L0E`, and each meta step is rewritten by `metaCommitRL_L0E`. B-T8e drops C-4.11's `Q0_reachableC`, but `q1_blocked_repairedE` contains `Reachable Q0` as a conjunct. **Supported.**
- **B-T26a–h′, -proj, C-16.\*.** All are on `tsysE`. `tsysL_L0C : tsysL L0C = C411.Persist.tsysC` holds by `rfl`, and `tsysE_ne_tsysC` shows the instance is not vacuous. **Supported.**
- **B-T28a, -obs, -b.** These are over `C412.E.Reachable`, `invoke L0E` and `metaCommitRL L0E`. The budget-veto non-vacuity is computed on L0E. **Supported.**
- **B-T8f-cor.** `FrozenE` opens `C412.E.(Steps, Reachable, inv_frozen, …)`, and `KReachRL L0E` is used. Γ is reachable, as before (L-74). **Supported.**
- **B-ALLOC-core, B-ALLOC, B-ALLOC-conv, C-0-ALLOC-HIST, C-14-ACC.**
  - `HAdmE` judges invocation choices with `invoke L0E`.
  - `AccHRKE` uses `A3L`/`A4L` at L0E, `runScriptHE`/`runCHE` over `invoke L0E` and `mrE`.
  - `accRCW_eq : AccRCW = C412.AccRCE`.
  - `accHRE_iff_accRCW` is the two directions.

  **Supported for the reading stated in the Notes** (§5 below).
- **B-T10b, B-T10b-op.**
  - `thG_obsE` and `thG_op_okEE` quantify over `AdmE`, which is `C411.AdmAllocC` (`admE_iff`).
  - Their hypotheses are π a permutation fixing genesis, `π·Γ = Γ`, and `KFix K π` (the Lit(K) and script fix). These are no stronger than G1b's.
  - The conclusion is the observer, or realised-outcome, equivariance.
  - Non-vacuity is on `S_KV` with π = (7 5000).

  **The tokens are supported for the target as written** ("on the state-based relation"). Two Note overstatements are covered in §5.
- **B-T11-utv.** `AccROE` (owner scripts, `AccRKE`) over `AdmAllocE`, for every τ, κ, ν and Γ. It is a line-for-line port of `thnv_regFI_utv_ownerC`. **Supported.**
- **B-T2b-a-inv, B-T2b-b, B-T2b-c, B-T2c-inv, B-T2c-reach.** **Supported.** `same_state_same_resultE` carries two unused reachability hypotheses, which only weakens the statement towards the §4 form. The hypotheses are not absent from §4, because MC-T2b(c) is about reachable states.
- **Part-A MATCH and ENC-DONE raises.** Each follows its part-B rows by rule (f), or cites `tsysE`/`tsysL` spec lemmas that are stated for every L and instantiated at L0E. **Supported.**
- **Checker fixes.** `C412.costEC_TC` is `rfl`, and its step 2 enumerates `C43.tcU e1 ss ts`. `tcU` tests `tcFree` (`C43/Costs.lean:172`). So C-12.7-FREE's new claim holds. C-4.3-EVAL only drops a citation. B-T14d's Note is true: `C413.EquivE` re-declares `budgetHit_renE`, `vetoB_renE` and `vetoV_renE`.

**No row's evidence fails to support its token.**

## 5. The caveat (task 4)

**Facts [Lean reading].**
- (a) `AccHRKE`, and so `AccHRE`, uses `A1` and `T2`. Like `C412.AccRCE`, their A1(ii) (`Spec.Sigma`) and T2 call `C43.eval`, not `evalC`. **By C-4.12's own rule (c′), those two conjuncts are on the L0 evaluator.** No history relation with `A1C`/`T2C` (the M10-3 reading, `C412.M103.AccRLE`'s shape) exists in Lean, and neither does any history form of `acc_*EE`.
- (b) The gap is almost certainly mechanical:
  - `accRKE_accHRKE` transports A1(ii) pointwise over realised reachable states, and T2 at σ₀;
  - `C412.M103.a1C_of_a1` is generic in the reachability predicate;
  - `t2C_of_t2` needs only σ₀'s guards.

  Even so, it is unstated, so it is [IA].
- (c) B-T11's history form. `thnv_coreRL` composed with `accH_accE` and `accRCW_eq` is a one-line modus ponens (cf. `thnv_regFI_HC` on L0C). It uses only A0, A2 and A3, so the M10-3 reading does not affect it. The note "follows by one composition, not stated as a theorem" is accurate.
- (d) `thG_obsE` and `thG_op_okEE` take `AccKE` (A1/T2 with `C43.eval`) as a hypothesis. I read `thG_obsGE`'s proof: it uses only the instantiation and A4 (`L0E.evalQ = evalQC`). So the faithful-relation version is the same proof, but it is not stated. For the four visible subjects the two readings agree (`*_inv_safe`, `sigmaC_iff`, `t2C_of_t2`). R11 accepted the same pattern for B-T11 (`AccRLA`).
- (e) The Notes of B-T10b and of G1b say "FS-14's history form/reading follows by E-Alloc on L0E (`accHRE_iff_accRCW`)". That is slightly overstated. The equivalence converts the **hypothesis**, but Th-G's **conclusion** for a history allocator's reachable states also needs the realisation argument (`realiseE`/`reach_realisedE`), and that composition is not stated. It is the C-4.11 status ("`state_alloc_realises` [IA]") in new clothing.

**Decision.**
- **Tokens are honest as written.** Every affected row's §4 target is the state-based form, and it is met on L0E:
  - B-T12, B-T20, B-T23 and B-T24 already cite `acc_*EE`;
  - the target of C-0-ALLOC-HIST and C-14-ACC is E-Alloc, the equality of the two allocator quantifiers, and both sides of `accHRE_iff_accRCW` read A1/T2 identically;
  - the B-T10b target is the state-based relation;
  - B-T11 was already YES.
- **§0.1 claim 4 is honest as written.** Its parenthesis says explicitly that the history forms "read A1(ii) and T2 as `C412.AccRCE` does, and their M10-3 reading is not stated as a theorem", and the M10-3 statement is limited to the "state-based form, `acc_*EE`".
- **A limitation is nevertheless needed**, for three reasons:
  - Status condition (3) requires every item that is not machine-checked on L0E to be under a numbered limitation. The faithful FS-14 statement (history allocators **and** `evalC`) is now nowhere: L-89 was removed, and nothing replaced it for the M10-3 composition.
  - §4.3.1 lists "Their FS-14 history form: `C413.HistE.acc_*_histE` (was L-89)" as **done** with no qualifier.
  - E-7's convention, which says how Stage D records such gaps as informal, works only if the gap has a number.

  It is an evidence gap, not a spec defect. Edits V-1 to V-6 add it.

## 6. Removed limitations and §0.1 (task 6)

| Lim. | Closed on L0E by | Verdict |
|---|---|---|
| L-87 | `invoke_setextE`, `mintRenamingE`, `invoke_renE`, `reachable_renE`, `same_state_same_resultE`, `frozen_guards_constant*E` | **closed** |
| L-88 | `inv_stateE` (every state constraint, `evalC`) | **closed** |
| L-89 | `accHRE_iff_accRCW` (both directions), `realiseE`, history forms | **closed for what L-89 stated** (L-89 named only the L0C → L0E port; the L0C history relation also lacked M10-3). The M10-3 composite was never named. It goes in the new L-103 |
| L-90 | `outcome_dependenceE`, `foreign_verdict_dependenceE` with `L0E_local`, `exposure_boundE`, all with corrected `L0E.cost` | **closed** |
| L-91 | `tsysE := tsysL L0E`, all MC-T26 conjuncts, projection, FA-7/S4 vectors; non-vacuity `tsysE_ne_tsysC` | **closed** |
| L-92 | `RespE` (MC-T28(a), -obs, (b) with a budget-veto instance) | **closed** |
| L-93 | `TargetsE` vectors, each a `rfl` on `invoke L0E` | **closed** |
| L-95 | `thnv_regFI_utv_ownerE` on `AccROE` | **closed** |
| L-94 | narrowed to B-T10c and B-M8-xfer (Model-C4.5 only) | **correct**: `not_acc_cl*` has no L0E port |

**§0.1.**
- Claim 3's additions each match a declaration I read, with no strengthening:
  - "every state constraint";
  - "corrected E₀";
  - "owner scripts";
  - "for FS-0's class";
  - "on an L0E transition system built from `invoke L0E`".
- Claim 4: see §5. It is honest, and it needs the L-103 pointer only for completeness.
- "Not claim" 1 is accurate: MC-T10c is the only blocking target left off L0E, and B-M8-xfer is a re-check row.
- "Not claim" 5 is withdrawn correctly.
- Claim 6 is R11's wording.
- **§0.1 claims nothing stronger than the Lean.** The one exception is the G1b and B-T10b Note sentences in §5(e), and those are not in §0.1.

## 7. Exact edits (all text-only; none needs Lean; none touches a claiming row's checked cells, so `--strict` stays at exit 0)

**V-1 (new limitation, §5, after L-102).** Insert this row:
`| **L-103** | **FS-14's history form is stated without M10-3; three history readings are unstated compositions (new in C-4.12; V-12).** ⟦V-12⟧ `C413.HistE.AccHRE` reads A1(ii) and T2 with `C43.eval`, as `C412.AccRCE` does (by rule (c′) those two conjuncts are on the L0 evaluator). E-Alloc (`C413.HistE.accHRE_iff_accRCW`) and the history forms `C413.HistE.acc_kv_kmap_histE`, `acc_tb_histE`, `acc_gr_histE`, `acc_tr_histE` are proved for that reading. No history relation with `A1C`/`T2C` (`C412.M103.AccRLE`'s reading) and no theorem about one exists. The E-Alloc proof transports A1(ii) pointwise and T2 at σ₀, and `C412.M103.a1C_of_a1` is generic in the reachability predicate, so the port is expected to be mechanical [IA]. Also not stated as theorems: Th-NV's history form (B-T11: `C412.ThNV.thnv_coreRL` after `C413.HistE.accH_accE`), and Th-G's conclusion for history allocators (B-T10b, G1b: needs `C413.HistE.realiseE`). `C413.ThGE.thG_obsE` and `thG_op_okEE` take `C413.ThGE.AccKE` (A1/T2 with `C43.eval`) as hypothesis, although their proofs use only the instantiation and A4. For the four visible subjects the two readings agree (`C412.M103.SKV_inv_safe` etc., `sigmaC_iff`, `t2C_of_t2`). **Consequence:** "accommodated for every FS-0 allocator, history-dependent or randomised, with the specification sentences read by `evalC`" is [MC on L0E] for state-based allocators (`acc_*EE`) and for the history quantifier under `AccRCE`'s reading, plus [IA] for their combination. An evidence gap in the sense of E-7, not a specification boundary | MC + IA |`

**V-2 (§4.3.2, after the L-102 row).** Insert this row:
`| **L-103** | FS-14 history form with M10-3; history readings of Th-NV and Th-G (compositions) ⟦V-12⟧ | C-0-ALLOC-HIST, C-14-ACC (ENC-DONE; Notes); history forms of B-T12, B-T20, B-T23, B-T24; B-T11, B-T10b, B-T10b-op (YES; history reading only) | Tokens unchanged: each row's target (state-based form with M10-3, or E-Alloc for one fixed reading) is met on L0E. Only the composite statement is [IA] |`

**V-3 (§4.3.1, the MC-T12′ … row).** Replace "Their FS-14 history form: ⟦C-4.12: F-026⟧ `C413.HistE.acc_*_histE` (was L-89)" with "Their FS-14 history form: ⟦C-4.12: F-026⟧ `C413.HistE.acc_*_histE` (was L-89), with A1(ii) and T2 read as `C412.AccRCE` reads them; with M10-3, L-103 ⟦V-12⟧".

**V-4 (status block and the "dishonest" clause).**
- In the status block, replace "(L-94, narrowed, and L-96 to L-102)" with "(L-94, narrowed, and L-96 to L-103)".
- In §0.1's "What would make the freeze dishonest", replace "L-94 and L-96 to L-102" with "L-94 and L-96 to L-103".
- In §1.000's F-026 §5 row, append "; L-103 added by V-12".

**V-5 (§0.1 claim 4).** Replace "and their M10-3 reading is not stated as a theorem)" with "and their M10-3 reading is not stated as a theorem, L-103)".

**V-6 (B-T10b Note, B-T11 Note, G1b evidence).**
- In B-T10b, replace "FS-14's history form follows by E-Alloc on L0E (`C413.HistE.accHRE_iff_accRCW`)." with "FS-14's history form follows by E-Alloc on L0E (`C413.HistE.accHRE_iff_accRCW`) for the hypothesis and by the realisation lemma `C413.HistE.realiseE` for history-reachable states; the composition is not stated as a theorem (L-103)."
- In G1b's evidence, replace "FS-14's history reading follows by E-Alloc on L0E." with "FS-14's history reading follows by E-Alloc and its realisation lemma on L0E, not stated as a theorem (L-103)."
- In B-T11, append " (L-103)" after "not stated as a theorem".

**V-7 (B-T10b target column; U-2).** Replace "on the state-based relation (restated: π·Γ = Γ)" with "on the state-based relation `C412.AccRCE` (per-template body `C413.ThGE.AccKE`; restated: π·Γ = Γ)". Add one §1.000 line saying the target column was re-worded because `AccR` is the L0 machine's relation.

**V-8 (stale pointers; U-1, U-3).**
- In L-71, after "(L-87 to L-94).", add "⟦C-4.12: F-026⟧ After F-026 only L-94 (narrowed) remains."
- Add one §1.000 line: "ED | Notes of C-0-ADM-META, C-1.1-ORD, C-4.5-HOLDS, C-16.4-SETEQ, C-16.4-MECH; L-71 | Pointers to removed limitations annotated; no token or checked cell changed."

## 8. Verdict

**VERIFIED AFTER the listed exact edits V-1 to V-8.**

- C-4.12 is C-4.11 plus R11's E-1 to E-9 (E-3, E-5, E-7 and E-8 verbatim; E-1, E-2, E-4, E-6 and E-9 amended, each justifiably and transparently) plus honest F-026 upgrades.
- No FS core text changed beyond evidence sentences.
- Every raised row's Lean statement supports its token on L0E.
- The build is clean, and the audit shows only `propext`, `Classical.choice` and `Quot.sound` with no `sorryAx`.
- `--strict` exits 0.
- L-87 to L-93 and L-95 are genuinely closed for what each one stated.

The one substantive finding is the unnumbered evidence gap of §5: FS-14's history form under the M10-3 reading, plus the unstated history compositions for Th-NV and Th-G. It is honestly disclosed in the Notes and in §0.1 claim 4, but status condition (3) requires a numbered limitation, and §4.3.1 lists the history form as done without the qualifier. V-1 to V-6 fix this. V-7 and V-8 are bookkeeping. None of the edits changes a token, a checked cell or FS text. After them, the freeze may proceed.
