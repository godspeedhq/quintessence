# R11: freeze-gate review of candidate C-4.11

**Role:** adversarial reviewer and freeze gate (status condition (2) of C-4.11). I have no stake in the candidate, and my brief was to invalidate it.
**Date:** 2026-12-11. **Tree:** HEAD `f43b4ec` (C-4.11), with F-025 at `630f172`. The checker is the one hardened in `29c5129`.
**Isolation:** I did not read `quintessence-sealed`. I edited nothing except this file. The untracked `formal/lean/Quintessence/C413/` (a concurrent Lean agent) was not opened and is not evidence.
**Read:** all of C-4.11's §0, §1.00, §4 (preamble, §4.1, §4.2, §4.3, §4.0, §4.0.1, both table parts), §5 L-71 to L-102, and Appendix A. I read FS¹¹ where an attack needed it: FS-4.6, FS-7, FS-12.7, FS-12.9 to FS-12.12 and FS-16.3. I also read R10 (all of it), F-025's summary, `validation/PROTOCOL.md` and `scripts/check_table.py`. In Lean I read: `C412/Cost.lean`, `Swap.lean`, `AccEM103.lean`, `VecC.lean`, `CoreInv.lean`, `CoreLogic.lean`, `Gen.lean`, `CostInv.lean`, `CostCex.lean`, `CoopE.lean`, `CoopEKMap.lean`, `TmplThNV.lean`, `AccEGR.lean`, `AccETR.lean`, `AccETB.lean`, `Resp.lean` (the vectors), `C411/Alloc.lean`, `Dep.lean`, `EvalC.lean`, `InvState.lean`, `Persist.lean`, `Targets.lean`, `C49/MachineL.lean`, `C48/TC.lean` and `TCTransfer.lean`, and `C43/Logic.lean` (`evalD`).

Claim labels are those of `research/methodology.md`. **[Lean reading]** means I read the statement in the tracked tree. **[Script]** means I ran something whose output is quoted.

---

## 0. Mechanical baseline [Script]

- `python scripts/check_table.py foundations/candidates/C-4.11.md --strict` gives "checked 271 claiming rows; 0 fail (0 vacuous); 0 ambiguous and 0 older-model citations (warnings)", **exit 0**. Status condition (1) holds.
- The token census, which I recomputed by parsing every table row, matches the file:
  - part A: 270 rows. MATCH 164, MATCH-L0 3, MATCH-PENDING-LEMMA 13, ENC-DONE 10, ENC-DONE-L0 11, ENC-OPEN 9, PARTIAL 14, PART-B 13, NOT-MODELLED 13, ABSENT 17, ABSENT-SHOULD 3;
  - part B: 97 rows. YES 31, YES+ 9, CHECK 5, YES-L0 31, YES+-L0 1, CHECK-L0 6, OPEN 7, OPEN-SHOULD 7.
  - No status cell holds a token outside the closed vocabulary.
- Every signable row's checked cells were scanned for names that do not transfer to L0E: `sameShape_L0C`, `budgetHit_shape`, `invoke_congr`, `L0C_cost_eq`, `AccRCC`, `tsysC`, `C410.Reachable`, `AccROC`, `C411.Cost.*`, `L0C_local`, `C43.costE`/`costU`/`eval`, `C43.P2.Acc`. Four rows hit:
  - C-4.3-EVAL (`C43.eval`, named as the L0 alternative; harmless);
  - C-12.0 (`C43.costU`'s unit parameter; harmless, but see N-3);
  - C-12.7-FREE (`C43.costE`; harmless, N-3);
  - **C-14-STRICT** (`C43.P2.Acc`; a defect, X-1).

## 1. Scoreboard

| Id | Finding | Kind | Severity | Counted |
|---|---|---|---|---|
| **X-1** | **Three signable rows claim checks they lack on L0E. This is the failure mode §0.0 predicted.** (a) **C-2.1-STATE** reads ENC-DONE. Its obligation is "MC-T2b(b′) and MC-T4(d)", and MC-T2b(b′)'s invocation half (B-T2b-b) is YES-L0 on L0C (L-87). Rule (f) was applied to `thm` checks but not to `enc:` obligations. The identical case, C-2.8-TRANS, *was* downgraded. (b) **C-14-STRICT** reads ENC-DONE. Its Lean cell is "part of `C43.P2.Acc`", the L0 machine's relation; by rule (c′) that is L0. Its check is "as C-14-ACC (E-Alloc, both directions)", and C-14-ACC is ENC-DONE-L0 (L-89). (c) **B-T3-r2** reads CHECK and says its vectors are "meta-commits on `L0C`", transferred by `metaCommitRL_L0E`. But `C412.Cex.r2t1_blocked_repairedC`'s fourth conjunct is an **invocation**: `invoke L0C ⟨ρF.F ++ [.op 8 1 codeRogue], …⟩ 1 8 [.id 7] [] z0 = .sealed [7]` (`C412/VecC.lean:67–74`). Rule (d′)'s list transfers only the `inadmissible` verdict. The `sealed` verdict does transfer, by `C412.invoke_costSwap_kind` (`Swap.lean`: every verdict other than `ok`/`veto` is equal). But that lemma is in neither rule (d′)'s list nor the row. So rule (d′) as written does not cover this check, although §0.3 item 4 says it does ("non-`ok`/`veto` verdicts") | Lean reading + Text | Minor (three rows; no claim is false in substance for (c); (a) and (b) are not evidence on L0E) | **1 non-core defect** (T10 kind, one per round) |
| **X-2** | **§0.1 claim 4 and the D-2 relabel state the allocator class too broadly.** Claim 4 says the four structures are accommodated "for every allocator of FS-0's class read on the machine". That class is `C411.AdmAllocC`, which ranges over Lean's **state-based** `Allocator` (`C411/Alloc.lean:44`). FS-0's class is "any rule, history-dependent, possibly randomised". The step from one to the other is E-Alloc, which is L0C only (L-89). §0.1's "not claim" item 5 says so, but claim 4 and the "what would make the freeze dishonest" sentence *require* the unqualified phrase. D-2's relabel ("the faithful encoding of FS-0, not a choice"; also the M10-2 line of §4) drops R10 W-5's own qualifier ("an encoding with an [IA] obligation"), and that obligation is exactly L-89 | Lean reading + Text | Minor; it matters for Stage D (§6.2) | **overstatement 1** |
| **X-3** | **§0.1 understates what the cost-model gap covers.** (a) χ = nc is FS-12.9's **default** ("χ = nc (default)"). So every grade claim that does not say χ = coop is an nc claim, and is unvalidated. §0.1 does not say this. Stage D items 8 and 9 (computational and storage complexity) are exactly where it bites. (b) L-96 and §0.1 place MC-T16 under "χ = nc". But MC-T16, cost non-vacuity against `K_blob` (the opaque-encoding construction), is open for **χ = coop as well** (B-T16 OPEN; S-KBLOB ABSENT). §0.1's "the cost model has teeth" rests on MC-T22(c) (slow failure) only | Text | Minor | **overstatement 2** |
| X-4 | **Status condition (3) is not literally met.** Nine PART-B rows are not signable, because each names a part-B row that is -L0 or OPEN: C-7-DET, C-8, C-9.2-THM, C-9.5, C-10.2, C-10.2-8, C-15, C-16.3-D1 and C-16.7. None is named in §4.3.2. Their part-B rows are named, so nothing is hidden, but condition (3) says "every row of the §4.0 table that is not signable". The 190 count excludes all 13 PART-B rows, so the arithmetic is right. Only the coverage sentence is missing | Text | Minor | not counted (W-4 kind) |
| X-5 | **§5's preamble miscategorises the new limitations for Stage D.** "A validation construction that runs into one of them is recorded as a limitation of the candidate, not as a construction failure." For L-87 to L-95 and L-101, which are evidence gaps (a port between machines) and not specification boundaries, the right PROTOCOL Stage D record is "obligation status: informal". "Limitation of the candidate" is PROTOCOL's term for a construction that needs to break a frozen-core rule | Text | Minor; matters for Stage D bookkeeping | not counted |
| X-6 | **The hand-check paragraph (§4.0, end of part B) is miscounted and too narrow.** It says "every signable row that cites a `C410.`/`C411.` name (17 rows)". By script there are **13** such rows (24 names). The same 13 rows are listed in the paragraph. Its scope also omits the C412 names that are on L0C despite their namespace (`C412.Cex.*C`, `C412.Resp.*`, `C412.Frozen.*`, `C412.Persist.*`; §4.0's global notes concede `.Resp` and `.Persist`). B-T3-r2 (X-1(c)) is in that blind spot | Script + Text | Minor | part of X-1 |
| X-7 | **The checker is still gameable** (§5). A row whose note contains the substring "for every L" (even "not for every L") escapes the L0 deny-list. A status cell holding a non-vocabulary token (one zero-width character suffices) hides the whole row. `enc:` and "as C-…" inheritance are not checked. `C43.eval`, `C43.costE`, `C43.costU` and `C43.P2.Acc` are not on the deny-list. L0C names are unpoliced (conceded, L-101) | Script | Minor (process) | — |

Notes (not defects):
- **N-1 (attack closed).** B-T11 rests on `C412.ThNV.thnv_coreRL`, whose hypothesis `C411.AccRLA` reads A1(ii) and T2 with `C43.eval`. By rule (c′) that would not be L0E. It survives: `thnv_coreRL` is about `RegF f`, whose `inv = []`. So `SigmaC` and `Sigma` coincide, and T2 and T2C are both vacuous; the proof also discards A1 and T (`obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩`). B-T11 stands as YES on L0E. Stage C's non-vacuity requirement is therefore met on the faithful machine.
- **N-2.** Three cited lemmas carry a conjunct about the **uncorrected** cost alongside the corrected evaluator: `C411.evalC_congr` (second conjunct `costU`), `C411.Dep.evalC_ren` (second conjunct `cost`) and `C412.eval_total_illsortedC` (`∃ n, costU u φ S P = n`). Rows B-T4, B-T10a and B-T25 use only the evaluator conjunct and cite the corrected-cost lemmas (`costUC_congr`, `costUC_inv`, `costEC_total`) separately, so the rows are right. A reader should not take those three lemmas as statements about FS-12.7's E₀.
- **N-3.** C-12.7-FREE cites "`C43.tcFree` in `C43.costE`". L0E's cost reaches the same predicate: `C412.costEC_TC` is `rfl` against `C43.tcU`, which calls `C43.tcFree`. The row is right; its Lean cell names the old cost. A.1's C-12.0 likewise names `C43.costU`'s unit parameter; `C412.costUC` has the same one.
- **N-4.** `C412/AccEM103.lean`'s module docstring still lists `SKV_inv_tcFree` … `STR_inv_tcFree` and says "the four subjects' Inv_S are TC-free". The declarations are `*_inv_safe`. This is a stale Lean comment, not table evidence.
- **N-5.** L-91's "mechanical port" understates one dependency. MC-T26(g) needs `tsysC_respects`, which uses `C411.Dep.invoke_setext` (B-T2b-b). So the L0E port of (g) waits on L-87.
- **N-6.** §4.0.1 and the §4 preamble call `C412.AccRCE` "FS-14's relation". By rule (c′), `AccRCE` (= `AccRLA L0E …`) reads A1(ii) and T2 with `C43.eval`. Only `C412.M103.AccRCEE` is FS-14's relation on L0E. The accommodation rows cite both, so no row is wrong.
- **N-7.** C-0-ADM-INV's vector contains an `.ok` conjunct that does not transfer (the row's Note says so); the row is carried by the every-L spec. C-7-9's Note still says L0C's cost "is not yet FS-12.7's E₀", which is true but stale for L0E.

---

## 2. R10's attacks re-run

| R10 item | C-4.11 | Status | Evidence |
|---|---|---|---|
| W-1 (re-check lists one model edit short; `SameShape` includes cost; `AccRCC` reads `eval`) | Table re-anchored to L0E; rule (d) restated on `C412.CostSwap`; re-check rule (4) completed | **Closed.** No signable row cites a `SameShape`/`invoke_congr`/`AccRCC` lemma (§0 scan). `CostSwap` is cost-free. `costSwap_eq` destructures all 13 `Logic` fields, so "every field but `cost`" is complete. B-T4 no longer cites `L0C_local` | [Script + Lean reading] |
| O-1 ("M10-1 changes no proved result"; "small to moderate") | Withdrawn; Lean counterexample | **Closed.** `C412.Cex.uncorrected_cost_vetoes`: `C410.Reachable o3 ∧ ReachableL L0E o3 ∧ invoke L0C o3 … = .veto [11] [] ∧ invoke L0E o3 … = .ok o4 [] []`, by `decide`. No uncancelled instance of the phrase remains outside the history sections | [Lean reading + Script] |
| W-2(a) (`thm` rows on L0-only part-B rows) | Rule (f); rows re-cited to B-T2c-meta, B-T1a, B-T3-perm, B-T25 | **Closed for `thm`; relocated** to `enc:` obligations and row-to-row references (X-1(a), (b)) | [Script] |
| W-2(b) (C-9.2-HYP's `hg` over `mintReqs L0`) | Re-cited to `C411.Dep.DepHyp0`/`DepHyp` (over `L0C`) with `mintReqs_costSwap` | **Closed.** The fields read `findOp`, `meetsW`, facts, `depOf` (`scope L0`), `argIdents` and `admissible L0C` (cost-blind, `admissible_costSwap`) | [Lean reading] |
| W-2(c) (`AccRCC` reads `eval`) | `acc_*EE` on `AccRCEE` (M10-3) | **Closed** for B-T12, B-T20, B-T23, B-T24. Residue: the wording of N-6 | [Lean reading] |
| W-2(d) (C-2.8-TRANS Note) | Corrected; MATCH-L0 (machine L0C) | **Closed** | — |
| W-3 (checker gameable) | Hardened | **Z-1 to Z-7 closed** (re-run, §5). **New routes found** (X-7) | [Script] |
| W-4 (status inconsistencies) | Fixed | **Closed.** A new instance of the same kind is X-4 | — |
| W-5 (D-2 label) | Relabelled | **Relabelled too far** (X-2): the [IA] obligation R10 named was dropped | [Lean reading] |
| W-6 (D7) | R10-E4 applied | **Closed.** I re-attacked the lexicographic rule. Epochs strictly increase per recovery, so a stale (e, n) from a discarded epoch is below every (e+1, ·). Condition (i) makes e+1 durable before its first release. Survives | [CEx-hand attempt; IA] |
| W-7 (A.2 by inspection) | Not done (L-101) | **Re-confirmed** (§4.3). Carried | [Script diff] |
| R10-E1 | Applied | Closed | — |
| R10-E2 | (c′), (d′), (f) added | **Applied with two gaps**: (f) not extended to `enc:`/"as C-…", and (d′)'s list lacks `invoke_costSwap_kind` (X-1) | — |
| R10-E3 | Applied | Closed | — |
| R10-E4 | Applied | Closed | — |
| R10-E5 | `--strict`, A.1-only, -L0 existence, `thm` inheritance, deny-list | Applied; still gameable (X-7) | [Script] |
| R10 §10.E condition 3 (M10-1 and the four accommodations on the corrected machine) | `C412.L0E`, `acc_*E`, `acc_*EE` | **Met** | [Lean reading] |

---

## 3. Attacks on the new text

### 3.1 Is L0E FS¹¹'s machine? (§0.0 assessment 2: "not expected to differ elsewhere") [Lean reading]

**Survives.**
- `L0E := { L0C with cost := costC }` (`Cost.lean`). `costEC` is `C43.costE` with `evalDC` at the gen(φ, b) of (C), the IFP stages, the TC edge, the (CNT) and (SUM) counts, and in `costQUC`. I compared it with FS-12.7 row by row: (A1) to (A4), (C), (D), (N), (E), (F) (expanded through (N), (E), (N)), the TC steps 1 to 3 with cases (i) to (iv) and their order, (IFP), (CNT), (SUM), the sentence cost and the query cost. It matches the table's text.
- `CostSwap` covers all 12 non-cost fields, and `costSwap_eq` proves it complete.
- `invoke_costSwap_kind` proves that only `ok` and `veto` can differ.
- `metaCommit_costSwap` and `metaCommitRL_costSwap` prove meta-commits cost-blind.
- `StepL` has only the two constructors.

So L0C and L0E differ exactly at step 9's two outcomes. L0C differed from FS-4.3 only at TC (F-018 to F-024), which `evalC` repairs. I found no third divergence.

### 3.2 Rule (c′) [Lean reading]

The rule is sound. Its application has the residue N-6: `AccRCE` is called FS-14's relation, yet it reads `eval`. I applied (c′) to every signable row that cites a wrapper:
- B-T11 survives (N-1).
- B-T12, B-T20, B-T23 and B-T24 survive via `acc_*EE`.
- B-T22a-coop survives: `kmap_grade_coop_allE` is over `instantiateL L0E` and `gradeCoopSE`, and `coopStepE` calls `invoke L0E` and charges `costUC`/`costQUC` (`CoopE.lean:50–79, 101`).
- C-12.6-WORK survives: `workHE` uses `firstFail L0C`, `admissible L0C` and `trig L0C`, all cost-blind by `Swap.lean`.
- C-14-STRICT fails (X-1(b)).

### 3.3 Rule (d′) [Lean reading]

I read every vector behind a signable (d′) row:
- `VecC.lean`: `inv_id_attack_blocked_RC`, `nores_*`, `kmap_stepC`, `frozen_sealed_reachableC`, `ρF_reachableC`, `r2t1_blocked_repairedC`, `p11_second_guard_RC`, `n1_meta_literal_RC`, `c13C`, `mint_renaming_repairedC`;
- `Resp.lean`: `install_label_indicesC`, `s1_no_remintC`, `fail_meta_instanceC`, `observer_repaired_instanceC`, `fail_label_choice_indep_metaC`, `relabel_metaC`;
- `C411/Targets.lean`: `z4_runC`, `z4_blockedC`.

The results:
- Every reachability claim in them is a `C410.Reachable` built from meta-commits only, so it transfers. The transfer is not stated in Lean; it is a by-hand composition of `metaCommitRL_L0E` with `StepL.mc`, which I accept as trivial.
- `observer_repaired_instanceC` is at genesis and uses `evalQC`; it transfers.
- The **one** invocation inside a signable (d′) row is B-T3-r2's `.sealed` conjunct (X-1(c)). It transfers mathematically by `invoke_costSwap_kind`, but rule (d′) as written does not cover it.
- The five CHECK-L0 rows (L-93) are correctly excluded: each contains `ok`/`veto` invocations.

### 3.4 The "safe" repair (M10-3) [Lean reading]

**Survives.**
- `SafeI φ := safe (fun _ => none) Γ0 φ = true`.
- `sigmaC_iff` (Σ_S read with `evalC` equals Σ_S under safe Inv_S) and `t2C_of_t2` are stated under `safe`. `acc_kv_kmapEE` uses `a1C_of_a1 SKV_inv_safe` and `t2C_of_t2 SKV_inv_safe …`.
- `C48.agreeF0_of_safe` exists, so §0.1's "Inv-STATE for constraints that are safe" follows from `C412.E.AccTR.inv_state_agree` (hypothesis `AgreeF0 κ`) by a one-step composition.
- `AccRLE` itself is defined for any Inv_S (`SigmaC` calls `evalC` directly). So a Stage D structure with a non-safe Inv_S can still be *stated* faithfully. It just gets no bridge (L-88 covers its Inv-STATE).

### 3.5 The D-2 relabel: see X-2 [Lean reading]

`AdmAllocC A := (∀ σ p ops, admissibleMR …) ∧ ∀ σ p o args w, invoke L0C σ p o args w (A.inv …) ≠ .inadmissible`, where `A : Allocator` is a function of the state. Calling it "FS-0's faithful encoding" is true only together with E-Alloc (`C411.Hist.acc_alloc_historyC`, `accH_accC`), which is on L0C.

### 3.6 §4.3's "no Lean item blocking": see §6.

---

## 4. Faithfulness audit

### 4.1 Sample: 46 L0E-anchored MATCH/YES/CHECK rows, by statement comparison [Lean reading]

**Part A (21 rows).**
- **C-0-OBJ**: `L0E_eval`, `L0E_evalQ` and `L0E_cost` are `rfl`; `costSwap_L0E_L0C` holds. OK.
- **C-0-ADM-INV**: `invoke_inadmissible_iffL` (every L) is FS-7 steps 1 to 5 passing ∧ ¬admissible. OK (N-7).
- **C-0-ADM-META**: `n1_meta_literal_RC`, meta-commits only. OK.
- **C-0-ALLOC**: `StepL` constructors. OK.
- **C-4.3-TC**: `tcReachC`; the M1 diff (§4.3). OK.
- **C-4.5-HOLDS**: `holds_idSC : stateC c → evalC c (idS F) (metaParams p) = holdsC c F`. OK.
- **C-6-IC**: `metaCommitRL_install_iffL` (every L); vectors are meta-commits. OK.
- **C-6-MO5**: `p11_second_guard_RC`. OK.
- **C-7-7S**: `invoke_sealed_specL`: H′ = HOfL ≠ [] with step 6 passed. OK.
- **C-7-10**: `invoke_outsL`: outs and σ′ as FS-7 step 10. OK.
- **C-9.2-HYP**: §4.2. OK.
- **C-11.1-INST**: `instantiateL_spec`. OK.
- **C-12.6-WORK**: `workHE`, six charges, step order of `invoke`. OK.
- **C-12.7-A1 to -SUM, -SENT, -Q**: `costEC`, `costUC`, `costQUC` against FS-12.7 (§3.1). OK.
- **C-12.7-TCR**: `costEC_TC` (`rfl`, through `tcU`/`tcStep3C`) and `costEC_TC_i`. OK.
- **C-12.7-FREE**: OK (N-3).
- **C-13-SIG**: `SigmaC`, `sigmaC_iff`, `*_inv_safe`. OK.
- **C-14-KR**: `KReachL_spec` (every L): the star of allowed runs. OK.
- **C-14-T2**: `T2C`, `t2C_of_t2`. OK.
- **S-CONV**: OK.
- **S-KMAP**: `kmapTA_ktc` (TC-free), so the corrected and uncorrected charges agree. OK.

**Part B (25 rows).**
- **B-T1a**: `inv_metaL` is the full MC-T1(a) conjunction, for every L. OK.
- **B-T2-fresh**: `E.AccGR.inv_fresh_meta` (`z ∉ live L0 ∧ z ∉ alloc`) plus `C43.inv_fresh_invoke` (every L). OK.
- **B-T2-noaba**: `minted_once_metaC` (one `mcC`), with `metaCommitRL_L0E`. OK.
- **B-T2-nores**: `C44.no_resurrectionG` (every L), with `reach_reachG`. OK.
- **B-T2-chk**: OK.
- **B-T2b-a-meta**: `mintRenamingRC` fixes `alloc ++ live L0 ++ litsR`, with `PermFixGen` (Gen fixed), against MC-T2b(a)'s Gen ∪ Alloc ∪ live ∪ lits. OK.
- **B-T2b-bm**: `meta_setextRC` (`MResEquiv`, SetEq F and alloc). OK.
- **B-T2c-meta**: `metaCommit_renC`, `metaCommitRL_renC` (`MRes.ren5`). OK.
- **B-T3-nv**: OK.
- **B-T3-r2**: **X-1(c)**.
- **B-T3-perm**: `perm_grant_irrevL`, `step_rel_monoL`. OK.
- **B-T4**: OK (N-2).
- **B-T5a**: `frameE`: agreement on user facts of every head in heads(φ) gives equal `evalC` and `costUC`. OK.
- **B-T7**: `sovereigntyC`: revoke by the grantor admitted, `.ok σ' []`, guards and grant removed (the `respOf` conjunct omitted, as R10 accepted). OK.
- **B-T8a**: `inv_consent`. OK.
- **B-T8g-iii**: `C44.classify_capped` (every L) is FS-7's B/V classification with `min(L.cost, fuel+1)`. OK.
- **B-T9a**, **B-T9b**: OK.
- **B-T9c**: `no_store_wide_brickL`: a fresh nullary `register` by principal 0. OK.
- **B-T10a**: OK (N-2).
- **B-T11**: OK (N-1).
- **B-T12**: `acc_kv_kmapEE : AccRCEE .frozen .strict .strict genesis SKV`. OK.
- **B-T14d**: `fuelMintInvariantE`. OK.
- **B-T21b**: OK.
- **B-T22a-coop**: `kmap_grade_coop_allE`: ∀A ∈ `AdmAllocC`, ∀ c_w ≥ 1, ∀ ρ of S_KV, `gradeCoopSE … (fun _ => 1)`. OK. Honest events run at `zf0`; R9's residue `workH_zf_indep` is L-99, accepted as in R9.
- **B-T22c-coop**: `slowfail_grade_falseE`: explicit threshold, every c, c_w. OK.
- **B-T25**: OK (N-2).

**Result: 45 of 46 match; 1 fails (B-T3-r2). C-2.1-STATE and C-14-STRICT fail the machine rule (X-1).**

### 4.2 The 13 signable rows citing `C410.`/`C411.` names (the editor's "17") [Lean reading]

The rows are C-4.5-HOLDS, C-9.2-HYP, B-T2-noaba, B-T2b-bm, B-T2c-meta, B-T4, B-T7, B-T9a, B-T9b, B-T10a, B-T11, B-T21b and B-T22a-coop. I read every cited statement.
- Each is a meta-commit at a given state or over a meta-only run, an `evalC`/`evalQC` lemma, a structure whose fields are `CostSwap`-equal, or the class `AdmAllocC` (equal by `admAllocE_iff`).
- **All 13 transfer under (d′) or (b) as the paragraph says.**
- The count "17" is wrong (X-6), and the scope misses B-T3-r2.

### 4.3 Appendix A [Lean reading + Script]

**A.1 (8 rows).**
- C-2.7-GEN: `def genesis : State Fm Qm := ⟨[], genesisIds⟩` (`C43/Core.lean:203`). OK.
- C-2.8-TRANS: the by-def half is OK; the row is MATCH-L0, correctly.
- C-4.3-EVAL: `def evalC (φ) (S) (P) : Bool` is total. OK.
- C-9.2-HYP: the fields match FS-9.2 (a)–(g), with `hg` read on `admissible L0C`, which is cost-blind. OK.
- C-12.0: OK (N-3).
- C-12.5: R9's exception kept. OK.
- C-13-ID, C-13-PRIN: unchanged since R9 and R10. OK.

**All 8 signed** (C-12.5 with R9's exception).

**A.2 (9 rows).** I diffed `C48.evalDC`/`evalC`/`evalQC` (`C48/TC.lean:173–215`) against `C43.evalD`/`eval`/`evalQ` (`C43/Logic.lean`) after renaming. The only difference is `tcReachC` for `tcReach` in the `.tc` case; `evalC` and `evalQC` have the same shape. **The bridge M1 holds for all 9 rows; signed.**

---

## 5. Gaming the checker [Script]

Each attempt mutates a copy in the scratchpad and runs `check_table.py --strict`.

| # | Attempt | Caught? |
|---|---|---|
| Z-1 | MATCH citing `C43.frame` | **yes** (deny-list) |
| Z-2 | YES citing `C45.inv_meta` | **yes** |
| Z-3 | YES-L0 citing a non-existent name | **yes** (existence check) |
| Z-4 | `[by-def]` row only mentioned in Appendix A | **yes** (A.1 first column) |
| Z-6 | unqualified `inv_meta` | **yes** (ambiguity fatal) |
| Z-7 | `thm MC-T26` on a MATCH row | **yes** |
| G-1 | B-T26a (`C411.Persist.persist_safeC`, on `tsysC`) raised YES-L0 → YES | **no**, exit 0 (conceded as L-101) |
| G-2 | `enc: MC-T26(a) via B-T26a` on a MATCH row | **no**, exit 0. C-2.1-STATE shows this route in the real file (X-1(a)) |
| G-3 | MATCH citing `C43.costE`, `C43.eval`, `C43.P2.Acc`, `C43.invoke` | **no**, exit 0. C-14-STRICT shows this route in the real file (X-1(b)) |
| G-4 | a status cell `YES+` followed by a zero-width space, citing a non-existent name | **no**, exit 0: the row becomes invisible (270 rows checked) |
| G-5 | wildcard `C412.cost*` as the only check | **no**, exit 0 |
| G-7 | `C44.Persist.tsys` on a YES row whose note reads "not for every L, but the phrase escapes" | **no**, exit 0: the substring test `"for every L" in note` matches |

There is also an over-strictness: the `thm` regex `MC-T[0-9]+[′']*` truncates "MC-T2b"/"MC-T10a′" to "MC-T2"/"MC-T10". Honest `thm MC-T10a′` citations would therefore fail. That pushes editors toward the unchecked `enc:` spelling.

**Recommended (not freeze-blocking; L-101 already carries the class):**
- fail any table row whose status cell is outside the closed vocabulary;
- require a literal tag (for example `[every-L]`) instead of a substring;
- extend inheritance to `enc:`, "as C-…" and `B-T…` references;
- add `C43.eval`, `C43.evalQ`, `C43.costE`, `C43.costU`, `C43.P2.Acc` and the `C410.`/`C411.`/L0C-C412 namespaces to a "needs a (d′) equality on the row" list.

**I confirmed by script that edits E-1 to E-3 below keep `--strict` at exit 0** (271 rows, 0 fail, 0 warnings).

---

## 6. The gate question

### 6.1 Is §0.1 honest?

**Mostly yes.** It is the right kind of document: it says in plain terms that the freeze fixes text, not evidence, and it names the gaps. Three things make it less than honest as written:
1. **Claim 4 (X-2).** It promises accommodation "for every allocator of FS-0's class read on the machine" while that class is state-based only. The "dishonest" clause then *requires* the ambiguous phrase.
2. **"Not claim" item 2 (X-3).** It omits that χ = nc is the **default** regime, and that MC-T16 is open under coop too.
3. **§5's preamble (X-5).** It tells Stage D to record a hit on an evidence gap as a "limitation of the candidate". That would put Lean-port gaps into the same bucket as real expressiveness limits, and corrupt Stage E's failure analysis.

Item 6 ("every Lean name the table cites exists") is true only for the checked cells, not the Notes. That is minor, and E-8 covers it.

### 6.2 Each limitation, for a freeze whose purpose is withheld-structure validation (PROTOCOL Stage D)

The test I applied: **can the gap force a change to the frozen text** (then it must close before freezing), **or does it only lower the evidence status of a Stage D obligation** (then it may be carried, if Stage D records it)? Lean evidence can land after the freeze without touching the frozen files.

| L-n | What it is | Can it force a text change? | Effect on Stage D | Decision |
|---|---|---|---|---|
| L-87 | invocation equivariance, set-extensionality, reachability under renaming on L0C | Very unlikely. The L0C proofs read cost only via `budgetHit`; the corrected E₀'s invariance is proved on L0E (`costUC_inv`, `costUC_congr`, `fuelMintInvariantE`) | items 2 and 3 (identity, relationship preservation) rely on genericity; recorded as [MC on L0C] + [IA] | **carry** |
| L-88 | general Inv-STATE on L0E (safe only) | Unlikely | **Bites only for a challenge structure whose state constraint is not safe**; item 6 is then informal | **carry**; Stage D must check `safe` for every new Inv_S and constraint |
| **L-89** | E-Alloc on L0C only | Unlikely (structure-generic, cost-free per `invoke_zf_congrC`) | **Every** Stage D "Accommodated (machine-checked)" result would be machine-checked for state-based allocators only. The FS-14 quantifier (history-dependent and randomised allocators) is [MC on L0C] + [IA] | **carry, with E-4.** Strongly recommended to close **before Stage D begins**, because it is one generic theorem that upgrades every result |
| **L-90** | MC-T6′, MC-T8′(b), MC-T8′(g)(ii) for the uncorrected cost | Low risk: these are FS-9.2/FS-10.2 guarantees about equal charges and bounded exposure; `costUC_congr` gives the cost half of `Local L0E` | item 7 (composability) and charge-level claims are informal | **carry**. It is honest because §0.1 does not claim them and L-90 states the consequence |
| **L-91** | persistence only on L0C (`tsysC`); no L0E transition system | Very unlikely. The F-010 theorems are generic in the transition system; `tsysC` is ~400 lines of instantiation; L0E has the invariants (`E.never_reminted`, `C44.no_resurrectionG`). (g) waits on L-87 (N-5) | item 10 (failure semantics) for a challenge structure is structure-independent: FS-16 is a property of the core. Stage D results cite [MC, every transition system] + [MC on L0C] + [IA] | **carry**. Honest: FS-16's requirements are machine-independent, and a challenge structure cannot exercise MC-T26 differently from the visible ones. Recommended to close (cheap). §4.1's "blocking" flag on MC-T26 is superseded by D-6 and stated in §4.3.2 |
| L-92 | MC-T28(a), (b) invocation half on L0C | Unlikely | D4 content is informal | **carry** |
| L-93 | invocation vectors on L0C | No | illustrations only | **carry** |
| L-94 | Th-G (G1b), MC-T10c on L0 only | Possible but low: the port crosses M8-1. Stage C's non-vacuity is met on L0E by Th-NV (N-1) | G1b cited as [MC on L0] + [IA] | **carry** |
| L-95 | Th-NV up-to-veto reduction on L0C | No | — | **carry** |
| **L-96** | FS-12 under χ = nc not encoded; **unvalidated** | **Yes, this is the one real spec risk.** Every earlier FS-12 encoding found a defect, and nc is FS-12.9's **default** | items 8 and 9 (complexity, storage): any grade claim not stated for χ = coop is unvalidated; MC-T16 (blob non-vacuity) is open even for coop | **carry, only with E-5.** Freezing a text whose default cost regime is expected to change is honest only if Stage D is told to state χ = coop for every grade and to record nc results as unvalidated. If the user wants Stage D to judge cost under adversarial clients, **this item blocks** |
| **L-97** | FS-4.6/T-UPG undefined terms | Only for a logic upgrade | **None**: PROTOCOL's frozen-core rules forbid adding primitives or changing primitive semantics, so no Stage D construction may use an upgrade | **carry** (honest; FS-4.6 is outside the constructions Stage D permits) |
| **L-98** | MC-T13 (`S_tk`) open | No | `S_tk` is not a challenge | **carry** |
| L-99 | `workH_zf_indep` | No | none (K_map's puts mint nothing) | carry |
| L-100 | table residue | Possibly a `*_prio` vector refuting a §3 priority | a Stage D step touching one cites it; MC-T24 is conditional on `STR_prio` | carry |
| L-101 | checker blind to L0C names; (d′) by hand | No | — | carry (X-7 shows what it costs) |
| L-102 | should-targets | No | — | carry |

**Must close before freezing: no Lean item.** The text edits E-1 to E-9 must be applied. **Should close before Stage D starts:** L-89 (it upgrades every accommodation result at once), then L-91 and L-87 (cheap ports). **Blocks only if the user widens the purpose:** L-96 (for Stage D under χ = nc), L-97 (for logic upgrades).

### 6.3 PROTOCOL Stage C requirements

| Requirement | Met? | Evidence |
|---|---|---|
| Complete specification: structures, primitive operations, transition semantics, invariants, composition rules, extension contract, authority boundaries, permitted mechanisms | **Yes**, with one stated hole (FS-4.6's two undefined terms, L-97), in an extension path that Stage D may not use | FS-0 to FS-16 |
| Formal accommodation relation, non-vacuous (rules out F-001's unrestricted host) | **Yes, on L0E**: Th-NV (B-T11, `thnv_coreRL` at `L0E`; N-1) with `orb_fA`/`fA_recovers` shows `RegF f_A` is not accommodated for uncomputable A. MC-T10c (S_cl) additionally on L0 | B-T11, S-FA |
| Lean formalisation of the core definitions | **Yes** | Model-C4.5 parameterised (`C49`), `C48` evaluator, `C412.L0E` |
| At least one adversarial round survived, findings recorded | **Yes, after E-1 to E-9.** R11 found no core defect, one non-core defect (X-1) and two overstatements (X-2, X-3), all repairable by text edits | this file |
| Checker exits 0 under `--strict` | **Yes** (§0), and stays 0 after E-1 to E-3 | [Script] |

---

## 7. §0.0 count for this round

| Candidate attacked | Attacked by | Refuted, core semantics | Refuted, elsewhere | Overstatements narrowed without refutation |
|---|---|---|---|---|
| C-4.11 | R11 (freeze gate) | **0** | **1**: X-1 (rows claiming L0E checks they lack: C-2.1-STATE, C-14-STRICT, B-T3-r2; one T10-kind defect per round) | **2**: X-2 (allocator class in §0.1 claim 4 and D-2), X-3 (nc as default; MC-T16 under coop) |

X-4 to X-7 are not counted (status, preamble and process items). The core count series becomes 2, 1, 2, 0, 0, 0, 0, 0, 0, **0**: seven rounds without a core defect, five of them adversarial. The editor predicted 1 to 3 non-core defects, "most likely a row whose transfer under rule (d′) does not cover its whole check". The prediction holds: B-T3-r2 is exactly that.

---

## 8. Verdict

**FREEZE AFTER the listed minimal edits.** None needs Lean. Each edit is exact; edits E-1 to E-3 were applied to a scratch copy and pass `--strict` with exit 0.

**E-1 (X-1(a), C-2.1-STATE).** In the row, replace
`| enc: MC-T2b(b′) and MC-T4(d) (part B) | ENC-DONE | C-4.4 status: enc — C4.3: obligations MC-T2b(b′) (`invoke_setext`, `meta_setext`) and MC-T4(d) discharged |`
with
`| enc: MC-T2b(b′) and MC-T4(d) (part B) | ENC-DONE-L0 | ⟦R11 E-1⟧ **machine: L0C** for the invocation half of MC-T2b(b′) (B-T2b-b, YES-L0, L-87), by rule (f); MC-T4(d) (B-T4) and the meta-commit half (B-T2b-bm) are on L0E |`.
Add C-2.1-STATE to L-87's row list in §4.3.2.

**E-2 (X-1(b), C-14-STRICT).** Replace
`| part of `C43.P2.Acc` | as C-14-ACC (E-Alloc, both directions) | ENC-DONE | C4.3′: part of `Acc`. ⟦C-4.8: F19-1⟧ As C-14-ACC, now ENC-DONE |`
with
`| the conjunct `κ = .strict → SetEq (K.VKθ θ) (K.VS θ)` of `C412.M103.AccRLE` | as C-14-ACC (E-Alloc, both directions) | ENC-DONE-L0 | ⟦R11 E-2⟧ **machine: L0C** for E-Alloc, as C-14-ACC (L-89). C-4.11 cited `C43.P2.Acc`, the L0 machine's relation |`.
Add C-14-STRICT to L-89's row list in §4.3.2.

**E-3 (X-1(c), rule (d′) and B-T3-r2).** Make two replacements.
- In §4.0.1 rule (d′), replace the bullet
  `  - `C412.invoke_inadmissible_costSwap` (an `inadmissible` verdict);`
  with
  `  - `C412.invoke_inadmissible_costSwap` (an `inadmissible` verdict); `C412.invoke_costSwap_kind` (any invocation verdict other than `ok` or `veto`) ⟦R11 E-3⟧;`
  Make the same addition to D-5 in §1.00.3.
- In B-T3-r2, replace
  `` `C412.Cex.r2t1_blocked_repairedC`, `C412.Cex.ρF_reachableC` (meta-commits on `L0C`) with `C412.metaCommitRL_L0E` | CHECK | ⟦C-4.11: F-025⟧ rule (d′). Was CHECK-L0 ``
  with
  `` `C412.Cex.r2t1_blocked_repairedC`, `C412.Cex.ρF_reachableC` (three meta-commits and one `invoke L0C … = .sealed [7]`, on `L0C`) with `C412.metaCommitRL_L0E` and `C412.invoke_costSwap_kind` (a verdict other than ok or veto) | CHECK | ⟦C-4.11: F-025⟧ ⟦R11 E-3⟧ rule (d′). Was CHECK-L0 ``
  Do not backtick "ok"/"veto" in this cell: the checker reads them as ambiguous names.

**E-4 (X-2, §0.1 claim 4, the dishonesty clause, D-2).** Make three replacements.
- In §0.1 claim 4, replace "for every allocator of FS-0's class read on the machine," with "for every **state-based** allocator of FS-0's class read on the machine (`C411.AdmAllocC`; for history-dependent and randomised allocators the step to FS-14's quantifier, E-Alloc, is machine-checked on L0C only, L-89),".
- In "What would make the freeze dishonest", replace `without "for every allocator of FS-0's class read on the machine"` with `without "for every state-based allocator of FS-0's class read on the machine"`.
- In §1.00.3's D-2 bullet and in §4's M10-2 bullet, replace "is the faithful encoding of FS-0, not a choice" / "It is FS-0's faithful encoding, not a choice" with "is FS-0's class restricted to state-based allocators, read on the machine. Together with E-Alloc it is the faithful encoding of FS-0, not a choice; E-Alloc's obligation is machine-checked on L0C only (L-89)".

**E-5 (X-3, §0.1 "not claim" item 2 and L-96).** Make two additions.
- At the end of §0.1 "not claim" item 2, add: "χ = nc is FS-12.9's **default** regime, so a grade claim that does not say χ = coop is an nc claim. Stage D's complexity and storage evaluations (PROTOCOL items 8 and 9) rest on validated text only when stated for χ = coop. MC-T16, cost non-vacuity against the opaque `K_blob` encoding, is open for **both** regimes, so the cost model's teeth are shown only for slow failure (MC-T22(c))."
- In L-96, after "MC-T16, MC-T22(a-nc), (b), (c-nc) are open", add: "(MC-T16 for χ = coop too)". Before "**Consequence:**", add: "χ = nc is the default regime of FS-12.9."

**E-6 (X-4, §4.3.2).** Add one row:
`| (PART-B) | Part-A PART-B rows that are not signable because a named part-B row is not | C-7-DET (L-87); C-8 (L-88, L-90); C-9.2-THM (L-90); C-9.5 (L-90); C-10.2 (L-88, L-90); C-10.2-8 (L-91, L-92); C-15 (L-94 to L-97); C-16.3-D1 (L-91); C-16.7 (L-91, L-92) | Each inherits the limitations of its part-B rows; signability follows them |`

**E-7 (X-5, §5 preamble).** After "not as a construction failure.", add: "⟦R11⟧ L-87 to L-95 and L-101 are **evidence gaps**, not specification boundaries. A Stage D result whose obligation rests on one of them records that obligation as **informal** (PROTOCOL Stage D), citing the limitation. It is not recorded as a limitation of the candidate."

**E-8 (X-6, §4.0 hand-check paragraph; §0.1 claim 6).** Make two replacements.
- Replace "(17 rows)" with "(13 rows)". At the end of that bullet list, add: "C412 names that are on L0C despite the namespace (`C412.Cex.*C`, `C412.Resp.*`, `C412.Frozen.*`, `C412.Persist.*`) need the same hand check. R11 found B-T3-r2's invocation conjunct there (E-3)."
- In §0.1 claim 6, replace "Every Lean name the table cites exists" with "Every Lean name in the table's checked cells (before the Status column) exists".

**E-9 (recount after E-1 and E-2).**
- Part A: `ENC-DONE` 10 → **8**; `ENC-DONE-L0` 11 → **13**.
- "Signable now, on the L0E machine: 164 + 10 + 13 + 3 = 190 rows" → "164 + 8 + 13 + 3 = **188** rows".
- "Evidence not on L0E: 14 rows (`MATCH-L0` 3, `ENC-DONE-L0` 11 …)" → "**16** rows (`MATCH-L0` 3, `ENC-DONE-L0` 13 …)".
- §0.0 Net and §4.0's last paragraph: "190 of 270" → "188 of 270".
- End of part B: "219 rows with a signable token (174 in part A, 45 in part B) plus the 52 rows with an `-L0` token (14 + 38)" → "217 (172 + 45) plus 54 (16 + 38)". The total of 271 is unchanged.
- §1.00.4: the row "ENC-DONE → ENC-DONE-L0 | 8" becomes "| 10 |", adding C-2.1-STATE and C-14-STRICT.

**Optional, not required for the freeze:**
- close L-89, L-91 and L-87 in Lean before Stage D;
- harden the checker as in §5;
- fix N-3, N-4, N-6 and N-7.

**Why not DO NOT FREEZE.**
- The core text survived a seventh round with no core defect.
- No finding touches an admission rule, a transition, a result or an E₀ value.
- Every finding is in the evidence apparatus or the honesty summary, and is fixed by the text edits above.
- No carried Lean gap can force a change to the frozen text except L-96, and E-5 confines Stage D to the validated regime.

## 9. Table sign-off

**Signed with exceptions**, against the L0E machine, conditional on E-1 to E-3 and E-9.

Exceptions:
- **C-2.1-STATE** and **C-14-STRICT** are signed only as ENC-DONE-L0 (machine L0C; L-87, L-89).
- **B-T3-r2** is signed only with `C412.invoke_costSwap_kind` cited, and with rule (d′) extended to cover it.
- **C-12.5** keeps R9's exception (FS-12.5's block-level definitions are discharged per reference [IA]).
- The **nine PART-B rows** of E-6 are not signed; they follow their part-B rows.
- **B-T24** (and MC-T24's use in §0.1 claim 4) is signed only as conditional on `STR_prio` (S-TR, L-100), as the file already says.
- The FS-14 history forms of B-T12, B-T20, B-T23 and B-T24 are not signed (L-89).

Every other row carrying a signable token, and all of Appendix A.1 and A.2, is signed. Every row carrying a non-signable token is confirmed to be covered by the limitation its Note names. With E-6, that includes the PART-B rows.
