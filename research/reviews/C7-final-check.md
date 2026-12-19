# C-7-final: final check before freeze

Checker: independent. I drafted no part of C-7, C-7.1, C-7-final or P3, and I reviewed C-7.1 (`C7.1-final-check.md`) and P3 (`P3-amendment-review.md`).

Objects, all at HEAD `d2ee098`:
- `foundations/candidates/C-7-final.md` (committed-blob SHA-256 `4b2d3185f5412592fdea41970371e97a36960a4f695860345d6b89773953853c`, computed with `git show HEAD:… | sha256sum`);
- `formal/lean/Quintessence/C7/FAITH7-final.md`;
- `validation/regression/C-7/PREDICTION.md`.

References:
- `validation/results/C7-show/V4-C12-T7b-grade.md` (T7b-grade);
- C-7.1 at `9d67c3b`;
- frozen C-6 v1, C-5.6 v1 and C-4.12 v1;
- `validation/amendments/P3.md` (`8e2990c`);
- PROTOCOL Stage C.

Constraints: `quintessence-sealed` was not touched. Only this file was written. Nothing was committed or pushed. No Lean run was needed, because nothing claims a Lean artefact.

## 1. Δ7-1 traces

A grep of C-7-final for `Δ7-1|L-145|L-147|U-36|U-37|Charge7|C71|MC-C71|Dense|dense` returns lines 3, 9, 42, 45, 47, 72, 81–91, 109, 115, 117, 183, 201 and 209. Every hit is one of the following:
- a withdrawal record (§0.0 numbering table, §0.4, §7 "Withdrawn", §8);
- the ledger row R7-1, which keeps the evidence for reuse and claims nothing;
- the label statement "C-7-final claims no machine-checked result of its own";
- the dispositions in §0.6, which mark the Δ7-1 findings as moot;
- L-141's closing pointer "proposed and withdrawn (§0.4; ledger R7-1)".

The normative text claims nothing that depends on Δ7-1:
- §0.0 says explicitly "FS-11.2 is unchanged".
- §0.2 lists no Δ7-1.
- §3 records Forcing as met by withdrawal.
- No `[MC-C71]` label remains.
- FAITH7-final cites no Lean name, and it states that `Charge7.lean` and `Charge71.lean` are not claimed.

The §0.4 record matches its sources:
- IG §0: "Not accommodated (construction failure)", the `scale` witness check;
- T7b-grade §0 and §7: "Δ7-1 not shown";
- agent-log rows 190–193.

**(1): met.**

## 2. Byte checks and verbatim carry-over (script)

| Check | Result |
|---|---|
| Δ7-5(b) K9 old cell, a suffix of C-6 line 338 | exact |
| Δ7-5(c) RC-37 old cell, equal to C-6 line 1136 | exact |
| Δ7-6 line-656 old item, in C-6 line 656 | exact |
| Δ7-3 to Δ7-6 (from `### Δ7-3` to the next `---`), C-7-final against `git show 9d67c3b:foundations/candidates/C-7.1.md` | **identical**, line for line |
| L-146 row | identical |
| Δ7-2 heading | differs only by the added "; L-141 unconditional after the withdrawal of Δ7-1" |
| L-141 | reworded, as intended. The new body is correct: FS-11.2's `seq(pos)` row charges `‖R‖_u + \|R\|·⌈log₂(\|R\|+1)⌉ + 1` (C-4.12 line 1193), and `sort(col)` charges "as `seq`" (line 1194), whatever the positions are |

The earlier line-number corrections are carried: line 1177 is noted at line 157, and the FA-2 list is 529/607/609/656/1363. The C-5.6 line 808/819 citation went with Δ7-1(c).

**(2): met.**

## 3. L-148 against T7b-grade I-1

L-148 matches T7b-grade §1, steps 1–6:
- no character access in Β₅ (C-5.6 L-12, line 1733: no substring, `Str → Int` or `Int → Str`);
- observers have no witness (L-105, line 1736);
- static tables give bounded pieces, so the witness is Ω(ℓ);
- the budget is `c·(cells(ā) + wlive_R + 1)` (C-4.12 line 1349), which is Θ(ℓ/w_H);
- the excess is therefore Θ(w_H);
- `w_H` grows with the run (C-4.12 L-14, line 2622);
- G-5 forbids a per-word-size template;
- the `Seq(Int)` route needs a reading the case text supports (G-13).

The citations in the [Text] note are right. L-148 correctly confines itself to operations, since observers cannot read characters at all. Its [IA] label is honest.

Two citation nits, neither blocking:
- the packed size `1 + ⌊8ℓ/w_H⌋` is FS-1.4 (C-4.12 line 710), not L-27;
- `w_ρ ≥ log₂ T_R` comes from FS-12.3's definition (C-4.12 line 1241). L-14 only says that `w_ρ` grows.

**(3): met.**

## 4. PREDICTION.md against Stage C

| Requirement | State |
|---|---|
| A row for each addition: kinds of case, expected effect or explicit "None expected", counter-result | **met**. L-141, L-146, L-142, L-143, L-144/K9/RC-37, Δ7-6 (Gran) and L-148 each have a row, and so does the non-adoption of R7-6. All say "None expected", which is consistent with a text-only candidate |
| Falsifiers are real | **yes** for the rows below. Δ7-6's falsifier is near vacuous, which is honest given "Route … none" |
| Committed no later than the freeze commit, and before disclosure | **met** (`d2ee098`; round 5 is not disclosed) |
| Not edited after its commit | **at risk**: see B-2 |

Rows with real falsifiers:
- L-141 and L-148: a construction meeting the bound would show the row false.
- L-142: a separately owned mutual installation.
- L-143: monotonicity derived from D8′.
- L-144: A6-w met with Fix 96 in force.
- The headline (Part A): any grade differing between C-6 v1 and C-7-final.
- Part B: any of the 74 changing its verdict or a graded sub-item. The count 15 + 15 + 20 + 20 + 4 = 74 checks.

**(4): met in content; one procedural blocker (B-2).**

## 5. Stage C conditions (under P2 and P3)

| Condition | State |
|---|---|
| Complete specification, including permitted mechanisms | **met** by reference: C-6 v1 plus text deltas. No mechanism is added, and FS-11.2 is unchanged |
| Non-vacuous accommodation relation | **met**, inherited unchanged |
| Lean formalisation of core definitions | **met**, inherited: the C6 model and FAITH6. Nothing new needs formalising |
| Adversarial review survived, findings recorded | **met**: R17-C7, the C-7.1 final check and this check. The text kept here is C-7.1's reviewed text, minus Δ7-1, plus L-148 and the reworded L-141, both checked above |
| Faithfulness table, `check_table.py --strict` exit 0 | **met**. I re-ran both: FAITH7-final exit 0 and C-7-final exit 0, with 0 claiming rows each. FAITH7-final's counts (7 rows; 7 NOT-MODELLED; 1 inherited plus 6) are right |
| Forcing status; provisional additions shown or withdrawn | **met**: everything is text, and Δ7-1 is withdrawn |
| Pre-registration | **met** in content, subject to B-2 |
| Evaluator benchmark | **met** under P3-4 (subject to B-1) |
| A0–A6 checker | **met under P3** (shortfall named, P3-3 ban), subject to B-1 |

## 6. Blocking items

- **B-1. P3's scope names C-7.1, not C-7-final.**
  - Where it shows: P3's status line and P3-5 ("the C-7.1 freeze entry"), and the PROTOCOL status line ("the C-7.1 freeze proceeds").
  - Why it blocks: PROTOCOL says "There is no other waiver", so the candidate actually being frozen must be covered by name.
  - Why nothing else is needed: P3's grounds do not depend on Δ7-1. E₇ = E₆, the benchmark and the checker templates are unchanged, and I drafted no part of C-7-final.
  - **Fix:** in the freeze entry in `validation/commitments.md` (and, if wanted, the PROTOCOL status line), record [Eng, orch.] that "P3's 'C-7.1' covers C-7-final, which is C-7.1 with Δ7-1 withdrawn (agent-log row 193)", next to the P3-3 ban and the P3-2 shortfall that P3-5 already requires there.
- **B-2. The blob-SHA placeholder in PREDICTION.md.**
  - The problem: PREDICTION.md was committed with "Candidate blob SHA-256: «to be filled at freeze»". Filling it in would edit a committed pre-registration, which Stage C forbids ("not edited after its commit").
  - **Fix (preferred):** leave PREDICTION.md byte-unchanged, and record in the freeze entry of `commitments.md` that PREDICTION.md (`d2ee098`) pre-registers `C-7-final.md` with committed-blob SHA-256 `4b2d3185f5412592fdea41970371e97a36960a4f695860345d6b89773953853c`. The placeholder is then explained there.
  - Alternative: an explicit orchestrator ruling [Eng] that filling that single line in the freeze commit is permitted.
  - Either way, **do not edit C-7-final.md** before the freeze copy, or the pre-registered blob changes. The frozen copy must hash to the value above.

## 7. Non-blocking nits

These should not be fixed in place: fixing them would change the pre-registered blob (B-2). Record them, or leave them for a later revision.
- Line 117: L-141's row ends `| Def ||`, which has a stray empty cell.
- Lines 174–177: two consecutive `---` separators, where §2 was removed.
- L-148: add FS-1.4 (C-4.12 line 710) and FS-12.3 (line 1241) to its citations (§3).
- §0.0 still cites "C-6 §0.0, lines 105–139". §0.0 is lines 107–138.

## Verdict

**Not ready to freeze until B-1 and B-2 are resolved.** Both are recording steps in the freeze entry of `validation/commitments.md`, and neither needs a change to C-7-final.md, FAITH7-final.md or PREDICTION.md. Once both are recorded: **ready to freeze.**
