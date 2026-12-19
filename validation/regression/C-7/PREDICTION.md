# C-7 pre-registration (C7-Pre), final

Candidate blob SHA-256: «to be filled at freeze»

- **Date:** 2026-12-19.
- **Subject:** `foundations/candidates/C-7-final.md`: frozen C-6 v1 plus text deltas Δ7-2 to Δ7-6 and limitation row L-148. Δ7-1 is withdrawn.
- **Supersedes** `PREDICTION-draft.md` and `PREDICTION-draft2.md`, both kept as history.
- **Rule:** committed no later than the freeze commit, so before round 5 is disclosed (PROTOCOL Stage C; P2 OPEN-7). **Not edited after its commit.** Misses and discrepancies go in the round's results.
- **Isolation:** the round-5 sealed sets were not read, listed or hashed. Part A names kinds of case only.
- **Labels:** [Hyp] prediction; [IA] informal argument.

**Basis [IA].** C-7-final adds **no mechanism**. FS-11.2, E, the logic, the evaluator, FS-12 and FS-14 are C-6 v1's. Every addition is a text correction, a limitation row, or (Gran), a deployment-declared assumption that no accommodation grade can use while L-117 stands. A limitation row records a consequence that frozen C-6 v1 already has, and changes nothing about it.

---

## Part A. Independent round (round 5)

**Headline prediction [Hyp]: every round-5 case grades the same on C-6 v1 and on C-7-final.** That covers the outcome category and every graded sub-item.

| Addition | Kinds of case it touches | Expected effect | What would count against it |
|---|---|---|---|
| L-141 (observer ordered output Ω(n log n)) | O(n) ordered-scan observer bounds | **None expected.** Such bounds are graded at least log n, as they would be on C-6 v1 | A grader meets an O(n) ordered-**observer** bound under FS-11.2's charges (the row would be false) |
| L-146 (operation returns not charged) | operations returning sequences or groupings | **None expected** | A grader charges `dec_o` under FS-12.6, or a grade differs between C-6 v1 and C-7-final because of it |
| L-142 (multi-owner) | composition items with mutually reading owners | **None expected.** Write authority is the headline (G-14); the strict reading is a sensitivity, not accommodated | A construction installs two mutually reading frozen extensions under separate owners and satisfies FS-14 |
| L-143 (counters under delayed classes) | `Int` tokens, versions or sequence numbers under weakened durability | **None expected** | Monotonicity of an `Int` counter across a discarding recovery is derived from D8′ or L-118 |
| L-144, K9 and RC-37 cells (Fix 96 kept) | state-preserving operations with Θ(log n) witnesses | **None expected.** A6-w fails for such a sub-item, as on C-6 v1 | Such an operation graded met under A6-w with Fix 96 in force |
| Δ7-6 (Gran) and the granularity reading | crash-specifying cases with sector-level tearing | **None expected.** FS-16 can state the tearing, but L-117 keeps it out of FS-14. **Route by which Stage D could test it: none** | (Gran) cannot state a case's tearing model, or a case's grade turns on a declared granularity |
| L-148 (`Str` by character vs A6-w) | operations that must inspect the characters of a text argument (lexing, parsing, validation) under a cost claim | **None expected.** Such a cost claim is graded unacceptable cost (A6-w fails by Θ(w_H)), as on C-6 v1 | A template lexes a `Str` argument by character within A6-w with a constant independent of `w_H`, under the strict `Str` reading (the row would be false) |
| R7-6 not adopted | every crash-specifying case | **None.** FS-16's crash kinds, classes, `delayed(δ)` and SC-1m decide no round-5 outcome (L-117) | An outcome that turns on FS-16's own commit classes |

**What would count against the headline:**
- any round-5 case, or graded sub-item, whose grade on C-7-final differs from its grade on C-6 v1. Examples: a case decided by a text delta, by a limitation row, by (Gran), or by the corrected K9/RC-37 reading of FS-12.5;
- a limitation row of C-7-final shown false by a construction (the falsifiers in the table above).

---

## Part B. Regression over the 74 earlier items

The 74 items are the 70 cases of `validation/regression/README.md` (rounds 1–4: R1 C1–C9, BI-1..BI-6; R2 P-A1..P-A5, P-B1..P-B4, PB2-1..PB2-6; V3-C1..C12, V3-I1..I8; V4-C1..C12, V4-I1..I8) and the 4 real-structure tests (RK, SQ, RZ, TP). Baselines: the C-6 verdicts (`validation/results/regression-C6/SUMMARY.md`) for the 54 earlier items, and the governing round-4 outcomes (F-030 §3) for the 20 v4 items, as tabulated in F-031 §2.

**Prediction [Hyp]: all 74 items keep their baseline verdicts.** There are 0 case-outcome changes and 0 graded sub-item changes. **Miss if** any of the 74 changes verdict or graded sub-item.

The items where a text addition is cited (records only; no change predicted):

| Item | Baseline | Note |
|---|---|---|
| V4-C12 | unacceptable cost (F-030) | **Unchanged** (Δ7-1 withdrawn). Its cause is now recorded as several construction gaps plus two foundation limits, L-141 and L-148 (C-7-final §0.5). The C7-Show grades are regression evidence only |
| V4-C3, V4-C4 | unacceptable cost | unchanged; the `sort` charge cause is L-141 |
| P-A5 | unacceptable cost (G-6) | unchanged; the proof-generation sub-item is L-144 |
| P-B1 | informal | unchanged; D_T with SA is stated as FA-2 at sector granularity under (Gran) |
| V4-I6, V4-I7, V4-I3 | informal; ill-posed; ill-posed | unchanged; the strict-reading sensitivities cite L-142 |
| V4-C7 | ill-posed | unchanged; the counter observation cites L-143 |
