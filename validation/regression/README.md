# Regression cases

Under PROTOCOL Stage E, a challenge that has been disclosed becomes a regression case. A revised candidate must be re-run against it, but passing it does **not** count as independent validation. Only fresh sealed challenges count.

| Source set | Ids | Disclosed in | Independent results (frozen candidate) | Regression results against C-5.6 v1 | Regression results against C-6 v1 |
|---|---|---|---|---|---|
| Withheld v1 | C1–C9 | `validation/disclosed/withheld/challenges-v1.md` | `validation/results/round1/` (C-4.12 v1) | `validation/results/regression-C5/R1-C*.md`, `SUMMARY-round1.md` | `validation/results/regression-C6/R1-C*.md` |
| Blind invention v1 | B1–B6 (BI-1..BI-6) | `validation/disclosed/blind-invention/inventions-v1.md` | `validation/results/round1/` (C-4.12 v1) | `validation/results/regression-C5/R1-BI-*.md`, `SUMMARY-round1.md` | `regression-C6/R1-BI-*.md` |
| Withheld v2 persistence | A1–A5, B1–B4 (P-A1..P-B4) | `validation/disclosed/withheld/challenges-v2-persistence.md` | `validation/results/round2/` (C-4.12 v1) | `validation/results/regression-C5/R2-P-*.md`, `SUMMARY-round2.md` | `regression-C6/R2-P-*.md` |
| Blind invention v2 persistence | B2-1..B2-6 (PB2-1..PB2-6) | `validation/disclosed/blind-invention/inventions-v2-persistence.md` | `validation/results/round2/` (C-4.12 v1) | `validation/results/regression-C5/R2-PB2-*.md`, `SUMMARY-round2.md` | `regression-C6/R2-PB2-*.md` |
| Withheld v3 | C1–C12 (V3-C1..V3-C12) | `validation/disclosed/withheld/challenges-v3.md` | `validation/results/round3/` (C-5.6 v1) | — | `regression-C6/R3-V3-C*.md` |
| Blind invention v3 | I1–I8 (V3-I1..V3-I8) | `validation/disclosed/blind-invention/inventions-v3.md` | `validation/results/round3/` (C-5.6 v1) | — | `regression-C6/R3-V3-I*.md` |
| Withheld v4 | C1–C12 (V4-C1..V4-C12) | `validation/disclosed/withheld/challenges-v4.md` | `validation/results/round4/` (C-6 v1) | — | — (regression cases for the next candidate) |
| Blind invention v4 | I1–I8 (V4-I1..V4-I8) | `validation/disclosed/blind-invention/inventions-v4.md` | `validation/results/round4/` (C-6 v1) | — | — (regression cases for the next candidate) |

Failure analyses: `research/findings/F-027-stage-e-failure-analysis.md` (rounds 1–2, C-4.12) and `research/findings/F-028-stage-e-failure-analysis-C56.md` (round 3 and the regressions, C-5.6). Round 4 grading decisions: `research/findings/F-030-round4-grading-decisions.md` (C-6). C-6 regression summary and pre-registration: `validation/results/regression-C6/SUMMARY.md`, `validation/regression/C-6/PREDICTION.md`. The real-structure tests (`validation/real-structures/`) are also regression items from C-6 on.

Any candidate after C-6 must be re-run against all 70 cases above and the 4 real-structure tests. A fresh sealed set is needed before any further claim of independent validation.

Errors found in the challenge texts are recorded in the round summaries. They are not corrected in the disclosed files, which are byte copies of the sealed originals.
