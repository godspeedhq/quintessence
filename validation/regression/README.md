# Regression cases

Under PROTOCOL Stage E, a challenge that has been disclosed becomes a regression case. A revised candidate must be re-run against it, but passing it does **not** count as independent validation. Only fresh sealed challenges count.

| Source set | Ids | Disclosed in | Results against C-4.12 v1 |
|---|---|---|---|
| Withheld v1 | C1–C9 | `validation/disclosed/withheld/challenges-v1.md` | `validation/results/round1/` |
| Blind invention v1 | B1–B6 (BI-1..BI-6) | `validation/disclosed/blind-invention/inventions-v1.md` | `validation/results/round1/` |
| Withheld v2 persistence | A1–A5, B1–B4 (P-A1..P-B4) | `validation/disclosed/withheld/challenges-v2-persistence.md` | `validation/results/round2/` |
| Blind invention v2 persistence | B2-1..B2-6 (PB2-1..PB2-6) | `validation/disclosed/blind-invention/inventions-v2-persistence.md` | `validation/results/round2/` |

Failure analysis: `research/findings/F-027-stage-e-failure-analysis.md`.

Errors found in the challenge texts are recorded in the round summaries. They are not corrected in the disclosed files, which are byte copies of the sealed originals.
