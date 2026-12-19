# F-030: Round 4 (frozen C-6 v1) grading decisions

- **Status:** Engineering decisions by the orchestrator, 2026-12-19. They decide the questions Q-1..Q-9 raised by the independent strictness audit of round 4 (`research/reviews/round4-audit-part1.md`, `round4-audit-part2.md`).
- **Scope:** the 20 round-4 results in `validation/results/round4/`. The result files are kept as the graders wrote them. The governing outcomes are those in §3 and in `validation/results/round4/SUMMARY.md`.
- **Why this was needed.** The graders recorded 0 / 14 / 1 / 0 / 5 (machine-checked / informal / unacceptable cost / not accommodated / ill-posed). The audit found 9 grades too lenient (7 in part 1, I5 and I7 in part 2) and 2 too harsh, so 11 of 20 grades changed. [Corrected 2026-12-19 after F-031; the first version said "7 too lenient", omitting part 2's two.] In most of the lenient cases, the grader read a protocol rule as permitting something it forbids (G-5, L-136), or left out a cost the base charges (sequence decoders). The orchestrator had flagged the run of informal grades for C1–C6 before the audit.

## 1. Decisions

| Q | Question | Decision | Basis |
|---|---|---|---|
| **Q-1** | When a required guarantee is literally false: defect or ill-posed? | **Adopt the audit's sharpened test** (part 2 §1). It is a *challenge defect* (grade the repaired challenge) if the repair is (a) evident from the text, (b) consistent with every example and the self-check, and (c) keeps every guarantee the challenge promises a client. Otherwise it is *Challenge ill-posed* | PROTOCOL: ill-posed means "contradictory or unsatisfiable". F-028 V3-C4 precedent: a scope slip is a defect. The test separates I1/I8 (repairable) from C7/C8/I2/I3/I5/I7 (no repair keeps every promise) |
| **Q-2** | C1's lookup row: conditional? | **Yes**, it is marked conditional on the pruning reading. No grade change | Audit part 1 |
| **Q-3** | Are page capacity (C1) and sectors per page (C5) G-5 parameters? | **Yes. G-5 is applied as written**: a bound stated without the parameter must hold with a constant independent of it | PROTOCOL G-5 (lines 187–191). The graders cited G-5 for the opposite |
| **Q-4** | Widen G-1's exception to expected-cost bounds of randomised structures (C10)? | **No.** The exception covers accuracy bounds over an idealised hash, not cost bounds | G-1; F-028 D-1 |
| **Q-5** | Clarify L-136 for an index inside one page (C2)? | **Not retroactively.** C-6 v1 is frozen and L-136 reads as written ("otherwise the grade does not stand"). C2 is graded under it. The clarification is recorded for the next candidate (U-35) | Frozen text; G-rules non-retroactive |
| **Q-6** | Must composition challenges use separately registered owners? | **No, for round 4.** The challenges' formal ownership statements (I6/I7 T3 and obligation 3) are about write authority, and the audit found that reading textually supported. The impossibility of two mutually reading frozen owners (FS-6 H2/MO3) is **recorded as a C-6 limitation for the next candidate** (§4) | Audit part 2; strict-headline rule applies only where the text does not support the reading |
| **Q-7** | May an S-level count meet a synchronous-write bound when the template's own commit persists more? | **No** (G-6, criterion 13): the construction's own storage I/O is reported separately and cannot be hidden behind an S-level count. *Moot for round 4*: it bites only if I5 were gradable | G-6; C6-G1's T-H sentence |
| **Q-8** | May a G-1(b) work theorem sidestep a failing FS-12.9 `space_H` when no space bound is stated? | **Yes, when the challenge states no space bound**: there is then no space requirement to miss. If the challenge states one, it must be met. *Moot for round 4* | Graded on the challenge's stated bounds |
| **Q-9** | I7's obligation 5: detection at the moment of loss, or until restore? | **Until restore** (the audit's persistence reading). "Is cleared once the restore…" does not support "only at the moment"; the strict reading is the headline | Strict-headline rule |

## 2. Disputes decided

| Id | As graded | Governing outcome | Deciding item |
|---|---|---|---|
| V4-C1 | informal | **Accommodated at unacceptable cost** | Q-3 (vacuum O(C·pages + entries) against a bound without C) |
| V4-C2 | informal | **Accommodated at unacceptable cost** (get page-read bound not expressible) | Q-5: L-136 as written; challenge declares nothing memory-resident (C6-G1 (b)) |
| V4-C3 | informal | **Accommodated at unacceptable cost** | Audit: read_committed fetch bound missed (skip links over markers would meet it; not built), and the `sort` decoder's Θ(r log r) |
| V4-C4 | informal | **Accommodated at unacceptable cost** | Audit: range read's `sort` decoder Θ(m log m) against O(log n + m), and pending clears walked but not returned |
| V4-C5 | informal | **Accommodated at unacceptable cost** | Q-3 (recovery O(S) per slot and page) |
| V4-C8 | informal | **Challenge ill-posed** | Q-1: G1 false under gid reuse, which the challenge allows; the only repair adds an error the challenge does not list (fails (c)). Graded like C7 |
| V4-C10 | informal | **Accommodated at unacceptable cost** (expected bound not expressed) | Q-4 |
| V4-I1 | ill-posed | **Accommodated (informal)**, defect recorded | Q-1: missing "for x ∈ E" |
| V4-I5 | informal | **Challenge ill-posed** | Q-1: reading (i) fails (c); garbage can be acknowledged, contradicting the challenge's own "garbage cannot be accepted" [IA, audit part 2] |
| V4-I7 | informal | **Challenge ill-posed** | Q-9 then Q-1: obligation 5 unsatisfiable for the challenge's length-only check |
| V4-I8 | ill-posed | **Accommodated (informal)**, defect recorded | Q-1: add (l, r) to the token, which passes (a)–(c) |

Also recorded: I3's conditional "informal" under repair would be unacceptable cost (LET-Σ over the whole log; K4 is ledger). Its headline stays ill-posed.

## 3. Governing totals, round 4

| Outcome | Withheld (12) | Inventions (8) | All (20) |
|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 |
| Accommodated (informal) | 3 (C6, C9, C11) | 4 (I1, I4, I6, I8) | **7** |
| Accommodated at unacceptable cost | 7 (C1, C2, C3, C4, C5, C10, C12) | 0 | **7** |
| Not accommodated | 0 | 0 | **0** |
| Challenge ill-posed | 2 (C7, C8) | 4 (I2, I3, I5, I7) | **6** |

As graded: 0 / 14 / 1 / 0 / 5. For comparison, round 3 on C-5.6 after F-028 (machine-checked / informal / unacceptable cost / construction failure / inherent / ill-posed): 0 / 7 / 7 / 0 / 4 / 2. Round 4 has no "not accommodated (inherent)" case, against 4 in round 3, but more ill-posed challenges.

## 4. Findings for the next candidate [Emp / IA]

1. **No machine-checked case on the C-6 machine.** Every round-4 Lean file is a challenge-level model, apart from three queries of I6 on the C-6 evaluator. An eight-row read query exceeded 3 GB. The evaluator's cost is a practical barrier to template-level machine checking.
2. **Ordered output costs n log n.** Every sequence-valued output of n items is charged Ω(n log n) by the `seq`/`sort` decoders (C-4.12 FS-11.2), even when the data is already in order. No limitation row records this. It decides C3, C4 and C12. This is the largest single cost cause of the round.
3. **G-5 parameter uniformity** (C1, C5): templates whose cost grows with page capacity or sector count fail bounds stated without them.
4. **L-136 / C6-G1 coverage** (C2): the probe count needs index state declared memory-resident, and real challenges rarely say so. The within-page case is unresolved (U-35).
5. **Randomness** (C10): expected-cost bounds of randomised structures cannot be expressed.
6. **Multi-owner composition** (I3, I6, I7): two frozen owners whose programs read each other's heads cannot both be installed (FS-6 H2/MO3). There is no FS-14 relation for several owners.
7. **Integer counters under delayed classes** (C7): D8′ protects only Idents, so an integer token counter can regress after a crash.
8. **S-level crash** (L-117) was used by every crash-specifying case (C5, C6, C11, I5). It decided no grade, but it means C-6's own crash model and commit classes were not exercised by the round.
9. **Challenge quality.** 6 of 20 items are ill-posed and 2 more carry recorded defects. The sealing agents' self-checks did not catch them.

## 5. What this does not change

- The frozen C-6 v1 text is unchanged.
- The result files stand as written. This document and the summary govern the outcomes.
- The pre-registered regression (`validation/regression/C-6/PREDICTION.md`) is unaffected; it concerns the 50 disclosed cases and the 4 real-structure tests.
