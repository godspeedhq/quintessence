# Round 5 summary (frozen C-7 v1)

**Status:** governing grades of round 5, the last validation round under the orchestrator's plan. Candidate: frozen C-7 v1 (`foundations/frozen/C-7-v1/C-7.md`, SHA-256 `4b2d3185…853c`, tag `freeze/C-7-v1`). Sets: v5, sealed at `be361f2` before any C-7 text and disclosed at `b7b1dba` after the freeze.

**P3.** No case of round 5 is graded "Accommodated (machine-checked)". This is the shortfall named in P3-2 (items 1–9): the bounded A0–A6 checker does not check:
- A1(i), A1(iii), A1(iv), A3(c), T1 or T2;
- A0 for all allocators, or all commits;
- unbounded runs;
- A6 against a challenge reference.

Its arguments are enumerated, and its encodings were written by the checker's author.

**Isolation.** The limits of PROTOCOL's isolation table apply:
- the sealed files shared a file system with the agents;
- the hash proves the files were not altered, not that they were never read;
- the models' prior knowledge of established structures is not removed.

## Process (PROTOCOL Stage D as amended by P2)

1. **Builders.** Four builder agents (A–D) presented the templates and claimed grades (`build/`).
2. **Graders.** Four other agents graded them using the full checklist (`V5-*.md`, `grader-scripts/`). They changed 11 of the 20 builder claims, all towards severity.
3. **Consistency pass by rule.** One reviewer checked all 20 grades (`CONSISTENCY.md`) and found 14 inconsistencies. One case, C5, went back to its grader and was re-graded.
4. **Independent audit.** An agent who built no case and drafted no part of C-7 audited every grade (`research/reviews/round5-audit.md`):
   - all counterexamples were re-run;
   - 2 headers changed (C5 and C7's qualifier) and 1 sensitivity (C12);
   - no grade was found too harsh;
   - it produced a Q-list of 12 questions.
5. **Orchestrator decisions.** `research/findings/F-032-round5-grading-decisions.md` adopts the audit's recommended answers.

## Governing grades (strict headline)

| Case | Grade | Cause |
|---|---|---|
| V5-C1 ext4 JBD2 | Not accommodated (construction failure) | CG: the recovery guard accepts a witness that names a revoked copy (counterexample on the item's own example) |
| V5-C2 md RAID-1 bitmap | Accommodated at unacceptable cost | FL: Δ-K8 delete probes and L-136; PR: G-11 |
| V5-C3 ClickHouse MergeTree | Accommodated at unacceptable cost | FL: no counting decoder (one probe per distinct key); PR: G-11, G-15 |
| V5-C4 ZooKeeper | Not accommodated (construction failure) | CG: `multi` has no session column |
| V5-C5 Roaring bitmap | Not accommodated (construction failure) | CG: R-DOM, since `Nat` is not referenced (`to_list` returns 3 of 11 elements). Fixed-template sensitivity: unacceptable cost, FL (no bitwise operations, Θ(w)) |
| V5-C6 flash translation layer | Not accommodated (construction failure) | CG: GC victim rule and `recover` |
| V5-C7 extendible hashing | Accommodated at unacceptable cost | FL and PR: undeclared directory and index (L-136, G-15); G-11 → G-6 |
| V5-C8 wavelet tree | Accommodated at unacceptable cost | FL: whole-cell space charge against a succinct space bound |
| V5-C9 fully persistent array | Not accommodated (construction failure) | CG: witness cap (`new(n)` refused from n = 17 at c = 64) |
| V5-C10 lazy segment tree | Not accommodated (construction failure) | CG: witness cap with unbounded Int node values |
| V5-C11 transactional outbox | Not accommodated (inherent) | FL: no multi-owner accommodation (L-142, R7-4); also no read confidentiality (C-4.12 L-2) |
| V5-C12 orchestrated saga | Not accommodated (inherent) | FL: L-142, R7-4 |
| V5-I1 gap-bounded coverage set | Not accommodated (construction failure) | CG: R-DOM, since the sentinels are not in D (refuses 955 of 1,506 valid inputs) |
| V5-I2 rollback-evident stamped map | Not accommodated (construction failure) | CG: witness checks name `WIT` in constraints, so a forged map passes |
| V5-I3 burn-on-open envelopes | Not accommodated (construction failure) | CG: a refused `destroy` leaves the clock unchanged |
| V5-I4 refit-continuity assemblies | Accommodated at unacceptable cost | FL: L-141 (`seq` decoder Θ(ℓ log ℓ)) |
| V5-I5 coupled lending buckets | Not accommodated (inherent) | FL: `tick` writes two owners' frozen heads (MO3, H2) |
| V5-I6 cross-owner pinned catalog | Not accommodated (inherent) | FL: L-142, R7-4 |
| V5-I7 unit-marked co-owned register | Accommodated (informal) | — |
| V5-I8 lead-locked ascending bid book | Accommodated (informal) | — |

**Totals** (machine-checked / informal / unacceptable cost / inherent / construction failure / ill-posed):

| Set | Totals |
|---|---|
| All 20 | **0 / 2 / 5 / 4 / 9 / 0** |
| Withheld 12 | 0 / 0 / 4 / 2 / 6 / 0 |
| Inventions 8 | 0 / 2 / 1 / 2 / 3 / 0 |

## Pre-registration (`validation/regression/C-7/PREDICTION.md`, `d2ee098`)

**The prediction held** [Emp]. It said every round-5 case would grade the same on C-6 v1 and on C-7. All 20 results answer "same on C-6 v1: yes", and the audit confirmed this. No case was decided by a C-7 text delta or limitation row.

## What round 5 shows (detailed analysis: final report)

1. **Challenge quality improved.** 0 of 20 cases were ill-posed (round 4: 6 of 20). The P2 sealing self-checks (bounded Python models) are the change that explains this [IA]. Four challenge defects were repaired under G-9; all were slips.
2. **Builders were optimistic, and separating graders from builders caught it.**
   - Graders changed 11 of 20 claims, all towards severity. The audit added one more change (C5, via the consistency pass) and found no grade too harsh.
   - 7 of the 9 construction failures rest on executable counterexamples.
3. **Semantic accommodation is lower than in round 4.**
   - 7 of 20 cases are accommodated in meaning (2 informal plus 5 at unacceptable cost), against 14 of 14 well-posed in round 4. *[Correction 2026-12-19: this line first said "11 of 20", an orchestrator arithmetic error found by the final-report analyst; the totals above give 7.]*
   - 9 of 20 fail on construction gaps, each with a fix argued but not graded (G-2).
   - 4 of 20 fail inherently, all for the same reason: no multi-owner composition.
4. **Cost-faithfulness is lower.** 2 of 20 cases are cost-faithful (round 4: 7 of 14 well-posed). The cost failures name foundation limits:
   - ordered output costs n log n (L-141);
   - no bitwise operations;
   - whole-cell space;
   - no counting decoder;
   - Δ-K8 delete probes;
   - undeclared memory-resident state.
5. **C-7 text defects confirmed** (frozen text is not edited):
   - L-142's "or at client level";
   - C-6 line 521 and L-114 omit "in formulas that reference it";
   - six missing limitation rows (audit §4).
