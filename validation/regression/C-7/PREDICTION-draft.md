# C-7 pre-registration: DRAFT (C7-Pre)

- **Date:** 2026-12-19. **Draft by the C-7 drafter; not committed; not final.** The final file is `validation/regression/C-7/PREDICTION.md`. It must name the committed-blob SHA-256 of the final C-7 text and be committed no later than the freeze commit (PROTOCOL Stage C, P2 OPEN-7). After that commit it is not edited, and misses go in the round's results.
- **Subject:** `foundations/candidates/C-7.md` draft 1 (Δ7-1 to Δ7-6).
- **Isolation:** the round-5 sealed sets were not read, listed or hashed. Part A predicts **kinds** of sealed case, not named cases.
- **Labels:** [Hyp] prediction; [IA] informal argument; [MC-C7] as in C-7.
- **Scope:** Part A is the independent round (round 5). Part B is the regression over the 74 earlier items: rounds 1–4 (70 cases, `validation/regression/README.md`) and the 4 real-structure tests (RK, SQ, RZ, TP).

---

## Part A. Independent round: per delta

| Δ | Kinds of sealed case it is expected to decide | Outcome it should move, and why | What would count against it |
|---|---|---|---|
| **Δ7-1** dense `seq` | A case with an **O(n), or O(m) per range, bound on an ordered enumeration**, where the template maintains order (a position head or an order structure, X-ORD) and the query emits positions `0..m−1` | That bound moves from **unacceptable cost (grade log n)** to **met**, and the case moves to informal **if that bound was its only miss** [Hyp]. Why: the decoder charge falls from `‖R‖ + n·⌈log₂(n+1)⌉ + 1` to `‖R‖ + n + 1` (`C7.decCharge7_seq_dense`), and nothing else changes (`C7.evCharges7_rel`) | (1) A sealed ordered-output bound whose template can only produce **non-dense** positions within budget (gaps after deletes, ranges that do not start at 0, multiplicities). It is then still graded log n, which shows Δ7-1's scope too narrow (L-141 governs). (2) A grader finds dense positions computable only at a cost of Ω(n log n) or more in E, so that Δ7-1 never applies. (3) **Any** grade that is met on C-6's rules becoming unmet under C-7's. This is excluded by `C7.gradeCoop7_of_gradeCoop6` and `C7.gradeNc7_of_gradeNc6` [MC-C7], so it would show a text/model mismatch. (4) A grader shows a template that obtains an O(n) sort of **arbitrary** keys through Δ7-1 (contradicts the "no hidden sort" [IA]) |
| **Δ7-2** L-141 | Cases with `sort(col)` output, LET-CAT ordering, or non-dense `seq` | **None expected** (a limitation row changes no outcome). It predicts that such bounds are graded Θ(n log n) in decoder charge | A grader meets an O(n) ordered-output bound through `sort`, LET-CAT or non-dense `seq` under FS-11.2's charges (the row would be false) |
| **Δ7-3** L-142 | Composition items whose owners read each other's heads | **None expected.** The headline is write authority (P2 OPEN-8 / G-14); the strict reading is reported as a sensitivity, and it is **not accommodated** under L-142 | A construction that installs two mutually reading frozen extensions under separate owners and satisfies FS-14 (the row would be false) |
| **Δ7-4** L-143 | Cases with integer tokens, sequence numbers or versions under a weakened durability class | **None expected.** The template must declare the counter `durable` or use Idents | A grader derives monotonicity of an `Int` counter across a discarding recovery from D8′ or L-118 (the row would be false) |
| **Δ7-5** L-144 and the K9 cell | State-preserving operations with Θ(log n) witnesses (proof generation, path extraction) | **None expected** for outcomes. It predicts **A6-w fails** for such an operation, which is graded unacceptable cost for that sub-item unless G-6 or another rule already decides it | Such an operation graded **met** under A6-w with Fix 96 in force. The K9 correction predicts nothing |
| **Δ7-6** FA-2 / FA-2T at a declared granularity | Crash-specifying cases with sector-level tearing | **None expected.** L-117 stands (R7-6 not adopted), so a crash-specifying S is still accommodated with the crash as an S-level environment operation. FS-16 text can **state** per-sector tearing, but no grade can use it. **Route by which Stage D could test it: none in C-7** | A grader finds that per-sector tearing cannot be declared under Δ7-6's reading |
| (R7-6 not adopted) | Every crash-specifying case | **None.** FS-16's crash kinds, classes, `delayed(δ)` and SC-1m cannot decide any round-5 outcome (L-117) | A round-5 outcome that turns on FS-16's own commit classes (that would contradict L-117) |

**Net prediction for round 5** [Hyp]. At most the cases of Δ7-1's kind move, each from unacceptable cost to informal, and only where the ordered bound is the sole miss. Every other outcome equals what C-6 v1 would receive.

---

## Part B. Regression over the 74 earlier items

Baselines: C-6 verdicts (`validation/results/regression-C6/SUMMARY.md`, 54 items) and round-4 governing outcomes (`research/findings/F-030-round4-grading-decisions.md` §3, 20 items), as tabulated in F-031 §2.

### B.1 Rows that C-7 could touch

| # | Item | Baseline | C-7 prediction | Attribution | Conf. | Miss if |
|---|---|---|---|---|---|---|
| 1 | **V4-C12** | unacceptable cost; sole cause the `seq(pos)` decoder (F-031 §3) | **[Hyp] Accommodated (informal)**, *conditional on C7-Show*: the `orderBy*` walk emits dense positions, so obs_H = O(n) | Δ7-1 | medium | the independent grade (C7-Show) finds the positions non-dense and not cheaply renumberable, or finds another unmet bound. In that case Δ7-1 is withdrawn under F2, and the row reverts to "unacceptable cost, unchanged" |
| 2 | V4-C3 | unacceptable cost (CG + FL; the FL cause is `sort`) | **[Hyp] unchanged**: Δ7-1 does not touch `sort`, and the CG cause (skip links unbuilt) suffices alone | none | high | changes |
| 3 | V4-C4 | unacceptable cost (FL + CG; range read via `sort`) | **[Hyp] unchanged**, for the same reasons. A rebuilt range read with dense range positions would also need the unbuilt path-copied tree | none | high | changes |
| 4 | P-A5 (sub-item: proof generation) | worse on C-6 than on C-5.6 (Fix 96; F-031 §4) | **[Hyp] unchanged (still worse than C-5.6)**: Fix 96 kept, now recorded as L-144; the case stays unacceptable cost by G-6 | Δ7-5 (text) | high | the sub-item is graded met, or the case outcome changes |
| 5 | P-B2 per-sector tearing note; round-2 tearing cases (PB2-*) | "fits FA-2 or FA-2T only informally" (`regression-C6/SUMMARY.md` line 41) | **[Hyp]** stated as FA-2 at sector granularity (Δ7-6); outcomes unchanged | Δ7-6 (text) | high | an outcome changes |
| 6 | V4-I6, V4-I7, V4-I3 (strict-reading sensitivities) | I6 informal (Q-6), I7 and I3 ill-posed | **[Hyp] unchanged**; the strict-reading sensitivity now cites L-142 | Δ7-3 (text) | high | an outcome changes |
| 7 | V4-C7 (counter observation) | ill-posed | **[Hyp] unchanged**; the observation now cites L-143 | Δ7-4 (text) | high | changes |

### B.2 Blanket row

[Hyp] **Every other item keeps its baseline verdict**: the other 67 of the 74. Reasons [IA]:

- **No ordered output decided.** No round 1–3 or real-structure verdict rests on a decoder charge: F-031 §6.1 gap G-c counts 0 for R1–2, R3 and the C-6 regression, and V3-C1's `toList` has no stated bound.
- **No grade can get worse.** By `C7.gradeCoop7_of_gradeCoop6` and `C7.gradeNc7_of_gradeNc6` [MC-C7], no met cost grade can become unmet.
- **The other deltas are text.**
- **The excluded items do not involve `seq`:**
  - V4-C10 and V4-I8 use a position head, but C10's outcome is decided by G-1 (F-030 Q-4) and an unbuilt construction, and I8 is already informal;
  - the X-ORD constructions CG1 and CG3 stay ungraded.

**Miss if** any of the 67 changes verdict.

### B.3 Net predictions

- Case-outcome changes attributable to C-7's deltas: **at most 1** (V4-C12, conditional on C7-Show). If C7-Show fails, **0**.
- No case gets worse (regression criterion). This is backed for cost grades by [MC-C7] conservativity. It is [Hyp] for everything else, because nothing else changes.
- Sub-item changes shown by text: rows 4–7 (records only; no verdicts).
