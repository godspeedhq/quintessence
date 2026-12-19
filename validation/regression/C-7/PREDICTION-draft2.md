# C-7.1 pre-registration: DRAFT 2 (C7-Pre)

- **Date:** 2026-12-19. **Draft by the C-7 drafter. Not committed, not final.** It revises `PREDICTION-draft.md` (kept as history) for C-7.1 and applies R17-C7 S5 and N6 (`research/counterexamples/R17-adversarial-review-C7.md`).
- **Final file:** `validation/regression/C-7/PREDICTION.md`. It must name the committed-blob SHA-256 of the final C-7.1 text and be committed no later than the freeze commit (PROTOCOL Stage C; P2 OPEN-7). Per R17-C7 N6, the final file states the **resolved** C12 prediction once the re-grade of T7 is recorded (row B1-1). It is not edited after its commit, and misses go in the round's results.
- **Subject:** `foundations/candidates/C-7.1.md` draft 2 (Δ7-1 to Δ7-6).
- **Isolation:** the round-5 sealed sets were not read, listed or hashed. Part A names **kinds** of case only.
- **Labels:** [Hyp] prediction; [IA] informal argument; [MC-C71] as in C-7.1.

---

## Part A. Independent round (round 5): per delta

| Δ | Kinds of sealed case it is expected to decide | Outcome it should move, and why | What would count against it |
|---|---|---|---|
| **Δ7-1** dense `seq`, positions `1..n`; with its limitations L-145 (no experimental support) and L-147 (μ = am conservativity not machine-checked): **None expected** for those two | A case with an **O(n) bound on an ordered observer output, or O(m) for a range**, where the template maintains order (a position head or an order structure) and the observer query emits positions `1..m`. This also covers a stored `Seq` argument returned as is, which M-in encodes at positions `1..n` | That bound moves from **unacceptable cost (grade log n)** to **met**, and the case moves to informal **if that bound was its only miss** [Hyp]. Why: the decoder charge falls to `‖R‖ + n + 1` (`C71.decCharge7_seq_dense`), and nothing else changes (`C71.evCharges7_rel`) | (1) The template can produce only **non-dense** positions within budget (gaps after deletes, multiplicities), so the bound is still graded log n: the scope is too narrow (L-141 governs). (2) Dense positions are computable only at Ω(n log n) or more in E or `work_H`. (3) A μ = wc grade met under C-6's rules becomes unmet under C-7.1's. This is excluded by `C71.gradeCoop7_of_gradeCoop6` and `C71.gradeNc7_of_gradeNc6` [MC-C71], so it would show a text/model mismatch; for μ = am the same is [IA] (L-147). (4) A template that sorts **arbitrary** keys in O(n) through Δ7-1 (contradicts "no hidden sort") |
| **Δ7-2** L-141 | Observer outputs through `sort(col)`, LET-CAT, or non-dense `seq` | **None expected.** Predicts Θ(n log n) in the charge for such outputs | A grader meets an O(n) ordered-**observer** bound through `sort`, LET-CAT or non-dense `seq` under FS-11.2's charges |
| **Δ7-2** L-146 | Operations whose return is a sequence or a grouping | **None expected.** Predicts that the return's decoder adds no charge to `work_H` | A grader charges `dec_o` under FS-12.6, or finds that the absence of a `dec_o` charge decides a grade in a way the case text forbids (then report it as a defect) |
| **Δ7-3** L-142 | Composition items whose owners read each other's heads | **None expected.** Write authority is the headline (G-14); the strict reading is reported as a sensitivity and is **not accommodated** | A construction installs two mutually reading frozen extensions under separate owners and satisfies FS-14 |
| **Δ7-4** L-143 | Integer tokens, sequence numbers or versions under a weakened durability class | **None expected.** The counter must be declared `durable` or replaced by Idents | Monotonicity of an `Int` counter across a discarding recovery is derived from D8′ or L-118 |
| **Δ7-5** L-144, K9, RC-37 | State-preserving operations with Θ(log n) witnesses | **None expected** for outcomes. Predicts that A6-w fails for such a sub-item | Such an operation graded **met** under A6-w with Fix 96 in force |
| **Δ7-6** (Gran) and the granularity reading | Crash-specifying cases with sector-level tearing | **None expected.** L-117 stands (R7-6 not adopted), so FS-16 can **state** per-sector tearing, but no grade can use it. **Route by which Stage D could test it: none in C-7.1** | Per-sector tearing cannot be declared under (Gran), or a case needs atomic units above one block that the case text guarantees |
| (R7-6 not adopted) | Every crash-specifying case | **None.** FS-16's crash kinds, classes, `delayed(δ)` and SC-1m decide no round-5 outcome (L-117) | A round-5 outcome that turns on FS-16's own commit classes |

**Net prediction for round 5** [Hyp]. At most the cases of Δ7-1's kind move, each from unacceptable cost to informal, and only where an ordered observer bound is the sole miss. Every other outcome equals what C-6 v1 would receive.

---

## Part B. Regression over the 74 earlier items

The 74 items are the 70 cases of `validation/regression/README.md` (rounds 1–4) and the 4 real-structure tests (RK, SQ, RZ, TP). Baselines: the C-6 verdicts (`validation/results/regression-C6/SUMMARY.md`; 54 items) and the round-4 governing outcomes (F-030 §3; 20 items), as tabulated in F-031 §2.

### B.1 Items C-7.1 could touch (one item per row; k = 9)

| # | Item | Baseline | C-7.1 prediction | Attribution | Conf. | Miss if |
|---|---|---|---|---|---|---|
| B1-1 | **V4-C12** | unacceptable cost | **[Hyp] Accommodated (informal)**, conditional on the **independent re-grade of template T7** (`validation/results/C7-show/V4-C12.md` §2) under C-7.1: `seq(1)`, walk counter starting at 1, so the answer is dense. C7-Show-1 graded T7 informal under draft 1's convention, with builder = grader. The final file replaces this conditional with the re-grade's result: informal, or Δ7-1 withdrawn and the row "unacceptable cost, unchanged" | Δ7-1 (plus T7's construction change Δc, which removes the latent CG of C-7.1 §0.6) | medium | the re-grade finds T7's `orderBy*` answer non-dense, its walk not O(n) uniformly in digits, or another bound unmet |
| B1-2 | V4-C3 | unacceptable cost (CG + FL; the FL cause is `sort`) | **[Hyp] unchanged**: Δ7-1 does not touch `sort`, and the CG alone suffices | none | high | changes |
| B1-3 | V4-C4 | unacceptable cost (FL + CG; `sort`) | **[Hyp] unchanged** | none | high | changes |
| B1-4 | P-A5 | unacceptable cost (G-6); proof-generation sub-item worse than on C-5.6 | **[Hyp] unchanged**: Fix 96 kept, now L-144 | Δ7-5 (text) | high | the sub-item is graded met, or the case outcome changes |
| B1-5 | P-B1 | informal (`regression-C6/R2-P-B1.md` line 9); D_T with SA fits "FA-2 at sector granularity" only [IA] (line 42) | **[Hyp] informal, unchanged**. D_T + SA is now stated as FA-2 at sector granularity under (Gran) (Δ7-6). `cowT_correct` is a sector-model proof, so the proof-scope rule is met [as reported] | Δ7-6 | high | the outcome changes, or (Gran) cannot state D_T |
| B1-6 | V4-I6 | informal (Q-6) | **[Hyp] unchanged**; the strict-reading sensitivity cites L-142 | Δ7-3 (text) | high | changes |
| B1-7 | V4-I7 | ill-posed | **[Hyp] unchanged**; the sensitivity cites L-142 | Δ7-3 (text) | high | changes |
| B1-8 | V4-I3 | ill-posed | **[Hyp] unchanged**; the `rebuild` remark cites L-142 | Δ7-3 (text) | high | changes |
| B1-9 | V4-C7 | ill-posed | **[Hyp] unchanged**; the counter observation cites L-143 | Δ7-4 (text) | high | changes |

### B.2 Blanket row

[Hyp] **The other 74 − 9 = 65 items keep their baseline verdicts.** The 9 excluded items are V4-C12, V4-C3, V4-C4, P-A5, P-B1, V4-I6, V4-I7, V4-I3 and V4-C7. The 65 include RK, SQ, RZ and TP.

Reasons [IA]:
- no round 1–3 or real-structure verdict rests on an observer decoder charge (F-031 §6.1, gap G-c: 0 for R1–2, R3 and the C-6 regression);
- by `C71.gradeCoop7_of_gradeCoop6` and `C71.gradeNc7_of_gradeNc6`, no μ = wc grade gets worse [MC-C71]; for μ = am the same is [IA];
- the other deltas are text, plus (Gran), which no verdict uses (L-117);
- V4-C10 is decided by G-1 (F-030 Q-4) and an unbuilt construction, and V4-I8 is already informal.

**Miss if** any of the 65 changes verdict.

### B.3 Net predictions

- Case-outcome changes attributable to C-7.1: **at most 1** (V4-C12, resolved by the re-grade of T7). It is **0** if the re-grade fails and Δ7-1 is withdrawn.
- No case gets worse. For μ = wc cost grades this is backed by [MC-C71]; elsewhere it is [Hyp].
- Rows B1-4 to B1-9 are records only; no verdict changes.
