# Freeze record: C-7, version 1

**Engineering decision (orchestrator, 2026-12-19).** This directory holds the
fourth frozen candidate foundation, C-7 v1. Under `validation/PROTOCOL.md`
Stage C (as amended by P2 and P3), the files here are never modified. C-4.12 v1,
C-5.6 v1 and C-6 v1 stay frozen; C-7 v1 incorporates C-6 v1 by reference and
states only its deltas.

| Item | Value |
|---|---|
| Frozen specification | `C-7.md`, a byte-for-byte copy of `foundations/candidates/C-7-final.md` at commit `1244e22` |
| SHA-256 of `C-7.md` (committed blob) | `4b2d3185f5412592fdea41970371e97a36960a4f695860345d6b89773953853c`; also in `validation/commitments.md` |
| Content | Text deltas only: L-141 (ordered observer output Ω(n log n), unconditional), L-142, L-143, L-144 (Fix 96 kept), L-146, L-148 (Str characters vs A6-w); K9 (line 338) and RC-37 (line 1136) corrections; (Gran) sector ≤ g ≤ one block for "FA-2 or FA-2T". **No mechanism added.** Δ7-1 (dense `seq` linear charge, F2) was withdrawn after three C7-Show attempts (`validation/results/C7-show/`); it is ledger item R7-1 |
| Pre-registration | `validation/regression/C-7/PREDICTION.md` (commit `d2ee098`). Its header placeholder "Candidate blob SHA-256" is deliberately left unfilled (editing it would alter a committed pre-registration); the value is the SHA above (review `research/reviews/C7-final-check.md` B-2) |
| Lean | No new claim. `C7/FAITH7-final.md`: 7 rows (inherited C-6 row, NOT-MODELLED text rows); `check_table.py --strict` exit 0. `Charge7.lean`/`Charge71.lean` remain in the tree, unclaimed |
| Evaluator benchmark | Met (P3-4): `formal/lean/Quintessence/Bench/BENCH.md`, commit `60f9753` |
| A0–A6 checker | Shortfall under the strict reading; freeze proceeds under amendment **P3** (`validation/amendments/P3.md`, `8e2990c`). P3 names "C-7.1 (and its draft 1, C-7)"; C-7-final is C-7.1 with Δ7-1 withdrawn and L-148 added, and P3 covers it (review C7-final-check B-1) |
| P3-3 (repeated as required) | **No case of round 5 may be graded "Accommodated (machine-checked)".** Shortfall (P3-2): the bounded checker covers A1(ii), A2, A3(a,b), A4, A5 for template invocations by one principal, one allocator, enumerated arguments, runs ≤ d; it does not check A1(i)/(iii)/(iv), A3(c), T1, T2, all-allocator A0, all commits, unbounded runs, a challenge A6 reference, the V4-C11 data path; A5 is vacuous on both templates; encodings were written by the checker's author |
| Reviews | R17-C7 (adversarial), C7.1 final check, P3 review, C7-final check (all independent) |
| Sealed sets at freeze | v5 hashes (4 files) re-verified by the orchestrator, contents not read, immediately before this freeze; all match `validation/commitments.md` |

**What this freeze is not.** It is not a validated foundation. Next: Stage D
round 5 against the sealed v5 sets (12 withheld, 8 inventions), the last round
under the orchestrator's plan, then the final report.
