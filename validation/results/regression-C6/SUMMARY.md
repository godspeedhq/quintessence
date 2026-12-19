# Regression of disclosed cases against frozen C-6 v1: summary

- **Frozen version:** C-6 v1 (`foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`, SHA-256 `4ab39b3e…5c278`; both graders re-checked the hash).
- **Pre-registration:** `validation/regression/C-6/PREDICTION.md`, commit `1369940`, committed before any re-run. Not edited.
- **Status:** regression evidence (PROTOCOL Stage E), **not** independent validation.
- **Cases:** 50 disclosed cases (round 1: C1–C9, BI-1..BI-6; round 2: P-A1..P-A5, P-B1..P-B4, PB2-1..PB2-6; round 3: V3-C1..V3-C12, V3-I1..V3-I8) plus the 4 real-structure tests (SQLite, TPC-C, Redis, RocksDB). One file per case in this folder.
- **Baselines:** C-5.6 verdicts read under F-028 (D-1..D-8); real structures under `validation/real-structures/README.md` (strict grade is the headline).
- **Method:** two regression agents (35 cases; 19 cases), each working through §0.0 of C-6 to find which changes touch each case and re-grading only those parts. No Lean was run. The orchestrator re-ran `research/experiments/C6-G1p/probe_count.py` earlier and got identical output (row 16 evidence).
- **Commits:** fbac40d (35 cases), this commit (19 cases and summary).

## Result

**No case got worse.** For all 54 items the C-6 verdict equals the baseline verdict.

| Group | Items | Same verdict | Worse | Better |
|---|---|---|---|---|
| Round 1 | 15 | 15 | 0 | 0 |
| Round 2 (persistence) | 15 | 15 | 0 | 0 |
| Round 3 | 20 | 20 | 0 | 0 |
| Real structures | 4 | 4 | 0 | 0 |

The pre-registered net prediction ("case-outcome changes attributable to C-6's Δs: 0") **holds**.

## Prediction scorecard

- **Case level:** every row and the blanket row hit.
- **Rows marked [Graded]:** row 1 (RocksDB W2 construction gain) and row 16 (V3-C5, two sub-items expressed but missed) reproduce with no discrepancy.
- **Sub-item misses and unlisted effects:**
  1. **Row 11 (P-B2), partial miss.** FA-6′/SC-INT let a backend claim integrity only for corruption a block's own content reveals. Stale-block faults (K2, the stale side of K3) are rollback-type corruption, which C-6 puts outside every admissible corruption model. So "vcow can claim it" fails for exactly the faults B2 requires. `vcow`'s detection stays a backend theorem outside FS-16.
  2. **P-A5, an unregistered sub-item change caused by C-6 (Fix 96, Δ-K6).** Proof generation has an O(log n)-hash witness, while the reference's written-word count is now O(1), so A6-w fails for large n. The case was already at unacceptable cost, so the outcome does not move. **This is a C-6 change that made a sub-item worse.**
  3. **Row 2 (RocksDB T-IO), hit with two unlisted branches.** Neither branch is met under a strict reading. One (per-run tree nodes declared as cached index) would meet the snapshot half of IO1 on a lenient reading of the coverage size clause; L-136 blocks the other.

## Inconsistencies found in earlier gradings (not caused by C-6)

- **P-A1:** `update_ref`'s O(1)-block bound rests on an argued incremental backend, the pattern F-028 D-6 moved to unacceptable cost for P-A2..P-A5, but F-028 omits P-A1. Under G-6 as written it would be unacceptable cost on both C-5.6 and C-6. F-028's verdict is carried and flagged.
- **SQLite:** page reads were expressed as work grades, while the RocksDB test ruled that not expressible, and C-6's Δ-K8 text agrees with RocksDB. Carried and flagged.

## Other observations for the next candidate

- Every backend proved on C-6 is still whole-state (`redoGroup6` records carry the whole state), so G-6 still decides P-A2..P-A5.
- C-6 limits the declared crash model to "FA-2 or FA-2T". Round 2's per-sector tearing fits only informally (as FA-2 at sector granularity), so a wording note is needed.
- P-B3's bounded recovery depends on SC-DR being met without a full scan (L-125).
- V3-C5's obligations 4 and 5 could now be stated at FS-16 level, but the template was not rebuilt.
- The CG1 (V3-I6) and CG3 (V3-I1) constructions exist (X-ORD) but are ungraded and kept "as recorded".
