# C-6 regression pre-registration (C6-Pre)

- **Date:** 2026-12-19
- **Subject:** C-6 as fixed by `foundations/candidates/C-6-final.md` at commit `7454f39`, committed-blob SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`. Per C-6-final R-9, the freeze tag `freeze/C-6-v1` is placed afterwards on a commit whose frozen copy has this same hash.
- **Not independent validation:** every case below is disclosed (PROTOCOL Stage E). Only the sealed v4 sets count as independent validation of C-6.
- **Isolation:** written by the orchestrator by copying C-6-final §4.9.1–§4.9.4 verbatim; no regression re-run against C-6 has started. The v4 sealed sets are still sealed.
- **Labels:** [Hyp] for predictions; [Graded] for rows already graded (rows 1 and 16), which are not predictions.
- **Rule:** no row is edited after this commit; misses and discrepancies go in the RESULT file.

---

#### 4.9.1 Rows

| # | Case / sub-item | C-5.6 (file) | C-6 | Attr. | Conf. | Miss if |
|---|---|---|---|---|---|---|
| 1 | RK W2 `delete_range` | missed (`real-structures/rocksdb/RESULT.md` §4.1) | **[Graded] met** with the C6-A1′ template (`research/experiments/C6-A1p/RESULT.md`); equally on C-5.6 | construction gain (no Δ) | — | a re-run grades that template's W1, W2 or W4 missed (discrepancy) |
| 1b | RK case outcome | unacceptable cost (same file) | **[Hyp]** unacceptable cost, unchanged: W5 not met; W5, W6, W10 of the lazy template ungraded (L-135) | none | high | outcome changes |
| 2 | RK T-IO: IO1 `get`, IO2 `iter_seek`/`scan` | not expressible (same file §4.3) | **[Hyp]** (α) template as built (`𝔅` = block facts, or the entry heads without the tree nodes): **unexpressed (G-7)**, because (c) or (b) fails. (β) If every SST-content head, including the tree nodes, is in `𝔅`: **expressed, missed**. The count is Θ(Σ_probed log n_run + ops(k)), against one block per probed file. **IO1 as written is unattainable under (a)** whenever a key's needed entries in one file exceed B (L-137). IO2 is missed by tuple granularity (L-134). Either branch: **not met**. The pre-registration keeps both branches; which applies depends on the re-run's declaration | Δ-K8 | medium | a grader finds IO1 or IO2 **met** |
| 3 | RK row G | as recorded (same file) | **[Hyp]** outside every declarable CM for the default encoding; unchanged (C-6.4 Δ-P5) | none | high | graded as a C-6 violation or gain |
| 4 | RK delayed durability | cannot be stated (same file §9) | **[Hyp]** `manual_wal_flush` and `traces1` stated; `disableWAL` outside FS-16 (violates D1); single process (`LOCK`) | Δ-P1, Δ-P3 | high | any of the three stated differently |
| 5 | SQ `scanWit` A6-w | ambiguous (`real-structures/sqlite/RESULT.md`) | **[Hyp]** resolved against `scanWit`; outcome unchanged | Δ-K6 | high | outcome changes |
| 6 | SQ FS-16 findings 4–6 | cannot be stated (same file) | **[Hyp]** stated: single connection; multi-process outside FA-EX; `-shm` per L-129 | Δ-P1, Δ-P2, Δ-P6 | high | not statable |
| 7 | RZ `ttl` | met with split-time heads (`real-structures/redis-zset/RESULT.md`) | **[Hyp]** unchanged | none | high | changes |
| 8 | RZ fsync policies | FS-16 not statable (same file) | **[Hyp]** stated for a single-process idealisation; the AOF prefix model needs FA-1 or a re-proof under FA-2 | Δ-P1, Δ-P3 | high | stated for forked writers, or carried over under FA-1′ without a re-proof |
| 9 | TP obligation 8 | conditional on FA-1 (`real-structures/relational-tpcc/RESULT.md`) | **[Hyp]** conditional on FA-1′(e), DurableRead and SC-DR's cost | Δ-P4 | medium | unconditional, or still FA-1 |
| 10 | V3-C11 §6 FS-16 finding | no reported-error flush (`results/round3/V3-C11.md`) | **[Hyp]** FA-1′, consistent with `naive_retry_loses`, `p2_reopen_sees`, `p2_consumed_misses` | Δ-P4 | high | inconsistent with any of the three |
| 11 | P-B2 R-INT gap | lying backend admissible (`results/regression-C5/R2-P-B2.md`) | **[Hyp]** integrity becomes claimable; `cow` claims nothing; `vcow` can claim it | Δ-P5 | medium | otherwise |
| 12 | P-B1 durability | `regression-C5/R2-P-B1.md` | **[Hyp]** unchanged | none | high | changes |
| 13 | C3 arithmetic hash family | `regression-C5/R1-C3.md` | **[Hyp]** unchanged (Δ-A1 in the ledger) | none | high | changes |
| 14 | C4 GF(p) terms | `regression-C5/R1-C4.md` | **[Hyp]** unchanged | none | medium | changes |
| 15 | V3-I5 bucket floor | `results/round3/V3-I5.md` | **[Hyp]** unchanged (Δ-A1 in the ledger) | none | medium | changes |
| 16 | V3-C5 range-scan I/O; per-`get` I/O; Bloom | not expressible; case unacceptable cost (`results/round3/V3-C5.md`; F-028 D-1, D-2) | **[Graded]** (`research/experiments/C6-G1p/RESULT.md`), with `𝔅*` = every head the observers read, (a)–(c) met:<br>- **range scan: expressed, missed**;<br>- **per-`get`, reading R1** (O(1) block reads per probed run): **expressed, missed**;<br>- **per-`get`, reading R2** (literal run count): **unexpressed, unchanged**;<br>- **Bloom: unexpressed** (and not met under the alternative reading).<br>Cause of the misses: the presented `valBody`'s LET-Σ enumerates the base sequence `sb` over all of `D_Int`, giving Θ(\|D_Int\|) device probes per `get`, and per output key of a scan. This is **not** L-134. **Outcome: unacceptable cost, unchanged** | Δ-K8 | — | a re-run grades either I/O bound met, or Bloom expressed (discrepancy) |
| 17 | V3-C7 page accesses | already expressed under F-028 D-1; case informal (`results/round3/V3-C7.md`; F-028 line 106) | **[Hyp]** unchanged | none | high | the page-access sub-item or the outcome changes |
| 18 | T-H report (RK, V3-C5, any case using Δ-K8) | stated unexpressed (RK SPEC §7 T-H) | **[Hyp]** stated unexpressed, reported separately from any `probe_𝔅` bound | none (PROTOCOL G-1) | high | a `probe_𝔅` bound presented as physical I/O |

#### 4.9.2 Construction gains (any candidate; not C-6 credit)

| # | Case | Construction | Predicted verdict if built and accepted under G-2 | Conf. |
|---|---|---|---|---|
| CG1 | V3-I6 | per-contract rank lets; `admissible_insert` by a chain walk | informal | medium |
| CG2 | TP | B9 `range` with `LIMIT` (position head and counter walk); B10 (a)–(c) | informal | medium |
| CG3 | V3-I1 | witness-free right-end tree; `append` at μ = am | unacceptable cost on PO6 unless PO6's fact level is discharged | low |
| CG4 | V3-C5 | `get` per run (fragment walk) | unacceptable cost (memtable; the iterator needs K7) | medium |

#### 4.9.3 Blanket row

**Every other case: the C-5.6 verdict, unchanged** [Hyp]. The 42 ids:
- C1, C2, C5, C6, C7, C8, C9;
- BI-1 to BI-6;
- P-A1 to P-A5, P-B3, P-B4;
- PB2-1 to PB2-6;
- V3-C1, V3-C2, V3-C3, V3-C4, V3-C6, V3-C8, V3-C9, V3-C10, V3-C12;
- V3-I1, V3-I2, V3-I3, V3-I4, V3-I6, V3-I7, V3-I8. For V3-I1 and V3-I6, as recorded, unless CG1/CG3 are built.

With the 8 regression ids of §4.9.1 (C3, C4, P-B1, P-B2, V3-C5, V3-C7, V3-C11, V3-I5), this covers all 50 cases of `validation/regression/README.md`. RK, SQ, RZ and TP are real-structure tests outside the 50. **Miss if** any of the 42 changes verdict.

#### 4.9.4 Net predictions (rows marked [Graded] excluded)

- **Case-outcome changes attributable to C-6's Δs: 0** (the 50 cases and the four real structures).
- **Sub-item changes shown by text: 8**: rows 3, 4, 5, 6, 8, 9, 10, 11.
- **Sub-item changes from Δ-K8 still predicted: row 2.** Every branch either keeps "not expressible" or gives "expressed, missed"; none is predicted met.
- **Already graded, recorded:** row 1 (a construction gain) and row 16 (two sub-items, expressed but missed).
- **Regression criterion:** no case gets worse.

`[amended by R-9]`

---

