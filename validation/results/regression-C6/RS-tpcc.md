# RS-tpcc: real-structure test R-1 (TPC-C relational schema), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression-like re-run** (PROTOCOL Stage E). TPC-C is public: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940), §4.9.1 **row 9**; construction gain CG2 (§4.9.2). Not modified |
| Baseline | `validation/real-structures/relational-tpcc/RESULT.md` with `validation/real-structures/README.md`: **Accommodated at unacceptable cost** (B9 `range` with `LIMIT`; two B10 `dml` paths). **TPC-C core alone: Accommodated (informal)** |
| **C-6 verdict** | **Accommodated at unacceptable cost, unchanged**. Core alone: informal, unchanged |
| Prediction | row 9: **hit**. CG2: not built in this re-run, so not graded |
| Lean | none run |

**Labels.** [Text] · [IA] · [as reported], as in `RS-rocksdb.md`.

## 1. Which C-6 changes touch the test

| C-6 change | Bears on |
|---|---|
| Δ-P4 (FA-1′, SC-8, SC-9, SC-DR, SC-RM) | obligation 8, durability under `crash()` (row 9) |
| K4 (ordered index) | **ledger**, not in C-6 [Text, A5]. B9 and B10's misses (hash indexes only; observers have no witness) are unchanged. X-ORD's template-maintained routes are CG2: a construction gain on any candidate, not built here |
| Δ-K8 | none. "No device-I/O bound is stated" [Text, TP SPEC line 285] |
| Fix 96, Δ-K3, FS-12.1 | none: χ = coop grades against `R_tpcc`, one step per transaction. The transactions' witnesses are not output-proportional read-only witnesses [IA] |

## 2. Row 9: obligation 8

**Baseline.** "Met, conditional on FA-1" [Text, TP RESULT §2 row 8]: one operation is one invocation and one commit, and D1–D3 give a committed prefix containing every acknowledged commit. FA-1 is false under buffered fsync (G5, V3-C11).

**C-6** [IA from the cited text]. A deployment may declare FA-1 or FA-1′ (A41).
- With **FA-1**, obligation 8 stays conditional on FA-1. C-6 then adds no guarantee.
- With **FA-1′**, durability of every acknowledged commit (D3′ with class `(durable, durable)`) holds for an admissible backend under the following conditions:
  - **FA-1′(e)**, per-handle error reporting, stated as an explicit environment assumption (A76). Its second sentence can fail on Linux when the inode is reclaimed (L-124). The deployment must then keep a handle open across process crashes, or not claim proc-durability beyond covering `ok`s;
  - **DurableRead**, FA-1′(d) (A75), or SC-DR convergence before resumption;
  - **SC-DR's cost** (L-125): direct I/O throughout, a scan of every block at every recovery, or a declared cache-invalidation assumption;
  - SC-8 (no release after an `err`, recovery of power kind) and SC-9 (store-wide flush at recovery).

  Under those conditions, the recovered image is an FA-2 outcome (A34; `errFault_reduces6`, `procSync_reduces6` [MC-C6, as reported]), so an FA-2-correct backend (`cowD6`, `redoD6` [MC-C6, as reported]) gives D1–D3′.

So obligation 8 is **conditional on FA-1′(e), DurableRead (or SC-DR) and SC-DR's cost**. It is not unconditional, and it no longer has to rest on FA-1. **Row 9: hit.**

## 3. Regression?

None. The deciding misses (B9, B10) are untouched: K4 is ledger, and CG2 is not built.
