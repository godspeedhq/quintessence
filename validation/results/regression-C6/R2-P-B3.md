# R2-P-B3: interrupted, nested and repeated recovery, regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-B3.md`: **Accommodated (informal)**. F-028 D-6 left it informal and did not re-grade it [Unres there] |
| **C-6 verdict** | **Accommodated (informal), unchanged** |
| PREDICTION row | §4.9.3 blanket row (P-B3) |
| Prediction | **hit** |
| Lean | none new. Round 2's `PB3.Nested` and `PB3.Patch` are candidate-neutral and were not re-run |

**Labels.** [Text] · [IA] · [MC, as reported], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared FS-16 reading is in `R2-P-A1.md` §1. B3's resource clause, "Recovery performs at most `f(size of the un-checkpointed region)` primitive actions … independent of the total structure size", meets three **new recovery obligations** in C-6 [Text]:
- **SC-9** (A32, A33), at every recovery: (i) list every directory and file; (ii) a store-wide flush of every file and a `dsync` of every directory; (iii) SC-DR convergence; (iv) read and recover.
- **SC-DR** (A81, A82). Before resuming, either establish visible = durable for the written extent of every file, or read only by DurableRead. **L-125**: that costs direct I/O throughout, or an O(store size) scan at every recovery, or a declared cache-invalidation assumption.
- **SC-8**, only after an `err`. Under FA-1 no `err` occurs.

## 2. Case-specific check

- **Idempotence, decision stability, nesting** (`b3_nested`, `b3_depth3`, `b3_idem`) follow from D6 with SC-5/SC-6, which C-6 leaves unchanged (§0.0 lists D5–D7 as unchanged) [Text, A52]. They stand [MC, as reported].
- **Bounded recovery by `predo`** (`predo_correct`, `repair_length ≤ m + 4`, `repair_bound`) [MC, as reported]. The question is whether C-6's added recovery steps break "independent of the total structure size" [IA]:
  - SC-9(i)–(ii): on B3's medium (one block device, no directory structure), the store-wide flush is one `barrier()`. That is a constant, inside `f`.
  - SC-DR: B3's medium has no OS cache, and `read(a)` returns the medium's content. Every read is a DurableRead (design (a)), so no convergence scan is needed. The generic persistence layer models exactly this (reads return the image).
  - So `predo` stays within `f(un-checkpointed region) + O(1)`. **A deployment on a real file system would have to choose design (a) or (c)**. Design (b)'s scan is O(store size) and would break B3's bound (L-125). This is a new constraint on how B3 may be deployed under C-6, not a change to its grade on its own medium model.
- **Resource half from FS-16 itself:** still not provided. FA-4w keeps "the address space is unbounded; resource exhaustion is a fault (D7)" [Text, A23]. Bounded recovery remains a backend property (R-INT resource half), as before.
- **D_T for a writing recovery:** still open. FA-2T exists, but `predo` is not proved under it, and no FA-2T backend exists (L-127).

## 3. Regression?

None. C-6 adds a deployment constraint, SC-DR by direct I/O or invalidation rather than by scan, if B3's bound is to survive on a cached file system. That is recorded, not graded: the case's medium has no cache.
