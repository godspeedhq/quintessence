# R2-P-A4: copy-on-write block store with snapshots, clones and birth-time accounting, regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-A4.md` (as graded: informal) read under **F-028 D-6** (G-6): **Accommodated at unacceptable cost**. The device-block bounds (`snapshot`/`clone` O(1) blocks, a write O(depth) blocks) hold only on argued incremental backends |
| **C-6 verdict** | **Accommodated at unacceptable cost, unchanged** |
| PREDICTION row | §4.9.3 blanket row (P-A4) |
| Prediction | **hit** |
| Lean | none |

**Labels.** [Text] · [IA], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared persistence reading is in `R2-P-A1.md` §1. `K_cow` is atom-only: no witness, no let, no `·`/`++`/`H` [Text, R2-P-A4 §1]. FS-12.5's Fix 96, FS-12.1, Fix 98 and Δ-K3 therefore leave its χ = coop grades as they were [IA]. Δ-K8 does not apply to block bounds on the construction's own medium [Text, A15].

Two points specific to A4:
- **A4's "durable pending-free list" (destroy spanning txgs).** The baseline kept destroy as one commit, with no pending-free list [Text, R2-P-A4 §2]. C-6's Fix 102 (maintenance writes only data that recovery does not read, A61) would bear only on a design that wrote a free list outside commits. None is built.
- **Exhaustion.** FA-4w keeps "the address space is unbounded; resource exhaustion is a fault (D7)" [Text, A23], so A4's `NoSpace` behaviour at the device level is still not guaranteed by FS-16. That is as before.

## 2. Case-specific check

| Item | C-6 |
|---|---|
| C1–C5 for all histories (IA); N = 4 history (kernel-checked on L0E, transfers) | unchanged |
| `destroy_snapshot` anti-serialization bound | unchanged (informal) |
| **device-block bounds** | **unchanged miss on whole-state backends** (G-6) |
| crash instances (MC, generic layer) | stand (candidate-neutral layer); declaration as `R2-P-A1.md` §1 |
| D_T | open |

## 3. Regression?

None.
