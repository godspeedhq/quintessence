# R2-P-B4: reclamation racing snapshots under space exhaustion, regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-B4.md`; not changed by F-028: **Accommodated (informal)** |
| **C-6 verdict** | **Accommodated (informal), unchanged** |
| PREDICTION row | §4.9.3 blanket row (P-B4) |
| Prediction | **hit** |
| Lean | none new. Round 2's `PB4.Life`, `PB4.Vac` and `PB4.Run` were not re-run |

**Labels.** [Text] · [IA] · [MC, as reported], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared FS-16 reading is in `R2-P-A1.md` §1.
- **Exhaustion:** C-6 keeps "resource exhaustion is a fault (D7)" and "the address space is unbounded" in FA-4w/FA-4p [Text, A23]. D7 is unchanged [Text, A52]. So B4's exhaustion clauses are still **not guaranteed by FS-16**, as in the baseline.
- **Fix 102 (maintenance)** (A61). Maintenance outside commits may write only data that recovery does not read. B4's reserved slot and pending-free handling, as built, are inside commits (`K_cow`'s destroy is one commit [Text, R2-P-A4 §2]), so Fix 102 does not bite.
- **D8′** is vacuous with every class durable (A54).

## 2. Case-specific check

| Obligation | Baseline | C-6 |
|---|---|---|
| snapshot survival, exact `destroy` (lifespan model) | MC | stands (candidate-neutral model) |
| crashes at every device action, every admissible backend | MC | stands. C-6 adds `crash(proc)` and SC-9, which reduce to an FA-2 outcome (A34) [IA] |
| L₅/L₀ template scenarios | `#guard` only | unchanged |
| template-to-lifespan transport | IA | unchanged |
| completion of `destroy` on a full device | not guaranteed by the spec | not guaranteed (D7 unchanged) |

## 3. Regression?

None.
