# R2-P-A3: offset log with retention truncation and key compaction, regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-A3.md` (as graded: informal) read under **F-028 D-6** (G-6): **Accommodated at unacceptable cost**. The append block bound rests on an unproved incremental backend. Compaction O(range) also rests on an unencoded `Sup`-mark design (D-2 / G-2) |
| **C-6 verdict** | **Accommodated at unacceptable cost, unchanged** |
| PREDICTION row | §4.9.3 blanket row (P-A3) |
| Prediction | **hit** |
| Lean | none (the baseline's `RegC5/R2/PA3/Append.lean` evaluates L₅ queries that C-6 does not change; not re-run) |

**Labels.** [Text] · [IA] · [MC-C6, as reported], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared persistence reading is in `R2-P-A1.md` §1:
- C-6's FS-16 reduces to C-4.12's under D's declaration;
- the proved backends are whole-state;
- Δ-K8 does not apply to block bounds on the construction's own medium.

`append(batch : Seq(…))` has **no witness**: offsets come from a LET-Σ count and a `¬∃` shape guard [Text, R2-P-A3 §1]. So FS-12.5's Fix 96 (output blocks in `wlive_R`) has nothing to act on. A6-w is trivially met with an empty witness. FS-12.1, Fix 98 and Δ-K3 do not change the χ = coop grade of `append` (O(batch)) [IA].

## 2. Case-specific check

| Item | C-6 |
|---|---|
| `append` expressible, atomic | unchanged. FS-2.8 and D1 are unchanged in content; D1 is restated over the current lineage, with the same effect for a durable-class commit [Text, A52] |
| compaction O(range) | unchanged: still an unencoded design. K4 is ledger [Text, A5] |
| **append writes amortised O(batch) + O(1) blocks** | **unchanged miss on whole-state backends** (G-6) |
| crash: prefix by offset, no partial batch | unchanged under the declaration of `R2-P-A1.md` §1 [IA] |
| D_T | open (no FA-2T backend, L-127) |

## 3. Regression?

None.
