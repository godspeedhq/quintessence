# R2-P-A2: MVCC with snapshot isolation, time travel and horizon GC, regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-A2.md` (as graded: informal) read under **F-028 D-6** (PROTOCOL G-6): **Accommodated at unacceptable cost**. The commit block bound O(\|W_T\|) + O(1) rests on an incremental backend that is argued, not proved |
| **C-6 verdict** | **Accommodated at unacceptable cost, unchanged** |
| PREDICTION row | §4.9.3 blanket row (P-A2) |
| Prediction | **hit** |
| Lean | none |

**Labels.** [Text] · [Src] · [IA] · [MC-C6, as reported], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared persistence reading is in `R2-P-A1.md` §1. In brief:
- under the challenge's medium model D (FA-1, FA-2, every class durable, one process), C-6's D2′–D4′ reduce to C-4.12's D2–D4 over the current lineage;
- D8′ is vacuous;
- SC-DR and SC-RM hold on D's cacheless medium;
- every backend proved admissible on C-6 is whole-state (`cowD6`, `redoD6`, and `redoGroup6`, whose records carry the whole state [Src]).

`K_mv` is atom-only, with no witness and no let [Text, R2-P-A2 §1], so no FS-12 change bears on it:
- FS-12.5's Fix 96 concerns `wlive_R` for A6-w, and `K_mv` has no witnesses;
- FS-12.1 and Fix 98 agree with the baseline's references [IA];
- Δ-K8 does not apply to block bounds on the construction's own medium [Text, A15].

## 2. Case-specific check

| Item | Baseline | C-6 |
|---|---|---|
| SI exact (write skew allowed, lost update rejected) | kernel-checked on L0E; transfers by the C-5 embedding [IA instantiation] | unchanged. C6-1 extends the embedding (`invoke_up_L0E6` [MC-C6, as reported]) |
| V1–V4, vacuum safety | IA | unchanged |
| crash: S ⊇ acked, ⊆ requested, no holes | IA from FS-16 + MC `MediumD` | unchanged under the declaration of `R2-P-A1.md` §1 [IA] |
| `as_of` logarithmic | linear as encoded; no range index | unchanged. K4 (ordered index) is in C-6's ledger, not in F₆ [Text, A5] |
| **commit writes O(\|W_T\|) + O(1) blocks** | **missed on the proved whole-state backends (D-6 / G-6)** | **unchanged**: no incremental backend is proved on C-6 [Src, `C6/PInstD6.lean`, `C6/PRedo6.lean`] |
| D_T | outside FA-2 | FA-2T exists, but no FA-2T backend (L-127) [Text] |

## 3. Regression?

None. The deciding item, the block bound over whole-state backends only, is untouched by C-6.
