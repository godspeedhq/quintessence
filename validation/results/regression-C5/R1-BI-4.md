# R1-BI-4: Matroid-independent store, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-1 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §B4 of `validation/disclosed/blind-invention/inventions-v1.md` (SHA-256 `2d625b92…6a4a6279`) |
| Prior result | `validation/results/round1/BI-4.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 1's Lean (C-4.12's L0E machine) is not re-run; it transfers by the embedding theorems (SUMMARY-round1.md §2) [IA for the instantiation] |
| **Outcome on C-5.6** | **Accommodated (informal), unchanged** |

## 1. Does C-5.6 change the outcome?

Round 1 accommodated MI(M, w) for every finite matroid and injective weight, with a template uniform in `(M, w)`. Its gaps: A1–A5 and T2 informal (instances machine-checked); the cost claim is χ = coop and **vacuous per instance** because FS-12 cannot state a family-uniform bound; FS-7 step 10 reads `Out` on the post-state (round-1 SUMMARY limit 5), which cost an extra head. The template is atom-only.
- Family-uniform and amortised grades are R-COST (C-5.6 §5, item (2)), not met.
- FS-7 step 10 is unchanged in C-5.6 (Δ4 changes steps 2–5 only).
- LET-Σ would let an observer output the weight of the current basis directly, but round 1 did not need it (the weights are stored).

## 2. Transfer

| Obligation (round 1) | Round-1 status | C-5.6 status |
|---|---|---|
| A1–A5, T2 | informal; two instances kernel-checked on L0E | unchanged; instances transfer via the embedding [MC-C5 theorems; IA instantiation, not re-run] |
| cost | χ = coop, informal, vacuous per instance | unchanged |

## 3. Regression?

None. **Limits that still bite:** R-COST (family-uniform bounds), FS-7 step 10's post-state `Out`, L-96.
