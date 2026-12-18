# R1-BI-1: Flat torsor graph FT(G), regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-1 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §B1 of `validation/disclosed/blind-invention/inventions-v1.md` (SHA-256 `2d625b92…6a4a6279`) |
| Prior result | `validation/results/round1/BI-1.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 1's Lean (C-4.12's L0E machine) is not re-run; it transfers by the embedding theorems (SUMMARY-round1.md §2) [IA for the instantiation] |
| **Outcome on C-5.6** | **Accommodated (informal), unchanged** |

## 1. Does C-5.6 change the outcome?

Round 1 accommodated FT(G) for every finite group G with **`Str` vertex handles**, and recorded that **Ident** handles are not accommodated (client-chosen Idents fail Inv-ENT and FS-7 step 8, `dead`); infinite G was sketched or open.
- **Str handles:** the template is atom-only, so it transfers (SUMMARY-round1.md §2).
- **Ident handles:** C-5.6 lets a `Rel` argument carry Idents, but §3.1(h) keeps the rule that "an Ident taken from an `ARG_i` tuple into `Δ⁺` that is not in `live_Rd(F)` and not minted still fails step 8". So the Ident-handle variant is still not accommodated, for the same reason [IA].
- **Infinite G:** the group operation would have to be a Β₅ term or a stored table; C-5.6 adds `·` on `Int`, which gives `(ℤ, +)` and products of integers but no general group law. Nothing changes for infinite G [IA].

## 2. Transfer

| Obligation (round 1) | Round-1 status | C-5.6 status |
|---|---|---|
| A0–A5 for finite G, Str handles | informal; S₃ run kernel-checked on L0E (31 files) | unchanged; the run transfers via the embedding [MC-C5 theorems; IA instantiation, not re-run] |
| grade poly(n), χ = coop | informal | unchanged [IA] |
| Ident handles | not accommodated | not accommodated (step 8 rule unchanged) |

## 3. Regression?

None. **Limits that still bite:** Inv-ENT/step 8 for client-chosen Idents (by design), L-96.
