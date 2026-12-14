# F-027: Stage E failure analysis of C-4.12 v1

- **Date:** 2026-12-14.
- **Subject:** frozen C-4.12 v1, tag `freeze/C-4.12-v1`.
- **Inputs:**
  - validation/results/round1/SUMMARY.md (15 challenges);
  - validation/results/round2/SUMMARY.md (15 challenges);
  - the 30 individual results files.
- **Status:** analysis (Informal argument), built on the round results. It does not modify C-4.12. The protocol says a revision must be a new candidate.

## 1. Totals over both rounds

| Outcome | Round 1 | Round 2 | Total |
|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 |
| Accommodated (informal) | 7 | 7 | 14 |
| Accommodated at unacceptable cost | 3 | 0 | 3 |
| Not accommodated (construction failure) | 1 | 0 | 1 |
| Not accommodated (inherent) | 4 | 8 | 12 |
| Challenge ill-posed | 0 | 0 | 0 |

**Conclusion (Empirical observation):** C-4.12 v1 is not a universal foundation for the structures tested. It fails 16 of 30 outright or at cost. Even its 14 positive results are informal: their machine-checked content is concrete runs and selected general lemmas, never the full accommodation relation over all reachable states.

## 2. Classification of each failure (PROTOCOL Stage E categories)

| Id | Outcome | Category | Specific cause |
|---|---|---|---|
| C4 | Construction failure | Insufficient expressiveness | No set-valued arguments (FS-13), so unbounded dimension, Betti numbers and simplicial maps were not built. Polynomial cost for unbounded dimension is argued impossible (IA). |
| C6 | Unacceptable cost | Missing primitive → cost | No order on Idents, so canonical choice is polynomial. sat_count, uniformly in n, is argued not accommodated. |
| C7 | Unacceptable cost | Missing primitive (multiplication) → cost | Euclidean `nearest` is impossible as an observer (IA). As an operation it has a Θ(log U) overhead. |
| C8 | Unacceptable cost | Cost (E₀ re-charges IFP stages; no hash) | Canonicalisation is polynomial in the store. Identity itself is exact (bisimilarity). |
| BI-2 | Inherent | Insufficient expressiveness | Lists and formulas cannot be passed as arguments (L-70). |
| BI-3 | Inherent | Missing primitive (multiplication) | Envelope output needs a product. |
| BI-5 | Inherent (literal reading) | Insufficient expressiveness | A client-supplied trace cannot be passed. |
| BI-6 | Inherent | Insufficient expressiveness | Unbounded finite-set handles and arguments cannot be passed. Re-anchoring identity itself works. |
| P-A1 | Inherent | Insufficient expressiveness + missing primitive (hash) | Unbounded trees and lists, and no content hash. |
| P-A3 | Inherent | Insufficient expressiveness | Batch of any length. |
| P-A5 | Inherent | Missing primitive (hash, byte strings) | `evalT_str`: an L₀ term never builds a byte string. |
| PB2-1 | Inherent | Insufficient expressiveness | Word of any length. |
| PB2-3 | Inherent | Missing primitive (randomness, secret state) + incompatible invariant (all facts public, L-2) | Probabilistic integrity needs secrecy. |
| PB2-4 | Inherent | Insufficient expressiveness | Unbounded parent sets and content. |
| PB2-5 | Inherent | Missing primitive (multi-principal consent) | One principal per commit; a grant is a veto, not consent. |
| PB2-6 | Inherent | Insufficient expressiveness | Unbounded traces at every level. |

### Gaps inside accommodated results (declared, not failures)

| Kind of gap | Challenges |
|---|---|
| Cost model too weak (amortised, probabilistic, family-uniform, device-block bounds) | C3, C5, C9, BI-4, P-A2, P-A4 |
| χ = nc unvalidated (L-96) | C9 and all cost claims |
| Integrity and resource bounds only through backends that FS-16 does not specify | P-A2, P-B2, P-B3, P-B4 |
| Admissible backend that lies under corruption (`cow_admissible_but_lies`) | P-B2 |
| Not observers, or partial operations | C1 (pointwise aggregates), C3 (inner product) |

## 3. Root causes, ranked by number of failures explained

| Rank | Root cause | Failures explained | Category |
|---|---|---|---|
| 1 | **FS-13 arguments are tuples of atoms only (L-70)**, and Β₀ cannot decode a packed value | C4, BI-2, BI-5, BI-6, P-A1, P-A3, PB2-1, PB2-4, PB2-6 (9) | Insufficient expressiveness |
| 2 | **Β₀/L₀ have no multiplication, hash or byte-string construction (L-12)** | C7, BI-3, P-A1, P-A5, and cost in C3, C8 (4 failures + 2 costs) | Missing primitives |
| 3 | **No order on Idents (G1b) for canonical choice** | C6, C8 (cost); PB2-2 had to store an order | Missing primitive → cost |
| 4 | **FS-12/E₀ cost model** (re-charges IFP stages; cannot state amortised or probabilistic bounds; nc open) | C6, C7, C8, and declared gaps in 6 others | Cost |
| 5 | **Single principal per commit, all facts public, no randomness** | PB2-3, PB2-5 | Missing primitives / incompatible invariant |
| 6 | **FS-16 admissibility too weak for integrity** | none outright; P-B2's positive result needed a new backend | Incompatible invariant (contract does not exclude lying backends) |

No failure was classified as "incomplete understanding". C4 is the only "incorrect/incomplete construction", and its cause is the same as rank 1.

## 4. What worked, and why (input to Stage F)

The 14 informal accommodations share two traits:

- every operation takes atoms only (or a bounded number of them);
- identity can be made canonical by storage, either as a hash-consed minimal store or as canonical fact sets.

Where both hold, the frozen mechanisms sufficed: guarded commits, TC/IFP queries, witness plans verified by guards, and FS-16 for crash safety.

Hypothesis (H-F1, not proved): *every structure whose operations have bounded atomic arguments, whose observers are L₀-definable, and whose identity is canonical up to a definable equivalence is Accommodated (informal) by C-4.12, at polynomial grade.* Stage F would try to state and prove this.

## 5. Requirements for a revised candidate (C-4.13 or later)

These are requirements, not designs. Each must be checked against the minimality goal.

1. **R-ARG:** structured client arguments (finite sets, sequences, finite maps), with a definable decoder in L₀. Target: rank 1.
2. **R-ALG:** a value algebra with multiplication, and either a collision-resistant hash stated as an assumption or a byte-string type with concatenation. The hash cannot be proved, so it must be an explicit assumption like FA-*. Target: rank 2.
3. **R-ORD:** a canonical, definable order usable for canonical choice without exposing allocation order, or a justified reason why exposing it is acceptable. Target: rank 3.
4. **R-COST:** FS-12 able to state amortised and family-uniform bounds, a cost model that does not re-charge fixpoint stages, and validation of χ = nc. Target: rank 4.
5. **R-INT:** FS-16 strengthened with an optional integrity clause (detect or report, never lie under FA-6 violations) and resource clauses (bounded recovery, completion under exhaustion). Target: rank 6.
6. **R-AUTH (optional):** multi-principal consent and non-public facts. Whether these belong in a minimal foundation is itself an open question (PB2-3, PB2-5).

Every structure in both rounds is now disclosed. It becomes a **regression case** (`validation/regression/README.md`) and cannot count as independent validation of a revised candidate. Validating C-4.13 needs **fresh sealed challenge sets**, written and sealed by independent agents before the C-4.13 freeze.
