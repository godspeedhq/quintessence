# R1-BI-3: Polyhedral envelope store, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-1 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §B3 of `validation/disclosed/blind-invention/inventions-v1.md` (SHA-256 `2d625b92…6a4a6279`) |
| Prior result | `validation/results/round1/BI-3.md` (against C-4.12 v1): **Not accommodated (inherent)** |
| Lean | `Quintessence.Validation.RegC5.BI3.Product` (`formal/lean/Quintessence/Validation/RegC5/BI3/Product.lean`): **checked**: errors 0, peak 535 MB, 7 s, not killed; axioms `propext` only (2 theorems) |
| **Outcome on C-5.6** | **Not accommodated (construction failure): round 1's impossibility argument no longer applies, and no template was built** |

## 1. What changed

Round 1's decisive step was the machine-checked magnitude lemma `no_product_output` on C-4.12's L0E: no L₀ query outputs `M·N` when `M > tszL(ū)` and every magnitude is ≤ N. So `envOf(N·x)` on `P = {x = M}` could not be answered (round1/BI-3.md §3).

On C-5.6 that lemma is **false for L₅**, as C-5.6 §3.1(l) expects. `Product.lean` runs round 1's own instance (`M = 3`, `N = 5`, every magnitude ≤ 5) and outputs `15` (`sup_pos`) and `−15` (`sup_neg`) with `·` inside a LET-Σ. The form `a` is passed as `Map(Str; Int)`. So the inherent classification has lost its proof.

## 2. Why still not accommodated

What is built is only the **box** case: `sup a·x` when every constraint has one variable. B3 needs `env`, `entails` and `envOf` for arbitrary polyhedra, exactly, as **observers** (no witness, L-105), plus exact infeasibility in `tighten`.
- **`tighten` (operation).** Now plausibly certifiable within the linear witness cap, using a feasible point, or a Farkas certificate checked with `·` and LET-Σ. Multipliers have size polynomial in the input, so the certificate is linear in bits relative to the stored constraints [IA, not built]. Round 1's quadratic doubling chains are no longer needed.
- **`envOf`/`entails` (observers).** No construction found. An LP optimum over a general polyhedron cannot be a fixed-depth term: lets do not iterate, and computed values never enter the local domain, so no pivoting can be written directly.
  - The only route known to this grader is round 1's C4 route. On an ordered structure, FO+IFP captures PTIME ([Known, UNVERIFIED (high)]).
  - It would need two pieces of bit-level simulation: bits of stored and argument values, recovered by comparing LET-Σ sums of a stored power-of-two table inside an IFP over positions; and output assembled as `Σ[2^i : bit i]`.
  - It is unbuilt and unchecked, and its cost would be a high polynomial [IA, weak].
- **Rational outputs.** Round 1 presents an endpoint as `(p, q)` in lowest terms. An observer must then compute a gcd without division or a witness. The same bit-level route would be needed [IA, weak]. A presentation without lowest terms is not a function of the abstract state unless some other canonical form is fixed, and every canonical form found needs division.

Since the obstruction proof is gone but no template exists, PROTOCOL's category is **construction failure**, as for C4 `betti` in round 1. Whether a proof of inherence can be restored is open. One candidate would be a degree bound on fixed L₅ terms against determinants of unbounded size. Its weak point is that K may maintain auxiliary data, such as vertices, rays or power tables.

## 3. Obligations

| Obligation | Round-1 status | C-5.6 status |
|---|---|---|
| magnitude obstruction | machine-checked on L0E | does not hold on L₅; refuted on round 1's instance (machine-checked on the C5 model) |
| 1 exact rational arithmetic | — | `Int` pairs with `·` suffice for checks [IA]; lowest-terms output open |
| 2 `tighten` rejects iff infeasible | open | certificate route plausible [IA], not built |
| 3 exact `env`/`envOf` endpoints | impossible (lemma) | box case only (machine-checked instance); general case not constructed |
| 4 constraint identity, 5 rescaling invariance | representable | unchanged [IA] |

## 4. Regression?

None. The category moves from inherent to construction failure, which is not worse. **Limits that still bite:** L-105 (observers have no witness, so an LP answer cannot be certified at query time), the amended L-12 (no division, which bites rational normal forms), and "computed values never enter the local domain", which means no iterative arithmetic inside one evaluation.
