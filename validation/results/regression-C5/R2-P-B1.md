# R2-P-B1: crash at every point of a multi-block atomic operation (reordering and tearing), regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §B1 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-B1.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 2's `PB1.Torn` (checked, 234 MB) is stated over the candidate-neutral persistence layer and was not re-run |
| **Outcome on C-5.6** | **Accommodated (informal)**, carried over |

## 1. Why it carries over

B1's obligations are about recovery, which sits below the core.

**What transfers directly.** Round 2 machine-checked them in `PB1.Torn` for every backend admissible under any failure model (`Correct fm M`), and for the sector-level backend `cowT` under D_T with SA (`cowT_correct`). That covers every crash point, every outcome of D and of D_T, interrupted recoveries, and the facts `s0`/`s1`, `Σ bal` and the counter. These theorems are about the generic layer `Quintessence.Persistence`, not about C-4.12's logic.

**Why they still apply.**
- C-5.6 changes FS-16 by one disclaimer sentence only (§3.1(j)).
- C-5's persistence system `Persist5` is a new transition system over the same generic layer and C-4.12's failure models (§1.0F F-61, EXACT).

So the theorems transfer unchanged [Text]. Their transport to F₅ states (`tsys5`) is [IA], as round 2's transport to F₄.₉ states was.

**The template.** `xfer(i, j, x)` (facts `Bal(a, n)`, `Ctr(c)`) is atom-only. It is not built in Lean in either round [IA].

## 2. Obligations

| Obligation | Round-2 status | C-5.6 status |
|---|---|---|
| every crash point, D and D_T (SA), nested recovery; `s0`/`s1`, conservation, counter | MC (generic layer) | MC carries over (candidate-neutral); transport IA |
| `xfer` as an L₀/L₅ program | IA | IA (atom-only) |
| hosted in A2 | argued | unchanged |
| hosted in A4 | open: needs a new three-block operation | still unbuilt. C-5.6 now lets such an operation take its writes as one `Seq` argument (R-ARG), but A4 has no client batch operation (R2-P-A4 §2) |

## 3. Regression?

None.

**Limits that still bite:**
- The transport to the C-5 machine is informal.
- A4 hosting is open.
