# BI-3: Polyhedral Envelope Store PE (blind invention B3) against C-4.12 v1

| Item | Value |
|---|---|
| Frozen version | C-4.12 v1, `foundations/frozen/C-4.12-v1/C-4.12.md`, tag `freeze/C-4.12-v1` (commit 3b97afc) |
| Challenge | B3 of `validation/disclosed/blind-invention/inventions-v1.md` |
| Lean | `Quintessence.Validation.BI3.Magnitude` (`formal/lean/Quintessence/Validation/BI3/Magnitude.lean`). Checked with `scripts/leancheck.ps1`: 0 errors, **peak 302 MB** |
| **Outcome** | **Not accommodated (inherent)**. The obstruction lemma is machine-checked; the step from it to "no template exists" is informal (§3) |

Isolation caveat (PROTOCOL Stage A): the sealed file was outside the repository and its hash was committed before the freeze. That shows the challenge was fixed before the freeze. It does not show the file was never read, and it does not remove the model's prior knowledge of LP and constraint databases.

## 1. B3 as an FS-13 subject

I chose the most favourable presentation available. Each choice is listed so that it can be challenged.

- **Rationals.** FS-1.2 has no ℚ. A rational is the pair `(p : Int, q : Int)` with `q ≥ 1`. Outputs are in lowest terms; inputs may be in any form, read as `p/q`. ±∞ is presented as an empty set, because FS-13 has no option type: an endpoint is a set of `(Int, Int)` with at most one member, and `∅` means infinite.
- **Names.** `Var = Kid = Str`.
- **τ_PE.** `Var(x : Str)`, `Coef(k : Str, x : Str, p : Int, q : Int)` (non-zero coefficient of `x` in constraint `k`), `Bnd(k : Str, p : Int, q : Int)`. There are no entities. Constraint identity is the key `k`, as B3 requires (obligation 4).
- **Σ_PE.** States with `P(C) ≠ ∅` (Feas). FS-13 allows Σ_S to be any permutation-closed class. Inv_S lists only the L₀-expressible well-formedness parts (functional `Bnd`; coefficients of known variables). Feas is a property of Σ_S, not of Inv_S.
- **Ops and observers** are as in B3. `tighten(k, a, b)`, `tightenOrClip` and `envOf(a)` / `entails(a, b)` take a **linear form** `a ∈ ℚ^X` whose support size is unbounded.

**Presentation gap (not the decisive point).** FS-13 says an `Arg_o` is a tuple of storable values. M-in (FS-11.2) and L-70 speak of sequence- and set-valued arguments, but FS-7 gives an invocation only a fixed-length `args` list plus a witness, and FS-11.2 M-obs gives an observer query only `$i` parameters. So an unbounded linear form cannot be passed to a program faithfully, and it cannot be passed to an observer at all. Section 3 does **not** rely on this gap. The obstruction already holds for linear forms with **one** variable, and any presentation must pass those as fixed tuples `(x, p, q)`.

## 2. Construction attempt

The parts that can be built are routine: a frozen K with heads `Var`, `Coef`, `Bnd`; `addVar`/`removeVar`/`relax` as programs; `env` and `dim` maintained in auxiliary heads, with values supplied by witnesses (M-wit) and checked by guards. Two things block it.

1. **Feasibility and optimality checks (open).** `tighten` must reject exactly the infeasible cases (obligation 2), and maintained envelopes must be exact (obligation 3). With Β₀'s `+`, `−` only (L-12), an L₀ guard can check a Farkas or LP-duality certificate only if every product `a_i·x_i` is itself certified, for example by a doubling chain supplied as witness. That chain is quadratic in bit length, while the witness cap is linear (L-27). Whether some other certificate fits the cap is **open**. It is not needed for the outcome.
2. **`envOf` (decisive, §3).** An observer answers by one L₀ query with no witness (M-obs). The query must produce `inf/sup` of an arbitrary linear form chosen at query time.

## 3. The obstruction

**Lemma (machine-checked: `Quintessence.Validation.BI3.Magnitude.evalQC_mag`, `L0E_evalQ_mag`, `no_product_output`).** Let `q` be any L₀ query, and let `B` bound the magnitudes of the local domain, the arguments, the principal and the output constants. The magnitude of an `Int` is `|z|`; the magnitude of a `Str` is its length. Then every `Int` in every tuple of `evalQC q S P` (the L0E machine's `evalQ`) has `|z| ≤ tszL(ū)·B`, where `tszL(ū)` counts the leaves of the output terms. Hence, if `M > tszL(ū)` and every magnitude is at most `N ≥ 1`, then neither `M·N` nor `−M·N` is ever an output.

Why it holds: query outputs are terms over variables bound in the local domain D (FS-4.3). Β₀ builds new `Int`s only with `+`, `−` and `len`. `#` and `Σ` only *test* a candidate already bound in D (FS-4.3; Lean `evalDC`), so they produce no new values.

**Theorem (informal assembly).** No template K accommodates PE, at any τ, κ, ν.
1. Suppose K accommodates PE. Let `Q = Q_envOf[θ]` and set `M := tszL(Q.out) + 1`. This depends on K only.
2. The S-run `addVar(x)`, `tighten(k1, 1·x, M)`, `tighten(k2, −1·x, −M)` succeeds in S, giving `P = {x = M}`. By A3(a) the honest invocations are admitted, so by A2 there is a K-reachable σ with `α(θ, σ)` equal to that state.
3. Let `N` exceed every magnitude in `F|V_K[θ]` at σ, every magnitude among the constants of `Q`, and `len("x")`. Call `envOf` with the single-variable form `N·x`, passed as `(x, N, 1)` or any encoding whose values have magnitude ≤ N. The domain of `Q` is contained in `F|V_K` values, constants and arguments, so every magnitude is at most N.
4. By A4, `dec(evalQ(Q, F|V_K, in(arg)))` must equal `envOf(N·x) = [M·N, M·N]`. In lowest terms the numerator is `M·N`; in any `(p, q)` form with `q ≥ 1` it satisfies `|p| ≥ M·N`, and a `Str` presentation fares no better.
5. The lemma says no `Int` of magnitude ≥ `M·N` appears in the query output. The decoder library (FS-11.2) has no arithmetic: every `Int` a decoder outputs occurs in its input relation (by inspection of the table). This contradicts step 4. ∎

Status of the parts:

| Obligation | Status |
|---|---|
| Magnitude bound for every L₀ query on L0E's evaluator | **machine-checked** (`evalQC_mag`, `no_product_output`) |
| Decoders introduce no new `Int` | informal (inspection of the FS-11.2 table; the Lean decoder model was not used) |
| Steps 1–4 (reachability of `{x = M}` from A2/A3; choice of N; A4) | informal |
| Feasibility and optimality checks with witnesses within L-27 | **open** (not needed) |

The obstruction does not depend on ℚ. It recurs for any structure whose observers must return a product of a query argument with stored data. It is the observer-side form of L-12 ("no integer multiplication"). FS-14 has no witness channel for observers, so the KV-`append` witness workaround that L-12 mentions is not available.

## 4. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Stored constraints can be held exactly (Int pairs); no loss |
| 2 | Identity preservation | Constraint identity by key `k` is representable; `relax(k)` of a redundant constraint is a plain `Dl` |
| 3 | Relationship preservation | Variables and constraints are relations; fine |
| 4 | Operational completeness | **Fails**: `envOf` cannot be realised (§3); `tighten`'s exact infeasibility test is open |
| 5 | Semantic correctness | Fails with 4 |
| 6 | Invariant preservation | Feas is not L₀-expressible as a constraint over Int atoms without LP (open). It would have to be maintained by guarded programs |
| 7 | Composability | Not assessed (no K) |
| 8 | Computational complexity | Not assessed: no K. FS-12 under χ = nc is unvalidated anyway (L-96) |
| 9 | Storage complexity | Not assessed |
| 10 | Failure semantics | `Exists`/`Unknown`/`InUse` are expressible guards; `Infeasible` is not (open) |

## 5. Costs

There is no template, so FS-12 costs are undefined. Nothing in §3 uses FS-12.

## 6. Outcome

**Not accommodated (inherent).** The cause is in the candidate, not in the construction: Β₀ is closed under `+`/`−` (FS-1.3, L-12), and observers are single witness-free L₀ queries (FS-11.2 M-obs). The core lemma is machine-checked; the assembly is informal. Stage E classification (for the orchestrator): **insufficient expressiveness** (missing primitive: multiplication, or a witness channel for observers).
