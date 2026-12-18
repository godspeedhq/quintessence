# R1-BI-6: Closure-generated concept store, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-1 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §B6 of `validation/disclosed/blind-invention/inventions-v1.md` (SHA-256 `2d625b92…6a4a6279`) |
| Prior result | `validation/results/round1/BI-6.md` (against C-4.12 v1): **Not accommodated (inherent)** |
| Lean | `Quintessence.Validation.RegC5.BI6.Deref` (`formal/lean/Quintessence/Validation/RegC5/BI6/Deref.lean`): **checked**: errors 0, peak 332 MB, 4 s, not killed; axioms `propext` only (4 theorems) |
| **Outcome on C-5.6** | **Not accommodated (inherent), unchanged category, narrower reason: `stemBase()` only (conditional on a cited result)** |

## 1. What changed

Round 1 had two independent obstacles. (i) Handles and the arguments `Y`/`X` of `addObject`/`addAttribute` and `implies` are finite sets of unbounded size, which FS-13 could not pass (L-70). So five of six observers (`deref`, `leq`, `meet`, `join`, `implies`) could not be stated. (ii) `stemBase()` can be exponentially large (Kuznetsov 2004, [UNVERIFIED (medium)]), while a fixed-arity query returns at most `|D|^k` tuples.

On C-5.6:
- **(i) is closed.** A handle is `(kind : Str, η : Set(Str))`, and `addObject(g, Y : Set(Str))` takes its set as an argument, so the witness of round 1 §2 is no longer needed. Round 1's observer formulas (§2, "if a handle could be passed") become queries as written, with `ARG_0` in place of the relation `H`. Machine-checked on B6's identity example: `before_intent` and `before_extent` (the intent handle `{m1}` and the extent handle `{g1, g2}` denote the same concept), and `after_intent` and `after_extent` (after `setIncidence(g1, m1, 0)` they denote `({g2}, {m1, m2})` and `({g1, g2}, ∅)`). That is the re-anchoring semantics, with handles of any size. `leq`, `meet`, `join` and `implies` are FO over the same formulas [IA, not built].
- **(ii) is unchanged.** Output size is independent of arguments. LET-CAT does not escape it: one CAT value has at most `|D|^k` pieces of polynomial size (C-5.6 §3.1(f)). A template that keeps the stem base materialised would have to insert exponentially many facts in one invocation when an incidence change blows it up, and one invocation inserts at most polynomially many (round1/C4.md §4.1(2)'s argument) [IA]. So `stemBase` is still not accommodated, conditional on the cited result. C-5.6 §4 expects exactly this.

U-4 (entities inside sets passed back) does not arise: handles hold `Str` values, not entities.

## 2. Obligations

| Obligation | Round-1 status | C-5.6 status |
|---|---|---|
| interface statable (`addObject`, `addAttribute`, handle observers, `implies`) | no | yes |
| 1 `deref` on the current state; 2 anchoring honoured | by construction, if a handle could be passed; bounded fragment kernel-checked on L0E | by construction [IA]; machine-checked on B6's example with set handles |
| 3 `meet`/`join` closure definitions | informal design | informal [IA], not built |
| 4 `implies` | informal design | informal [IA], not built |
| 4 `stemBase` exact | not accommodated (conditional) | not accommodated (conditional, unchanged) |

## 3. Regression?

None. **Limits that still bite:** the output-size bound of fixed-arity queries (polynomially many tuples per evaluation, polynomially many facts per invocation). This is not an L-70 or L-12 issue.
