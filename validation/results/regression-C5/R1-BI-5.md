# R1-BI-5: Trace-identity event store TR(Σ, D), regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-1 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §B5 of `validation/disclosed/blind-invention/inventions-v1.md` (SHA-256 `2d625b92…6a4a6279`) |
| Prior result | `validation/results/round1/BI-5.md` (against C-4.12 v1): **Not accommodated (inherent), literal reading R-b** |
| Lean | `Quintessence.Validation.RegC5.BI5.Eq` (`formal/lean/Quintessence/Validation/RegC5/BI5/Eq.lean`): **checked**: errors 0, peak 375 MB, 7 s, not killed; axioms `propext` only (8 theorems) |
| **Outcome on C-5.6** | **Accommodated (informal), on both readings of `eq`** |

## 1. What changed

Round 1 failed only on the literal reading R-b of `eq(t, t′)`, where `t′` is a client trace that FS-13 could not pass (L-70). Everything else (`append`, `undo`, `undoEvent`, `before`, `proj_A`, `foata`, `count`, canonical storage) was Accommodated (informal) for every finite `(Σ, D)`.

On C-5.6, `t′ : Seq(Str)` is an argument. M-in passes it as `{(i, aᵢ)}` with 1-based `Int` positions (Fix 48), read through `ARG_0`. `eq` is one observer query over round 1's representation (`Clk`, `Last`). It checks three conditions:
- (E0) every letter of `t′` is in Σ;
- (E1) letter counts agree, with each count a LET-Σ over positions;
- (E2) for every dependent pair `(a, b)` and positions `p < q` of `t′` with letters `a`, `b`, the event `(a, i)` is below `(b, j)` in `dep(t)`, where `i` and `j` are the occurrence ranks (LET-Σ counts of earlier positions).

**Correctness** [IA]. By the projection lemma (B5's text), `[t′] = t` iff `proj_{a,b}(t′) = proj_{a,b}(t)` for all `(a, b) ∈ D`. For dependent `a ≠ b`, two words over `{a, b}` are equal iff their letter counts agree and every pair of occurrences is in the same order. In `dep(t)` dependent events are comparable (T1), so (E2), applied to both orders of each pair (D is symmetric), is exactly order agreement, and (E1) is count agreement.

**Machine-checked on B5's example** (`Σ = {a,b,c}`, `a D c`, `t = [abc]`): `eq_abc`, `eq_bac`, `eq_acb` (true); `eq_bca`, `eq_cab` (false; `bca` is the challenge-text error that round 1 recorded); `eq_ab`, `eq_abcc` (wrong counts); `eq_abcd` (letter outside Σ).

**Cost** [IA]: O(m²) pairs of positions, each with two O(m) rank sums, so O(m³) E₅ steps on a word of length `m` as written. A reference that computes the Foata normal form of `t′` and compares runs in O(m·|Σ|). That is a polynomial factor, not constant. A cheaper template could take each position's rank as a witness, but observers have no witness (L-105). So `eq` on R-b is at polynomial grade; round 1 gave no grade for the observers either. The cost is not machine-checked (E₅ not ported for let queries).

## 2. Obligations

| Obligation | Round-1 status | C-5.6 status |
|---|---|---|
| 1 `eq` identifies exactly the ≡_I classes (R-b) | not statable | informal in general; machine-checked on B5's example |
| 1 on R-a (state identity) | informal, canonical storage (MC instances) | unchanged |
| 2 `undo` accepts exactly the maximal events; 3 `before` representative-independent; 4 invariance under I-commutation | informal; L0E runs kernel-checked | unchanged; atom-only programs transfer via the embedding theorems (SUMMARY-round1.md §2) [IA instantiation, not re-run] |

## 3. Regression?

None. **Limits that still bite:** L-105 for a cheaper `eq` (no witness channel for observers), and R-COST for grades. L-70 no longer bites.
