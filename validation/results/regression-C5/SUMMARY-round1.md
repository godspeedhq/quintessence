# Regression of the round-1 cases on C-5.6 v1: summary

- **Kind.** This is a regression re-run (`validation/regression/README.md`), not independent validation. Every case was disclosed after the C-4.12 freeze. C-5 was designed with these cases in view: C-5.6 §0.3 cites them as forcing, and §4 states the designer's expected outcomes. Passing them shows only that C-5.6 does what it was built to do.
- **Frozen version.** C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`, commit 045c877, SHA-256 of the committed blob `31b3bc1d…cad72a`). Not modified.
- **Cases.** Withheld v1 C1–C9 (`validation/disclosed/withheld/challenges-v1.md`, SHA-256 `49f9aaf4…1c5f03`) and blind invention v1 B1–B6, recorded as BI-1..BI-6 (`validation/disclosed/blind-invention/inventions-v1.md`, SHA-256 `2d625b92…6a4a6279`).
- **Prior results.** `validation/results/round1/*.md` against C-4.12 v1, and F-027.
- **Method.** For each case, start from the round-1 result:
  - cases that failed, or had declared gaps, because of L-70 or L-12 were rebuilt where C-5.6 bears on them, with a small kernel check of the new L₅ queries on the C5 model's evaluator;
  - atom-only cases were carried over by the transfer argument (§2).
  - Round 1's heavy Lean was not re-run.
- **Date.** 2026-12-18.

## 1. Outcomes

| Id | Round 1 (C-4.12) | C-5.6 | Change | What decides it |
|---|---|---|---|---|
| C1 | Accommodated (informal), partial | Accommodated (informal), less partial | improved | LET-Σ makes pointwise SUM/COUNT observers. Round 1's open `AGG` design is not needed |
| C2 | Accommodated (informal) | Accommodated (informal) | none | atom-only; distribution (L-1/L-18) and grades unchanged |
| C3 | Accommodated (informal) | Accommodated (informal) | improved | inner-product estimate built (`·`, LET-Σ). Arithmetic hash family still out (no remainder) |
| C4 | Not accommodated (construction failure) | Not accommodated (construction failure) | narrower | set and map arguments are statable, and `euler` is an observer; `betti` is still not constructed. Unbounded dimension is still exponential (output size) |
| C5 | Accommodated (informal) | Accommodated (informal) | none | R-COST not met (amortised bounds, χ = nc) |
| C6 | Accommodated at unacceptable cost | Accommodated at unacceptable cost | none | content names cannot be computed for new nodes inside one invocation, and a witness breaks the linear cap. Naive IFP row. No R-ORD |
| C7 | Accommodated at unacceptable cost | **Accommodated (informal)** | **improved** | `·` removes the Θ(log U) squaring chains. The certified operation form of `nearest` reaches grade O(1) [IA]. The observer form is now expressible but costs Θ(N²) |
| C8 | Accommodated at unacceptable cost | Accommodated at unacceptable cost | none | cyclic content cannot be hashed bottom-up; R-ORD, R-COST, A6-w |
| C9 | Accommodated (informal) | Accommodated (informal) | none | R-COST, L-96 |
| BI-1 | Accommodated (informal) | Accommodated (informal) | none | atom-only; Ident handles still fail step 8 (`dead`) |
| BI-2 | Not accommodated (inherent) | **Accommodated (informal)** | **improved** | `Seq` arguments for `mk`; `sat` over a term-graph formula by IFP. Conditional on U-3 (accepted here) |
| BI-3 | Not accommodated (inherent) | Not accommodated (construction failure) | improved (barrier gone) | round 1's magnitude lemma fails on L₅. General `envOf`/`entails` observers and lowest-terms output are not constructed |
| BI-4 | Accommodated (informal) | Accommodated (informal) | none | R-COST (family-uniform bounds); FS-7 step 10 |
| BI-5 | Not accommodated (inherent), literal reading | **Accommodated (informal)** | **improved** | `t′ : Seq(Str)`; `eq` via the projection lemma with LET-Σ ranks |
| BI-6 | Not accommodated (inherent) | Not accommodated (inherent) | narrower | set handles work (re-anchoring machine-checked on an instance); `stemBase` output size remains (conditional on a cited result) |

Totals on C-5.6:

| Outcome | Count |
|---|---|
| Accommodated (machine-checked) | 0 |
| Accommodated (informal) | 10 |
| Accommodated at unacceptable cost | 2 |
| Not accommodated (construction failure) | 2 |
| Not accommodated (inherent) | 1 |
| Challenge ill-posed | 0 |

The round-1 totals were 0 / 7 / 3 / 1 / 4 / 0.

**Regressions (worse outcomes): none.** No case moved to a worse category, and no round-1 obligation lost status. Two category moves need comment:
- **BI-3 (inherent → construction failure).** This is an improvement in the sense that the proof of impossibility is gone. It is not an accommodation.
- **C7 (unacceptable cost → informal).** This rests on an informal certificate argument for the operation form, which is not built. It keeps round 1's choice of `nearest` as an operation. On the observer reading the case stays at unacceptable cost.

## 2. Transfer argument for atom-only constructions

Every round-1 template of C2, C5, C6, C8, C9, BI-1 and BI-4 is atom-only: it has no collection arguments and uses no `·`, `++`, `ser`, `H` or let. So are the unchanged parts of the other cases. For these, C-5.6 §3.1(d) gives the following, all [MC-C5] on the C5 model (`formal/lean/Quintessence/C5/`):
- `invoke_up_L0E5` (`Cost5.lean`): C-5's `invoke` over `L5 H E₅^{64}` on atom arguments is the embedding of C-4.12's `C43.invoke C412.L0E` (the machine round 1 used), for every `H`. Labels, post-states, outputs and allocator choices are the same.
- `metaCommitR_up_L0E5` and `reachableR_up_L0E5` (`MetaUpR.lean`): meta-commits embed, and every C-4.12-reachable state (repaired batches) embeds to a C-5-reachable state.
- `costE5_up` and `costQU5_up` (`Cost5.lean`): per-formula E₅ = E₀ at every `u`. C-5.6's let-prefix query cost (V17-1) is the identity on let-free queries (§3.1(d)).

Applying these theorems to the concrete round-1 runs is **[IA]**. The theorems are general, but the instantiations were not re-run.

The composition into FS-12.6 host charges and FS-12.9's inequalities is also [IA], because FS-12.6 and FS-12.9 are not modelled (§1.0F F-64). On that composition:
- **Positive** grade claims survive, because C-5.6's additive input allowance `c·‖ā_t‖_{w_H}` only enlarges right-hand sides, and atom arguments were already charged.
- **Negative** claims are not covered by this argument (§3.1(d)). These are round 1's "no grade" and "unacceptable" findings in C6, C7 and C8, so each was re-argued in its own file.
- **Fix 62** narrows the reference RAM's unit-cost word operations (no division or remainder). The round-1 references checked here (`R_UF`, the pairing heap, RGA, tabulation Count-Min, the R-tree, Bryant's manager) need at most a constant-factor rewrite [IA].

## 3. Lean (C5 model, kernel evaluation of L₅ queries)

All files are new, under `formal/lean/Quintessence/Validation/RegC5/`, and were checked one at a time with `scripts/leancheck.ps1` under the Lean lock. Each file evaluates the C5 model's `evalQ` on a hand-written `V_K` content by `decide +kernel`. None installs programs or checks A0–A5, and none is a cost result (E₅ is not ported for let queries; §1.0F F-31 is DEV pending M-16). The stand-in `H` is irrelevant here, because no query uses `H`.

| File | Checks | Status |
|---|---|---|
| `C1/Sum.lean` | SUM/COUNT observers | **checked**: errors 0, peak 774 MB, 26 s, not killed; axioms `propext` only (5 theorems). An earlier version with a larger domain was killed at 12.6 GB (lowfree) |
| `C3/InnerProduct.lean` | inner-product estimate | **checked**: errors 0, peak 473 MB, 10 s, not killed; axioms `propext` only (2 theorems) |
| `C4/SetArgs.lean` | `mem` with `Set(Int)`, `euler` by LET-Σ, `isSimplicial` with `Map(Int; Int)` | **checked**: errors 0, peak 676 MB, 10 s, not killed; axioms `propext` only (6 theorems) |
| `C7/Nearest.lean` | Euclidean `nearest` observer on round 1's half-plane family | **checked**: errors 0, peak 465 MB, 10 s, not killed; axioms `propext` only (4 theorems) |
| `BI2/Sat.lean` | HML `sat` over a term-graph argument by IFP | **checked**: errors 0, peak 461 MB, 12 s, not killed; axioms `propext` only (6 theorems) |
| `BI3/Product.lean` | round 1's obstruction instance outputs `M·N` | **checked**: errors 0, peak 535 MB, 7 s, not killed; axioms `propext` only (2 theorems) |
| `BI5/Eq.lean` | `eq(t, t′)` with `t′ : Seq(Str)` on B5's example | **checked**: errors 0, peak 375 MB, 7 s, not killed; axioms `propext` only (8 theorems) |
| `BI6/Deref.lean` | `deref` with set handles on B6's re-anchoring example | **checked**: errors 0, peak 332 MB, 4 s, not killed; axioms `propext` only (4 theorems) |

A first version of `C1/Sum.lean`, with seven `Int` values in the local domain, was killed by the watchdog at 12.6 GB (lowfree). It was rewritten once with a three-value domain. Kernel evaluation of nested quantifiers grows as `|D|^depth`, so every instance here is tiny.

## 4. Which limits still bite

- **L-70 (structured arguments): no longer bites** in any round-1 case. Every argument-blocked case (C4, BI-2, BI-5, BI-6) can now be stated. The residues are as follows:
  - U-3 (term-graph presentation, BI-2) is a grader's judgement.
  - The rest come from other limits.
- **L-12 (multiplication, hash): bites only in its amended form.** `·` resolves C3's inner product, C7's distance and BI-3's magnitude obstruction. What still bites is the absence of **division and remainder**:
  - C3's arithmetic hash family;
  - C4's GF(p) elimination;
  - BI-3's lowest-terms rationals.
- **No iteration over computed values within one evaluation.** Computed values never enter `D` (Δ9), and observers have no witness (L-105). This blocks:
  - content names for new nodes (C6);
  - canonical keys for cyclic components (C8);
  - general LP observers (BI-3);
  - cheap `eq` (BI-5).
- **Output size of fixed-arity queries** (polynomially many tuples, and polynomially many facts per invocation): C4 unbounded dimension, BI-6 `stemBase`.
- **R-COST** (naive IFP row, amortised and family-uniform bounds, χ = nc / L-96): C2, C5, C6, C8, C9, BI-4, and the polynomial grades of BI-2 and BI-5.
- **R-ORD** (canonical choice): C6, C8.
- **Out of scope by design:** distribution (C2: L-1, L-18); client-chosen Idents (BI-1); randomness (C3's probabilistic bound).

## 5. Errors in the case texts (carried from round 1, not corrected)

- **C1:** "unique normal form" is false as stated.
- **B5:** `[bca] ≠ [abc]`. `BI5/Eq.lean`'s `eq_bca` confirms this on C-5.6's evaluator.
