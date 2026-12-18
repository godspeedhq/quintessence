# R1-BI-2: Bisimulation-canonical store BC(L), regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-1 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §B2 of `validation/disclosed/blind-invention/inventions-v1.md` (SHA-256 `2d625b92…6a4a6279`) |
| Prior result | `validation/results/round1/BI-2.md` (against C-4.12 v1): **Not accommodated (inherent)** |
| Lean | `Quintessence.Validation.RegC5.BI2.Sat` (`formal/lean/Quintessence/Validation/RegC5/BI2/Sat.lean`): **checked**: errors 0, peak 461 MB, 12 s, not killed; axioms `propext` only (6 theorems) |
| **Outcome on C-5.6** | **Accommodated (informal), for finite and infinite L, provided the term-graph presentation of formulas is accepted (C-5.6 U-3; accepted here, §1)** |

## 1. What changed

Round 1's cause was L-70. `mk`/`mkCyclic` take an unbounded list, and `sat` takes an HML formula. FS-13 could carry neither, and atom codes could not be decoded. Even under a favourable witness reading, infinite L failed the witness cap. The bisimulation identity core was realisable and kernel-checked step by step on L0E.

On C-5.6:
- **`mk(a, succ : Seq(Str, Str))`** (label, target name) and **`mkCyclic(a, succ : Seq(Str, Str, Bool))`** (the flag marks `self`) are arguments, not witnesses. FS-7 step 3's witness cap therefore no longer bites on long lists, and the infinite-L failure disappears [IA]. B2's semantics reads the successor list as a set, so duplicates are harmless. Shape guards are linear in `¬∃` form (C-5.6 Δ5).
- **`sat(a, φ)`** is an observer. φ is presented as a **term graph** in four flat collections: `Top : Set(Int)`, `Neg : Map(Int; Int)`, `And : Map(Int; Int, Int)`, `Dia : Map(Int; Str, Int)`, plus a root `Int`. The argument domain is the D1 sentence "every node has exactly one kind, children are nodes, and the graph is acyclic from the root". Observers carry no domain guard (C-5.6 §4 lead), so the TC domain's cost does not enter `obs_H`. The query is one IFP over `(f, x, b)`, which adds a node's truth value once its children's values are decided. Machine-checked on the Quine atom Ω and a deadlock with three formulas: `sat1_w`, `sat1_d`, `sat2_w`, `sat2_d`, `sat3_w`, `sat3_d`.

**Presentation (U-3).** HML formulas are trees. A term graph is a labelled re-presentation (C-5.6 L-104: nested arguments must be re-presented with labels, and the specification bears the relabelling invariance). This grader accepts it as faithful: every formula has a term graph, `sat` is compositional, so its value depends only on the formula a graph unfolds to, and S's argument domain is exactly the well-formed acyclic graphs. The acceptance is recorded as a judgement, as U-3 asks. A stricter grader could reject it, and the outcome would then revert to **Not accommodated (inherent)** for `sat`.

## 2. Obligations

| Obligation | Round-1 status | C-5.6 status |
|---|---|---|
| `mk`, `mkCyclic` statable for every L | no | yes (Seq arguments); the template reads `ARG` where round 1's favourable K read `WIT` [IA, not built] |
| `sat` statable and correct | no | yes; informal in general [IA: induction on the acyclic graph, every `(f, x)` receives exactly one value]; machine-checked on one instance |
| identity core (normalisation, re-identification on `link`/`mk`, GC) | kernel-checked run on L0E (favourable reading), correctness informal | `link`, `unlink`, `unbind`, `same`, `labels` are atom-only and transfer via the embedding theorems (SUMMARY-round1.md §2, IA instantiation). `mk` changes from `WIT` to `ARG`, so its round-1 steps do **not** transfer by that theorem; informal |
| grade | none for the raw design, polynomial for the sketched normalising design | polynomial (naive IFP for bisimulation, R-COST) [IA] |

## 3. Regression?

None. **Limits that still bite:** U-3 (term-graph presentation, a grader's judgement), and the naive IFP row (R-COST) for the polynomial grade of normalisation.
