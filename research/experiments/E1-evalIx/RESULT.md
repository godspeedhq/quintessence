# E1: an indexed L₅ evaluator, provably equal to the C5 evaluator

Tooling item E1 of `research/findings/F-029-C6-requirements.md` (§6.3 item 1; G9 of F-028).
Date: 2026-12-19. Branch `research/stage-0-orientation`. Nothing committed.

## 1. Summary

| Item | Result |
|---|---|
| Code | `formal/lean/Quintessence/C5/EvalIx.lean` (new; imports `C5.L5` only; no existing file changed) |
| Theorems | `evalIx_eq_evalD`, `letEnvIx_eq_letEnv`, `evalIxS_eq_eval`, `evalQIx_eq_evalQ`. **No hypotheses**: full equality for every formula, query, `H`, `D`, `N`, `S`, `P`, assignment and relation assignment. No fragment restriction |
| Axioms | `[propext, Classical.choice, Quot.sound]` (Lean's standard three). No `sorry`, `admit`, added axiom or `native_decide` |
| Effect on kernel checks | The SQLite R-1 guards (`vAdj`: seven nested `∃`) and the TC observer scan `scanTC` now kernel-check: peaks 244–1 532 MB, 2–18 s per file. The same facts on the old evaluator were killed at an 8 000 MB cap after 76–77 s (and at about 12.4 GB on 2026-12-18) |
| Effect on `#eval` | `scanTC` on the largest R-1 instance: 84.3 s → 93 ms; `vAdj`: 26.9 s → 4 ms. Whole file: old 190 s, new 2 s |
| Not done | Semi-naive IFP; BFS for TC (TC is memoised, not reachability-restricted); hash indexes (selection is a linear filter); E₅ cost (`costQU5`) is untouched |

## 2. Design

The old evaluator `C5.evalD` (`C5/L5.lean`) ranges every `∃`/`∀` over `domS D N s`, every
`COUNT`/`SUM`/let/query over `tuples D N s̄`, and evaluates the TC body `edge a b` from scratch
inside every IFP stage of `tcReach` (each stage calls `edge` for every candidate and every
member of the stage). `evalIx` has the same signature and computes the same function, with
three changes. Everything else (the IFP clause included) is `evalD`'s clause with `evalIx` in
place of `evalD`.

**(a) Guards (active domain by bound prefix).** `gd H S P ρ pol bs env x φ : Option (List Val)`
returns a list `C` that contains every value `x` takes in an assignment that agrees with `env`
outside `x :: bs` and gives `φ` the truth value `pol`:

* a relation atom `R(t̄)` (`rel`, `wit`, `xrel`, `argRel`) with `tᵢ = var x`, at polarity
  `true`, gives the `i`-th column of the rows of `R` that agree, at every other position `j`,
  with `val(tⱼ)` whenever `tⱼ` mentions no variable of `x :: bs` (`atomG`, `rowOK`, `keyOf`).
  This is an index join by bound prefix, done as a linear filter over the rows;
* `¬` flips the polarity; `∧` at `true` (and `∨` at `false`) takes the first conjunct that has
  a guard; `∨` at `true` (and `∧` at `false`) needs a guard from both sides and takes the union;
  `∃y` at `true` and `∀y` at `false` look inside with `y` added to `bs` (if `y ≠ x`); a let
  binding `y` looks into its body with `y` added to `bs` (if `y ≠ x`);
* everything else (equalities, `<`, IFP, TC, COUNT, SUM, `invoked`) gives `none`.

`∃x:s.φ` then ranges over `domS D N s` filtered by membership in `C` (`domG`; the order of
`domS` is kept); `∀x:s.φ` likewise with the polarity-`false` guard. With no guard the full
`domS` is used (the semantic fallback). Multi-variable ranges use `tuplesG`: variable by
variable, each guarded with the earlier ones bound (so a later variable can be selected by an
earlier one's value), falling back to `domS` when a name repeats later in the list.

**(b) Memoised TC.** The TC clause builds, once per TC evaluation, the table
`a ↦ succ(a)` over the candidate tuples `tuples D N s̄`, where `succ(a)` is the list of guarded
targets `b` (`tuplesG` over the target variables with `a` bound) that satisfy the body. The
unchanged `tcReachC` (C48's corrected closure) then runs with `edge a b := b ∈ succ(a)`, a list
lookup. The body is evaluated `Σ_a |guard targets(a)|` times instead of once per (stage,
candidate, stage member).

**(c) Queries and sentences.** `evalQIx` enumerates the output variables with `tuplesG`, filters
by `evalIx`, and reads the outputs under `letEnvIx` (the let prefix evaluated with `evalIx` and
`tuplesG`). `evalIxS` is `eval` with `evalIx`. `dom` and `numBound` are the old ones.

Why this design: the guard is a *superset* filter, so equality needs only soundness of the
guard (never completeness); lists keep their order because filtering preserves order; and the
TC change is a pointwise-equal edge relation, so the existing closure is reused rather than
re-proved.

## 3. Theorems (all in `formal/lean/Quintessence/C5/EvalIx.lean`, namespace `Quintessence.C5.Ix`)

Main results; `H D N S P` are section variables (any `H : Str → Str`, `D : List Val`,
`N : Nat`, `S : Struct`, `P : Params`):

```lean
theorem evalIx_eq_evalD : ∀ (φ : Formula) (env : Nat → Val) (ρ : Nat → List (List Val)),
    evalIx H D N S P φ env ρ = evalD H D N S P φ env ρ

theorem letEnvIx_eq_letEnv : ∀ (φ : Formula) (env : Nat → Val) (ρ : Nat → List (List Val)),
    letEnvIx H D N S P φ env ρ = letEnv H D N S P φ env ρ

theorem evalIxS_eq_eval (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) :
    evalIxS H φ S P = eval H φ S P

theorem evalQIx_eq_evalQ (H : Str → Str) (q : Query) (S : Struct) (P : Params) :
    evalQIx H q S P = evalQ H q S P
```

No hypotheses (no guardedness, active-domain or distinct-name condition): unguarded cases fall
back to the old enumeration, and the guard is used only where its soundness lemma applies. The
query equality is list equality, so answers come in the same order.

Supporting lemmas, in the same file:

* `gd_sound`: `gd H S P ρ pol bs env x φ = some C → (∀ y, y ∉ x :: bs → env' y = env y) →
  evalD H D N S P φ env' ρ = pol → env' x ∈ C`;
* `atomG_sound`, `rowOK_sound`, `varPos_get`, `evalT_congr` (a term's value depends only on
  its variables), `bindL_off`;
* `any_domG`, `all_domG`, `flatMap_filter_nil`, and `tuplesG_filter`:
  `(tuplesG … φ ns ss env).filter sat = (tuples D N ss).filter sat` for
  `sat a = evalD H D N S P φ (bindL env ns a) ρ`;
* `ifpIter_congr`, `ifpLoop_congr`, `tcReachC_congr` (closures agree when the step/edge agree
  on candidates), `adjOf_table`;
* `sumI_ite`, `sumOf_tuplesG`, `catOf_tuplesG`.

`#print axioms` for `evalIx_eq_evalD`, `evalIxS_eq_eval`, `evalQIx_eq_evalQ`: `[propext,
Classical.choice, Quot.sound]` (from core `simp` lemmas).

**Transfer pattern.** A kernel fact about `evalQIx` becomes one about `evalQ` by
`rw [← evalQIx_eq_evalQ]; exact h` (or `simp only [← evalQIx_eq_evalQ]` for conjunctions), as in
the test files.

## 4. Measurements

Instances and queries are verbatim copies of `Validation/Real/SQLite/Run.lean` (R-1), in
`C5/EvalIxTestDefs.lean`; the original file is not edited. Lean 4.36.0. Every file was checked
alone under `formal/lean/.leanlock` with a copy of `scripts/leancheck.ps1` that keeps the full
output and adds a time limit (same watchdog: working-set peak sampled every second, kill at the
cap or below 5 GB free). Peaks are working-set samples, so short spikes can be missed.

### 4.1 Kernel checks (`decide +kernel`)

| Fact | Old evaluator `evalQ` | New `evalQIx`, transferred to `evalQ` |
|---|---|---|
| `scanWit` on `mk rowsBase`, honest witness | checks: 385 MB, 4 s (`EvalIxTestOldKernel.lean`, theorem alone) | checks (`scanWit_out`) |
| guards `gFirst`, `gLast`, `vAdj` (honest, short and skipping witnesses) | **killed at the 8 000 MB cap after 77 s** (with `scanWit`); R-1 2026-12-18: killed at about 12.4 GB | checks (`guards_out`); whole file with `scanWit`: **244 MB, 2 s** |
| `scanTC` on `mkT 0` (TC descent + TC along leaves) | **killed at the 8 000 MB cap after 76 s** (`EvalIxTestOldKernelTC.lean`); never attempted in R-1 | checks (`scanTC_out`): **392 MB, 5 s** (file with this theorem alone, first version of `evalIx`, §4.2) |
| `scanTC` on `mkT 2` and `mkR 4` | not attempted (`mkT 0` already killed) | checks (`scanTC_out_more`); file with all three: **1 532 MB, 18 s** |

A correction to the R-1 record: the witnessed scan `scanWit` **by itself** kernel-checks on the
old evaluator (385 MB). R-1's killed runs also contained the guards (and, in one, the E₅ costs);
adding the guards to `scanWit` takes the old check past 8 GB. R-1 RESULT §10 item 3 says "witnessed queries with nested
existentials"; that holds for `vAdj` (seven nested `∃`), not for `scanWit` (two).

### 4.2 Compiled `#eval` (`EvalIxTestEval.lean` new, `EvalIxTestOld.lean` old)

Per-query wall time from `IO.monoMsNow` around the evaluation (closed-term extraction off).
`#eval` runs Lean's interpreter on the compiled IR; it is experimental evidence, not a proof.
Both evaluators gave identical answers on every query.

| Query | Old (ms) | New (ms) |
|---|---:|---:|
| `scanWit` | 62 | 38 |
| `gFirst` | 20 | 8 |
| `gLast` | 108 | 4 |
| `vAdj` (honest) | 26 945 | 4 |
| `gLast` (short witness) | 20 | 1 |
| `vAdj` (skipping witness) | 17 350 | 2 |
| `scanObs` | 1 | 1 |
| `getQ` | 2 | 2 |
| `scanTC` on `mkT 0` | 4 118 | 34 |
| `scanTC` on `mkT 2` | 84 255 | 93 |
| `scanTC` on `mkR 4` | 54 531 | 45 |
| **Whole file** (incl. Lean start-up) | **190 s**, 278 MB | **2 s**, 240 MB |

A first version of `evalIx` built the TC successor table inside the edge closure, and compiled
code then rebuilt it on every edge test (`scanTC`: 355, 3 099 and 1 402 ms). Binding the table
with `let` outside the closure gave the figures above. The kernel does not share `let` values
the same way (it substitutes them), which is one reason the kernel TC check is slower than
`#eval`. The equality theorems were re-checked after the change.

### 4.3 Files

| File | Role | Result |
|---|---|---|
| `C5/EvalIx.lean` | evaluator and proofs | errors 0, 341 MB, 6 s |
| `C5/EvalIxTestDefs.lean` | copied R-1 instances | built with `lake build Quintessence.C5.EvalIxTestDefs` (also builds `EvalIx`): 337 MB, 7 s |
| `C5/EvalIxTestKernel.lean` | `scanWit_out`, `guards_out`, axiom prints | errors 0, 244 MB, 2 s |
| `C5/EvalIxTestKernelTC.lean` | `scanTC_out`, `scanTC_out_more` | errors 0, 1 532 MB, 18 s |
| `C5/EvalIxTestEval.lean` | `#eval`, new | errors 0, 240 MB, 2 s |
| `C5/EvalIxTestOld.lean` | `#eval`, old | errors 0, 278 MB, 190 s |
| `C5/EvalIxTestOldKernel.lean` | resource control (old) | **killed** at 8 000 MB cap, 77 s. Not a check; do not build |
| `C5/EvalIxTestOldKernelTC.lean` | resource control (old) | **killed** at 8 000 MB cap, 76 s. Not a check; do not build |

The two control files contain theorems that do not check within the cap. They are kept as the
record of the comparison. None of these files is imported by `Quintessence.lean`.

## 5. Limits

1. **Guards cover relation atoms only.** `x = t` gives no guard, and neither does an atom whose
   `x`-argument is a compound term (`WIT_1(x + 1, y)` guards `y` but not `x`). A query whose
   variables are constrained only by equalities or arithmetic still enumerates `D`.
2. **Selection is a linear filter, not a hash index.** Each guarded quantifier scans the rows of
   its guard relation and the domain once per binding of the enclosing variables. It is the
   active-domain restriction plus prefix selection, not O(1) lookup. Cost in the kernel is
   polynomial in the sizes involved rather than in `|D|^(nesting)`, but it is not linear.
3. **TC is memoised, not reachability-restricted.** The successor table is built for every
   candidate tuple, not only those reachable from the start, and `tcReachC`'s IFP stages still
   scan all candidates. A BFS from the ground start (F-029 §6.3 item 1) would need a separate
   correctness proof against `tcReachC_iff`; it was not done. For TC over pairs (Redis
   `zrangeIdx`) the candidate set is `|D|²`, and that will dominate.
4. **IFP is not semi-naive.** The IFP clause is `evalD`'s with an indexed body.
5. **The domain itself is unchanged.** `dom` and `numBound` are the old functions, and the
   `Num` sort still ranges over `0..N`. A COUNT/SUM variable of sort `Num` has no guard.
6. **Cost is not covered.** `costQU5` and E₅ still use the old enumerations; the R-1 cost
   figures remain `#eval`-only. An indexed cost function would need its own equality theorem.
7. **Measured on one real-structure test (SQLite R-1).** Redis `RunRange.lean` (TC over pairs)
   and the other cases were not re-run.
8. Peaks are one-second samples; the 8 000 MB kills used a lower cap than the project's
   20 GB default, chosen so that the controls would not take the machine's free memory.

## Orchestrator note (2026-12-19)

The two old-evaluator control files `EvalIxTestOldKernel.lean` and `EvalIxTestOldKernelTC.lean` (deliberately memory-exhausting; killed under an 8 000 MB cap) were moved out of the Lean source tree to `research/experiments/E1-evalIx/controls/*.lean.txt`, so that no build can pick them up. To reproduce, copy one back to `formal/lean/Quintessence/C5/` and check it alone with `scripts/leancheck.ps1` under a reduced cap.

Independent re-check by the orchestrator, one file per `scripts/leancheck.ps1` run under the lock: `EvalIx.lean` errors 0, 339 MB; `EvalIxTestKernel.lean` errors 0, 324 MB; `EvalIxTestKernelTC.lean` errors 0, 1 532 MB.
