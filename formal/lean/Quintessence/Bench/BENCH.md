# Bench: template-level evaluation of the C-6 Lean model, and the A0–A6 checker

Task source: `research/findings/F-031-stage-e-failure-analysis-C6.md` §7.1 item 4, §7.2 item 6, §9 R7-14.
Toolchain `leanprover/lean4:v4.36.0`. Every check was run by `scripts/leancheck.ps1 -CapMB 8000`
(one file per run, under `formal/lean/.leanlock`). Each imported Bench module was built by a
single-module `lake build Quintessence.Bench.<M>` under the same lock and a watchdog that sums
the working sets of all `lean.exe` processes. The pass criterion is the **3000 MB** peak that
F-031 sets; 8000 MB was only the kill cap.

Labels: **[MC]** machine-checked theorem (kernel), **[Exp]** experimental result (measured,
`#eval` or watchdog), **[IA]** informal argument, **[Eng]** engineering decision.

## 0. Why the earlier attempt failed, and the fix

- [IA] `readQ` (V4-I6) has five output variables. The reference `evalQ6` enumerates
  `D_int³ × D_str²` (about 8³·7² ≈ 25 000 tuples at the example states) and evaluates the
  eight-row disjunction on each one. Kernel reduction of that ran out of memory.
- [IA] E1 (`evalQIx6`) does not help with `readQ`. Its guards come from relation atoms only.
  `readQ`'s tag and its unused components are bound by **equalities** (`tag = 5`, `b = ""`), so
  E1 still ranges over all of `D` for them. [Exp] In the interpreter, E1 was no faster than the
  reference on `readQ` (1.6 s against 1.3 s for one key of `S20`).
- [MC] **`Bench/EvalIxEq6.lean`** is a copy of `C6/EvalIx6.lean` with one extension. Its guard
  function also reads equality atoms at positive polarity (`eqG`):
  - `x = t`, where `t` is fixed by the current assignment, guards `x` to `[t]`;
  - a ground equality that is false guards to `[]`, so once the tag is bound the other seven
    rows are pruned.

  Soundness is `eqG_sound`; every other proof is E1's, unchanged. Main theorem:
  **`evalQE6_eq_evalQ6 : evalQE6 H q S P = evalQ6 H q S P`**, with no hypothesis, as lists.
  Check: 0 errors, peak 347 MB, 6 s. `C6/EvalIx6.lean` is untouched.
- [Eng] Method for every theorem below: `decide +kernel` on `evalQE6`, then
  `simpa only [evalQE6_eq_evalQ6]`. Each statement is therefore about the C-6 model's
  **reference** evaluator `evalQ6`, and no `#eval` result enters any proof.

## 1. Benchmark table

| Target | State size | Method | Peak MB | s | vs 3000 MB | Cross-check |
|---|---|---|---|---|---|---|
| **B1** V4-I6 `readQ`, 8 keys × 3 states (`Bench/I6Read.lean`) | `S20`: 21 facts; `S20b`, `S20o`: 22 facts (base down / overlay down) | [MC] `decide +kernel` on `evalQE6`, transferred to `evalQ6` (`readQ_S20`, `readQ_S20b`, `readQ_S20o`) | **1216** | 29 | **PASS** | (a) [MC] `Bench/I6RefTiny.lean`: the reference `evalQ6` decided directly by the kernel on the empty state (`readRef_S0`), same answer as `evalQE6` (`readE_S0`). Peak **3026 MB**, 30 s: this tiny reference check is itself just **over** 3000 MB. (b) [Exp] `#eval` of the reference on all 24 reads of B1 gives the expected answers (about 10 s per state; `Bench/I6ReadEval.lean`). (c) Expected answers derived by hand from V4-I6 §2's `read` clauses, one key per outcome class (tags 0–7) |
| **B2** V4-C11 crash durable-entry query `durQ` (`Bench/C11Durable.lean`) | 21 facts (9 `DEnt`, 10 `PO`, 2 `J`); 3 crash choices | [MC] same method (`durQ_A`, `durQ_B`, `durQ_C`: same set as the expected one, and no duplicates) | **445** | 7 | **PASS** | (a) [MC] `Bench/C11RefTiny.lean`: the reference decided directly on 3-fact states (`durRef_T0`, `durRef_T1`), with the same answers from `evalQE6`. Peak 253 MB, 3 s. (b) [Exp] `#eval`: reference, E1 and `evalQE6` all give `expA` on `SA` (`Bench/C11DurableEval.lean`) |
| B3 component: bounded A4 for I6 `read` (`Bench/I6A4.lean`) | 217 S-states (1 key, ≤ 2 ops) and 25 S-states (2 keys, ≤ 1 op); ≤ 6 facts each | [MC] per-first-op `decide +kernel` on `evalQE6`, transferred to `evalQ6` (`a4_*_ref`); non-vacuity `a4_nonvacuous` | **1522** | 78 | PASS | [Exp] `#eval` to deeper bounds: 1 key ≤ 3 ops (3 219 states) and 2 keys ≤ 2 ops (613 states, 1 226 reads), all `ok = true`, 9.2 s and 3.4 s (`Bench/I6A4Eval.lean`) |

Builds (watchdog, summed `lean.exe`): `EvalIxEq6` 350 MB; `I6States` 240 MB; `C11Defs` 240 MB;
`Validation.V4.I6.Queries` 364 MB; `I6A4Defs` 1152 MB (160 s, almost all of it rebuilding
`Validation.V4.I6.Overlay`, which had no `.olean`). `AxiomsCheck.lean`: 747 MB, 13 s.

### Scaling, [Exp] (interpreter `#eval`, `evalQE6`)

| Query | Facts | Reads | ms |
|---|---|---|---|
| I6 `readQ` | 21 | 8 | 30–100 |
| I6 `readQ` (`bigS`) | 100 / 500 / 2000 | 5 | 237 / 2 671 / 41 391 |
| C11 `durQ` | 21 | whole query | 7–33 |
| C11 `durQ` (`bigS`) | 90 / 450 | whole query | 106 / 1 578 (E1: 1 611) |

[IA] Growth is roughly quadratic in `|D|`, from the `dedup` in `dom6` and the list-membership
guard filter `domG`. This evaluator is a checking device, not a model of E₆ cost.

### Still infeasible, and why

- [Exp] The reference evaluator decided **directly** by the kernel at 20+ facts was not attempted.
  At **0** facts it already peaks at 3026 MB; the earlier attempt at 4 facts was killed at 3000 MB.
  [IA] The transfer through `evalQE6_eq_evalQ6` makes it unnecessary.
- [IA] `evalQE6` does not help a query whose output variables are bound only by arithmetic,
  `<`, or aggregates. The guards are still only relation atoms plus equalities with a fixed side.
- [Exp] `#eval` (interpreter) was used, not compiled code: no `precompileModules`.

## 2. B2: choice of template [Eng]

V4-C11 (rename/fsync), the namespace part of `crash(choice)`. Why this one:
- it is the query that defines the template's **post-crash state**, from which the permitted
  set, I1–I3 and P are read;
- it uses the storage idiom "last pending op with index ≤ j, else the durable copy", written as
  `¬∃ j′ x′. PO(…) ∧ j < j′ ∧ j′ ≤ j_d`. V4-C6's `advance` (¬∃-argmax over LSNs), the ledger
  and the journal use the same shape;
- it joins three heads under two nested negated existentials.

Encoding choices [Eng]:
- `PO`'s optional `new` column is an Ident column, with `Ident 0` standing for "removed";
- the choice `J(d, j_d)` is presented as a head, where the template has an argument relation;
- `≤` is written `¬(j_d < j)`.

The expected sets were derived by hand from V4-C11 §2.

## 3. B3: the A0–A6 checker

**What it is.** A0–A6 are the clauses of FS-14's correctness and graded relations. The text is
frozen C-4.12 FS-14 (`foundations/frozen/C-4.12-v1/C-4.12.md` lines 1426–1490), carried
unchanged by C-5.6 and C-6 (C-5.6 adds FS-14.1, FA-H-impl). C-6 R-3, extended by N-5
(`C-6.md` lines 84, 203, 1099, 1113), makes "the A0–A6 checker" a Stage D precondition.
`FAITH6.md` and `RECHECK6.md` contain no A0–A6 checker row.

**What it must check**, for a template K = (script, `V_K`, τ, `in`, `rz`, `W_K`, `Q_q`/`dec`, α, λ, Λ_w):
- **A0**: the script's meta-commits are admitted; α(σ₀) = π₀·init; `V_K` was minted by the script, with mode τ and owner `p_K`; every `SEAL` on `V_K` names a script program; under ν = strict there is no `GRANT` on `V_K`.
- **A1**: α reads only `F|V_K`; α is defined on every K-reachable state; α is equivariant; `ents(α) ⊆` the non-head Idents of `F|V_K`.
- **A2**: for every K-reachable σ and every admitted commit (any principal): a stutter leaves α unchanged; otherwise α(σ′) is a success outcome of `rz(σ, κ)`, and an invocation's `dec_o(outs)` is its `ret`.
- **A3**: for every reachable σ and every argument: (a) if S succeeds, the invocation returns `ok` under every admissible mint choice; (b) if S fails with ℓ, every invocation fails in `λ_o(ℓ) ∪ Λ_w`, and the one with witness `W_K` fails in `λ_o(ℓ)`; (c) veto under up-to-veto.
- **A4**: `dec_q(evalQ(Q_q, F|V_K, in(arg))) = q(α(σ), arg)` at every reachable σ.
- **A5**: new entities are allowed by the realised outcome.
- **A6**: FS-12.9 against every reference R (A6-w, observer bound), in μ and χ.
- T1 and T2 apply when κ is transparent.

**What exists.**
- [MC, existing, not re-run here] Propositional definitions over a generic `Logic5`: `C5/ThGOp.lean` (`A0_5`, `A1_5`, `A2_5`, `A3_5`, `A5_5`, `T1_5`, `AccK5`), `C5/ThG.lean` (`A4_5`) and `C5/ThGW5.lean` (`A1ii_5`, `T2_5`, `AccKFull5`).
- [MC, existing, not re-run here] `C6/Core6.lean` gives `L6 H cost : Logic5 Formula6 Query6`, so these definitions instantiate at C-6's logic. No C-6 template has been stated as a `TmplOp5`.
- [MC, existing, not re-run here] For A6 with χ = coop, the faithful per-run check `C6.Coop.gradeCoop6L` exists.
- These are specifications to prove against, not checkers.

**Decidability.** [IA] A0–A5 are universal statements over every allocator and every K-reachable
state of an infinite-state system, with S's operations arbitrary relations. A1(ii) and A2 are
invariant problems, and by G1a (Th-NV) accommodation can encode uncomputable orbits. So **no
decision procedure exists for A0–A6 in general**. What can be built is a checker that is sound
for a bound, plus an invariant-based route for unbounded claims.

**Built, as a first component** [MC]: the **bounded, representation-relative A4 check** for V4-I6's
`read`, `Bench/I6A4Defs.lean` and `Bench/I6A4.lean`.
- `gam` represents an S-state as facts in the template's heads, and `decRead` is `dec_read`.
- The theorems state that A4's equation holds for the reference `evalQ6` against the S-level
  `Overlay.read`, at every state within the bounds of §1.
- [IA] Its bridge to FS-14 A4 needs the representation invariant: every K-reachable `F|V_K` equals
  `gam(α σ)`. That invariant is A2 at program level, and it is **not** checked here.

**Plan for the rest** (size estimates are [Eng] guesses):
1. A `Template6` record (script, programs, queries, decoders, α as a Lean function), plus I6 and C11 encoded in it, with their programs as Core6 programs: ~200 lines, plus ~300 per template.
2. A0 by evaluation: run the script on Core6 under one canonical allocator, then decide (i)–(v). ∀A follows by the Th-G renaming lemmas (`thG_*` family) if K's literals are fixed: ~150 lines for the check, ~300 for the transfer.
3. A bounded A2/A3/A5 explorer over Core6 `invoke`: invocations of the sealed programs, arguments from a finite domain, depth d, compared with S's operation (as `exploreA4` does).
   - Soundness: check = true ⇒ `A2_5`/`A3_5`/`A5_5` restricted to states of depth ≤ d.
   - Needs: under τ = frozen, every admitted commit touching `V_K` is a sealed invocation (C-4.12/C-5 `frozen_writer_set_fixed`-style lemma), and an `invoke` congruence that swaps `evalQ6` for `evalQE6` (as here).
   - ~400 lines for the check, ~800–1 200 for soundness.
4. An unbounded route: the user supplies a decidable invariant `Inv`. The checker verifies `Inv(σ₀)` and preservation by one step at every state satisfying `Inv`, which is decidable only for finite abstractions. ~300 lines.
5. A6: wire `gradeCoop6L` into the explorer: ~150 lines.

Total ≈ 2 500–3 500 Lean lines.
- [IA] Kernel cost is expected to be dominated by guard and query evaluation inside `invoke`, which `evalQE6` makes feasible at small bounds (§1).
- Risk [IA]: `invoke` on Core6 may contain evaluator calls that are not query-shaped (constraints, IFP), where the equality guards do not help.

## 4. Files

| File | Kind | Check |
|---|---|---|
| `EvalIxEq6.lean` | [MC] evaluator plus equality theorem | 0 errors, 347 MB, 6 s |
| `I6States.lean` | definitions (states, expected answers) | built, 240 MB |
| `I6Read.lean` | [MC] B1 | 0 errors, 1216 MB, 29 s |
| `I6RefTiny.lean` | [MC] B1 cross-check (reference, direct) | 0 errors, 3026 MB, 30 s |
| `I6ReadEval.lean` | [Exp] B1 timings, all three evaluators | 0 errors, 288 MB, 80 s |
| `C11Defs.lean` | definitions (query, states, expected sets) | built, 240 MB |
| `C11Durable.lean` | [MC] B2 | 0 errors, 445 MB, 7 s |
| `C11RefTiny.lean` | [MC] B2 cross-check (reference, direct) | 0 errors, 253 MB, 3 s |
| `C11DurableEval.lean` | [Exp] B2 timings | 0 errors, 281 MB, 6 s |
| `I6A4Defs.lean` | definitions (bounded A4 check) | built, 1152 MB (incl. `Overlay`) |
| `I6A4.lean` | [MC] bounded A4, I6 `read` | 0 errors, 1522 MB, 78 s |
| `I6A4Eval.lean` | [Exp] bounded A4, deeper | 0 errors, 280 MB, 15 s |
| `AxiomsCheck.lean` | [Exp] `Lean.collectAxioms` on 16 main theorems | 0 errors, 747 MB, 13 s |

**Forbidden constructs.** `grep -n "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe"`
over `Bench/*.lean` finds these words only in doc comments that say they are absent. Each of the
16 theorems checked depends only on `propext`, `Classical.choice` and `Quot.sound`, or on a subset
of them. None uses `sorryAx` or `Lean.ofReduceBool`.

**Machine-local paths.** The `#eval` files and `AxiomsCheck.lean` append their output to log
files in a machine-local scratch directory, because the check script does not print messages.
Change `logPath` before rerunning them elsewhere.
