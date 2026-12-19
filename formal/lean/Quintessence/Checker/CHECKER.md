# The A0–A6 checker (bounded, representation-relative)

Plan source: `Bench/BENCH.md` §3. Requirement: `validation/PROTOCOL.md` Stage C, amendment P2-2.
Toolchain `leanprover/lean4:v4.36.0`. Every check: `scripts/leancheck.ps1 -CapMB 8000`, one file
per run, under `formal/lean/.leanlock`; imported modules built one at a time by `lake build
<Module>` under the same lock, with a watchdog summing the working sets of all `lean.exe`.

Labels: **[MC]** machine-checked theorem (kernel), **[Exp]** experimental result (measured,
`#eval` or watchdog), **[IA]** informal argument, **[Eng]** engineering decision.

## 0. Summary

- [MC] A template record (`Template6`) for C-6 templates of any specification given as a Lean
  transition system (`TSys`), a per-state check, a bounded explorer, and soundness theorems: if
  the checker accepts at bound `d`, the restricted A1(ii)/A2/A3(a)(b)/A4/A5 clauses hold at every
  state reached by at most `d` checked invocations (`checker_sound`, `table_sound`). Two unbounded
  routes: a user invariant (`invariant_sound`) and a decided finite closure (`closed_sound`).
- [MC] A0 by evaluation of a real Core6 installation script, for one (canonical) allocator
  (`a0_I6`, `a0_C11`), plus a renaming transfer of A0's skeleton (`a0skel_ren`).
- [MC] A6 wiring to `C6.Coop.gradeCoop6L` (`a6check_sound`).
- [MC] End to end on V4-I6 (all ten operations, both observers; one key bound 2, two keys
  bound 1) and on a namespace fragment of V4-C11 (six operations, `look` and the crash query;
  two names, bound 2), with the C-6 model's **reference** evaluator `evalQ6`.
- [MC] Two broken V4-I6 templates are rejected, each with a reached state where the clauses
  fail (`bad1_not_clauses`, `bad2_not_clauses`, `bad*_no_table`).
- **P2-2 verdict (§6): the checker runs on the benchmark templates and its output is recorded,
  but it is not a checker of A0–A6 as FS-14 states them.** It checks a bounded, restricted part
  (§4). Whether that satisfies "an A0–A6 checker" is a reviewer's decision; read strictly, it
  falls short, and P2-2's last bullet then requires a new amendment naming the shortfall.

## 1. What is checked

A template `K : Template6 S` gives: the installed Core6 state `σ₀`, principal `p`, `V_K`,
`τ(o)`, `in_o`, `W_K`, an allocator choice `zf`, observer queries with `in_q` and `dec_q`, `dec_o`,
the label map `λ_o`, the abstraction `α : St6 → Option S.St`, and the finite argument domains
`dom (α σ)`, `obsDom (α σ)` the checker enumerates. `inv L K σ o` is
`C5.invoke L σ p τ(o) in_o W_K(σ,o) zf(σ,o)`, i.e. **Core6's FS-7 invocation**, unchanged.

`ClausesAt L K σ` (`Template.lean`), for every `o ∈ dom (α σ)` and `q ∈ obsDom (α σ)`:

| Field | FS-14 clause | Restriction |
|---|---|---|
| `defined` | A1(ii) α defined | at checked states |
| `a2` | A2 | only invocations of `τ(o)`, `o ∈ dom`, by `p`, with `W_K`, under `zf`; `ok` ⇒ α(σ′) is a success outcome of S and `dec_o(outs)` its return value |
| `a3ok` | A3(a) | strengthened to "returns `ok`" (A3_5 also allows `inadmissible`/veto); one principal, one allocator choice |
| `a3fail` | A3(b) | the witness `W_K` only (A3(b)'s "every `w`" is not covered) |
| `a4` | A4 | `dec_q(evalQ(Q_q, F|V_K, in_q)) = q(α σ)` for `q ∈ obsDom` |
| `a5` | A5 | for checked invocations; follows from `a2` (`a5_of_a2`) |

A0 (`A0.lean`, `A0Prop`): the script, run by `C5.runScript5` from `Γ` under allocator `A`, yields
exactly `σ₀`; `α(σ₀) = S.init`; every head of `V_K` registered in mode τ with owner `p`, allocated
by the script; every `SEAL` on `V_K` names an installed program minted by the script; under
strict ν, no `GRANT` on `V_K` (A0_5 (i)–(v), with (i) as equality).

A6 (`A6.lean`): for given (R, runs, `cw`, `c`, `g`) and a `CoopT6` whose `σ₀`, `p`, `V_K` are
K's, every run passes `gradeCoop6L`.

## 2. Soundness statements [MC]

| Theorem | File | Statement |
|---|---|---|
| `stateCheck_sound` | Template | `stateCheck L K σ = true → ClausesAt L K σ` |
| `explore_sound` | Template | `Runs L K σ n σ' → n ≤ d → explore L K d σ = true → ClausesAt L K σ'` |
| `checker_sound` | Template | `explore L K d K.σ₀ = true → ∀ n σ, n ≤ d → Runs L K K.σ₀ n σ → ClausesAt L K σ` |
| `table_sound` | Table | `tableCheck L K d T = true → ∀ n σ, n ≤ d → Runs L K K.σ₀ n σ → ClausesAt L K σ` |
| `invariant_sound` | Template | `Inv σ₀`, `Inv` preserved by every checked invocation, `Inv σ → stateCheck σ` ⇒ `∀ n σ, Runs L K K.σ₀ n σ → ClausesAt L K σ` (unbounded) |
| `closed_sound` | Template | `closedCheck L K Reps = true → ∀ n σ, Runs L K K.σ₀ n σ → ClausesAt L K σ` (unbounded, decidable for a finite closed state list) |
| `a5_of_a2` | Template | A2's conclusion for an `ok` invocation gives A5's |
| `L6E_eq` | Template | `L6E H c = L6 H c` (the logic with `evalQE6` is the C-6 logic; via `evalQE6_eq_evalQ6`) |
| `a0check_sound` | A0 | `a0check L A script Γ τ strict K = true → A0Prop L A script Γ τ strict K` |
| `a0skel_ren` | A0 | A0's skeleton (vk, seals, strictG) is invariant under every injective renaming of the Idents it reads |
| `a6check_sound` | A6 | `a6check W = true →` the wiring agrees with K and every run passes Fix 99's length test and `gradeCoop6` |

`Runs L K σ n σ'`: σ′ is reached from σ by `n` `ok` invocations of `τ(o)` with `o ∈ dom (α ·)` at
each step. **This is the coverage of every bounded statement.**

## 3. Results

Instances are decided by `decide +kernel` with the logic `L6E id (cost6 id)` and restated for the
reference logic `L6 id (cost6 id)` by `L6E_eq`. No `#eval` result enters a proof.

| Theorem | Template, bound | States (distinct) | Kind | Peak MB | s |
|---|---|---|---|---|---|
| `i6_K1_d2` | V4-I6, 1 key, ≤ 2 invocations, 14 ops/state, observers `read(0)`, `orphans()` | 38 | [MC] | 7023–7559 (two runs) | 250–268 |
| `i6_K2_d1` | V4-I6, 2 keys, ≤ 1 invocation, 24 ops/state | 11 | [MC] (same file) | (above) | (above) |
| `c11_N2_d2` | V4-C11 namespace fragment, 2 names, ≤ 2 invocations, 17 ops/state, `look(n)`, `crash(j, n)` for every prefix `j` up to the number of pending ops | 13 | [MC] | 3791–4318 (two runs) | 64–72 |
| `a0_I6`, `a0_C11` | installation script (one meta-commit, 33 resp. 26 meta-ops) | — | [MC] | 1162 | 12 |
| `bad1_*`, `bad2_*` | two broken V4-I6 templates | — | [MC] | 1000 | 7 |
| `a6_I6_demo` | A6 wiring, toy unit-cost reference, two one-step runs (`downB`; `B.put(0,1)`) | — | [MC] | 1088 | 8 |
| `a6check i6Wire` | the same plus a two-step run | — | [Exp] `#eval` `true` (0.3 s); kernel killed at 8015 MB after 503 s (unevaluated post-state, §3.1) | | |
| interpreter | V4-I6 1 key ≤ 3 (169 distinct states), 2 keys ≤ 1; C11 2 names ≤ 3 (52 distinct) | | [Exp] all `true`; 17.6 s, 0.5 s, 3.7 s | | |

Builds (watchdog): `Template` 262 MB, `I6Tmpl` 170, `C11Tmpl` 326, `Table`+`Gen` 305,
`I6Data` 332, `C11Data` 314, `Log` 717 MB; each under 6 s.

Negative tests [MC] (`Negative.lean`):
- `bad1`: `O.retether` tests `TetherMismatch` before `NoOverlay`. At σ₀, `retether(0, 1)` fails
  with `TM`, S with `NoOverlay`: A3(b) fails at depth 0 (`bad1_not_clauses`); hence
  `tableCheck … bad1 d T = false` for every `d`, `T` (`bad1_no_table`).
- `bad2`: `B.put` does not insert into `Orph`. `bad2_run` reaches σ2 by `override(0,7,0)`,
  `B.put(0,1)`; there the index is empty and S's orphan set is `{0}` (`bad2_not_clauses`, A4);
  `bad2_no_table`: no table passes at bound 2.

### 3.1 Kernel cost of the recursive explorer [Exp], and the table form [Eng]

- `explore` (recursive) at bound 1 from σ₀ hit the kernel's deterministic timeout (349 s, 4.8 GB),
  and one depth-0 branch below `downB` was killed at the 8000 MB cap after 632 s; the same checks
  at **literal** states took 3–6 s (per-state check at σ₀: 6 s, 628 MB; one invocation: 4 s;
  `readQ` at a literal post-state: 3 s). [IA] The successor state is passed on as the unevaluated
  `invoke` result and re-evaluated at each use.
- So the kernel checks the **table form** (`Table.lean`): an untrusted generator
  (`Gen.lean`, `I6GenRun.lean`, `C11GenRun.lean`, interpreter) lists the distinct states up to
  depth `d` as literals with successor indices (`I6Data.lean`, `C11Data.lean`); the kernel checks
  every entry, including that each `ok` invocation's result **equals** the listed successor.
  `table_sound` makes the generator untrusted. Merging equal states also shrinks the work
  (V4-I6, 1 key, bound 3: 169 distinct states against 2 955 paths).
- The checks are not under the benchmark's 3000 MB figure (P2-2 sets no memory figure for the
  checker): `I6Check.lean` peaks at 7023–7559 MB, close to the 8000 MB kill cap; deeper bounds need the
  table split over several files.

## 4. Coverage limits (what is **not** established)

- **Commits**: only invocations of the template's own programs `τ(o)` for `o ∈ dom`, by the one
  principal `K.p`, with witness list `W_K`, under the one allocator choice `K.zf`. Not covered:
  other principals, other programs (in particular non-template programs writing elsewhere),
  meta-commits after installation, other witnesses (A3(b)'s "every w"), other allocator choices
  (A3's "every zf"; the two templates mint nothing, so `zf` is unused there [IA]).
  Under τ = frozen, a lemma that every admitted commit touching `V_K` is a sealed invocation
  would reduce "all commits" to "template invocations"; it is **not** proved here.
- **Arguments**: only those in `dom`/`obsDom` (V4-I6: values {1, 2} for `B.put`, 7 for
  `override`, `expect ∈ {bv−1, bv, bv+1}`; V4-C11: all names `< N`, crash prefixes `≤ |pend|`).
- **Depth**: runs of length ≤ d only; unbounded results need an invariant (`invariant_sound`) or
  a finite closed state set (`closed_sound`). Neither is instantiated for V4-I6 or V4-C11, whose
  reachable state spaces are infinite (versions and inode numbers grow) [IA].
- **Clauses not checked**: A1(i) locality, A1(iii) equivariance, A1(iv) entities, A3(c) (veto),
  T1, T2. A5 is checked only for checked invocations and is trivial in both templates (no
  entities: keys, names and inodes are encoded as integers and strings) [Eng].
- **A0**: for the canonical allocator only. The transfer to every admissible allocator needs an
  L₆ renaming `C5.LRen (L6 H c) π` with `MetaOK` (to apply `C5.LRen.runScript5_conj`), which the
  repository has for L₅ only (`renL5E`). `a0skel_ren` transfers A0's skeleton, not the script run.
- **A6**: wiring only. FS-12.9 quantifies over every reference R; the repository has no
  `RefModel` for V4-I6's or V4-C11's challenge reference, so the demonstration uses a toy
  unit-cost reference. χ = nc (`gradeNc6L`) is not wired.
- **Faithfulness of the encodings** [Eng]: the Core6 programs, heads, α and decoders were written
  for this checker from V4-I6 §2 / V4-C11 §2 and the S-level models (`Overlay.lean`,
  `Rename.lean`); they were not produced by the round's builders. V4-I6's S-state drops the
  template's orphan index (checked through the `orphans` observer against `orphansDef`). V4-C11 is
  a **fragment**: no data, `write`, `fsync`, file descriptors, crash rules (a), (c).
- **Evaluator**: the kernel evaluates `evalQE6`; statements are about `evalQ6` through
  `evalQE6_eq_evalQ6`. Guards are evaluated by `eval6` (reference) in both.

## 5. Files

| File | Kind | Check |
|---|---|---|
| `Template.lean` | [MC] record, clauses, explorer, soundness, invariant routes, `L6E_eq` | 0 errors, 276 MB, 3 s |
| `Table.lean` | [MC] table form, `table_sound` | 0 errors, 311 MB, 3 s |
| `Gen.lean` | [Eng] untrusted table generator | built, 305 MB |
| `I6Tmpl.lean` | definitions: V4-I6 S, programs, σ₀, α, decoders | 0 errors, 277 MB, 3 s |
| `C11Tmpl.lean` | definitions: V4-C11 namespace S, programs, σ₀, α, decoders | 0 errors, 329 MB, 4 s |
| `I6GenRun.lean`, `C11GenRun.lean` | [Eng] write `I6Data.lean`, `C11Data.lean` | 307 MB, 17 s; 307 MB, 5 s |
| `I6Data.lean`, `C11Data.lean` | generated tables | 0 errors, 332 MB, 5 s; built 314 MB |
| `I6Check.lean` | [MC] `i6_K1_d2`, `i6_K2_d1` | 0 errors, 7559 MB, 250 s (earlier run 7023 MB, 268 s) |
| `C11Check.lean` | [MC] `c11_N2_d2` | 0 errors, 4318 MB, 72 s (earlier run 3791 MB, 64 s) |
| `Negative.lean` | [MC] negative tests | 0 errors, 1000 MB, 7 s |
| `A0.lean` | [MC] A0 check, scripts, `a0_I6`, `a0_C11`, `a0skel_ren` | 0 errors, 1162 MB, 12 s |
| `A6.lean` | [MC] A6 wiring; demo | 0 errors (one `RESULT` report line), 1088 MB, 8 s |
| `I6Eval.lean`, `C11Eval.lean` | [Exp] interpreter runs, diagnostics | 311 MB, 39 s; 310 MB, 11 s |
| `Log.lean` | axiom logger | built, 717 MB |

## 6. P2-2 verdict

PROTOCOL Stage C (P2-2) requires, as a hard freeze precondition:

> an **A0–A6 checker** that runs on the benchmark templates, with its output recorded.

and: "If either precondition is shown infeasible by a recorded attempt …, the freeze may proceed
only under a new amendment, reviewed by an agent who drafted no part of the candidate, that names
the shortfall and states that no case of the following round may be graded 'Accommodated
(machine-checked)'."

- **Runs on the benchmark templates**: yes for V4-I6 (the template of B1's `readQ`, all
  operations). For the storage template only a **fragment** of V4-C11 (namespace operations and
  the crash query of B2 in per-name form), not the whole template.
- **Output recorded**: yes (this file, the theorems of §2–§3, the axiom log).
- **An A0–A6 checker**: **not in full.** [IA] No decision procedure for A0–A6 exists (BENCH §3).
  What exists checks A0 for one allocator, A1(ii), A2, A3(a)(b), A4, A5 restricted to template
  invocations, enumerated arguments and runs of length ≤ d, and wires A6 without a challenge
  reference. A1(i)/(iii)/(iv), A3(c), T1, T2, all-allocator A0, all-commit A2/A5 and unbounded
  runs are not checked.

**Plainly: read as "a sound bounded checker exists, runs on the benchmark templates, and its output
is recorded", the precondition is met for V4-I6 and partly met for V4-C11. Read as "a checker of
the A0–A6 clauses", it falls short, for the reasons in §4.** Which reading applies is for the
reviewer; under the strict reading, the freeze needs the new amendment of P2-2's last bullet, and
§4 is the list of shortfalls it would name.

## 7. Forbidden constructs and axioms

`grep -n "sorry\|admit\|native_decide\|axiom\|implemented_by\|extern\|unsafe"` over
`Checker/*.lean` finds these words only in doc comments that say they are absent (and in
`Log.lean`'s file name `checker_axioms.log`). `partial def` occurs only in the untrusted tools
(`Gen.bfs`, `I6Eval.diag`, `C11Eval.diag`); no theorem depends on them (tables are literals,
re-checked by the kernel).

The `#eval` files report through error messages that start with `RESULT` (the check script prints
only error lines); those lines are reports, not failures. `Log.lean` appends `Lean.collectAxioms` (as
`#print axioms`) for each main theorem to `formal/lean/.lake/checker_axioms.log`.

Result of the final runs [Exp]: every logged theorem (`i6_K1_d2`, `i6_K2_d1`, `c11_N2_d2`,
`a0check_sound`, `a0_I6`, `a0_C11`, `a6check_sound`, `a6_I6_demo`, `bad1_not_clauses`,
`bad1_no_table`, `bad2_run`, `bad2_not_clauses`, `bad2_no_table`) depends on
`[propext, Classical.choice, Quot.sound]`; `a0skel_ren` on `[propext, Quot.sound]`. No `sorryAx`,
no `Lean.ofReduceBool`. The generic soundness theorems are dependencies of these.
