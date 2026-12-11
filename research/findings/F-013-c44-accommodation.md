# F-013: C-4.4 accommodation, S_KV by K_map on Model-C4.4

Date: 2026-12-11. Branch `research/stage-0-orientation`. Not committed.

The Lean is in `formal/lean/Quintessence/C44/Accommodation/` and consists of six new files: `KMapDefs`, `KMapEval`, `KMapInvoke`, `KMapInv`, `KMapAcc` and `KMapHist`. These are imported from `Quintessence.lean`, and their axiom lines are in `Audit.lean` under "C-4.4 accommodation (F-013)".

Toolchain: Lean 4 core only. The files contain no `sorry`, `admit`, `axiom` or `native_decide`. `lake build` succeeds (220 jobs), and `lake env lean Audit.lean` reports 0 occurrences of `sorryAx`.

## Status table

| Item | Status | Lean | Axioms |
|---|---|---|---|
| MC-T12′: S_KV accommodated by K_map, τ = frozen, κ = strict, ν = strict, Γ = genesis, Model-C4.4 (`mrunR` = `metaCommitR`), **∀ admissible state-based allocator**, all of A0–A5, T1, T2, strict `VKθ = VS` and `lamDisjoint` | **proved** | `Acc.acc_kv_kmap : Acc mrunR .frozen .strict .strict genesis SKV` | propext, Classical.choice, Quot.sound |
| The same result with FS-0's **history-based** allocators (R6 S10) | **proved** | `HAllocator`, `HAdm`, `runCH`, `KReachH`, `runScriptH`, `AccH`, `acc_kv_kmap_hist` | same |
| Script instantiation for every admissible `M`, with no `resolveR_slot_alpha` needed | proved | `script_run`, by transport along the renaming `zeta` with `metaCommit_ren` | same |
| Run invariant and functionality of the map over **all** admitted commits by **any** principal with **any** choice (`C44.Steps σ₀`) | proved | `kinv`, `inv_effect`, `func_inv` | same |
| Symbolic `put` and `remove` (present key: ok; absent key: `fail absent`; non-empty witness list: malformed) | proved | `invoke_put`, `invoke_remove_present`, `invoke_remove_absent`, `invoke_malformed` | same |
| `SKV_closed` (F-011 `Spec.closed`) | **FALSE, counterexample** | `SKV_not_closed : ¬ SKV.closed` | propext, Quot.sound |
| Repaired closure (FS-13 wording, with `Arg_o`) | proved | `Spec.closedA`, `SKV_closedA` | same |
| Other FS-13 obligations for S_KV | proved | `SKV_entsOK`, `SKV_permClosed` (plus the existing `SKV_total` and `SKV_detFail`) | same |
| Non-vacuity | proved | `kmap_nonvacuous` | see below |
| S_TB, directed graph and ordered tree templates | **not done** | none | |
| Th-G (MC-T10b), MC-T10c | **not done** (see Remaining work) | none | |
| `resolveR_slot_alpha`; meta halves of MC-T2b(a)/T2c | **not done**. K_map no longer depends on them | none | |

## How the proof works

The proof never uses the allocator's choice. All of the A1–A5 and T1 conditions are proved for the reach predicate "`C44.Steps σ₀ σ`". In that relation every step is an admitted commit by any principal: an invocation with any `zf`, or a meta-commit with any admissible `M`. A2 is proved over `AdmC` (an admitted commit with some choice). The template's `KReach` and `runC` are then embedded into these relations by `steps_of_kreach`, `admC_of_runC`, `steps_of_kreachH` and `admC_of_runCH`. As a result, both the state-based form (`Acc`) and the history-based form (`AccH`) follow from the same core lemmas.

The script commit is handled by `script_run`. Every admissible `M` for `metaCommitR genesis 1 script M` has the form `[m, o₁, o₂, c]`, with all four values at least 7 and pairwise distinct. The result is exactly `σ₀ m o₁ o₂ c`. This is shown by renaming the concrete run `Cex.kmap_step` along an injection that fixes `genesisIds`.

## Allocator correspondence (R6 S10)

`Framework.Allocator`, which `Acc` quantifies over, is **state-based**: it takes `(σ, p, ops)`. FS-0's allocator is **history-based**: it takes (history, commit, `k`). The two are not the same quantifier.

For K_map the gap is closed because the theorem is proved in both forms (`acc_kv_kmap` and `acc_kv_kmap_hist`). `AccH` is FS-14 with `∀A` over `HAllocator`. In it, A2 and A5 range over a commit relation (`A2On`, `A5On`), and `A2_iff_On` shows that `A2` is `A2On` for the state-based run class.

**Remaining:** the general meta-theorem `Acc ⇒ AccH` for every template is not proved. The intended argument, at IA level, is to simulate each history-based run by a state-based allocator defined along that run. A future template proved, like K_map, over choice-free relations needs no correspondence lemma.

## Counterexample and repair: `SKV_closed`

F-011's `Spec.closed` quantifies over all argument lists. From the empty state (which is in Σ_KV, by `SKV_sigma_empty`), `put(int 0, int 0)` succeeds under `kvPut_spec` and yields an ill-sorted row, so the result is not in Σ_KV.

FS-13 states closure for `(s, arg) ∈ Σ_S × Arg_o`. The minimal repair is `Spec.closedA`, which adds the premise `sortsMatch (argS o) arg`, the same premise that `Spec.total` already has. `SKV_closedA` proves the repaired form. No statement was weakened silently: the original statement is refuted in Lean.

**Spec action for C-4.5:** encode the closure obligation with `Arg_o`.

## Non-vacuity (`kmap_nonvacuous`)

1. `AdmAlloc Alloc0` holds, so the `∀A` in the theorem is not vacuous.
2. For every admissible A, the instantiation succeeds.
3. A one-step K-run, `put("k", "v")` by principal 2 (a non-owner), reaches a state in which `α(Map)` contains `["k", "v"]`.
4. At σ₀, `remove("k")` returns `fail absent` for every `zf`. This exercises the failure branch of A3(b).

## R6 notes

- **S9 / S18:** K_map's slot names are 2000–2003. These are disjoint from the batch slot 1000 and from SELF. Its code contains no literals.
- **`slotsOK` and K_junk:** `slots_ok` is checked by `decide`. Junk ids are excluded because `instantiate` uses exactly the ids from the script result.

## Robustness to C-4.5

The proofs use only the following:

- `.ok σ' M` results of admitted `metaCommitR` and `invoke`;
- `metaCommit_ren` applied to an ok result;
- the Framework definitions.

They do **not** use any of the following:

- the `install` label or its operation indices;
- meta-commit responses;
- persistence (FS-16);
- `resolveR_slot_alpha`.

**Expected to transfer unchanged:** `script_run`, `kinv`, `func_inv`, `invoke_*`, `acc_kv_kmap`, `acc_kv_kmap_hist`, `SKV_closedA` and `SKV_not_closed`.

**Expected to need local edits:**

- If C-4.5 changes the meta-commit response to `ok(M)` inside `metaCommitR`'s result type, then `runC` and `instantiate` (both in the Framework), the pattern matches in `runCH`/`runScriptH` and the `admC_of_run*` lemmas need mechanical edits.
- If C-4.5 restates the allocator as history-based, `AccH` / `acc_kv_kmap_hist` is the matching form.

## Remaining work (not attempted, or not finished)

- **S_TB, directed graph and ordered tree templates.** Not started. The K_map development (symbolic invoke, choice-free run invariant, transport-based script lemma) is the pattern to reuse.
- **Th-G (MC-T10b).** The observer half needs the renamed state `π·σ` to be K-reachable, or an A4-style correspondence at `π·σ`. This is not implied by `coreEquivariant` for an arbitrary fixed allocator, so a general proof needs either a quantifier over allocators in the statement or a renaming-closure lemma for `KReach`. For S_KV the conclusion is immediate, because Σ_KV and `Arg_o` contain no Idents (see `SKV_permClosed`), but that instance was not written as a separate theorem.
- **MC-T10c, `resolveR_slot_alpha`, MC-T2b(a)/T2c meta halves.** Still open.
- **General `Acc ⇒ AccH`.** See the Allocator correspondence section.
