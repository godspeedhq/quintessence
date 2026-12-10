# Lean 4 formalisation

Toolchain: `leanprover/lean4:v4.36.0` (see `lean-toolchain`). No external
dependencies yet. Mathlib will be added once proofs need finite sets, orders or
category theory. That choice is recorded here when it is made.

## Build and audit

```sh
lake build                 # check every proof
lake env lean Audit.lean   # print the axioms each theorem depends on
```

## Contents

| File | Content | Status |
|---|---|---|
| `Quintessence/Spec.lean` | Candidate-neutral behavioural specification: states, partial ops, observations, invariant. `reachable_inv`. | Definitions + machine-checked theorem |
| `Quintessence/Accommodation.lean` | Baseline relation `Accommodation₀` (functional simulation). `run_rel`, `observe_after_run`, `run_fail_iff`, `comp`, `refl`. | Definitions + machine-checked theorems |
| `Quintessence/Vacuity.lean` | F-001: the unrestricted host `Blob` accommodates every `Spec`. | Machine-checked negative result |
| `Quintessence/Stage1/*.lean` | F-002: `Acc F M Γ S`, with programs over primitives, mechanism classes and installed guards. Soundness, composition, the exact context condition (`Simulates.extend_iff`), non-vacuity conditions and a KV positive case. | Machine-checked |
| `Quintessence/C3/*.lean` | F-004: core of candidate C-3. Identity freshness, sealing, removal and brick-freedom confirmed; forged identities, frame failure and orphaned vetoes refuted as stated. | Machine-checked |
| `Quintessence/C4/*.lean` | F-006: C-4 model with L₀ as a deep embedding. Several freeze theorems proved; MC-T2, T5 (literal reading) and T6 refuted with concrete runs. | Machine-checked |
| `Quintessence/C41/*.lean` | F-007: C-4.1 model. F-006 failures repaired and proved. MC-T6′ refuted literally and proved under hypotheses. Twelve blocking targets not yet attempted. | Machine-checked |
| `Quintessence/C42/*.lean` | F-008: C-4.2 core model. Core freeze theorems proved, including FS-9.2 for all states. MC-T2b(a) refuted outside reachable states. Accommodation and cost (phase 2) pending. | Machine-checked |
| `Quintessence/C43/*.lean` | F-009: C-4.3 core model (FS-0 admissibility with `live(F)` and `lits(κ)`, batch placeholders, one guard per grant, membership-filtered installation check). Core part-B rows re-proved to match §4; MC-T8′(g) refuted for vetoed invocations; MC-T2c / MC-T2b(a) / MC-T14′(d) open. Audits: `scripts/audit_c43.sh`. | Machine-checked |
| `Quintessence/Persistence/*.lean` | F-010: candidate-neutral persistence model. Committed-state histories (`chain_valid`), a crash-prone device parameterised by a failure model, the storage contract `Correct`, system theorems (`sys_safe`, `sys_ack_durable`, `reachable_iff_committed`), interrupted recovery, shadow-root CoW and redo log proved correct under explicit hardware hypotheses, and counterexamples (no barrier, early ack, torn root, in-place, lost writes, corruption). | Machine-checked |
| `Quintessence/Counterexamples/*.lean` | F-003: machine-checked counterexamples to C-D1 and C-D2 (brick, operation vacuity, identity reuse), LT-1 and its refutation `versioned_move`, LT-2. | Machine-checked |

## Axiom audit (2026-12-10)

Run `lake env lean Audit.lean` for the full current list. Stage 1 and the counterexample theorems use at most `propext`, `Quot.sound` and `Classical.choice`. The table below covers the Stage 0 files.

| Theorem | Axioms |
|---|---|
| `Spec.reachable_inv`, `Accommodation₀.run_rel`, `observe_after_run`, `run_fail_iff`, `comp` | `propext` |
| `Accommodation₀.refl`, `blob_accommodates` | none |

No `sorry`, `admit` or user-declared `axiom` appears anywhere.

## Known modelling limitations

`Spec` is deterministic, has a single observation result type and an
undistinguished failure, and models no cost, concurrency or crashes. Each
simplification is to be lifted when a construction or challenge requires it.
`Accommodation₀` maps one source operation to one host operation. Program-valued
translations, permitted-mechanism restrictions and cost belong to Stage 1.
