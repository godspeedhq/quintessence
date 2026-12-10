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

## Axiom audit (2026-12-10)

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
