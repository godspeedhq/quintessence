# F-001 — Behavioural accommodation is vacuous over an unrestricted host

**Classification:** Machine-checked theorem (plus an informal corollary, labelled below).
**Date:** 2026-12-10
**Lean:** `formal/lean/Quintessence/Vacuity.lean`, `blob_accommodates`
**Axiom audit:** depends on no axioms.

## Statement

Define `Blob σ ρ i` as a host whose state is an opaque value of type `σ`, whose
operations are *arbitrary* partial functions `σ → Option σ`, and whose
observations are *arbitrary* functions `σ → ρ`. Then for every behavioural
specification `S`, there is an `Accommodation₀ S (Blob S.State S.Out S.init)`.

`Accommodation₀` (in `Accommodation.lean`) is a standard functional-simulation
condition. It preserves the initial state, failure behaviour, all reachable
observations (`observe_after_run`), and it composes (`comp`).

## Why it matters (informal argument)

This turns a warning in the research directive into a fact about the formal
model. Preserving behaviour, which is the strongest requirement a pure
observational view can make, still does not tell a genuine foundation apart from
"store an opaque value and run whatever program you like on it". Universal
accommodation is trivially available once the host's operations are
unrestricted.

**Corollary (informal):** every meaningful sufficiency or universality claim in
Quintessence must be relative to an explicit, **restricted** class of permitted
mechanisms:

- which host operations an extension may compose;
- how source operations may be translated into host operations, for example
  only as finite programs over primitive operations, with bounded overhead;
- which decoders and observation translations are allowed;
- where invariants are checked, and by whom.

Accommodation is therefore a relation with at least three arguments, foundation,
structure and permitted mechanisms, not two. Candidates that leave the permitted
mechanisms unstated cannot be compared.

## Limits of the result

- `Accommodation₀` maps each source operation to a *single* host operation. That
  is the simplest case. Allowing translations into programs makes the vacuity
  easier to reach, not harder.
- The theorem says nothing about cost. It is an expressiveness result only.
- `Spec` is deterministic and has a single output type. The result carries over
  trivially to richer settings, but that has not been formalised.

## Prior art

This is a formal restatement of a familiar idea: a universal machine can
simulate anything, so simulation up to unrestricted computation carries no
information. No novelty is claimed. See `research/prior-art/` for related work
on refinement and data representation.
