# H-011: Stored witnesses let first-order guards enforce NP-definable invariants, at the cost of history-independence

**Class:** Hypothesis (an informal argument resting on a theorem that is UNVERIFIED in prior art). **Status:** Active. **Date:** 2026-12-10.
**Source:** stage-01 §2.7 D. Related: H-016 (Rejected), LT-10, LT-11.

## Statement

Any invariant definable in existential second-order logic (∃SO) can be enforced
against non-cooperating writers by a first-order guard over a stored witness
relation. ∃SO captures NP by Fagin's theorem.

Examples:

- a rank function for acyclicity;
- a colouring for 3-colourability.

The costs:

- many witnesses per abstract state, which violates C-D1's A2 bijection (Rq-INJ);
- possibly genericity (LT-11);
- worst-case locality;
- clients must compute the witnesses.

Witnesses help guards, not observations.

## Evidence

- **Informal argument.** Acyclicity iff a rank function exists (LT-10, stated,
  not proved). The same pattern works for 3-colouring trivially: store the
  colouring and check every edge with a first-order guard.
- **Fagin's theorem.** Listed UNVERIFIED (high) in `mathematical-foundations.md`
  §1.4.

## Consequence

Whether witness patterns count as legitimate accommodation depends on the
unresolved decision about Rq-INJ (`stage-00-orientation.md` §3.6).

## What would refute it

An ∃SO-definable invariant for which no first-order guard over any stored
witness enforces it under the candidates' commit semantics. A possible source:
the commit-time check cannot see the witness and the state together.
