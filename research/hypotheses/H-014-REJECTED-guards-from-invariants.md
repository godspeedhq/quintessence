# H-014: Operation guards are derivable from state invariants

**Class:** Informal claim, from C-D1 §5 P4.2. **Status:** **Rejected.** The refutation is an informal counterexample and is not machine-checked. **Date:** 2026-12-10.

## Statement (as made in C-D1)

The guard of an update is derivable from P5 (core-enforced invariants) by making
an invariant fail. C-D1 kept guards only for the precision of their error
labels.

## Refutation (stage-01 §2.10)

The two are different kinds of predicate:

- An invariant is a predicate on *states*.
- An operation guard is a predicate on *(state, parameters)*. It can reject an
  operation whose result would be valid.

Example: "remove fails with `absent`" is a precondition, not a property of the
resulting state. No state invariant can express it.

## Disposition

Rejected as stated. A guard *is* derivable when transition constraints are
available (C-D2 style, K6): insert a transient marker fact and add a transition
constraint over `ins`. C-D1 has no transition constraints, so the derivation is
not available in C-D1.
