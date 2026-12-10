# H-019: C-D1's history-relation workaround for two-state invariants is compatible with its own A2

**Class:** Informal argument, from C-D1 §6.4. **Status:** **Rejected.** The refutation is an informal counterexample and is not machine-checked. **Date:** 2026-12-10.

## Statement (C-D1 §6.4)

Two-state invariants such as "a deleted Id is never re-observed" can be handled
by storing a history relation. A7 is still satisfied, and the cost is state
growth.

## Refutation (R1 X4)

C-D1's A2 requires the abstraction to be a bijection, modulo renaming, onto the
reachable states of the specification. Take a set specification with
`insert(x)` and `delete(x)`:

- the history `[]` reaches the representation state ∅;
- the history `[insert a; delete a]` reaches `{Deleted(i_a)}`.

Both represent the abstract state ∅, and they are not related by renaming. So A2
fails. The workaround is valid only if the specification's *state* is redefined
to include history, which gives a different specification.

## Disposition

Rejected. R1 proposes replacing A2's bijection with "α is surjective onto the
reachable states, and every observation factors through α". That proposal is a
hypothesis, discussed in `stage-00-orientation.md` §3.13. The cost side of the
bijection is H-012.
