# H-018: C-D1 identities are never misattributed (active-domain freshness suffices)

**Class:** Guarantee claim, from C-D1 G3/G5 together with P4 freshness "not in adom(s)". **Status:** **Rejected** once clients retain handles across operations. The refutation is an informal counterexample; Lean target R1-T2 is stated, not proved. **Date:** 2026-12-10.

## Statement (C-D1)

- G3: "no observation can depend on *which* Ids were chosen".
- G5: "Ids are … never reused while present".
- Freshness means "not in the current active domain".

## Refutation (R1 X5)

The trace in C-D1's own tree specification:

1. `insertChild(root, 1, a)` returns a handle h.
2. `deleteSubtree(n)` removes that node.
3. `insertChild(root, 1, b)` invents a new node, and the allocator may give it h,
   because h has left the active domain.
4. `relabel(h, c)`.

The specification says step 4 fails with `absent`. The representation instead
succeeds, relabelling the new node. So the error clause of accommodation (A3)
fails on an execution that C-D1's semantics permits.

## Disposition

Rejected. Monotone freshness (C-D2's `Alloc`) is the current best-supported
replacement (`stage-00-orientation.md` §3.4). C-D1 cannot itself state "no
reuse", because it has no transition constraints.
