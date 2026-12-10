# H-015: Order on keys is derivable through linked facts (general form)

**Class:** Informal argument, from C-D2 headline 3. **Status:** **Rejected in its general form.** The refutation is an informal counterexample and is not machine-checked. **Date:** 2026-12-10.

## Statement (C-D2 §0.1 item 3)

"Order on keys is **not** semantically fundamental: it is derivable through
linked facts. It is a **cost primitive**."

## Refutation (stage-01 §2.4)

The claim holds for orders that are *part of the state*, such as insertion order
and sibling order. It is false for *value-intrinsic* orders, such as
lexicographic order on strings, when atoms are opaque.

With equality-only atoms, no linked-fact structure can place a *new* atom in its
lexicographic position, because placing it needs the comparison. The order can be
recovered only by decomposing values into facts, which gives up indivisible-atom
accounting (Rq-GRAN).

R1 X10 shows the practical consequence. C-D1⁻, whose atoms support equality
only, cannot accommodate a sorted map or range selection.

## Disposition

Rejected for value-intrinsic orders. Retained for state-owned orders.
