# H-017: A construction over its own vocabulary stays accommodated whatever else is installed

**Class:** Definition-level claim, from C-D2 A7 ("K can coexist with any other construction K′ over disjoint vocabulary, and A1–A6 remain valid"), and the analogous reading of C-D1's composition guarantees. **Status:** **Rejected.** The refutation is an informal counterexample and is not machine-checked. **Date:** 2026-12-10.

## Refutation (R1 X7, X8)

- **X7, both candidates.** A tree construction accommodates its specification.
  A bridge extension is then installed, holding `Ref(g, n)` and the invariant
  `Ref(g, n) → node(n)`. After that, `deleteSubtree(n)` fails for a referenced
  n, although the specification says it succeeds. So accommodation is lost
  without any change to the tree construction.

  In C-D2 the bridge needs a `veto` grant, and the veto mechanism exists exactly
  to allow such guards. C-D2's A7 is therefore true only for guards that do not
  import `V_K`.
- **X8.** Two invariants, each satisfiable on its own (an even node count, an
  odd node count), freeze every later operation:
  - in C-D1, on the touched symbols;
  - in C-D2, on the whole store, including the removal of either guard.

## Disposition

Rejected. The replacement is context-indexed accommodation with a no-veto side
condition (H-004).
