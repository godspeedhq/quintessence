# H-005: The foundation is one carrier with three complementary components, and the logic is a parameter

**Class:** Hypothesis. **Status:** Active (untested). **Date:** 2026-12-10.
**Source:** stage-01 §5.5; H-001 round-2 update. Consolidated in `stage-00-orientation.md` §3.3 and §11.

## Statement

A non-vacuous foundation is best described as a triple (Substrate, Logic,
Discipline), not as one structure or several carriers:

- **Substrate:** finite sorted relational structures with generic identity and
  minting.
- **Logic:** a *parameter* L, plus a builtin signature Β.
- **Discipline:** admissible atomic commits under reflective constraints and
  principals.

The three components vary independently. A fourth component, coordination, may
be needed under replication.

## Evidence

- **Informal argument.** Each component is irreducible relative to a
  requirement the other two cannot meet (stage-01 §5.5(a)).
- **Informal argument.** No fixed generic logic captures PTIME on unordered
  structures. Authority: CFI and Gurevich's question, both Known but UNVERIFIED
  in prior art. So the logic must be replaceable without touching the
  substrate (stage-01 §5.5(b)).
- **Prior art (VERIFIED).** Institutions (Goguen & Burstall 1992) give the
  established form "same models, varying sentences".
- **Prior art (VERIFIED).** CALM suggests a coordination component under
  replication.

## Weaknesses

Derived from the visible set only, which is relational (R1 §5.1).

## What would refute it

Any of the following:

- a non-vacuous foundation with no separable logic component;
- a structure whose accommodation requires changing the substrate when the
  logic changes;
- a demonstration that two or more carriers are needed. For example, a natural
  structure whose identity notion cannot be hosted on one nominal sort
  (stage-01 §5.5(c) argues the contrary, informally).
