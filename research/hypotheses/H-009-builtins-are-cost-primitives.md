# H-009: Valued atom sorts and builtins are cost and accounting primitives, not expressive ones

**Class:** Hypothesis (partly conjecture). **Status:** Active. **Date:** 2026-12-10.
**Source:** stage-01 §2.3 and §2.4 (also C-D1 §5 P1b).

## Statement

Every PTIME builtin on atoms can be derived by:

- decomposing values into hash-consed fact structures over the generic identity
  sort; and
- adding fixpoint logic.

So valued sorts and builtins add no expressive power. They are irreducible only
relative to the requirement that atoms be indivisible for accounting
(Rq-GRAN), and in practice relative to cost.

The real hazard of builtins is **openness**. An open plug-in signature
(C-D1⁺ P7) reopens F-001 vacuity at the level of atoms. A closed signature does
not, but then every new atom-internal invariant requires a foundation change.

## Evidence

- **Informal argument.** Hash-consing under an injectivity constraint makes
  value equality coincide with identity equality (stage-01 §2.3; target LT-14).
- **Conjecture.** The relativisation step through Immerman–Vardi (UNVERIFIED)
  is not checked in detail (stage-01 §2.3).
- **Informal argument.** R1 X18 shows that C-D2's `Int` builtins plus witness
  facts let guards inspect the inside of atoms. Opacity is therefore a cost
  barrier, not a semantic one.

## What would refute it

A PTIME function on atoms that cannot be defined over the decomposed encoding in
the chosen logic. A specific possibility: the decomposed encoding fails the
definable-order condition that the relativisation needs.
