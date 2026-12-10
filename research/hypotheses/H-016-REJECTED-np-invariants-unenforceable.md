# H-016: NP-hard invariants such as 3-colourability cannot be enforced unless P = NP

**Class:** Informal argument / counterexample claim, from C-D2 §5.6 and §6.4. **Status:** **Rejected as a claim about enforcement.** It survives as a claim about definability. The refutation is informal and not machine-checked. **Date:** 2026-12-10.

## Statement (C-D2)

"An invariant 'the graph is 3-colourable' cannot be expressed in L unless P = NP."
Invariants outside L "cannot be enforced, only maintained."

## Refutation (stage-01 §2.7 D)

Store a colouring as data, `colour(v, c)`. Install a first-order guard:

- every vertex has exactly one colour from three; and
- no edge joins two vertices of the same colour.

Every admitted state is then 3-coloured, and so 3-colourable, whoever writes. So
the invariant **is enforced**, although the property is not *definable* in L
over the graph alone.

The general form relies on Fagin's theorem (UNVERIFIED (high) in prior art) and
is recorded as H-011.

## What remains true

- *Definability* of 3-colourability in a PTIME logic over the bare graph would
  still imply P = NP (informal argument).
- The witness route has costs:
  - it breaks history-independence (Rq-INJ);
  - it possibly breaks genericity;
  - clients must compute the colourings.

## Disposition

Rejected as an enforcement claim.
