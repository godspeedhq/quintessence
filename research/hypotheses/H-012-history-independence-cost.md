# H-012: Requiring a bijective (history-independent) representation imposes measurable cost penalties

**Class:** Hypothesis. **Status:** Active (untested; citations UNVERIFIED). **Date:** 2026-12-10.
**Source:** R1 X4, point 4.

## Statement

C-D1's accommodation clause A2 requires the abstraction to be a bijection modulo
renaming. In effect this demands *uniquely represented* (history-independent)
data structures. Such structures have known cost penalties in some models, so
A2 silently imports those penalties into every accommodation.

## Evidence

- **Informal argument.** Under A2, tombstones, version counters,
  allocation-order chains and insertion-dependent layouts all fail (R1 X4).
- **Cited by R1 and UNVERIFIED.** Naor & Teague, "Anti-persistence: history
  independent data structures", STOC 2001. Andersson & Ottmann on uniquely
  represented dictionaries, around 1995. Neither is in the prior-art files.

## What would refute it

Either of the following:

- a proof that every visible-set structure has a history-independent
  representation within the same asymptotic cost as its standard
  representation, in the relevant model;
- a check of the cited bounds showing that they do not apply to the fact-set
  model.
