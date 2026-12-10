# H-002: Bit-level, reference-relative locality makes accommodation non-vacuous and presentation-robust

**Class:** Hypothesis. **Status:** Active (untested). **Date:** 2026-12-10.
**Source:** R1 §2.4 clause 5 (clause **L**), §5.1. Consolidated in `research/stages/stage-00-orientation.md` §3.2 and §3.15.

## Statement

Add the following clause **L** to an accommodation relation: per operation, the
number of bits written is at most `c · (bits changed by a fixed reference RAM
implementation of S + log|s|)`. Then:

- (a) the F-001 blob host and the large-atom encodings fail the relation, with no
  need for core inspection of stored state;
- (b) the relation becomes invariant under behaviourally equivalent
  presentations of S, i.e. under a different `Elem` or granularity declaration,
  or under added derived operations.

## Evidence

- **Informal argument (R1 §2.4).** Rewriting an m-byte atom costs Θ(m) bits,
  while the reference implementation changes O(log n). The clause refers to the
  reference implementation, not to a declared granularity.
- **Informal argument (counterexamples).** The existing locality clauses fail on
  presentation:
  - C-D2 A5/A6: R1 X1, the multimap.
  - C-D1 A7: R1 X16, the derived `insertChar`.
  - D2's fact-counting misses Θ(n)-bit order keys: R1 X3.

## Weaknesses

- The reference implementation becomes a trusted artefact. R1 calls it
  checkable by running it, but how a reference is chosen is not defined.
- It does not address *enforcement against non-cooperating writers*.

## What would refute it

Either of the following:

- a structure S with two behaviourally equivalent presentations that clause L
  treats differently;
- a vacuous host (in the sense of F-001) that satisfies clause L for every S in
  some non-trivial class.
