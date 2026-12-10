# H-010: Polylog-cost accommodation of recursive invariants needs structure-specific code in the trusted core

**Class:** Hypothesis. **Status:** Active (untested). **Date:** 2026-12-10.
**Source:** R1 X11 (hypothesis paragraph) and R1 C7.

## Statement

Use a cost-graded accommodation relation with overhead `g = polylog` relative to
a reference implementation. Under it, neither C-D1 nor C-D2 accommodates the
ordered tree with its acyclicity and reachability invariants, unless the
invariant evaluator contains a specialised dynamic algorithm (for example a
dynamic-forest structure). That would put structure-specific code in the trusted
core, which both candidates try to avoid.

## Evidence

- **Informal argument (instances).** The costs without incremental maintenance
  are:
  - building an n-path tree in C-D1: Θ(n³) tuple derivations;
  - one `children(n)` observation: Θ(deg²);
  - `dist` via LFP: Θ(n³).
- **Informal argument.** D2's claim that "transitive closure in guards is
  forced" moves O(s·d) work into the evaluator. That cost goes uncounted,
  because accommodation measures only the delta.
- **Prior art (VERIFIED).** Cell-probe lower bounds (Pătraşcu & Demaine 2006):
  some overhead is unavoidable for dynamic connectivity. They do not say how
  much overhead is avoidable.

## What would refute it

A generic incremental evaluator for the candidates' logic that is not specific
to any structure and maintains tree invariants at polylog cost per update.
