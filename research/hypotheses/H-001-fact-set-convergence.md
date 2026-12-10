# H-001 — Non-trivial accommodation forces an inspectable fact-set core

**Class:** Hypothesis. **Status:** Active. **Date:** 2026-12-10.

## Statement

Any foundation whose accommodation relation excludes the F-001 unrestricted
host must expose stored state that the core can *inspect*. In practice that
means: abstract identities that support only equality, a finite set of
relational facts, a query/guard logic with recursion, and atomic commits whose
invariants the core enforces. In other words, something close to the relational
model plus a fixpoint logic plus transactions.

## Evidence so far

- **Empirical observation.** Discovery agents D1 (observational framing) and D2
  (constructive framing) arrived at this shape independently, with no
  coordination. D1 says explicitly that it left a purely behavioural core
  because of the blob problem. D2 found that four substrates (an ordered byte
  map, a fact set, a record heap, a path map) encode one another at constant
  cost per element, and that the differences lie in inspectability, identity
  and authority, not in the substrate itself.

## Why this evidence is weak

- Both agents are the same model family, briefed by the same author, with the
  same prior art in mind. The relational model is the obvious attractor for
  that prior.
- Both drew their examples from the same visible set (map, table, tree, graph).
  All four are naturally relational.
- Neither candidate has faced withheld or adversarial structures.

## Known pressure points (from the candidates themselves)

- C-D1: Cai–Fürer–Immerman-style graph properties are computable in polynomial
  time but not expressible in fixpoint logic with counting. So the query logic
  bounds what can be *observed* on unordered data.
- C-D2: moving a subtree while keeping identities pushes transitive closure into
  the guard language. The guard evaluator dominates both the trusted core and
  the cost.
- Both: invariants over two states, arbitrary choice, non-monotone
  notifications, and cost are only partly covered.

## What would refute it

A non-trivial (non-vacuous) accommodation relation satisfied by a foundation
whose core does not inspect stored state. For example, a core that guarantees
only atomicity and identity, with all inspection delegated to extensions under a
*restricted* mechanism class that still excludes the F-001 host.
