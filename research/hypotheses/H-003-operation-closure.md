# H-003: Operation closure (A2⁺) restores non-vacuity when clients compute deltas

**Class:** Hypothesis. **Status:** Active (untested). **Date:** 2026-12-10.
**Source:** R1 X2 (repair), stage-01 §2.9 and §4.3 (K5). Consolidated in `stage-00-orientation.md` §3.8 and §3.9.

## Statement

A C-D2-style foundation lets clients compute ground deltas. Strengthen its
enforcement clause to **A2⁺**: for every admitted commit σ → σ′, either
`α(σ′) ≈ α(σ)`, or `α(σ′)` is the result of some specified operation o on
`α(σ)` with some argument. Then accommodation of operations is no longer
vacuous: an operation `v := f(v)` is accommodated only if f is definable in the
guard logic L.

Companion form (stage-01 K5): the core evaluates deltas defined by L-queries,
and ground deltas are the special case where the queries copy their parameters.
Vacuity then becomes explicit and opt-out, per operation.

## Evidence

- **Informal argument (counterexample).** Without A2⁺, D2 accommodates
  `v := f(v)` for every computable f (R1 X2). It also admits rogue deletions
  from a grow-only set.
- **Informal argument.** With A2⁺, the guard must state `post v = f(pre v)`.
  Such a guard exists in L only when f is definable in L (R1 X2).
- Lean targets LT-12 and R1-T3 (stated, not proved) pin down the vacuity that
  this hypothesis is meant to remove.

## What would refute it

Either of the following:

- a client-computed-delta foundation that satisfies A2⁺ but still accommodates
  an operation outside every fixed definability or complexity class;
- a proof that A2⁺ makes some visible-set structure unaccommodable even though
  its operations are L-definable. One possible source: the existential over
  arguments that lie outside the active domain (R1 X2).
