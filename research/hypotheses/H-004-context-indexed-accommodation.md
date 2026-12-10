# H-004: Accommodation is stable under extending the context, given no veto over the construction's vocabulary

**Class:** Hypothesis (in the form of a conjectured theorem schema). **Status:** Active (untested). **Date:** 2026-12-10.
**Source:** R1 X7 and X8, R1 §2.4 clause 4. Consolidated in `stage-00-orientation.md` §3.12.

## Statement

Let `A_Γ(F, S)` be accommodation relative to an installed context Γ (the
extensions already present). If `A_Γ(F, S)` holds via a construction K, and an
added context Γ′ installs no constraint over K's vocabulary `V_K` (no veto), then
`A_{Γ∪Γ′}(F, S)` holds.

Additionally, three repairs together prevent a single principal from freezing
unrelated parts of the store:

- (a) check a new guard against the current state when it is installed;
- (b) evaluate state guards only over the vocabularies a commit touches;
- (c) exempt guard removal by the guard's installer from that guard.

## Evidence

- **Informal argument (counterexample).** Without indexing, installing a bridge
  extension makes a previously accommodated tree unaccommodated, in both
  candidates (R1 X7).
- **Informal argument (counterexample).** Without repairs (a)–(c), two
  invariants that are each satisfiable (an even node count, an odd node count)
  freeze the whole C-D2 store permanently (R1 X8).
- Both candidates found veto-as-authority independently (stage-01 U20).

## Known limit

Even with the repairs, whether the guards are jointly satisfiable is undecidable
in general. Authority: Trakhtenbrot, Known but UNVERIFIED in prior art. So
composition is "safe but not live" in general.

## What would refute it

A construction K and a context extension Γ′ that holds no veto over `V_K`, such
that accommodation of S is lost anyway. Possible routes: shared resources,
identity exhaustion, cost interference (R1 §3, combined complexity), or effects
through imported observations.
