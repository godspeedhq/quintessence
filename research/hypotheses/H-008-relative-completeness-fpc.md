# H-008: Relative completeness of an FPC-based core for an F-independent class

**Class:** Conjecture. **Status:** Active (open). **Date:** 2026-12-10.
**Source:** R1 §2.4 clauses 1–3 (the proposed two-sided theorem schema).

## Statement

Let F be a foundation whose logic is fixpoint logic with counting (FPC). Define
the class 𝒞′ without reference to F's syntax. S belongs to 𝒞′ if:

- S is finite and generic;
- S is domain-preserving: post-state atoms ⊆ pre-state atoms ∪ input atoms ∪
  invented identities;
- S's changes are local;
- S is polynomial-time;
- S's states come from a class on which FPC captures PTIME.

The conjecture is that `S ∈ 𝒞′ ⇒ A(F, S)`.

It is to be paired with:

- **soundness**: `A(F, S) ⇒ S ∈ 𝒞_F` for an explicit class 𝒞_F, together with a
  witness S outside 𝒞_F;
- **a gap witness**: some S in 𝒞_F \ 𝒞′ that is not accommodated, for example a
  CFI-type observer.

## Evidence

- **Informal argument.** R1 §2.4 argues that this form can be **false**, which
  is what makes it informative. Both candidates' own sufficiency conjectures
  are near-tautological by comparison.
- Ordered structures should qualify by Immerman–Vardi. This is Known but
  UNVERIFIED in prior art (§1.4 lists it UNVERIFIED (high)).
- Classes excluding a fixed minor may qualify by Grohe's result. UNVERIFIED.

## Note

The domain-preservation condition is included because of R1 X6. Without it, the
analogous C-D1 claim is false (see H-013).

## What would refute it

An S in 𝒞′ (for example, an ordered, domain-preserving, local, PTIME structure)
that an FPC-based foundation fails to accommodate under a non-vacuous
accommodation relation.
