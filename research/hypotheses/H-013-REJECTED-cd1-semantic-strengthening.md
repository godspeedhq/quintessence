# H-013: C-D1 "semantic strengthening (ordered case)"

**Class:** Conjecture, from C-D1 §6.3. **Status:** **Rejected.** The refutation is an informal counterexample and is not machine-checked. **Date:** 2026-12-10.

## Statement (as proposed in C-D1 §6.3)

Replace C-D1's definability hypotheses with "computable in polynomial time".
Suppose the structure carries a Q-definable linear order on its entities. Then
every S with polynomial-time, generic, local operations is accommodated by C-D1.
The argument appealed to Immerman–Vardi.

## Refutation (R1 X6, §2.3)

Take an ordered labelled tree with integer labels and the operation
`bump(n)`: `label(n) := label(n) + 1`.

- Document order is LFP-definable, so the order hypothesis holds.
- The operation is O(1), generic, local and identity-preserving.

But in C-D1⁻, Q returns only values already present in the active domain, so
`label(n) + 1` cannot be produced. C-D1's A3 forbids adding the value as an
extra parameter. Hence S is not accommodated.

Immerman–Vardi is about *queries*, not *value-creating updates*.

## Disposition

Rejected as stated. A repaired form adds the hypothesis "domain-preserving" and
is carried forward inside H-008.
