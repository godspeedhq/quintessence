# H-006: The K0 kernel primitives are mutually independent relative to R(K0)

**Class:** Conjecture. **Status:** Active (open). **Date:** 2026-12-10.
**Source:** stage-01 §5.3.

## Statement

For each K0 primitive Ki (K1–K7), remove Ki and replace it with any construction
from the remaining primitives that meets every requirement in R(K0) except the
one named for Ki. The result fails that named requirement.

## Evidence (per primitive, as given in stage-01)

| Primitive | Evidence | Class |
|---|---|---|
| K1 | §2.1 | Informal argument |
| K2 | F-001 | Machine-checked, relative to a carrier-free host |
| K3 | Domain preservation of generic queries + §2.2 | Known + informal argument |
| K4 | Aho–Ullman (VERIFIED, bibliographic) and Blass–Gurevich–Kozen (UNVERIFIED) | Known |
| K5 | Single-fact commits cannot carry out a tree move, §2.20 | Informal argument (counterexample); target LT-1 |
| K6 | Register may only increase, §2.11 | Informal argument (counterexample); target LT-2 |
| K7 | Principal-independence, §2.16 | Informal argument |

## Why it is still a conjecture

"Any construction from the remaining primitives" has not been formally
delimited. That requires the restricted-mechanism notion of accommodation that
F-001 calls for.

## What would refute it

A construction of some Ki from the other primitives that meets Ki's named
requirement together with the rest of R(K0). Stage-01 itself shows such
derivations exist when one requirement is dropped:

- Rq-DET: client-random identities;
- Rq-INJ: stored witnesses;
- no-crypto: secrets with a one-way function.

So the conjecture is fragile with respect to the choice of R(K0).
