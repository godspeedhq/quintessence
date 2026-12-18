# R2-P-B2: corruption, stale and misdirected writes (detect, correct or report, never lie), regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §B2 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-B2.md` (against C-4.12 v1): **Accommodated (informal)**, with the finding that **the frozen contract does not detect these faults** (`cow_admissible_but_lies`) |
| Lean | none new. Round 2's `PB2.Detect` (checked, 336 MB) is stated over the candidate-neutral persistence layer and was not re-run |
| **Outcome on C-5.6** | **Accommodated (informal)**, carried over. **The negative finding carries over too**: C-5.6 does not meet R-INT |

## 1. Why it carries over

B2 is a backend property, and round 2 stated it once, generically over A1–A5. Both of its machine-checked results are about the generic persistence layer:
- `cow_admissible_but_lies`: the spec's own admissible `cow` returns wrong or older states under K1–K3.
- The `vcow` construction: admissible under FA-1/FA-2, with its B2 guarantees for every block address and fault kind.

C-5.6 does not change FS-16 apart from FS-16.5's disclaimer (§3.1(j)), nor FA-6. C-5.6 §5 records R-INT ("FS-16 needs an optional integrity clause … must exclude `cow_admissible_but_lies`") as **deferred**. So:
- both results stand unchanged [Text];
- the outcome again rests on supplying an admissible detecting backend through FA-6's extension point;
- the transport to F₅ states is [IA].

**Β₅'s `H` does not help here, by design.** C-5.6 §5 says the core's `H` "must not be used by backends as a formula-visible digest", because integrity digests stay in the representation layer (FS-1.1, FS-16.6). `vcow`'s checksums remain below the core, as in round 2.

## 2. Obligations

All statuses are as in round 2:
- K1–K4 detection and correction by `vcow`: MC (generic).
- The FS-level glue: IA.
- The `2^-w` bound: IA.
- Fixed block size: IA.
- `cow_admissible_but_lies`: MC; it is still a true statement about the frozen contract.

## 3. Regression?

None.

**Limits that still bite:**
- R-INT is not met. FS-16 admits a backend that lies under corruption, so B2 holds only for a chosen backend, not for every admissible one.
