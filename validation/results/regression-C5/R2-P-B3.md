# R2-P-B3: interrupted, nested and repeated recovery, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §B3 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-B3.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 2's `PB3.Nested` (checked, 259 MB) and `PB3.Patch` (checked, 305 MB) are stated over the candidate-neutral persistence layer and were not re-run |
| **Outcome on C-5.6** | **Accommodated (informal)**, carried over |

## 1. Why it carries over

**Idempotence and decision stability.** These follow from FS-16 D6 with SC-5/SC-6. Round 2 machine-checked them for every failure model and every admissible backend: `b3_nested`, `b3_depth3`, `b3_idem`.

**Resource half.** The frozen spec does not provide it: FA-4 assumes unbounded space, and D7 makes exhaustion a fault (L-50). It is delivered by the new backend `predo`:
- `predo_correct`;
- `repair_length`: at most `m + 4` actions;
- `repair_bound`: recovery writes only blocks the recovered state already owns.

Round 2 also showed that the spec's own whole-state redo log needs `|state| + 4` actions (`redo_repair_length`).

All of these are theorems of the generic persistence layer. C-5.6 leaves FS-16 and FA-1..FA-7 as they were (§3.1(j); §1.0F F-61 EXACT), and §5 defers the resource clauses to R-INT. So the results stand [Text], and the transport to F₅ states is [IA].

## 2. Obligations

All statuses are as in round 2:
- Nested crashes at every recovery action, any depth: MC (generic).
- Size-independent recovery: MC for `predo` and `cow`; not provided by FS-16.
- D_T for a writing recovery: **open**.
- Uncounted reads: IA.

## 3. Regression?

None.

**Limits that still bite:**
- R-INT, resource clauses: bounded recovery is a backend property, not a guarantee of the contract.
- D_T for `predo` is open.
