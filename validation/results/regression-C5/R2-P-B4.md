# R2-P-B4: reclamation racing snapshots under space exhaustion, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §B4 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-B4.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 2's `PB4.Life` (checked), `PB4.Vac` (checked) and `PB4.Run` (checked; scenario checks `#guard` only) were not re-run |
| **Outcome on C-5.6** | **Accommodated (informal)**, carried over |

## 1. Why it carries over

**Lifespan model and FS-16.** These results are about a lifespan model and about FS-16, for every admissible backend and failure model:
- `chain_stable`, `destroy_exact`, `nospace`, `destroy_ok`, `used_exact`;
- `b4_sys`, `b4_survive`, `b4_crash_snap`, `b4_crash_destroy`;
- `mv_stable`.

Neither the model nor FS-16 is changed by C-5.6 (§3.1(j)). They stand [Text]. Their transport to F₅ states is [IA].

**Templates.** The templates are P-A4's `K_cow` and P-A2's `K_mv`, both atom-only. Their runs on L0E embed by `invoke_up_L0E5` and `reachableR_up_L0E5` [MC-C5; instantiation IA] (SUMMARY-round2.md §2). The 12-order scenario in `PB4.Run` was `#guard` only in round 2, and it is still not kernel-checked.

**Exhaustion clauses.** The frozen spec does not guarantee B4's exhaustion clauses at the device level: FA-4 assumes unbounded space, and D7/L-50 allow a fault on any request. C-5.6 defers these to R-INT (§5). Unchanged.

## 2. Obligations

All statuses are as in round 2:
- Snapshot survival and exact `destroy` for all histories: MC on the lifespan model.
- Crashes at every device action, for every admissible backend: MC.
- The L₀ template scenarios: `#guard` only.
- Template-to-lifespan transport: IA.
- Clones and rollback: IA.
- Completion of `destroy` at a full device: **not guaranteed by the spec**.

## 3. Regression?

None.

**Limits that still bite:**
- R-INT, exhaustion: a reserved slot and per-request faults are backend policy, not a guarantee of the contract.
- The scenario checks are `#guard` only.
