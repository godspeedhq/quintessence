# R2-P-A4: copy-on-write block store with snapshots, clones and birth-time accounting, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §A4 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-A4.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 2's `PA4.Tmpl`, `.Small1`–`.Small3` and `.Long` (checked on L0E) were not re-run |
| **Outcome on C-5.6** | **Accommodated (informal)**, carried over |

## 1. Why it carries over

`K_cow` is **atom-only**:
- blocks are minted Idents with a birth txg;
- every operation takes atoms;
- the template uses no `·`, `++`, `ser`, `H` or let.

Its kernel-checked transitions and observers on L0E embed into C-5's machine (`invoke_up_L0E5`, `reachableR_up_L0E5` [MC-C5]; instantiation [IA], not re-run; SUMMARY-round2.md §2). The crash obligations rest on FS-16, which is unchanged (C-5.6 §3.1(j)). Positive grade claims survive the input allowance (§3.1(d)) [IA].

## 2. What C-5.6 touches without changing the outcome

| Round-2 item | C-5.6 effect |
|---|---|
| Choice 10: counts through an installed counting table `CTR(0..N)` (R-DOM). Round 2 also recorded wrong-but-plausible answers from missing it | **No longer needed**: LET-Σ binds and outputs counts (Δ9) [IA]. The checked template keeps the table, and it still works. A rewrite is a simplification only, not built |
| Choice 1: one txg per mutating operation, because a txg of several operations needs a batch argument | A batch operation is now statable (`Seq` of tagged mutations). A4 gives clients no batch operation, so the choice stays: it is a legitimate narrowing (G5) |
| `destroy_snapshot` anti-serialization bound | unchanged: still rests on a conjunct swap whose kernel check ran out of memory [IA] |
| device-block bounds, whole-state backends | unchanged (R-INT, R-COST deferred) |
| D_T; destroy as one commit (no pending-free list) | unchanged |

## 3. Obligations

Every round-2 status carries over unchanged:
- **C1–C5 for all histories:** IA.
- **The N = 4 history:** kernel-checked on L0E; transfers by the embedding theorems [IA instantiation].
- **The 13-step history:** C1–C5 and the freed sets are kernel-checked on the representation. Its transitions are `#guard` only.
- **The two crash instances:** MC on the generic persistence layer.

## 4. Regression?

None.

**Limits that still bite:**
- Device-block bounds are inexpressible in FS-12.
- No proved incremental backend.
- D_T.
- The `destroy_snapshot` bound is informal.
- χ = nc (L-96).
