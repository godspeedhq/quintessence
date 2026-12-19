# R2-P-B1: crash at every point of a multi-block atomic operation (reordering and tearing), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-B1.md`; not changed by F-028: **Accommodated (informal)** |
| **C-6 verdict** | **Accommodated (informal), unchanged** |
| PREDICTION row | §4.9.1 **row 12**: "P-B1 durability … [Hyp] unchanged; none; high; Miss if: changes" |
| Prediction | **hit** |
| Lean | none new. Round 2's `Validation/PB1/Torn.lean` was read [Src], not re-run |

**Labels.** [Text] · [Src] · [IA] · [MC, as reported] (round-2 theorem, not re-run) · [MC-C6, as reported], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

B1 is a backend property, so FS-16 is the only part of C-6 that bears on it. The shared reading is in `R2-P-A1.md` §1:
- under D's declaration (FA-1, every class durable, one process), D2′–D4′ reduce to D2–D4 over the current lineage;
- `crash(proc)` reduces to an FA-2 outcome through SC-9 (A34);
- SC-DR holds on the cacheless medium.

One C-6 change needs a specific check: **the declared crash model is restricted to "FA-2 or FA-2T"** (Δ-P3(i), A41: a deployment declares "its crash model (FA-2 or FA-2T)"; Δ-P6, A91: "Each backend declares whether it is proved under FA-2 or under FA-2T").

## 2. Case-specific check

**Generic theorems.** `b1_generic` (every backend that is `Correct` under any failure model) and `b1_D_cow` stand as statements [MC, as reported; Src, `PB1/Torn.lean` header]. They are candidate-neutral.

**`cowT` under D_T with SA.** `cowT_correct : Correct (fmDT S _) cowT` [MC, as reported]. Round 2 also proved `dt_not_crashSubset`: D_T with two sectors is **not** FA-2's CrashSubset at block granularity [Src]. It is not FA-2T either:
- FA-2T is the larger model (`fmTorn`, arbitrary values at pending blocks, A92);
- `cowT` is not proved under it;
- `cowT` has no TornDetect: it relies on single-sector atomicity, with the root's live datum in sector 0.

So, read literally at block granularity, `cowT`'s model is **neither** of C-6's two declarable crash models. Under C-4.12, FS-16.4 was read as parametric in the failure model (R2 round-2 note in `Torn.lean`: "FS-16.4 is parametric in the failure model, so a backend proved `Correct (fmDT S U)` is admissible for it").

**Resolution [IA, not machine-checked].** Re-index the device by **sectors**. A block write of `S+1` sectors becomes `S+1` sector writes. `dtCrash` says each (block, sector) independently holds its epoch-start content or that sector of any one pending write to the block. That is exactly `reorderCrash` (FA-2: any subset, any order, any repetition) over sector addresses, and the flush is honest in both. So D_T + SA is **FA-2 declared at sector granularity**, and `cowT` is an FA-2 backend on a sector-addressed device. FS-16.4's device actions (`write(f, a, v)`, A35) do not fix the size of an address unit, so this declaration is admissible as written. With it, B1's D_T half carries.

This is the one place where C-6 could have narrowed B1. It does not, on this reading. The re-indexing is informal. A grader who requires the declared model to be stated at the backend's own block granularity would have to treat `cowT`'s D_T result as outside C-6's declarable models. That would leave B1's D-mode half (`b1_D_cow`, FA-2) intact, and the D_T half (with SA) unclaimed. The case's grade does not depend on this reading, because round 2 graded B1 informal on the transport in either case.

| Obligation | Baseline | C-6 |
|---|---|---|
| every crash point, D and D_T (SA), nested recovery; `s0`/`s1`, conservation, counter | MC (generic layer); transport IA | unchanged. D: FA-2 directly. D_T + SA: FA-2 at sector granularity [IA] |
| `xfer` as an L₅ program | IA (atom-only) | unchanged |
| hosted in A2 | argued | unchanged |
| hosted in A4 | open | open |
| (new C-6 obligations) SC-9 store-wide flush, SC-DR, SC-RM | — | met on D's medium by design (a); one extra barrier at recovery, inside B1's single fault-free `recover` [IA] |

## 3. Regression?

None. Row 12 hit.

**Observation for the orchestrator (not a defect claim).** C-6's "FA-2 or FA-2T" menu is adequate for sector-atomic tearing only through re-indexing by sectors. A one-line note in a future candidate that the address unit of FA-2 is the backend's declared write unit would make that reading explicit [IA].
