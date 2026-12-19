# R2-P-A1: content-addressed commit DAG, regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E; `validation/regression/README.md`). The case is disclosed, so this is **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1` (commit 66e544c); SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`, re-hashed for this result from the working copy and from `git show freeze/C-6-v1:…` (equal). It incorporates frozen C-5.6 v1 and C-4.12 v1 by reference (§0.0). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Case text | §0 and §A1 of `validation/disclosed/withheld/challenges-v2-persistence.md` |
| Baseline | `validation/results/regression-C5/R2-P-A1.md`, read under F-028: **Accommodated (informal)**, conditional on U-8, which F-028 D-3 (PROTOCOL G-3) accepts. See §3 for a baseline inconsistency |
| **C-6 verdict** | **Accommodated (informal), unchanged**, conditional on U-8/G-3 as before |
| PREDICTION row | §4.9.3 blanket row (P-A1): "the C-5.6 verdict, unchanged" |
| Prediction | **hit** |
| Lean | none (no affected part needs a kernel check) |

**Labels.** [Text] read from a cited file · [Src] read from Lean source, nothing run · [IA] informal argument · [MC-C6, as reported] a C-6 Lean theorem cited by C-6, not re-run here · [Unres] unresolved.

## 1. Which C-6 changes touch the case, and the shared persistence reading

This section is the persistence reading used by every round-2 file in this directory (P-A1..P-A5, P-B1..P-B4, PB2-1..PB2-6).

**C-6's changes** are only the clauses in its §0.0 table: FS-0, FS-12.1, FS-12.5, FS-12.6, FS-12.9, FS-12.12, FS-16.1/3/4/5/6/7, §7 and §8 [Text, C-6 §0.0]. Β₆ = Β₅ and E₆ = E₅; `div`/`mod`, K1, K4, K5, `iser` and the volatile class are ledger items, not part of C-6 [Text, §0.2, §0.3]. So every L₅ guard, query and cost row of the baseline is unchanged.

**FS-16 under the challenge's medium model D** [IA, from C-6 A23–A88]. Challenge §0.1 gives one process, a `barrier()` that returns only when every earlier write is durable, per-block reordering crashes, and loss of all volatile state at a crash. In C-6 terms a deployment declares:
- FA-1 (no failed writeback): D's barrier is honest. By R-12 D1, FA-1 is FA-1′ with no failed writeback, so no `err` failure event occurs;
- FA-2 (`fmReorder`, CrashSubset);
- every program of class `(durable, durable)`, the default;
- FA-EX and FA-4w (one process at a time);
- no corruption model (except where P-B2 says otherwise).

Under that declaration:
- **D2′–D4′ reduce to C-4.12's D2–D4 read over the current lineage.** With every class durable, every grace `γ_κ(r)` is 0 (A46), so every released response is κ-binding at every later recovery at which its state is live (A47). D3′ releases `ok` only once the state is power-durable, which implies proc-durable (A52). D8′ is vacuous (A54).
- **`crash(proc)`** is not in D's environment, but C-6 quantifies over it. SC-9 flushes the store and then reads an image that is an FA-2 outcome (A34; `procSync_reduces6` [MC-C6, as reported]). So a backend correct under FA-2 recovers.
- **SC-DR and SC-RM** hold by construction on D's medium: there is no OS cache, and every read is of the medium (design (a), A83) [IA].
- **SC-9(ii)** adds one store-wide barrier per recovery.

**Round 2's persistence theorems are not reopened.** They import only the candidate-neutral `Quintessence.Persistence` layer (SUMMARY-round2 §2). RC-24 reopens the C-5 model's persistence theorems, and C6-P re-proves the cow and redo instances on C-6's model (`cowD6_correct`, `redoD6_correct`, `persist_cow_instance6` [MC-C6, as reported]; C-6 A96–A97).

**Backends.** The backends proved admissible on C-6 are still whole-state:
- `cow` and `redo`, as `cowD6` and `redoD6`;
- the one new delayed backend, `redoGroup6`. Its delayed record is the block `.rc g j s`, which carries the whole state `s`, and its durable commit writes a header holding the whole state [Src, `formal/lean/Quintessence/C6/PRedo6.lean` lines 6–16, 128–138]. It is proved under HonestFlush and CrashSubset.

So **G-6 / F-028 D-6 is unaffected.** No incremental backend is proved on C-6.

**D_T.** C-6 adds FA-2T (A91–A94). FA-2T needs TornDetect, or a backend that tolerates arbitrary values at pending blocks, and no FA-2T backend exists (L-127; C6-2T carried, §3). D_T stays open for every A-template.

**`probe_𝔅` (Δ-K8)** does not apply to the challenge's block bounds, for two reasons:
- they count **writes** to the medium, and `probe_𝔅` counts reads of device-head tuples;
- the medium is the construction's own storage, which FS-12.9's new sentence excludes ("not a bound on the I/O of the construction's own storage (an FS-16 backend)") [Text, A15].

FS-0 B3 says the same: template-level device I/O of an FS-16 backend is not provided by design [Text, A10]. So C-6 does not change how block bounds are expressed. They stay backend-level statements over FS-16 device actions (F-028 D-6).

**Other changes.**
- **FS-12.1** (run length) and **Fix 98** (induced step) agree with the baseline's readings for any reference with one step per operation and any template meeting A2 [Text, A12, A19].
- **Δ-K3** (χ stated): the baseline's grades are χ = coop [Text, R2-P-A1 §3].

## 2. Case-specific check

| Baseline item (R2-P-A1) | C-6 effect |
|---|---|
| `put_tree`, `commit` with `Map`/`Seq` arguments; ids `H(tag ++ CAT[ser…])`; collision-explicit guard (U-8 / G-3) | none: Β, the L₅ syntax and E are unchanged [Text, §0.0] |
| I3 derived in the collision-explicit S | none |
| `update_ref`, `gc`, `unpin`, `merge_bases` (atom-only, embedding theorems) | none. C-6's C6-1 (`invoke_up_L0E6`, `costE6_up` [MC-C6, as reported]) extends the embedding chain |
| `merge3` as a witnessed operation [IA, weak, not built] | **One new observation, not a verdict change** [IA]. `merge3` is read-only, and its witness carries the result tree and the conflict paths, which are Θ(output). Under Fix 96 (A14), blocks that become live only to hold R's canonical output are not counted in `wlive_R`. So R's `wlive_R` for a read-only `merge3` is O(1), and A6-w (`wit_H ≤ c·(cells(ā) + wlive_R + 1)`) fails for large results. This is the same mechanism as SQ `scanWit` (PREDICTION row 5). A1 states **no cost bound** for `merge3`, so no criterion-5 miss follows. If a grader requires A6-w at every honest event for a template-wide grade, then `merge3` must be presented differently, for example storing its result objects, which content addressing makes harmless as orphans. That presentation is not built, and it changes `merge3`'s state effect [Unres] |
| `update_ref` writes O(1) medium blocks | unchanged: it rests on an argued incremental backend; see §3 |
| crash, D, D_T | §1: carried under the stated declaration; D_T open |

## 3. Baseline note (not caused by C-6)

R2-P-A1 rests `update_ref`'s O(1)-block bound (A1, proof obligations, line 87 of the case text) on "an incremental backend that is argued, not proved, as in P-A2". F-028 D-6 moved P-A2..P-A5 to unacceptable cost for exactly that pattern, but its effect list does not name P-A1. D-3 keeps P-A1 informal without discussing the block bound. Under G-6 as written, P-A1 would be **Accommodated at unacceptable cost** on C-5.6, and equally on C-6, because no incremental backend is proved on either. This is a pre-existing inconsistency in the baseline. I carry F-028's recorded verdict, as the brief requires, and flag it. It is **not** a regression attributable to C-6.

## 4. Regression?

None. No C-6 change alters any graded part. Limits that still bite: U-8/G-3 (L-106), L-105 (`merge3` witnessed; under Fix 96 also an A6-w question), device-block bounds over whole-state backends only (G-6), and D_T.
