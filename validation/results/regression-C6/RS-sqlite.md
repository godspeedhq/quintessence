# RS-sqlite: real-structure test R-1 (SQLite file format, rollback journal, WAL), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression-like re-run** (PROTOCOL Stage E). SQLite is public: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940), §4.9.1 **rows 5 and 6**. Not modified |
| Baseline | `validation/real-structures/sqlite/RESULT.md` with `validation/real-structures/README.md`: **Accommodated (informal)**. Strict-reading note (b) there: if G-2 requires an encoding, `index_scan`/`index_seek` would be "fix argued", giving unacceptable cost for those two bounds |
| **C-6 verdict** | **Accommodated (informal), unchanged** (same strict note (b), unaffected by C-6) |
| Prediction | row 5: **hit**. Row 6: **hit** |
| Lean | none run |

**Labels.** [Text] · [IA] · [as reported] · [Unres], as in `RS-rocksdb.md`.

## 1. Which C-6 changes touch the test

| C-6 change | Bears on |
|---|---|
| Δ-K6, Fix 96 (FS-12.5) | `scanWit`'s A6-w (row 5) |
| Δ-P1, Δ-P2, Δ-P6 (and P3) | the FS-16 comparison findings 4–6 of SQ §10 (row 6) |
| Δ-K8 `probe_𝔅` | optional. The baseline expressed SPEC §7's page-read bounds as FS-12.9 work grades (G-1(a)) [Text, SQ §4]. See §4 for a strictness note |
| Δ-K3, FS-12.1, Fix 98 | none: χ = coop grades against SQLite's reference, one step per operation [IA] |

## 2. Row 5: `scanWit` and A6-w

C-6's Fix 96 [Text, A14]: "A block that becomes live at `t̂` only to hold R's canonical output is not counted in `wlive_R`." This is the resolution of SQ §10 item 2's ambiguity, and it is labelled not the literal reading (A14).
- `scanWit` is a read presented as an operation. Its witness is Θ(output / c) leaf numbers.
- R's `wlive_R` is O(1), because the output buffer no longer counts.
- So A6-w (`wit_H ≤ c·(cells(ā) + wlive_R + 1)`) fails for long ranges, and `scanWit` is **not admissible as a graded construction** [IA].

The grade never rested on it. It rests on the witness-free observer `scanTC` (SQ §4, §1 item 5 [as reported]). **Outcome unchanged. Row 5: hit.**

## 3. Row 6: FS-16 findings 4–6

| SQ §10 finding | C-5.6 | C-6 statement [IA from the cited text] |
|---|---|---|
| 4 No file namespace (journal creation needs a directory sync, A-create; DELETE's commit point is an `unlink`; EXTRA syncs the directory after the unlink) | cannot be stated | **Stated** by Δ-P2: `create`, `unlink`, `rename`, `dsync` are namespace actions, power-durable once a `dsync` of every changed directory completes `ok` (FA-NS(a), A38). Dependent actions are crash-closed (FA-NS(b), A146). `cex_no_acreate` [as reported] is a run in which the journal's `create` has not been `dsync`'d before a database write lands. DELETE/FULL's lost commit (`cex_full_not_durable`) is an `unlink` that is not power-durable. Caveat: FA-NS has no backend instance (L-127), and its model is not composed with the trace model (L-139, F-77) |
| 5 One crash kind; cannot state "NORMAL durable against application crashes only" | cannot be stated | **Stated** by Δ-P1 and Δ-P3: `crash(proc)` keeps the OS state (FA-4p, A23–A24). WAL/NORMAL and DELETE/FULL commits are class `(durable, delayed(∞))`: proc-durable once issued (SC-2p), with no power bound. FULL/WAL and EXTRA/DELETE are `(durable, durable)`. `app_full_1` and `wal_app` (proc) against `cex_full_not_durable` and `cex_normal_not_durable` (power) [as reported] are then D2′ at the two kinds |
| 6 FA-2 stronger than SQLite needs (torn sectors, garbage extension) | cannot be stated | **Stated** by Δ-P6: FA-2T, where each pending write may land torn and file extension may expose arbitrary values (A91). Database pages carry no checksum, so TornDetect does not hold for them. SQLite is an FA-2T backend **without TornDetect**, which must "tolerate arbitrary values at pending blocks" (A94). Its journal restores the original pages, which the S-level models check (`atomic_*`, `wal_*`, with torn writes and garbage extension [MC-bounded, as reported]). Journal/frame validity stays an external assumption (SQ §5), the analogue of TornDetect for those blocks |

**Scope, as row 6 says.**
- **Single connection**: FA-EX and FA-4w, one process at a time (A25, A26).
- **Multi-process SQLite is outside FA-EX**: L-130 names "multi-process SQLite".
- **WAL's `-shm` wal-index**, shared through the OS and read by a recovering or second process, does not meet SC-RM as written (L-129). It must be declared as a gap. SC-8's release of the file system includes closing that mapping (A80).

All three findings are statable. **Row 6: hit.**

## 4. Strictness note (not caused by C-6; not graded here)

SPEC §7 states point and range costs in **page reads** (SPEC lines 281–282). SQ expressed them as FS-12.9 **work** grades (G-1(a)), and RK, on the same candidate, ruled block reads by observers "not expressible" (RK §4.3). C-6's own Δ-K8 status says "an E₅ work grade is not a read count" [Text, A15, (iii)], which sides with RK's reading. If that reading were applied to SQ:
- the page-read bounds would have to be re-expressed with `probe_𝔅`;
- `get`'s hash probe on the row head would count 1 tuple, but a "met" grade must then show that the per-rowid hash index is declared memory-resident (L-136), and SPEC declares no such cache [IA].

So, on that reading, SQ's point-access page-read bound would not stand as met. That is an **inconsistency between two C-5.6 gradings**, which C-6's text exposes. C-6 does not change G-1(a), and PROTOCOL's C6-G1 adds a route without removing one. So the baseline verdict is carried, and the point is flagged for the orchestrator [Unres].

## 5. Regression?

None. Two sub-items change by text, as pre-registered:
- `scanWit` is resolved as inadmissible, with no effect on the grade;
- findings 4–6 move from "cannot be stated" to stated.
