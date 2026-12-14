# Stage D, round 2: summary (persistence)

- **Frozen version:** C-4.12 v1, SHA-256 `41f8f085…743f`, freeze commit 3b97afc, tag `freeze/C-4.12-v1`. The frozen files were not modified.
- **Challenge sets** (disclosed after the freeze, commit 5172bb0):
  - withheld v2 persistence: A1–A5 and B1–B4, recorded here as P-A1..P-B4;
  - blind invention v2 persistence: B2-1..B2-6, recorded here as PB2-1..PB2-6.
- **Method:**
  - One validation agent at a time, with every challenge built separately, using only the frozen spec's mechanisms.
  - Every Lean file was checked one at a time with `scripts/leancheck.ps1`, which caps Lean at 20 GB and stops it when free RAM falls below 5 GB.
  - The orchestrator re-checked the files the agents had not checked, and spot-checked the rest. It also scanned for sorryAx and fixed two `rw` steps in PA2/Crash that changed no statement.
- **Dates:** 2026-12-14.

## Outcomes

| Id | Structure | Outcome | Main reason / limit |
|---|---|---|---|
| P-A1 | Content-addressed commit DAG, CAS refs, merge, GC | Not accommodated (inherent) | `put(Tree)`/`commit` take unbounded maps and lists (L-70). Β₀ has no hash, so an id is store-local and re-putting the same content after gc gives a new id. |
| P-A2 | MVCC snapshot isolation, time travel, horizon GC | Accommodated (informal) | Write-skew and lost-update are kernel-checked. The result rests on an incremental backend that is argued, not proved. The proved backends rewrite the whole state, which would make the outcome "unacceptable cost". |
| P-A3 | Offset log, retention, key compaction | Not accommodated (inherent) | `append(batch)` takes a batch of any length (L-70). |
| P-A4 | CoW block store, snapshots, clones, birth-time accounting, txgs | Accommodated (informal) | The N=4 history is kernel-checked, the N=10 history is `#guard` only, and device-block bounds cannot be stated in FS-12. |
| P-A5 | Merkle verifiable log | Not accommodated (inherent) | No hash or concatenation, and an L₀ term never builds a byte string (`evalT_str`, machine-checked). `verify_*` take sequences. |
| P-B1 | Crash at every point, reordering and tearing | Accommodated (informal) | Every failure obligation is machine-checked for every admissible backend. Tearing is outside FA-2 but expressible, because FS-16 takes the failure model as a parameter. |
| P-B2 | Corruption, stale writes, misdirected writes | Accommodated (informal) | **The frozen contract does not detect these faults.** Its own `cow` is admissible but returns wrong states (`cow_admissible_but_lies`). A new admissible backend (`vcow`) detects or corrects every fault (machine-checked). |
| P-B3 | Interrupted, nested and repeated recovery | Accommodated (informal) | Idempotence and decision stability at every depth follow from FS-16 alone (machine-checked). Size-independent recovery needs a chosen backend; the spec's redo log fails it. |
| P-B4 | Reclamation racing snapshots under space exhaustion | Accommodated (informal) | Snapshot survival is proved for all histories on a lifespan model. "Destroy must complete" at a full device is not guaranteed (D7/L-50 allow faults). |
| PB2-1 | Lineage-identified cells | Not accommodated (inherent) | `apply` takes a word of any length (L-70). The bounded fragment is accommodated, and the projection lemma is proved. |
| PB2-2 | Escrowed multi-value branching | Accommodated (informal) | Conservation and budget bounds are proved for all reachable states. Merges are `#guard` only, and the version order had to be stored creation order (G1b). |
| PB2-3 | Polynomial-sealed block store | Not accommodated (inherent) | It needs secret randomness and storage an adversary can change: there is no randomness (FS-2.8), every fact is public (L-2), and there is no multiplication. The invention's absorption claim is false (`no_absorption`). |
| PB2-4 | LCA-closed retention | Not accommodated (inherent) | `commit` takes unbounded parent sets and content (L-70). The fragment and the characterisation theorem are machine-checked. |
| PB2-5 | Glued authority regions (joint custody) | Not accommodated (inherent) | A commit has one principal and a grant gives a veto, not consent. 2-of-2 custody holds only up to veto, for grantees fixed at installation. |
| PB2-6 | Nested lineage cells LIC^(n) | Not accommodated (inherent) | Unbounded traces at every level. Well-formedness is proved for all n. The invention's atomicity claim is false (`batch_sem`). |

**Totals:**

| Outcome | Count |
|---|---|
| Accommodated (machine-checked) | 0 |
| Accommodated (informal) | 7 |
| Accommodated at unacceptable cost | 0 |
| Not accommodated (construction failure) | 0 |
| Not accommodated (inherent) | 8 |
| Challenge ill-posed | 0 |

**Lean files not certified:** PA1/Refs and PA3/Log, both stopped at the free-RAM floor. Facts checked by `#guard`/`#eval` only are named in each results file.

## What round 2 shows (Empirical observation)

1. **Safety is guaranteed by the frozen contract; resources and integrity are not.**
   - Crash atomicity, recovery idempotence and decision stability follow from FS-16 for every admissible backend (P-B1, P-B3).
   - Bounded recovery, size-independent commits, corruption detection and completion under exhaustion depend on a backend that the frozen spec does not specify (P-A2, P-B2, P-B3, P-B4).
   - FS-16's admissibility condition is too weak to rule out a backend that lies under corruption (`cow_admissible_but_lies`).
2. **Structured arguments (L-70) are again the dominant cause of failure:** P-A1, P-A3, P-A5, PB2-1, PB2-4 and PB2-6.
3. **No hash and no byte strings (L-12)** rule out content addressing and verifiable logs (P-A1, P-A5).
4. **Single-principal commits:** the spec cannot express consent by several parties (PB2-5).
5. **No randomness or secrecy** (FS-2.8, L-2) rules out probabilistic integrity schemes (PB2-3).

## Errors found in the challenge texts (recorded, not corrected)

- A2: an unrestricted floor `F` conflicts with snapshot reads; narrowed so that `set_floor` may not run ahead of the clock.
- A3: truncation can push `start` past `cp`; narrowed so that truncation also raises `cp`.
- B2-3: the "update absorbs tampering" claim is false (`no_absorption`).
- B2-5: the multi-way compose flag is confirmed by a counterexample (`flag_closure`).
- B2-6: the "atomicity difference" claim is false (`batch_sem`).
