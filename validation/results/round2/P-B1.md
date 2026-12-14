# Stage D result: P-B1, crash at every point of a multi-block atomic operation under adversarial reordering and tearing

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §B1; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | Generic: facts `Bal(a, n:Int)`, `Ctr(c:Int)` and one invocation `xfer(i, j, x)` (IA). Hosted in P-A2's `K_mvcc` as one SI transaction (IA) |
| Lean | `Quintessence.Validation.PB1.Torn` (checked: 0 errors, **peak 234 MB**, 2 s); `PA1.MediumD` (checked in P-A1) |
| **Outcome** | **Accommodated (informal).** Every failure obligation of B1 is machine-checked: for every crash point (every prefix of the transfer's action sequence and every point after acknowledgement), every outcome of model D **and of the tearing model D_T with declared SA**, any number of interrupted recoveries and one complete recovery, the recovered state is `s0` or `s1`, is `s1` once acknowledged, preserves `Σ bal`, and has `c = c0 + 1 ⇔ balances = s1's`. This holds generically for every backend admissible under any failure model (FS-16.4), and concretely for a sector-level copy-on-write backend proved admissible under D_T (`cowT_correct`). **Tearing is therefore expressible and handled**: it is outside FA-2 (machine-checked), but FS-16.4 is parametric in the failure model and MC-T26 needs only `Correct fm M`. What is informal: the L₀ text of `xfer`, the hosting inside A-challenge representations (A2 argued; A4 needs an extra operation), and the transport of `cowT` to F₄.₉ states (the generic lemma exists; it was not instantiated) |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of shadow paging and write-ahead logging was not removed. The construction uses only FS¹¹ and the candidate-neutral persistence model. No frozen file or existing file was changed. P-B1 was built on its own. It reuses P-A1's `MediumD` result (D = FA-2 at block granularity) by citation only; the construction rules were not changed by any other result.

## 1. Subject and interpretation

**Abstract state.** The counter `c` and the balances `bs = [bal(a_1), …, bal(a_r)]`, `r ≥ 3` (`PB1.Torn.Acc`). `xfer(i, j, x)` sets `bal(a_i) -= x`, `bal(a_j) += x`, `c += 1` (`xfer`, `xferB`).

**Interpretation choices.**
1. `i ≠ j`, both `< r`, and `x ≠ 0`. With `x = 0` (or `i = j`) the balances of `s0` and `s1` coincide, and B1's clause "`c = c0 + 1 ⇔` balances equal those of `s1`" is false for `s0` itself. The clause is meant for a real transfer.
2. **SA is declared** (B1 permits it): a sector is never itself mixed. No other assumption beyond D/D_T is used. **No checksum** is used, so no `2^-w` escape is claimed.
3. B1-S (service termination): issued writes behave as in D, so the crash relation is the same and every theorem applies unchanged (IA).
4. "Recover once without faults" is strengthened to: any number of interrupted recoveries, then one complete recovery (`crash_event`).

## 2. Construction

### 2.1 In F₄.₉ (IA)

- **Generic hosting.** One extension with heads `Bal(a, n)` and `Ctr(c)`. `xfer(i, j, x)` is one invocation: it reads `Bal(a_i, n)`, `Bal(a_j, m)` and `Ctr(c)`, deletes them and inserts `Bal(a_i, n − x)`, `Bal(a_j, m + x)` and `Ctr(c + 1)`. Β₀ has `Int` `+` and `−` (FS-1.3). The arguments are atoms (FS-13). One invocation is one commit (FS-2.8), so B1's atomicity is exactly FS-16 SC-1/SC-2 for that commit.
- **Inside A2 (P-A2, Accommodated informal).** The accounts and the counter are keys. A transfer is `begin`, three `write`s and `commit`. Only `commit` changes the committed set, and it is one invocation. A2's values are `Str` and L₀ has no string arithmetic, so the client computes the new values from its snapshot reads. First-committer-wins (A2) rejects a concurrent transfer on the same keys. The abstraction for B1 reads committed versions only. A crash before `commit` lands therefore yields `s0` (P-A2 §1 item 4: open transactions survive and stay uncommitted).
- **Inside A4 (P-A4, Accommodated informal): not built.** `K_cow` has one txg per mutating operation, and `write` touches one block. A transfer needs a three-path write in one txg, which is a new operation over the same representation (unbuilt). A1, A3 and A5 are not accommodated (round 2), so hosting there is limited to their fragments and was not attempted.
- **Distinct blocks.** Every admissible backend over F₄.₉ states encodes one fact per page (`C44.Persist.enc`). `Bal(a_i)`, `Bal(a_j)` and `Ctr` are distinct facts, so they are distinct pages. For the backends here a page is a whole block at `slot b m`, and `acct_blocks_distinct` gives pairwise distinct blocks other than the root block 0.

### 2.2 Model D_T in the persistence model (`PB1.Torn` §1)

- A block is `S + 1` sectors (`SBlk S U := Fin (S+1) → U`). `dtCrash d p img`: every (block, sector) independently holds its epoch-start content or that sector of **any one** write to the block in the epoch. `fmDT S U := ⟨honestFlushes, dtCrash⟩`. The barrier is honest (B1's barrier), so FA-1 holds.
- `reorder_sub_dt`: model D (FA-2's `reorderCrash`, equal to D by `PA1.MediumD.D_iff_crashSubset`) is contained in D_T. So every theorem under `fmDT` covers D too, for every `S` (and `S + 1 = 1` is D itself).
- `dt_not_crashSubset`: with two sectors, D_T violates `CrashSubset` (FA-2). Tearing is **outside FA-2 as worded** ("no torn blocks").

### 2.3 The backend `cowT` (`PB1.Torn` §3)

- This is shadow-root copy-on-write on raw sector blocks. Block 0 is the root. **Every sector** of the root block carries `rt b n`, and recovery reads **sector 0 only**, which is atomic by SA. Page `m` of slot `b` is a whole multi-sector block at `slot b m`.
- Commit: write the new pages into the inactive slot, then a barrier, then the root block, then a barrier, then acknowledge (`ackAt` = the whole program).
- A torn page lies in the inactive slot until a barrier has made it whole. A torn root block yields old or new in sector 0. That is the whole argument.
- `crash_epochs_gen`: the crash anatomy of an epoch program under an honest flush and **any** crash relation (the repository's `crash_epochs` needs `CrashSubset`).
- `cowT_correct : Correct (fmDT S (RSec C)) cowT`, the full storage contract (SC-1 to SC-7).

## 3. Obligations

### 3.1 B1's obligations

| Obligation | How | Status |
|---|---|---|
| Crash at every `t ∈ {0, …, L}` (and after) | `CrashAfter … k img` for every `k : ℕ`: `take k` is every prefix, and `k ≥ L` is every post-acknowledgement point | **MC** (`b1_DT`, `b1_generic`, `b1_D_cow`) |
| Every D outcome (per-block choice) | `reorder_sub_dt` + D = FA-2 (`PA1.MediumD`); `b1_D_cow` with the spec's own `cow` | **MC** |
| Every D_T outcome (per-sector choice, SA) | `fmDT`; `cowT_correct`; `b1_DT` | **MC** |
| No ordered persistence within an epoch; a later write (root) may persist while an earlier one does not | `dtCrash`/`reorderCrash` choose each address independently; the proof never orders writes within an epoch. Without the barrier, `cowNB_not_atomic` (existing) shows exactly this failure | **MC** |
| Before acknowledgement: `α(recover) ∈ {s0, s1}` | `b1_DT` (`t = s0 ∨ t = s1`) | **MC** |
| After acknowledgement: `s1` | `b1_DT` (`ackAt ≤ k → t = s1`) | **MC** |
| `Σ bal` unchanged; `c ∈ {c0, c0+1}`; `c = c0+1 ⇔` balances of `s1` | `b1_props` (`sum_set`, `xferB_sum`, `xferB_ne`) | **MC** |
| Forbidden: one balance change only; `c` disagreeing; `Err` | Consequence of `t ∈ {s0, s1}`, `s0 ≠ s1` and `recover = some (encA t)` | **MC** |
| `α` depends only on durable content | `α = recover`, a function of the image | **MC** (by construction) |
| Checksum width | None used | Declared |
| Finite, complete case analysis (G4) | Symbolic over all `k`, all crash images, all `S` | **MC** |
| Generic accommodation | `b1_generic`: any `fm`, any `M` with `Correct fm M`, any injective encoding | **MC** |
| Hosted in ≥ 2 A-representations | A2 argued (§2.1); A4 needs a new three-block operation (unbuilt) | **IA / open** |
| Distinct blocks for `a_i`, `a_j`, `c` | `acct_blocks_distinct` (one page per block); F₄.₉: one fact per page (`C44.Persist.enc`) | **MC** (layout) + IA (fact encoding) |
| B1-S | Same crash relation | IA |

### 3.2 FS-16 contract and failure assumptions

| Item | Finding | Status |
|---|---|---|
| D1–D3 for the transfer | The transfer is one commit. MC-T26 (a), (b), (f), (h) on L0E (`C413.PersistE.persist_*E`) assume only `Correct fm M` (or `CorrectEq`), for **every** `fm` | MC (existing, fm-generic) |
| FA-1 HonestFlush | Holds for `fmDT` (`fmDT_honest`) | MC |
| FA-2 CrashSubset | **Fails** for D_T (`dt_not_crashSubset`). It is a hypothesis of the repository's two toy backends (`cow_correct`, `redo_correct`), not of MC-T26. FS-16.5's sentence "satisfies D1 to D7, under FA-1 to FA-7" over-lists FA-2 for a backend proved admissible under another model. FS-16.5's first sentence ("the hypotheses under which their backend is proved admissible") covers this case | MC + reading |
| FA-6, FA-7 | Not exercised (no corruption, no rollback) | — |
| Transport `cowT` → F₄.₉ states | `C44.Persist.correct_comap_spec` is fm-generic: `cowT.comap enc dec` is `Correct (fmDT …)` once facts fit in a block. Not instantiated here (a file importing both would duplicate `cowT`) | IA (one-line composition of MC lemmas) |
| D_T **without** SA | Not handled: a sector itself may tear and no atomic unit remains. B1 permits SA | Out of scope (declared) |

So the answer to "can the frozen failure model express the adversary?" is as follows. **Reordering** is FA-2 exactly. **Tearing** is not FA-2, but it is a failure model in FS-16.4's sense, and a backend admissible under it exists and is machine-checked. It is **expressible and handled**, not assumed away.

## 4. Costs

- **Device actions per transfer:** `cowT` (like `cow`) rewrites every page, plus one root write and two barriers. That is Θ(|σ|) blocks per commit. B1 states no cost bound. G2's anti-serialization concern is about A-challenges' bounds, and it is not met by these toy backends (P-A2 §5).
- **E₀ (generic `xfer`):** O(1) with ground keys on `Bal` and `Ctr` (FS-12.7).
- **Storage:** two slots, so 2·|σ| + 1 blocks.

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Balances and counter are stored exactly (`encA_inj`) |
| 2 | Identity preservation | Account identity is its index/key. It is unchanged by a transfer |
| 3 | Relationship preservation | None beyond the sum invariant, which is preserved (MC) |
| 4 | Operational completeness | `xfer` is one invocation (IA); the persistence side is MC |
| 5 | Semantic correctness | `{s0, s1}` exactly, ack ⇒ `s1` (MC) |
| 6 | Invariant preservation | `Σ bal` and the `c`/balance coupling hold for every recovered state (MC) |
| 7 | Composability | The generic theorem holds for any admissible backend and any state encoding (MC). A2 hosting IA |
| 8 | Computational complexity | O(1) E₀ per transfer |
| 9 | Storage complexity | Θ(\|σ\|) block writes per commit with `cow`/`cowT` (no incremental backend proved) |
| 10 | Failure semantics | **D and D_T (SA) at every crash point, with interrupted recovery: MC.** No checksum, no ordering assumption |

## 6. Machine-checked artefacts

- **Checked:** `formal/lean/Quintessence/Validation/PB1/Torn.lean`, with the watchdog (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor), after its last edit: **0 errors, peak 234 MB, 2 s**. `#print axioms` for `dt_not_crashSubset`, `cowT_correct`, `b1_DT`, `b1_D_cow`: only `propext`, `Classical.choice`, `Quot.sound`. Imports only `Quintessence.Persistence.ShadowRoot`.
- Main declarations:
  - model: `dtCrash`, `fmDT`, `reorder_sub_dt`, `dt_not_crashSubset`, `crash_epochs_gen`;
  - backend: `cowT`, `cowT_crash`, `cowT_correct`;
  - B1: `xfer`, `b1_props`, `b1_generic`, `acct_blocks_distinct`, `b1_DT`, `b1_D_cow`.
- No `sorry`, `admit`, `axiom` or `native_decide`. Nothing is `#guard`-only.

**Open / informal:**
- the L₀ program `xfer` and its run on L0E;
- hosting inside A2 (argued) and A4 (needs a new operation);
- the `comap` instantiation of `cowT` on F₄.₉ states;
- D_T without SA;
- an incremental backend.

## 7. What this says about the foundation

- **Positive.**
  - FS-16 keeps the failure model a *parameter* of admissibility (`Correct fm M`), and MC-T26's serial theorems use nothing else. So a stronger adversary (tearing) needs no change to the foundation, only a backend proved under it. The repository lacked one (P-A2 and P-A4 left D_T open). `cowT_correct` closes that gap for SA.
  - The one-invocation-per-operation discipline makes multi-block atomicity a single FS-16 commit.
- **Negative / textual.**
  - FS-16.5 presents FA-2 as an assumption of FS-16's guarantees. In fact it is a hypothesis of the two toy backends only. The text should say "FA-1 to FA-7, *or the failure model under which the backend is proved admissible*".
  - The proved backends still rewrite the whole state (cost), as in round 2's A-results.
