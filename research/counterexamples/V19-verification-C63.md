# V19: verification of C-6.3's FS-16 rewrite (freeze item C6-V16)

**Date:** 2026-12-19. **Kind:** a narrow verification check, not a full round. **Object:** `foundations/candidates/C-6.3.md` (draft 3 of C-6, committed at `7800f1a`), with the C-6.2 sections it incorporates by reference. The check covers the rewritten FS-16.1 and FS-16.3 and the clauses they read:
- crash kinds and failure events;
- the namespace (FA-NS (a) to (e));
- commit classes, epochs, lineage and liveness, κ-durability, grace and κ-binding;
- D2′ to D4′, D8′, FA-8 and SC-10;
- SC-1m and `TraceC6`;
- FA-1′ per handle, SC-8, SC-DR;
- FA-6′ and SC-INT;
- FA-2T.

It is required before the persistence model phase (M6-6).

**Scope.**
1. Every R17 finding: does C-6.3's fix remove the defect without adding one? Each R17 trace is re-run against the new text.
2. Direct attacks on the new mechanisms.
3. Brief checks:
   - the forcing-threshold rewrite (Δ-A1, Δ-K9 and the FS-12.5 clarification);
   - Δ-K8's repaired (TC)(i) charge;
   - the C6 Lean names C-6.3 cites;
   - `foundations/frozen/`.

**Inputs read:**
- **In full:** C-6.3; R17.
- **In part:**
  - C-6.2: Δ-K8 to Δ-P6, lines 244–453;
  - V18, for format;
  - frozen C-4.12: FS-12.5 (lines 1259–1266); FS-16.2 (R1, line 1560); FS-16.7(3) (line 1645);
  - frozen C-5.6: the `wlive` and A6-w rows;
  - the real-structure results, for every mention of `wlive`, `scanWit` and A6-w (SQ §4, §10 item 2; RK; RZ; TP);
  - V3-C2, V3-C4 (`finalise`).
- **Lean, read only:**
  - `Validation/V3/C11/Model.lean` (lines 1–250: `openF`, `wb`, `report`, `fsync`, `evict`, `naive_retry_loses`, `p2_reopen_sees`, `p2_consumed_misses`, `pstep`);
  - `Persistence/Device.lean` (`fmTorn`, `fmReorder`);
  - `Persistence/ShadowRoot.lean` (`cow_torn_not_atomic`);
  - `C5/RECHECK.md` (RC-37 rows);
  - `grep` for every C6 and C5 name that C-6.3 cites.

**Isolation and constraints:**
- `quintessence-sealed` was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened.
- No existing file was edited. Two files were created: this one, and `formal/lean/Quintessence/Review/V19/StaleRead.lean`.
- That Lean file was checked once by `scripts/leancheck.ps1` under the lock `formal/lean/.leanlock`. I created the lock and removed it. Result: `errors=0`, 3 s. It contains no `sorry`, `admit`, `axiom` or `native_decide`.
- No `lake build` was run. Nothing was committed or pushed.

**Tags:**
- [CEx-hand]: a hand trace.
- [CEx-Lean]: a trace checked by `decide` in the file above.
- [Text]: an argument from the candidate's text.
- [Src]: a reading of Lean source.
- [IA]: an informal argument.
- [Known, UNVERIFIED (confidence)]: a systems fact cited from memory and not re-checked.

**Classes,** as in R17:
- **Core:** a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Blocks M6-6? |
|---|---|---|---|
| **V19-C1** | **Stale reads inside an epoch break D1 for delayed classes.** SC-DR constrains reads only after a recovery. C-6.3 argues that within an epoch a failed writeback triggers SC-8 "before any read that would matter". That is false. V3-C11's model lets a page whose writeback failed be evicted (`wb … false true`, or `wb … false false` then `evict`). A later read then returns the **old** durable content. Under a delayed class no flush separates commits, so the next `prog^d` reads a stale block before any `err`. In a minimal redo log, recovery then yields commits `[1, 2, 4]` [CEx-Lean] | **Core** | **Yes** |
| **V19-C2** | **Whose `err` is a failure event?** FA-1′ explicitly admits foreign handles. A foreign `fsync` can consume an error (V3-C11 `p2_consumed_misses`), and the implementation's own handle, which would have seen it, dies in a `crash(proc)`. Both readings of "an `err` from a flush" then fail. (i) If a foreign `err` is not a failure event, the recovery has kind proc and D2′/D3′ demand an issued-but-lost state: no resuming implementation complies (R17-C1's outcome, by another route). (ii) If it is one, `t_c` precedes later acknowledged commits: D1 (`⊑ h(R)`) forbids keeping them, and the implementation cannot know `t_c` | **Core** | **Yes** (one sentence) |
| V19-N1 | **FA-1′(b) regresses R16-N1.** (b) now excepts only failures "before `h` was opened and reported before `h` was opened". In `naive_retry_loses` (write; `fsync` → EIO; `fsync` → Ok on the **same** handle; disk OLD), the write failed **after** the handle opened, so (b) declares it power-durable. FA-1′ is false of the P2 model it claims to be, and Δ-P1's carry-over paragraph is wrong for an in-process SC-8 recovery | Non-core (assumption) | **Yes** (one sentence) |
| V19-N2 | **SC-1m covers only runs of `prog^d`.** Every meta-commit is `(durable, durable)` (Fix 72), so every delayed deployment runs some `M.prog` from an image holding other commits' pending writes. No clause covers a crash before that program's first flush: not SC-1m, and not `Correct` (which starts from `⟨d, []⟩`). D8′'s maintenance reservation writes are likewise outside SC-1m's pending list | Non-core (contract) | **Yes** (one sentence) |
| V19-N3 | **D8′'s exemption is wider than R1's.** C-4.12 exempts request-named Idents that are **unallocated**; C-6.3 exempts every request-named Ident. A client can name any Ident as a query constant, so an Ident minted by a delayed commit, named by guess and shown allocated, can be re-minted after a rollback. The claim "a client can name only Idents it received" (C-6.2 Δ-P3(iv), incorporated) is false | Non-core | No |
| V19-N4 | **FA-2T now has no natural instance.** FA-2T lets a torn block hold an **arbitrary** value (`fmTorn`). C-6.3 rightly removes the CM route (torn values are valid contents) but says checksummed records handle tears. An arbitrary tear can be the valid encoding of a different commit, so a checksummed redo log is not FA-2T-correct. SC-1m's "[IA] plausibly … FA-2T" is false. By per-block detectability, every CM is empty on written blocks under FA-2T, so "an FA-2T backend with SC-INT" is vacuous | Non-core (assumption, outcome claim) | No (before freeze) |
| V19-N5 | **The FS-12.5 "clarification" is not the literal reading.** "`wlive_R` counts the words R writes" contradicts FS-12.5's definition just above it (differing words, newly live blocks, freed blocks). Excluding a newly live output block is a resolution, not a literal reading. No frozen result changes (RC-37, SQ, V3-C2, V3-C4 checked) | Non-core (cost layer) | No |
| V19-N6 | **FA-NS(e) and SC-8's remount are under-specified for real file systems.** (a) A remount needs the file system released: on ext4 a read-write remount after a journal abort is refused, so an unmount is needed, and that fails while the implementation keeps the long-lived handles L-124 recommends. (b) An fsck between unmount and mount can change the namespace beyond FA-NS(b)'s outcomes. (c) `err` must mean an I/O failure; otherwise `EEXIST` or `ENOENT` would make the file system sticky. L-126 states none of these | Non-core (assumption) | No |
| V19-E1 | Δ-P1 defines "landed" by "SC-9(i)'s store-wide flush". The flush is now SC-9(ii) | Editorial | No |
| V19-E2 | SC-1m. (a): under FA-2T, does a torn write count as "landed"? If it does, (a)'s second sentence is unsatisfiable. (b): "after commit `m`'s writes were issued" needs "and before commit `m+1`'s" | Editorial | No |
| V19-E3 | SC-DR design (b) scans "every block of every file", but the address space is unbounded (FA-4). It should scan the written extent. "Reads only by DurableRead … in every later epoch" also forbids a later recovery from switching to convergence | Editorial | No |
| V19-E4 | SC-INT verifies "every block it reads **from the durable image**". After convergence, ordinary reads go through the cache, which may hold a corrupted block loaded from disk. It should say "every block it reads" | Editorial | No |
| V19-E5 | C-6.2's sentence "FA-1′ applies to `dsync` as to `flush`" is gone from the restated FA-NS(a), yet Fix 78 is listed as kept. Which `dsync` reports a namespace failure is now implicit | Editorial | No |
| V19-E6 | SC-8 should say that after a remount, recovery restarts at SC-9(i). A directory listing taken before the remount is stale | Editorial | No |
| V19-E7 | The evidence status attributes the cited C6 names to commit `db29501`. `Core6`, `Anti6`, `Cost6Gen`, `GenericSet6` and `Mor` (`invoke_up_C56`, `costE6_anti`, `cost6_generic`, `eval6_generic_set`, `mor56`, …) were added in `a0667b8` | Editorial | No |
| V19-E8 | SC-10's deadline `t_r + δ − λ` against `TraceC6`'s "`sync` events **between** commits": a commit that runs past the deadline makes SC-10 unmeetable unless the implementation delays the commit. State which | Editorial | No |
| V19-E9 | D8′, second bullet: "outside every state that is power-durable and recoverable" parses as "outside every power-durable state". Intended: "outside every state; the record is power-durable and recoverable …" | Editorial | No |
| V19-E10 | Δ-P3(ii) "Consistency … by induction". The invariant `a* ⊑ h(R)` holds **by definition** (binding requires liveness), so no induction is needed. The real content is the satisfiability bullet, which also needs exact reads (V19-C1) and exclusive error reporting (V19-C2) | Editorial | No |

**Counts:**
- core **2** (V19-C1, V19-C2);
- non-core **6** (V19-N1 to N6);
- editorial **10** (V19-E1 to E10).

The epoch, lineage and liveness mechanism, the main R17-C1 repair, **is sound** (§3.1). Both core findings lie in the environment model around it: what a program reads within an epoch, and whose errors count.

---

## 2. Findings in detail

### V19-C1. Stale reads inside an epoch [CEx-Lean; Src: V3-C11 `wb`, `evict`; Text]

**Text.**
- SC-DR: "**Before any recovery resumes**, … visible content equals durable content …".
- Δ-P4, "Why this closes R17-C3", "*Within an epoch:* divergence arises only from a failed writeback (FA-1′(c)). By (e) that failure is reported to the implementation's own open handles at their next flush, which triggers SC-8 and a recovery **before any read that would matter**".
- SC-1m: "the implementation issue[s] … the writes of `M.prog^d` for commits `i+1, …, k` in order", where `M.prog^d(d, s)` reads an image `d`. Which image is not said.
- FA-1′(c) says only that a failed write's visible content "may differ from its durable content".

**Model fact [Src].** In V3-C11, `wb s p false true` evicts the page on EIO. `wb s p false false` marks it clean, and `evict` may later drop that clean page. After either, `vis` returns `disk`, the **old** value, not the value the process wrote.

**Trace** (`Review/V19/StaleRead.lean`, verbatim copies of V3-C11's `FS`, `upd'`, `vis`, `write`, `wb`, `report`).

The backend is a minimal redo log:
- block 0 holds `tail`;
- record `c` is the value `100 + c`;
- `progD s c` reads `tail` from the visible image, writes the record at `tail`, then writes `tail+1` to block 0, with no flush;
- recovery replays blocks `1 .. tail−1`.

The execution:
1. The durable image denotes `[1, 2]` (tail 3), and it is clean. Class: power delayed, for example `(durable, delayed(δ))`.
2. Commit 3 (`progD`): block 3 := 103, tail := 4. The writeback of block 3 succeeds. The writeback of block 0 fails, and the page is evicted (`stale_tail_read`: visible tail = 3).
3. Commit 4 (`progD`) reads tail = 3 and writes block 3 := 104, tail := 4. Both writebacks succeed.
4. The next flush through fd 0 reports `err` (`err_reported_later`). SC-8 applies, and the recovery has kind power.
5. At recovery, visible content equals durable content on every touched block (`converged_at_recovery`), so SC-DR holds. Replay gives **`[1, 2, 4]`** (`stale_read_breaks_prefix`).

`[1, 2, 4]` is commit 4 applied without commit 3: no committed state, so D1 fails. With the page kept (`ev = false`), the same run gives `[1, 2, 3, 4]` (`exact_read_prefix`).

The implementation met every SC:
- SC-8 and SC-9 hold.
- SC-DR holds.
- The backend is SC-1m-correct for exact images: a crash over correctly computed pending writes always yields a prefix [IA].

SC-1m does not apply, because the pending list is not "the writes of `prog^d`" on the image the commits actually produced. Durable classes are not affected: each `M.prog` starts from the image after an `ok` flush, where visible equals durable.

**Plausibility.** SQLite keeps its WAL append point in the `-shm` wal-index, a shared mapping that is never `fsync`ed. Readers also read WAL frames through the OS. [Known, UNVERIFIED (low)]

**Fix (one or two sentences).**
- Add to SC-1m (and the FS-16.4 serial bullet): `prog^d` for commit `j` receives the **logical image** `applyW(d, writes of i+1..j−1)`.
- Add to FS-16.4: a backend program takes the content of every block it wrote since the last `ok` flush covering that block **from process memory**, not from the visible image.

The alternative assumption, "a failed write stays visible until reported", is contradicted by V3-C11's `ev = true` variant and by `evict`.

### V19-C2. Foreign error consumption and the ownership of `err` [CEx-hand; Src: V3-C11 `openF`, `p2_consumed_misses`; Text]

**Text.**
- FS-16.1 (Fix 75, unchanged): failure events are `crash(proc)`, `crash(power)` "and an `err` from a flush or namespace operation (kind power)". It does not say whose flush.
- FA-1′ reasons about "some handle" and foreign `fsync`s, and C-6.3 says "R17-N1's trace (a foreign `fsync` consumes the error) no longer defeats SC-8".
- FA-1′(e) gives a report to "every handle that was open … when the failure occurred", and to any handle only "if no handle has reported it yet".

**Trace** (class `(durable, delayed(δ))`, SQLite WAL NORMAL).

This is V3-C11's `p2_consumed_misses` with `_fd1` as the implementation's handle:
1. `t = 0`: `r = ok(κ₃)` is released once frame 3 is issued, so `(0, 3)` is proc-durable by D3′. `γ_proc(r) = 0`, so `r` is proc-binding at once.
2. The writeback of frame 3 fails, and the page is left clean. A foreign process (a backup tool) opens the WAL after the failure. P2 gives it `seen = errseq − 1`, so its `fsync` reports EIO and sets `rep = errseq`.
3. `t = 1`: `crash(proc)`. The implementation's handle, which would have seen the error, is gone.
4. Recovery `R`. The new handles get `seen = errseq` (`rep ≥ errseq`), so SC-9(ii) returns `ok`. Frame 3 is OLD on disk, and DurableRead and SC-DR both show it as missing.

Reading (i): a foreign `err` is not a failure event.
- `R` has kind proc, and `(0, 3)` is live (`h(R) = (0, 3)`), so `r` is proc-binding and **D2′ demands `(0, 3) ⊑ s′`**. The durable image cannot provide it, so only faulting complies, and D3′ at `t = 0` is false otherwise.
- The recovering process cannot tell this case from a power crash that lost an unsynced tail, because SC-9 is kind-blind by design. To comply, it must fault whenever the tail is missing. That is R17-C1's conclusion ("never resume"), reached by another route.

Reading (ii): a foreign `err` is a failure event.
- Then `t_c` is the foreign `err` at step 2, and **the implementation keeps running** after it, because SC-8 has not fired.
- Suppose a durable-class commit κ₄ is then flushed `ok` on another file (for example, a RocksDB WAL while the error hit an SST page) and acknowledged at `t_r > t_c`. A later recovery has `t_c` before `t_r`. So κ₄'s response is not binding (`t_r + γ ≤ t_c` fails), and D3′ does not constrain the recovery either (its first failure event is before `t_r`).
- Worse, `h(R)` is the head at `t_c`, so **D1 ("resume … `⊑ h(R)`") forbids resuming at a state that includes κ₄**, even though κ₄ is durable. The implementation cannot know `t_c`.
- This holds even without the crash. The implementation's own handle later reports the error, and SC-8's recovery still has `t_c` at the foreign `err`.

**Why the per-handle repair does not cover this.** R17-N1 offered two fixes: exclusive access, or per-handle reporting. C-6.3 took only the second, which needs the implementation's handle to survive until its next flush.

**Fix (one sentence).** Add to FA-4w: *no other process flushes, syncs or opens the backend's files and directories*. With exclusive access, every `err` is the implementation's, and FA-1′(e)'s second sentence covers a dead process's handles. Alternatively, define `err` events as those reported to the implementation, and add an assumption that excludes foreign consumers. In either case, `TraceC6`'s `err` event needs an owner.

### V19-N1. FA-1′(b) against `naive_retry_loses` [Src; Text]

- **C-6.2's (b)** excepted writes "whose failure was reported, with an earlier `err`, to some handle". R17 §3.1 found this consistent with `naive_retry_loses`.
- **C-6.3's (b)** excepts only writes "whose writeback failed **before `h` was opened** and whose failure had been reported … **before `h` was opened**".

`naive_retry_loses` runs: `openF` (fd), `write`, `fsync fd` → EIO, `fsync fd` → **Ok**, and then `(crash s3).disk 0 = 1` (OLD). The write failed after `fd` was opened, so C-6.3's (b) declares it power-durable after the second `ok`. That is false in the P2 model that C-6.3 says (b) and (e) "are".

The same error is in Δ-P1, "Why FA-2 backend proofs carry over" ("every pending write has landed except writes whose failure was reported … before the recovering process opened its handles"). That fails for an SC-8 recovery run by the same process on its existing handles. The model then counts the failed write as landed, and SC-1m(a)'s "landed ⇒ `j ≥ j′`" demands a state that a real P2 kernel has lost.

**Fix.** "(b) `ok` through `h`: every write to `f` issued before the flush is power-durable, **except writes whose writeback failed**." With (e), every failure while `h` is open is reported to `h` before any `ok`, so nothing is lost.

### V19-N2. SC-1m and mixed sequences [Text; Src: `Persistence/Contract.lean` `Complete`, as cited by R17-N3]

- Fix 72 makes every meta-commit `(durable, durable)`, so it runs `M.prog`, with flushes.
- A meta-commit after delayed commits `i+1..k` starts from an image holding their pending writes. A crash before its first flush leaves a pending list made of `prog^d` writes followed by a prefix of `M.prog`.
- SC-1m quantifies only over `prog^d` runs, and C-4.12's contract only over runs from a clean image. So the crash is uncovered, and `serial_D2c_eq6` cannot be proved for any deployment that mixes classes.
- RocksDB's per-write `sync` option is the same pattern for user commits, and D8′'s maintenance reservation raises (write plus flush of a reservation file between commits) also fall outside "no flush in between".

**Fix (one sentence).** Before any commit that runs `M.prog`, the implementation issues a `sync` and waits for its `ok`. Allow maintenance writes and flushes to files disjoint from the commits' files.

### V19-N3. D8′'s exemption [Text: C-4.12 FS-16.2 (R1), FS-16.7(3)]

- **C-4.12's exemption:** C-4.12 FS-16.7(3) exempts "unallocated Idents that the query itself named", and R1 holds for answers "whose query and arguments name only Idents of `Alloc`".
- **D8′ exempts every request-named Ident.**

**Trace.** A delayed commit mints `z`. A client names `z` as a query constant (guessing), and the answer shows `z` allocated, with its facts. A power rollback loses the mint, a later commit re-mints `z` for another entity, and the client observes ABA. This is allowed because `z` was named. "A client can name only Idents it received in responses" is false, because query constants exist (`observer_const_not_alloc`).

**Fix.** Exempt only named Idents **not in `Alloc` of the revealed state**. This needs no write on the read path: a named, allocated `z ∉ Alloc(σ_d)` was minted by a commit program, which reserved it under the reserve-ahead design.

### V19-N4. FA-2T with arbitrary tears [Src: `fmTorn`, `cow_torn_not_atomic`; Text]

`fmTorn` lets every pending address take **any** value. Take a redo log with checksummed, sequence-numbered records, with record `i+1` pending. A crash may set its block to the exact encoding of a different commit κ′ (other arguments) with sequence `i+1` and a valid checksum. Recovery applies κ′ and yields `σ_i·κ′`, which is not a committed state, so D1 fails.

In C-6.2 this was meant to be caught by PerfectDetection over a CM of torn blocks. C-6.3 correctly withdraws that, because torn values are valid contents. It then says tears are "handled by the backend's FA-2T crash correctness (for example, checksummed records recovered as a valid prefix)", which this trace refutes.

Consequences:
- SC-1m's "[IA] … plausibly meets SC-1m under FA-2 and FA-2T" is false for every encoding whose pending content carries new information.
- With per-block detectability "(FA-2T torn outcomes included)", every CM is empty on blocks that can be pending, so the carried "FA-2T backend with SC-INT" is vacuous.
- Some designs survive: a two-slot root whose sequence number is cross-checked against flushed nodes rejects or harmlessly accepts every tear [IA]. They are durable-class only.

**Fix.** Give FA-2T an explicit, external **torn-detection** assumption (a torn block fails the backend's per-block check: the G-3 analogue), or model tears as a sector mix of old and new. Then exclude torn contents from "valid" in per-block detectability.

### V19-N5. The `wlive_R` clarification [Text: C-4.12 FS-12.5; SQ §10 item 2]

FS-12.5 defines `wlive_R` as the sum of:
- the words that differ in blocks live at both boundaries;
- every word of a newly live block;
- 1 per freed block.

The clarification ("counts the words R **writes** … does not count words R outputs") differs from this in three ways:
- it counts rewritten-but-equal words and scratch blocks that are freed within the step;
- it drops the freed-block term;
- it excludes a newly live output block, which the literal text counts.

That last point is exactly SQ's ambiguity. So the sentence is a resolution, not "the literal reading". By C-6.3's own F1–F3, a text change that flips no verdict goes to the ledger, or must be worded as genuinely literal.

**Effect on frozen results: none found.**
- RC-37 / MC-T16 uses `R_hash`'s annotated per-step charges, whose observers have `wlive = 0` by C-4.12 X14, discharged per reference (C-12.5 MATCH with exception).
- SQ's grade rests on the witness-free observer, and `scanWit` was "built … but not needed".
- V3-C2's witness is O(1).
- V3-C4's `finalise` bound uses R's own writes, and its output is `()`.

**Fix.** Use this wording: "A block that becomes live at `t̂` only to hold R's canonical output is not counted in `wlive_R`."

### V19-N6. FA-NS(e) and the remount [Text; Known, UNVERIFIED (medium)]

**(a) Remount needs the file system released.** On ext4, after a journal abort a read-write remount is refused, so an unmount (and usually `e2fsck`) is needed. An unmount fails while files are open. An SC-8 recovery that keeps its handles, as L-124 and FA-1′(e) encourage, therefore blocks its own remount. This is not a formal deadlock, because a `crash(proc)` or an operator kill releases the handles. But SC-8 should require the implementation to close every handle on the file system, or to exit.

**(b) fsck can change the namespace.** Between the unmount and the mount, `e2fsck` may move or truncate files, so "visible = durable" after the remount may name a namespace outside FA-NS(b)'s outcomes.

**(c) `err` means I/O failure.** `ENOSPC` is already a fault (D7), but `EEXIST` and `ENOENT` would make the file system sticky under (e) as written.

XFS (shutdown) and btrfs (transaction abort, read-only) behave similarly to ext4 for (e) itself, so (e) is a fair approximation (L-126). (a) to (c) belong in L-126.

---

## 3. Attacks that did not break

### 3.1 Epochs, lineage, liveness (R17-C1's repair)

- **Lineage order.** `⊑` is the preorder generated by in-epoch order and `≡`. A discarded parent state `(e′, i′)` with `i′ > j` is never `⊑` a child-epoch head: the only `≡` links are at indices `≤ j`, and in-epoch order only climbs. Ancestors of a name form a chain. ✓ [IA]
- **Non-circularity.** Liveness at `R` uses only the past. Grace uses durability at `t_r`, which is future-dependent but determined by the execution's resumption points, not by any D-clause. So binding and the floor are well defined on a fixed execution, and D2′ is a check. ✓
- **Repeated mixed events,** each traced against the definitions:
  - proc, then power: proc-binding `r` is kept by SC-9's flush, then a power crash inside the power grace. `a*_power` excludes `r`, and the image holds it anyway. ✓
  - power keeping `s_r`, then proc: binding after the grace is correct, because `R₁` read `s_r` from a flushed, converged image. ✓
  - `err` in the window, then a later power crash: liveness decides. ✓
  - proc, then `err` during SC-9: the kind becomes power (the greatest since the last completed recovery). ✓
  - R17-C1's trace and its three-commit aliasing variant: `(1, 1..3)` stay distinct from `(0, 3)`. ✓
- **Class order.** `c^proc ≤ c^power` gives "not proc-durable ⇒ not power-durable", hence `δ^proc ≤ δ^power` on the contributing states and `γ_proc ≤ γ_power`. That is sufficient for the lemma. `(delayed, durable)` is excluded, which is correct, since power-durable implies proc-durable. ✓
- **D3′ after the fact.** Under exclusive access and exact reads, only the implementation's own recoveries can falsify it. An illegitimate discard violates D2′ and D3′ together, and afterwards the state is not live, so obligations do not compound. Corruption leads to a fault, which counts as "does not complete". ✓ The remaining routes are V19-C1 and V19-C2.

### 3.2 Other new mechanisms

- **FA-NS(a) with dependency closure.** R17-N2's trace: `unlink(d2/g)` is not durable until `rename(d1/f, d2/g)` is (needs `dsync(d1)`). The durable set is closed, so (b)'s outcome is well defined. ✓
- **FA-NS(e) solves R17-C2.** A sticky `err` survives `crash(proc)` in OS state (FA-4p). SC-9(ii) keeps failing until a remount, and after it the visible namespace equals the durable one. ✓ Caveats in V19-N6 and E5.
- **SC-DR convergence across epochs (R17-C3).** Every recovery converges every block, so no divergence survives a completed recovery. A recovering process need not know which errors the dead process saw. ✓ The designs:
  - (a) direct I/O realises DurableRead only if writes are direct too. Otherwise the implementation's reads miss its own pending writes: the in-memory requirement of V19-C1's fix. A device volatile cache can also serve non-durable content to an `O_DIRECT` read [Known, UNVERIFIED (medium)]. FA-1′(d) is an assumption that covers this.
  - (b) needs DurableRead for the comparison. A failed rewrite of durable content leaves visible = durable (V3-C11 `ev = false`) or restarts SC-8.
  - (c) declared invalidation is sound under its stated assumption.
- **FA-1′(e) per handle against P2.**
  - `openF`/`report`: a handle open at the failure has `seen < errseq`, and a handle opened while the failure is unreported has `seen = errseq − 1`. Both are reported. ✓ That matches `p2_reopen_sees` and `p2_consumed_misses`.
  - A foreign `fsync` changes only the foreign `seen` (`pstep .otherFsync`). ✓
  - Only (b) is wrong (V19-N1), and only the crash variant is uncovered (V19-C2).
- **Block-local CM with per-read verification (FA-2 backends).** A content that passes the check is not a CM content, so it is this execution's content. That covers R17-N7's later-writes case. Rollback-type corruption stays undeclarable. ✓ (V19-E4 is a wording point.)
- **D8′ reservations off the read path.** Reserve-ahead by maintenance satisfies the fifth serial bullet. With the exemption, D8′ is vacuous for all-durable classes (non-exempt answer Idents are in `Alloc` of a power-durable revealed state). ✓
- **SC-10 for κ = proc and `δ ≥ λ`.** The power deadline is `t_r + δ − λ ≥ t_r`. A flush `err` before `t_r + δ` is a failure event before the binding time. ✓

---

## 4. R17 fix verification

| R17 | C-6.3 disposition | Trace re-run against C-6.3 | V19 verdict |
|---|---|---|---|
| C1 cross-kind aliasing | epochs, lineage, liveness (Fix 80) | Power rollback at `0.5δ`, then `crash(proc)` at `2δ`: `(0,3) ⋢ (1,0)`, not live, `a*_proc = (0,0)`, complies; D3′ at `t=0` holds. With three new commits: `(1,1..3)`, no aliasing. Same-kind variant: proc recovery must keep `(0,3)`, achievable | **Fixed.** No new defect in the mechanism. A different route to "never resume" exists (V19-C2) |
| C2 namespace DurableRead | FA-NS(e) sticky errors; SC-8 waits for a remount | RocksDB `CURRENT` rename, `dsync` err: SC-9(ii) errs until the remount; then `CURRENT` names MANIFEST-1; the visible-only SST name is gone | **Fixed.** Realism caveats V19-N6, E5, E6 |
| C3 SC-DR lost at a later proc crash | convergence at every recovery, every block (Fix 85) | Two-slot root: recovery 1 converges `b` to `v₁`; after `crash(proc)`, recovery 2 converges again; step 5's stale read is impossible | **Fixed across epochs.** A within-epoch hole remains for delayed classes (V19-C1, a different trace) |
| N1 FA-1′ weaker than P2 | per-handle (b), (e) | Foreign `fsync` consumes; the implementation's live handle still gets `err`; SC-8 fires | **Fixed while the handle lives.** Regression: (b) vs `naive_retry_loses` (V19-N1). The `crash(proc)` variant is uncovered (V19-C2) |
| N2 FA-NS durability not closed | Fix 83 | `rename`, `unlink`, `dsync(d2)`: the `unlink` is not durable | **Fixed** |
| N3 no multi-commit contract | SC-1m, `TraceC6`, C6-P(vi), relabelled (ii) and (v) | WAL NORMAL group commit: covered by SC-1m(a) to (c) | **Partly fixed.** Mixed `prog`/`prog^d` sequences and meta-commits are uncovered (V19-N2). `prog^d`'s image argument is unspecified (V19-C1) |
| N4 D8′ and named Idents | exemption; reservations off the read path | `observer_const_not_alloc`'s echo: exempt, no read-path write | **Fixed**, but the exemption is wider than R1's (V19-N3) |
| N5 detectability against FA-2T and `cow` | verdicts corrected; Δ-P6 sentence replaced | RK row G is outside every declarable CM; `cow` claims nothing | **Verdicts fixed.** The replacement sentence makes FA-2T instance-free (V19-N4) |
| N6 `disableWAL` | outside FS-16 | — | **Fixed** |
| N7 SC-INT wider than PerfectDetection | block-local CM; per-read verification | Corrupted cold block read by a later program: rejected at read | **Fixed** (E4 wording) |
| N8 (TC)(i) over-count | Fix 81 | R17's 10/10 vs 1000/1000: `m = 10`, charge 20. R16's 10/1000 vs 1000/1: charge 1000 + ≤ 1. Sound for alternating BFS (≤ `m` steps per side, level order) and for the one-sided plan | **Fixed.** Looseness is at most the crossing level's probes per side, as stated |
| N9 two thresholds | F1 to F3; Δ-A1 provisional; K9 to the ledger | Δ-A1's W2 flip is unbuilt, so F2 applies, with C6-A1. K9's verdict was an ambiguity, so F3 applies | **Fixed.** The replacement clarification is mis-worded (V19-N5) |
| E1 RC-24 names | completed | all six `grep`-found in `C5/Persist5.lean`, `C5/MetaSetext5.lean` | **Fixed** |
| E2 SC-10 for proc; `δ ≥ λ` | Fix 88 | — | **Fixed** |
| E3 TP still conditional | §4 row | — | **Fixed** |
| E4 `err` with no failed writeback | FA-1′(a) | — | **Fixed** |
| E5 "has landed" | defined | — | **Fixed**, but the cross-reference is stale (V19-E1) |
| E6 window conservative | moot | Lossless `crash(proc)` leaves `s_r` live; binding unaffected | **Moot, verified** |
| E7 files found by listing | SC-9(i) | — | **Fixed** (E6 notes the post-remount restart) |

**Summary:**
- of 19 findings, **14 are fixed cleanly** (including the moot E6);
- **5 are fixed with a residual or side effect**: C3 and N3 (V19-C1, N2), N1 (V19-N1, C2), N4 (V19-N3), N5 (V19-N4);
- none is unfixed.

---

## 5. Brief checks

- **Forcing threshold.** F1 to F3 are applied uniformly in §0.3. Δ-A1 is provisional with C6-A1 and a withdrawal rule; U-22 is the right open question. Δ-K9 is in the ledger. The A6-w resolution changes no frozen result or reading (V19-N5): RC-37 stays "[Conj, unchanged]", and SQ's outcome stands because its grade never used `scanWit`.
- **Δ-K8 (TC)(i).** Verified above (§4, N8). The maximum over level-consistent orders makes the charge set-extensional.
- **C6 Lean names.** Each was found by `grep` under `formal/lean/Quintessence/C6/`:
  - `C6/Cost6.lean`: `costE6_up`, `cost6_up_L0E`, `tcost6_div`;
  - `C6/Core6.lean`: `invoke_up_C56`, `metaCommit_up_C56`, `reachable_up_C56`, `invoke_up_L0E6`, `metaCommitR_up_L0E6`, `reachable_up_L0E6`, `reachableR_up_L0E6`, `mor56`, `Formula6.ren`, `Formula6.progOK6`, `Query6.progOK6`, `Query6.outSorts6`;
  - `C6/WF6.lean`: `Formula6.letOK6`, `Term6.sortOf6`;
  - `C6/Mor.lean`: `Mor`, `invoke_up`;
  - `C6/EvalIx6.lean`: `evalQIx6_eq_evalQ6`;
  - `C6/Values6.lean`: `divV`, `modV`, `divV_eq_fdiv`, `modV_range_pos`, `build_bot_of_identPrin6`;
  - `C6/Anti6.lean`: `costE6_anti`;
  - `C6/Cost6Gen.lean`: `cost6_generic`, `cost_setext6`, `cost_locality6`;
  - `C6/GenericSet6.lean`: `eval6_generic_set`, `locality6`, `set_extensionality6`;
  - `C6/Vec6.lean`: `value_checks`;
  - `C6/L6.lean`: `evalQ6`, with `noBot` imported from C43;
  - `C6/NotInScope/`: `serIser_prefix`, `extAgg_setEq`.

  Every name marked (proposed) is absent, as it should be (`Epoch6`, `live6`, `binding6`, `serial_D2c_eq6`, `converge6`, `prefixAtomic6`, `redoGroup6_correct`, `kmap_grade_nc6`, …). The commit attribution is V19-E7.
- **`foundations/frozen/`.** It is unchanged. `git log -- foundations/frozen` shows only the two FREEZE commits and Stage 0, and `git status` and `git diff HEAD` are clean for that path.

---

## 6. Verdict

**FS-16 in C-6.3 is not yet fit for M6-6, but it is close.**

The central R17-C1 repair is sound: epochs, lineage, liveness, and binding with liveness. So are the namespace stickiness, cross-epoch convergence, per-block integrity and the (TC)(i) charge.

Two core findings remain. Each is a short addition to the environment model, and the M6-6 trace model must encode both:
- **V19-C1:** a backend program takes the content of blocks it wrote since their last covering `ok` from process memory, and `prog^d` receives the logical image;
- **V19-C2:** exclusive access to the backend's files and directories (FA-4w), so that every `err` is the implementation's.

These should go in with three one-sentence repairs that M6-6 also reads:
- **V19-N1:** FA-1′(b) excepts every failed write;
- **V19-N2:** a `sync` with `ok` precedes every `M.prog` commit when delayed writes are pending;
- **V19-N3:** D8′ exempts only unallocated named Idents.

V19-N4 (FA-2T torn detection) is needed before freeze, not before M6-6, because the FA-2T instance is carried and not required. N5, N6 and the editorial items are text edits.

A further full round is not needed. If the five sentences above are added, checking just those sentences is enough before M6-6 starts.
