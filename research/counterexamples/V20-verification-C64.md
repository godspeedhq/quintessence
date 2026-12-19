# V20: verification of C-6.4's V19 repairs (freeze item C6-V19)

**Date:** 2026-12-19. **Kind:** a narrow verification check, not a full round. **Object:** `foundations/candidates/C-6.4.md` (draft 4 of C-6, committed at `c85f302`), read with C-6.3 and the C-6.2 sections it incorporates. The check covers only the sentences draft 4 added in answer to V19:
- SC-RM and the logical image (V19-C1);
- FA-EX and implementation-owned `err` events (V19-C2);
- FA-1′(b) and the corrected Δ-P1 carry-over paragraph (V19-N1);
- Fix 93 (`sync` before `M.prog` while delayed writes pend) and the disjoint maintenance files (V19-N2);
- D8′'s Fix 94 exemption, the rewritten Δ-P3(iv), and U-24 (V19-N3);
- lighter checks: TornDetect and RocksDB row G (N4), the `wlive_R` resolution (N5), L-126 and SC-8's remount details (N6), Fix 98 and Fix 99, E1 to E10, the cited Lean names, and `foundations/frozen/`.

It is required before the persistence model phase (M6-6).

**Inputs read:**
- **In full:** C-6.4; V19.
- **In part:**
  - C-6.3: Δ-P1 to Δ-P4 (lines 205–384) and the Fix and limitation tables;
  - C-6.2: §4 (lines 611–640);
  - frozen C-4.12: FS-12.12 (lines 1369–1385), FS-16.3 D1 to D7 (lines 1565–1572), the serial-implementation bullets (lines 1596–1611), FA-2 (line 1617);
  - frozen C-5.6: every `wlive` line;
  - `validation/real-structures/*/RESULT.md`: every mention of fork, BGSAVE, rewrite, checkpoint, backup, second process, `-shm`.
- **Lean, read only:**
  - `Review/V19/StaleRead.lean` (in full);
  - `Validation/V3/C11/Model.lean` (lines 40–224: `openF`, `wb`, `report`, `fsync`, `evict`, `naive_retry_loses`, `p2_reopen_sees`, `p2_consumed_misses`, `pstep`);
  - `Persistence/Contract.lean` (`Mechanism`, `Complete`, `Correct`); `Persistence/Device.lean` (named failure models);
  - `C6/NcRun6.lean` (lines 1–112), `C6/Coop6.lean` (lines 236–252), `C5/Coop5.lean` (lines 185–214);
  - `grep` for every C5 and C6 name C-6.4 cites;
  - `git show --name-only` for `db29501`, `a0667b8`, `fa0e4a2`.

**Isolation and constraints:**
- `quintessence-sealed` was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened.
- No existing file was edited. Two files were created: this one, and `formal/lean/Quintessence/Review/V20/ReadModel.lean`.
- That Lean file was checked once by `scripts/leancheck.ps1` under the lock `formal/lean/.leanlock`, which I created and removed. Result: `errors=0`, peak 230 MB, 3 s. (The script changes directory, so my relative lock removal failed; I removed the lock I had created by its absolute path immediately after.) It contains no `sorry`, `admit`, `axiom` or `native_decide`.
- No `lake build` was run. Nothing was committed or pushed.

**Tags** and **classes:** as in V19.
- [CEx-hand], [CEx-Lean] (checked by `decide` in `Review/V20/ReadModel.lean`), [Text], [Src], [IA], [Known, UNVERIFIED (confidence)].
- **Core:** a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Blocks M6-6? |
|---|---|---|---|
| **V20-C1** | **SC-RM omits the observer read path.** SC-RM binds "every backend program (`M.prog`, `M.prog^d`, recovery and maintenance)". An observer evaluated between delayed commits may still read the visible image. A commit writes a record, `tail` and a count block; the count's writeback fails and the page is evicted; the record and `tail` land. The observer answers count 2 with 3 records, the result of no committed state, before any `err` is reported [CEx-Lean]. Δ-P4's "no program computes on divergent content before SC-8 runs" does not cover responses | **Core** (one phrase) | **Yes** |
| V20-N1 | **FA-EX's "every failure is reported to the implementation" rests on FA-1′(e)'s second sentence, which real Linux breaks after a `crash(proc)`.** With no handle open, the inode (and its `errseq`) can be evicted; the recovering process's new handle then reports `ok`. No `err` event exists, the recovery has kind proc, and a proc-binding `r` whose frame was lost forces a fault: V19-C2 reading (i) by another route. Not in L-124 | Non-core (assumption) | No (declare in L-124; M6-6 encodes (e) as an assumption) |
| V20-N2 | **FA-EX and FA-4w ("one process at a time") exclude Redis's forked BGSAVE and AOF-rewrite children**, which write, `fsync` and (for BGSAVE) rename in the backend's directory while the parent runs. C-6.2 §4's RZ row ("fsync policies stated at FS-16 level") silently becomes "for a single-process Redis". L-130 names only backup tools | Non-core (assumption, outcome claim) | No |
| V20-N3 | **The corrected carry-over says the post-SC-9(ii) image is "an outcome of the declared crash model".** That holds for FA-2 (CrashSubset) and FA-2T, not for an ordered model such as FM-O (`fmOrdered`, or RZ's AOF prefix model): a failed writeback can drop a middle write while later ones land | Non-core (outcome claim) | No |
| V20-N4 | **The disjoint-file maintenance permission has no backend contract.** C-4.12 required maintenance to be part of `M.prog` or `M.repair`. Draft 4 lets maintenance write and flush any file disjoint from the commits' files, outside SC-1m and outside `Correct`. That is sound for D8′'s reservation record, which recovery does not read for the state. It is not sound in general: a maintenance write that `M.recover` reads (an in-place snapshot or checkpoint file) can tear and is covered by nothing | Non-core (contract) | **Yes** (one sentence; `TraceC6` must encode which maintenance is allowed) |
| V20-N5 | **The Δ-P3(iv) claim "the `Alloc`-form loss is not externally observable" is false, and U-24 is already answered.** A query with constant `z` and a non-Ident output (`{v : Fact(z, v)}`) reveals that `z` is allocated without containing it. D8′ then does not require a reservation, a power rollback loses the mint, and a later commit re-mints `z` for another entity. The next paragraph concedes the case, so the claim contradicts its own text | Non-core | No (one sentence) |
| V20-N6 | **FA-NS(a)'s new "iff … in `dir`" contradicts FA-NS(e).** After a namespace I/O failure in `d1`, (e) makes `dsync(d2)` report `err`, while (a) (and FA-1′(a)'s only-if) says it reports `err` only if a namespace action in `d2` failed. An encoding of both clauses has no execution with a namespace failure in one directory and a later `dsync` of another | Non-core (assumption) | No (but M6-6 must not encode both literally) |
| V20-N7 | **F-86 "expected EXACT" is false of the source.** `ncStep6` contributes `some s` (the event's own `(o, ā)`) for an honest event, not `K.rz σ κ`; `rz` is used only for attempted commits, and `NcT6` has no τ-clause hypothesis. The row is EXACT only under A2's τ-clause, which the model neither assumes nor checks | Non-core (evidence apparatus) | No |
| V20-E1 | "The last `ok` flush covering that block" (SC-RM) is undefined after FA-1′(b)'s new exception. If "covering" means "made it durable", a failed write is never covered and SC-RM sends an in-process SC-8 recovery to process memory for a lost value, against SC-9(iv). The intended reading is "an `ok` flush of the block's file issued after the write" | Editorial | No |
| V20-E2 | SC-RM's second bullet: blocks "covered by an `ok`" are not thereby visibly equal to their durable content (FA-1′(b) excepts failed writes). True only within an epoch (a failure would have been reported), or after SC-DR | Editorial | No |
| V20-E3 | TornDetect says "every torn landing" is rejected, but `fmTorn` lets a pending address land with **any** value, including its old value or a pending value. "Torn landing" must mean a value other than the durable one and every pending one for that address | Editorial | No |
| V20-E4 | RocksDB row G: "fault after ordinary torn crashes, which D7's decision rule does not allow". D7 allows a fault on detected corruption; faulting is availability loss, not a safety violation. The verdict for the **default** backend stands, because the default does not fault | Editorial | No |
| V20-E5 | Fix 98's three-case list covers honest **invocations**. FS-12.12's third bullet (`(q, ā)` for each honest observer call) is not restated; one line saying it is unchanged avoids the reading "otherwise nothing" for observer calls | Editorial | No |
| V20-E6 | Fix 99 [Src]: "the C-5 and C-6 grade checks pair records by `zip`". `ncRecords6` uses `rs.getD x.2.2 ⟨0, 0, 0, 0⟩`, so a short execution gives **zero** reference charges, not truncation. Not vacuous, but still unfaithful to Fix 99 (a short R should fail, not be graded against zeros) | Editorial | No |
| V20-E7 | FA-1′ [IA]: "any write that fails while one of the implementation's handles is open is reported to that handle". It should say "a handle open **on that file**" (FA-1′(e) is per file) | Editorial | No |
| V20-E8 | SC-DR's written extent is "the blocks below each file's size". After a failed writeback of the inode, visible and durable sizes can differ; say "below the larger of the two". L-126 and SC-8's "close every handle" should include memory mappings (SQLite's `-shm`) and working directories, which also block an unmount | Editorial | No |

**Counts:**
- core **1** (V20-C1);
- non-core **7** (V20-N1 to N7);
- editorial **8** (V20-E1 to E8).

The five V19 sentences do what they were meant to do. SC-RM removes V19-C1's trace (§3.1, [CEx-Lean]). FA-EX makes V19-C2's trace go to a power-kind recovery. FA-1′(b) is consistent with `naive_retry_loses` and `p2_consumed_misses`. Fix 93 covers meta-commits. Fix 94 blocks V19-N3's ABA for contained Idents. The one core finding is a gap in SC-RM's scope, not in its mechanism.

---

## 2. Findings in detail

### V20-C1. Observers read the visible image [CEx-Lean; Text]

**Text.**
- SC-RM: "Every backend program (`M.prog`, `M.prog^d`, recovery and maintenance) takes the content of each block it, or an earlier program of the same epoch, wrote since the last `ok` flush covering that block **from process memory**."
- Δ-P4, "Why the within-epoch argument now holds": "By SC-RM, **programs** never read their own unflushed blocks from the visible image … So no program computes on divergent content before SC-8 runs."
- Observer evaluation is not a backend program. In C-4.12 the serial model evaluates observers on the state the implementation "holds" (lines 1596–1605); how that state is read from the device is left to the implementation. Under FA-1 that was harmless, because visible content equalled logical content. Under FA-1′ it is not.

**Trace** (`Review/V20/ReadModel.lean`, V3-C11's `FS`, `vis`, `write`, `wb`, `report`).

The backend is V19's redo log with one more block: block 5 holds the number of records.
1. The durable image denotes `[1, 2]` (tail 3, count 2), clean. Class `(durable, delayed(δ))`.
2. Commit 3 (`prog^d`, SC-RM-compliant: it takes `tail` from memory) writes block 3 := 103, block 0 := 4 and block 5 := 3. `ok(κ₃)` is released once the writes are issued (proc-durable).
3. Block 3 and block 0 write back successfully. Block 5's writeback fails and the page is evicted.
4. A client calls an observer "(count, records)". The implementation evaluates it by reading blocks 5 and 0 from the visible image: **(2, 3)** (`obs_mixed`). Both committed states have count = records: (2, 2) and (3, 3) (`committed_consistent`).
5. The failure is reported only at the next flush (`obs_err_later`). SC-8 has not fired, so nothing forbids releasing the answer.

The answer is the core result of no state, so it violates the requirement that every response is an exact core result on a state it reveals (C-4.12 D4 "every state it reveals", D7 "each with its exact core result"). Every SC holds: SC-RM (observers are not listed), SC-8, SC-DR (no recovery yet), SC-1m.

**Scope.** Only delayed classes. For durable classes every commit ends with an `ok`, and a later background writeback has no dirty page to fail. Durable-class observers read only between commits, so they see visible = durable.

**Plausibility.** SQLite's readers in WAL mode find frames through the wal-index and read WAL frames through the OS. They do not verify frame checksums on ordinary reads, only at recovery [Known, UNVERIFIED (low)].

**Fix (one phrase).** In SC-RM, "every backend program **and every observer evaluation**". Equivalently, the implementation evaluates every observer on the logical image. `TraceC6` must encode observer reads on the logical image.

### V20-N1. FA-EX's reporting claim against inode eviction [Known, UNVERIFIED (medium); Text]

**Text.** FA-EX: "every reported writeback or namespace failure is reported to the implementation: to a handle open at the failure (FA-1′(e), first sentence), or, if every such handle died unreported, to the next flush through any later handle of the implementation (FA-1′(e), second sentence)." Δ-P3(ii)(2): "implementation-owned errors (FA-EX), so every loss of a pending write raises the recovery to power kind."

**Systems fact.** On Linux the writeback error sequence (`errseq_t`) lives in the inode's address space. When no file is open and the inode has no dirty pages, the inode can be reclaimed under memory pressure. A later `open` gets a fresh inode whose error sequence is 0, so the error is lost. This was raised in the 2018 fsync discussion. V3-C11's P2 model has no inode eviction, so it does not show this.

**Trace** (SQLite WAL NORMAL, `(durable, delayed(δ))`, one implementation process):
1. `t = 0`: frame 3 is issued and `r = ok(κ₃)` is released. `(0, 3)` is proc-durable by D3′, `γ_proc(r) = 0`, so `r` is proc-binding at once.
2. The writeback of frame 3 fails, and the page is marked clean. No flush follows yet.
3. `t = 1`: `crash(proc)`. Every handle closes, unreported.
4. Under memory pressure the WAL's inode is reclaimed, with its clean page and its error sequence.
5. Recovery `R`: SC-9(ii)'s flush through a new handle reports `ok`. No `err` was reported to any implementation process, so there is no `err` event and `R` has kind proc.
6. `(0, 3)` is live and `r` is proc-binding, so D2′ demands `(0, 3) ⊑ s′`. Frame 3 is missing from the durable image. Only a fault complies. A recovering process cannot tell this case from a lossless one, so to be safe it must fault whenever the tail is short: V19-C2 reading (i).

**Classification.** The guarantee is conditional on FA-1′(e), which is an assumption, so nothing is false as written. But C-6.3 and C-6.4 present (e) as "V3-C11's P2 model" (L-124), and the real kernel departs from that model exactly in the case FA-EX's second clause relies on.

**Fix.** Add to L-124: "(e)'s second sentence fails on Linux if the inode is reclaimed while no handle is open. A deployment either keeps a handle open across process crashes (a supervisor that is one of the implementation's processes; see V20-N2), or does not claim proc-durability for writes that no `ok` has covered." M6-6 should encode (e) as an assumption parameter, not as a fact.

### V20-N2. FA-EX and Redis's forked children [Known, UNVERIFIED (medium); Text: C-6.2 §4]

**Text.**
- FA-4w (amended): "One fail-stop process **at a time**; FA-EX holds."
- FA-EX: "No process other than the implementation's processes (the current one and every earlier, dead one) opens, writes, flushes or syncs the backend's files or directories."
- C-6.2 §4.1, RZ row: "fsync policies | P1, P3 | FS-16 level only". The RZ result models each BGSAVE and rewrite step as an environment invocation in one process (`RESULT.md` §1 item 2).

**Systems fact.** Redis runs BGSAVE and BGREWRITEAOF in a `fork`ed child. For BGSAVE, the child writes `temp-<pid>.rdb`, `fsync`s it and renames it over `dump.rdb`; Redis 7 also syncs the directory. For a rewrite, the child writes and `fsync`s the temporary file, and the parent renames it. The child runs while the parent keeps serving and appending to the AOF.

**Trace.** During a BGSAVE there are two live processes, and the child flushes and renames in the backend's directory. The child is neither "the current one" nor "an earlier, dead one", so FA-EX fails. If the child's directory `fsync` reports an I/O error, it is not an implementation `err` event by FA-EX's definition, and FA-NS(e) then makes the parent's next `dsync` fail with an error whose origin the text does not attribute.

**Effect.** The real-structure results are not contradicted: their checks are S-level and do not use FA-1′ or FA-EX. But FS-16 for Redis now covers only an idealised single-process Redis, and neither §4 nor L-130 says so. SQ is unaffected for the single-connection deployment it models; multi-process SQLite is outside FA-EX. RK is unaffected: one process, enforced by RocksDB's `LOCK` file [Known, UNVERIFIED (medium)].

**Fix.** Either extend FA-EX's "implementation's processes" to processes the implementation spawns, with their `err` events counting as the implementation's and "one at a time" relaxed to "one primary at a time", or add to L-130: "fork-based snapshotting (Redis BGSAVE and rewrite) is outside FA-EX; RZ's FS-16 statement is for a single-process idealisation."

### V20-N3. The carry-over and ordered crash models [Src: `Persistence/Device.lean` `fmOrdered`; Text]

**Text (Δ-P1, corrected).** "After (ii)'s `ok`, every pending write whose writeback did not fail has landed (FA-1′(b)). Every write whose writeback failed is in a crash-model fate (FA-1′(c)). So the durable image is an outcome of **the declared crash model** over the durable image and the pending list." C-6.3's version said "an FA-2 (resp. FA-2T) outcome".

**Trace.** A deployment declares FM-O (`fmOrdered`: a crash keeps a prefix of the pending writes). RZ's AOF model is of this kind: "each AOF file's pending appends land as any prefix". The pending list is `[w₁ (block 1), w₂ (block 2)]`. `w₁`'s writeback fails, and `w₂`'s succeeds. The next flush reports `err` (SC-8), and SC-9 runs. The durable image is `applyW(d, [w₂])`, which is not `applyW(d, take k [w₁, w₂])` for any `k` (when `w₁` changes block 1). The carry-over's conclusion is false, and a backend proved only under FM-O is not shown correct under FA-1′.

**Fix.** Restore "an FA-2 (CrashSubset) or FA-2T outcome", and add: "a backend proved only under an ordered crash model does not carry over under FA-1′: a failed writeback can drop a middle write." FA-1′(c) ("failed writes are in crash-model fates") is meaningful only for per-write crash models; say so.

### V20-N4. Maintenance in disjoint files has no contract [Text: C-4.12 lines 1601, 1607; `Persistence/Contract.lean`]

**Text.**
- C-4.12, fifth serial bullet: maintenance "must be part of `M.prog` or `M.repair` of a backend proved admissible". The bullet is necessary (`background_loses_ack`).
- C-6.4 Δ-P3(v): "Maintenance writes outside SC-10's `sync`, such as D8′'s reservation raises, go to files **disjoint** from the commits' files, are flushed by their own maintenance flush, and do not count in SC-1m's pending list. [IA] Their crash outcomes are independent of the commits'." Serial bullet: "maintenance flushes of disjoint files **between** commits keep an implementation serial."

The permission is general ("such as"). The [IA] argues only for D8′'s raises.

**Trace.** A backend's recovery reads a snapshot file `S` (disjoint from the log `L`) and then replays log records newer than `S`'s sequence number. Maintenance rewrites `S` in place (two blocks) between commits, then flushes it. A power crash after block 1 lands and before block 2 does leaves `S` mixed. Recovery starts from a fact set that is no `σ_j`, so D1 fails. The implementation is serial by the amended bullet. No SC covers the maintenance writes: they are outside SC-1m's pending list and outside `Correct` (which quantifies over `M.prog` and `M.repair`). Device-level independence holds, but it is not the property needed: what matters is that `M.recover`'s result is unaffected.

The D8′ case is sound because the reservation record lies outside every state: `M.recover` does not read it to rebuild the state, only the allocator does.

**Fix (one sentence).** "Maintenance writes outside `M.prog`, `M.prog^d` and `M.repair` are allowed only to implementation data that `M.recover` does not read, such as D8′'s reservation record. Any other maintenance is `M.prog` of an empty commit (C-4.12 E5's route), subject to Fix 93." `TraceC6` needs this distinction.

### V20-N5. Δ-P3(iv) and U-24 [Text; Src: `C45/Responses.lean` `observer_const_not_alloc`]

**Text.**
- D8′ (Fix 94): "`r` may **contain** an Ident `z ∉ Alloc(σ_d)` only if `z` is durably reserved, unless `r`'s request itself named `z` and `z ∉ Alloc(σ)`."
- Δ-P3(iv): "[IA] The loss of the `Alloc` form of no-ABA for delayed classes is not externally observable. A client learns that `z` is allocated only through a response showing it allocated. Such a response contains `z` **or reveals `z ∈ Alloc(σ)`**, and **in either case** D8′ … requires `z` to be reserved."
- The next paragraph: "If a response could reveal that `z` is allocated without containing `z` …, D8′ would not reach it … [Unres, U-24]."

D8′ constrains only responses that contain `z`, so "in either case" is false, and the paragraph that follows says so.

**Trace (U-24 answered: yes).**
1. Delayed commit κ₁ mints `z` with `Fact(z, 5)`. `z ∉ Alloc(σ_d)`.
2. A client guesses `z` and asks `{v : Fact(z, v)}`, a query with constant `z` whose output contains no Ident (query constants exist: `observer_const_not_alloc`). The answer `{5}` reveals that `z` is allocated, and `r` does not contain `z`. D8′ imposes nothing, so no reservation is needed.
3. A `crash(power)` inside κ₁'s grace discards κ₁. That is legitimate, because `r` was not binding.
4. A later commit's allocator chooses `z` (nothing reserved it) and sets `Fact(z, 7)`.
5. The same query now answers `{7}`. The client has seen one Ident denote two entities: the re-mint that Δ-P3(iv) says is unobservable, and exactly the pattern D8′ forbids for a contained `z`.

**Fix (one sentence).** D8′'s non-exempt case should read "`r` may contain, **or answer a request that names**, an Ident `z ∈ Alloc(σ) \ Alloc(σ_d)` only if `z` is durably reserved". As V19-N3 noted, this needs no write on the read path under reserve-ahead. Then retire U-24, and narrow L-118 accordingly.

### V20-N6. FA-NS(a) "iff" against FA-NS(e) [Text]

**Text.**
- FA-NS(a) (V19-E5 fix): "a `dsync(dir)` reports `err` **iff** an I/O failure affected a namespace action **in `dir`** (FA-1′(a))."
- FA-NS(e): "after a `dsync` or a namespace action on a file system reports an I/O failure, **every later `dsync` and namespace action on that file system** reports `err` until a remount."

**Trace.** `rename(d1/a, d1/b)` hits an I/O failure, and `dsync(d1)` reports `err`. Then `dsync(d2)` runs, with no namespace action in `d2` having failed. By (e) it reports `err`; by (a) it reports `ok`. FA-1′(a)'s only-if direction ("an `err` only for a failed writeback or namespace action") already conflicted with (e) in C-6.3. Draft 4's "iff" makes the conflict explicit. Encoded literally, the two clauses admit no execution in which a namespace failure is followed by a `dsync` of another directory, and that is exactly the SC-8 remount path.

**Fix.** "(a) … a `dsync(dir)` reports `err` if an I/O failure affected a namespace action in `dir`, and only if one affected a namespace action on `dir`'s file system since its last remount (FA-NS(e))." Amend FA-1′(a)'s only-if in the same way.

### V20-N7. F-86 and `ncStep6` [Src: `C6/NcRun6.lean` lines 65–76]

**Text.** §1.0F6, F-86: "Model: `ncStep6` already contributes `rz` for admitted honest commits [Src: `NcRun6` header], so this is expected EXACT."

**Source.**

```lean
  | .honest s =>
    let r := coopStep6 H K.toCoopT6 σ s
    (r.1, if r.2 then some s else none)
```

An honest event contributes its own S-step `s` = `(o, ā)`. `K.rz` is applied only to `.commit` events, the non-honest attempted commits. The header says the same: "an honest event contributes its own S-step … (for a template satisfying A2's τ-clause, `rz(σ, τ(o)(ā)) = (o, ā)`)". `NcT6` does not carry the τ-clause as a field or hypothesis.

So under Fix 98, the text charges an honest admitted event against `rz(σ, κ)` (or nothing, if `rz` stutters), while the model charges it against `(o, ā)`. The two agree exactly under A2's τ-clause, which C-6.4's [IA] correctly says every accommodation satisfies. F-86 is therefore **EXACT under a hypothesis** that the model must state, for example a field `rz_tau : ∀ σ s, honest s → K.rz σ (inv-of s) = some s`, or a per-template lemma such as `KM.rz_tau5`. It is not "already" EXACT.

---

## 3. Attacks that did not break

### 3.1 SC-RM and the logical image (V19-C1)

- **V19's trace, re-run [CEx-Lean].** With commit 4 taking `tail = 4` from memory, V19's eviction schedule gives `[1, 2, 3, 4]` (`rm_v19_schedule`). Over every outcome of the two `tail` writebacks (`ok`, failed and kept, failed and evicted), with the records landing, recovery yields `[1, 2]`, `[1, 2, 3]` or `[1, 2, 3, 4]` (`rm_all_prefix`, 16 cases). **`[1, 2, 4]` is impossible.** C-6.4's hand argument is right.
- **Bounded memory over long delayed runs.** SC-RM retains only blocks written since their last covering `ok`. The serial bullet allows `sync` events between commits at any time, so an implementation bounds its memory by syncing when a budget fills. For `delayed(∞)` this costs extra syncs but breaks no clause, because a `sync` only makes more durable. A `sync` that reports `err` triggers SC-8, as it should. ✓ [IA]
- **Across recoveries.** A recovery reads blocks only after SC-9(ii)'s store-wide flush. If that flush reports `ok`, every block is covered and SC-RM is vacuous for the recovery's reads. If it reports `err`, SC-8 restarts and nothing is read. So the dead process's unflushed blocks, which no living memory holds, are never demanded. That holds under reading (A) of "covering" (V20-E1). SC-DR design (b)'s rewrites are written and then flushed by the recovery itself, and it can flush in batches, so its memory is bounded too. ✓
- **SC-DR and eviction.** SC-RM is independent of the page cache, so eviction cannot affect a program's reads of its own blocks. SC-DR still handles cross-epoch divergence, including failed writes "covered" by SC-9(ii)'s `ok` after the dead process consumed the error (V20-E2). ✓
- **SC-9 after `crash(proc)` with a consumed error.** The dead process's flush reported `err` and the process died before SC-8. That is an `err` event of the implementation (FA-EX), so the kind is power. The recovering process does not know the kind and does not need to: SC-9 is kind-blind, and D2′ is checked against the actual kind. ✓

### 3.2 FA-EX (V19-C2)

- **V19's foreign-`fsync` trace, re-run.** Under FA-EX there is no foreign `fsync`. The dead handle's `seen` is below `errseq` and `rep < errseq`, so the recovering process's `openF` gives `seen = errseq − 1`. SC-9(ii) reports `err`. The failure events are `crash(proc)` at `t = 1` and the `err` during `R`, so `R` has kind power with `t_c = 1`. `r` is not power-binding while `t_r + δ > 1`. ✓ If instead `t_r + δ ≤ 1`, SC-10 required a `sync` issued by `t_r + δ − λ`, which the live handle would have answered with `err` before `t_r + δ`. So the `err` event precedes the binding time, as in V19 §3.2. ✓
- **"Reported to any of the implementation's processes, current or dead" is well defined.** It is a predicate on the execution's events: a report happens at a time, to a handle, owned by a process. It is not observable by the recovering process, and nothing requires it to be. The only gap is whether every failure is eventually reported: V20-N1.
- **Real-structure durability claims.** No RESULT relies on a foreign process flushing. RK's `LOCK` file enforces exclusivity. SQ's single connection meets FA-EX, and its `-shm` issue is L-129. RZ's forked children are V20-N2.

### 3.3 FA-1′(b) and the carry-over (V19-N1)

- **`naive_retry_loses`** (write; `fsync` → EIO; `fsync` → Ok; disk OLD): the failed write is excepted by (b). ✓
- **`p2_consumed_misses`**: `fd2`'s `ok` excepts the failed write by (b). `fd1` (open at the failure) is owed a report by (e)'s first sentence; `fd3` has reported, so (e)'s second sentence owes `fd2` nothing. ✓ `p2_reopen_sees` ✓.
- **Non-vacuity of (b).** For an implementation handle `h` open on `f` throughout, (e) reports every failure since `h` opened at `h`'s next flush, so an `ok` through `h` excepts only failures that predate `h` or were already reported to it (and those triggered SC-8). (b) still gives durability in the normal case. ✓
- **The carry-over paragraph.** It is correct for FA-2 and FA-2T. The "declared crash model" generalisation is V20-N3.

### 3.4 Fix 93 and maintenance (V19-N2)

- **V19-N2's trace.** Delayed commits `i+1..k` are pending, and a meta-commit runs `M.prog`. Fix 93 requires a `sync` with `ok` first, so `M.prog` starts from the clean image SC-1m(b) yields (`M.clean`, recovering `σ_k`). ✓
- **The reverse direction** (`prog^d` after `M.prog`): `Correct.complete` gives `dev.pend = []` after `M.prog` (`Persistence/Contract.lean` line 63), so the following delayed run starts clean, as SC-1m assumes. ✓
- **D8′ reservation raises.** They are flushed before release, and recovery does not read them for the state. The [IA] is right for this case. ✓ The general permission is V20-N4.
- **Fix 100.** `δ ≥ λ +` the longest commit's duration is needed when an acknowledgement is released mid-program (`ackAt <` program length). ✓

### 3.5 Fix 94 (V19-N3)

- **V19's ABA trace, re-run.** The request names `z`, and the answer shows `z` allocated, so `z ∈ Alloc(σ)`. The response is not exempt, `z` must be reserved before release, and after the rollback the allocator never chooses `z`. ✓ The remaining case is a `z` that is named and revealed but not contained (V20-N5).
- With every class durable, D8′ stays vacuous: a non-exempt `z` lies in `Alloc` of a revealed, power-durable state. ✓

### 3.6 Lighter checks

- **TornDetect (N4).** With "torn landing" defined (V20-E3), TornDetect blocks V19-N4's trace: a valid encoding of κ′ is excluded as a torn value. FA-2T is then instance-capable, and C6-2T correctly stays conditional on an FA-2T claim. Row G: the verdict is right for the default backend, and the reason is mis-stated (V20-E4).
- **`wlive_R` resolution (N5).** It is labelled a resolution. It can only lower `wlive_R`, so it can only tighten C-5.6's `wbits_H ≤ c·g(n)·(wlive_R + 1)` and A6-w bounds (C-5.6 lines 942, 945). In the Lean models `wlive` is an opaque `StepCharge` field (`C5/Coop5.lean` lines 202–214, `C6/Coop6.lean` lines 251–252), so no machine-checked frozen result depends on the definition. V19's informal checks (RC-37, SQ, V3-C2, V3-C4) stand. **No frozen C-5.6 result changes.** The dispute over F1–F3 is a process question, and draft 4's labelling resolves the substance.
- **L-126 and SC-8 (N6).** The remount path is now coherent: `err` means an I/O failure; the implementation closes its handles or exits; the remount must not alter names; fsck changes count as undeclared corruption; and recovery restarts at SC-9(i). V20-E8 adds mappings and working directories.
- **Fix 98.** Correct under A2's τ-clause, and well defined without it. Model correspondence: V20-N7. Scope: V20-E5.
- **Fix 99.** Right, and necessary: `coopRecords5` and `Z6` zip and truncate, and `gradeCoop6` checks only the host length (`(induced6 …).length == ρ.length`, `C6/Coop6.lean` line 245). `ncRecords6` defaults instead (V20-E6).
- **E1 to E10.** E1, E2, E4, E6, E7, E8, E9 and E10 are fixed as stated. E3 is fixed, with a residue (V20-E8). E5's fix introduced V20-N6. E7 was checked by `git show --name-only`: `db29501` (Cost6, EvalIx6, L6, Up6, Values6, Vec6, WF6, NotInScope), `a0667b8` (Anti6, Core6, Cost6Gen, GenericSet6, Mor), `fa0e4a2` (Coop6, Coop6KMap, NcRun6). ✓
- **Cited Lean names.** Each was found by `grep` for its declaration:
  - `C6/NcRun6.lean`: `NcT6`, `ncStep6`, `ncInduced6`, `gradeNc6`, `slowfail_grade_false_nc6`;
  - `C6/Coop6KMap.lean`: `kmap_grade_coop6`;
  - `C6/Coop6.lean`: `gradeCoop6`;
  - `C5/Coop5.lean`: `coopRecords5`;
  - `C5/KMapAcc5.lean`: `rz_tau5`;
  - `C6/Cost6.lean`: `costE6_up`, `cost6_up_L0E`, `tcost6_div`;
  - `C6/EvalIx6.lean`: `evalQIx6_eq_evalQ6`;
  - `C6/Core6.lean`: `invoke_up_C56`, `invoke_up_L0E6`, `metaCommitR_up_L0E6`, `reachableR_up_L0E6`, `mor56`;
  - `C6/Anti6.lean`: `costE6_anti`;
  - `C45/Responses.lean`: `observer_const_not_alloc`;
  - V19's four theorems in `Review/V19/StaleRead.lean`; V3-C11's `naive_retry_loses`, `p2_reopen_sees`, `p2_consumed_misses`.

  `kmap_grade_nc6` (open) and `progLogical6` (proposed) are absent, as stated.
- **`foundations/frozen/`.** It is unchanged. `git log -- foundations/frozen` shows only the two FREEZE commits and Stage 0, and `git status` and `git diff HEAD` are clean for that path.

---

## 4. V19 fix verification

| V19 | C-6.4 fix | Re-run | V20 verdict |
|---|---|---|---|
| C1 stale reads | SC-RM; logical image | `rm_v19_schedule`, `rm_all_prefix` [CEx-Lean] | **Fixed for programs.** Observers uncovered (V20-C1). "Covering" undefined (V20-E1) |
| C2 whose `err` | FA-EX | Trace §3.2 goes to power kind | **Fixed under FA-1′(e).** (e) fails under inode eviction (V20-N1). Forked helpers are excluded (V20-N2) |
| N1 FA-1′(b) | excepts every failed write | `naive_retry_loses`, `p2_consumed_misses` consistent | **Fixed.** The carry-over over-generalises to ordered models (V20-N3) |
| N2 mixed sequences | Fix 93; disjoint maintenance | meta-commit after delayed run covered | **Fixed for `M.prog`.** The maintenance permission is too wide (V20-N4) |
| N3 D8′ exemption | Fix 94 | V19's ABA blocked | **Fixed for contained Idents.** Named but not contained: V20-N5 (U-24 answered) |
| N4 FA-2T | TornDetect | V19-N4's trace excluded | **Fixed** (V20-E3, E4 wording) |
| N5 `wlive_R` | relabelled resolution | no frozen result changes | **Fixed** |
| N6 remount | Fix 97, L-126, SC-8 | coherent | **Fixed** (V20-E8) |
| E1–E10 | as listed | — | **Fixed**, except that E5's "iff" introduced V20-N6 |
| M6 1, M6 2 | Fix 98, 99 | source checked | **Fixed in text.** F-86 overclaims (V20-N7); V20-E5, E6 |

---

## 5. Verdict

**C-6.4's FS-16 is fit for M6-6 once one phrase is added (V20-C1), and provided M6-6 encodes four points as below.**

The five V19 sentences work. SC-RM provably removes V19-C1's trace for programs. FA-EX turns V19-C2's trace into a power-kind recovery. FA-1′(b) matches V3-C11's P2 model. Fix 93 covers meta-commits. Fix 94 restores R1's exemption for contained Idents. None of them introduces a defect in the epoch, liveness or binding mechanism.

Required before M6-6 starts (each is one sentence, and `TraceC6` reads it):
- **V20-C1:** SC-RM covers observer evaluation (observers compute on the logical image);
- **V20-N4:** maintenance outside `M.prog`, `M.prog^d` and `M.repair` is limited to implementation data that `M.recover` does not read;
- **V20-N6:** FA-NS(a) and FA-1′(a) are scoped to the file system, so that they agree with FA-NS(e).

M6-6 should also encode FA-1′(e) as an assumption parameter (V20-N1), and should use reading (A) of "covering `ok`" (V20-E1).

V20-N2, N3, N5 and N7 are limitation, outcome-claim or faithfulness-row edits that can go in alongside. The editorial items are text edits.

A further verification round is not needed for these: they are local, and each comes with its fix.
