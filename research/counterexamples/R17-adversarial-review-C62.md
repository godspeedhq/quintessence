# R17: adversarial review of candidate C-6 (draft 2, C-6.2)

Reviewer: R17 (adversarial; aim: break C-6.2; no stake in it). Object: `foundations/candidates/C-6.2.md` as committed at `67a925c`, draft 2 of C-6, a revision of frozen C-5.6 v1. This is the narrow round that freeze condition **C6-R** requires before phase M6-6. Scope, as briefed:
1. **Main task:** the FS-16 revisions Δ-P1 to Δ-P6:
   - crash kinds, failure events, SC-2p, SC-9 with DurableRead;
   - FA-NS with dependency closure;
   - commit classes, grace, the binding floor with failure windows, D2′, D3′, D4′, and D8′ with its recoverable reservation;
   - FA-8 and SC-10;
   - FA-1′ (a)–(e), SC-8, SC-DR;
   - FA-6′ with detectability, and SC-INT;
   - FA-2T.

   Also the claims that earlier backend proofs carry over, checked against V3-C11, and whether U-18 to U-20 are genuinely open.
2. Verification of every R16 disposition (§0.6 of C-6.2).
3. Brief checks: Δ-A1 and E₆, Δ-K8, Δ-K9, the forcing standard and its ledger, §4, the RC dispositions, and the freeze conditions.

Inputs:
- **Read in full:** `foundations/candidates/C-6.2.md`; `research/counterexamples/R16-adversarial-review-C6.md`; `validation/results/round3/V3-C11.md`.
- **Read in part:**
  - draft 1 `foundations/candidates/C-6.md` (Δ-K8 to Δ-P6, by section);
  - frozen C-4.12 FS-16.0 to FS-16.8 (`foundations/frozen/C-4.12-v1/C-4.12.md`, lines 1524–1656), which frozen C-5.6 carries;
  - frozen C-5.6 (§1.0F rows F-31, F-54, F-56, F-60, F-61; the R-INT row; `++` and `ser` rows);
  - `validation/real-structures/rocksdb/RESULT.md` (outcome, W2, "Why `Cur` must be eager", T-IO, rows 6–9, the D1/D2 table rows, §10 items 1–2);
  - `validation/real-structures/sqlite/RESULT.md` (`scanWit`, A6-w, §10 item 2);
  - `validation/real-structures/relational-tpcc/RESULT.md` (K5 mentions);
  - `research/findings/F-029-C6-requirements.md` (K0, K5, K7 rows; D2);
  - `research/findings/F-028-stage-e-failure-analysis-C56.md` (G1, G5);
  - `validation/results/regression-C5/R1-C4.md`, `R1-C6.md`, `R1-C8.md` and `SUMMARY-round1.md` (IFP causes).
- **Lean, read only:**
  - `Persistence/Device.lean` (`Act`, `Dev`, `FailureModel`, `Exec`, `CrashAfter`, `HonestFlush`, `CrashSubset`, `fmOrdered`, `fmTorn`);
  - `Persistence/Contract.lean` (`Mechanism`, `Atomic`, `AckDurable`, `Complete`, `Correct`, `lostFlush_no_durability`, `corrupt_no_atomicity`);
  - `C47/Block/Trace.lean` (`TraceE`, `serial_D2E`, `serial_D2_eq`);
  - `C5/Persist5.lean` (`persist_no_reABA5`, the cow and redo instances);
  - `C5/RECHECK.md` (RC rows; the RC-24 row);
  - `Validation/V3/C11/Model.lean` (`openF`, `wb`, `report`, `fsync`, `naive_retry_loses`, `p1_reopen_misses`, `p2_reopen_sees`, `p2_consumed_misses`, `pstep`'s `otherFsync`);
  - `Validation/PB2/Detect.lean` (header; `cow_lies_k1` to `cow_admissible_but_lies`).

Constraints observed:
- `quintessence-sealed` was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened.
- No Lean was written or run, and no lock was taken. The counterexamples below are hand traces.
- Only this file was created. No existing file was modified. Nothing was committed or pushed.
- The untracked `formal/lean/Quintessence/C6/` belongs to another agent and was not read.

Tags:
- **[CEx-hand]** is a hand-checked trace.
- **[Text]** is an argument from the candidate's text or a cited text.
- **[Src]** is a reading of Lean source.
- **[IA]** is my informal argument.
- **[Known, UNVERIFIED (confidence)]** is a systems fact cited from memory and not re-checked.

Classes, as in R10 to R16:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim. Overstatements are counted here.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Blocks M6-6? |
|---|---|---|---|
| **R17-C1** | **κ-durability and κ-binding are not preserved across a recovery of a greater kind.** A power-kind recovery (a `crash(power)` or an `err`) may resume below a proc-durable state, and the committed sequence then re-uses its indices. FS-16.1's index-based "κ-durable" and Fix 74's "κ-binding" filter only by the kind of the recovery being constrained, so a later proc recovery is still bound by the lost index. For the class `(durable, delayed(δ))` (SQLite WAL NORMAL, the flagship forcing case), the sequence power rollback, then `crash(proc)` makes D2′ demand `j ≥ 3` when the sequence holds only σ₀. It also makes D3′ retroactively false for every `ok` released before power-durability, unless enough new commits happened to re-create index 3. "Consistency of indices" [IA] fails for κ = proc. This is R16-C3 again, across kinds | **Core** | **Yes** |
| **R17-C2** | **SC-DR and DurableRead do not cover the namespace.** FA-NS(a) makes FA-1′ apply to `dsync` "as to `flush`", so after a `dsync` `err` the visible namespace can differ from the durable one. SC-DR covers only reads of blocks, and FA-1′(d)'s "direct I/O or an equivalent" has no realisation for directory metadata. After an SC-8 recovery, an open by name follows the visible namespace, which is the R16-C5 trace through names (RocksDB `CURRENT` rename) | **Core** | **Yes** |
| **R17-C3** | **SC-DR's obligation is lost at a later `crash(proc)`.** SC-DR says the blocks it covers are "the blocks with a pending write at the failure". A divergent block from an earlier `err` (visible `v₂`, durable `v₁`, page clean, as in V3-C11's `wb … false false`) has no pending write at a later `crash(proc)`. Recovery then falls in SC-9's Case 1, which asserts "visible content equals durable content". That is false, and the next buffered read of the block returns the discarded `v₂`. On the other reading (any block that "may differ"), SC-DR cannot be met by tracking in memory, and U-20 hides this defect rather than an open cost question | **Core** | **Yes** |
| R17-N1 | **FA-1′(b)+(e) is weaker than V3-C11's P2, so a foreign `fsync` defeats SC-8.** Under P2, a handle open before the error always sees it (per-fd `seen`). FA-1′ excludes from (b) every write whose failure was reported to **some** handle, and (e) promises a report only if no handle has seen it. A foreign process's `fsync` can therefore consume the error, after which the implementation's own long-lived handle gets `ok`. SC-8 never fires, and an acknowledged write is lost. "FA-1′(b) and (e) are V3-C11's P2 semantics" is false, and so is U-18's premise | Non-core (assumption) | No (one sentence) |
| R17-N2 | **FA-NS(a)'s durability is not dependency-closed.** `rename(d1/f, d2/g)`, then `unlink(d2/g)`, then `dsync(d2)` `ok`. The `unlink` changes only `d2`, so (a) makes it power-durable. The `rename` it depends on changes `d1` too, so it is not durable. (b)'s closure constrains only the non-durable subset `A`, so the durable namespace is ill-defined | Non-core | No |
| R17-N3 | **No storage contract covers pending writes from several commits, so C6-P(ii) and (v) can only prove a degenerate case.** `Correct`/`CorrectEq` and `TraceE` run each commit's whole `prog` from a clean image (`Exec fm ⟨d, []⟩`; `Complete` demands `pend = []`). A delayed program that keeps its flushes is durable at the end of its program, and seriality then bounds the delay by one program tail. A program without its flushes is not `Complete`. So the forcing cases (many commits per sync) are not serial implementations over any admissible backend, and no freeze condition exercises FA-NS | Non-core (evidence apparatus) | **Yes** (M6-6 must add a contract) |
| R17-N4 | **D8′ catches Idents that the request itself named.** An observer answer that echoes an unallocated query constant (C-4.12 R1's `observer_const_not_alloc`) "contains" `z ∉ Alloc(σ_d)`. D8′ then demands a durable reservation, even when every commit is durable. "D8′ is vacuous for durable commits" is false. The reservation is a write on a read path, which FS-16.4's fifth serial bullet forbids, so C-5.6-compliant serial implementations violate D8′ | Non-core | No |
| R17-N5 | **Fix 79 (detectability) undercuts two of Δ-P5's own verdicts.** Under FA-2T, "a synced WAL record garbled, later records intact" is also the image of an uncorrupted crash with that record unsynced and torn, so it is a valid image, and no CM containing it can be declared. "RK row G: admissible → must fault" therefore does not follow. Likewise every decodable corruption of `cow` is a valid image (cow has no redundancy), so `cow_admissible_but_lies` is excluded by detectability, not by SC-INT | Non-core (outcome claim) | No |
| R17-N6 | **`disableWAL` is cited as "stated" by commit classes, but it violates D1.** RK's FS-16 table, row D1: "`disableWAL` recovers a state that is no committed state" (`rowC`). No commit class relaxes D1, and the ledger itself says head-level delay "breaks D1". The Δ-P3 forcing cell and the §4.1 RK row overclaim | Non-core (outcome claim) | No |
| R17-N7 | **SC-INT's quantifier is wider than PerfectDetection's.** SC-INT covers "any CM corruption … after any failure events, any interrupted recoveries". An image corrupted and then further written, crashed or partly repaired lies neither in CM's range nor among the valid images, and PerfectDetection says nothing about it. So SC-INT does not follow from FA-6′ and an ideal check. A backend must check on every read, or CM must be closed under later execution | Non-core (assumption) | No (`IntegrityCorrect6` must choose) |
| R17-N8 | **Δ-K8's (TC)(i) sum over-counts without bound, and the stated bound is false.** Forward 10 steps and 10 probes; backward 1 000 steps and 1 000 probes; equal densities. The alternating plan performs about 20 probes, the better one-sided plan 10, and `probe_𝔅` charges 1 010. "By at most a factor of 2 …, and by more only when the densities differ" is false: it over-counts whenever the until-set sizes differ, which is exactly the case `min` exists for | Non-core (cost layer) | No |
| R17-N9 | **The forcing standard is applied at two thresholds.** Δ-A1 is admitted on an argued, unbuilt W2 flip ("[IA, argued, not built]"). A2 is rejected because its gains are "design-only" or "a hypothesis", and K1/K5 because their gains are not built. Δ-K9's "verdict" is an FS-12.5 ambiguity [Unres] about a construction (`scanWit`) on which SQ's grade does not rest (SQ §4, §10 item 2), and "ambiguous → met" is none of the standard's three verdict kinds. No dropped item was found to be genuinely forced | Non-core | No |
| R17-E1 | RC-24's evidence list omits `persist_safe_eq5`, `persist_no_reABA_eq5`, `persist_crash_event_eq5`, `setext5_L5E`, `meta_setext5` and `rollback_loses_ack5_instance` (all in RECHECK's RC-24 row). The `Alloc`-form loss applies to `persist_no_reABA_eq5` as well | Editorial | No |
| R17-E2 | SC-10 asks for "flushes (and `dsync`s)" for every κ. For κ = proc (e.g. `manual_wal_flush`), what makes a state proc-durable is **issuing** the buffered writes, not a flush. If `δ < λ`, the deadline `t_r + δ − λ` precedes the release, so a declaration should require `δ ≥ λ` | Editorial | No |
| R17-E3 | §4.1 TP: "conditional on FA-1 → unconditional (FA-1′ + SC-8)". It is still conditional: on FA-1′'s P2-style reporting (L-124), on DurableRead and on SC-DR's cost (L-125) | Editorial | No |
| R17-E4 | FA-1′(a) allows an `err` with no failed writeback, so "FA-1 is FA-1′ in which no writeback fails" also needs "an `err` is reported only for a failed writeback" | Editorial | No |
| R17-E5 | SC-2p's "has landed" is undefined. Δ-P1's Case 1 reads it as "is power-durable after SC-9(i)'s `ok`", which should be the definition | Editorial | No |
| R17-E6 | Fix 74 voids a response's binding for **any** failure event in its window, including a `crash(proc)` that loses nothing, after whose SC-9 flush every state is power-durable. This is sound but conservative, and L-118 does not say it | Editorial | No |
| R17-E7 | SC-9(i)'s "every file the backend uses" should say "found by listing every directory it uses". The dead process may have created files the recovering process has no record of | Editorial | No |

**Counts:**
- core **3** (R17-C1 to R17-C3; all in the FS-16 contract);
- non-core **9** (R17-N1 to R17-N9; N5, N6 and N9 concern outcome or forcing claims);
- editorial **7** (R17-E1 to R17-E7).

---

## 2. Findings in detail

### R17-C1. Cross-kind index aliasing in κ-durability and κ-binding [CEx-hand; Text]

**Text.**
- FS-16.1: "A state `σ_j` is **κ-durable at time t** iff every recovery whose first failure event occurs at or after `t` **and whose kind is ≤ κ** either resumes at some `σ_k` with `k ≥ j` or does not complete."
- Fix 74: "`r` is **κ-binding at time t** iff `t_r + γ_κ(r) ≤ t` and no failure event occurs in `(t_r, t_r + γ_κ(r)]`."
- D3′ requires σᵢ to be κ-durable at release for every κ with `c_i^κ = durable`. D2′: `j ≥ a*_κ(t_c)` for a recovery of kind κ.
- "Consistency of indices [IA]": every recovery between `t_r` and `t_c` "resumed at an index ≥ `k_r`", "by the definition of κ-durability and SC-10 (induction over recoveries)".

The induction step uses κ-durability, which constrains only recoveries of kind ≤ κ. A recovery of greater kind can resume below `k_r`. D1 then continues the sequence from there, re-using the indices above it (C-4.12 FS-16.8 already notes that indices above a durable index can change denotation across a crash). Neither definition looks at such recoveries.

**Trace (class `(durable, delayed(δ))`; SQLite WAL NORMAL is `(durable, delayed(∞))` and behaves the same).**
1. Commits κ₁ to κ₃ are admitted. At `t = 0`, `r = ok(κ₃)` is released once σ₃ is proc-durable (writes issued; D3′, SC-2p). Then `γ_proc(r) = 0`, so the proc window is empty and `r` is proc-binding at once, with `k_r = 3`. Also `γ_power(r) = δ`.
2. At `t = 0.5δ`, the periodic flush reports `err`, or a `crash(power)` strikes. The recovery has kind power. `a*_power = 0`, because the event lies in `r`'s power window, so resuming at σ₀ is allowed and correct (the WAL frames were lost). The committed sequence is now σ₀.
3. No further commit. At `t = 2δ`, a `crash(proc)` strikes, and the recovery has kind proc. `r` was released before `2δ`, its proc window `(0, 0]` contains no event, so it is proc-binding, and `a*_proc(2δ) ≥ 3`. **D2′ demands `j ≥ 3`, but the sequence has one state.** Only not resuming complies.

The same execution also falsifies **D3′ at `t = 0`**, after the fact. The recovery at `2δ` has kind proc and starts after `t = 0`, and it resumes at `k = 0 < 3`, so σ₃ was not proc-durable at release. Had the client issued three commits between `0.5δ` and `2δ`, index 3 would denote a new σ′₃, and both D2′ and D3′ would hold by aliasing. Whether an implementation complied at `t = 0` thus depends on how many commits clients issue after a later rollback. **So a deployment with class `(durable, delayed)` can meet D3′ in every execution only by making each commit power-durable before its `ok`, which defeats the class, or by never resuming after a power-kind rollback followed by a proc crash.** The same aliasing reaches SC-INT, FS-16.7(2) ("never lost by a recovery of kind ≤ κ once … κ-binding") and external no-resurrection for proc-binding responses.

C-6.2's [IA] "SC-10 … no failure event in the window ⇒ κ-durable by `t_r + γ`" inherits the defect for κ = proc.

**Fix (one option).**
- Name states by **(epoch, index)**. A completed recovery that resumes below the head starts a new epoch, as C-4.12 D7's epoch-qualified design already does.
- Define κ-durability as "every recovery of kind ≤ κ at or after `t` resumes at a state that is σ_j **of the same epoch lineage** or a committed successor of it".
- Define κ-binding at `t_c` so that every failure event `e` in `(t_r, t_c)` of kind `κ_e` lies after `t_r + γ_{κ ⊔ κ_e}(r)`, with each such window event-free. For two kinds: `r` is proc-binding only while every intervening power-kind event found `r` already power-binding.

Then re-derive "Consistency of indices" by induction over **all** recoveries.

### R17-C2. The namespace has no DurableRead and no SC-DR [CEx-hand; Text]

**Text.**
- FA-NS(a): "FA-1′ applies to `dsync` as to `flush`". By FA-1′(c), the visible content of a failed write "may differ from its durable content until it is rewritten".
- FA-1′(d): "the backend can read the durable image directly (direct I/O or an equivalent)".
- SC-DR: "every read of **a block** whose visible and durable content may differ returns the durable content".
- Δ-P4, "Why FA-2 backend proofs carry over": "By SC-DR, every later read returns content consistent with that image".

**Trace (RocksDB's MANIFEST rollover pattern, which RK cites as `rollover_safe`).**
1. The backend writes MANIFEST-2 and flushes it `ok`. It writes `CURRENT.tmp` and flushes it, issues `rename(CURRENT.tmp, CURRENT)`, and then `dsync(dir)` reports `err`.
2. SC-8 faults and recovers by SC-9: a store-wide flush, including `dsync(dir)`, returns `ok`. The rename's failure was reported, so FA-1′(b) does not cover it, and the durable namespace may lack it (FA-NS(b)). Suppose recovery reads the durable namespace by some "equivalent" of direct I/O: `CURRENT` names MANIFEST-1, and it resumes at σ_j. That is correct.
3. After recovery, the implementation opens files by name through the OS, for example to re-read `CURRENT` after a later rollover, or to open an SST listed in its manifest. The visible namespace still shows the renamed `CURRENT`, and in the SST variant a visible-only renamed file, whose content has no durable counterpart.

The implementation now acts on a namespace that a later `crash(power)` will revert. This is R16-C5's failure, through names instead of blocks: D1 fails, and the "carry over" argument is false as written.

Also, "direct I/O or an equivalent" exists for file data (`O_DIRECT`), but no POSIX interface reads the durable directory state [Known, UNVERIFIED (medium)]. On ext4, a metadata write error usually aborts the journal and remounts the file system read-only [Known, UNVERIFIED (medium)].

**Fix.** The simplest fix matches real file systems: an `err` on a `dsync` is **fatal**, so SC-8 does not resume until a remount, which re-reads the durable namespace. Alternatively, extend SC-DR to name resolution and state how a namespace DurableRead is realised.

### R17-C3. SC-DR is not carried across a later process crash [CEx-hand; Src: V3-C11 `wb`; Text]

**Text.** SC-DR: "After every recovery, every read of a block whose visible and durable content may differ returns the durable content. **Those are the blocks with a pending write at the failure** … This holds until the block has been rewritten and the rewrite covered by an `ok`." Δ-P1 Case 1 (no `err` since the previous completed recovery): "the durable image is `applyW(d, p)` … **and visible content equals durable content**."

**Trace (a two-slot CoW root, as in R16-C5).**
1. A commit writes root slot `b := v₂`. Its writeback fails, and the page is left cached and clean with `v₂`: V3-C11's `wb s p false false` ("on EIO the page is marked clean", `wb_eio_clean`). The flush reports `err`.
2. SC-8: a store-wide flush returns `ok`, and DurableRead gives `b = v₁`. The implementation resumes at σ₁. It meets SC-DR by remembering, in memory, that `b` diverges, and it reads `b` by DurableRead from then on. It does not rewrite `b` (CoW writes the other slot next). Recovery 1 completes.
3. `crash(proc)`. By FA-4p the page cache survives, so `b` is still visible `v₂` and durable `v₁`. The in-memory record is lost.
4. Recovery 2 runs SC-9. No `err` has been reported since recovery 1 completed, so this is Case 1. The flush returns `ok` (P2: the error was already reported), DurableRead gives `v₁`, and the implementation resumes correctly.
5. `b` had **no pending write at this failure**, so SC-DR, as characterised, does not cover it. The backend's next ordinary read of `b` (to choose the inactive slot) returns `v₂`, and it builds on the tree recovery 1 discarded. D1 fails, exactly as in R16-C5.

Case 1's "visible content equals durable content" is false here: the divergence predates the failure.

**The other reading.** If SC-DR's first sentence governs ("any block whose contents may differ"), the trace is excluded. But SC-DR then obliges a new process to know about divergence from **earlier** epochs, which the dead process held in memory. Only direct I/O throughout (design (a)), a scan of **every** block of **every** file, or a durable divergence log can meet it. Design (b) as written ("every file that had pending writes") is then insufficient. U-20 asks only about the pending set **at the failure**, so it misses that the divergence set accumulates over epochs.

**Fix.** Require that before any recovery after a power-kind event resumes, visible = durable for every block that had a pending write. That is design (b), with "every file" read as every file of the backend, or direct I/O. State that in-memory avoidance is not sufficient. Then Case 1's sentence becomes true, because no divergence survives a completed recovery.

### R17-N1. FA-1′ is weaker than P2 for handles already open [Src: V3-C11; Text]

V3-C11's P2 model (`Model.lean`):
- `openF` sets `seen[fd] := errseq` if `rep ≥ errseq`, else `errseq − 1`;
- `report` returns EIO iff `errseq > seen[fd]`;
- `pstep .otherFsync fd'` changes only `seen[fd']`.

So a handle open before the error **always** sees it, and only a **newly opened** handle can miss an error that someone else consumed (`p2_consumed_misses`). `proto_sound` tolerates foreign `fsync`s for exactly this reason.

FA-1′(b) instead excludes writes whose failure was reported "to **some** handle", and (e) promises a report only for failures "not reported to any handle".

**Trace.** The implementation holds one long-lived handle `h` on `f` and writes `W` for commit κ. `W`'s writeback fails. A foreign process (a backup tool, or a `sync` utility on a P2-like interface) flushes `f` through its own handle and receives the `err`. The implementation's `flush(f)` through `h` may then return `ok` under FA-1′, because (e) does not oblige an `err`, and (b) covers everything except `W`. SC-8 never fires, κ is acknowledged, and a `crash(power)` loses it. D3′ fails for an implementation that obeyed SC-8 and SC-9.

FA-4w's "one fail-stop process" does not say that no other process opens the backend's files, and V3-C11's assumption (d) excludes only foreign **writers**.

**Fix.** Either state exclusive access, or make (e) per handle, as P2 is: "a writeback failure is reported by the next flush through every handle open when it occurred, and, if no handle has reported it, through the next flush on any handle". U-18's premise ("FA-1′ = P2") should be corrected with it.

### R17-N2. Namespace durability is not closed under dependency [CEx-hand; Text]

The sequence is `Z = rename(d1/f, d2/g)` (where `d1/f` is durable), then `X = unlink(d2/g)`, then `dsync(d2)`, which returns `ok`.
- By (a), `X` changes only `d2`, so it is power-durable.
- `Z` changes `d1` and `d2`, so it needs `dsync(d1)` too, and it is not durable.
- By (b), `X` depends on `Z` (common path `d2/g`). But the closure applies only to the subset `A` of **non-durable** actions, and `X` is not in `A`.

So the "durable namespace" contains the effect of an `unlink` of a name whose creation is not durable. Either it is ill-defined, or `d1/f` silently reappears. (On ext4, `dsync(d2)` commits the whole journal, so `Z` is durable too [Known, UNVERIFIED (medium)].)

**Fix.** An action is power-durable once it **and every earlier action it depends on** have had every changed directory synced.

### R17-N3. No contract for multi-commit pending images; C6-P is degenerate [Src; Text]

`TraceE.commit` takes `Exec fm ⟨d, []⟩ (M.prog d (T.apply t s)) dev`: the commit's whole program runs from a **clean** image. `Correct.complete` demands `dev.pend = []` and a clean result, and crashes are taken only inside one program (`CrashAfter fm d (M.prog d s') k img`) [Src: `C47/Block/Trace.lean`, `Persistence/Contract.lean`].

C-6.2's serial bullet allows release of a delayed component "once the program has issued its writes, and SC-10's flushes are maintenance". That leaves two cases.
- **The program keeps its flushes** (needed for `Complete`). Then the commit is power-durable when its program ends, and FA-5 seriality forbids the next commit until then. The delay is at most one program's tail, which does not model WAL NORMAL, `everysec`, `no` or `manual_wal_flush`, where many commits share one sync.
- **The program drops its flushes.** Then the backend is not `CorrectEq`, and no clause says what a crash over the pending writes of commits `i+1..k` must recover.

The SC-10 flushes, issued on a timer while idle or in the middle of another commit, are part of no `prog` or `repair`. FS-16.4's fifth bullet then makes the implementation non-serial, so it "must meet D1 to D7 directly", with no Lean model (MC-T27).

Consequences:
- C6-P(ii) (`serial_D2c_eq6` "over `CorrectEq`-style backends") and (v) (the cow and redo instances) can be met only in the degenerate case.
- No freeze condition exercises FA-NS: the instances use one file.
- The SQ, RZ and RK verdicts "delayed durability … stated" hold at D-clause level only.

**Fix.** Add a contract clause such as **SC-1m, prefix atomicity**: from a clean image denoting σᵢ, a crash with pending writes of commits `i+1..k` (no flush between them) recovers some σ_j with `i ≤ j ≤ k`, and SC-1m holds per kind. Add a multi-commit trace model, and a freeze item with one delayed backend and one namespace-using backend. Or relabel C6-P(ii) and (v) as the degenerate case.

### R17-N4. D8′ and request-named Idents [Text]

C-4.12 (R1) and FS-16.7(3) exempt "unallocated Idents that the query itself named" (`observer_const_not_alloc`: a query with constant 999 answers `[[999]]` at σ_g). D8′ has no such exemption: "a response … that **contains** an Ident `z ∉ Alloc(σ_d)` is released only after `z` is durably reserved".

So D8′ applies to such an answer even when every commit is `(durable, durable)`. "D8′ is vacuous for durable commits [IA]" is false. The reservation is a device write on an observer path, which the fifth serial bullet forbids. C6-P(iii) (`persist_no_reABA_res6`) cannot then hold for serial implementations as defined, and C-6.2's "contained form" is stronger than C-5.6's, so it is not "kept".

**Fix.** Exempt the Idents that the request named (R1's premise).

### R17-N5. Detectability against RK row G and P-B2 [Text; Src]

Fix 79 defines a valid image as one "the backend can produce, with no corruption, in some execution from its initial image under the declared crash model".

- **RK row G** is "synced record corrupt: PIT `C₀`, `j < b`" (`traces1`). Take records 5 to 10 **unsynced** at a crash, under FA-2T (any subset, any order, torn). Record 5 lands torn and 6 to 10 land intact. That is the same image with no corruption: a valid image. A CM containing it is therefore not detectable and cannot be declared.

  Unless RocksDB's durable image records sync points (MANIFEST WAL tracking, which is not the default [Known, UNVERIFIED (medium)]), SC-INT says nothing about row G. PIT's resumption at the last good record is also the correct FA-2T recovery for that image. The Δ-P5 forcing cell ("RK row G must fault") and the §4.1 row ("admissible → must fault", **high**) do not follow.
- **P-B2.** `cow` has no redundancy, so every decodable image is the image of committing the state it denotes. `cow_lies_k1`'s image `upd c1 (slot true 0) (.page 5)` is the image of committing `[5]`. No CM containing it is declarable for `cow`. "SC-INT excludes `cow_admissible_but_lies`" should read: `cow` can declare no CM that covers its lies, so it claims nothing under corruption and stays FS-16-admissible. The R-INT gap is closed only in the sense that integrity is now a claim a backend can make (`vcow` can declare its K1 to K3 model).

Neither point unseats Δ-P5, which P-B2 still forces, but the row G verdict should become "outside every declarable CM for RocksDB's encoding".

### R17-N6. `disableWAL` is not a commit class [Text; RK]

RK's D1 row: "**Violated by a documented configuration**: `disableWAL` recovers a state that is no committed state" [MC-bounded] `rowC`. C-6.2's D1 is unchanged, and its ledger lists head-level delay as "breaks D1 (mixed states)". So no class declaration makes a `disableWAL` deployment an F₆ implementation. The Δ-P3 forcing cell and the §4.1 RK row should cite only `manual_wal_flush` and the per-kind behaviour (`traces1`), and record `disableWAL` as outside FS-16.

### R17-N7. SC-INT's scope against PerfectDetection's [Text]

PerfectDetection constrains the check on CM's range and on valid images only. SC-INT quantifies over executions in which corruption is followed by further commits, crashes and interrupted repairs, and the images those produce are in neither set.

Example: a cold block is corrupted, and a later program reads the image (`prog : Img V → σ → List (Act V)` reads `d`, as `cow`'s `activeSlot` does). The program then writes a new, fully checksummed structure, part of it derived from the corrupted read, and a crash follows. The final image is in neither set, so an "ideal check" may accept it.

SC-INT is satisfiable: verify on every read of durable data. But it is not a consequence of FA-6′, and `IntegrityCorrect6` (F-81) must either assume per-read verification or close CM under later execution.

### R17-N8. The (TC)(i) sum [IA; CEx-hand]

FS-12.7 row (TC)(i) costs `1 + 2·min(|Fwd_until|, |Bwd_until|)` (steps). An evaluator that realises it alternates and stops after about `min` steps on **each** side, so its probes are the probes of the first `min` steps of each direction.

Draft 2 charges `probe(Fwd_until) + probe(Bwd_until)`.

| | Forward | Backward | Probes performed (alternating) | Better one-sided | `probe_𝔅` |
|---|---|---|---|---|---|
| Steps | 10 | 1 000 | | | |
| Probes (one per step) | 10 | 1 000 | ≈ 20 | 10 | **1 010** |

So the sum is a sound upper bound (R16-N8 is fixed in that sense), but it can be looser by a factor of about `|Bwd|/|Fwd|` at equal densities. "Over-count by at most a factor of 2 … by more only when the two directions' probe densities differ" (Δ-K8, L-123) is false. A T-IO bound graded on `probe_𝔅` could be missed by a template whose evaluator is fine.

**Fix.** Charge, for each direction, the probes of its first `min(|Fwd_until|, |Bwd_until|)` steps, in the order E's row explores them. That is exact for the alternating plan and still covers R16-N8's instance (1 000 + ≤ 1).

### R17-N9. The forcing standard's thresholds [Text; case files]

- **Δ-A1** is admitted with "RK W2: missed → met [IA, argued, not built]". RK itself says the lazy alternative "moves the miss to W1" unless `get` can encode, and nothing is built or graded (G-2).
- **A2** is rejected because "V3-I7 is design-only; X-ORD's route (ii) … is a hypothesis". **K5** and **K1** are rejected for the same kind of reason.

Either a predicted, unbuilt flip counts, or it does not. As written, A1 is admitted by the weaker rule. Mark Δ-A1 forced **on condition** that the lazy-W2 template is built and graded, as Δ-K8 is conditional on G-1, or relax the reasons given for A2.

**Δ-K9.** The §0.3 cell says "A6-w 'may fail for long ranges' (SQ §10 new limit 2) → met". SQ §10 item 2 records an **ambiguity** in FS-12.5 [Unres], and SQ §4 and §9 state that `scanWit` was "built … but not needed": the grade rests on the witness-free observer. §4.1 calls it "ambiguous → met". An ambiguity resolution is none of the standard's three verdict kinds ("missed → met", "failed → met", "not expressible → expressible"). The standard's weaker alternative (a clarifying sentence in FS-12.5) was rejected only because it "also relaxes `wbits_H`".

**Nothing genuinely forced was dropped.** Checked against the case files:
- K1: C6, C8 and C4 each list naive IFP as one cause among others (`R1-C6.md`: (a), (c), (d); `R1-C8.md`; `R1-C4.md`: `betti` missing). No case records a bound missed **only** by IFP recharging.
- K5: RK W5 also needs K7 (F-029's K7 row: "K5 alone removes the R² factor, not the cross-call heap"). SQ `index_seek`'s O(c²) is bounded by fixed fanout. TP B10 was met by X-ORD without K5.
- K2: F-028 lines 84 and 150–152, as C-6.2 cites them.
- The volatile class: V3-I8 is ill-posed under U-12.

---

## 3. Checks by scope item

### 3.1 FS-16 attacks that did not break

- **Two-slot reservation record (D8′'s design) under FA-2T and a CM.** A torn raise leaves the older slot, and no Ident above it has been released, because release waits for the raise's flush. Corruption of the newer slot after a raise produces an image that an interrupted torn raise also produces, so it is a valid image, and detectability keeps it out of every CM. **Sufficient as stated** [IA].
- **R16-C3's own trace** (power crash inside the window, then a power crash) **no longer applies.** Fix 74 excludes `r` [IA]. The residual defect is cross-kind (R17-C1).
- **R16-C4's trace.** With FA-1′(b) covering any handle, SC-9(i)'s `ok` covers the dead process's node writes, so the CoW image after recovery is `applyW(d, p)`. **Fixed** [IA].
- **R16-N1 / `naive_retry_loses`.** The retry's `ok` excludes the write already reported failed, so FA-1′ admits `disk = OLD`. Consistent. `p2_consumed_misses` is also consistent.
- **Case 2 of Δ-P1** (an `err` consumed by the dead process). Failed writes are in fates "old or written", and every other pending write landed. That is `applyW d s` with `s` a sub-list of the pending writes, a `CrashSubset` outcome [Src: `Device.lean`]. A block written twice (one write failed, a later one succeeded) is covered by (c)'s "one of the values written".
- **The `err` kind.** Making `err` power-kind gives SC-8 recoveries a defined floor. An `err` inside a window voids binding, and an `err` after a window is constrained by power-durability. Sound, apart from R17-C1.
- **Grace's dependence on future durability.** `γ` uses "σᵢ not κ-durable at `t_r`", which depends on later recoveries, including the one D2′ constrains. I checked both resolutions, resuming high and resuming low, for a crash inside and after the window. Each is self-consistent, and an implementation that skips SC-10 still violates D2′, so the fixed-point reading is **not vacuous**. It should be stated as a predicate on whole executions.
- **`max` in `γ`.** Durability is prefix-closed by index (κ-durable σ_k implies κ-durable σᵢ for `i ≤ k`), so the longest delay among unflushed predecessors is the right grace. An earlier, shorter-delay state is protected by its own response [IA].
- **FA-NS(b) for simple dependent chains** (`create(tmp)`, flush, `rename(tmp, db)`). Correct, and FA-NS(c) captures the zero-length-file bug [IA].
- **FA-2T.** It matches `fmTorn` (`Device.lean:114`: any value at a pending address). FA-2 is unchanged, so `cowSt_correct_of` and `redoSt_correct_of` keep their hypotheses (`HonestFlush`, `CrashSubset`).
- **External no-ABA, contained form, for delayed classes.** D8′ blocks R16-N4's trace (`z` is reserved before any response contains it). Its over-breadth is R17-N4.

### 3.2 Carry-over claims

| Claim | Verdict |
|---|---|
| FA-2 proofs carry over through Δ-P1 (both cases) | **Holds for the recovery read itself.** Fails after recovery for names (R17-C2) and for divergence from an earlier epoch (R17-C3) |
| Δ-P4 "every later read … consistent with that image" | False as written (R17-C2, R17-C3) |
| `serial_D2_eq` / C6-P(ii) over `CorrectEq` backends | Only for the degenerate delayed case (R17-N3) |
| `backend_independent` | Unaffected: it is stated over `SysReach` for `Correct` backends, and C-6.2 adds no step kind. Re-use needs the same new contract as C6-P(ii) |
| MC-T26 (a), (d) | Statement unchanged (no step kind). The proofs need the extended trace model (R17-N3) |
| `persist_no_reABA5` lost for delayed classes; not externally observable | Correct (a client can name only Idents it received), given R17-N4's exemption |
| cow and redo instances | They use one file, no namespace actions, and `fmReorder` (FA-1 + FA-2). Instances of the extended model only via C6-P(i)'s reduction, and only degenerately for delayed classes |
| V3-C11 | FA-1′ matches `naive_retry_loses`, `p2_reopen_sees` and `p2_consumed_misses`, but is weaker than P2 for handles already open (R17-N1) |

### 3.3 U-18 to U-20

- **U-18** (an FA-1″ for P1 kernels) is genuinely open as a design question. Its premise that FA-1′ equals P2 is wrong (R17-N1).
- **U-19** (where the forcing standard should live) is genuinely open. R17-N9 shows the standard needs one rule for unbuilt predictions first.
- **U-20 hides a defect.** It frames the problem as knowing the pending set **at the failure**. The divergence set also persists across completed recoveries and later proc crashes (R17-C3). A durable log of the files with pending writes would not suffice either, unless it also records unrepaired divergence. Requiring divergence to be eliminated before resuming closes both.

### 3.4 Other changes (brief)

- **Δ-A1 / E₆.** E₆ adds a row only for the new constructors, so `E₆ = E₅` on every L₅ formula [Text], and `hcost` stays dischargeable through `invoke_up_C56` (proposed). The row is antitone in `u` (a product of non-negative antitone terms) and Ident-blind. 𝓛2's bounds hold (I checked `(−1) div 3 = −1` and `(−1) div (−3) = 0`). Hyp-E's uncharged `log w_H` is declared (L-121). `++` exists in Β₅ (C-5.6 Δ8b), so the `Byte` table route type-checks on paper. Whether `get`'s bound is met on the lazy design is not argued (R17-N9).
- **Δ-K8.** Sound, but loose (R17-N8). The condition on G-1 is stated, and C6-G1 is consistent with it.
- **Δ-K9.** Sound (R16 §3.1). Its forcing claim: R17-N9.
- **§4 attributions.**
  - R16-N10 is fixed: construction gains (4.2) are now apart from Δ effects (4.1).
  - Remaining errors: RK row G (R17-N5), RK `disableWAL` (R17-N6), TP "unconditional" (R17-E3), and the P-B2 reading (R17-N5).
  - "Outcome changes attributable to C-6's Δs: none" is consistent with 4.1.
- **RC dispositions.** All of RC-1 to RC-37 are present, and none is mis-dispositioned that I could find. RC-26 "not reopened" is right. RC-24's name list is incomplete (R17-E1).
- **Freeze conditions.**
  - C6-P is incomplete (R17-N3): no multi-commit contract, and no FA-NS exercise.
  - C6-S is met (the commit `29cb3d6` message is cited, and I did not open it).
  - C6-R is this round. Its answers must be verified before M6-6.
  - The others can be met as written.
- **Lean names.** Every backticked token of C-6.2 (252) was grepped for a declaration under `formal/lean/Quintessence/**/*.lean`. Every token without one is one of:
  - marked (proposed);
  - a draft-1 name mentioned as withdrawn (`costFuel6_up`, `costGrade6_le`, `ifpSemi_eq6`);
  - a RECHECK row token (`K_map`, `K_TB`, `K_GR`, `K_TR`);
  - a hypothesis name (`hcost`);
  - an X-ORD name (`admissible_insert`);
  - not a Lean name.

  The cited declarations were confirmed, for example `cow_admissible_but_lies` (`Validation/PB2/Detect.lean`), `naive_retry_loses`, `p2_reopen_sees`, `p2_consumed_misses` and `p1_reopen_misses` (`Validation/V3/C11/Model.lean`), `corrupt_no_atomicity`, `backend_independent`, `cowSt_correct_of`, `fmTorn`, `persist_no_reABA5`, `persist_redo_instance5`, `invoke_up_L0E`, `invoke_up_L0E5`, `evalQIx_eq_evalQ` and `c1_not_reset_stable`.

---

## 4. Verification of R16's fixes

| R16 | C-6.2 disposition | R17 verdict |
|---|---|---|
| C1 reset-stability unsound | removed with the volatile class | **Verified.** No `VOL`, `reset` or MO1/MO5 change remains in the FS text. The surviving mentions are in the ledger, §0.6, U-12/U-16 and X-ORD's note |
| C2 `reset` breaks Inv-SEAL, MC-T3, MC-T7 | removed; RC-16/17/29 reopened only through formulas | **Verified.** `Step` keeps C-5.6's constructors. It changes only because formulas gain `div`/`mod`, which C-6.2 says. FS-16 adds no step (§2 item 2) |
| C3 floor survives a crash | Fix 74 (window must be failure-free) | **Partly fixed.** R16's trace is excluded. **The same defect remains across kinds (R17-C1)** |
| C4 SC-9 vs FA-1′(b) | (b) covers any handle and excludes writes reported failed; SC-9 DurableRead | **Verified** for R16's trace. New gap: weaker than P2 for handles already open (R17-N1) |
| C5 stale cache after SC-8 | SC-DR | **Partly fixed.** Blocks within the epoch are covered. **Not names (R17-C2), and not across a later `crash(proc)` (R17-C3)** |
| N1 `naive_retry_loses` | with C4 | **Verified** |
| N2 SC-8/FA-8 under delayed classes | `err` power-kind; SC-10; FA-8 latency only | **Verified.** SC-10's proc action and `δ < λ` are editorial (R17-E2) |
| N3 D1 forces volatile persistence | removed | **Verified** (D1 is C-4.12's) |
| N4 no-ABA overstated; mark under FA-2T | contained form; two-slot record | **Verified** (§3.1). D8′ over-broad: R17-N4 |
| N5 PerfectDetection ill-formed | detectability | **Verified** as a well-formedness fix. Side effects on Δ-P5's verdicts: R17-N5, N7 |
| N6 FA-NS dependent actions | dependency-closed subsets; both directories | **Partly fixed.** Durability is not closed (R17-N2) |
| N7 IFP-Δ raises grades | K1 removed; `min` repair in ledger | **Verified.** The `min` properties hold |
| N8 `probe_𝔅` under (TC)(i) | sum of both directions | **Fixed as a bound.** Unboundedly loose, and the stated factor is false (R17-N8) |
| N9 minimality | one standard; six items to the ledger | **Verified in effect.** Thresholds inconsistent (R17-N9). Nothing forced was dropped |
| N10 §4 attributes X-ORD gains | 4.1 / 4.2 split | **Verified** |
| N11 RC6 incomplete | all 37 rows | **Verified** (row names: R17-E1) |
| E1 "four symbols" | two symbols | **Verified** |
| E2 "would fail as stated" | moot (K0 gone) | **Verified** |
| E3 clause columns | corrected | **Verified** (Δ-P1 lists FS-16.1; Δ-P3 lists FS-16.6) |
| E4 duplicated formula; `iser` | single row; `iser` removed | **Verified** |
| E5 v4 already sealed | C6-S met; K4 to a later set | **Verified** (I relied on C-6.2's report of the commit message and did not re-read it) |
| E6 F-31, F-56, row count | F-31 DEV; F-56 EXACT; 71 vs 70 noted | **Verified**: `grep` gives 71 distinct F-rows; F-31 is DEV; F-54 is ABSENT; F-56 is EXACT |
| E7 reading rule | one cost function; clauses named | **Verified** |
| E8 observer responses after volatile commits | moot | **Verified** |

**Summary:** of 24 findings, 20 are verified (N9 with a new non-core issue, R17-N9) and 4 are partly fixed (C3, C5, N6, N8). R17's three core findings sit in two of the partial fixes: C3 (R17-C1) and C5 (R17-C2, R17-C3).

---

## 5. Gate verdict

**Three core findings, all in the FS-16 contract.** The non-FS-16 half of C-6.2 (Δ-A1 with E₆ = E₅ on L₅, Δ-K3, Δ-K6, Δ-K9 and the removals) survived this round. Its findings are non-core: R17-N8 (`probe_𝔅` looseness) and R17-N9 (forcing thresholds).

**The FS-16 part of C-6.2 is not yet fit for M6-6.**
- **R17-C1** is definitional. FS-16.1's κ-durability and Fix 74's binding must be restated over epoch-qualified states, or across kinds, before `TraceC6`, `binding6` and `serial_D2c_eq6` can be written. As drafted, the flagship class `(durable, delayed)` cannot be implemented in compliance.
- **R17-C2 and R17-C3** each need one sentence: make a `dsync` `err` fatal, and require divergence to be eliminated before resuming.
- **R17-N3** must be settled before M6-6 means anything for delayed classes: a multi-commit prefix-atomicity contract, or an explicit relabelling of C6-P(ii) and (v).
- **R17-N1, N2 and N4** are one-sentence repairs to FA-1′(e), FA-NS(a) and D8′, and should go in with the core fixes.

**What can proceed.** M6-0 to M6-5 and M6-7 have no input affected by an R17 core finding, apart from R17-N8's `probe6` definition (M6-5), which should take the repaired (TC)(i) charge.

**Recommended next step.** A draft 3 that answers R17-C1 to R17-C3 and R17-N1 to R17-N4, then a **verification check** of FS-16.1 and FS-16.3 (not a full round), because R17-C1's repair rewrites two definitions that every D-clause reads. R17-N5, N6, N9 and the editorial items are text edits to §0.3 and §4.
