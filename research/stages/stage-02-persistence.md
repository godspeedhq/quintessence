# Stage 2 (persistence track): persistence, atomic publication, crash recovery and durability from first principles

Status: first analysis, version 1 (2026-12-10). Agent role: **Persistence research + formal verification**.
Lean: `formal/lean/Quintessence/Persistence/` (7 files). Finding: `research/findings/F-010-persistence-model.md`.
Inputs read: `README.md`, `RESEARCH.md`, `research/methodology.md`, `formal/lean/Quintessence/{Spec,Accommodation}.lean`, `research/stages/stage-00-orientation.md` §3.11, and parts of `foundations/candidates/C-4.3.md` (FS-2.8 and the invariant table). Sealed material was not read. No prior-art file was edited.

**Research question.** What does a foundation have to guarantee about persistence: atomic publication, crash recovery and durability? Which of these belong to the abstract model and which depend on storage or hardware assumptions? What is the weakest contract a storage backend must satisfy so that the foundation's guarantees survive crashes, independently of the mechanism that implements it?

Copy-on-write is treated here as **one candidate mechanism**, not a requirement. §5 compares it with five others against the same contract.

## 0. Claim tags

As in `research/methodology.md` §1: **[Def]** definition, **[Assum]** assumption, **[Hyp]** hypothesis, **[Conj]** conjecture, **[MC]** machine-checked theorem (Lean name; file in F-010), **[CEx-MC]** machine-checked counterexample, **[IA]** informal argument, **[Known, UNVERIFIED]** literature known from background and not checked against the primary source in this session, **[Eng]** engineering decision, **[Unres]** unresolved.

Stage 0 (§3.11) separates four senses of persistence: state, identity, version and durability. This document is about **durability persistence**: what survives a crash, and in what form. Version persistence comes back only in the obligations of §7 (snapshots, sharing, branches).

---

## 1. The abstract model: a sequence of committed states

**[Def] Transition system.** `T = (State, Tx, Valid, Admissible, apply)`. A committed history is `S₀ →t₁ S₁ →t₂ … →tₙ Sₙ`, where `Sᵢ = apply(tᵢ, Sᵢ₋₁)` and `Admissible(tᵢ, Sᵢ₋₁)` (Lean `TSys`, `TSys.Chain`). `Committed(S₀, S)` means that some committed history leads from `S₀` to `S`.

**[Def] Preservation.** `Valid(S) ∧ Admissible(t, S) ⇒ Valid(apply(t, S))` (`TSys.Preserves`).

**[MC] (a) Inductive invariant preservation.** If `Preserves` holds and `Valid(S₀)`, then every committed state is valid (`TSys.chain_valid`, `TSys.committed_valid`). The repository's `Spec` embeds via `ofSpec`, and `Spec.InvInductive ⇒ Preserves` (`ofSpec_preserves`).

**[IA] Link to C-4.3.** C-4.3 FS-2.8 already gives the shape: states change only by commits; a commit is atomic; a failed commit leaves the state unchanged, `Alloc` included; commits form a linearisable stream. So `T` is instantiated with `State := (F, Alloc, …)`, `Valid :=` the conjunction of C-4.3's §-invariants and `Admissible :=` "the commit is admitted". A rejected commit is an identity transition: it needs no durable write, and **[Assum]** it issues none. This file does not instantiate `T` with C-4.3 in Lean. The model is candidate-neutral on purpose.

**What persistence adds.** None of the above mentions storage. Persistence adds one question: after a crash, *which* `Sᵢ` does the system resume from? The answer has to be (i) some committed state, so that, by (a), it is valid, and (ii) recent enough not to break promises made to clients.

## 2. Refining the recovery contract

### 2.1 Atomicity alone

The illustrative contract is

> **R0** `Recover(Crash(Commit(S₀, S₁))) ∈ {S₀, S₁}`.

**[Def]** `AbsAtomic` in Lean. R0 rules out torn states: a crash never exposes a state that is neither the pre-state nor the post-state.

### 2.2 Acknowledged durability

An **acknowledgement** is the externally visible event that tells the issuer the commit happened. After the ack, the client may act on it: tell a third party, release a lock, delete its own copy.

> **R1** Before the ack of `S₀ → S₁`: `Recover ∈ {S₀, S₁}`. **After the ack: `Recover` yields `S₁` or a committed successor of `S₁`**, and the same holds after any later sequence of commits, crashes and recoveries.

**[MC] R0 does not imply R1.** `atomic_not_durable`: the recovery relation "always return the pre-state" satisfies R0 and loses every acknowledged commit. The concrete version is `cowEarly_not_durable`: a copy-on-write mechanism that acknowledges after issuing the root write but before the final flush. It is atomic (`cowEarly_atomic`), but a crash right after the ack recovers the pre-state.

**[MC] The system-level form of R1.** `sys_ack_durable`: for any mechanism satisfying the storage contract (§6), every configuration reachable from the configuration reached at an ack denotes a committed successor of the acknowledged state. `crash_event` gives the single-crash form: a crash at action `k ≥ ackAt` recovers `S₁`, even after any number of interrupted recoveries.

**[IA] "Successor" is value-level in the Lean model.** If a later transition returns to an earlier value, the model cannot tell them apart. An index-level statement needs a ghost history: §2.3 gives one, `PrefixRecovery`, but the Lean mechanisms are proved against the value-level version only.

### 2.3 Several transitions in flight

With concurrency, several commits are in progress at once. Ordering is already fixed in the abstract model: C-4.3 requires a linearisable stream, so there is one commit order `S₀, S₁, …, Sₙ` that includes the in-flight commits.

> **R2 (durable-prefix recovery)** [Def `PrefixRecovery`]. Let `a` be the index of the newest acknowledged state and `n` the newest issued one. Then `Recover = Sⱼ` for some `a ≤ j ≤ n`.

Three consequences:

- **No holes.** Recovery returns a state produced by a *prefix* of the commit order. A backend that persists `t₂`'s record but not `t₁`'s, and replays only `t₂`, produces `apply(t₂, S₀)`. That state is generally not in the history and may be invalid, because `Admissible(t₂, S₀)` was never checked. [IA. The Lean analogues are the barrier counterexamples `cowNB_not_atomic` and `redoNB_not_atomic`: a later write that persists without an earlier one yields a state outside `{S₀, S₁}`.]
- **The serial case.** `prefixRecovery_serial` [MC]: with history `pre ++ [S, S']`, `S` acknowledged and `S'` in flight, R2 is exactly R0.
- **Group commit.** Acknowledging `t₁ … t_m` together after one durable publication is R2 with `a` jumping from `0` to `m`. Intermediate states need not be recoverable, because none was acknowledged. [IA]

**[Def] Visibility.** A state `Sⱼ` is **visible** once any client other than its issuer can observe it. R1 and R2 protect only acknowledged states. If `Sⱼ` becomes visible before it is durable, a reader can act on a state that a crash later erases.

**[Hyp] VIS.** A foundation that promises external consistency must make a state visible only once it is durable: `visible(j) ⇒ durable(j)`. This hypothesis is not machine-checked.

**[IA] An example from C-4.3.** Inv-NOABA says an Ident is never re-minted. Suppose a client sees Ident `z` minted by a commit that was never made durable, and the crash rolls back `Alloc`. Then `z` can be minted again for a different entity. Internally Inv-NOABA still holds, because the abstract history never contained the lost commit. Externally the client has seen ABA. So **Inv-NOABA's external meaning depends on VIS.** This is a cross-cutting persistence obligation on any candidate with freshness guarantees.

### 2.4 Retries and idempotence

A client whose commit was interrupted before the ack does not know whether the commit is `S₀` or `S₁` after recovery: R0 allows both.

**[IA]** A blind retry can apply `t` twice. In general `apply(t, apply(t, S)) ≠ apply(t, S)`, and the second application may even be inadmissible. A foundation can respond in three ways:

1. **Idempotent transactions** (`apply t ∘ apply t = apply t` on admissible states). This is too strong as a general requirement, because append, increment and mint are not idempotent.
2. **Commit identifiers recorded in the state.** Each transaction carries a client-chosen id `u`. The state stores the set of applied ids as part of `State`, so the set is persisted atomically with the effect. `apply((u, t), S) = S` if `u ∈ applied(S)`. A retry is then a no-op when the original committed. This is the abstract-model solution: it needs nothing from storage beyond R0. It costs O(#retained ids) in state, plus a retention policy.
3. **An outcome query.** "Did `u` commit?" is answered from the recovered state. This is equivalent to (2) for the purpose here.

**[Eng] proposal.** Option (2) is in the abstract model, so it is candidate-level and not backend-level.

**[Unres]** Whether C-4.3's commit labels and `Alloc` already let a client decide, after recovery, whether its interrupted commit happened. Minting is history-dependent, so the answer is plausibly yes for minting commits and no in general.

### 2.5 Interrupted recovery

Recovery has two parts. One is a pure abstraction, `recover : Image → Option State`. The other is a **repair program** that writes to the device: redo replay, log truncation, superblock rewrite. A crash may strike during repair, and again during the next attempt, any number of times.

> **R3** [Def `RepairSafe`, `RepairCompletes`]. A crash at any point of repair leaves an image that recovers to the same state. A repair that runs to the end leaves a clean image denoting the same state.

**[MC] (d)** `interrupted_preserves`: any finite chain of interrupted repairs preserves the recovered state. `recovery_completes`: the next complete repair yields a clean image from which commits can resume. Both are proved for any mechanism satisfying R3, and `redo_correct` proves R3 for the redo log.

**[IA] Why the redo log satisfies R3.** It replays *values* (physical redo), which are idempotent. A *logical* or *delta* redo, such as "add 5 to x", is not idempotent. It needs a per-page guard: ARIES's pageLSN records which log records a page already reflects [Known, UNVERIFIED: Mohan et al., ACM TODS 1992]. R3 is the abstract requirement, and pageLSN is one mechanism for meeting it.

## 3. A parameterised failure model

Every parameter below is an explicit field of, or hypothesis on, the Lean `FailureModel`. **No physical device is claimed to satisfy any of them.**

| # | Parameter | Values studied | Lean representation | Abstract or storage? |
|---|---|---|---|---|
| P1 | **Atomic unit of physical write** | one block (`(addr, value)`) | built into `Act.write`; tearing *within* a block only via P4 | storage |
| P2 | **Write reordering** before a flush | any subset in any order (FM-R) / prefix in issue order (FM-O) | `crashes` relation; `reorderCrash`, `fmOrdered` | storage |
| P3 | **Barrier / flush** semantics | honest (all pending writes durable) / lying (FM-L) | `flushes` relation; hypothesis `HonestFlush` | storage |
| P4 | **Torn writes** | none / a pending block may land with an arbitrary value (FM-T) | `fmTorn` | storage |
| P5 | **Silent corruption** | none / unbounded (FM-C) / bounded and detectable (O5, definition only) | `fmCorrupt`; `Integrity` | storage (detection: mechanism) |
| P6 | **Lost writes** (flushed write not on medium) | none / FM-L | `fmLostFlush` | storage |
| P7 | **Resource exhaustion** | **not modelled** (address space unbounded) | — | both: storage fails the write, abstract model must say what a failed commit means |
| P8 | **Checksum collisions** | appear only inside the hypothesis of O5 (`Corrupt` must exclude corrupted blocks passing their checksum) | — | storage + probability; never provable in the model |
| P9 | **Crash timing** | after *any* prefix of *any* program, including during recovery | `CrashAfter` with `k : Nat` unrestricted; `Interrupted` | abstract (adversarial scheduler) |
| P10 | **Process model** | single fail-stop process, volatile state lost at a crash, reads exact | `Exec`, `CrashAfter` | assumption of the whole model |
| P11 | Misdirected writes, read errors, media failure | **not modelled** | — | storage |

**[Def] The two hardware hypotheses that the positive theorems use.**

- **HA-FLUSH** (`HonestFlush fm`): a completed flush makes every pending write durable.
- **HA-CRASH** (`CrashSubset fm`): after a crash, the medium is the durable image overwritten by some list of writes drawn from the pending writes. Any subset, any order and repetition are allowed. No torn block, no invented value, no rollback of durable data.

FM-R satisfies both, and FM-O satisfies both (`fmOrdered_subset`). They are the *weakest* assumptions under which the two mechanisms below were proved. That they are the weakest possible is **not** established [Unres].

**[MC] What breaks without them.**

| Assumption dropped | Result | Lean |
|---|---|---|
| HA-FLUSH (FM-L, lost writes) | **No mechanism** is ack-durable for any state-changing commit | `lostFlush_no_durability` |
| HA-CRASH, unbounded corruption (FM-C) | **No mechanism** is atomic once some image denotes a third state | `corrupt_no_atomicity` |
| HA-CRASH, torn blocks (FM-T) | shadow-root CoW with a single root block is not atomic | `cow_torn_not_atomic` |
| barrier between data and publication (FM-R) | CoW not atomic; redo log not atomic | `cowNB_not_atomic`, `redoNB_not_atomic` |
| barrier, but persistence is in order (FM-O) | barrier-free CoW **is** atomic: the barrier's only job is ordering | `cowNB_atomic_ordered` |
| redundancy (update in place, barrier after every write, FM-O) | not atomic for a two-block state | `inPlace_not_atomic_ordered`, `inPlace_not_atomic` |

**[IA] Mitigations for P4, P5, P6 and P8, not proved here.**

- *Torn root (P4).* Two alternating root copies, each with a checksum and a sequence number. Recovery takes the newest valid one. This needs P8, a collision bound.
- *Bounded corruption (P5).* Per-block checksums plus a redundant copy turn "corrupted" into "detected", and with redundancy into "repaired".
- *Lost writes (P6).* Cannot be repaired by any single-device mechanism, because the device lies about its own state (`lostFlush_no_durability`). The options are read-after-write verification at a performance cost, or replication across independent failure domains. Replication is out of scope (README: no distribution).

## 4. What belongs to the abstract model and what to storage

| Concern | Abstract model (candidate-level) | Storage / hardware (backend-level) |
|---|---|---|
| Which states may exist | `Valid`, `Admissible`, committed histories (§1) | — |
| Which state recovery may return | R0–R3 as *contracts* (§2) | how R0–R3 are realised (§5) |
| Commit order, linearisation | yes (C-4.3 FS-2.8) | must not reorder *published* commits (R2) |
| When a client is told "done" | the ack is an abstract event; VIS is an abstract rule | when the ack can be issued (after which device event) |
| Retry and exactly-once | commit ids in the state (§2.4) | — |
| Block atomicity, ordering, flush, tearing, corruption, lost writes | — | P1–P6, P8, P11 |
| Space | a failed commit must be a defined outcome (P7) | when space runs out |

**[IA] The interface between the two columns is the storage contract of §6.** The abstract model never mentions blocks. The backend never mentions `Valid`. This is what lets the system theorems be backend-independent (§6, O7).

## 5. Mechanisms that realise the same contract

All rows are **[IA]**, apart from the two rows marked [MC]. Literature entries are [Known, UNVERIFIED].

| Mechanism | Publication (atomic point) | Ack point | Recovery work | Recovery idempotent? | Ordering needed | Main cost | Reclamation obligation |
|---|---|---|---|---|---|---|---|
| **Shadow-root CoW** (two slots) [MC: `cow_correct`] | single root-block write | after root flush | none (read root) | trivially (no writes) | data ≺ root (barrier, or FM-O) | 2× space; full rewrite in the two-slot version | old slot reusable only after the new root is durable |
| **CoW tree + root** (structural sharing; WAFL/ZFS/btrfs/LMDB style) [Known, UNVERIFIED] | root pointer (often double superblock + checksum) | after root flush | none, or choose the newest valid superblock | yes | new nodes ≺ root | path copying O(depth) per update; fragmentation | freed nodes reusable only after no live or durable root reaches them (O4) |
| **Write-ahead redo log + checkpoint** [MC: `redo_correct`] | log-header (commit record) write | after commit record flush, **before** home update (`redo_ack_early`) | replay log to home, truncate | yes if redo writes values; deltas need pageLSN-like guards | log ≺ commit record ≺ (home) ≺ truncate | double write | log space reusable after checkpoint is durable |
| **Undo log** (in-place + before-images) [Known, UNVERIFIED] | the commit record that says "undo not needed" | after in-place data *and* commit record flush | roll back uncommitted in-place changes | must be (undo of undo) | before-image ≺ in-place write | many flushes per commit | log reusable after commit is durable |
| **Append-only log + checkpoint** (log is the state) [Known, UNVERIFIED] | record (with checksum/length) at log tail | after record flush | scan tail, discard torn suffix | yes | records in log order (R2) | read amplification until checkpoint | segments before the last durable checkpoint |
| **Shadow paging** (Lorie 1977) [Known, UNVERIFIED] | page-table root switch | after root flush | none | yes | pages ≺ page table ≺ root | page-table copying; loss of clustering | shadow pages after switch |
| **LSM tree** (O'Neil et al. 1996) [Known, UNVERIFIED] | WAL record for memtable; manifest record for SSTables | after WAL flush | replay WAL into memtable; read manifest | yes (values + sequence numbers) | WAL ≺ ack; SSTable ≺ manifest | write amplification from compaction | SSTables obsolete only after the manifest is durable |

**[IA] Observations.**

1. Every mechanism has **one atomic publication point**: a single-block write, or a checksummed record whose torn versions are rejected. They differ in what is written *before* it (new data, log, before-image) and in whether recovery must *do* anything.
2. **Redundancy is necessary.** Without a second copy of something (new version, log or before-image), barriers alone do not give atomicity for multi-block states (`inPlace_not_atomic_ordered`) [MC].
3. **Barriers are ordering.** Under in-order persistence the barrier is unnecessary (`cowNB_atomic_ordered`) [MC].
4. **The ack point is a mechanism choice that R1 constrains.** The redo log may acknowledge before checkpointing. CoW may not acknowledge before the root flush (`cowEarly_not_durable`) [MC].
5. Reclamation is where CoW-family mechanisms add an obligation that logs do not have in the same form: a block reachable from the **durable** root must not be reused until a newer root is durable (O4′).

## 6. The minimal storage contract

**[Def] Storage contract** (Lean `Correct fm M`). A backend is a `Mechanism`: `recover`, `clean`, `prog`, `ackAt`, `repair`. Relative to a failure model `fm` it must satisfy:

| Clause | Statement | Protects |
|---|---|---|
| SC-1 Atomic | crash at any point of a commit from a clean image denoting `S` recovers `S` or `S′` | R0; validity of every recovered state |
| SC-2 AckDurable | crash at or after `ackAt` recovers `S′` | R1 |
| SC-3 AckInProgram | `ackAt ≤ |prog|` (the ack is eventually issued) | non-vacuity of SC-2 |
| SC-4 Complete | a completed commit leaves a clean image denoting `S′` | liveness of commits |
| SC-5 RepairSafe | crash at any point of repair preserves the recovered state | R3 |
| SC-6 RepairCompletes | a completed repair leaves a clean image denoting the same state | restartability |
| SC-7 IdleSafe | a crash with nothing running loses nothing | durability at rest |

**[MC] What the contract buys, for any backend.**

- `sys_safe`: every reachable configuration is clean, its image recovers to the current state, and that state is committed.
- `sys_valid`: every reachable state is valid.
- `sys_ack_durable`: as in §2.2.
- `crash_event`: as in §2.2.
- `reachable_iff_committed`: the reachable abstract states are **exactly** the committed states.
- `backend_independent`: two correct backends, over possibly different failure models and block types, reach the same abstract states.

**[MC] Non-vacuity.** `cow_correct` and `redo_correct` instantiate the contract under FM-R. The hypotheses are discharged by `fmReorder_honest` and `fmReorder_subset`.

**[IA] Minimality.** Each clause excludes a behaviour the others allow:

- without SC-1, a torn state can be exposed (`cowNB`);
- without SC-2, acknowledged commits are lost (`cowEarly`);
- without SC-4, a mechanism that never commits satisfies SC-1 and SC-2;
- without SC-5 and SC-6, a crash during recovery can corrupt;
- SC-7 is implied by HA-CRASH (`idleSafe_of_subset`), but not in general.

A formal minimality theorem (each clause independent of the rest) is **not** proved [Unres].

**[IA] Caveat.** SC-2 is easy to meet by acknowledging at the end of the program, which `cow` does. Its content is in what it *forbids*: acknowledging early, as `cowEarly` does.

## 7. Candidate proof obligations for the foundation

Each obligation is a precise statement. In Lean, O1–O5 are `Prop` definitions (`Obligations.lean`). The generic consequences in the last column are machine-checked. **No foundational candidate has discharged any of them.**

| # | Obligation | Precise statement | Lean | Generic consequence [MC] |
|---|---|---|---|---|
| O1 | **Snapshot consistency** | A published root's denotation depends only on its footprint: `(∀a ∈ foot(img,r). img′ a = img a) ⇒ read(img′,r) = read(img,r)` | `SnapshotFrame` | — |
| O2 | **Structural sharing correctness** | Committing `S′` on root `r` writes only blocks outside every live footprint, and the new root reads `S′` | `SharingCorrect` | `fresh_preserves_live` (every live root unchanged after any *subset* of the writes, as a crash may leave) |
| O3 | **Branch isolation** | A commit on branch `r₁` leaves every other live branch's denotation unchanged, under partial persistence too | derived | `isolation_of_fresh` (from O1 + O2) |
| O4 | **Safe reclamation** | Reclaimed addresses lie outside every live footprint | `SafeReclaim` | `reuse_safe` |
| O4′ | **Durable root is live** | The root recovery would return is always in the live set (so it cannot be reclaimed before a newer root is durable) | `DurableRootLive` | — |
| O5 | **Integrity** | Under an explicit corruption model `Corrupt`, which carries the checksum no-collision assumption, `recover` returns the uncorrupted answer or `none`, never a wrong state | `Integrity` | — (`corrupt_no_atomicity` shows `Corrupt` must be bounded) |
| O6 | **Restartability** | `Correct fm M`, with SC-5 and SC-6 | `Correct` | `interrupted_preserves`, `recovery_completes` |
| O7 | **Backend independence** | All system guarantees follow from `Correct` alone; the reachable abstract states equal the committed states for every correct backend | theorem | `reachable_iff_committed`, `backend_independent` |

Further obligations that a candidate with versions will need, stated but not formalised [Def, Unres]:

- **O8 Version-read stability.** A reader pinned to root `r` sees `read(img_t, r)` constant over time `t` while `r` is pinned (O1 + O4 with pinned roots counted as live).
- **O9 Exactly-once.** With commit ids in the state (§2.4): `u ∈ applied(S) ⇒ apply((u,t), S) = S`, and every committed `(u,t)` has `u ∈ applied` in all successors.
- **O10 Visibility follows durability.** VIS (§2.3) as an invariant of the concurrent system model.

## 8. Lean development (summary; details and the axiom audit in F-010)

`Device.lean` (device and failure models, `crash_epochs`); `Abstract.lean` (§1–2); `Contract.lean` (§6 and system theorems, impossibility results); `Pages.lean` (multi-block layout); `ShadowRoot.lean` (CoW plus five counterexamples or contrasts); `RedoLog.lean` (redo log, interrupted recovery, in-place counterexamples); `Obligations.lean` (§7).

The files are core Lean 4.36, with no Mathlib, `sorry`, `admit`, `axiom` or `native_decide`. Axioms used: at most `propext`, `Classical.choice` and `Quot.sound`.

## 9. Limitations

- **The concurrency model is abstract only.** R2 and VIS are definitions or hypotheses. The Lean system model `SysReach` is serial: one commit in flight. Group commit and pipelined logs are not mechanised.
- **Resource exhaustion (P7), read errors and misdirected writes (P11) are not modelled.** The address space is unbounded.
- **Mechanisms are toys.** CoW is two-slot whole-state rewrite (no sharing); the redo log logs whole states. They isolate publication, ordering and recovery. They say nothing about cost.
- **Checksums are not modelled.** Integrity (O5) is a definition only. No collision bound is, or can be, proved in the model.
- **Durability is value-level.** "Successor" means `Committed`. An index-level form needs a ghost history.
- **Proofs are about the model only.** No claim is made about physical durability or about any real device or file system. The failure-model taxonomy is from background knowledge, and its correspondence to real devices is [Known, UNVERIFIED]. It should be checked by the prior-art track against primary sources, for example studies of crash-consistency bugs and silent data corruption.

## 10. Unresolved questions

1. Are HA-FLUSH + HA-CRASH the weakest hypotheses under which some mechanism meets `Correct`? Plausibly not: FM-T with a double root and checksums should suffice given a collision bound.
2. Formal independence of SC-1 … SC-7.
3. A concurrent `SysReach` with R2 and VIS, and a pipelined-log mechanism proved against it.
4. C-4.3 instantiation: is C-4.3's state (including `Alloc` and installed code) a finite object with a canonical block encoding? Does exactly-once (O9) follow from existing C-4.3 labels?
5. A CoW tree with structural sharing proved against O1–O4′, and its reclamation discipline.
6. Space: what a foundation must say when a commit fails for lack of space (a new failure label, outside `Admissible`?).

## 11. Criteria for proceeding

The persistence track can hand a contract to candidate work when:

- (i) `Correct` (or a successor) is accepted after adversarial review;
- (ii) at least one candidate's `T` is instantiated and `sys_valid` is applied to it;
- (iii) O1–O4′ are discharged by at least one sharing mechanism;
- (iv) the prior-art track has verified the failure-model taxonomy against primary sources.
