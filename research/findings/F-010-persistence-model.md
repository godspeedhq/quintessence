# F-010: A candidate-neutral, machine-checked model of persistence, atomic publication, crash recovery and durability

**Status:** Finding. Lean 4.36 core: no Mathlib, `sorry`, `admit`, user `axiom` or `native_decide`.
**Code:** `formal/lean/Quintessence/Persistence/` (7 files), imported from `formal/lean/Quintessence.lean`. Axioms are audited in `formal/lean/Audit.lean` (40 lines under `-- F-010`).
**Analysis:** `research/stages/stage-02-persistence.md`.
**Subject:** candidate-neutral. No foundational candidate is instantiated.
**Date:** 2026-12-10.

## Verdict

The persistence question splits cleanly. **The abstract model** fixes which states may exist (committed histories of admissible, validity-preserving transitions) and which state recovery may return. **A storage contract** (`Correct`, seven clauses) is the only interface to storage. For *any* backend satisfying it, the following is machine-checked:

- every recovered state is a committed state, and so valid;
- acknowledged commits are never lost;
- recovery may be interrupted any number of times;
- the set of reachable abstract states is exactly the set of committed states, whatever the backend or failure model.

Two mechanisms, shadow-root copy-on-write and a write-ahead redo log, satisfy the contract under two explicit hardware hypotheses (HA-FLUSH, HA-CRASH).

The negative results:

- dropping each key hypothesis or design element breaks the contract, with a concrete counterexample;
- under lost writes, or unbounded corruption, **no** mechanism can meet the contract;
- the illustrative atomicity contract `Recover(Crash(Commit(S₀,S₁))) ∈ {S₀,S₁}` does **not** imply acknowledged durability.

## 1. Theorems (namespace `Quintessence.Persistence`)

### Abstract model (`Abstract.lean`)

| Claim | Lean | Class |
|---|---|---|
| (a) Invariant preservation along committed histories | `TSys.chain_valid`, `TSys.committed_valid` | MC |
| `Spec.InvInductive ⇒ Preserves` (bridge to the repository's `Spec`) | `ofSpec_preserves` | MC |
| (c, abstract) Atomicity does not imply acknowledged durability | `atomic_not_durable` | CEx-MC |
| The atomic + durable contract is satisfiable | `contract_satisfiable` | MC |
| Durable-prefix recovery reduces to `{S, S′}` in the serial case | `prefixRecovery_serial` | MC |

### Device and failure models (`Device.lean`)

| Claim | Lean | Class |
|---|---|---|
| The crash anatomy of any flush-separated program: a crash leaves `i` completed epochs plus some writes from epoch `i+1`; a crash after `j` epochs were issued has `i ≥ j` (under HA-FLUSH, HA-CRASH) | `crash_epochs` | MC |
| A completed epoch program ends quiescent at `durAfter` | `exec_epochs` | MC |
| FM-R and FM-O satisfy HA-FLUSH and HA-CRASH | `fmReorder_honest`, `fmReorder_subset`, `fmOrdered_honest`, `fmOrdered_subset` | MC |

### Contract and system theorems (`Contract.lean`)

| Claim | Lean | Class |
|---|---|---|
| (d) Interrupted recovery preserves the recovered state | `interrupted_preserves` | MC |
| (d) Recovery eventually yields a clean image denoting the same state | `recovery_completes` | MC |
| A crash at step `k` of a commit, then any number of interrupted recoveries, ends at `S` or `S′`, and at `S′` if `k ≥ ackAt` | `crash_event` | MC |
| System safety: every reachable configuration is clean, recovers to the current state, and that state is committed | `sys_safe` | MC |
| No crash ever exposes an invalid state | `sys_valid` | MC |
| (c) Acknowledged durability at system level: everything reachable after an ack is a committed successor of the acknowledged state | `sys_ack_durable` | MC |
| Lost writes (FM-L): **no** mechanism is ack-durable for a state-changing commit | `lostFlush_no_durability` | MC (impossibility) |
| Unbounded corruption (FM-C): **no** mechanism is atomic if some image denotes a third state | `corrupt_no_atomicity` | MC (impossibility) |

### Mechanism 1: shadow-root CoW (`ShadowRoot.lean`)

| Claim | Lean | Class |
|---|---|---|
| (b), (e) CoW satisfies `Correct` under HA-FLUSH + HA-CRASH | `cow_correct` (via `cow_crash`) | MC |
| Without the data/root barrier, under FM-R: not atomic; recovery returns a stale state `[7]`, never committed | `cowNB_not_atomic` | CEx-MC |
| The same barrier-free program **is** atomic under FM-O | `cowNB_atomic_ordered` | MC |
| (c, concrete) Ack before the final flush: atomic but not durable | `cowEarly_atomic`, `cowEarly_not_durable` | MC + CEx-MC |
| Torn root block (FM-T): not atomic | `cow_torn_not_atomic` | CEx-MC |

### Mechanism 2: redo log (`RedoLog.lean`)

| Claim | Lean | Class |
|---|---|---|
| (b), (d), (e) The redo log satisfies `Correct`, including repair (replay + truncate) safety | `redo_correct` (via `redo_crash`, `ckpt_crash`, `ckpt_complete`, `redoRepair_cases`) | MC |
| The redo log acknowledges strictly before its program ends | `redo_ack_early` | MC |
| Without the log/header barrier, under FM-R: not atomic (replays a stale log) | `redoNB_not_atomic` | CEx-MC |
| In-place update of a two-page state with a barrier after every write: not atomic, under FM-O and under FM-R | `inPlace_not_atomic_ordered`, `inPlace_not_atomic` | CEx-MC |

### Obligations (`Obligations.lean`)

| Claim | Lean | Class |
|---|---|---|
| O1 snapshot consistency, O2 sharing, O4 safe reclamation, O4′ durable root live, O5 integrity | `SnapshotFrame`, `SharingCorrect`, `SafeReclaim`, `DurableRootLive`, `Integrity` | Def |
| Fresh writes, or any crash-subset of them, preserve every live root | `fresh_preserves_live` | MC |
| O3 branch isolation from O1 + O2 | `isolation_of_fresh` | MC |
| Reuse of reclaimed blocks preserves every live root | `reuse_safe` | MC |
| O7 For any correct backend, reachable abstract states = committed states | `reachable_iff_committed` | MC |
| O7 Two correct backends (different failure models and block types) reach the same abstract states | `backend_independent` | MC |

## 2. Axiom audit

Run `lake env lean Audit.lean` (2026-12-10; full build of 176 jobs succeeded):

- **No axioms:** `chain_valid`, `committed_valid`, `atomic_not_durable`, `contract_satisfiable`, `fmOrdered_subset`, `interrupted_preserves`, `recovery_completes`, `crash_event`, `sys_safe`, `sys_valid`, `sys_ack_durable`, `corrupt_no_atomicity`, `exec_exists`, `reachable_iff_committed`, `backend_independent`.
- **`propext` only:** `ofSpec_preserves`, `exec_epochs`, `crash_idle`, `redo_ack_early`, `inPlace_not_atomic_ordered`, `fresh_preserves_live`, `isolation_of_fresh`, `reuse_safe`.
- **`propext`, `Quot.sound`:** `prefixRecovery_serial`, `applyW_single`, `crash_epochs`, `lostFlush_no_durability`, `readAt_writesAt`, `cowNB_not_atomic`, `cowNB_atomic_ordered`, `cowEarly_not_durable`, `cow_torn_not_atomic`, `ckpt_crash`, `redo_crash`, `redo_correct`, `redoNB_not_atomic`, `inPlace_not_atomic`.
- **`propext`, `Classical.choice`, `Quot.sound`:** `cow_crash`, `cow_correct`, `cowEarly_atomic`.

The concrete counterexamples are closed by kernel `rfl` evaluation of `recover` on explicit images.

## 3. Assumptions, all explicit

- **HA-FLUSH** `HonestFlush fm`: a completed flush makes every pending write durable. *Hypothesis* of `cow_correct` and `redo_correct`.
- **HA-CRASH** `CrashSubset fm`: a crash leaves the durable image overwritten by some writes drawn from the pending ones, in any subset, order or repetition. No torn block, no invented value, no rollback. *Hypothesis* of `cow_correct` and `redo_correct`.
- **`FlushCanSucceed fm`**: the honest flush outcome is possible. *Hypothesis* of `reachable_iff_committed` only.
- **Model assumptions (P10)**, built into the definitions:
  - the atomic unit is one block;
  - one fail-stop process;
  - reads are exact;
  - the address space is unbounded;
  - a rejected commit issues no writes;
  - recovery's abstraction is a deterministic function of the image;
  - the system model is serial (one commit in flight).
- **No claim of physical durability.** Every positive theorem holds *of the model*, for every failure model satisfying the stated hypotheses. Whether any device satisfies them is outside the model.

## 4. What is NOT established

1. **Concurrency.** Durable-prefix recovery (R2) and visibility-follows-durability (VIS) are a definition and a hypothesis. The Lean system model is serial.
2. **Minimality of the contract.** Each clause is shown to exclude a bad behaviour only informally. Their independence is not proved. HA-FLUSH + HA-CRASH are not shown to be the weakest sufficient hypotheses.
3. **Torn writes, bounded corruption and checksums.** The positive results exclude torn writes. Double-root + checksum mitigations are unproved. `Integrity` is a definition with no instance.
4. **Resource exhaustion, read errors, misdirected writes.** Not modelled.
5. **Structural sharing.** O1–O4′ are definitions. No sharing mechanism (CoW tree) is proved to satisfy them. The two-slot CoW rewrites the whole state.
6. **Cost.** Nothing about write or space amplification is proved. The §5 comparison table in the stage document is informal.
7. **Any foundational candidate.** C-4.3 is not instantiated. The C-4.3 remarks (rejected commits need no writes; Inv-NOABA's external meaning depends on VIS) are informal arguments.
8. **Retries and exactly-once.** The commit-id design (stage doc §2.4, O9) is an informal argument.
9. **Index-level durability.** "Successor" is `Committed` at the level of values.
10. **Literature claims.** ARIES, shadow paging, LSM, and real-device failure behaviour are cited from background knowledge, marked [Known, UNVERIFIED], and not verified against primary sources in this session.
