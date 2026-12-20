# Phase 2 report: preserving memory-based structures through I/O

*2026-12-20. Answers the directive in [`DIRECTIVE.md`](DIRECTIVE.md). Sources:*
- *WP reports: [`WP1-WP2.md`](WP1-WP2.md), [`WP3-WP4.md`](WP3-WP4.md), [`WP5-fdb-analysis.md`](WP5-fdb-analysis.md), [`WP5-WP6-lean.md`](WP5-WP6-lean.md);*
- *the independent statement audit [`AUDIT.md`](AUDIT.md);*
- *Lean in `formal/lean/Quintessence/Phase2/` (6 files, about 100 theorems).*

*Every Lean file checks with 0 errors and contains no `sorry`, `admit`, user `axiom` or `native_decide`. Axioms are a subset of {propext, Classical.choice, Quot.sound}; the orchestrator re-ran the three `Axioms*.lean` files. The modules are not yet in the default build target (`Quintessence.lean` is unchanged).*

**Labels:** [MC] the Lean states it · [MC*] the Lean states it, with a caveat the audit requires repeating · [IA] informal argument · [Lit] cited, not proved.

## 1. Answers to the four questions

### Q1. What is the minimum information needed to preserve and reconstruct a memory-based structure?

- **The minimum is its observational-equivalence class (the Myhill–Nerode class)** [MC*].
  - An encoding can be faithfully reconstructed exactly when equal codes imply equal future observations (`faithful_iff_refines`).
  - The class itself is faithful and factors through every faithful encoding (`minimum_information`).
  - Merging two inequivalent states leaves no faithful decoder (`coarser_not_faithful`).
- **Caveats:**
  - "Minimum" is meant in the order of the partitions encodings induce, and relative to what is observable.
  - For flat memory, where every cell is visible, the minimum is the whole reachable content.
  - The minimum is smaller than the raw state only when part of the state is unobservable. `parity_separation` gives infinitely many raw states that need one bit.
- **Snapshot, operation log, and checkpoint plus suffix log all reconstruct the same behaviour, for any cut point** (`schemes_agree`, `checkpoint_faithful`) [MC]. They differ in size and cost, not in meaning.
- **Faithfulness alone does not preserve invariants on hidden state** (`faithful_not_preserves_inv`) [MC]. A decoder into reachable states does preserve them (`sufficiency_inv`) [MC].

### Q2. Can semantics, invariants and guarantees be kept under bounded memory, I/O limits and partial failure?

**Partial failure: yes, for meaning** [MC*].
- **Every memory machine has a mechanism that meets F-010's contract** (`memCow_correct`, `memRedo_correct`). The caveats:
  - the whole state is one unbounded block written atomically;
  - it relies on the honest-flush and crash-subset hypotheses (HA-FLUSH, HA-CRASH).
- **After any crash and any number of interrupted recoveries, the recovered state is `run h init`,** where h is a committed history that extends every acknowledged one (`ack_prefix`, with `sys_to_hist`). The audit notes that the crash case of `ack_prefix` holds largely by construction, so `sys_to_hist` carries the content.
- **Invariants and faithfulness survive recovery** (`recovered_inv`, `recovered_faithful`) [MC].

**Bounded memory: yes, for meaning** [MC*].
- **Paged memory returns exactly what flat memory returns** (`paging_correct`, `Client.client_same`). This holds:
  - for every deterministic, state-based demand-paging eviction policy that evicts one victim when full;
  - for every frame count k.

  So the logical memory need not reside in RAM. Ghost-list policies, Belady's optimal policy, prefetching and pinning are outside the statement.
- **Paging combined with crashes needs the write-ahead-log rule.**
  - With one frame, every policy writes back an uncommitted page, and a crash then leaves a mixed store (`steal_breaks_atomicity`, a single instance).
  - The WAL rule plus undo and force restores atomicity and acknowledged durability (`wal_contract`). That result is in an abstract single-transaction model, linked to F-010 only through its abstract contract.
- **Paging, durability and the key-value store are not composed in one theorem.**

**Cost guarantees: not preserved in general** [MC* instances, Lit].
- Identical semantics can carry different I/O cost (`semantics_same_cost_differs`, LRU vs MRU, 9 vs 6 I/Os). These are checked instances at k = 2 and 3, not general bounds.
- General bounds are cited, not proved: Aggarwal–Vitter, Sleator–Tarjan, Belady.

**Limits no encoding can overcome** (`lostWrites_operational`, `corrupt_operational`) [MC*].
- These are lost writes and unbounded corruption.
- They are operational limits, not representational ones. The "every encoding" generality comes for free, because the fault models are total adversaries.
- Nothing is shown for bounded or probabilistic fault models.

### Q3. Starting from FoundationDB's ordered transactional key-value store: what does it satisfy, and what can't it?

**Satisfied, within the model** [MC*]:
- **Representation.** Paged memory on the key-value store observes exactly what flat memory observes (`paged_refines`).
- **Serializable commit order** (`kv_serial`, `commit_reads_current`).
- **Atomic publication of a state of any size, using only one-write transactions:** stage the new version, then flip one root (`publish_atomic`, `publish_no_mix`). This makes size limits an implementation limitation. The caveats:
  - the transactions run back to back;
  - there is one publisher, and the root flip is blind;
  - the new version's pages are fresh;
  - there is no garbage collection;
  - the cap counts writes, not bytes.
- **Read-only snapshots** never abort and see a committed prefix (`readonly_commit`, `snapshot_is_prefix`).
- **Every in-limit abort has a conflicting later commit** (`abort_witness`). This is not a liveness theorem, and its transfer to real FoundationDB is doubtful.

**Not modelled.** FoundationDB's:
- range reads and phantoms;
- read-your-writes;
- 5 s window;
- byte limits;
- durability;
- multiple resolvers.

**Desk classification of the 37 failures on the bare core from H-021** (`WP5-fdb-analysis.md`) [IA]:

| Class | Failures |
|---|---|
| Representational | 0 |
| Computational (cost) | 33 |
| Implementation | 1 |
| Operational, by spec | 1 (circular: FoundationDB's own versionstamp item) |

- Two were moved to efficient when bucket-local conflicts were ruled acceptable.
- Time, randomness and secrets are environment inputs, not store deficiencies.
- Write availability under a network partition is operational. No single strictly serializable store provides it [Lit].

### Q4. Additional essences, only where a real deficiency is demonstrated

- **For meaning: none is demonstrated.** Every failure on the base was computational, implementation-level or environmental [IA]. The Lean shows that the base reaches every final state an essence history reaches, by a serial plain execution (`cost_only`) [MC*].
- **What `cost_only` does not show.** The audit rates it **overclaimed** as a statement of "cost-only because of algebra":
  - it never uses commutativity, and would hold for any deterministic server-side operation;
  - its expanded log is not what a concurrent plain client would run.

  The essences therefore must **not** be described as proved cost-only because of their algebra.
- **For cost, two established structures earn their place** [MC]:
  - **Commutative merge** (a commutative monoid action, or semilattice join).
    - Any order of merges gives the same store (`merges_perm`, `merge_txns_any_order`). That is why concurrent blind merges can safely skip the conflict.
    - Two concurrent merges both commit where the plain read-then-write expansion aborts one (`merge_vs_expanded_abort`).
    - A semilattice retry immediately after the first application is idempotent (`retry_idempotent`). Addition is not idempotent (`add_retry_not_idempotent`).
  - **Commit stamp** (an order embedding of commit order).
    - Stamps are injective and monotone, and stamped keys never collide (`stamp_injective`, `stamped_keys_distinct`).
    - Versioned reads by stamp give the committed prefix (`mv_snapshot`), so long snapshots reduce to stamps plus versioned keys. The window and garbage collection are not formalised.
  - Both match features FoundationDB already has: atomic operations and versionstamps [Lit]. The H-021 mappers proposed both without being told FoundationDB's feature list.
- **A proven remaining gap: dense numbering.** No function of a stamp alone gives its dense rank (`rank_not_local`). Fetch-and-add outputs depend on order (`faa_order_dependent`), and evaluating them at a shared snapshot matches no serial order (`faa_snapshot_not_serializable`) [MC]. This is a computational gap that neither essence closes.
- **Not admitted:** guarded add, server-side pointer chase, clock, coin, and multi-key non-commutative aggregates (the 4-item residue).

## 2. The diagram, as a hypothesis (verdicts from the Lean, per the audit)

| Hypothesis | Verdict |
|---|---|
| **D1.** Memory is the right middle layer | **Not decided.** Memory is sufficient, but the WP1/WP2 machine is any deterministic state machine. Preserving derived structures directly is equally faithful. |
| **D2.** Preserve and Reconstruct are the only interfaces | **Refuted as stated, and refined.** Meaning needs one encode/decode pair, but bounded RAM adds a page interface plus a WAL ordering obligation. These are not composed in one theorem. |
| **D3.** Derived structures depend only on the memory abstraction | **Supported for meaning** (`client_same`). **Refuted for cost** by one instance (9 vs 6 I/Os). The layering leaks for cost, not for meaning. |
| **D4.** Durability, locality and recovery belong to one generic layer | **Half supported.** Durability and recovery are generic in the Lean. Locality being structure-specific is **not** shown, and Sleator–Tarjan's competitive-paging result points the other way [Lit]. |

A revised picture consistent with the Lean [IA]:
- derived structures over a state machine;
- **preserve** the observational class, by snapshot, log, or checkpoint plus log;
- **page** with any demand policy;
- **order write-back after the log** (the WAL rule);
- **recover** to a committed prefix.

The ordered transactional key-value store implements the storage side. Commutative merge and commit stamp are optional cost refinements.

## 3. Smallest sufficient family found

[IA, resting on the MC* results above]

- **For meaning, under honest failures:**
  1. An ordered transactional key-value store, or any atomic-commit store meeting F-010's contract.
  2. Demand paging with write-back.
  3. The WAL ordering rule.
  4. Checkpoint plus log preservation of the observational class.

  These are all established mechanisms. No new essence is needed.
- **For cost:** add commutative merge and commit stamp. Dense numbering stays a recorded gap.
- **Not reachable by any storage family:**
  - lost writes and unbounded corruption (operational);
  - partition availability (operational);
  - time, randomness and secrets (environmental).

## 4. What this phase does not show

- No **composed theorem** covering paging + WAL + device model + key-value store together.
- No **general cost bounds**: only instances.
- No **liveness or progress** theorem over infinite executions.
- No **realistic fault models**: bounded corruption, probabilistic faults.
- No **range reads, phantoms or byte limits** in the key-value model.
- No **multi-publisher arbitration** or **garbage collection** for publication.
- **Not independent.** The H-021 classification is a desk analysis of items that were already disclosed, so its counts are [IA].

## 5. Corrections made during the phase

- `cost_only` was described to the user as proving the essences never change committed meaning. The audit rated it overclaimed. The supported reading is in Q4.
- "Locality is structure-specific" was suggested to the user after WP3/WP4. It is withdrawn: the Lean does not show it (D4).
