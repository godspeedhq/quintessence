# Phase 2, WP5–WP6 (Lean): the ordered transactional KV, and the cost essences M and S

*2026-12-20. Lean 4.36 core only. No Mathlib, `sorry`, `admit`, user `axiom` or `native_decide`. This note covers the Lean targets in `WP5-fdb-analysis.md` §4 (L-B1–L-B3, L-M1–L-M5, L-S1–L-S4) and the WP6 "cost-only" theorem.*

Files:
- `formal/lean/Quintessence/Phase2/OrderedKV.lean` (WP5)
- `formal/lean/Quintessence/Phase2/Essences.lean` (WP6)
- `formal/lean/Quintessence/Phase2/AxiomsWP56.lean` (axiom audit)

Both files import only `Phase2/Memory.lean`; they reuse `MemM`, `run`, `run_eq_foldl` and `Reachable`. Neither imports `Failure.lean`, `Paging.lean` or `AxiomsWP34.lean`. `Quintessence.lean` is not edited.

## Models (established structures)

| Model | Definition | Established notion |
|---|---|---|
| `OrderedKV.Store K V` | `K → Option V`. Keys need only `DecidableEq`: no statement here uses the key order | finite map / KV store |
| `Txn` | read version `rv`, read set, write set `List (K × Option V)` | OCC transaction |
| `DB` | the committed log in commit order. `stateAt v` is the fold of the first `v` write sets; `current` is the fold of all of them | MVCC versions; event sourcing |
| `commit cap db t` | Read-only: succeeds and changes nothing. Otherwise it commits iff `|writes| ≤ cap`, `rv ≤ |log|`, and no transaction committed after `rv` wrote a key in the read set | backward validation (Kung–Robinson OCC), size limit as a parameter |
| `kvM K V cap`, `storeM K V` | the transactional store and the plain store as `MemM`s | memory machine (WP1) |
| `flatM`, `pagedM` | flat memory `Nat → Val`; memory in pages of size `P` (key `a / P`, offset `a % P`), one read-modify-write transaction per word write | paged memory on a KV store |
| `IKey`, `Cell`, `resolve` | a root key holding a version pointer, and page keys indexed by (version, index); readers follow the root | shadow paging / indirection with an atomic root flip |
| `Essences.mergeAt act` | blind merge `s k := act (s k) a`, where `act` is a `CommAct` (`act (act v a) b = act (act v b) a`), optionally an `IdemAct` | commutative monoid action / join-semilattice (CRDT update algebras) |
| `StrictMonoN σ`, `versionStamp` | stamps are a strictly monotone `ℕ → ℕ` of the commit position. `versionStamp` advances by arbitrary positive gaps | order embedding of commit order (FoundationDB commit versions) |
| `mvRead σ b` | replays only the versions whose stamp is `≤ b` | MVCC read rule "latest version with stamp ≤ s" (Bernstein–Goodman) |
| `EOp`, `ETxn`, `valid`, `runLog` | an OCC store whose operations are `set`, blind `merge`, and `stampSet f v` (write at key `f stamp`). Merges and stamped sets register writes but no reads | FoundationDB atomic ops and versionstamped keys, abstractly |
| `expandOp` / `expandTxn` / `expandLog` | A merge becomes get-then-set: its key joins the read set and the value is computed from the snapshot. A stamped set becomes a set at the commit counter value | the plain-B client emulation |

## Theorem table

Every theorem is labelled **MC**: machine-checked, 0 errors. Axioms are as `#print axioms` reports them in `AxiomsWP56.lean`. No theorem uses `Classical.choice`.

### WP5 (`OrderedKV.lean`)

| Name | Statement in words | Label | Axioms |
|---|---|---|---|
| `stateOf_eq_run` | the state of any committed log is the plain store machine `storeM` run on its write sets in commit order | MC | none |
| `kv_serial` | **(1) serial semantics:** any run of `kvM` only appends to the log, and the current state equals `storeM` run on the appended write sets, in commit order | MC | propext, Quot.sound |
| `kv_serial_init` | the same, from the empty database | MC | (not printed; same proof base) |
| `commit_reads_current` | a validated transaction's reads at `rv` equal the values at its commit point, so commit order is a serialization order | MC | propext, Quot.sound |
| `paged_refines` | **(2) refinement:** paged memory on the KV store (any page size `P`, any `cap ≥ 1`) decodes, after every op list, to exactly the flat memory's state; reads return the last committed write | MC | propext, Quot.sound |
| `paged_refines_init` | the same, as equality of `obs` after `run` from the initial states | MC | propext, Quot.sound |
| `stage_invisible` | **(3) store level, any interleaving:** if the root does not point to `v'`, writes that touch only version-`v'` pages leave what readers see unchanged, on any store | MC | propext, Quot.sound |
| `publish_new` | staging all pages of a fresh `v'` and then flipping the root makes readers see exactly the new state | MC | propext, Quot.sound |
| `publish_atomic` | **(3) L-B1, indirection publication:** for a state `xs` of any length, there is one blind transaction per page plus one root-flip transaction. Each has exactly 1 write, so each fits any `cap ≥ 1`. All of them commit. A reader at every intermediate version sees the old state, and a reader at the final version sees `xs` | MC | propext, Quot.sound |
| `publish_no_mix` | corollary: at every version from the start of publication to its end, a reader sees the old state or the new one, never a mix | MC | propext, Quot.sound |
| `readonly_commit` | **(4) L-B2:** a read-only transaction commits, never aborts, and leaves the database unchanged, so it aborts nobody | MC | none |
| `snapshot_is_prefix` | what a read at version `v` sees is `storeM` run on the committed prefix of length `v` | MC | none |
| `snapshot_reachable` | that snapshot is a reachable state of the serial store (consistency) | MC | none |
| `stateAt_stable` | MVCC stability: no later run changes the state at an already committed version | MC | propext, Quot.sound |
| `abort_witness` | **(5) L-B3:** if a transaction within the size limit, with `rv ≤ |log|`, aborts, then some transaction committed after `rv` wrote a key it read. Every abort witnesses a commit | MC | propext, Quot.sound |
| `commit_blind`, `run_blind` | blind (no-read), non-empty, in-limit transactions always commit, and a run of them appends exactly them | MC | propext, Quot.sound |
| `readMem_after`, `paged_commits`, `stage_get`, `resolve_congr` | supporting lemmas | MC | — |

### WP6 (`Essences.lean`)

| Name | Statement in words | Label | Axioms |
|---|---|---|---|
| `foldl_perm` | fold permutation invariance: for a right-commutative step, permuted lists fold to the same value | MC | none |
| `merges_perm` | **L-M1 / (a):** any permutation of a multiset of commutative merges gives the same store | MC | propext, Quot.sound |
| `merge_txns_any_order` | **L-M2 / (b):** for transactions made only of blind merges, every serialization order (any permutation of the transactions) gives the same final store | MC | propext, Quot.sound |
| `mergeM_perm` | the same, stated for the merge store as a `MemM` (`run`) | MC | propext, Quot.sound |
| `merge_eq_get_set` | **L-M3 / (c), store level:** in a serial execution, a merge equals get-then-set | MC | propext, Quot.sound |
| `retry_idempotent` | **L-M4 / (d):** for a commutative, idempotent action (a semilattice), applying a merge-only transaction twice equals applying it once | MC | propext, Quot.sound |
| `add_retry_not_idempotent` | **L-M4, limit:** for `+` on `ℕ`, a retried merge double-applies | MC | none |
| `add_comm_act`, `max_comm_act`, `max_idem_act` | instances: `+` is a commutative action; `max` is a commutative, idempotent action | MC | — |
| `faa_order_dependent` | **L-M5 / (e):** fetch-and-add (a merge whose old value is returned) gives the same final state in both orders, but `T1`'s output is 0 or 2 depending on the order | MC | Quot.sound |
| `faa_snapshot_not_serializable` | **L-M5:** if two fetch-and-adds were evaluated at a shared snapshot without a conflict, their outputs `(0,0)` would match neither serial order (`(0,1)` or `(2,0)`). So a merge with output cannot be conflict-free unless the store evaluates it at the serialization point | MC | none |
| `stamp_injective`, `stamp_lt_iff`, `stamp_le_iff` | **L-S1:** stamps are injective, and strictly monotone and order-reflecting in commit order | MC | none |
| `versionStamp_strictMono` | commit versions that advance by arbitrary positive gaps are a valid stamp; they need not be dense | MC | propext, Quot.sound |
| `stamped_keys_distinct` | **L-S2:** if the key constructor is injective in the stamp, keys built from distinct transactions' stamps are distinct | MC | none |
| `appendAll_get` | **L-S2, no lost append:** after committing any list of stamped appends, none of which reads anything, every entry is present under its own stamped key | MC | propext, Quot.sound |
| `mv_snapshot` | **L-S3:** the stamp-bounded MVCC read at `σ j` equals the state after the committed prefix ending at transaction `j`, so a pinned snapshot reduces to stamps | MC | propext, Quot.sound |
| `rank_dense` | **L-S4:** the dense rank of `σ j` among the first `n > j` stamps, defined as the count of stamps `≤ σ j`, is `j + 1` | MC | none |
| `rank_not_local` | **L-S4, density gap:** no function of a stamp's value alone gives the dense rank for every stamp assignment. The rank depends on the earlier stamps, which are fixed only once the prefix has committed | MC | propext, Quot.sound |
| `expandTxn_same` | serial transparency: expanding a transaction against the state it is applied to (merges to get-then-set, stamped sets to sets) leaves its effect unchanged | MC | propext, Quot.sound |
| `essence_valid_of_expanded_valid` | **essences only remove aborts:** if the plain expansion validates, the essence transaction validates | MC | propext |
| `expanded_commit_transparent` | **OCC transparency:** if the plain client transaction validates (merges expanded against its read snapshot, stamped keys at commit counter value `st`), then the essence transaction validates, and both have the same effect at the commit point | MC | propext, Quot.sound |
| `cost_only` | **Main cost-only theorem.** For every committed log with essences, `expandLog` produces a log of plain, set-only transactions with three properties. (i) It is a valid serial execution of the base store: each transaction validates against its predecessors (`SerialOK`). (ii) It contains no merges or stamps. (iii) It has the same final state | MC | propext, Quot.sound |
| `merge_vs_expanded_abort` | the abort sets really differ. Two concurrent blind merges on one key (same `rv`) both validate. The plain expansion of the second fails validation, because its get conflicts with the first merge | MC | propext |

## Taxonomy classification each result supports

| Result | Supports |
|---|---|
| `kv_serial`, `stateOf_eq_run`, `commit_reads_current` | B is a memory machine whose meaning is the serial fold of committed write sets. **No representational limitation** of the store itself (Q1, Q3) |
| `paged_refines` | Q1 formally: arbitrary flat memory, hence any memory-based structure, is representable on B with exact observations. **Representational: adequate** |
| `publish_atomic`, `publish_no_mix`, `stage_invisible` | Q2: the per-transaction size limit does not block atomic publication of a state of any size. The size limit is an **implementation** limitation (the BI-2 / V4-C1 / V5-C8 pattern) |
| `readonly_commit`, `snapshot_is_prefix`, `stateAt_stable` | Q6 / R-2: consistent reads never abort and disturb no writer. **Operationally adequate.** The window limit is not modelled (see below), so it stays implementation-class by argument |
| `abort_witness` | Q19 / R-6: optimistic validation is **lock-free** at transaction granularity. It is not shown to be wait-free |
| `merges_perm`, `merge_txns_any_order`, `retry_idempotent`, `merge_vs_expanded_abort` | Q9: what M removes is conflicts, that is, aborts. That is a **computational** gain, not a semantic one |
| `faa_order_dependent`, `faa_snapshot_not_serializable` | the boundary of M. A merge with output (D, fetch-and-add) cannot be conflict-free on snapshot evaluation, so D is not an instance of plain M. Q11 stays a **computational** gap with a serialization point |
| `mv_snapshot` | P reduces to S plus layered versioned keys, so P remedies an **implementation** limit (the MVCC window) |
| `rank_dense`, `rank_not_local` | S and D are formally separated: a dense number is a function of the whole committed prefix, not of the stamp. This supports R-1: D is computational |
| `cost_only`, `expanded_commit_transparent`, `essence_valid_of_expanded_valid` | **M and S are cost essences.** They never change committed meaning, only the abort set. Admitting B + {M, S} does not contradict "B suffices for meaning". Under the README's admission rule (operational deficiency only), neither is an operational essence |

## What is NOT shown

- **No key order.** Keys need only decidable equality. Ordered range reads, range conflicts (phantom protection) and the 10 KB key / 100 KB value limits are not modelled.
- **No time limit or MVCC window.** The 5 s limit is not modelled; the history is unbounded. Its implementation classification for long reads rests on `mv_snapshot` plus the informal argument in WP5 §2 (Q6).
- **No durability or crashes.** That is WP3. This model's log is always the committed prefix.
- **Publication, at the DB level, runs the publication transactions back to back.** Interleaving with foreign writers is covered only at the store level (`stage_invisible` quantifies over every store whose root does not point to `v'`). Other limits:
  - The root flip is blind, so two concurrent publishers are not arbitrated. A flip that reads the root would be validated by the same OCC rule, but this is not proved.
  - Freshness of `v'` is a hypothesis.
  - Garbage collection of old versions is not modelled.
  - The per-writer status variant L-B4 is not formalized.
- **Paged refinement is for a serial client** (`rv` = current version). Concurrent writers to the same page would conflict and abort. That is fine, but no theorem states it.
- **Lock-freedom is per abort.** It is shown as "every abort witnesses a later commit". There is no liveness theorem over infinite executions and no wait-freedom.
- **Stamps in the cost-only theorem.** The plain expansion writes at the commit counter value `st`. A plain-B client can learn `st` only by reading a shared counter, which is a conflicting hot spot. That emulation, and its conflicts, are not formalized; only the analogous merge case (`merge_vs_expanded_abort`) is. `expanded_commit_transparent` takes `st` as given.
- **Read results inside essence transactions are not modelled.** `cost_only` equates final states (and, by the same induction, every prefix state), not per-transaction read outputs. The fetch-and-add theorems are separate.
- **The `Essences` OCC model has no size cap.** `OrderedKV` has one.
- **No cost model.** There are no abort probabilities, throughput or round-trip counts. The "computational" classifications rest on abort-set differences, not on a cost theorem.
- **Not formalized:** G+ (escrow), F (pointer chase), the residual multi-key aggregates (Q13), and FoundationDB's actual semantics. Every FoundationDB correspondence is [Lit], as in the WP5 analysis.

## Checking

Each file was checked alone with `scripts/leancheck.ps1 -CapMB 8000` under `formal/lean/.leanlock`. During iteration, a scratch copy of the script that prints the full diagnostic output was used. It has the same watchdog and lock.

| File | Errors | Peak MB | Time |
|---|---|---|---|
| `Phase2/OrderedKV.lean` | 0 | 236 | 3 s |
| `Phase2/Essences.lean` | 0 | 300 | 4 s |
| `Phase2/AxiomsWP56.lean` | 0 | 234 | 3 s |

- **Errors during iteration.** Error counts went 15 → 2 → 0 for `OrderedKV` and 15 → 0 for `Essences`. Peaks stayed at or below 301 MB, and nothing was killed.
- **Builds.** `AxiomsWP56` needed `.olean`s, so `lake build Quintessence.Phase2.OrderedKV` and `lake build Quintessence.Phase2.Essences` were run one module at a time, under the lock. Both succeeded.
- **Warnings that remain:**
  - deprecation of `if_pos` / `if_neg` in 4.36 (the hint suggests `ite_eq_left` / `ite_eq_right`);
  - `unusedSectionVars`, for `[DecidableEq K]` on `mergeKeys_cons`;
  - some unused-simp-argument lint.
- **Forbidden tokens.** A grep for `sorry|admit|axiom|native_decide` over `OrderedKV.lean` and `Essences.lean` finds nothing. `AxiomsWP56.lean` contains only `#print axioms`.
