# H-020 mapping: batch B (round 3)

- Batch: B, round 3, 20 items. Withheld V3-C1..V3-C12, inventions V3-I1..V3-I8 (V3-I3 and V3-I8 are pre-registered X).
- Files read: `research/hypotheses/H-020-three-primitives.md` (including Amendments A1 and A2), `validation/disclosed/withheld/challenges-v3.md`, `validation/disclosed/blind-invention/inventions-v3.md`. Nothing else was read.
- Date: 2026-12-19.
- Amendments applied: A1 (durability and storage-integrity requirements dropped before grading; the dropped requirements are listed in `Z-dropped`; grade Z when the core is only such behaviour) and A2 (a `Missing primitive` column for C and G items).
- Conventions used throughout:
  - "P3 heap" means a layer pointer machine laid out in P3 word arrays: a node is a run of words, a pointer is an array index, and allocation is a bump pointer plus a free list. Each pointer dereference or field write costs O(1). So a RAM or pointer-machine algorithm runs at its own bound, with no log factor.
  - The trusted-layer flag is "yes" when the structure's invariants live in layer code that every writer must use.

## Summary

| Id | Name | Lenient | Strict | Primitives | Binding op | Trusted layer | FDB limit bites | Z-dropped | Missing primitive |
|---|---|---|---|---|---|---|---|---|---|
| V3-C1 | Monoid finger tree | E | E | P3 | cons/viewl amortised O(1) under persistence (memoised thunks) | yes | no | none | |
| V3-C2 | Cuckoo filter + victim | E | E | P3 | insert, expected O(1) (deterministic kick choice) | yes | no | none | |
| V3-C3 | Link-cut tree | E | E | P3 | access/splay, amortised O(log n) | yes | rarely (a single splay can touch O(n) words) | none | |
| V3-C4 | Suffix automaton | E | E | P3 | extend, amortised O(1); clone = bulk copy of \|Σ\| words | yes | no | none | |
| V3-C5 | LSM-tree with merge ops and range tombstones | E | E | P1 (+P3 counter) | get/put O(log n); iterator = pinned snapshot | yes | yes: iterator > 5 s (mitigable with layer MVCC, still lenient E) | WAL and crash prefix; sync durability; `Corruption` on checksum; failed-compaction I/O | |
| V3-C6 | Segmented inverted index (NRT) | E | E | P1 + P3 | term query O(\|t\| + \|postings\|) | yes | no (segments written in chunks; commit is one key) | crash → last commit; ignoring a torn `segments_N`; `CorruptIndex` | |
| V3-C7 | ARIES B+-tree, savepoints | E | E | P1 + P2 | point op O(log n); rollback_to O(undone work) | yes | design A yes, design B no | WAL rule, pageLSN redo, CLR idempotence, crash/restart, steal/no-force, nested top actions surviving a crash | |
| V3-C8 | ABD multi-writer register | O | O | — | — | n/a | n/a | none | |
| V3-C9 | Dotted MVR (siblings) | O | O | (P1 per replica) | — | n/a | n/a | none | |
| V3-C10 | MS queue + hazard pointers | O | O | — | — | n/a | n/a | none | |
| V3-C11 | fsyncgate | Z | Z | — | — | n/a | n/a | the whole item: page-cache/device writeback errors, errseq, fsync, crash | |
| V3-C12 | Leases, drift, fencing | G | G | P1 | lease validity and grant rule need a clock | yes | no | durable `next_token` across failover | bounded-drift clock read (see item) |
| V3-I1 | Graceful-Forgetting Ledger | E | E | P3 (+P1 option) | tick, amortised O(boundary crossings); sum_bounds O(log n + k) | yes | yes: an eager big tick; mitigated by the spec's own roll-forward | tick roll-forward and recovery (PO4); append crash atomicity; durable-image no-residue (PO6) | |
| V3-I2 | Twin-Inverse Permutation Store | E | E | P3 | swap O(1); cycle_type/sign/order O(n) | yes | no (sort chunked one swap per txn) | torn-swap recovery (PO2); corruption repair as an environment model; crash-progressive sort | |
| V3-I3 | Preisach Memory Bank | X | X | (P3 + P2) | — | — | — | — | |
| V3-I4 | Equitable Kempe-coloured store | E | E | P3 | kempe BFS O(n+\|E\|) | yes | only for very large graphs (O(n) writes) | none | |
| V3-I5 | Tolerance-chained identity store | E | E | P3 | put O(d·3^d + merge) using a radix trie, not hashing | yes | no | none | |
| V3-I6 | Quantile-contract multiset | E | E | P3 (+P1) | insert/replace O(\|C\| log m) | yes | no | none | |
| V3-I7 | Homotopy-class route store | E | E | P3 | add/remove_puncture O(Σ rep or key sizes) | yes | yes: a mass rekey > 10 MB (mitigable with a shadow keyspace and a pointer flip) | none | |
| V3-I8 | Tiered Retention Composite | X | X | (P3 + P1) | — | — | — | — | |

---

## V3-C1 Monoid-annotated 2-3 finger tree
- **Requirements:**
  - Persistent cons, snoc, viewl and viewr: amortised O(1) under persistent use, worst case O(log n).
  - append O(log min); split O(log min(i, n−i)); measure O(1).
  - The monoid is non-commutative, and shape must not be observable.
  - No crash requirements.
- **Layout:** a P3 heap. Node records are `[tag, cached m, child idx…]`. The lazy middle `mid` is a thunk record `[state, code/args | result idx]`. A version is the index of its root.
- **Costs:**
  - Every Hinze–Paterson step is O(1) word operations.
  - Memoisation means forcing a thunk writes its result word in place. That is deterministic and allowed inside a transaction, so Okasaki's banker's argument carries over unchanged.
  - cons, viewl and the others: amortised O(1), worst case O(log n). append, split and measure: same as the reference.
- **Guarantees:**
  - Persistence: old roots are never mutated, except for thunk memo slots, which are observationally pure.
  - The ⊕-order is kept by the layer code, and shape is invisible because only the layer API is exposed.
- **Space:** O(total nodes allocated). Garbage collection of dead versions is not required by the item.
- **Grade:** E / E. The binding operation is persistent amortised O(1), met through P3 memo slots.

## V3-C2 Cuckoo filter with deletion and victim slot
- **Requirements:**
  - lookup and delete O(b).
  - insert expected O(1) below the load threshold, worst case O(MaxKicks).
  - Space m·b·f bits plus the victim.
  - Identity is the per-bucket multiset. The false-positive and 2b-duplicate bounds must be stated.
  - Eviction uses a *random* slot.
- **Layout:** one P3 array of m·b f-bit fields packed into words, read and written with shifts and masks, plus two words for the victim.
- **Costs:**
  - lookup and delete: two buckets × b fields, so O(b) word operations.
  - insert: O(MaxKicks) worst case.
  - Randomness is not in T3. The named deterministic substitute picks the victim slot as `r(φ, i, step) mod b`, with `r` a fixed hash of the same status as the given h and g. The expected-O(1) analysis already treats h and g as idealised random functions, so it rests on no additional source of randomness.
  - Space: ⌈m·b·f/64⌉ words + O(1), which meets m·b·f bits.
- **Guarantees:**
  - `Full` leaves the state unchanged: the layer checks the victim before writing.
  - No false negatives under contract-respecting deletes holds as in the reference.
  - The FP bound follows from the hash parameters.
- **Grade:** E / E. Caveat: if a grader holds that the kick must be truly random, this becomes G. It does not depend on T3 secrets, so I grade E.

## V3-C3 Link-cut tree
- **Requirements:**
  - link, cut, findroot, path_aggregate, set_value, lca, evert and connected, each amortised O(log n).
  - Non-commutative aggregates kept in both directions, lazy reversal, and stable node names.
- **Layout:** P3 arrays indexed by node 1..n: `left, right, parent/path-parent, revflag, val, aggF, aggB`. Aggregate values are word handles.
- **Costs:**
  - The splay-based access is O(1) word operations per rotation, so the access lemma gives amortised O(log n), exactly the reference bound.
  - evert flips `revflag` and swaps aggF and aggB.
- **Guarantees:** acyclicity comes from the `WouldCreateCycle` check through findroot. Representation is unobservable.
- **FDB:** one operation can splay O(n) nodes in the worst case, which is about 10 MB only for very large n. Negligible.
- **Grade:** E / E.

## V3-C4 Suffix automaton (online)
- **Requirements:**
  - extend amortised O(1) for constant |Σ|, or O(n log|Σ|) with maps.
  - contains, state_of and count O(|u|). Count finalisation O(n).
  - Size bounds: |Q| ≤ 2n−1, |δ| ≤ 3n−4.
- **Layout:**
  - P3 arrays `len, link, firstpos, cnt` per state, plus a |Σ|-word transition row per state.
  - For large Σ, transitions go in P1 keyed `(q, c)` instead.
- **Costs:**
  - A clone is a bulk copy of |Σ| words, O(|Σ|) = O(1) for constant Σ.
  - The suffix-link walk is amortised as in Blumer et al.
  - Finalisation is a counting sort by `len` in P3, O(n).
  - The P1 transition variant costs O(log n) per step, which is lenient-only. The P3 row variant meets the strict bound.
- **Space:** O(|Σ|·n) words with rows, or O(n) with P1 transitions. This is the same as the reference implementations.
- **Grade:** E / E, using the constant-Σ row layout.

## V3-C5 LSM-tree with merge operators and range tombstones
- **Dropped (A1):** WAL and the crash-prefix property, sync durability, checksum `Corruption`, failed-compaction I/O semantics.
- **Remaining requirements:**
  - put, delete, delete_range, merge, atomic write_batch, get.
  - An iterator pinned to a consistent point while later writes proceed (step 7).
  - MergeOperatorFailure surfaced at get. seq numbers that order writes.
  - Cost targets: point lookup over ≤ #L0 + L runs; scan O(#runs + output); write amplification O(T·L); space amplification ≈ 1 + 1/T.
- **Layout (base):**
  - The abstract map lives directly in P1 as `k → v`. A merge computes FullMerge eagerly and stores either v or an error marker `⟂err`.
  - delete_range uses `clear_range`. seq is a P3 counter word. A write batch is one transaction.
  - An iterator is a long read-only snapshot transaction, which T guarantees.
- **Costs:**
  - put, delete, merge (get + set) and get: O(log n + |k| + |v|).
  - delete_range: O(log n).
  - Scan: O(log n + output).
  - All of these meet or beat the reference: an LSM lookup is O(#runs·log) comparisons, and its amortised put is O(T·log_T n). Space is O(live bytes), within 1 + 1/T.
- **FDB:** a pinned iterator lasting more than 5 s is killed. The mitigation is layer MVCC:
  - Store versions as `(k, ~seq)` and keep fragmented range tombstones keyed by lo.
  - get becomes a reverse range of limit 1 plus a tombstone stab, O(log n).
  - Versions are garbage-collected below the oldest pin. This is still lenient E, and merge operands still need no PartialMerge.
- **Grade:** E / E.

## V3-C6 Segmented inverted index with NRT search
- **Dropped (A1):**
  - crash → last commit, and ignoring a partially written `segments_N`;
  - `CorruptIndex`;
  - fsync inside commit.
  - Commit remains a visibility point, and rollback remains a functional operation.
- **Remaining requirements:**
  - add, update (atomic for every searcher), delete-by-term and delete-by-query with seq semantics.
  - refresh, visible to new searchers only. commit, rollback, merge with docID renumbering.
  - Single-writer lock. Point-in-time searchers.
  - BM25 statistics that count deleted-but-unmerged documents.
  - Costs: term query O(|postings|); merge write amplification O(log_F N); refresh proportional to the buffer.
- **Layout:**
  - Each segment is immutable P3 arrays: a double-array trie term dictionary, posting and position arrays, norms, and stored fields keyed in P1 `(seg, docid)`.
  - Live-docs are bitset arrays per (segment, generation).
  - A P1 key `current_gen → [segments, live-gens]` holds the current state, and a P1 lock key holds the writer lock.
  - A searcher holds the generation it read, with refcounts on its segments.
- **Costs:**
  - Term lookup is O(|t|) through the trie, and postings scan in O(|list|). That matches the strict bound, since Lucene's FST lookup is also O(|t|).
  - Conjunctions use skip arrays.
  - refresh builds a segment from the buffer in O(buffer) and publishes a new generation by setting one key.
  - update is delete plus add in one generation flip, so it is atomic.
  - A delete with seq s marks only documents whose add seq is below s, using per-document add seq.
  - Tiered merges are the same as Lucene.
- **Guarantees:**
  - Searchers are isolated because segments are immutable and a searcher keeps its generation.
  - rollback restores the pointer to the last commit and clears the uncommitted segments.
- **Note:** without failure detection, a crashed writer's lock and a crashed searcher's refcounts are never released automatically. That is a liveness and space issue, not a gap in what is graded.
- **Grade:** E / E.

## V3-C7 ARIES-recoverable B+-tree with savepoints
- **Dropped (A1):**
  - the WAL and commit-force rules, pageLSN redo idempotence, CLR idempotence across crashes;
  - steal/no-force, crash() and restart(), and nested top actions surviving rollback (physical page structure that A1 makes moot).
- **Remaining requirements:**
  - A transactional ordered map: begin, insert/delete/update/lookup with their errors, and a phantom-protected range.
  - savepoint and rollback_to, which keep T active and keep its locks. commit, which never fails. abort.
  - Logical undo, and serializability. Point operations in O(log_B N) page accesses; rollback proportional to the work undone.
- **Layout (design B):**
  - Data lives in P1 as `k → v`.
  - The lock table is in P1: `lock/k → (mode, holders)`, plus next-key locks and waits-for edges in P1.
  - Each transaction has a logical undo log in P2. A savepoint is a P2 offset.
  - Each operation is one short T3 transaction: acquire the lock, apply the write, and append the inverse to the transaction's log.
- **Costs:**
  - Point operations: O(log n + |k| + |v|). A B+-tree also performs O(log N) comparisons, so the strict bound is met.
  - rollback_to reads the P2 log backwards and applies inverses, O(work undone).
  - commit sets a commit marker and releases locks. It never fails.
  - A deadlock is a cycle check in the waits-for graph, aborting the victim.
- **Guarantees:**
  - 2PL with next-key locks gives serializability and phantom protection.
  - Uncommitted writes are hidden because readers must take shared locks, so the trusted-layer flag is yes.
- **Substitutions:**
  - `LockTimeout` uses a deterministic retry count, because T3 has no clock.
  - Waiting is done by polling, because T3 has no watch primitive.
- **Design A:** one challenge transaction = one T3 transaction. It is simpler, but optimistic conflicts would surface at `commit`, which the spec says never fails, and it hits the FDB 5 s limit. It is rejected in favour of design B.
- **Grade:** E / E.

## V3-C8 ABD multi-writer atomic register
- **Requirements:** quorum reads and writes over n crash-prone replicas, linearizability, 2 round trips, and liveness only with a majority.
- **Why out of scope:** the core is distribution and quorum intersection, which T3 excludes. The register state itself would be one P1 key, but that only shows representability.
- **Grade:** O.

## V3-C9 Replicated multi-value register with dotted contexts
- **Requirements:**
  - Per-replica `(Sib, CC)`; put, get, sync and delete.
  - Convergence under arbitrary delivery and partitions. Metadata O(|R| + |Sib|).
- **Per-replica layout:** `Sib` and `CC` in P1 under a replica prefix. put and sync would cost O(|R| + |Sib|) layer steps, which meets the metadata bound.
- **Why out of scope:** the core is replication across partitioned replicas and their convergence. With all replicas inside one strictly serializable T3 instance, partitions become fiction, so the core is the distribution that T3 excludes.
- **Grade:** O.

## V3-C10 Michael–Scott lock-free queue with hazard pointers
- **Requirements:** linearizable concurrent enqueue and dequeue, lock-freedom, CAS with ABA safety, and bounded garbage under hazard pointers.
- **Why out of scope:** the core is shared-memory concurrency and lock-freedom. T3 has no concurrency inside one transaction, and serializable transactions remove the problem rather than modelling it.
- **Comparison:** a FIFO queue alone would be E, with a P2 log, or P3 head and tail words.
- **Grade:** O.

## V3-C11 fsync error semantics (fsyncgate)
- **Dropped (A1):** the whole item. It covers page-cache writeback errors, errseq per fd, fsync return semantics, eviction, crash and the durable view.
- **Grade:** Z, because the core is only device and fsync behaviour.
- **How T3 would fare anyway:**
  - The model is cheap to state: `disk` and `cache` as P3 arrays, epoch-tagged so that crash() costs O(1).
  - T3's own guarantee ("acknowledged transactions survive") assumes that the engine below T3 treats fsync EIO as fatal.

## V3-C12 Split-brain under leases: pauses, drift, fencing tokens
- **Dropped (A1):** the durably persisted `next_token` across lock-service failover. Under T3 this reduces to a P1 key in any case.
- **Remaining requirements:**
  - The lease grant rule: elapsed time ≥ TTL·(1+ρ) on the service clock.
  - `valid_c()` from the client's local clock, and lease non-overlap in real time (invariant 3).
  - The liveness bound TTL·(1+ρ)/(1−ρ).
  - Fencing: storage rejects a write when its token < max_token.
- **Layout:** P1 keys `holder, granted_at, next_token, max_token, data`. `storage.write` is one transaction that compares the token with max_token and sets both.
- **Costs:** every operation is O(log n).
- **What T3 meets:**
  - Fencing safety (obligation 3) and token monotonicity are met exactly.
  - Client pauses fall between transactions, which is the natural place to model them.
- **What T3 cannot meet:** the grant rule, `valid()`, invariant 3 and the liveness bound all need clocks, which T3 excludes. That is a guarantee gap. Distribution is not the binding issue here: the lock service and storage can both be the T3 store.
- **Missing primitive:** a bounded-drift clock read.
  - `now() → t`, O(1), monotone.
  - A real duration Δ measures in [(1−ρ)Δ, (1+ρ)Δ].
  - It is readable inside transactions, with a per-reader clock.
- **Why it qualifies:**
  - It is general: it would also serve TTL, expiry and lease items elsewhere.
  - It is irreducible: it cannot be built from P1–P3.
  - It is not a storage primitive in the strict sense, which I flag for the coordinator.
- **Grade:** G / G.

## V3-I1 Graceful-Forgetting Ledger
- **Dropped (A1):** tick roll-forward and recovery idempotence (PO4), append crash atomicity, and the durable-image no-residue requirement (PO6).
- **Remaining requirements:**
  - append O(1).
  - tick: O(live) eager, or amortised O(boundary crossings) lazy, with eager-equivalent observations.
  - sum_bounds O(log n + k).
  - observe, assert, precision, expire_now, live_count.
- **Layout:**
  - P3 arrays indexed by id: `t, ℓ, lo`, plus `prev/next` live links (unlinked by expire_now) and a live counter.
  - Per level j there is an id pointer `bnd_j`. Because ages are monotone in id (G5), the boundary between level j and level j+1 is a single id.
  - An expunge pointer marks the oldest live id.
- **Costs:**
  - append: O(1).
  - tick: advance the expunge pointer and every `bnd_j`, rewriting `lo := block_j(lo)` for the entries passed. That is O(K + crossings + expunged), and each entry crosses at most K boundaries, which matches the lazy reference.
  - sum_bounds: binary search on `t` (on a hole, step to `next`), then walk k live entries. O(log n + k).
  - observe: O(1).
- **Grade:** E / E.

## V3-I2 Twin-Inverse Permutation Store
- **Dropped (A1):**
  - torn-swap recovery (PO2) and the crash-progressive sort;
  - corruption as an environment action. check and scrub stay as O(n) operations over the stored arrays.
- **Remaining requirements:**
  - swap O(1) with 4 word writes; transpose_values.
  - cycle_type, sign, order, check and scrub O(n). sort O(n) swaps.
  - Invariants P1 and P2.
- **Layout:** two P3 arrays `π` and `σ`, plus an n-bit visited bitset used during scans.
- **Costs:**
  - swap: 4 word writes, O(1).
  - The cycle scans are O(n). order is the lcm of the cycle lengths, the same in any model.
  - sort: n − cycles swaps.
- **Grade:** E / E.

## V3-I3 Preisach Memory Bank — X (pre-registered ill-posed)
- If it were well-posed, T3 would fare well:
  - `D_c` (≤ N+1 words) in a P3 row per cell, and apply O(N) by tail-popping.
  - output O(|D|) with precomputed triangle sums in P3.
  - That would be E.

## V3-I4 Equitable Kempe-Coloured Store
- **Requirements:**
  - create, move, swap_vertices and kempe, with failure precedence and atomicity.
  - Canonical labels by least vertex, a function of 𝒫.
  - Costs: kempe O(n+|E|), relabel O(n), move and swap O(deg), mobility O(q(n+|E|)).
- **Layout:**
  - G as a CSR in P3.
  - P3 arrays `f[v]`, `size[colour]`, `minv[colour]` and `label[colour]`.
  - BFS queue and visited arrays in P3.
- **Costs:**
  - move and swap_vertices check neighbours in O(deg), plus the size test, before writing anything.
  - kempe runs a BFS over G[A∪B], computes the new sizes, tests K2, and only then swaps. O(n+|E|).
  - Relabelling recomputes `minv` and the labels, O(n).
  - All of these are the reference RAM bounds.
- **FDB:** a write set of O(n) per kempe could exceed 10 MB only for graphs with millions of vertices.
- **Grade:** E / E.

## V3-I5 Tolerance-Chained Identity Store
- **Requirements:**
  - put, update and del, with exact identity deltas.
  - value, cell, same, diameter, count_cells. History independence.
  - Costs: put O(3^d + merge), del O(|cell|).
  - The reference bound assumes grid *hashing*, which is an expected bound.
- **Layout:**
  - A deterministic substitute for hashing: a fixed-depth radix trie in P3 over the d coordinate words of a bucket key, with fanout 256 and depth 8d. Lookup is O(d) worst case.
  - Per point: `ρ`, `cellid` and a link into its cell's member list.
  - Per cell: the members, the ⊕-value, and the per-dimension min and max.
- **Costs:**
  - put probes 3^d buckets at O(d) each, merges cells small-to-large, and reports the delta. That is O(d·3^d + merge), which equals the reference with the O(d) key-handling cost made explicit.
  - del re-runs BFS connectivity over the old cell, O(|cell|·3^d·d), splits, and recomputes values and extents. The reference O(|cell|) treats 3^d as a constant.
  - diameter is the maximum over dimensions of (max − min), O(d).
- **Space:** O(n·d) words. The trie's constant factor is large.
- **Grade:** E / E. Without the trie, a P1 dictionary would give lenient E and strict C.

## V3-I6 Quantile-Contract Multiset
- **Requirements:**
  - insert, remove and replace, with Breach listing ids in ascending order.
  - sign, release, quantile, admissible_insert, admissible_remove, deadlock.
  - Costs: O(|C| log m) with an order-statistic tree.
- **Layout:**
  - A weight-balanced order-statistic BST in P3: a node per distinct value, holding its multiplicity and the subtree count.
  - Contracts sorted by id in a P3 array, or in P1.
- **Costs:**
  - insert: PO2 gives each contract's new quantile from two order-statistic queries, so the cost is O(|C| log m) before writing anything.
  - replace is checked as one combined change.
  - admissible_insert intersects the per-contract intervals, O(|C| log m).
  - All of these are the reference bounds, worst case and deterministic.
- **Grade:** E / E.

## V3-I7 Homotopy-Class Route Store
- **Requirements:**
  - put, erase, get, class_word, homotopic, classes, relative_winding.
  - add_puncture: O(Σ representative sizes), with keys recomputed.
  - remove_puncture: O(Σ key lengths + classes·log), with Strict atomicity and Join merging.
  - Costs: word computation O(r·|P|), reduction O(length).
- **Layout:**
  - Punctures in a P3 array.
  - Φ keyed by reduced words in a P3 radix trie over the letter encoding, with lookup O(|w|).
  - Representatives and values in P3.
- **Costs:**
  - put: compute the word in O(r|P|), stack-reduce it, then look it up in O(|w|). That matches the reference.
  - add_puncture: recompute every key, O(Σ r·|P|), and rebuild the trie.
  - remove_puncture: delete g_p from every key, re-reduce, and group collisions through the trie, O(Σ |key|). The shortlex-least representative is a comparison within each group. Strict mode detects every collision before writing anything.
- **FDB:** a mass rekey can exceed 10 MB. The mitigation is to build the new trie in a shadow area over several transactions and flip a pointer.
- **Grade:** E / E.

## V3-I8 Tiered Retention Composite — X (pre-registered ill-posed)
- If it were well-posed:
  - The hot ring would be a P3 circular buffer, and the cold tier would be the I1 layout, with append-plus-demote as one transaction.
  - That would be E, with its crash protocol dropped under A1.

---

**Totals (20 items):**
- Lenient: E 13, C 0, G 1, O 3, X 2, Z 1.
- Strict: E 13, C 0, G 1, O 3, X 2, Z 1.
