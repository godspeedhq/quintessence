# H-021 mapper output — batch B (round 3)

- Batch: B = round 3, 20 items
- Items: V3-C1..V3-C12 (withheld), V3-I1..V3-I8 (blind inventions)
- Files read: the mapper brief (scratchpad `h021-mapper-brief.md`); `validation/disclosed/withheld/challenges-v3.md`; `validation/disclosed/blind-invention/inventions-v3.md`. Nothing else was read.
- Date: 2026-12-20

Conventions used throughout:
- A read-only transaction is taken to serialize at its read version and to need no conflict check, so stale-tolerant pure readers never conflict. Mixed read-write transactions are graded as stated in the brief.
- "Required" conflict means the specification makes the outcome depend on the order (for example, a returned dense id, a capacity check, or a global coupling invariant).
- Deterministic client-side hashing (fixed hash functions that are parameters of the structure) is not treated as randomness or secrets.

## Summary

| Id | Name | Grade | Fails | Essence(s) | Single writer? | Dropped |
|---|---|---|---|---|---|---|
| V3-C1 | Monoid-annotated 2-3 finger tree | E | — | — | no (persistent values; no shared mutable ref) | — |
| V3-C2 | Cuckoo filter with deletion and victim | C(c) | c | ATOMIC-ADD | no | — |
| V3-C3 | Link-cut tree, dynamic rooted forest | C(c) | c | none small (residual; see section) | no | — |
| V3-C4 | Suffix automaton built online | E | — | — | serial by spec (extend order) | — |
| V3-C5 | LSM-tree with merge operators, range tombstones | C(c,d) | c, d | COMMIT-STAMP; PINNED-SNAPSHOT | no | WAL, sync, crash-prefix recovery, checksums/Corruption, IOError, flush/compaction physics |
| V3-C6 | Segmented inverted index (NRT, commit points) | E | — | — | yes (single-writer lock) | commit fsync, crash to last commit, CorruptIndex, IOError/DiskFull |
| V3-C7 | ARIES B+-tree with savepoints and nested top actions | E | — | — | no | WAL, steal/no-force, restart (analysis/redo/undo), CLRs, nested top actions, pageLSN |
| V3-C8 | ABD multi-writer atomic register | O | — | — | no | replica crash-stop |
| V3-C9 | Multi-value register with dotted causal contexts | O | — | — | no | — |
| V3-C10 | Michael-Scott lock-free queue with hazard pointers | O | — | — | no | — |
| V3-C11 | fsync error semantics (fsyncgate) | Z | — | — | — | whole item (persistence-only) |
| V3-C12 | Split-brain under leases, fencing tokens | G | — | CLOCK | no | lock-service failover persistence |
| V3-I1 | Graceful-Forgetting Ledger GFL | C(c) | c | ATOMIC-ADD | no | roll-forward crash recovery; durable no-residue (PO6) |
| V3-I2 | Twin-Inverse Permutation Store | E | — | — | no | torn-swap recovery, corruption repair (scrub/check/Damaged) |
| V3-I3 | Preisach Memory Bank | X | — | — | — | — |
| V3-I4 | Equitable Kempe-Coloured Store | E | — | — | no | — |
| V3-I5 | Tolerance-Chained Identity Store | C(c) | c | ATOMIC-ADD; none small for non-invertible M (residual) | no | — |
| V3-I6 | Quantile-Contract Multiset | C(c) | c | ATOMIC-ADD | no | — |
| V3-I7 | Homotopy-Class Route Store | C(c) | c | ATOMIC-ADD | no | — |
| V3-I8 | Tiered Retention Composite | X | — | — | — | — |

---

## V3-C1. Monoid-annotated 2-3 finger tree — E

- Operations: cons/snoc/viewl/viewr, append, measure, split(p), lookup_index; all persistent.
- B layout: immutable nodes stored under content-derived keys (deterministic hash of node contents; hash-consing, no allocation). Each node value holds its cached measure and child keys. The spine of a version (the prefix/suffix digits of every level) is stored under `(version-root, level)` so one `get_range` fetches the whole spine.
- (a) cons/snoc/view touch O(1) amortised, O(log n) worst-case node keys; append O(log min(n1,n2)); split O(log min(i,n−i)). Worst-case O(log n) keys is within (a), so no lazy memoised thunks are needed (avoids the shared-thunk write).
- (b) Deque ops: one spine range read plus one write batch, O(1) round trips. split/lookup_index: O(log n) dependent reads down the tree.
- (c) Versions are values; operations never mutate an existing key. Concurrent operations on any versions write disjoint (or identical, content-addressed) keys. No shared mutable state is in the spec.
- (d) Nodes are a few keys/measures; far below 100 KB and 10 MB.
- Measure caches fold left-to-right in client code; non-commutative ⊕ is fine.
- Grade E. Essence: none.

## V3-C2. Cuckoo filter with deletion and victim slot — C(c)

- Operations: insert (with eviction and victim parking), lookup, delete, load.
- B layout: `bucket/i` → up to b fingerprints (one small value); `victim` → ⊥ or (i, φ); `count` → occupied slots.
- (a) lookup/delete: 2 buckets + victim, O(b). insert: expected O(1) buckets, worst O(MaxKicks) (a constant).
- (b) lookup: 1 round trip (3 independent gets). insert: expected O(1), worst O(MaxKicks) dependent reads; the natural design is equally sequential. The "random slot" in eviction is replaced by a deterministic choice hashed from (i, φ, step), under the same random-hash assumption as h and g. So it is not G.
- (c) Same-bucket conflicts are required by the capacity-b check, and are rare (2 of m buckets). Every insert reads `victim`, which is written only when the filter becomes full, a genuine state change. The binding operation is `load`: it needs `count`, and every insert/delete would read-modify-write that one key. Unrelated inserts commute but would conflict on it. Scanning all buckets instead is Θ(m) and fails (a).
- (d) Fine.
- Grade C(c). Essence: ATOMIC-ADD on `count` (blind +1/−1). load reads it.

## V3-C3. Link-cut tree over a dynamic rooted forest — C(c)

- Operations: link, cut, findroot, path_aggregate (non-commutative M), set_value, lca, evert, connected.
- B layout: the splay design writes on every access (including queries), so it is rejected. Use a worst-case balanced top-tree / topology-tree decomposition instead: cluster keys `cluster/id` → (children, boundary vertices, forward and backward aggregates, reversal flag), and `vertex/v` → leaf cluster.
- (a) Every operation touches O(log n) cluster keys.
- (b) O(log n) dependent reads (leaf-to-root walk); evert flips one flag and swaps forward/backward aggregates along O(log n) clusters.
- (c) link/cut conflicts inside one tree are required: link's WouldCreateCycle check depends on connectivity, and cut changes it. The binding operation is set_value: two set_value calls on different vertices of the same tree commute, but both rewrite the shared ancestor clusters' cached aggregates up to the root cluster. That is an avoidable-in-spec aggregate hot spot.
- (d) Fine.
- Grade C(c).
- Essence: none small. ATOMIC-ADD fixes only commutative/invertible M (for example group sums via Euler-tour difference updates), not general non-commutative M with evert. Removing the conflict for arbitrary M needs the server to maintain ordered aggregates with client-defined ⊕. That is server code plus a data structure, so it is not a small general primitive. Recorded as residual.

## V3-C4. Suffix automaton (DAWG) built online — E

- Operations: extend, contains, count, first_end, distinct_factors, is_suffix, state_of.
- B layout: `state/q` → (len, link, firstpos); `trans/q/c` → q'; `meta` → (last, |w|, distinct_factors). Mutable state fields are versioned by |w| (`state/q/field/i`). The extend count is a natural serial version, so readers can read at a fixed version across transactions.
- (a) extend: amortised O(1) states touched (clone copies at most |Σ| transitions); contains/state_of/is_suffix: O(|u|) keys. count: finalised on demand in O(n), which is the natural design's own cost. Queries after that are O(|u|).
- (b) extend: amortised O(1) dependent reads (suffix-link walk), matching the natural amortised O(1). Queries take O(|u|) dependent transitions; the natural design walks the same.
- (c) Extends do not commute (w := w·c); they serialize on `meta.last` by specification. distinct_factors and first_end live in the same serialized path. Readers are read-only.
- (d) Finalisation over large n is not atomic: it reads the version-|w| snapshot through the versioned keys across several transactions and writes counts tagged with that version.
- Grade E. Serial by specification.

## V3-C5. LSM-tree with merge operators and range tombstones — C(c,d)

- Data-structure core: an ordered map with put/delete/delete_range/merge/write_batch/get/iterator, and a returned seq. The engine physics (memtables, levels, Bloom filters, compaction) is unobservable.
- B layout: `data/k` → base value; `opnd/k/stamp` → δ; delete_range → clear_range on data and operands.
- (a) get: base plus outstanding operands, bounded by client compaction (fold the operands with stamp ≤ the compactor's read version, then clear them).
- (b) O(1).
- (c) Binding operation: merge(k, δ). Concurrent merges are ordered only by seq (commit order) and must not conflict. A read-modify-write of `data/k` conflicts; blind operand keys need commit-ordered unique names. `Ok(seq)` likewise needs a global monotone counter, which is a hot spot. Both fail without stamps.
- (d) Binding operation: iterator(lo,hi), which "observes a single consistent point" for its whole lifetime while writes and compactions continue. At realistic database sizes a full scan takes far more than 5 s. Client-side MVCC would need stamped versions on every write, and versioned range tombstones needing interval-stabbing lookups, so it is not E.
- Grade C(c,d).
- Essences: COMMIT-STAMP (operand keys and returned seq; the compactor bounds its read by its read version, so it never conflicts with new operands). PINNED-SNAPSHOT (long iterator).
- Dropped: WAL, sync, crash prefix, Corruption/checksums, IOError, WriteStall physics.

## V3-C6. Segmented inverted index — E (single writer)

- Data-structure core: a set of live documents keyed by external id; term/phrase/Boolean queries; atomic update; point-in-time searchers; rollback; merge.
- B layout: `doc/id/gen` → stored fields and norms; `post/f/t/id` → (tf, positions, add_gen, del_gen); `stat/...` → docFreq, doc count, total field length; `vis` → visible generation; `commit` → committed generation; `pin/searcher` → pinned generation.
- (a) term query: one range read, O(|posting list|), matching the natural design; conjunctions leap with range seeks. update/delete touch the doc's postings. refresh writes one key (`vis`). Merge garbage-collects postings with del_gen < the minimum pin.
- (b) O(1) per query step; leapfrog seeks are batched.
- (c) Writers: single writer by specification (open_writer lock). Searchers are read-only at their generation. BM25 statistics counting deleted-but-unmerged documents is modelled explicitly (counters decrement only at merge).
- (d) Searchers read at a pinned generation, filtering postings by gen, so a long-lived searcher never needs a long B transaction. rollback is one atomic write (`vis := commit`) with lazy cleanup. Merge is incremental.
- Grade E. Single writer.
- Dropped: fsync commit, crash to last commit, partial segments_N, CorruptIndex, IOError/DiskFull.

## V3-C7. ARIES-recoverable B+-tree with savepoints — E

- Data-structure core: a transactional ordered map with insert/delete/update/lookup, phantom-protected range, savepoint/rollback_to, commit/abort. This is B itself.
- B layout: `k` → v. Each C7 transaction is one B transaction. Savepoints are a client-side undo list inside that transaction (restore prior values that were already read). Deadlock/LockTimeout map to optimistic abort.
- (a) Point operations O(1) keys; range O(result).
- (b) O(1) per operation.
- (c) Inserts on unrelated keys do not conflict. A range read conflicts with inserts inside the range, which phantom protection requires. One caveat: reads made after a savepoint and then rolled back still keep their conflict ranges, which is conservative but correct.
- (d) OLTP-sized transactions fit in 5 s / 10 MB. Transactions beyond those limits are outside reasonable size.
- Grade E.
- Dropped: WAL rule, commit force, steal/no-force, analysis/redo/undo restart, CLRs, nested top actions, pageLSN idempotence (all persistence). Page layout and splits are unobservable.

## V3-C8. ABD multi-writer atomic register — O

- The core is a quorum replication protocol over crash-prone replicas (linearizability from majority intersection, write-back).
- On B a linearizable register is one key, so nothing remains of the challenge's content.
- Grade O.

## V3-C9. Multi-value register with dotted causal contexts — O

- The core is replica divergence under partitions, plus join-semilattice merge (sync).
- B is one strictly serializable store with no replicas to diverge.
- Grade O.

## V3-C10. Michael-Scott lock-free queue with hazard pointers — O

- The core is lock-free shared memory (CAS, ABA, hazard-pointer reclamation, lock-freedom).
- Note for comparison only: the FIFO queue itself on B would need COMMIT-STAMP for non-conflicting enqueues. Dequeues conflict by specification.
- Grade O.

## V3-C11. fsync error semantics — Z

- Persistence-only: page cache vs durable view, errseq, writeback EIO.
- One-line note: the "two views" identity has no data-structure core apart from the device model.
- Grade Z.

## V3-C12. Split-brain under leases with fencing tokens — G

- Operations: acquire/renew/release with TTL, valid(), storage.write(token, x) with max_token check.
- B layout: `lock` → (holder, granted_at, next_token); `store` → (data, max_token).
- Fencing part: storage.write reads and writes `store`, which is serial by specification (a compare on one ref), so it is E on B. Token issuance is serialized by mutual exclusion.
- Binding operation: lease expiry (grant iff elapsed ≥ TTL·(1+ρ)) and valid_c() need elapsed time. B has no clock.
- Consensus failover, pauses and partitions are distribution aspects; they are secondary here, because B is a single serializable store.
- Grade G.
- Need: CLOCK. Operation `now()` gives a monotone local time with drift bound ρ. Cost O(1); no conflicts. Irreducible: B has no time source, and lease expiry is defined by elapsed real time.

## V3-I1. Graceful-Forgetting Ledger — C(c)

- Operations: append (dense ids), tick, expire_now, observe/precision/assert, sum_bounds, live_count.
- B layout: `meta` → (c, nx, expunged-prefix bound); `e/id` → (t, stored interval); `pre/j/id` → per-level cumulative sums written at append; `adj/...` → adjustments for early expiry; `live`.
- Level and interval are computed on read from (stored interval, c), which is exact by PO1. Expunge is the id prefix with age ≥ E (by G5).
- (a) append O(K) keys; tick O(1) logical (physical cleanup lazy, in later transactions); observe O(1); sum_bounds O(K + log n), from per-level prefix differences over the contiguous per-level id ranges.
- (b) O(1) to O(log n).
- (c) append's conflict on `meta.nx` is required: ids are dense 0,1,2,… and `Fail:Unknown` for n ≥ nx is observable. tick conflicts with append by specification (t := c). Binding operation: expire_now(a) and expire_now(b) commute, but both must update `live` and the sum adjustments for sum_bounds. Read-modify-write makes those shared keys a hot spot; logging tombstones instead makes sum_bounds scan them, failing (a).
- (d) tick is logically atomic through the one-key horizon write.
- Grade C(c). Essence: ATOMIC-ADD (live count and Fenwick-style adjustment cells for sum_bounds).
- Dropped: roll-forward crash recovery; the durable no-residue rule (PO6). If kept, the stored per-level sums would be residue, and physical coarsening would run in later transactions after the horizon write.

## V3-I2. Twin-Inverse Permutation Store — E

- Operations: swap, transpose_values, sort (non-atomic), at/where, cycle_type, sign, order.
- B layout: `pi/i` → π[i]; `sigma/x` → σ[x].
- (a) swap: 2 reads and 4 writes. transpose_values: 2 + 2 reads and 4 writes. cycle_type/sign/order: O(n), which is the specification's own natural cost.
- (b) swap: 1 read round trip plus commit. transpose_values: 2 dependent round trips. Global observations: one range read of π.
- (c) Swaps on disjoint index/value pairs touch disjoint keys. Overlapping swaps conflict, and do not commute anyway. sort is one transaction per swap (crash-progressive allows it). sign is computed, not maintained, so there is no parity hot spot.
- (d) Whole-π reads at n up to about 10^6 fit in 5 s. Larger n would need PINNED-SNAPSHOT; noted, not graded.
- Grade E.
- Dropped: torn-swap recovery rule R, scrub/check corruption repair, Damaged mode.

## V3-I3. Preisach Memory Bank — X

- Ill-posed per brief.

## V3-I4. Equitable Kempe-Coloured Store — E

- Operations: move, swap_vertices, kempe, same_class, partition, label_of, kempe_components, mobility, profile.
- B layout: `col/v` → colour; `cls/colour/v` (membership index); `size/colour`; `min/vertex` → colour (ordered by least vertex); `label/k` → colour (rewritten when the min-vertex order changes); static `adj/v` → neighbours.
- (a) move/swap_vertices: O(deg) plus O(1) label/size keys. kempe: reads classes A and B and their adjacency, O(n + |E|), equal to the natural BFS cost. Label rewrites are O(q), within the specification's O(n) relabel cost. label_of is O(1), with no k-th scan.
- (b) kempe: 3 round trips (label → class ranges → adjacency batch). BFS runs client-side, so round trips do not grow with component depth. Others O(1).
- (c) Operations address classes by label, so any operation that changes the label order changes meaning; those conflicts are required. Operations on disjoint class pairs that leave the order unchanged touch disjoint keys. profile is a function of (n, q).
- (d) Fine at reasonable n, |E|.
- Grade E.

## V3-I5. Tolerance-Chained Identity Store — C(c)

- Operations: put/update/del returning identity deltas; value, cell, same, diameter, count_cells.
- B layout: `pt/x` → (contribution, parent pointer); grid buckets `grid/⌊x/ε⌋/x`; per-cell root record → (members-count, value, per-dimension min/max); `ncells`.
- Cells are union-find by rank without path compression, so finds take O(log n) dependent reads and do not write.
- (a) put reads 3^d buckets and merges roots. del does BFS over the cell, O(|cell|), which is the specification's own cost and also bounded by the result (Split lists member sets).
- (b) O(log n) for find; del needs O(1) round trips with a batched cell read.
- (c) Merging puts conflict on root identity; the deltas are order-dependent outputs, so this is required. Binding operations:
  - count_cells: a global counter updated by Born/Merge/Split of unrelated cells, so a hot spot.
  - update(x) / put without merging: concurrent changes to contributions in one cell commute but both rewrite the cell's cached value.
- (d) Fine at reasonable cell sizes.
- Grade C(c).
- Essences: ATOMIC-ADD (ncells; cell value when M is an invertible additive group). Residual: for a general non-invertible commutative M, update(x) needs a hierarchical aggregate per cell, with the same root hot spot as V3-C3. No small essence.

## V3-I6. Quantile-Contract Multiset — C(c)

- Operations: insert/remove/replace with Breach, sign/release, quantile, size, admissible_insert/remove, deadlock.
- B layout: a fixed-shape radix count trie over the 64-bit value domain (`cnt/level/prefix`), `contract/id`, `nc`.
- Fixed shape means there are never splits, so an insert is a blind +1 on O(levels) counters.
- (a) k-th element: descend O(levels) count nodes, one range of 2^b children per level. Without counts, finding the k-th would be a scan, which fails (a).
- (b) O(log U / b) dependent round trips per quantile (U = 2^64; constant).
- (c) When contracts exist, every insert/remove must read size and the elements near each contract's quantile. The global coupling is in the specification, so those conflicts are required. sign conflicts on `nc` (dense ids) and is rare.
  - Binding operation: with no contracts covering a change, inserts of unrelated values commute but read-modify-write shared trie counters (the root count). That is a hot spot.
- (d) Fine.
- Grade C(c). Essence: ATOMIC-ADD on trie counters.

## V3-I7. Homotopy-Class Route Store — C(c)

- Operations: put/erase/get keyed by reduced word, add_puncture/remove_puncture (rekey all), homotopic, classes, relative_winding.
- B layout: `P` → puncture set; `cls/ver/word` → (rep path, value); `ver` → current P-version; `nclasses`.
- (a) put/get: read P (O(|P|)) and compute the word client-side, then O(1) keys. Puncture operations are O(Σ rep sizes), the natural cost.
- (b) O(1).
- (c) Puts of distinct classes touch distinct keys; every put also reads `P`, which only puncture operations write, so those conflicts are required. Binding operation: classes() needs a count updated by every Created put and every erase. These commute but would conflict on one counter; scanning the classes is Θ(classes), failing (a).
- (d) add/remove_puncture rebuild the index under a new version across transactions. Concurrent puts write both versions, and the Degenerate check happens at put time. One atomic write of `ver` flips the version, so no single transaction exceeds 10 MB.
- Grade C(c). Essence: ATOMIC-ADD (nclasses).

## V3-I8. Tiered Retention Composite — X

- Ill-posed per brief.

---

## Essences proposed

1. **ATOMIC-ADD**
   - Operation: `add(k, δ)`, a blind integer add to the value at k (absent = 0).
   - Cost: O(1) bytes, no read, no round trip before commit.
   - Conflicts: only with transactions that READ k (two adds never conflict).
   - Irreducible: on B an increment must read k, which registers a conflict, so every pair of increments conflicts. Sharding only lowers the probability and makes reads O(shards). Per-operation operand keys need fresh unique names (no stamps or randomness), and summing them is Θ(n).
   - Needed by: V3-C2, V3-I1, V3-I5, V3-I6, V3-I7.
2. **COMMIT-STAMP**
   - Operation: `set_stamped(key-with-placeholder, v)`, which writes a key or value containing the transaction's commit version (unique and monotone in commit order); `get_read_version()`.
   - Cost: O(1).
   - Conflicts: none (a blind write; the stamp makes keys unique).
   - Irreducible: commit order is fixed only at commit. Without a clock or randomness a client can learn an order position only by reading and writing a shared counter, which is a hot spot.
   - Needed by: V3-C5. Would also be needed by V3-C10's queue, but that item is graded O.
3. **PINNED-SNAPSHOT**
   - Operations: `pin() → v`; `get/get_range at v` (read-only, no conflicts); `unpin(v)`.
   - Cost: the server keeps overwritten versions while pinned (storage proportional to churn).
   - Conflicts: none.
   - Irreducible: B confines a consistent read to one 5 s transaction. Client-side MVCC needs stamped versions on every write, and versioned range tombstones needing interval stabbing, so it is not E.
   - Needed by: V3-C5.
4. **CLOCK** (G need)
   - Operation: `now()`, a monotone local time with drift bound ρ.
   - Cost: O(1).
   - Conflicts: none.
   - Irreducible: B has no time source, and lease expiry is defined by elapsed time.
   - Needed by: V3-C12.
5. **Residual (no small essence)**
   - Concurrent commuting updates to a hierarchical aggregate over a general (non-commutative, or non-invertible) client-defined monoid.
   - Removing the conflict would need server-maintained ordered aggregation with client code. That is a data structure plus server code, not a small primitive.
   - Affects: V3-C3; V3-I5 (only for non-invertible M).

## Totals

E 6, C 7, G 1, O 3, X 2, Z 1 (total 20)
