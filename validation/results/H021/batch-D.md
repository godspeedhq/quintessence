# H-021 mapping, batch D (round 5)

- Batch: D (round 5), 20 items.
- Items: V5-C1..V5-C12 (withheld challenges), V5-I1..V5-I8 (blind inventions).
- Files read: the mapper brief (scratchpad `h021-mapper-brief.md`); `validation/disclosed/withheld/challenges-v5.md`; `validation/disclosed/blind-invention/inventions-v5.md`. Nothing else was read.
- Date: 2026-12-20.

Conventions in this file:
- A range read with a limit registers a read conflict only up to the last key it returned. This is the usual reading of "the range it READ".
- Read-only transactions never abort, because they commit nothing.
- Essences are named E1–E4 and defined in the essence list at the end.

## Summary table

| Id | Name | Grade | Fails | Essence(s) | Single writer? | Dropped |
|---|---|---|---|---|---|---|
| V5-C1 | ext4 JBD2 ordered journal with revoke | Z | — | — | — | crash, flush, recovery, journal replay |
| V5-C2 | md RAID-1 with write-intent bitmap | Z | — | — | — | crash, device failure, resync |
| V5-C3 | ClickHouse MergeTree parts, sparse index | C(c) | c | E3 commit-stamp | no | tmp/rename crash atomicity, load() |
| V5-C4 | ZooKeeper data tree, sessions, watches, multi | C(c) | c | E4 sequence-stamp | no | server durability (already abstracted) |
| V5-C5 | Roaring bitmap | C(c) | c | E2 guarded-add (incl. E1) | no | — |
| V5-C6 | page-mapped FTL, greedy GC, OOB recovery | Z | — | — | — | crash, NAND program/erase, OOB scan |
| V5-C7 | extendible hashing | C(c) | c | E2 guarded-add | no | — |
| V5-C8 | wavelet tree | E | — | — | static (build once) | — |
| V5-C9 | fully persistent array, path copying, release | C(c) | c | E3 commit-stamp, E1 atomic-add, E2 guarded-add | no | — |
| V5-C10 | segment tree with lazy propagation | C(c) | c | E1 atomic-add (sum); min: no small essence | no | — |
| V5-C11 | outbox, broker, idempotent consumer | E | — | — | yes (stated: one A writer, one relay, one consumer) | relay/consumer crash recovery (kept as plain re-runs) |
| V5-C12 | orchestrated saga over two services | E | — | — | no | orchestrator crash (as message loss) |
| V5-I1 | gap-bounded coverage set | C(c) | c | E1 atomic-add | no | — |
| V5-I2 | rollback-evident stamped map | Z | — | — | — | crash, durable prefix, fork record |
| V5-I3 | burn-on-open envelope store | C(c) | c | E4 sequence-stamp, E1 atomic-add | no | crash between mark and reply |
| V5-I4 | refit-continuity assemblies | C(c) | c | E4 sequence-stamp | no | — |
| V5-I5 | coupled lending token buckets | C(c) | c | E2 guarded-add | no | — |
| V5-I6 | cross-owner pinned catalog references | E | — | — | X's ops sequential (stated) | crash between the two store writes (kept as two transactions) |
| V5-I7 | unit-marked co-owned register | C(c) | c | E3 commit-stamp, E2 guarded-add | no | — |
| V5-I8 | lead-locked ascending bid book | E | — | — | tick is environment (single writer of `now`) | — |

## Items

### V5-C1 ext4 JBD2 journal (Z)
Persistence only: journal layout, flush epochs, revoke against crash replay, restartable recovery. Its data-structure core (block number → value, with atomic multi-block commits) is just B's `set` inside one transaction. Grade Z.

### V5-C2 md RAID-1 with write-intent bitmap (Z)
Persistence and device only: mirroring, member failure, dirty-chunk resync after a crash. With crashes removed there is no core left beyond the array `b → v`. Grade Z.

### V5-C3 ClickHouse MergeTree with a sparse primary index
- Operations: insert(batch); merge(adjacent parts); query(lo, hi); observers `active` and part contents.
- B layout:
  - rows under `R/key/blk/i` (the query index);
  - the same rows under `B/blk/key/i` (part contents by block range);
  - part records `P/minb → (maxb, level)` for the active set.
- A merge rewrites only part records: m clears and 1 set. No rows move, because a part is just a block range.
- (a) A query is `get_range(R/lo, R/hi+)`, O(result). An insert writes O(s) keys. Part contents is a range over `B/minb..maxb`.
- (b) A query is 1 round trip. An insert is 1 round trip. A merge is 1 round trip (read m part records, then write).
- (c) Fails. `insert` must take `next_block` (`1 + max maxb`), which means a reverse read of `P/` or a counter. Every pair of concurrent inserts then conflicts, although inserts commute and the specification only needs unique block numbers that increase in commit order.
- (d) A batch of up to about 10 MB is atomic. A merge touches only O(m) small records.
- Grade C(c). Essence: E3 commit-stamp. The block number is a stamp placed in the row and part keys at commit. Monotonicity keeps parts in block order and keeps adjacency well defined.
- Dropped: tmp parts, atomic rename and `load()` after a crash. Covering parts are kept as plain metadata.

### V5-C4 ZooKeeper data tree
- Operations: create (ephemeral and/or sequential), delete, setData, the reads with watch registration, multi, closeSession.
- B layout:
  - `N/path → (data, version, cversion, owner, czxid, mzxid, pzxid)`;
  - children under `N/path/` (`getChildren` is a range read);
  - `E/session/path` for ephemerals;
  - `W/path/kind/session` for watches;
  - per-session event inbox `Q/session/zxid`;
  - counters `Z` (global) and `CV/parent`.
- (a) Every operation touches O(1 + w) keys. `getChildren` is O(c). `closeSession` is O(e + w + its watches). This matches C1–C4.
- (b) Every operation is O(1) round trips: read the node, parent and watch range in parallel, then write.
- (c) Fails. The dense `zxid` (I7: +1 per successful mutation) is one global read-modify-write key, so setData on unrelated nodes conflict. Strict serializability already supplies the total order, so the dense number is only a name for commit order: the conflict can be avoided.
  - Per-parent `cversion` is a dense counter that names sequential children, so concurrent creates under one parent also conflict.
  - Conflicts between watch registration and a mutation on the same path are required, because G3 depends on their order.
- (d) A multi of k ops and `closeSession` stay small at reasonable sizes.
- Watches have no notification in B: events go to the session inbox and are read with every request, which meets G1. An idle waiter must poll. This is not graded here.
- Grade C(c). Essence: E4 sequence-stamp, used twice:
  - counter `Z` gives the zxid (czxid, mzxid, pzxid, inbox keys);
  - counter `CV/parent` gives cversion and the sequential suffix.
  - A failed op or multi does not commit, so it consumes no number. `pzxid := z` is a blind set: the last commit wins, which is the maximum zxid.

### V5-C5 Roaring bitmap
- Operations: add, remove, contains, rank, select, cardinality, the binary operations, run_optimize, serialized_bytes.
- B layout:
  - one key per element `S/hi/lo`;
  - per-container records `K/hi → count c`, `K/hi/run → flag`, `K/hi/r → run count`.
- The canonical array or bitmap type is derived from c, so it is not stored.
- (a)
  - `contains` is 1 get.
  - In-container rank and select scan at most c element keys. The natural design also reads the whole container (2c bytes or 2^h/8 bytes).
  - `cardinality` and the K-prefix of rank and select read K count records, which is natural (C4–C6).
  - Binary operations merge two element ranges.
- (b) O(1) round trips per operation (select: read K counts, then one range).
- (c) Fails. Adds of distinct elements commute, but each must update the container's count c, which is a shared read-modify-write key per container.
  - Dropping the count makes `cardinality`/`serialized_bytes` scan Θ(n), which fails (a).
  - A container that becomes empty must be removed (I2), so a removal must detect that c reaches 0.
  - The run count changes by −1, 0 or +1 depending on whether x−1 and x+1 are present. Those are reads of neighbouring keys only, so conflicts arise only between adjacent elements.
- (d) No issue. run_optimize is per container, at most 2^h keys.
- Grade C(c). Essence: E2 guarded-add, which includes E1.
  - `c += 1` and the run-count deltas are plain adds.
  - On remove, `c −= 1` is guarded with `lo = 1`. If the guard fails, the transaction re-runs on a read path that clears the container records.

### V5-C6 page-mapped FTL (Z)
Persistence and device only: out-of-place NAND programs, GC, OOB-scan recovery. The core (lpn → value, trim as clear) is B's `set` and `clear`. Grade Z.

### V5-C7 extendible hashing
- Operations: lookup, insert (split and doubling), delete (merge and halving); observers `d` and the bucket structure.
- B layout:
  - keys `K/rev(h(k))/k`, with the low hash bits reversed so that every bucket is one contiguous key range;
  - bucket headers `H/rev(pattern) → (l, count)`;
  - a depth index `D/l/pattern`.
- With this layout:
  - the directory is implicit (the bucket covering a hash is the predecessor header, a reverse range read with limit 1);
  - `d = max l` is a reverse limit-1 read of `D/`;
  - halving needs no write, because d is derived;
  - a split moves no keys: it rewrites 2 headers and counts at most b keys of one half.
- (a) lookup is 1 get. insert and delete touch O(b + s) keys, with b constant.
- (b) O(1) round trips per operation, plus 1 per cascading split or merge (s ≤ W − l_0).
- (c) Fails, though only locally. Every insert must check the bucket's room, a read of `count`, so two inserts of unrelated keys into the same bucket conflict although they commute while there is room.
  - This is not a global hot spot: the expected conflict rate is about 1/#buckets.
  - Splits and merges conflict as I1–I5 require.
- (d) None.
- Grade C(c). Essence: E2 guarded-add.
  - Insert does `count += 1` guarded with `hi = b`, plus a get of k to check presence.
  - A guard failure (overflow) re-runs on the read path, which splits.
  - Delete does `count −= 1`. A merge test reads the buddy's count on the slow path.

### V5-C8 wavelet tree (E)
- Operations: build(S); access, rank_c, select_c, range_count.
- B layout:
  - each level's bitvector is stored in chunks `L/level/node/chunk`;
  - each chunk carries precomputed rank prefix counts (Jacobson-style), so a binary rank is 1 get, and a binary select is 1 get using a stored select sample plus the chunk.
- (a) Each query moves O(lg σ) small values.
- (b) There are lg σ dependent round trips, which is the natural sequential depth (lg σ ≤ lg n). range_count issues its ≤ 4 ranks per level together.
- (c) The structure is static, so queries are read-only and never conflict.
- (d) build is O(n lg σ) bits. It is written in chunks over several transactions and published by one final root-pointer `set`, so only that publish is atomic.
- Grade E.

### V5-C9 fully persistent array (path copying, release)
- Operations: new(n), get(v, i), set(v, i, x) → fresh vid, release(v); observer `space()`.
- B layout:
  - nodes `N/vid/pos → leaf value | (left id, right id)`, where a node id is (creating vid, heap position);
  - `V/vid → root`;
  - refcounts `RC/node`;
  - the counter `SPACE`.
- (a) get reads lg n + 1 nodes. set writes lg n + 1 nodes and increments the refcounts of lg n shared siblings. release visits O(1 + f) nodes.
- (b) get needs lg n + 1 dependent round trips, which is O(log n) and natural. set needs the same, then 1 commit.
- (c) Fails, three ways:
  - the fresh vid needs a counter, so every pair of sets conflicts;
  - two sets from the same version both increment the same sibling refcounts;
  - every set and release updates `SPACE`.
  - All of these commute.
- (d) A release cascade is O(f) keys. That is fine at moderate n, but f can reach 2n − 1 (releasing the only version), and at n ≈ 10^6 that would exceed 10 MB. Recorded as a risk at large n; graded as passing at reasonable sizes.
- Grade C(c). Essences:
  - E3 commit-stamp for vids, substituted into node keys, child pointers and `V/`;
  - E1 atomic-add for refcount increments and `SPACE`;
  - E2 guarded-add for release decrements, `RC −= 1` with `lo = 1`. A guard failure takes the read path that frees the node and cascades.

### V5-C10 segment tree with lazy propagation
- Operations: add(i, j, x), range_sum(i, j), range_min(i, j).
- B layout: nodes `T/pos → (sum, min, lazy)` by heap position.
- (a) and (b) O(lg n) nodes per operation. Nodes at one level are read in parallel, giving O(lg n) round trips.
- (c) Fails. Every add rewrites the root (and the upper levels), so all concurrent range adds conflict, although additions commute.
  - Sum is fixed by E1: use two Fenwick arrays for range-update/range-sum, each update being O(lg n) blind adds and each query O(lg n) gets issued at once.
  - Min is not fixed by any small primitive. After a partial-cover add, an ancestor's min must be recomputed as min(left + lazy_L, right + lazy_R) from its children. That is not a commutative blind update, and atomic min/max fails because x may be negative.
- (d) None.
- Grade C(c). Essences:
  - E1 atomic-add fixes range_sum;
  - for range_min there is no small essence. It would need a server-evaluated combine over child values (a general merge operator), which is not small.

### V5-C11 transactional outbox, broker, idempotent consumer (E)
- Operations: A.commit, relay fetch/publish/mark, C.process, C.ack.
- B layout: three key prefixes.
  - A: `A/biz/i`, `A/outbox/i → sent`.
  - Broker: `K/log/pos → id`, `K/offset`.
  - C: `C/proj/j`, `C/done/id`.
- (a) Every step is O(1) keys, or O(k) per batch.
- (b) O(1) round trips per step.
- (c) Single writers, as stated: outbox ids are assigned at commit by one writer, there is one relay (sole appender to the log) and one consumer. Nothing contends.
- (d) None.
- Grade E (single writer).
- Note, not graded: B has no key-prefix access control, so rule (c) ownership (only A touches `A/`) is a client discipline, not enforced.

### V5-C12 orchestrated saga (E)
- B layout:
  - `I/stock/shard`, with stock split into shards;
  - `I/res/s`, `I/invdone/s`, `I/marker/s`;
  - `P/bal/shard`, `P/charges/s`, `P/paydone/s`;
  - `O/log/s`;
  - network messages `M/dest/s/step/copy`.
- (a) and (b) Every handler and transition is O(1) keys and O(1) round trips.
- (c) Sagas touch only their own per-saga keys, except stock and bal.
  - reserve(s) decrements the stock shard picked by hash(s). Saga ids are distinct, so no randomness is needed.
  - Only when that shard is 0 does it read all shards to decide `fail`. That conflict is required, because near exhaustion reserves do not commute.
  - Charges on bal work the same way.
  - Conservation G1 holds over the sum of the shards.
- (d) None.
- Grade E. Network faults are environment writes and deletes of message keys.

### V5-I1 gap-bounded coverage set
- Operations: add, remove (refused if a hole would open), move, is_removable; counters redundant_count and max_gap.
- B layout:
  - `P/x` for positions;
  - gap index `G/gap/p`, so max_gap is a reverse limit-1 read;
  - cached counter `RED`.
- (a) and (b) Each operation reads the predecessor and successor (2 limit-1 range reads, issued together) plus a few neighbours, and writes O(1) keys. That is O(1) round trips.
- (c) Fails. Operations on distant points touch only their own neighbourhood ranges (move reads both neighbourhoods), but each updates `RED` by a delta of the ≤ 6 re-evaluated points. `RED` is a single read-modify-write aggregate, so all updates conflict, although distant updates commute.
  - Without `RED`, redundant_count must scan Θ(n), which fails (a).
- (d) None.
- Grade C(c). Essence: E1 atomic-add on `RED`. The delta is computed from the locally read neighbourhood.

### V5-I2 rollback-evident stamped map (Z)
Persistence only. Its loss model is a crash that truncates to the durable prefix. One-line argument for a real core: the stamp/fork-table `validate` (epoch, F[e']) is a genuine structure, but it exists only because of crashes. Grade Z.

### V5-I3 burn-on-open envelope store
- Operations: seal, open (consuming), destroy; pure observers.
- B layout:
  - `E/id → (payload | ⊥, fp, status, info)`;
  - counters `NEXT`, `T` and `CNT/status`.
- (a) and (b) Every operation is O(1) keys and 1–2 round trips.
- (c) Fails:
  - seal must take the dense next id (I1);
  - every seal, open and destroy must take the dense logical clock t, which is recorded in info;
  - count_by_status is a shared aggregate.
  - So all operations on unrelated envelopes conflict.
  - open versus open on the same id conflicts as required: at most once (I6).
- (d) None. A payload fits one value.
- fp is a deterministic hash computed by the client. It needs no secret, so the item is not G.
- Grade C(c). Essences:
  - E4 sequence-stamp, with counters `NEXT` (id, in the key) and `T` (the clock, in info);
  - E1 atomic-add for `CNT/*`.
  - A seal that never commits consumes no id, which case (a) permits anyway.

### V5-I4 refit-continuity assemblies
- B layout:
  - `A/id → record` (status, slots, base, pred, succ, chain, retained counter);
  - `C/chain → live id`;
  - `L/serial → loc`. An absent serial means unseen.
- (a) and (b) A KEPT refit touches O(c) keys and a REMINTED one O(k + c). `current` reads 2 keys. `lineage` is O(output) dependent gets. Each operation needs O(1) round trips, except `lineage`, which is natural.
- (c) Fails. `commission` and a reminting `refit` mint dense ids 1, 2, … from a shared counter, so they conflict across unrelated assets.
  - Refits of the same asset conflict, as required.
- (d) None.
- Grade C(c). Essence: E4 sequence-stamp for asset ids. The stamp is substituted into the new `A/` key, into `succ_a`, `C/chain` and the `L/serial` values. The chain id is the first asset's id.

### V5-I5 coupled lending token buckets
- B layout: keys `a`, `b`, `h`, `d`, `β`, plus ghost counters.
- (a) and (b) Every operation is O(1).
- (c) Fails.
  - Concurrent `consume_A(n)` (and `consume_B`) commute whenever tokens suffice, but each must read a, and h, to check `n ≤ a + h`. Every consume then conflicts on one key.
  - Escrow sharding would need a shard choice, and the arguments carry no distinct id. With no randomness or client identity in B, every client picks the same shard.
  - tick versus consume and borrow versus consume_B near the bound do not commute: those conflicts are required.
- (d) None.
- Grade C(c). Essence: E2 guarded-add.
  - consume_A does `a −= n` guarded with `lo = 0`. If the guard fails, the transaction re-runs on the read path (take all of a, the rest from h), which conflicts as required.
  - consume_B does `b −= n` guarded the same way.
  - Alternative: randomness, which would make it G, is a larger and weaker substitute.

### V5-I6 cross-owner pinned catalog references (E)
- B layout:
  - Y: `Y/e → (status, latest)`, `Y/e/v → content`, pins `Y/pin/e/v/d`;
  - X: `X/d → refs`.
- The retire checks are a limit-1 range read on `Y/pin/e/v/` or `Y/pin/e/`, so no counter is needed.
- (a) Every operation is O(1) keys, except reconcile, which is O(D + P), as the specification states.
- (b) O(1) round trips per step. `add_ref` and `drop_ref` are two transactions in the specified write order.
- (c)
  - Pins by different documents on the same (e, v) are distinct keys, and they only read status keys that X never writes, so they do not conflict.
  - retire versus pin on the same version conflicts, as required.
  - X's operations are sequential, as stated.
- (d) reconcile may be partial (the specification allows interruption). It runs in chunks, one document per transaction, checking refs(d) before clearing a pin, so PO-4 holds.
- Grade E.

### V5-I7 unit-marked co-owned register
- B layout:
  - `U/u → owner`, `H/h/u`;
  - marks `M/u/p`;
  - `PR/p → proposal`, `W/p → weight`;
  - `V`.
- (a) and (b) approve and revoke touch O(u_h) keys. Every operation needs O(1) round trips.
- (c) Fails, two ways:
  - propose needs a fresh pid from a shared counter;
  - approvals of one proposal by holders with disjoint units commute until the threshold, but each must read `W/p` to test `2·weight > S`, so they conflict. Revokes behave the same way.
  - Required conflicts: the crossing step (the CAS on `V`), approve versus transfer of the approver's units, and conflicts on the same `M/u/p`.
- (d) None.
- Grade C(c). Essences:
  - E3 commit-stamp for pid;
  - E2 guarded-add, `W/p += Δ` guarded with `hi = ⌊S/2⌋`. A guard failure means this approve crosses the threshold, and it re-runs on the read path (read `V`, commit or fail). Revoke does `W/p −= Δ`.

### V5-I8 lead-locked ascending bid book (E)
- B layout:
  - bids keyed by amount `L/amt → bidder` (I1 makes amount order equal placement order);
  - `X/bidder → amt`;
  - `led_since`, `now`, `closed`/`winner`.
- (a) and (b) Every operation is O(1). The leader is a reverse limit-1 read.
- (c)
  - Concurrent places do not commute (`need` depends on the leader), so that conflict is required.
  - A retract of a non-leader reads only up to the next higher bid (limit 1), so appends above that bid do not conflict with it.
  - tick is a single environment writer. place and retract-of-leader versus tick conflict as required, through led_since and now.
- (d) None.
- Grade E.

## Essences proposed

- **E1 atomic-add.**
  - Operation: `add(k, δ)` adds a signed integer to the value at k at commit; an absent key counts as 0.
  - Cost: O(1) bytes written, no read.
  - Conflicts: none with other adds to k. A transaction that read k aborts if an add to k commits after its read version. It orders against `set` and `clear`.
  - Irreducible: in B every increment must read k, which conflicts with every other increment. Sharding needs a shard choice, which needs randomness or client identity, and B has neither.
  - Needed by: V5-C9, V5-C10 (sum), V5-I1, V5-I3. It is also included in E2 for V5-C5.
- **E2 guarded-add** (generalises E1).
  - Operation: `add_guarded(k, δ, lo, hi)` applies at commit iff `lo ≤ value + δ ≤ hi`. Otherwise the transaction fails with `GUARD`, writes nothing, and the client takes a read path.
  - Cost: O(1).
  - Conflicts: none with other adds or guarded adds on k. Reads, `set` and `clear` of k are ordered against it.
  - Irreducible: a bounded update in B must read the value, so commuting updates conflict.
  - Needed by: V5-C5, V5-C7, V5-C9, V5-I5, V5-I7.
- **E3 commit-stamp.**
  - Operation: a placeholder in a key or value is replaced at commit by a value that is unique and increases in commit order. It is returned to the client after commit.
  - Cost: O(1).
  - Conflicts: none.
  - Irreducible: fresh unique ids in B need a shared counter (read-write conflict) or randomness or client identity, and B has none of these.
  - Needed by: V5-C3, V5-C9, V5-I7.
- **E4 sequence-stamp** (generalises E3 to dense).
  - Operation: a named counter c, plus a placeholder replaced at commit by c's next value, +1 per committed transaction that uses c. The value is returned after commit, and `get(c)` reads the current value.
  - Cost: O(1).
  - Conflicts: none among users of c. Reading c conflicts with users of c.
  - Irreducible: dense numbering in B is a read-increment of one key, so every user conflicts.
  - Needed by: V5-C4, V5-I3, V5-I4.
- **No small essence:** V5-C10 range_min under concurrent range adds. It would need a server-evaluated combine over child values (a general merge operator), which is not small.

## Totals

E 5, C 11, G 0, O 0, X 0, Z 4 (20 items).
