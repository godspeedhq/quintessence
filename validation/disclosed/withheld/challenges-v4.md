# Withheld challenge set v4 (sealed)

Twelve challenges for testing a candidate foundation for data structures and databases. Each one is to be specified in the candidate's own terms as a state machine, with state, operations (signatures and error outcomes), observers, invariants, identity semantics, failure and crash semantics, and cost bounds. The candidate is then judged against the "General acceptance criteria" at the end of this file.

Where a challenge is taken from a real system, every behavioural claim cites the public documentation it comes from. Where the challenge has to fix something the documentation leaves open (for example, which free slot is reused, or which number a coordinator hands out), the choice is labelled **[challenge determinization]**. Such a choice is part of this challenge, not a claim about the real system. Where a challenge invents a protocol, it says so, and its own text is normative.

Mix:

| # | Challenge | Category |
|---|-----------|----------|
| 1 | PostgreSQL heap with HOT chains, pruning and the visibility map | Real engine |
| 2 | LMDB copy-on-write B+tree with reader lock table and page reuse | Real engine |
| 3 | Kafka idempotent and transactional producer with read_committed consumers | Real engine, multi-valued outcomes |
| 4 | FoundationDB versionstamped keys under commit_unknown_result | Real engine, identity at commit, multi-valued outcomes |
| 5 | InnoDB doublewrite buffer and torn-page recovery | Real engine, failure/durability |
| 6 | PostgreSQL asynchronous commit (delayed durability) | Real engine, failure/durability, time |
| 7 | Look-aside cache with lease tokens over an independently owned durable store | Composition, time |
| 8 | Two-phase commit coordinator over two PostgreSQL participants (PREPARE TRANSACTION) | Composition, cross-component transactions |
| 9 | van Emde Boas tree | Classic algorithmic, worst-case O(lg lg u) |
| 10 | Indexable skip list with rank, select, split and concatenate | Classic algorithmic, expected bounds |
| 11 | Atomic file replacement by rename plus directory fsync, with inode identity | Failure/durability, identity under rename |
| 12 | PostgreSQL ledger of `numeric(7,2)` amounts and `timestamptz` due times | Non-integer arithmetic, time, equality vs representation |

---

## Challenge 1. PostgreSQL heap with HOT chains, pruning and the visibility map

### Source
- PostgreSQL documentation (current), "Heap-Only Tuples (HOT)": https://www.postgresql.org/docs/current/storage-hot.html
- PostgreSQL documentation (current), "Visibility Map": https://www.postgresql.org/docs/current/storage-vm.html
- PostgreSQL source tree, `src/backend/access/heap/README.HOT` (public): https://github.com/postgres/postgres/blob/master/src/backend/access/heap/README.HOT
- PostgreSQL documentation (current), "Transaction Isolation", Repeatable Read level (serialization error on concurrent update): https://www.postgresql.org/docs/current/transaction-iso.html

### Definition
A heap table is a set of fixed-size pages. Each page holds an array of line pointers (item identifiers). A line pointer is **Unused**, **Normal** (points to a tuple stored on the page), **Redirect** (points to another line pointer on the same page and stores no tuple), or **Dead** (stores no tuple, but cannot be reused yet because index entries may point at it). The Redirect and Dead definitions are from README.HOT. A tuple is one row version. It carries `xmin` (the inserting transaction), `xmax` (the deleting or updating transaction, possibly none), `ctid` (the TID of its successor version, or itself), the user columns, and two flags: `HEAP_HOT_UPDATED` (set on a version that was HOT-updated) and `HEAP_ONLY_TUPLE` (set on a version that has no index entries) (README.HOT).

A TID is a pair (page, slot). A B-tree index maps an indexed key to a TID.

**HOT update.** An update is HOT exactly when (a) it changes no column referenced by any non-summarizing index, and (b) the page holding the old version has enough free space for the new version (storage-hot.html). The new version is then placed on the same page and marked `HEAP_ONLY_TUPLE`. The old version is marked `HEAP_HOT_UPDATED`, and no new index entry is made. A HOT chain is a root tuple followed by one or more heap-only tuples, and it lies within a single page (README.HOT). Otherwise the update is non-HOT. The new version gets a new index entry for every index, and it may be on any page.

**Pruning.** Pruning removes versions that no transaction can still see. The root's line pointer becomes a Redirect to the oldest chain member that may still be visible. Intermediate versions that nobody can see are removed, and their line pointers become reusable (storage-hot.html). If every member of a chain is dead, the root line pointer becomes Dead. It can be reclaimed only by VACUUM after the index entries that point at it are removed (README.HOT: "The next regular VACUUM pass can reclaim the index entries pointing at the line pointer and then the line pointer itself"). Pruning needs a buffer cleanup lock on the page (README.HOT).

**Visibility map.** The visibility map keeps two bits per heap page: all-visible and all-frozen. A set bit is always true. A clear bit may or may not be. Bits are set only by VACUUM, and any data-modifying operation on the page clears them. Index-only scans use the all-visible bit to answer from the index alone (storage-vm.html).

### State
- `pages: PageNo -> Page`, where `Page = { lp: Slot -> LinePointer, cap: Nat }`. Each Normal line pointer's tuple uses 1 unit of capacity. Line pointers themselves use none.
- `LinePointer = Unused | Normal(Tuple) | Redirect(Slot) | Dead`
- `Tuple = { xmin: Xid, xmax: Xid?, ctid: TID, key: Int, val: Text, hot_updated: Bool, heap_only: Bool }`
- `index: Multiset<(Int, TID)>` (one B-tree on `key`; `val` is not indexed)
- `xstatus: Xid -> {InProgress, Committed, Aborted}`
- `snapshots: Xid -> Snapshot` for REPEATABLE READ transactions. A snapshot is the set of xids it sees as committed, as in the standard PostgreSQL MVCC rules.
- `vm: PageNo -> (all_visible: Bool, all_frozen: Bool)`
- `pins: PageNo -> Nat` (buffer pins, which determine whether pruning can get its cleanup lock)

### Operations (all transactions REPEATABLE READ)
- `begin() -> Xid`. Allocates the next xid and takes a snapshot.
- `insert(x, key, val) -> TID`. **[challenge determinization]** The tuple goes on the lowest-numbered page with a free unit, or on a new page if there is none. Within the page it takes the lowest-numbered Unused slot, or a new slot after the last one. Adds an index entry `(key, TID)` and clears `vm[page]`.
  - Errors: `TxnNotActive` if `x` is not InProgress.
- `update(x, tid, key', val') -> TID`. Here `tid` must be a version visible to `x`'s snapshot.
  - Errors: `TupleNotVisible` if the version at `tid` is not visible to `x`. `SerializationFailure` (SQLSTATE 40001, "could not serialize access due to concurrent update"; transaction-iso.html) if the visible version was updated or deleted by a transaction that committed after `x`'s snapshot was taken. That error aborts `x`. **[challenge abstraction]** If the updater is still in progress, the outcome is `WouldBlock`; lock waits are not modelled further.
  - Effect: decide HOT or non-HOT by the rule above. Set the old version's `xmax = x` and `ctid = new TID`, and set `hot_updated` if the update is HOT. The new version goes on the same page if HOT. If non-HOT, it goes on the old page if that page has space, otherwise placement follows `insert`'s rule, and one index entry `(key', newTID)` is added. Clears `vm` for every page modified.
- `delete(x, tid)`. Same visibility errors. Sets `xmax`.
- `commit(x)`, `abort(x)`.
- `prune(page) -> Pruned | Skipped`. Returns `Skipped` if `pins[page] > 0`, because the cleanup lock is unavailable. Otherwise it applies the pruning rule using the horizon "visible to no InProgress snapshot". Pruning never sets `vm` bits.
- `vacuum()`. Prunes every page, then removes index entries whose TID is a Dead line pointer, then sets those line pointers to Unused. Sets `vm[p].all_visible` for every page p on which every stored tuple has a committed `xmin` visible to all snapshots and no `xmax` (or an aborted `xmax`). **[challenge abstraction]** Freezing is not modelled, and `all_frozen` stays false.

### Observers
- `lookup(x, key) -> Set<(TID, key, val)>`. For each index entry with that key, start at its TID. Follow Redirect, then follow `ctid` links while `hot_updated` is set. Return the versions visible to `x` whose key equals `key`.
- `index_only_scan(x, key) -> (Set<key>, heap_fetches: Nat)`. For an entry whose page has `all_visible`, report the key without visiting the heap. Otherwise visit the heap as `lookup` does and count 1 heap fetch per entry.
- `seqscan(x) -> Set<(TID, key, val)>`
- `vm(page)`, `lp(page, slot)`, `ctid_of(tid)`

### Invariants
- I1. Every HOT chain lies within one page.
- I2. No index entry points to a heap-only tuple, to an Unused slot, or to a slot that has been reused since the entry was made. An index entry may point to a Normal root tuple, a Redirect or a Dead line pointer.
- I3. A Redirect points to a slot on the same page that holds a Normal, heap-only tuple.
- I4. A Dead line pointer becomes Unused only after no index entry refers to it.
- I5. For every snapshot and every logical row (one update chain), at most one version is visible.
- I6. VM soundness: if `vm[p].all_visible` holds, every tuple on p is visible to every current and future snapshot.
- I7. Used capacity of every page is at most `cap`.

### Identity semantics
- The logical row is the update chain: the versions linked by `ctid`. A row's TID is **not** stable. It changes on every update, HOT or not, because the new version gets a new slot.
- Through pruning, an index's reference to a row is the root line pointer of its HOT chain. That slot keeps its identity as a Redirect while any chain member is live.
- Slots are reused, so a TID can name different rows at different times (an ABA hazard). Invariant I2 is what makes this safe.

### Failure semantics
**[challenge abstraction of WAL]** Each operation is atomic with respect to a crash. After a crash, every transaction that was InProgress is Aborted, and the physical page contents at the crash point remain. Committed effects survive. VM bits must still satisfy I6 after recovery.

### Cost bounds (to be stated in the candidate's vocabulary)
- A HOT update makes 0 index insertions and touches 1 heap page.
- A non-HOT update makes 1 insertion per index.
- `prune(p)` is O(line pointers on p).
- `lookup` costs O(index descent + total chain length reached). After pruning, chain length counts only versions that some snapshot can still see.
- `index_only_scan` makes 0 heap fetches for entries on all-visible pages.
- `vacuum` is O(pages + index entries).

### Proof obligations
1. `update` chooses HOT exactly when no indexed column changes and the old page has a free unit.
2. Every operation preserves I1 to I7.
3. `lookup` returns exactly the versions a full scan would return under the same snapshot, so the index is sound and complete through HOT chains and Redirects.
4. Pruning never removes a version that a live snapshot can see.
5. Slot reuse never makes an old index entry resolve to an unrelated row (I2 and I4).
6. VM soundness (I6) holds under every interleaving of `vacuum`, `insert`, `update`, `delete` and `prune`, and after a crash.
7. The `index_only_scan` result equals the key projection of `lookup`, and `heap_fetches` is 0 when every relevant page is all-visible.
8. `SerializationFailure` is raised exactly in the case defined above.
9. The cost bounds hold.

### Example run (cap = 4; one index on `key`)
1. x100: `insert(100,1,'a')` → (0,1); `insert(100,2,'b')` → (0,2); commit.
2. `vacuum()` → vm[0] = (all_visible = true, all_frozen = false).
3. `index_only_scan(fresh, 2)` → ({2}, heap_fetches = 0).
4. x101: `update(101,(0,1),1,'a2')` → **HOT**, new TID (0,3). (0,1): xmax = 101, ctid = (0,3), hot_updated. vm[0].all_visible = false. commit.
5. `index_only_scan(fresh, 2)` → ({2}, heap_fetches = 1).
6. x102: `update(102,(0,3),1,'a3')` → 3 units used, 1 free → **HOT**, new TID (0,4). commit. Page now full (4 units).
7. `prune(0)` (no pins, no active snapshots) → Pruned. (0,1) = Redirect(4); (0,3) = Unused; (0,2) and (0,4) Normal. Used = 2. Index unchanged: {(1,(0,1)), (2,(0,2))}.
8. `lookup(fresh,1)` → {((0,4),1,'a3')}.
9. x103: `update(103,(0,4),5,'a3')` → the indexed column changed → **non-HOT**. The page has space, so the new version takes the lowest Unused slot, (0,3). Index gains (5,(0,3)). (0,4): xmax = 103, ctid = (0,3), hot_updated = false. commit.
10. `lookup(fresh,1)` → ∅ ((0,4) is no longer visible and the chain does not continue). `lookup(fresh,5)` → {((0,3),5,'a3')}.
11. `vacuum()` → the chain from root (0,1) has no live member, so (0,1) becomes Dead and (0,4) Unused. The index entry (1,(0,1)) is removed and (0,1) becomes Unused. vm[0].all_visible = true. Index = {(2,(0,2)), (5,(0,3))}. Slots: 1 Unused, 2 Normal, 3 Normal, 4 Unused.
12. x104 = `begin()` (snapshot sees 100 to 103 as committed).
13. x105: `update(105,(0,2),2,'b2')` → **HOT**, new TID (0,1) (lowest Unused slot). (0,2): xmax = 105, ctid = (0,1), hot_updated. vm[0].all_visible = false. commit.
14. `lookup(104,2)` → {((0,2),2,'b')} (105 is invisible to x104's snapshot).
15. `prune(0)` while x104 is active → Pruned, but no change: (0,2) is still visible to x104.
16. `update(104,(0,2),2,'b3')` → **SerializationFailure (40001)**; x104 aborted.
17. `prune(0)` → (0,2) = Redirect(1). `lookup(fresh,2)` → {((0,1),2,'b2')}. Index still {(2,(0,2)), (5,(0,3))}.

### Abstracted
Tuple sizes (1 unit each), line-pointer space, fillfactor, TOAST, freezing and the all-frozen bit, xid wraparound, hint bits, the WAL format, on-access triggering of pruning (here it is an explicit operation), truncation of trailing unused line pointers, summarizing (BRIN) indexes, lock waiting, and the free space map. Placement and slot choice are challenge determinizations.

---

## Challenge 2. LMDB copy-on-write B+tree with reader lock table and page reuse

### Source
- LMDB API header documentation, `libraries/liblmdb/lmdb.h` (mdb.master): https://github.com/LMDB/lmdb/blob/mdb.master/libraries/liblmdb/lmdb.h. Rendered at http://www.lmdb.tech/doc/group__mdb.html.

Cited facts:
- Only one write transaction may be active at a time.
- Readers run without locks: "writers cannot block readers, and readers don't block writers."
- `mdb_txn_begin` returns `MDB_READERS_FULL` when "a read-only transaction was requested and the reader lock table is full". The default maximum number of readers is 126 (`mdb_env_set_maxreaders`).
- `mdb_put` returns `MDB_MAP_FULL` ("Environment mapsize reached") and `MDB_TXN_FULL` (too many dirty pages). With `MDB_NOOVERWRITE` it returns `MDB_KEYEXIST` and sets the data parameter to the existing item. It returns `EACCES` for a write in a read-only transaction.
- `mdb_get` and `mdb_del` return `MDB_NOTFOUND`.
- `MDB_BAD_TXN`: "Transaction must abort, has a child, or is invalid."
- `mdb_txn_reset` releases the reader lock but keeps the slot tied to the handle; `mdb_txn_renew` acquires a new reader lock.
- `mdb_reader_check(env, &dead)` clears stale reader slots and reports their count.
- Caveat: "Read transactions prevent reuse of pages freed by newer write transactions".
- `MDB_NOMETASYNC`: "a system crash may undo the last committed transaction". `MDB_NOSYNC`: "a system crash can corrupt the database or lose the last transactions".
- `mdb_txn_commit` errors include `ENOSPC` and `EIO`.

### Definition
An environment memory-maps a file of at most `mapsize` pages. It contains two meta pages, each recording a transaction id and a root page. The data is a B+tree updated copy-on-write. A write transaction copies every page it modifies to a newly allocated page, and frees the old copies. Commit publishes the new root through a meta page. A read transaction records the transaction id of its snapshot in a reader slot and reads the tree as of that snapshot.

**[challenge abstraction of the free-page rule, consistent with the caveat above]** A page freed by write transaction N may be reallocated only when every occupied reader slot holds a snapshot id ≥ N.

### State
- `meta = (txnid: Nat, root: PageId)` (the last committed state)
- `tree: PageId -> Node`. The pages reachable from a root form the snapshot's ordered map `Bytes -> Bytes`.
- `allocated: Set<PageId>`, `capacity: Nat` (data pages available, from `mapsize`)
- `freed: Map<PageId, Nat>` (page → id of the transaction that freed it)
- `readers: Slot[maxreaders] -> (owner: Pid, snap: Nat?)` (`snap` is absent after reset)
- `writer: Txn?` (at most one)
- `flags ⊆ {NOSYNC, NOMETASYNC}`

### Operations
- `begin(rdonly) -> Txn`
  - Read-only: takes a free slot and sets `snap = meta.txnid`. Error `MDB_READERS_FULL` if no slot is free.
  - Read-write: if a writer is active the caller **blocks** (an outcome, not an error). Otherwise the transaction id is `meta.txnid + 1`. It is reused if this transaction aborts.
  - `MDB_PANIC` if the environment has had a fatal error.
- `get(t, k) -> v | MDB_NOTFOUND`
- `put(t, k, v, flags) -> ok | MDB_KEYEXIST(existing v) | MDB_MAP_FULL | MDB_TXN_FULL | EACCES`
  - Copy-on-write copies the root-to-leaf path, allocating one page per copied page. **[challenge determinization]** The lowest-numbered reusable freed page is used first, then a never-used page. If neither exists, the result is `MDB_MAP_FULL`. The old copies are freed with id `t`.
- `del(t, k) -> ok | MDB_NOTFOUND | EACCES`
- `commit(t) -> ok | ENOSPC | EIO | MDB_BAD_TXN`. A writer commit installs a new meta. A reader commit releases its slot.
- `abort(t)`. A writer abort discards the dirty pages. A reader abort releases its slot.
- `reset(t)`, `renew(t)` (read-only transactions only, as cited above)
- `reader_check() -> dead: Nat`. Clears slots owned by processes that no longer exist.
- `crash()`. See the failure semantics.

### Observers
`get`, ordered `scan(t, lo, hi)`, `meta`, `readers`, `freed`, `allocated`.

### Invariants
- I1. At most one write transaction is active.
- I2. No page reachable from the root of any occupied reader slot's snapshot, or from `meta.root`, is in `freed` while still reachable. No such page is reallocated.
- I3. A page with freer id N is reallocated only if `min(occupied snaps) ≥ N` (or no slot is occupied).
- I4. Every read transaction observes exactly the map committed at its `snap`, regardless of later writers (snapshot stability).
- I5. `|allocated| ≤ capacity`.
- I6. Transaction ids of successive committed writers increase by exactly 1.

### Identity semantics
- Page ids are physical and are reused over time. Logical identity is the (snapshot id, key) pair.
- The same key in two snapshots can hold different values on different physical pages. Values returned by `get` are valid only until the next update or the end of the transaction (lmdb.h, `mdb_get`).
- A reader slot's identity persists across `reset` and `renew`, while its snapshot does not.

### Failure semantics
- Process death without `abort` leaves a stale reader slot. That slot blocks page reuse (I3) until `reader_check`.
- System crash after `commit` returns:
  - default flags: the last committed state survives;
  - `NOMETASYNC`: the recovered state is the last or second-to-last committed state (a multi-valued outcome);
  - `NOSYNC`: the recovered state is one of the earlier committed states, or `Corrupt`. The candidate must represent `Corrupt` as a possible outcome, not exclude it.
- A crash during a write transaction loses that transaction only.

### Cost bounds
- `get` is O(h) page reads with h = O(log_B n).
- `put`/`del` is O(h) page copies (path copying).
- Read-only `begin` is O(maxreaders) for the slot search, and never waits for a writer.
- `commit` is O(dirty pages) writes plus one meta write.
- Space: the number of live pages is bounded by the live tree plus every page freed after the oldest occupied snapshot. A long-lived reader therefore causes growth, as the caveat states.

### Proof obligations
1. Snapshot stability (I4) holds under arbitrary writer activity.
2. The reuse rule (I3) implies I2, so no reader ever sees a page overwritten.
3. `MDB_READERS_FULL` occurs exactly when every slot is occupied, counting stale and reset slots.
4. `MDB_MAP_FULL` occurs exactly when no page is reusable and no page is fresh.
5. `MDB_NOOVERWRITE` returns the existing value without modifying the tree.
6. The crash outcome sets match the flags as stated.
7. After `reader_check`, stale slots no longer constrain reuse.
8. The cost bounds hold, including the space bound under long-lived readers.

### Example run (maxreaders = 2; capacity = 3 data pages p0, p1, p2; tree height 1, so a single root/leaf page and every write copies 1 page)
Initial: meta = (1, p0), p0 = {a:1}, freed = {}, allocated = {p0}.
1. R1 = `begin(rdonly)` → slot 1, snap 1.
2. W: `begin(rw)` → txn 2. `put(b,2)` → fresh p1. p0 freed by 2. commit → meta (2, p1) = {a,b}.
3. W: txn 3. `put(c,3)` → p0 is not reusable (min snap 1 < 2) → fresh p2. p1 freed by 3. commit → meta (3, p2) = {a,b,c}.
4. R2 = `begin(rdonly)` → slot 2, snap 3.
5. R3 = `begin(rdonly)` → **MDB_READERS_FULL**.
6. W: txn 4. `put(d,4)` → p0 (freed by 2) and p1 (freed by 3) are not reusable (min snap 1), and no fresh page is left → **MDB_MAP_FULL**. The writer aborts. meta stays (3, p2).
7. R1: `get(b)` → **MDB_NOTFOUND**; `get(a)` → 1. R1 `abort` → slot 1 free.
8. W: txn 4 again. `put(d,4)`: min snap is now 3, so p0 (freed by 2) and p1 (freed by 3) are both reusable; take p0. p2 freed by 4. commit → meta (4, p0) = {a,b,c,d}.
9. R2: `get(d)` → **MDB_NOTFOUND** (snapshot 3, still reading p2, which is not reusable while R2 holds snap 3).
10. W: txn 5. `put(a,9,NOOVERWRITE)` → **MDB_KEYEXIST**, data = 1. `put(e,5)` → p1 reusable (3 ≥ 3) → p1. p0 freed by 5. commit → meta (5, p1) = {a:1,b:2,c:3,d:4,e:5}.
11. R2's process dies without aborting. `reader_check()` → dead = 1. No slot is occupied.
12. `crash()` right after step 10's commit:
    - default flags → {a,b,c,d,e};
    - `NOMETASYNC` → {a,b,c,d,e} or {a,b,c,d};
    - `NOSYNC` → any earlier committed state or `Corrupt`.

### Abstracted
Node splits and fanout (height fixed at 1 in the example), overflow pages, `MDB_DUPSORT`, named sub-databases, nested transactions (cited only), `MDB_WRITEMAP`, map resizing (`MDB_MAP_RESIZED`), and the on-disk encoding of the free list. The reuse rule is the challenge's model of the cited caveat, and allocation order is a determinization.

---

## Challenge 3. Kafka idempotent and transactional producer with read_committed consumers

### Source
- KIP-98 "Exactly Once Delivery and Transactional Messaging": https://cwiki.apache.org/confluence/display/KAFKA/KIP-98+-+Exactly+Once+Delivery+and+Transactional+Messaging
- KafkaConsumer Javadoc, section "Reading Transactional Messages" (LSO, markers occupy offsets, gaps): https://kafka.apache.org/39/javadoc/org/apache/kafka/clients/consumer/KafkaConsumer.html

Cited facts:
- Every producer gets a PID at initialization. Sequence numbers start from zero per PID and topic-partition and increase by one.
- The broker rejects a produce request "if its sequence number is not exactly one greater than the last committed message from that PID/TopicPartition pair". A lower number gives a duplicate error that the producer can ignore. A higher number gives an out-of-sequence error, which is fatal (`OutOfOrderSequenceException`).
- `initTransactions()` for a transactional.id bumps the epoch, fences older instances (`ProducerFencedException`), and aborts a transaction the previous instance left in progress.
- The coordinator writes commit or abort markers (control messages) to the user partitions. Markers are never exposed to users but occupy offsets.
- A read_committed consumer reads only up to the LSO, the offset of the first message of an open transaction, and filters out aborted transactional messages. It sees offset gaps.
- `transaction.timeout.ms` defaults to 60000. The coordinator aborts a transaction that exceeds it.
- `sendOffsetsToTransaction` commits consumer offsets atomically with the transaction.

### Definition
A single partition P (generalising to many is required in the proofs). Producers are either idempotent but non-transactional, or transactional with a transactional.id. A coordinator keeps, per transactional.id: PID, epoch, and state.

**[challenge labels]** The coordinator state is one of `Empty`, `Ongoing`, `PREPARE_COMMIT`, `PREPARE_ABORT`, `COMMITTED`, `ABORTED`. KIP-98 names the last four. `Empty` and `Ongoing` are challenge labels for "no transaction" and "open transaction".

### State
- `log: Offset -> Entry`, where `Entry = Data(pid, epoch, seq, txnal: Bool, payload) | Marker(pid, COMMIT|ABORT)`
- `lastSeq: (pid, partition) -> Int`
- `coord: TxnId -> (pid, epoch, state, partitions, startTime)`
- `producers: ProducerHandle -> (pid, epoch, fatal: Bool)`
- `groupOffsets: Group -> Offset` (committed consumer offsets)

### Operations
- `initTransactions(tid) -> (pid, epoch)`. The first call allocates a PID **[challenge determinization: PIDs are handed out as given in the example]** with epoch 0. Later calls bump the epoch. If the previous epoch had an Ongoing transaction, the coordinator aborts it: PREPARE_ABORT, ABORT markers on its partitions, then ABORTED.
- `beginTransaction(h)` → `Ongoing`. Error `ProducerFenced` if `h.epoch` is stale.
- `send(h, P, payload, seq) -> Offset | Duplicate | OutOfOrderSequence | ProducerFenced`. The append happens only if `seq = lastSeq + 1` (with `lastSeq` = −1 initially). `OutOfOrderSequence` makes `h` fatal.
- `sendOffsetsToTransaction(h, group, offset)` (applied on commit only)
- `commitTransaction(h) -> ok | ProducerFenced`. PREPARE_COMMIT, then COMMIT markers, then COMMITTED, then group offsets applied.
- `abortTransaction(h) -> ok | ProducerFenced`
- `timeout(now)`. Aborts every Ongoing transaction older than its timeout.

### Observers
- `fetch(read_uncommitted, from)` → all Data entries in offset order.
- `fetch(read_committed, from)` → non-transactional Data entries, plus transactional Data whose transaction has a COMMIT marker, with offset < LSO.
- `LSO(P)` = the smallest offset of a Data entry belonging to an undecided transaction, or the log end offset if there is none.
- `coordState(tid)`, `groupOffset(g)`

### Invariants
- I1. For each (pid, epoch) the appended `seq` values on P are 0, 1, 2, … with no gap or repeat.
- I2. At most one live (unfenced) handle per transactional.id.
- I3. Every transactional Data entry is followed, eventually or at abort-on-fence or timeout, by exactly one marker for its (pid, transaction), and markers are never returned by fetch.
- I4. read_committed output is a subsequence of read_uncommitted output and contains no entry of an aborted transaction.
- I5. LSO never decreases. Every offset below LSO is decided.
- I6. Group offsets sent within a transaction become visible iff that transaction commits.

### Identity semantics
- A record's identity for deduplication is (pid, epoch, partition, seq), not its payload and not its offset. A retried send with the same identity is the same record.
- A transaction's identity is (transactional.id, pid, epoch, ordinal). Fencing makes an earlier epoch's handle a different, dead identity even though it shares the transactional.id.
- Offsets are positions. They are not dense in the consumer's view, because markers and aborted data create gaps.

### Failure semantics
- Network retry yields `Duplicate` (safe).
- Producer crash yields an Ongoing transaction, resolved either by a new `initTransactions` (abort) or by timeout.
- A zombie producer is fenced.
- Coordinator and broker failure and replication are abstracted. The coordinator log is assumed durable.
- **Multi-valued outcome.** A client whose `commitTransaction` call was in flight when it was fenced observes either `ok` (the commit won the race) or `ProducerFenced` with the transaction aborted. Both are permitted, and the log must be consistent with whichever occurred.

### Cost bounds
- Deduplication check is O(1) per send per (pid, partition).
- Commit and abort cost is O(partitions in transaction) markers.
- A read_committed fetch is O(returned + aborted entries skipped), with no buffering beyond LSO.
- Broker state is O(active producers × partitions).

### Proof obligations
1. Exactly-once append: any number of retries of a send produce at most one log entry (I1).
2. Fencing: after `initTransactions` returns epoch e, no handle with epoch < e can append or commit.
3. Atomicity: for every transaction, either all its Data entries on all partitions and its group offsets become read_committed-visible, or none do.
4. I3 to I6.
5. LSO correctness: read_committed never returns an entry at or beyond LSO, and never stalls once the open transaction is decided.
6. The multi-valued in-flight-commit outcome is represented explicitly.
7. The cost bounds hold.

### Example run (single partition P0)
1. A = `initTransactions("t1")` → (pid 7, epoch 0). `beginTransaction(A)`.
2. `send(A,P0,"x",0)` → offset 0. `send(A,P0,"y",1)` → offset 1. Retry `send(A,P0,"y",1)` → **Duplicate**; log unchanged.
3. B (idempotent, non-transactional, pid 8): `send(B,P0,"z",0)` → offset 2.
4. `send(B,P0,"q",2)` → **OutOfOrderSequence** (expected 1); B fatal; log unchanged.
5. `LSO` = 0. read_committed → []. read_uncommitted → [x@0, y@1, z@2].
6. A′ = `initTransactions("t1")` → (pid 7, epoch 1). The coordinator aborts the epoch-0 transaction: ABORT(7) marker at offset 3. coordState(t1) = ABORTED.
7. `commitTransaction(A)` → **ProducerFenced**.
8. `LSO` = 4. read_committed → [z@2].
9. C = `initTransactions("t2")` → (pid 9, epoch 0). `beginTransaction(C)`. `send(C,P0,"w",0)` → offset 4. `sendOffsetsToTransaction(C,"g",3)`. `LSO` = 4. read_committed → [z@2]. groupOffset(g) = none.
10. `commitTransaction(C)` → COMMIT(9) marker at offset 5. coordState(t2) = COMMITTED. groupOffset(g) = 3. `LSO` = 6.
11. read_committed → [z@2, w@4] (gaps at 0, 1, 3, 5). read_uncommitted → [x@0, y@1, z@2, w@4].

### Abstracted
Replication, high watermark (taken equal to log end offset), multiple brokers, the coordinator's internal topic format, batching, compression, retention and compaction (excluded elsewhere), PID expiry, and the exact sequence rules after an epoch bump (the example avoids sending after one).

---

## Challenge 4. FoundationDB versionstamped keys under commit_unknown_result

### Source
- FoundationDB "Data Modeling", versionstamps: https://apple.github.io/foundationdb/data-modeling.html
- FoundationDB Python API, `Transaction.set_versionstamped_key`, `get_versionstamp`, `fdb.tuple.Versionstamp`: https://apple.github.io/foundationdb/api-python.html
- FoundationDB Developer Guide, "Transactions with unknown results", `commit_unknown_result`, `transaction_too_old`, `on_error`, key and value size limits: https://apple.github.io/foundationdb/developer-guide.html
- FoundationDB error codes (1007 `transaction_too_old`, 1020 `not_committed`, 1021 `commit_unknown_result`, 1036 `accessed_unreadable`): https://apple.github.io/foundationdb/api-error-codes.html

Cited facts:
- A versionstamp is 10 bytes: the transaction's 8-byte commit version and 2-byte batch order. Versionstamps are unique and monotonically increasing for the lifetime of a cluster.
- `set_versionstamped_key(key, param)` requires `key` of at least 14 bytes. Its last 4 bytes are a little-endian index at which the 10-byte versionstamp is written, and those 4 bytes are then removed.
- A versionstamped key cannot be read in the same transaction (`accessed_unreadable`).
- `get_versionstamp()` must be called before `commit()`. Its future becomes ready after a successful commit, and it fails for read-only transactions.
- `commit_unknown_result` means the transaction may or may not have committed. `on_error` retries it, so a non-idempotent transaction may run twice.
- Transactions longer than 5 seconds fail with `transaction_too_old`. Keys are at most 10 kB and values at most 100 kB.

### Definition
An ordered key-value store `Bytes -> Bytes` with serializable optimistic transactions.

**[challenge model of the standard FDB conflict rule]** A transaction has a read version `rv`, read conflict ranges R and writes W. It commits at version `cv > rv` iff no committed transaction with commit version in `(rv, cv]` wrote a key in R.

Committed transactions are totally ordered by (commit version, batch order). That order is their versionstamp order.

### State
- `db: Bytes -> Bytes`
- `history: List<(versionstamp, writes)>`
- per transaction: `rv`, `reads`, `writes`, `vsOps` (pending versionstamped mutations), `startTime`

### Operations
- `begin() -> Tr` (gets `rv`)
- `get(tr, k) -> v?`. Error `accessed_unreadable` if `k` is a pending versionstamped key of `tr`. `transaction_too_old` after 5 s.
- `get_range(tr, lo, hi)`
- `set(tr, k, v)`, `clear(tr, k)`
- `set_versionstamped_key(tr, key, param)`. Error **[challenge label, code not cited]** `InvalidVersionstampOffset` if `|key| < 14` or `offset + 10 > |key| − 4`.
- `get_versionstamp(tr) -> Future<10 bytes>`
- `commit(tr) -> Committed(cv, order) | not_committed | commit_unknown_result | transaction_too_old`
- `on_error(tr, e)`. Resets `tr` for retry if `e` is retryable.

### Observers
`get_range` on a fresh transaction, `get_versionstamp` futures, `history`.

### Invariants
- I1. Versionstamps of committed transactions are unique and strictly increase with commit order.
- I2. Every key written by `set_versionstamped_key` in a committed transaction contains that transaction's versionstamp at the stated offset, and nothing else is changed.
- I3. Serializability under the conflict rule above.
- I4. After `commit_unknown_result`, the transaction has either committed exactly once or will never commit.

### Identity semantics
The identity of an appended queue entry (its key) is not known until commit and is assigned by the database. Two executions of the same logical request are two identities unless an idempotence guard is used. The candidate must not let a client-side handle stand for the entry before commit.

### Failure semantics
`commit_unknown_result` yields **two worlds** (committed, not committed). Every observer after a retry must be specified for both. Client crash before commit has no effect.

### Cost bounds
- `set_versionstamped_key` is O(|key|) and adds no read conflict range.
- Appends from concurrent clients do not conflict with one another (no read of the queue tail).
- A range read of m entries costs O(log n + m).

### Proof obligations
1. I1 and I2 hold for every interleaving.
2. Concurrent versionstamped appends never conflict.
3. Read-your-writes is refused exactly for pending versionstamped keys.
4. A naive retry after `commit_unknown_result` can produce two entries. The guarded retry (read request id `r`, abort if present, else write it alongside the append) produces exactly one entry in both worlds.
5. `get_versionstamp` resolves only on success and fails for read-only transactions.
6. Error outcomes are complete.
7. The cost bounds hold.

### Example run (prefix `q/`; the key template is `"q/" + 10 placeholder bytes + LE32(2)`, 16 bytes)
1. T1: `set_versionstamped_key(T1, template, "e1")`. `commit` → Committed(cv = 105, order 0). Key = `q/` + `00 00 00 00 00 00 00 69 00 00`.
2. T2 (naive): the same append with "e2". `commit` → **commit_unknown_result**.
   - World A: T2 actually committed at (110, 1).
   - World B: it did not commit.
3. Naive retry T2′ → Committed(120, 0).
   - `get_range(q/)` World A → [e1@(105,0), e2@(110,1), e2@(120,0)].
   - World B → [e1@(105,0), e2@(120,0)].
4. Guarded version instead of step 3: T2 also read `req/r2` and wrote `req/r2 = 1`.
   - Retry T2″ reads `req/r2`. World A: present → no write → commit → [e1, e2@(110,1)].
   - World B: absent → append → Committed(120, 0) → [e1, e2@(120,0)].
   - Both worlds hold exactly one e2.
5. In T3: `set_versionstamped_key(T3, template, "e3")`, then `get(T3, <that key>)` → **accessed_unreadable**.
6. `set_versionstamped_key(T4, "q/ab", "x")` → **InvalidVersionstampOffset** (4 bytes < 14).
7. T5 performs only `get(q/x)`. `get_versionstamp(T5)` → the future fails after commit (read-only).

### Abstracted
Proxies, resolvers and storage servers; the tuple-layer 12-byte form (user version); `set_versionstamped_value`; cluster moves; watches; exact error codes for invalid offsets; the 10 MB transaction limit. Commit versions in the example are determinized.

---

## Challenge 5. InnoDB doublewrite buffer and torn-page recovery

### Source
- MySQL 8.0 Reference Manual, §17.6.4 "Doublewrite Buffer": https://dev.mysql.com/doc/refman/8.0/en/innodb-doublewrite-buffer.html

Cited facts:
- Pages flushed from the buffer pool are first written to the doublewrite buffer, then to their proper positions in the data files.
- If a crash interrupts a page write, InnoDB "can find a good copy of the page from the doublewrite buffer during crash recovery."
- The doublewrite buffer is written as a large sequential chunk with a single `fsync()`, except with `O_DIRECT_NO_FSYNC`.
- `innodb_doublewrite` settings:
  - `ON` is the same as `DETECT_AND_RECOVER`;
  - `DETECT_ONLY` writes only metadata, and "recovery does not use the doublewrite buffer to fix incomplete page writes";
  - `OFF` disables it.
- From 8.0.30, switching dynamically between `ON` / `DETECT_AND_RECOVER` / `DETECT_ONLY` is allowed, but not to or from `OFF`.

### Definition
**[challenge model of the write-ahead-log context, standard ARIES-style]** Each data page has a home location of S sectors, a page LSN and a checksum. Sector writes are atomic, page writes are not. A redo log holds records `(lsn, page, change)`. A page with LSN L is written home only after the redo log is durable through L (the WAL rule). Redo applies a record to a page iff `page.lsn < record.lsn`, and requires an intact (checksum-valid) page.

A **flush batch** proceeds in four steps:
1. write the page images into doublewrite slots;
2. fsync the doublewrite file;
3. write the pages to their home locations;
4. fsync the data file.

### State
- `home: PageNo -> Sector[S]`, `dw: Slot -> (PageNo, Sector[S])`, `redo: List<Record>`, `redoDurable: LSN`
- `mode ∈ {DETECT_AND_RECOVER, DETECT_ONLY, OFF}`
- `inflight` (the batch step reached; the set of sectors written)

### Operations
- `modify(page, change) -> lsn` (in the buffer pool, appends redo)
- `flushRedo(lsn)`
- `flushBatch(pages)`. Steps 1 to 4. Error `WALViolation` if a page's LSN exceeds `redoDurable`.
- `setMode(m)`. Error `NotDynamic` for transitions to or from OFF.
- `crash(at)`. `at` is any point within any step. Each sector being written at that moment is either old or new.
- `recover() -> Ok | TornPageUnrepaired(pages) | CorruptPage(pages)`.
  - DETECT_AND_RECOVER: every home page with a bad checksum that has a valid doublewrite image is restored from that image, then redo is applied.
  - DETECT_ONLY: torn pages are detected and reported, not repaired.
  - OFF: a torn page is found only by its checksum, giving `CorruptPage`.

### Observers
`readPage(p)` after recovery, `recover()` outcome, `dw` contents.

### Invariants
- I1. WAL rule.
- I2. In DETECT_AND_RECOVER, at every crash point, every page is either intact in its home location or has an intact doublewrite image whose LSN is at least the home page's last intact LSN.
- I3. Recovery is idempotent: crashing during recovery and recovering again gives the same result.
- I4. A page's content after successful recovery equals the content defined by all durable redo records.

### Identity semantics
A page's identity is its page number (home location). A doublewrite slot holds a copy tagged with that page number, and the copy is not the page itself. The candidate must not merge "the page" with "its copy". Restoration copies by identity tag, not by slot position.

### Failure semantics
As in the operations: the crash may hit any step, with sector-granular tearing.

### Cost bounds
- Each flushed page is written twice. The doublewrite writes form one sequential chunk with one fsync per batch, so a batch costs 2 fsyncs regardless of its size.
- Recovery is O(doublewrite slots + redo records after the checkpoint).

### Proof obligations
1. In DETECT_AND_RECOVER, every crash point, including during recovery, leads to `Ok` with I4.
2. In DETECT_ONLY, a torn home page gives `TornPageUnrepaired`, and no torn page is ever silently accepted.
3. In OFF, a torn page gives `CorruptPage`, under the stated assumption that checksums detect tears (see Abstracted).
4. A torn doublewrite slot (crash in steps 1 or 2) is ignored, and the home page is intact.
5. `NotDynamic` is enforced.
6. The cost bounds hold.

### Example run (S = 2)
Page 7 at home: v1, LSN 10, checksum ok. `modify(7, c)` → LSN 20 (v2). `flushRedo(20)`. `flushBatch({7})`.
- Crash in step 1 with the slot torn → `recover`: slot checksum bad → ignored. Home v1 is intact. Redo 20 applies (10 < 20) → **Ok**, page 7 = v2.
- Crash in step 3 with home torn (sector 0 new, sector 1 old) → DETECT_AND_RECOVER: home checksum bad, doublewrite image v2 (LSN 20) restored. Redo 20 is skipped (20 ≥ 20) → **Ok**, v2.
- Same crash, DETECT_ONLY → **TornPageUnrepaired({7})**.
- Same crash, OFF → **CorruptPage({7})**.
- Crash after step 4 → Ok, v2 (doublewrite and redo both harmless).
- `setMode(OFF)` from DETECT_ONLY → **NotDynamic**.
- `flushBatch` of a page with LSN 30 while `redoDurable` = 20 → **WALViolation**.

### Abstracted
The exact server action on `TornPageUnrepaired` and `CorruptPage` (refusing to start, or reporting). Checksum collisions (assumed none). Doublewrite file layout (flush-list and LRU files). Encryption and compression. Fusion-io atomic writes. `O_DIRECT_NO_FSYNC`. The redo format. That redo needs an intact page is a modelling assumption stated above, not a quote from the manual.

---

## Challenge 6. PostgreSQL asynchronous commit (delayed durability)

### Source
- PostgreSQL documentation (current), §28.4 "Asynchronous Commit": https://www.postgresql.org/docs/current/wal-async-commit.html

Cited facts:
- Asynchronous commit risks data loss, not data corruption.
- After a crash, the database replays WAL up to the last flushed record. It recovers a self-consistent state lacking unflushed transactions.
- Transactions are replayed in commit order, so if B relied on A, A cannot be lost while B is kept.
- The WAL writer flushes every `wal_writer_delay` ms. The maximum risk window is three times `wal_writer_delay`.
- The commit mode is chosen per transaction from `synchronous_commit` at commit start.
- `DROP TABLE` and two-phase-commit commands such as `PREPARE TRANSACTION` are always synchronous.
- `fsync = off` is different: it can cause arbitrary corruption.

### Definition
WAL is a sequence of records with increasing LSNs, and a flush pointer F. A commit record is at LSN `c(T)`.
- A synchronous commit returns after `F ≥ c(T)`.
- An asynchronous commit returns immediately.

**[challenge model]** Because WAL is sequential, flushing to F makes every record with LSN ≤ F durable, including earlier asynchronous commits. The WAL writer guarantees F ≥ c(T) no later than `ack(T) + 3·wal_writer_delay`.

### State
`wal: List<(lsn, xid, kind)>`, `F`, `now`, per transaction `(mode, c, ackTime)`, `wal_writer_delay`.

### Operations
- `commit(T, mode)`. `mode` is forced to sync for `DROP TABLE` and `PREPARE TRANSACTION`. No error outcomes beyond the cited ones; serialization errors are out of scope.
- `walWriterTick(now)`
- `advance(Δt)`
- `crash()`

### Observers
- `acknowledged(T)`
- `durable(T) ⇔ c(T) ≤ F`
- `recoveredSet()`: the set of transactions after crash and recovery

### Invariants
- I1. `recoveredSet()` is always a prefix, in commit-LSN order, of the acknowledged-or-in-flight commits, and contains every T with `c(T) ≤ F` at the crash.
- I2. Every synchronously acknowledged T is in every possible `recoveredSet()`, and so is every T with smaller commit LSN.
- I3. Every T acknowledged at least `3·wal_writer_delay` before the crash is in `recoveredSet()`.
- I4. No outcome contains a corrupted state.

### Identity semantics
A transaction's identity is its xid and commit LSN. "Acknowledged" and "durable" are distinct observable properties of the same identity, and the candidate must not conflate them.

### Failure semantics
`crash()` yields a **set** of permitted outcomes: every prefix allowed by I1 to I3. The candidate must expose that set, not pick one silently.

### Cost bounds
- An asynchronous commit costs O(1) with no fsync wait.
- A synchronous commit waits for one flush. That flush covers every earlier record (group effect).
- Recovery is O(WAL after the checkpoint).

### Proof obligations
1. I1 to I4.
2. The dependency guarantee: if B read A's writes, A committed before B, so every permitted outcome containing B contains A.
3. The time bound I3.
4. The forced-sync commands are never asynchronous.
5. The outcome set of `crash()` is exactly as specified: neither too small (unsound) nor too large (it would admit, say, {T2} without T1).

### Example run (wal_writer_delay = 200 ms)
- **Scenario A.** t = 0: T1 async (c = 100), acknowledged. t = 10: T2 async (c = 200, it read T1's row), acknowledged. t = 20: `crash()` with F = 0 at crash → permitted outcomes {}, {T1}, {T1,T2}. {T2} alone is **not** permitted.
- **Scenario B.** t = 0: T1 async (c = 100). t = 5: T2 sync (c = 200) returns only once F ≥ 200. `crash()` after T2 returns → only {T1,T2}.
- **Scenario C.** t = 0: T1 async (c = 100). No other activity. `crash()` at t = 700 > 600 → only {T1}.
- **Scenario D.** With `synchronous_commit = off`, T3 executes `DROP TABLE` (c = 300) → it commits synchronously: it returns only when F ≥ 300, and every later crash keeps T3.

### Abstracted
Replication (`remote_apply` and similar), checkpoints, WAL page boundaries ("whole pages" behaviour), hint bits, and commit_delay/commit_siblings. That a synchronous flush also makes earlier asynchronous commits durable is a challenge-model consequence of sequential WAL.

---

## Challenge 7 (COMPOSITION). Look-aside cache with lease tokens over an independently owned durable store

### Source
This protocol is the challenge's own, and its text is normative. It is **modelled on** the lease mechanism for look-aside memcache described in R. Nishtala et al., "Scaling Memcache at Facebook", USENIX NSDI 2013, §3.2.1. It is not claimed to reproduce that system's exact behaviour.

### Definition
There are three independently specified parties.
- **Store S** (owner: party A). A durable, linearizable key-value store. `S.read(k) -> (v, ver)` and `S.write(k, v) -> ver`. Versions per key strictly increase. An acknowledged write survives every failure.
- **Cache C** (owner: party B). A volatile key-value map with per-key lease state, lease interval L and TTL T. It may evict any entry at any time.
  - `C.get(k, now)`:
    - returns `Hit(v)` if an entry exists and has not expired;
    - otherwise, if no lease is active or the active lease is at least L old, issues a fresh token τ (strictly greater than every token ever issued, **across restarts**), records `lease[k] = (τ, now)` and returns `Miss(τ)`;
    - otherwise returns `Wait`.
  - `C.set(k, v, τ, now)` is `Accepted` iff `lease[k].token = τ`. Then it stores `(v, expires = now + T)` and clears the lease. Otherwise it is `Rejected`.
  - `C.delete(k)` removes the entry and clears the lease.
  - `C.restart()` empties the cache but keeps the token counter monotone. **[obligation for the candidate]** The candidate must state how token monotonicity across restarts is achieved (for example a persisted epoch).
- **Client protocol** (owner: party C).
  - Read: `get`. On `Miss(τ)`: `S.read`, then `set` with τ. On `Wait`: retry later.
  - Write: `S.write`, then `C.delete`.

### State
`S: k -> (v, ver)`, `C.entries: k -> (v, ver_read, expires)`, `C.lease: k -> (τ, issuedAt)`, `C.nextToken`, `now`. The per-entry `ver_read` is ghost state used only in proofs.

### Operations and errors
- `S.write` and `S.read`: error `Unavailable` (store down). A write whose outcome is unknown counts as possibly applied.
- `C.*`: error `Unavailable` (cache down). After a restart the cache is empty.
- A `C.delete` may be **lost** (the writer crashes between `S.write` and `C.delete`, or the network fails).

### Observers
Client-visible read results, `C.entries`, `C.lease`, `S`.

### Composite guarantees (the challenge)
- **G1 (no stale set).** If `C.delete(k)` completes after `S.write(k)` produced version w, then every entry later installed for k has `ver_read ≥ w`.
- **G2 (bounded staleness).** If the delete following write w is lost, no read starting later than `ack(w) + T` returns a version < w, unless the entry was installed after w with `ver_read ≥ w`. When the delete is not lost, staleness is bounded by the delete latency.
- **G3 (herd control).** Per key, at most one token is issued per interval L while a lease is outstanding.
- **G4 (no linearizability claim).** Between `S.write` and `C.delete` a read may return the old value. The candidate must not claim more.

### Invariants
- I1. Tokens strictly increase over the cache's whole lifetime, restarts included.
- I2. At most one active lease per key.
- I3. An entry's `ver_read` is the version read from S after the token was issued.

### Identity semantics
- Key identity is shared across the two components.
- **Value identity is the store version.** Two equal values with different versions are different identities for G1 and G2.
- Lease tokens are identities of read attempts and must never be reused.

### Failure semantics
- Cache restart: as defined in `C.restart()`.
- Store outage: reads `Unavailable`, and no set happens.
- Lost delete: covered by G2.
- Clock: a single global `now`. **[challenge abstraction]** Clock skew is excluded.

### Cost bounds
- Every cache operation is O(1) expected.
- A read is 1 cache round-trip on a hit, and at most 2 cache round-trips plus 1 store read on a miss.
- Store load per key is ≤ 1 read per L during a miss storm (G3).

### Proof obligations
1. G1 under all interleavings of client reads and writes.
2. G2 with lost deletes.
3. G3.
4. I1 across restarts, and a counterexample showing G1 fails if tokens restart from 1.
5. Each component's specification is used only through its interface. No proof may rely on the other component's internals.
6. The cost bounds hold.

### Example run (L = 10, T = 60; S initially k = v1@ver1)
1. t = 0: A `get(k)` → **Miss(1)**. t = 1: A `S.read` → (v1, 1).
2. t = 2: writer `S.write(k,v2)` → ver 2. t = 3: `C.delete(k)` (lease 1 cleared).
3. t = 4: A `set(k,v1,1)` → **Rejected**.
4. t = 5: B `get(k)` → **Miss(2)**. t = 6: D `get(k)` → **Wait**.
5. t = 7: B `S.read` → (v2, 2). `set(k,v2,2)` → **Accepted**, expires 67.
6. t = 8: D `get(k)` → **Hit(v2)**.
7. t = 9: `C.restart()`. t = 10: `get(k)` → **Miss(3)**. With tokens restarting at 1 this would be Miss(1), and the stale A of step 3 could then succeed: the counterexample for obligation 4.
8. t = 10.5: `S.read` → (v2, 2). t = 11: `set(k,v2,3)` → **Accepted**, expires 71.
9. t = 20: `S.write(k,v3)` → ver 3; the delete is **lost**.
10. t = 21: `get(k)` → **Hit(v2)**. This is stale but permitted by G2, since 21 < 20 + 60.
11. t = 72: `get(k)` → expired → **Miss(4)** → `S.read` → (v3, 3) → `set` Accepted.

### Abstracted
Memory limits and eviction policy (arbitrary eviction is allowed), multiple cache servers and regions, serialization of values, and network reordering of a set after a later delete (covered because the delete clears the lease).

---

## Challenge 8 (COMPOSITION). Two-phase commit coordinator over two PostgreSQL participants

### Source
- PostgreSQL documentation (current), `PREPARE TRANSACTION`: https://www.postgresql.org/docs/current/sql-prepare-transaction.html
- PostgreSQL documentation (current), `COMMIT PREPARED` and `ROLLBACK PREPARED`: https://www.postgresql.org/docs/current/sql-commit-prepared.html and https://www.postgresql.org/docs/current/sql-rollback-prepared.html
- PostgreSQL documentation (current), §28.4 (`PREPARE TRANSACTION` always synchronous): https://www.postgresql.org/docs/current/wal-async-commit.html

Cited facts:
- After PREPARE the transaction's state is "fully stored on disk" and survives a crash.
- The prepared transaction is detached from the session. Its effects are invisible until it is committed.
- It "continues to hold whatever locks it held".
- The identifier is a string literal of less than 200 bytes and unique among currently prepared transactions.
- If PREPARE fails for any reason it becomes a ROLLBACK.
- PREPARE is not allowed after operations on temporary tables, `WITH HOLD` cursors, or `LISTEN` / `UNLISTEN` / `NOTIFY`.
- `COMMIT PREPARED` and `ROLLBACK PREPARED` may be issued from any session.
- Prepared transactions are listed in `pg_prepared_xacts`.
- `max_prepared_transactions = 0` disables the feature.
- PREPARE is intended for an external transaction manager.

### Definition
- **Participants P1 and P2.** Two independently owned PostgreSQL servers. Each is specified only by the cited behaviour plus ordinary transactional semantics.
- **Coordinator Co.** A third party with a durable append-only decision log.
- **Protocol for global transaction g** (gid = `g`, < 200 bytes):
  1. Do the work at each Pi in a local transaction.
  2. Send `PREPARE TRANSACTION 'g'` to each Pi.
  3. If every PREPARE succeeded, durably log `COMMIT g`, then send `COMMIT PREPARED 'g'` to each Pi. Otherwise log nothing (presumed abort), `ROLLBACK` any unprepared Pi, and send `ROLLBACK PREPARED 'g'` to each prepared Pi.
  4. **Recovery.** For every gid in a Pi's `pg_prepared_xacts` within Co's namespace: if Co's log holds `COMMIT g`, send `COMMIT PREPARED`, otherwise send `ROLLBACK PREPARED`.

**[challenge determinization]** Co owns the gid namespace `g*`, and nobody else resolves those gids.

### State
- per Pi: committed data, active local transactions, `prepared: gid -> (writes, locks)`, `max_prepared_transactions`
- Co: `log: Set<COMMIT g>`, volatile protocol state

### Operations and errors
- `Pi.prepare(g)`. Errors (all turning the transaction into a rollback): gid already prepared, gid ≥ 200 bytes, forbidden operation used (temporary table, `WITH HOLD`, `LISTEN`/`NOTIFY`), `max_prepared_transactions` exhausted or zero, participant down.
- `Pi.commitPrepared(g)` and `Pi.rollbackPrepared(g)`. Error `NoSuchPrepared` **[challenge label]** if g is not currently prepared.
- `Pi.crash()` and `Co.crash()`. A participant keeps its prepared transactions. Co keeps its log.
- `Co.run(g, work)` and `Co.recover()`.

### Observers
Data reads at each Pi from other sessions, `pg_prepared_xacts`, lock waits (`Blocked`), the final outcome per g.

### Composite guarantees
- **G1 (atomicity).** For every g, either both Pi apply its writes or neither does, under any crash of P1, P2 or Co at any point.
- **G2 (durability of decision).** Once `COMMIT g` is logged, g eventually commits at every participant once recovery runs.
- **G3 (blocking is honest).** While g is prepared and undecided, conflicting writers at Pi are `Blocked`. The candidate must expose this as an outcome, and not as success or failure.
- **G4 (idempotent recovery).** Running `Co.recover()` any number of times, interleaved with crashes, preserves G1. A `NoSuchPrepared` response during recovery means "already resolved", and that is sound only under the namespace determinization.

### Invariants
- I1. Co logs `COMMIT g` only after every Pi acknowledged PREPARE.
- I2. No Pi commits g unless `COMMIT g` is in Co's log.
- I3. A prepared transaction's effects are invisible to other sessions until committed.

### Identity semantics
- The gid is a cross-component identity shared by three parties. Each participant also has its own local xid for the same global transaction.
- A gid may be reused after resolution (uniqueness holds only among currently prepared transactions), so the candidate must not treat gids as globally unique over time.

### Failure semantics
- Any party may crash at any step.
- The network may lose messages.
- **[challenge abstraction]** Partitions persist only finitely long.

### Cost bounds
- Commit path: 2 round trips per participant.
- Synchronous flushes: 1 per participant for PREPARE, 1 for Co's log record, and 1 per participant for COMMIT PREPARED.
- Recovery is O(prepared gids).

### Proof obligations
1. G1 to G4.
2. I1 to I3.
3. A counterexample: if Co sends COMMIT PREPARED before durably logging `COMMIT g`, a Co crash breaks G1 (for example, P1 commits, Co restarts without a record, and P2 rolls back).
4. A counterexample: if another party may roll back gids in `g*`, G4's reading of `NoSuchPrepared` is unsound.
5. Every PREPARE error turns into a rollback at that Pi.
6. Each participant is used only through its documented interface.

### Example run (P1: account a = 500; P2: account b = 0; transfer 100)
1. `Co.run(g1)`: P1 `UPDATE a = 400`, `PREPARE 'g1'` → ok. P2 `UPDATE b = 100`, `PREPARE 'g1'` → ok. Co logs `COMMIT g1`. **Co crashes** before sending COMMIT PREPARED.
2. Observers: another P1 session reads a = 500. `pg_prepared_xacts` on P1 and on P2 lists g1. Another session's `UPDATE a` → **Blocked**.
3. `Co.recover()`: the log has `COMMIT g1` → P1 `COMMIT PREPARED 'g1'` → ok; P2 → ok. Now a = 400 and b = 100, and the blocked update proceeds.
4. `Co.recover()` again → P1 has no g1 in `pg_prepared_xacts`, so nothing is sent. Sending `COMMIT PREPARED 'g1'` directly → **NoSuchPrepared**, read as already resolved.
5. `Co.run(g2)` (another 100): P1 `UPDATE a = 300`, `PREPARE 'g2'` → ok. P2's transaction created a temporary table, so `PREPARE 'g2'` → **error**, and P2's transaction is rolled back. Co logs nothing and sends P1 `ROLLBACK PREPARED 'g2'` → ok.
6. Final: a = 400, b = 100, and no prepared transactions remain.

The blocked session from step 2 must be modelled as an `UPDATE a = a` (a no-op), so it does not change the balance.

### Abstracted
SQL beyond single-row updates, deadlock detection, the exact error text and SQLSTATE codes, presumed-commit variants, timeouts, and heuristic outcomes.

---

## Challenge 9. van Emde Boas tree

### Source
T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press 2009, Chapter 20 "van Emde Boas Trees" (§20.3: the vEB tree with `min` and `max` fields, the operations `MEMBER`, `MINIMUM`, `MAXIMUM`, `SUCCESSOR`, `PREDECESSOR`, `INSERT`, `DELETE`, each O(lg lg u)). Original structure: P. van Emde Boas, "Preserving order in a forest in less than logarithmic time", FOCS 1975.

### Definition
`vEB(u)` with u = 2^k:
- **Base case**, u = 2: the node stores only `min` and `max`.
- **Recursive case**, u > 2:
  - the node stores `min`, `max`, a `summary` of type vEB(↑√u) and `cluster[0..↑√u−1]`, each of type vEB(↓√u);
  - here ↑√u = 2^⌈k/2⌉ and ↓√u = 2^⌊k/2⌋;
  - `high(x) = ⌊x / ↓√u⌋`, `low(x) = x mod ↓√u`, `index(h, l) = h·↓√u + l`;
  - **the minimum is stored only in `min` and in no cluster.**

The algorithms are as in CLRS §20.3.

### State
The recursive node structure above. Abstract value: a set `X ⊆ [0, u)`.

### Operations

| Operation | Result | Errors |
|---|---|---|
| `member(x)` | Bool | — |
| `insert(x)` | — | `OutOfUniverse` if x ∉ [0, u); `AlreadyPresent` **[challenge addition]**: CLRS assumes x is absent, and this challenge requires a membership check first |
| `delete(x)` | — | `OutOfUniverse`; `NotPresent` **[challenge addition]** |
| `minimum()` | x? | — |
| `maximum()` | x? | — |
| `successor(x)` | x? | `OutOfUniverse` |
| `predecessor(x)` | x? | `OutOfUniverse` |

### Observers
The abstract set, plus the node fields (min, max, summary contents, cluster contents) for checking invariants.

### Invariants
- I1. `min = max = NIL` iff the subtree is empty.
- I2. If the subtree is nonempty, `min` is not stored in any cluster, and the elements are `{min} ∪ {index(h, l) : l ∈ cluster[h]}`.
- I3. `summary` holds exactly the h for which `cluster[h]` is nonempty.
- I4. `max` is the largest element, and it may also be in a cluster.
- I5. Recursively, every cluster and the summary satisfy I1 to I5.

### Identity semantics
Elements are integers, so identity is value. There is no element identity beyond the value, and the challenge here is cost and recursive layout.

### Failure semantics
Volatile, with no crash semantics. A partially executed operation must not be observable. **[challenge requirement]** Each operation is atomic.

### Cost bounds
- **Worst-case O(lg lg u)** for every operation, including the error checks.
- Space O(u) (CLRS).
- The candidate must state these in its own vocabulary, and must not replace the bound by O(lg n) or O(lg u).

### Proof obligations
1. Each operation implements its abstract specification on X.
2. I1 to I5 are preserved.
3. The recurrence T(u) ≤ T(↑√u) + O(1) holds for each operation, in particular that `insert` into an empty cluster makes only an O(1) recursive call, and that `delete` makes at most one non-constant recursive call.
4. The `AlreadyPresent` and `NotPresent` checks stay within O(lg lg u).

### Example run (u = 16, so ↑√u = ↓√u = 4; this is CLRS Figure 20.6's set)
1. Insert 2, 3, 4, 5, 7, 14, 15 in that order. The resulting top node:
   - min = 2, max = 15, summary = {0, 1, 3};
   - cluster[0] = {3}, cluster[1] = {0, 1, 3}, cluster[2] = ∅, cluster[3] = {2, 3};
   - inside cluster[1] (u = 4): min = 0, max = 3, summary = {0, 1}, sub-clusters {1}, {1};
   - inside cluster[3]: min = 2, max = 3, summary = {1}, sub-cluster[1] = {1}.
2. Queries:
   - `member(6)` → false. `member(7)` → true.
   - `successor(5)` → 7. `successor(7)` → 14. `successor(15)` → NIL.
   - `predecessor(2)` → NIL. `predecessor(3)` → 2. `predecessor(14)` → 7.
3. `insert(16)` → **OutOfUniverse**. `insert(5)` → **AlreadyPresent**. `delete(6)` → **NotPresent**.
4. `delete(2)`: the new min is index(summary.min = 0, cluster[0].min = 3) = 3. Then 3 is deleted from cluster[0], which becomes empty, so 0 is deleted from summary. Result: min = 3, max = 15, summary = {1, 3}, cluster[0] = ∅. Set = {3, 4, 5, 7, 14, 15}. `minimum()` → 3.

### Abstracted
Memory allocation, the O(n)-space hashed variant, and machine word size.

---

## Challenge 10. Indexable skip list with rank, select, split and concatenate

### Source
- W. Pugh, "Skip Lists: A Probabilistic Alternative to Balanced Trees", *Communications of the ACM* 33(6), 668–676, June 1990. Covers expected O(log n) search, insert and delete with level probability p.
- W. Pugh, "A Skip List Cookbook", University of Maryland Technical Report CS-TR-2286.1 / UMIACS-TR-89-72.1 (July 1989, revised June 1990). Covers search fingers, merge, split and concatenate, and linear-list (positional) operations. DRUM record: https://drum.lib.umd.edu/handle/1903/544

### Definition
A sorted sequence of distinct keys. Each key x has a level `lvl(x) ≥ 1` drawn independently with P(lvl ≥ i+1 | lvl ≥ i) = 1/2, capped at MaxLevel. A header H has MaxLevel forward pointers. Each forward pointer at level i from node a to the next node b of level ≥ i (or to NIL) stores `span = pos(b) − pos(a)`, where pos(H) = 0, keys have positions 1..n, and pos(NIL) = n + 1.

**[challenge determinization]** In the example, levels are given explicitly in place of coin flips.

### State
Nodes, levels, forward pointers and spans, plus `n` and the random source.

### Operations

| Operation | Result | Errors |
|---|---|---|
| `insert(k)` | — | `DuplicateKey` |
| `delete(k)` | — | `NotFound` |
| `search(k)` | Bool | — |
| `rank(k)` | number of keys < k (k need not be present) | — |
| `select(i)` | i-th smallest key, 1-based | `IndexOutOfRange` unless 1 ≤ i ≤ n |
| `range_count(a, b)` | number of keys in [a, b] | `EmptyRange` if a > b |
| `split(k)` | (L: keys < k, R: keys ≥ k) | — |
| `concat(L, R)` | merged list | `OrderViolation` unless max(L) < min(R) |

### Observers
The key sequence, `n`, and per-level pointer lists with spans.

### Invariants
- I1. Each level's list is a sorted subsequence of the level below it, and level 1 is the whole sequence.
- I2. Every span equals the position difference. Equivalently, the spans along any level from H to NIL sum to n + 1.
- I3. Keys are distinct.
- I4. Levels never change after insertion, except that `split` and `concat` keep each key's level.

### Identity semantics
Keys are identities. **A key's position (rank) is not an identity**: positions shift on every insert or delete before them. The candidate must keep the two separate.

### Failure semantics
Volatile, with atomic operations.

### Cost bounds
- **Expected O(log n)** for search, insert, delete, rank, select and range_count, and expected O(log n) for split and concat. The expectation is over the level coin flips, for every fixed operation sequence chosen independently of the coins (an oblivious adversary).
- Expected space O(n).
- The candidate must state these as expectations over randomness, with the independence assumption explicit, and must not claim worst-case bounds.

### Proof obligations
1. Each operation is correct with respect to the sorted-sequence specification.
2. I1 to I4 are preserved, including correct span updates in insert, delete, split and concat.
3. The expected cost bounds hold, under the stated randomness model (following Pugh's analysis).
4. `rank` and `select` are mutually inverse on present keys: `select(rank(k)+1) = k`.
5. The error outcomes are complete.

### Example run (MaxLevel = 3; insert 10@1, 20@3, 30@1, 40@2, 50@1, where "k@ℓ" means key k with level ℓ)
1. Level 1: H→10→20→30→40→50→NIL, all spans 1 (6 spans, sum 6 = n+1).
2. Level 2: H→20 (2), 20→40 (2), 40→NIL (2); sum 6.
3. Level 3: H→20 (2), 20→NIL (4); sum 6.
4. `rank(30)` → 2. `rank(35)` → 3. `select(4)` → 40. `range_count(15,45)` → 3. `select(6)` → **IndexOutOfRange**. `insert(30)` → **DuplicateKey**.
5. `delete(20)` (n = 4):
   - level 1: H→10→30→40→50→NIL (spans 1);
   - level 2: H→40 (3), 40→NIL (2); sum 5;
   - level 3: H→NIL (5).
   - `select(2)` → 30. `delete(20)` again → **NotFound**.
6. `split(35)` → L = {10, 30}, R = {40, 50}. `concat(R, L)` → **OrderViolation**. `concat(L, R)` → {10, 30, 40, 50}, with spans as in step 5.

### Abstracted
The random number generator, and memory layout. The concrete split and concat algorithms are free so long as the bounds hold.

---

## Challenge 11. Atomic file replacement by rename plus directory fsync, with inode identity

### Source
- Linux man-pages, `rename(2)`: https://man7.org/linux/man-pages/man2/rename.2.html
- Linux man-pages, `fsync(2)`: https://man7.org/linux/man-pages/man2/fsync.2.html
- Linux man-pages, `unlink(2)`: https://man7.org/linux/man-pages/man2/unlink.2.html

Cited facts from `rename(2)`:
- An existing newpath is "atomically replaced, so that there is no point at which another process attempting to access newpath will find it missing".
- There may be a window in which both names refer to the file.
- If oldpath and newpath are hard links to the same file, `rename` "does nothing, and returns a success status".
- Errors: `EISDIR`, `ENOTDIR`, `ENOTEMPTY`/`EEXIST`, `EINVAL` (the new path contains a prefix of the old), `EXDEV`, `ENOENT`.
- `renameat2` with `RENAME_NOREPLACE` fails with `EEXIST` if newpath exists. `RENAME_EXCHANGE` atomically exchanges two paths.

Cited facts from `fsync(2)`:
- `fsync` does not necessarily make the directory entry durable. An explicit fsync on the directory is needed.

Cited facts from `unlink(2)`:
- A file that has lost its last link stays in existence while any process holds it open.

### Definition
Inodes are file identities. Directories map names to inodes.

**[challenge crash model, stated as an assumption; it is deliberately pessimistic and not a claim about any particular filesystem]**
- (a) The durable content of an inode is its content at its last `fsync`, or any later state obtained by applying a prefix of the subsequent writes, with the last write in that prefix possibly torn at block granularity.
- (b) The durable namespace of a directory is its state at its last directory `fsync`, plus a prefix of the namespace operations on it since then. Each `rename` within one directory is atomic in that sequence.
- (c) Unlinked inodes with no names do not survive a crash.

### State
`inodes: Ino -> (data, durableData, nlink)`, `dir: Name -> Ino`, `durableDir`, `pendingNsOps: List<NsOp>`, `pendingWrites: Ino -> List<Write>`, `fds: Fd -> Ino`.

### Operations
- `create(name, excl) -> fd`. `EEXIST` if `excl` and the name exists.
- `open(name) -> fd`. `ENOENT`.
- `write(fd, bytes)`
- `fsync(fd)` (file data and metadata only)
- `fsyncDir()`
- `rename(old, new)`. Errors as cited, plus no-op success for hard links to the same inode.
- `renameNoReplace(old, new)`. `EEXIST`.
- `exchange(a, b)`. `ENOENT` if either path is absent.
- `link(old, new)`. `EEXIST`.
- `unlink(name)`. `ENOENT`.
- `mkdir(name)` (needed for the `EINVAL` case).
- `crash()`

### Observers
`stat(name) -> (ino, nlink) | ENOENT`, `read(fd)`, `readName(name)`, and the post-crash set of possible `(dir, contents)` states.

### Invariants
- I1. `nlink(i)` equals the number of names mapping to i.
- I2. An inode with nlink 0 and no open fd is gone.
- I3. Before a crash, no `stat(target)` ever returns `ENOENT` during a replacing rename (atomic replacement).
- I4. Protocol guarantee P. For the sequence `create(tmp); write(new); fsync(tmp); rename(tmp, target); fsyncDir()`, where `target` was durable with old content:
  - every crash point yields `readName(target) ∈ {old, new}`, never missing and never partial;
  - after `fsyncDir()` returns, every crash yields `new`.

### Identity semantics
- **The file is the inode, not the name.** `rename` preserves the inode number.
- An open fd follows the inode, not the name.
- Two names may denote one inode (hard links), and then `rename` between them is a no-op that leaves **both** names.
- `exchange` swaps the names' inodes.

### Failure semantics
The crash model above. The candidate must produce the full set of permitted post-crash states.

### Cost bounds
- Namespace operations are O(1) in directory size, assuming a hashed directory.
- The protocol costs exactly 2 fsyncs.
- Post-crash state enumeration is defined, not executed. The candidate must not need an exponential representation to *state* the permitted set. A prefix-based description is linear in pending operations.

### Proof obligations
1. I1 to I4.
2. Omitting `fsync(tmp)` breaks P: some crash yields `target` with empty or partial content. Give the counterexample.
3. Omitting `fsyncDir()` keeps `{old, new}` but loses "new after return".
4. Each cited error arises exactly in its cited condition.
5. Hard-link `rename` is a no-op.
6. An open fd to the replaced inode still reads the old content until it is closed.

### Example run (dir D; "cfg" → ino 1, content "old", fully durable)
1. Reader: `r = open("cfg")`.
2. `create("cfg.tmp", excl)` → ino 2. `write` "new". `fsync(ino 2)`. `rename("cfg.tmp","cfg")` → ok.
3. Observers: `stat("cfg")` → (ino 2, nlink 1). `stat("cfg.tmp")` → **ENOENT**. `read(r)` → "old" (ino 1 has nlink 0 but is open).
4. `crash()` now (before `fsyncDir`). The pending namespace operations are [create cfg.tmp, rename]. The permitted states are:
   - {cfg→1 "old"};
   - {cfg→1 "old", cfg.tmp→2 "new"};
   - {cfg→2 "new"}.

   In every one, `readName("cfg")` ∈ {"old", "new"}.
5. Alternatively, with `fsyncDir()` before the crash → only {cfg→2 "new"}.
6. Variant without `fsync(ino 2)`: the permitted states include {cfg→2 ""}, which **violates** P.
7. Starting from state 5:
   - `link("cfg","cfg2")` → ino 2 nlink 2.
   - `rename("cfg","cfg2")` → ok, **no-op**: both names remain, nlink 2.
   - `renameNoReplace("cfg2","cfg")` → **EEXIST**.
   - `mkdir("sub")`; `rename("sub","sub/x")` → **EINVAL**.
   - `unlink("cfg2")` → nlink 1.

### Abstracted
Real filesystem journaling modes, cross-directory rename crash atomicity, `EXDEV` (cited only), permissions, `fdatasync`, and fsync error semantics (excluded elsewhere). The crash model is the challenge's own pessimistic model.

---

## Challenge 12. PostgreSQL ledger of `numeric(7,2)` amounts and `timestamptz` due times

### Source
- PostgreSQL documentation (current), §8.1.2 "Arbitrary Precision Numbers": https://www.postgresql.org/docs/current/datatype-numeric.html

  Cited facts:
  - Values with a larger scale are rounded to the declared scale. An error is raised if the integer digits then exceed precision − scale; `NUMERIC(3,1)` stores −99.9 to 99.9.
  - Unconstrained `numeric` does not coerce input values to any particular scale.
  - Infinity can be stored only in an unconstrained column. Infinity plus finite is Infinity.
  - NaN values are treated as equal to each other and greater than all non-NaN values.
  - `numeric` rounds ties away from zero, whereas floating types round ties to even.
- PostgreSQL documentation (current), §8.5 "Date/Time Types": https://www.postgresql.org/docs/current/datatype-datetime.html

  Cited facts:
  - `timestamptz` is stored internally as UTC, and the stated zone is not retained.
  - Output is converted to the current `TimeZone`.
  - An interval is stored as three fields: months, days and microseconds.
- PostgreSQL documentation (current), §9.9 "Date/Time Functions and Operators": https://www.postgresql.org/docs/current/functions-datetime.html

  Cited facts:
  - Interval addition handles months, then days (both keeping local time of day), then microseconds literally.
  - March 31 + 1 month = April 30.
  - The documented example in `America/Denver`: `'2005-04-02 12:00:00-07' + interval '1 day'` = `2005-04-03 12:00:00-06`, but `+ interval '24 hours'` = `2005-04-03 13:00:00-06`.

### Definition
A table `ledger(id int primary key, due timestamptz, amount numeric(7,2), rate numeric)`. Session `TimeZone` is a parameter of the observers.

### State
- rows: `id -> (due: UTC instant, amount: decimal with scale exactly 2 in [−99999.99, 99999.99] or NaN, rate: decimal with retained display scale, or NaN, or ±Infinity)`
- `TimeZone`

### Operations
- `insert(id, due_text, amount_text, rate_text)`. `due_text` is interpreted in the given offset, or in `TimeZone` if it has none.
  - Errors: `UniqueViolation` (duplicate id); `NumericFieldOverflow` (after rounding the amount to scale 2, more than 5 integer digits, or an infinite amount). The row is not inserted on error.
- `shift(id, interval)`: `due := due + interval` under the documented rule, in the session `TimeZone`. Error `NotFound` **[challenge label]**.
- `scale(id)`: `amount := amount * rate`, coerced to numeric(7,2) (ties away from zero).
  - Errors: `NumericFieldOverflow` (including an infinite product); `NaNRate` **[challenge guard, not PostgreSQL behaviour]** if rate is NaN; `NotFound`.
- `setTimeZone(tz)`

### Observers
- `show(id)` → (due rendered in `TimeZone`, amount text, rate text as stored, with display scale).
- `orderByRate()` → ids ascending by rate (NaN last, NaN = NaN).
- `orderByDue()`
- `dailyTotals()` → for each local date (in `TimeZone`) of `due`, the sum of amounts (unconstrained numeric).
- `eq(a, b)` numeric equality.

### Invariants
- I1. Every stored amount has scale 2 and |amount| ≤ 99999.99, or is NaN.
- I2. `due` is an instant. Changing `TimeZone` changes renderings and `dailyTotals` grouping, never the stored instants or `orderByDue`.
- I3. A rate's display scale is preserved as input. Numeric equality ignores scale (1.00 = 1).
- I4. The ordering by rate is total: NaN is the maximum and equal to itself.
- I5. A failed operation changes nothing.

### Identity semantics
- Rows are identified by `id`.
- **Equal numeric values are not identical representations.** `1.00` and `1` are equal but display differently, and the candidate must keep both facts.
- **Equal local renderings are not identical instants, and different intervals are not interchangeable**: '1 day' ≠ '24 hours' as effects.

### Failure semantics
Statement atomicity (I5). Durability is out of scope here (it is covered in challenges 6 and 8).

### Cost bounds
- With B-tree indexes on `due` and `rate`: insert, shift and scale O(log n); `orderBy*` O(n) by index walk.
- `dailyTotals` O(n), or O(log n + m) for one date range.
- Arithmetic cost is O(digits). The candidate must say how decimal digits are represented and costed: no floating point, and no unbounded hidden cost.

### Proof obligations
1. Rounding follows ties-away-from-zero, and overflow is detected *after* rounding (as in 99999.995 → 100000.00 → error).
2. Interval addition follows the months → days → microseconds rule with local-time preservation and end-of-month clamping, reproducing the documented Denver example.
3. I1 to I5.
4. `orderByRate` is a total order consistent with `eq`.
5. `dailyTotals` depends on `TimeZone` exactly as specified.
6. No floating point is used anywhere in amounts or rates.

### Example run (TimeZone = America/Denver)
1. Inserts:
   - `insert(1, '2005-04-02 12:00:00-07', '10.005', '1.5')` → amount 10.01.
   - `insert(2, '2005-04-02 12:00:00-07', '-10.005', 'NaN')` → amount −10.01.
   - `insert(3, '2005-03-31 09:00:00-07', '99999.99', '1.00')`.
   - `insert(4, '2005-04-03 23:30:00-06', '1.00', '2')`.
   - `insert(5, '2005-04-01 00:00:00-07', '99999.995', '1')` → **NumericFieldOverflow** (it rounds to 100000.00); not inserted.
   - `insert(5, …, 'Infinity', '1')` → **NumericFieldOverflow**.
   - `insert(1, …)` → **UniqueViolation**.
2. Shifts:
   - `shift(1,'1 day')` → `2005-04-03 12:00:00-06`.
   - `shift(2,'24 hours')` → `2005-04-03 13:00:00-06`.
   - `shift(3,'1 mon')` → `2005-04-30 09:00:00-06`.
3. Scaling:
   - `scale(1)` → 10.01 × 1.5 = 15.015 → **15.02**.
   - `scale(3)` → 99999.99 × 1.00 = 99999.9900 → 99999.99.
   - `scale(2)` → **NaNRate**.
4. Rates: `show(3).rate` → "1.00". `show(4).rate` → "2". `eq(rate(3), 1)` → true.
5. `orderByRate()` → [3 (1.00), 1 (1.5), 4 (2), 2 (NaN)].
6. `orderByDue()` → [1 (18:00Z Apr 3), 2 (19:00Z Apr 3), 4 (05:30Z Apr 4), 3 (15:00Z Apr 30)].
7. `dailyTotals()` in Denver → {2005-04-03: 15.02 − 10.01 + 1.00 = **6.01**, 2005-04-30: **99999.99**}.
8. `setTimeZone('UTC')`; `dailyTotals()` → {2005-04-03: **5.01**, 2005-04-04: **1.00**, 2005-04-30: **99999.99**}. `orderByDue` is unchanged.

### Abstracted
SQL parsing, other numeric functions, `real`/`double precision` (cited only for contrast), `timestamp` without time zone, nonexistent or ambiguous local times (not exercised), leap seconds, and the tz database itself (the DST transition at 2005-04-03 02:00 in America/Denver is taken from the cited documentation). The behaviour of `scale` with a NaN rate is deliberately replaced by a challenge guard.

---

## General acceptance criteria

A candidate construction passes a challenge only if all of the following hold. Each criterion is assessed per challenge, and failures are reported individually.

1. **Faithful semantics, including errors.** Every operation's results and every listed error outcome agree with the challenge text and its cited sources. Error outcomes are first-class results, not exceptions outside the model, and a failed operation's effect on state is exactly as specified (usually none).
2. **Multi-valued outcomes.** Where the challenge specifies a set of permitted outcomes (crash results, `commit_unknown_result` worlds, flag-dependent durability, in-flight fencing), the construction represents the whole set. It must neither silently choose one outcome nor admit an outcome outside the set.
3. **Invariants preserved.** Every listed invariant is stated in the construction and shown preserved by every operation, including error paths and recovery.
4. **Failure semantics.** Crash, partial-write, lost-message and restart behaviour is modelled as specified, including repeated or interrupted recovery where the challenge mentions it. Durable and volatile state are distinguished.
5. **Proof obligations.** Every numbered obligation is either discharged, or marked **undischarged** with a specific reason (for example "the expectation argument is not formalised"). Silence counts as failure. Requested counterexamples must be given concretely.
6. **Cost bounds in the construction's own vocabulary.** Each stated bound is restated in terms of the construction's own primitive operations and cost model. The kind of bound (worst-case, amortised or expected, with its randomness model) is preserved, not weakened or silently changed.
7. **No hidden interpreter or opaque encoding.** The structure must not be smuggled in as an uninterpreted blob, string or program that a general-purpose evaluator executes, nor as an encoding whose meaning lives outside the construction. Operations must act on the structure's own state.
8. **Operations on the structure, not on a serialisation.** Pages, chains, slots, inodes, leases, versions and similar parts are represented as such. Serialising to bytes and back between operations does not count.
9. **Identity preserved.** The identity semantics of each challenge are respected. Identity must not be confused with value equality, position, name, slot or display form where the challenge separates them. Where identities are reused (slots, pages, gids), the construction shows why reuse is safe.
10. **Composition guarantees.** In composition challenges, each component is specified independently and used only through its interface. The composite guarantees are proved from those interfaces, and the construction states which guarantees it does *not* provide (for example, no linearizability in challenge 7).
11. **Citations respected.** Behaviour attributed to a real system is not altered. Challenge determinizations, labels and guards are kept distinct from cited behaviour.
12. **Example runs reproduced.** Each challenge's example run, executed against the construction, yields exactly the stated outputs, including error outcomes and outcome sets.
13. **Abstractions honoured, not exploited.** The construction may rely on what a challenge abstracts, but may not use an abstraction to bypass a stated invariant, error or cost bound.

---

## Consistency self-check

Each example was re-run by hand against its own definition and invariants before sealing.

**C1, PostgreSQL HOT.**
- Steps 1 to 3: two tuples, the vacuum sets all-visible, and the index-only scan makes 0 fetches. I6 holds because no xmax is set and xid 100 is committed.
- Step 4: key unchanged and 2 units free → HOT to the next slot, 3. The VM is cleared, so step 5 makes 1 heap fetch.
- Step 6: 1 unit free → HOT to slot 4, and the page is full.
- Step 7: (0,1) and (0,3) are dead to all and (0,4) is live → (0,1) becomes a Redirect to 4 (I3: slot 4 holds a heap-only Normal tuple on the same page) and (0,3) becomes Unused, since only (1,(0,1)) points into the chain (I2). Used = 2.
- Step 8: the lookup follows the redirect to 'a3'.
- Step 9: the key changed → non-HOT with a new index entry. The page has 2 free units, so the version goes on the same page in the lowest Unused slot, 3. Reusing slot 3 is safe because no index entry referenced (0,3) (I2 and I4).
- Step 10: (0,4)'s xmax 103 is committed, so it is invisible. It is not hot_updated, so the walk stops → ∅. Key 5 → (0,3).
- Step 11: the chain from root (0,1) has only (0,4), which is dead → (0,1) becomes Dead and (0,4) Unused. Then the index entry (1,(0,1)) is removed and (0,1) becomes Unused (I4). The remaining tuples have committed xmin and no xmax → all-visible.
- Steps 12 to 13: slot 1 is the lowest Unused slot. HOT holds (key unchanged, 2 units free).
- Step 14: x104's snapshot predates 105 → it sees 'b'.
- Step 15: no removal, because (0,2) is still visible to x104 (obligation 4).
- Step 16: the visible version was updated by 105, which committed after the snapshot → 40001.
- Step 17: (0,2) is dead and its successor (0,1) is live → Redirect(1). The index is unchanged and resolves to 'b2'.

All outputs agree, and I1 to I7 hold at every step (capacity never exceeds 4).

**C2, LMDB.**
- Step 1: slot 1, snap 1.
- Step 2: no reusable page → fresh p1. p0 freed by 2.
- Step 3: p0 needs min snap ≥ 2, but min is 1 → fresh p2. p1 freed by 3.
- Step 4: slot 2. Step 5: both slots occupied → READERS_FULL (obligation 3).
- Step 6: p0 (2) and p1 (3) are blocked by snap 1, and no fresh page is left → MAP_FULL (obligation 4). The abort keeps meta (3, p2).
- Step 7: snapshot 1 = {a} → b NOTFOUND, a = 1.
- Step 8: min snap 3 → p0 (2 ≤ 3) and p1 (3 ≤ 3) are reusable. The lowest is p0. p2 freed by 4, and p2 is in R2's snapshot: not reusable while snap 3 < 4 (I2).
- Step 9: snapshot 3 has no d.
- Step 10: KEYEXIST returns 1 and leaves the tree unchanged. p1 is reusable (3 ≥ 3). The txnids 2, 3, 4, 5 are consecutive commits (I6; the aborted 4 was reused).
- Step 11: dead = 1.
- Step 12: the outcome sets follow the cited flag semantics.

Consistent.

**C3, Kafka.**
- Seqs 0, 1 for pid 7. The retry with seq 1 is ≤ last → Duplicate.
- pid 8: seq 0 is ok. Seq 2 ≠ 0 + 1 → out-of-sequence and fatal.
- LSO: the open transaction's first offset is 0 → read_committed [].
- Fence: ABORT marker at offset 3. The old handle is fenced. No undecided transaction remains → LSO = log end offset = 4 → [z].
- t2: w at 4, open → LSO 4. The group offset is pending (I6). Commit → marker at 5, LSO 6.
- read_committed → z, w; read_uncommitted → x, y, z, w (markers hidden, I3; aborted data excluded from read_committed, I4).

Consistent.

**C4, FoundationDB.**
- Template length is 2 + 10 + 4 = 16 ≥ 14, and the offset 2 plus 10 = 12 ≤ 16 − 4 = 12, so it is valid.
- 105 = 0x69. Ordering (105,0) < (110,1) < (120,0) holds (I1).
- In World A the naive retry gives two e2 entries. In World B it gives one.
- The guard reads `req/r2`. In World A it is present → no-op. In World B it is absent → write. Both worlds end with exactly one e2 (obligation 4).
- Step 5: accessed_unreadable. Step 6: 4 < 14. Step 7: read-only → the future fails.

Consistent.

**C5, InnoDB doublewrite.**
- A torn doublewrite slot leaves the home page untouched, because home writes start only after the doublewrite fsync. Redo LSN 20 > page LSN 10 → applied → v2.
- A torn home page in DETECT_AND_RECOVER: the doublewrite image is intact (fsynced before step 3) → restore v2 with LSN 20, and redo 20 is skipped → v2.
- DETECT_ONLY → unrepaired. OFF → corrupt.
- After step 4 → v2.
- DETECT_ONLY → OFF is not dynamic (cited). LSN 30 > durable 20 → WALViolation (I1).

Consistent.

**C6, asynchronous commit.**
- Scenario A: 20 ms < 600 ms → unflushed commits may be lost. The prefixes are {}, {T1}, {T1,T2}. {T2} alone is excluded (I1, obligation 2).
- Scenario B: the synchronous return implies F ≥ 200 ≥ 100 → both durable (I2).
- Scenario C: 700 ≥ 3 × 200 → T1 durable (I3).
- Scenario D: DROP TABLE is forced synchronous (cited).

Consistent.

**C7, cache leases.**
- Token 1 is issued. The delete at t = 3 clears lease 1 → the set with 1 is Rejected (G1).
- No lease is active at t = 5 → token 2. At t = 6, lease 2 is 1 s old (< L) → Wait (G3).
- Set with 2 matches → Accepted, `ver_read` = 2 ≥ 2.
- Restart: the token counter continues → 3 (I1). The counterexample with reset tokens is noted.
- The set at 11 with token 3 is Accepted, expiring at 71.
- The lost delete after write ver 3 at t = 20 → the Hit(v2) at 21 is within the 60 s bound (G2).
- At t = 72 > 71 the entry has expired and the lease is clear → token 4 → v3.

Consistent.

**C8, 2PC.**
- Both PREPAREs succeed → COMMIT is logged (I1). Co crashes. Prepared effects are invisible (a = 500 to others, I3), and locks block.
- Recovery commits both → 400 and 100 (G1, G2). The second recovery finds nothing prepared, and an explicit COMMIT PREPARED → NoSuchPrepared, read as resolved (G4).
- g2: P2's PREPARE fails because of the temporary-table restriction → P2 rolls back. Co logs nothing → rolls back P1. The balances stay 400 and 100.
- The blocked session is a no-op update and does not change the balances.

Consistent.

**C9, van Emde Boas.**
- The insert trace was recomputed with high/low over 4: 2 is the min; 3 → c0 (summary +0); 4 → c1 {0} (summary +1); 5 → c1 gains 1; 7 → c1 gains 3; 14 → c3 {2} (summary +3); 15 → c3 gains 3. The elements recompose to {2,3,4,5,7,14,15} (I2, I3).
- successor(5): c1.max = 3 > low(5) = 1 → c1.successor(1) = 3 → 4 + 3 = 7.
- successor(7): low 3 = c1.max → summary.successor(1) = 3 → c3.min = 2 → 14.
- predecessor(2): c0.min = 3 is not < 2, summary has no predecessor of 0, and 2 = min → NIL.
- predecessor(3) → min 2.
- predecessor(14): low(14) = 2 = c3.min, so no predecessor inside c3; summary.predecessor(3) = 1 → c1.max = 3 → 4 + 3 = 7.
- Errors: 16 ∉ [0,16); 5 is present; 6 is absent.
- delete(2): min ← 0·4 + c0.min = 3; delete 3 from c0 → c0 empty → summary loses 0. Max stays 15 → {3,4,5,7,14,15}, min 3.

Consistent.

**C10, skip list.**
- Positions: 10:1, 20:2, 30:3, 40:4, 50:5, NIL:6. Level-2 nodes 20 and 40 → spans 2, 2, 2. Level-3 node 20 → spans 2, 4. Every level sums to 6 (I2).
- rank(30) = |{10,20}| = 2. rank(35) = 3. select(4) = 40. [15,45] ∩ keys = {20,30,40} → 3. select(6) > n → error. 30 duplicate → error.
- After delete(20), positions are 10:1, 30:2, 40:3, 50:4, NIL:5. Level 2: H→40 = 3, 40→NIL = 2 (sum 5). Level 3: H→NIL = 5. select(2) = 30. The second delete → NotFound.
- split(35) → {10,30} | {40,50}. concat(R, L): max(R) = 50 ≥ min(L) = 10 → OrderViolation. concat(L, R) restores the post-delete list.

Consistent.

**C11, rename.**
- After the rename, ino 2 is at "cfg" and "cfg.tmp" is gone. Ino 1 has nlink 0 but r is open → "old" (I2, obligation 6).
- Pending namespace operations [create, rename] → the three prefix states. ino 2's data was fsynced → "new" whenever it is reachable. ino 1's data was durable → "old". So readName ∈ {old, new} (I4).
- With fsyncDir: only the full prefix.
- Without fsync(ino 2): model rule (a) allows the empty durable content → violation (obligation 2).
- Hard links: the rename between them is a no-op (cited) → both names remain and nlink stays 2. NOREPLACE with an existing target → EEXIST. sub → sub/x → EINVAL (cited). Unlink → nlink 1 (I1).

Consistent.

**C12, numeric and timestamptz.**
- 10.005 → 10.01 and −10.005 → −10.01 (ties away from zero).
- 99999.995 → 100000.00, which has 6 integer digits > 5 → error. Infinity in numeric(7,2) → error (cited).
- Row 1: 12:00−07 = 19:00Z Apr 2. Plus 1 day → 12:00 MDT Apr 3 = 18:00Z (documented).
- Row 2: plus 24 hours → 19:00Z Apr 3 = 13:00 MDT (documented).
- Row 3: 09:00 MST Mar 31 + 1 month → Apr 30 09:00 local, which is MDT → −06 = 15:00Z.
- Row 4: 23:30−06 Apr 3 = 05:30Z Apr 4.
- 10.01 × 1.5 = 15.015 → 15.02. 99999.99 × 1.00 = 99999.9900 → 99999.99. NaN rate → guard.
- Rate order: 1.00 < 1.5 < 2 < NaN. The display "1.00" is retained, and 1.00 = 1.
- Due order by instant: 18Z Apr 3, 19Z Apr 3, 05:30Z Apr 4, 15Z Apr 30.
- Denver dates: Apr 3 (rows 1, 2, 4) → 15.02 − 10.01 + 1.00 = 6.01; Apr 30 → 99999.99.
- UTC dates: Apr 3 (rows 1, 2) → 5.01; Apr 4 (row 4) → 1.00; Apr 30 → 99999.99.
- Changing TimeZone leaves the instants and the order unchanged (I2).

Consistent.

All twelve examples agree with their definitions and invariants. No challenge was found self-contradictory.
