# H-021 mapper, batch C (round 4)

- Batch: C = round 4, 20 items.
- Items: V4-C1..V4-C12 (withheld), V4-I1..V4-I8 (inventions).
- Files read: `validation/disclosed/withheld/challenges-v4.md`, `validation/disclosed/blind-invention/inventions-v4.md`, and the mapper brief. Nothing else.
- Date: 2026-12-20.
- Working assumption used throughout: a read-only operation is a B transaction that reads at one read version and needs no commit, so it is consistent and aborts nothing. Long-lived logical transactions (PostgreSQL xids, LMDB readers, Kafka transactions) are layered as several B transactions over state that is stored in B.

## Summary

| Id | Name | Grade | Fails | Essence(s) | Single writer? | Dropped |
|---|---|---|---|---|---|---|
| V4-C1 | PostgreSQL heap, HOT, pruning, VM | C(c) | c | Sequence stamp | no | crash/WAL atomicity, VM after recovery |
| V4-C2 | LMDB COW B+tree, reader table, page reuse | E | — | — | yes (one write txn, I1) | NOSYNC/NOMETASYNC crash outcomes, process-death durability |
| V4-C3 | Kafka idempotent + transactional producer | C(c) | c | Sequence stamp | no | broker/coordinator failure, replication |
| V4-C4 | FDB versionstamped keys, commit_unknown_result | C(c) | c | Commit stamp | no | — |
| V4-C5 | InnoDB doublewrite, torn pages | Z | — | — | — | whole item (torn writes, fsync, recovery) |
| V4-C6 | PostgreSQL asynchronous commit | Z | — | — | — | whole item (delayed durability, crash loss) |
| V4-C7 | Look-aside cache with lease tokens | X | — | — | — | — |
| V4-C8 | 2PC over two PostgreSQL participants | X | — | — | — | — |
| V4-C9 | van Emde Boas tree | E | — | — | no | — |
| V4-C10 | Indexable skip list, rank/select/split/concat | G | c (also) | Randomness; Atomic add; (Commit stamp, minor) | no | — |
| V4-C11 | Atomic rename + directory fsync, inode identity | Z | — | — | — | whole item (fsync, crash) |
| V4-C12 | PostgreSQL numeric(7,2) / timestamptz ledger | E | — | — | no | — |
| V4-I1 | Deferred-Choice Bag | C(c) | c | Atomic add | no | persistence of candidate sets |
| V4-I2 | Observer-Quotient Store | X | — | — | — | — |
| V4-I3 | CRT-Sharded Residue Counter | X | — | — | — | — |
| V4-I4 | Clock-Fed Vesting Ledger | E | — | — | no (serial order required by tau) | durable replay log |
| V4-I5 | Digest-Journaled Self-Auditing Map | X | — | — | — | — |
| V4-I6 | Tethered Overlay Map | E | — | — | no (per-key owners) | owner crash/recovery, availability flags |
| V4-I7 | Counter-Signed Twin Journals | X | — | — | — | — |
| V4-I8 | Budget-Certified Range Counter | C(c) | c | Atomic add | no | mid-mutation crash recovery |

## Items

### V4-C1 PostgreSQL heap with HOT chains, pruning and the visibility map
- Ops: begin (allocates next xid, snapshot), insert, update (HOT / non-HOT, SerializationFailure), delete, commit/abort, prune(page), vacuum, lookup, index_only_scan.
- Layout: `heap/<page>/<slot>` -> line pointer or tuple; `idx/<key>/<tid>`; `vm/<page>`; `free/<page>` (pages with a free unit); `xact/<xid>` -> status and commit order; `pins/<page>`.
- (a) lookup: one index range read plus one page range read (a page is a small contiguous key range), so the HOT chain is walked client-side. prune is O(slots on page). vacuum is O(pages + index entries), which is the spec's own bound. Passes.
- (b) lookup: index read, then page read and xact status reads issued together: O(1) round trips. Passes.
- (c) Binding op: `begin` allocates "the next xid" (dense: x100, x101, ...). In B this is a read-modify-write of one counter, so every concurrent begin conflicts. Allocating fresh ids is a listed must-not-conflict case. Fails. Snapshots can be ordered by the same stamp: commit(x) records a commit-order stamp in `xact/x`, begin records its own stamp, visibility = "xmin's commit stamp < snapshot stamp", so no range read of in-progress xids is needed. Insert placement on "lowest-numbered page with a free unit" is a challenge determinization that makes TIDs order-dependent, so that conflict is required. SerializationFailure is a spec-required per-row conflict.
- (d) vacuum is atomic per the failure abstraction. At large sizes it is done shadow-style: stage pruned page images under a vacuum-epoch prefix over many B transactions (writers dual-write staged pages after reading one rarely-written epoch key), then flip one key. Prune decisions stay valid because the horizon only moves forward. Passes.
- Grade C(c). Essence: Sequence stamp (dense xids; also gives commit order). If xid density is relaxed, Commit stamp suffices.

### V4-C2 LMDB copy-on-write B+tree with reader lock table and page reuse
- Ops: begin(rdonly/rw), get, put (NOOVERWRITE, MAP_FULL), del, commit, abort, reset/renew, reader_check, scan.
- Layout: `page/<id>` -> node (immutable while reachable from any occupied snapshot); `meta` -> (txnid, root); `freed/<freer txn>/<page>`; `readers/<slot>` -> (pid, snap); `alloc/...`.
- (a) get: O(h) pages; put: O(h) page copies; begin: O(maxreaders = 126) slot read; commit: one meta write (dirty pages were written earlier under fresh page ids). Passes.
- (b) get/put: O(h) = O(log_B n) dependent page reads, as in the natural design. Passes.
- (c) Single writer (I1; writers block). Readers read immutable pages, so they never conflict with the writer; this is what the reuse rule I3 guarantees. Binding op: reader `begin` claiming a slot. The exact `MDB_READERS_FULL` outcome makes slot claiming a bounded-pool check, so claims are serialized (LMDB itself takes a mutex here). The writer's read of the reader table to find `min(snap)` is ordered against reader begins by the spec (example steps 6 and 8). Passes, recorded as required serialization.
- (d) A long-lived reader spans many B transactions but only ever reads immutable pages; the 5 s limit is not hit. Commit is O(1) in B. Passes.
- Grade E. Process liveness for `reader_check` is an environment input. Crash outcomes are dropped.

### V4-C3 Kafka idempotent and transactional producer with read_committed consumers
- Ops: initTransactions (epoch bump, fence, abort), begin/commitTransaction/abort, send (seq dedup), sendOffsetsToTransaction, timeout(now), fetch(read_committed / uncommitted), LSO.
- Layout: `log/<P>/<offset>` -> entry; `seq/<pid>/<P>`; `coord/<tid>`; `open/<P>/<first offset>` (undecided txns); `grp/<g>`.
- (a) send: O(1) keys; fetch: O(returned + aborted skipped); LSO: `open/<P>` first key or log end. Commit: O(partitions) markers. Passes.
- (b) O(1) round trips per op. Passes.
- (c) Binding op: send/marker append. `send` returns a dense offset (0, 1, 2, ... in the example; markers take offsets). Under B every append reads and bumps the partition's end-offset counter, so appends from different producers conflict. Log appends where only commit order matters are a listed must-not-conflict case. Fails. Dedup per (pid, P) and epoch fencing per tid are per-identity checks, required by the spec.
- (d) A Kafka transaction spans many B transactions; commit writes markers and offsets only. Passes. `timeout(now)` takes time as an argument, so no clock is needed.
- Grade C(c). Essence: Sequence stamp (dense per-partition offsets assigned at commit and returned). Commit stamp alone is not dense.

### V4-C4 FoundationDB versionstamped keys under commit_unknown_result
- Ops: begin, get, get_range, set, clear, set_versionstamped_key, get_versionstamp, commit (incl. commit_unknown_result), on_error.
- Layout: queue entries `q/<stamp>`; guard keys `req/<r>`.
- (a)/(b) append O(1); range read O(log n + m). Pass.
- (c) Binding op: append. Without a database-assigned stamp a client must read the queue tail or a counter to make a unique ordered key, so all appends conflict. The spec requires that concurrent appends never conflict (obligation 2). Fails. The guarded retry (`req/r` read and write) is a per-request conflict and needs nothing new.
- (d) Passes. commit_unknown_result is a two-world outcome that B's model does not produce; the guarded retry is plain B.
- Grade C(c). Essence: Commit stamp (this is exactly the cited primitive, including `accessed_unreadable` and the post-commit future).

### V4-C5 InnoDB doublewrite buffer — Z: torn-page and fsync recovery only. A possible core (a page-image log keyed by LSN) is ordinary B keys.
### V4-C6 PostgreSQL asynchronous commit — Z: delayed durability and crash loss only. Core is a commit-ordered log, which needs Commit stamp at most.
### V4-C7 Look-aside cache with lease tokens — X (ill-posed per brief).
### V4-C8 Two-phase commit over two PostgreSQL participants — X (ill-posed per brief).

### V4-C9 van Emde Boas tree
- Ops: member, insert (AlreadyPresent), delete (NotPresent), minimum, maximum, successor, predecessor; node-field observers.
- Layout: `x/<k as fixed-width big-endian>`. The vEB node fields (min, max, summary, clusters) are a canonical function of the set and are computed on demand by range reads over the sub-universe.
- (a) member/insert/delete: one key. successor/predecessor: `get_range(x+1, u, limit 1)` or reverse. min/max: one limit-1 range read. Node-field observers read data proportional to the fields reported. Passes. The O(lg lg u) step bound is a RAM step count and is not graded.
- (b) O(1) round trips. Passes.
- (c) Inserts of different values touch different keys. successor's read range ends at the found key, so it conflicts only with inserts in that gap, which change its answer. Passes.
- (d) Passes.
- Grade E.

### V4-C10 Indexable skip list with rank, select, split and concatenate
- Ops: insert, delete, search, rank, select, range_count, split, concat; per-level pointer and span observers.
- Layout: `node/<list-birth-id>/<key>/<level>` -> forward pointer; separate `span/<...>/<level>` keys so pointer reads do not conflict with span updates; `list/<id>` -> header.
- (a) With stored spans, rank/select/range_count sum spans along one search path: O(log n) expected keys. split/concat change O(MaxLevel) pointers and spans; nodes stay at their physical keys, so nothing is moved. Without spans, rank is a scan. Passes with spans.
- (b) Search is O(log n) expected dependent hops, as in the natural design. Passes.
- (c) Binding op: insert/delete. Every insert adds 1 to the span crossing its position at every level above its own; at the top levels that is the same few header spans for all inserts. In B that is a read-modify-write hot spot. Fails without a blind add. Creating a list by split needs a fresh list id (counter); Commit stamp removes that minor conflict.
- (d) Passes.
- Grade G: the spec makes the levels independent coin flips (expected bounds, oblivious adversary, "the random source" is part of the state), and B has no randomness. A key hash is not independent of the adversary. Also C(c), fixed by Atomic add.
- Needs: Randomness (fair coin per insert); Atomic add (span maintenance).

### V4-C11 Atomic rename + directory fsync — Z: fsync and crash ordering only. Core (an atomic name -> inode swap with stable inode ids) is one B transaction plus an id per inode (Commit stamp at most).

### V4-C12 PostgreSQL ledger of numeric(7,2) amounts and timestamptz due times
- Ops: insert (UniqueViolation, NumericFieldOverflow after rounding), shift(interval in session TZ), scale (ties away from zero, NaNRate), setTimeZone, show, orderByRate, orderByDue, dailyTotals, eq.
- Layout: `row/<id>` -> (UTC instant, amount as a decimal digit string with scale, rate digits with display scale); `idx_due/<instant>/<id>`; `idx_rate/<order-preserving numeric encoding, NaN last>/<id>` (equal values like 1.00 and 1 encode the same, while display scale stays in the row); `session/<s>/tz`.
- (a) insert/shift/scale: O(1) keys plus index maintenance; orderBy*: O(n) index walk (the spec's bound); dailyTotals for one date range: O(log n + m). Decimal and calendar arithmetic is client code over digit strings; the tz rules are static data, not a clock. Passes.
- (b) O(1) round trips. Passes.
- (c) Rows with different ids touch different keys; index entries are per-row. Passes.
- (d) Passes.
- Grade E.

### V4-I1 Deferred-Choice Bag
- Ops: insert, pick (ticket), remove (Contradiction), resolve (min feasible), size, contains (Yes/No/Maybe), candidates.
- Layout: `pool/<x>` -> insertion position; `tick/<t>` -> pick position; `res/<t>`; `next`; `size` (|E|); a segment tree over ticket order holding slack(t) = |E ∩ inserted-before-pick(t)| − #tickets up to t, with range-add and min. Candidate sets are implicit (C(t) = pool elements inserted before t's pick), so pick is O(1), with no copy.
- (a) Feasibility is a Hall condition on nested prefixes: remove = range add plus min, O(log n) keys. resolve scans pool elements in an insertion-position window, within the spec's O(|T|·|E|) budget. Passes.
- (b) O(log n) round trips. Passes.
- (c) pick/remove/resolve read global feasibility and the Empty/Contradiction outcomes depend on order, so their mutual conflicts are required. Insert vs pick is ordered by the spec (step 10: d is not a candidate). Binding op: insert vs insert. Both must bump `size`, a read-modify-write of one key, although unrelated inserts commute. Fails. With a blind add, an insert only reads `pool/<x>` and `next`, which picks write and inserts do not.
- (d) Passes.
- Grade C(c). Essence: Atomic add.

### V4-I2 Observer-Quotient Store — X (ill-posed per brief).
### V4-I3 CRT-Sharded Residue Counter — X (ill-posed per brief).

### V4-I4 Clock-Fed Vesting Ledger
- Ops: grant, withdraw, freeze (each takes caller time t, ClockRegression if t < tau), vested_at (Settled/Provisional), available.
- Layout: `tau`; `grant/<id>` -> (A, s, c, e, created, f, W) as exact rationals (numerator and denominator digit strings).
- (a)/(b) O(1) keys and round trips. vested is computed from inputs, so sizes stay polynomial and well under 100 KB. Pass.
- (c) Every mutation reads and writes `tau`. The spec requires this order: withdraw(6, h) and withdraw(5, g) give different outcomes in the two orders (ClockRegression), so the conflict is required. Observers only read. Passes.
- (d) Passes.
- Grade E. Time is an input, not a clock, so the item is not G.

### V4-I5 Digest-Journaled Self-Auditing Map — X (ill-posed per brief).

### V4-I6 Tethered Overlay Map (two owners)
- Ops: B.put, B.delete, O.override/hide (expect = bv(k)), O.retether, O.release, read, orphans, effective_keys.
- Layout: `base/<k>` -> (bv, bval); `ov/<k>` -> (value | tombstone, tether); `orph/<k>` (orphan index); the owners use disjoint prefixes, and only the orphan index is written on B's update path.
- (a) read: two keys; orphans: range read of `orph/`, output-sensitive; effective_keys: O(n), because its output can be all keys. Passes.
- (b) O(1). Passes.
- (c) B.put(k) reads `ov/k` to maintain `orph/k`, so it conflicts with O's ops only on the same key. Those are required: a per-key expected-version check, whose result depends on order. Different keys never conflict. Passes.
- (d) Passes.
- Grade E. The availability flags upB/upO are inputs to `read`; owner crash and backup restore are dropped.

### V4-I7 Counter-Signed Twin Journals — X (ill-posed per brief).

### V4-I8 Budget-Certified Range Counter
- Ops: insert, delete (Absent), count(l, r, b) -> certified interval and token, resume(token, b) (StaleToken).
- Layout: `cnt/<depth>/<index>`; `version`.
- (a) count reads only nodes on the boundary paths of l and r−1, O(min(b, 2h−1)) keys. insert/delete update h+1 counts. Passes.
- (b) The boundary-path node ids are known from (l, r) without reading anything, so one batched read covers all expansions: O(1) round trips. Passes.
- (c) Binding op: insert. Every insert increments the root count (and the top-level counts) and `version`, so in B all mutations conflict on those keys. Inserts of different keys commute, and version is observed only through equality. Fails. delete's Absent check reads only its own leaf.
- (d) Passes.
- Grade C(c). Essence: Atomic add (counts and version; version could also be a Commit stamp written blind).

## Essences proposed

1. **Commit stamp.** Ops: `set_stamped_key(template, offset, v)` / `set_stamped_value(k, template, offset)`, which write the transaction's commit stamp into the key or value at commit; `get_stamp()` returns a future that resolves after a successful commit. Stamps are unique and strictly increase in commit order. Cost: O(|key|) per mutation, no extra round trip. Conflicts: none (adds no read conflict); a stamped key is unreadable in its own transaction. Irreducible: B has no system-assigned values. A layered unique, ordered id needs a shared counter or a tail read, which conflicts. Needed by: V4-C4 (primary); V4-C10 (list ids, minor); V4-C1 if xid density is relaxed.
2. **Sequence stamp (dense).** Op: `stamp_seq(c, template, offset)`, which at commit increments the named counter `c` by 1 on the server and writes the new value into a key or value; the value is returned by a post-commit future. Values per counter are dense and follow commit order. Cost: O(1), serialized only inside the server. Conflicts: only with transactions that read `c`. Irreducible: a Commit stamp is not dense. Turning stamps into dense ranks needs an order-statistic read at commit, and the value must be returned to the caller. Needed by: V4-C1 (dense xids and commit ordering), V4-C3 (dense partition offsets).
3. **Atomic add.** Op: `add(k, delta)`, a blind server-side integer add (absent counts as 0). Cost: O(1). Conflicts: with readers of `k` only, not with other adds. Irreducible: B has no server-side arithmetic, so a client add is read-modify-write and every pair of increments conflicts. Needed by: V4-C10 (spans), V4-I1 (pool size), V4-I8 (trie counts, version).
4. **Randomness** (G need). Op: `coin()` or `random_bytes(n)`, independent of the operation sequence (oblivious adversary). Cost: O(1). Conflicts: none. Irreducible: B and clients are deterministic and there are no secrets, so any derived "random" value is a function of the inputs the adversary chooses. Needed by: V4-C10.

## Totals (recounted from the summary table)

E = 5 (C2, C9, C12, I4, I6); C = 5 (C1, C3, C4, I1, I8); G = 1 (C10); O = 0; X = 6 (C7, C8, I2, I3, I5, I7); Z = 3 (C5, C6, C11). Total 20.
