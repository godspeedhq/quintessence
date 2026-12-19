# H-020 mapping, batch C (round 4, 20 items)

- **Batch:** C, round 4.
- **Items:**
  - V4-C1 to V4-C12 (withheld challenges v4);
  - V4-I1 to V4-I8 (blind inventions v4).
- **Files read:**
  - `research/hypotheses/H-020-three-primitives.md` (T3 definition, plus Amendments A1 and A2);
  - `validation/disclosed/withheld/challenges-v4.md`;
  - `validation/disclosed/blind-invention/inventions-v4.md`.
- **Date:** 2026-12-19.
- **Mapper:** H-020 mapper (desk exercise [IA]).

## Conventions used throughout

- **"P3 radix trie".** This is the named deterministic stand-in for expected-O(1) hashing.
  - It is a 16-ary trie, one nibble per level, stored in P3 word arrays.
  - Lookup, insert and delete take O(|k|) word steps, worst case. That is independent of n.
  - Space is O(total key bytes) words, with a constant-factor overhead.
  - P3's word size is fixed at 64 bits, so a key of one word costs ≤ 16 steps, which is O(1).
  - Where a challenge asks for "O(1) expected" on a key, this meets it **strictly** (no log factor) and deterministically.
- **P1 alone** gives O(log n + |k|) per point access. Used without the trie, that is lenient-E and strict-C against an O(1) bound.
- **Trusted-layer flag.**
  - It is "yes" whenever a stated invariant holds only if every writer goes through the layer.
  - That is true of every item below that has structural invariants. "No" is used only where the item has no writer-dependent invariant.
- **Amendment A1 (Z).**
  - Crash, torn-write, corruption, device, fsync and recovery requirements are dropped before grading, and are listed in the `Z-dropped` column.
  - An item whose core is only such behaviour gets Z.
  - Atomicity of an operation, as distinct from durability, is not dropped.
- **Amendment A2.** "Missing primitive" is filled only for C and G items.

## Summary table

| Id | Name | Lenient | Strict | Primitives | Binding op | Trusted layer | FDB limit bites | Z-dropped | Missing primitive |
|---|---|---|---|---|---|---|---|---|---|
| V4-C1 | PostgreSQL heap, HOT, VM | E | E | P1, P3 | `vacuum` (O(pages + index entries) scan + in-place deletes) | yes | yes: `vacuum` as one atomic op over a whole table | WAL crash abstraction; VM soundness after crash (part of oblig. 6) | |
| V4-C2 | LMDB CoW B+tree, reader table | E | E | P2, P3 (P1 for meta) | `put` (h page copies via P3 bulk copy) | yes | no | NOSYNC / NOMETASYNC crash outcome sets, `Corrupt`; system-crash semantics; `ENOSPC`/`EIO` (oblig. 6) | |
| V4-C3 | Kafka idempotent + transactional producer | E | E | P1, P2, P3 | read_committed `fetch` (O(returned + skipped)) | yes | mild: abort-bit marking of a huge transaction (can be chunked) | coordinator-log durability assumption | |
| V4-C4 | FDB versionstamped keys, commit_unknown_result | E | E | P1, P2 | `get_range` (O(log n + m)) | yes | no (the 5 s rule is modelled, with caller-fed time) | client crash before commit (no effect) | |
| V4-C5 | InnoDB doublewrite, torn pages | Z | Z | — | — | — | — | whole core: torn sectors, doublewrite, checksums, fsync count, recovery | |
| V4-C6 | PostgreSQL asynchronous commit | Z | Z | — | — | — | — | whole core: flush pointer, crash outcome sets, recovery | |
| V4-C7 | Look-aside cache with leases | X | X | — | — | — | — | — | |
| V4-C8 | 2PC over two PostgreSQL participants | X | X | — | — | — | — | — | |
| V4-C9 | van Emde Boas tree | E | E | P3 | every op, worst-case O(lg lg u) | yes | no | none (volatile) | |
| V4-C10 | Indexable skip list | G | G | P3 (+ coins) | level choice at `insert` | yes | no | none (volatile) | P4 coin source: `coin() → 64 uniform bits`, O(1), independent of inputs and history |
| V4-C11 | Atomic rename + dir fsync, inodes | Z | Z | — | — | — | — | whole core: protocol P under crash, durable namespace and content, 2 fsyncs | |
| V4-C12 | PG ledger numeric(7,2) / timestamptz | E | E | P1, P3 | `insert` / `shift` / `scale` (O(log n) index maintenance) | yes | yes: `orderBy*` / `dailyTotals` whole-table read in one snapshot | none (durability is out of scope in the text) | |
| V4-I1 | Deferred-Choice Bag | E | E | P1, P3 | `remove` / `resolve` / `contains` (one alternating search, O(\|T\|·\|E\|)) | yes | yes: one search on a large bag exceeds 5 s | persisting candidate sets across a crash | |
| V4-I2 | Observer-Quotient Store | X | X | — | — | — | — | — | |
| V4-I3 | CRT-Sharded Residue Counter | X | X | — | — | — | — | — | |
| V4-I4 | Clock-Fed Vesting Ledger | E | E | P1, P3 | `withdraw` / `vested_at` (O(1) rational ops + id lookup) | yes | no | durable-log replay with recorded times | |
| V4-I5 | Digest-Journaled Self-Auditing Map | X | X | — | — | — | — | — | |
| V4-I6 | Tethered Overlay Map | E | E | P3 (P1 optional) | `orphans()` (O(\|orphans\|)) | yes (ownership separation T3) | no | oblig. 5: bv monotonicity across B's crash/restore | |
| V4-I7 | Counter-Signed Twin Journals | X | X | — | — | — | — | — | |
| V4-I8 | Budget-Certified Range Counter | E | E | P3 | `count(l,r,b)` (O(min(b, 2h−1))) | yes | no | crash mid-mutation recovery of B1 | |

---

## V4-C1. PostgreSQL heap with HOT chains, pruning and the visibility map

- **Requirements.**
  - Operations: begin, insert, update (HOT or non-HOT), delete, commit, abort, prune, vacuum.
  - Observers: lookup, index_only_scan, seqscan.
  - Invariants I1–I7. RR snapshot semantics with SerializationFailure and WouldBlock.
  - Costs:
    - HOT update: 0 index inserts, 1 heap page;
    - non-HOT update: 1 insert per index;
    - prune: O(lp on page);
    - lookup: O(descent + reachable chain);
    - index-only scan: 0 heap fetches on all-visible pages;
    - vacuum: O(pages + index entries).
- **Z-dropped.** The WAL crash abstraction, and "VM bits satisfy I6 after recovery".
- **Layout.**
  - P3 array `heap`: page p is a fixed region of `cap` slot records. Each record holds the lp state, xmin, xmax, ctid, key, flags and val. Under the challenge's 1-unit tuple abstraction, val fits a fixed slot width.
  - P3 array `vm`: 2 bits per page. P3 array `xstatus` indexed by xid. P3 array `freeunits` per page, with a 64-ary summary bitmap.
  - The B-tree index `(key, page, slot)` is stored as B-tree nodes in P3 arrays, as for LMDB pages.
  - Snapshots go in P1 `snap/<xid>`, and `pins` in a P3 array.
- **Costs.**
  - HOT update touches only page p's region: 0 index writes. Non-HOT update does 1 B-tree insert, O(log n).
  - prune is a linear pass over p's region: O(cap).
  - lookup is O(log n) descent plus O(1) per chain hop.
  - index_only_scan reads the vm word O(1) and does no heap read.
  - vacuum is a linear scan of all page regions plus one leaf-level walk of the index B-tree, deleting dead entries in place at O(1) each: O(pages + entries).
  - insert placement ("lowest page with a free unit") uses ctz on the summary bitmap, O(log_64 pages). No bound is given for it.
  - All of this meets the reference within O(1), so strict E.
- **Guarantees.** MVCC visibility, snapshots and serialization errors are model data, decided by the layer inside one T3 transaction per operation. Operation atomicity comes from T.
- **Grade.** E / E.
- **FDB.** One `vacuum` over a large table, as one atomic operation, exceeds 5 s / 10 MB.

## V4-C2. LMDB copy-on-write B+tree with reader lock table and page reuse

- **Requirements.**
  - Single writer. Lock-free snapshot readers with `READERS_FULL`.
  - CoW path copy with lowest-reusable-page allocation; `MAP_FULL`, `KEYEXIST`, `EACCES`, `BAD_TXN`.
  - reset/renew, reader_check, the reuse rule I3, snapshot stability I4.
  - Costs:
    - get: O(h) page reads;
    - put/del: O(h) copies;
    - begin: O(maxreaders);
    - commit: O(dirty) + meta.
  - Space grows under long readers.
- **Z-dropped.**
  - The crash outcome sets for the default, NOMETASYNC and NOSYNC flags, including `Corrupt`.
  - `ENOSPC`/`EIO`.
  - Obligation 6.
  - Process death is kept, as an owner-liveness input to `reader_check`.
- **Layout.**
  - P3 array `pages`: page id × B words. Search within a page is a binary search on words.
  - P3 arrays for `readers[maxreaders]`, for `reusable` (a hierarchical bitmap) and for `allocated`.
  - P2 log `freed`: entries (txnid, page) in txnid order, which is monotone.
  - P1 `meta`.
- **Costs.**
  - get is h × O(log B) word steps, the same as a mmap read plus an in-page search.
  - put copies h pages with bulk copy, O(hB), as LMDB copies pages.
  - Allocation is ctz on the bitmap, O(log_64 cap) per page, absorbed by the O(B) copy.
  - When min-snap rises, the layer reads `freed` from its head, sets the reusable bits and calls `trim_prefix`: amortised O(1) per page.
  - begin scans readers, O(maxreaders). commit is O(dirty) + 1 meta write.
  - Space is the live tree plus freed pages retained, as stated.
- **Guarantees.** Snapshot stability holds because the reuse rule keeps any page reachable from an occupied snapshot. "Writer blocks" is an outcome.
- **Grade.** E / E.

## V4-C3. Kafka idempotent and transactional producer with read_committed consumers

- **Reading.** Replication and brokers are abstracted. What remains is a per-partition log, a coordinator table, and epoch fencing as data. `timeout(now)` takes caller-fed time.
- **Requirements.**
  - Sequence dedup, with Duplicate or OutOfOrderSequence (fatal).
  - initTransactions with epoch bump, fencing and abort of the old transaction.
  - Markers occupying offsets. LSO. read_committed filtering.
  - sendOffsetsToTransaction applied atomically on commit.
  - The multi-valued in-flight commit.
  - Costs:
    - dedup: O(1);
    - commit/abort: O(partitions) markers;
    - fetch: O(returned + aborted skipped);
    - state: O(producers × partitions).
- **Z-dropped.** The coordinator-log durability assumption.
- **Layout.**
  - P2 log per partition: entries Data or Marker. The offset is the P2 offset.
  - P3 array `lastSeq[pid × partition]`. PIDs are coordinator-allocated and dense.
  - P1 `coord/<tid>` and `ongoing/<partition>/<firstOffset>` for the LSO.
  - P3 bit array `aborted[partition][offset]`.
  - P1 `group/<g>`.
- **Costs.**
  - dedup is one P3 read, O(1).
  - commit/abort appends one marker per partition and, in the same transaction, updates coord and group offsets.
  - On abort, the layer sets the aborted bits for the transaction's data offsets. That costs O(1) per entry, amortised against each entry's send.
  - LSO is `range(ongoing/P, limit 1)`, O(log n).
  - fetch is a P2 read up to LSO, filtered by bit: O(returned + skipped).
- **Guarantees.**
  - Fencing, I1–I6 and the commit atomicity across partitions and group offsets come from one T transaction.
  - The race is represented as two serial orders, commit-then-init and init-then-commit.
- **Grade.** E / E.
- **FDB.** The abort marking of a very large transaction can exceed 10 MB, but it can be chunked lazily.

## V4-C4. FoundationDB versionstamped keys under commit_unknown_result

- **Reading.** The challenge's database is modelled as data:
  - versions, read-conflict ranges and the conflict rule are layer state;
  - each modelled FDB call is one T3 transaction;
  - the 5 s rule uses caller-fed `startTime` and `now`.
- **Requirements.**
  - I1 and I2 (unique, increasing versionstamps embedded at the offset).
  - The conflict rule I3. Concurrent vs-appends do not conflict.
  - accessed_unreadable, InvalidVersionstampOffset, and get_versionstamp semantics.
  - Two worlds after commit_unknown_result.
  - Costs: set_vs O(|key|) with no read-conflict range; range read O(log n + m).
- **Z-dropped.** "Client crash before commit has no effect".
- **Layout.**
  - P1 `db/<key>` and `w/<key>/<cv>` (a write index for conflict checks).
  - P1 `clock` holds the next (cv, order).
  - P2 log `tx/<id>` holds pending operations, including vsOps.
- **Costs.**
  - set_vs appends to the transaction's P2 log, O(|key|), and records no read range.
  - Commit checks each read range R by `range(w/R, versions in (rv, cv])`, O(log n + hits). It then installs versionstamps.
  - get_range is O(log n + m).
- **Guarantees.**
  - Two appends conflict only if one read the other's key; vs-appends read nothing.
  - commit_unknown_result is an explicit outcome with both worlds. The guarded retry is a layer pattern.
- **Grade.** E / E.

## V4-C5. InnoDB doublewrite buffer and torn-page recovery

- **Z.** The core is entirely sector tearing, doublewrite images, checksum detection, the fsync count per batch and recovery outcomes. All of these are A1-dropped. Without them only `setMode`/NotDynamic and the WAL ordering rule remain, which is not the item.
- **For the record (pre-A1).** A model with P3 sector arrays, a P2 redo log and `crash(at, choice)` as an operation met every count stated: 2 writes per page, 2 fsyncs per batch, recovery O(dw + redo).

## V4-C6. PostgreSQL asynchronous commit

- **Z.** The core is the flush pointer, durable vs acknowledged, the crash outcome set (prefixes), the 3·delay durability window and recovery. All of these are A1-dropped.
- **For the record (pre-A1).** A model with a P2 WAL, F in P3 and caller-fed time gave async commit O(1), with the outcome set described by the range [F, end].

## V4-C7. Look-aside cache with lease tokens (pre-registered X)

- **X.** On T3, a store and a cache in one keyspace would make the lease protocol trivial (a single transaction). The persisted token counter is a P3 word. Lease and TTL would need caller-fed time, and the store/cache independence and loss are distribution, so it would likely be O.

## V4-C8. Two-phase commit over two PostgreSQL participants (pre-registered X)

- **X.** T3's cross-key transactions make the atomicity trivial if both participants live in one store. Its core is independent participants and message loss, so it would be O.

## V4-C9. van Emde Boas tree

- **Requirements.**
  - member, insert (OutOfUniverse, AlreadyPresent), delete (NotPresent), minimum, maximum, successor, predecessor.
  - Each worst-case O(lg lg u), including the error checks. Space O(u). Atomic operations.
- **Layout.**
  - One P3 array holds the whole recursive structure in a static layout.
  - A node of universe u is [min, max, summary vEB(↑√u), clusters 0..↑√u−1 of vEB(↓√u)] at offsets computed from a precomputed size table per level. There are lg lg u levels, so the table is O(lg lg u) words.
  - min/max use a NIL sentinel word. high/low/index use shifts and masks.
- **Costs.**
  - Each CLRS step is O(1) word operations plus one recursive descent. The recurrence T(u) = T(↑√u) + O(1) is kept exactly, so O(lg lg u) worst case.
  - member gives AlreadyPresent and NotPresent within the bound.
  - Space is O(u) words.
- **Guarantees.** Each operation is one T3 transaction, so a partial operation is never observable.
- **Grade.** E / E.

## V4-C10. Indexable skip list with rank, select, split and concatenate

- **Requirements.**
  - insert, delete, search, rank, select, range_count, split and concat.
  - Spans per level. I4: levels never change after insertion.
  - Expected O(log n) over independent fair coins, against an oblivious adversary. Expected O(n) space.
  - The candidate must not claim worst-case bounds.
- **Layout (given coins).** P3 node arrays: key, level, then forward[i] and span[i] for each level. A P3 header with MaxLevel pointers.
- **Costs given coins.** Pugh's algorithms run unchanged on P3, so every operation is expected O(log n), matching strictly.
- **Deterministic substitute.**
  - A deterministic 1-2-3 skip list, or an augmented balanced tree, meets O(log n) worst case. But it must promote and demote levels, which violates I4 and changes the level/pointer observers.
  - With levels fixed at insertion and chosen deterministically, an adversary that deletes the high-level nodes leaves long level-1 runs, so search becomes Θ(n).
  - So no deterministic method meets both I4 and the bound.
- **Grade.** G / G: it needs randomness, which T3 excludes. Caller-supplied coins would be outside T3.
- **Missing primitive (A2).** **P4 coin source**: `coin() → 64 uniformly random bits`, O(1) per call, independent of all inputs and stored state (oblivious adversary). It is not secret.
  - Irreducible: T3 is deterministic.
  - General: it serves treaps, randomised hashing and randomised BSTs.

## V4-C11. Atomic file replacement by rename plus directory fsync

- **Z.** The core is protocol P under the pessimistic crash model, durable vs pending namespace and content, the 2-fsync cost and the post-crash state set. All of these are A1-dropped. The remaining volatile namespace semantics (rename errors, the hard-link no-op, exchange, nlink) are a thin hashed-directory layer and not the item.
- **For the record.** The volatile part maps E/E. Directories go in a P3 radix trie on names, which is O(|name|) and independent of directory size. Inodes go in P3.

## V4-C12. PostgreSQL ledger of numeric(7,2) amounts and timestamptz due times

- **Requirements.**
  - insert (UniqueViolation, NumericFieldOverflow after ties-away rounding), shift (months → days → µs, local-time preserving, clamping; Denver example), scale (NaNRate guard), setTimeZone.
  - show with display scale retained. orderByRate (NaN max), orderByDue, dailyTotals by local date, eq ignoring scale.
  - Costs:
    - insert, shift, scale: O(log n);
    - orderBy: O(n);
    - dailyTotals: O(n), or O(log n + m) for one range;
    - arithmetic: O(digits), no floating point.
- **Layout.**
  - P1 `row/<id>` holds due as int64 µs UTC, amount as int64 hundredths (or a NaN tag), and rate as a decimal limb string with its display scale.
  - P1 `due/<BE int64>/<id>` and `rate/<order-preserving numeric encoding: sign, exponent, digits, NaN = 0xFF>/<id>`.
  - P1 `tz/<zone>/<transition instant>` holds the offset rules (tz data as data, not a clock).
- **Costs.**
  - Point operations are O(log n + |k| + |v|), equal to the reference B-tree O(log n).
  - Decimal multiply uses 32-bit limbs in P3 words (full products from 64-bit multiply mod 2^64): O(digits²) for the product. That is within O(digits) only for bounded rate precision; the stated rate inputs are bounded.
  - The tz offset lookup is O(log transitions).
  - orderBy is one range read, O(n). dailyTotals is a range read with local-date grouping, O(n), or O(log n + m).
- **Guarantees.** I1–I5 hold by layer checks inside one transaction, so a failed operation is aborted and changes nothing.
- **Grade.** E / E.
- **FDB.** Whole-table snapshot reads exceed 10 MB / 5 s on large tables.

## V4-I1. Deferred-Choice Bag

- **Requirements.**
  - insert, pick, remove (Contradiction), resolve (min-rule, idempotent), and the three-valued `contains`, `candidates` and `size`.
  - I1–I3. No world enumeration.
  - Costs:
    - pick: O(1) amortised + O(|E|) copy;
    - remove, resolve, contains: one alternating search, O(|T|·|E|);
    - size: O(1).
- **Z-dropped.** "A durable implementation must persist candidate sets" (crash persistence).
- **Layout.**
  - A P3 radix trie maps value to a dense element id. Ids are reused only after removal, when they are in no C.
  - P3 bitset per ticket: C(t) is ⌈ids/64⌉ words.
  - P3 matching arrays `M_T[t]` and `M_E[e]`.
  - P1 `R/<t>` holds resolved tickets. P3 counters for next, |E| and |T|.
  - The layer keeps BFS queues in scratch P3 arrays.
- **Costs.**
  - pick bulk-copies the E bitset, O(|E|/64), and runs one augmenting search to saturate t, within the allowance.
  - remove clears x's bit in every C, O(|T|), then runs one augmenting search, O(|T||E|).
  - resolve runs one alternating BFS from the free E-vertices, which marks the feasible y in C(t). The min is found by ctz over C(t) ∧ feasible, O(|E|/64).
  - contains uses the same BFS classification. size is |E| − |T|, O(1).
- **Grade.** E / E.
- **FDB.** One search on a large bag exceeds 5 s.

## V4-I2. Observer-Quotient Store (pre-registered X)

- **X.** put would use a P3 radix trie on the tuple of observer outputs (deterministic O(|O|·|value|)), and unregister would re-bucket O(|S||O|). It would likely be E with a trusted layer.

## V4-I3. CRT-Sharded Residue Counter (pre-registered X)

- **X.** The residues are P3 words, the delta log is P2 with `trim_prefix`, and CRT is RAM arithmetic, so the costs would match. Owner separation would rest on the trusted-layer flag.

## V4-I4. Clock-Fed Vesting Ledger

- **Requirements.**
  - grant, withdraw (Insufficient), freeze (clawback), ClockRegression on t < τ, failures not moving τ.
  - vested_at with Settled/Provisional and NotYetGranted. Exact ℚ.
  - Costs: O(1) rational operations per grant, with polynomial-size numbers.
- **Z-dropped.** "A durable log must be replayed with recorded times" (recovery procedure).
- **Reading.** Time is an explicit argument, not a clock, so it is within T3.
- **Layout.**
  - A P3 radix trie maps id to a grant slot.
  - P3/P1 grant record: A, s, c, e, created, f and W as big rationals (limb arrays).
  - A P1 word for τ.
- **Costs.**
  - The id lookup is O(|id|). vested is computed from the inputs with O(1) big-rational operations: one multiply, one divide and one gcd, over polynomial-size limbs. That matches.
  - A failed operation aborts the T3 transaction, so τ is unchanged.
- **Guarantees.** V1–V3 hold by layer logic.
- **Grade.** E / E.

## V4-I5. Digest-Journaled Self-Auditing Map (pre-registered X)

- **X.** It would now be Z under A1: per-key adversarial crash and torn values are its whole core.

## V4-I6. Tethered Overlay Map

- **Requirements.**
  - B.put/B.delete and O.override/hide/retether/release with TetherMismatch.
  - read with Base, Overridden, NotFound, Orphaned, Unverified and the Unavailable outcomes. orphans(), effective_keys().
  - T1–T3, with owner separation.
  - Costs:
    - all operations: O(1) expected;
    - orphans(): O(|orphans|), using an index maintained on B's writes, with no scan of ov.
- **Z-dropped.** Obligation 5: bv monotonicity across B's crash and restore from backup.
- **Reading.** upB and upO are model flags, not real distribution.
- **Layout.**
  - A P3 radix trie maps key to a slot.
  - P3 per slot: bv, bval ref, ov (value ref, tombstone bit, tether), and prev/next links of an intrusive orphan list.
  - Values go in P1 `v/<slot>/<side>`.
- **Costs.**
  - Every operation is O(|k|) through the trie, plus O(1) list relinking.
  - B.put on a key with ov links it into the orphan list. retether and release unlink it.
  - orphans() walks the list, O(|orphans|), so strict E.
- **Guarantees.**
  - T1 and T2 by layer checks.
  - T3 (owner separation) only if both owners write through the layer, so trusted layer: yes.
  - Protection against a party that rewrites storage directly is outside T3. The challenge asks only for separation at the operation-signature level.
- **Grade.** E / E.

## V4-I7. Counter-Signed Twin Journals (pre-registered X)

- **X.** The journals map to P2 logs, and the nonce indexes to P3 tries, so the costs would match. Ownership would rest on the trusted layer, and real two-party independence is distribution, so it would be E or O by reading.

## V4-I8. Budget-Certified Range Counter

- **Requirements.**
  - insert, delete (OutOfRange, Absent) and version.
  - count(l, r, b) with certified nested intervals and a token; resume with StaleToken.
  - B1–B5.
  - Costs:
    - insert/delete: O(h);
    - count: O(min(b, 2h−1));
    - token: O(1) nodes;
    - work O(b), with no compute-exact-then-fake.
- **Z-dropped.** "Crash mid-mutation: recovery re-establishes B1".
- **Layout.** One P3 array `cnt[1 .. 2^{h+1}−1]` in implicit heap layout, plus a P3 word `version`. The token (version, F with |F| ≤ 2, lo) is 4–5 words returned to the caller.
- **Costs.**
  - Mutations walk the path, h+1 word adds.
  - Each expansion is O(1): two child reads and an O(1) min-start choice over |F| ≤ 2. So count is O(min(b, 2h−1)).
  - resume checks the version in O(1).
  - Space is O(2^h) words, as the complete trie implies.
- **Grade.** E / E.

---

**Totals (20 items).**
- **Lenient:** E 13, C 0, G 1, O 0, X 6, Z 3.
- **Strict:** E 13, C 0, G 1, O 0, X 6, Z 3.
- **Missing primitives named:** P4 coin source (for V4-C10).
