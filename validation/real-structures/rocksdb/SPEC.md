# Real-structure test R-3: RocksDB (single writer): column families, merge, range deletion, WAL and recovery modes, flush, leveled compaction, MANIFEST, snapshots and iterators

- **Date:** 2026-12-18.
- **Status:** phase 1 (specification). Written **before** any construction. No Lean was run. Nothing was committed.
- **Purpose:** a scoped test of frozen C-5.6 v1 against a real LSM engine, recommended by `research/findings/F-028-stage-e-failure-analysis-C56.md` §8 item 4(4): "RocksDB with real merge operators and column families. It extends V3-C5 toward real formats, and separates semantic fit from the I/O gap (G6)". The predictions are in `PREDICTION.md` (same folder), written after this file and before construction.
- **Relation to V3-C5.** `validation/results/round3/V3-C5.md` graded an abstract LSM challenge (`challenges-v3.md` §C5). This specification differs in five ways: (1) a **real, documented merge operator** (§1.2) instead of integer addition; (2) **column families** with one shared WAL; (3) the **real durability tiers** (sync, non-sync, `disableWAL`, `manual_wal_flush`) with two crash kinds; (4) **WAL recovery modes**, the MANIFEST and the CURRENT pointer; (5) **cost stated in four separate tiers** (§7), so that the semantic fit, the work bounds, the engine's own device actions and the physical I/O gap G6 can be graded apart. V3-C5's disputed grade (F-028 §5 item 1: a `get` scanning all range tombstones; I/O bounds over undefined quantities) is the reason for (5).
- **Not independent validation.** RocksDB is public and in the model's prior knowledge. The author read, **before** writing this file: `validation/real-structures/README.md`, the SQLite and TPC-C tests (SPEC, PREDICTION, RESULT), V3-C5, F-028 (all), `validation/PROTOCOL.md` (incl. G-1..G-8), frozen C-5.6 (§0, Δ6–Δ10, §5, §7, §8) and frozen C-4.12 FS-12 to FS-16. Every abstraction below that touches a known C-5.6 limit says so (§10). The result is regression-like evidence only (F-028 §8 item 4; PROTOCOL Stage E).
- **Isolation.** The sealed repository was not read, listed or hashed. No file outside `validation/real-structures/rocksdb/` was created or modified.
- **Format.** As `validation/disclosed/withheld/challenges-v3.md` (parameters, carrier, denotation, identity, operations, invariants, cost, crash semantics, obligations, example run), with its general acceptance criteria 1–9 and PROTOCOL rules G-1..G-8 applying unchanged.

**Labels** (as in the SQLite SPEC): [Doc] behaviour stated by a RocksDB document, cited by page and heading · [Src] behaviour read from RocksDB source code, cited by path · [Def] definition of this specification · [Read] a reading of a RocksDB document where it does not say it verbatim · [Assum] modelling assumption that no fetched page states · [Known, UNVERIFIED (confidence)] behaviour known from memory, not found on a fetched page · [IA] informal argument · [Unres] open question.

---

## 0. Sources

All pages were fetched on 2026-12-18 with a web-fetch tool. **Caveat (as in the SQLite SPEC, and stronger here):** the tool returns an extract produced by a summarising model and caps verbatim quotations at about 125 characters. Several answers were paraphrases, and for the Merge-Operator code example the tool declined to reproduce the code. Every quotation below is therefore **possibly summarised** and must be re-checked against the live page before a result relies on its wording. **No fetch failed**, but every `github.com/facebook/rocksdb/wiki/...` page identified itself as the "meta/rocksdb" wiki (the repository appears to have moved or been renamed); the URLs below are those requested.

| Key | Page | Headings used |
|---|---|---|
| [BO] | `github.com/facebook/rocksdb/wiki/Basic-Operations` | Synchronous Writes; Non-sync Writes; Atomic Updates; Concurrency; Snapshots; Iteration; Comparators; Column Families |
| [MO] | `.../wiki/Merge-Operator` | AssociativeMergeOperator; FullMerge/PartialMerge; the UInt64AddOperator and Counters example; error handling |
| [MOI] | `.../wiki/Merge-Operator-Implementation` | Get; Delete as base; Compaction and snapshots; failure handling |
| [U64] | source `utilities/merge_operators/uint64add.cc` (raw.githubusercontent.com, branch `main`) | `UInt64AddOperator::Merge`, `DecodeInteger` |
| [SA] | source `utilities/merge_operators/string_append/stringappend.cc` | `StringAppendOperator::Merge` (alternative considered, §1.2) |
| [DR] | `.../wiki/DeleteRange` | overview |
| [DRI] | `.../wiki/DeleteRange-Implementation` | Tombstone fragments; Write path (memtable, SST); Read path (Get, iterators); Compaction (snapshot stripes, file boundaries) |
| [SD] | `.../wiki/Single-Delete` | semantics; undefined cases; compaction |
| [WAL] | `.../wiki/Write-Ahead-Log-(WAL)` | purpose; lifecycle; `disableWAL`; `manual_wal_flush`; column families |
| [WFF] | `.../wiki/Write-Ahead-Log-File-Format` | blocks, record format, record types |
| [WRM] | `.../wiki/WAL-Recovery-Modes` | the four modes |
| [MAN] | `.../wiki/MANIFEST` | version edits; CURRENT; recovery; atomic groups |
| [CF] | `.../wiki/Column-Families` | storage layout; atomic writes; create/drop; open; WAL and flush |
| [AF] | `.../wiki/Atomic-flush` | guarantee; consistency when the WAL is enabled |
| [MT] | `.../wiki/MemTable` | immutability and flush triggers; skiplist |
| [SN] | `.../wiki/Snapshot` | definition; visibility; compaction; release; persistence |
| [IT] | `.../wiki/Iterator` | consistent view; Valid/status; bounds; resource pinning |
| [LC] | `.../wiki/Leveled-Compaction` | structure; compactions; picking; target sizes |
| [CP] | `.../wiki/Compaction` | level ordering of versions; bottom-most level |

**What the fetched pages did not contain** (recorded so that later readers do not assume a citation exists): what `Get` returns for a missing key ([BO] has no "NotFound"); how a WAL reader detects a torn tail ([WFF]); whether CURRENT is replaced by an atomic rename ([MAN]); per-column-family log numbers in version edits ([MAN] lists only "the latest WAL file number"); tombstone dropping at the bottom-most level ([CP], [DRI]); `DeleteRange` with an empty or reversed range; writes to a dropped column family; whether `default` can be dropped ([CF]). Each use below is labelled [Known, UNVERIFIED] or [Def].

**Discrepancies, recorded, not resolved:**
- [SD]: the single-deletion entry is "removed along with the value when the two are lined up in a compaction", and also "only dropped when compacted to the bottommost level with no data below it". The extract does not reconcile the two; §4.6 adopts a reading.
- [WAL] ties WAL creation to "a column family is flushed"; [MT] ties flushing to a memtable becoming full. §5.3 uses: a memtable switch for flush starts a new WAL file [Read].
- [AF] says that with the WAL always enabled the recovered database "is guaranteed to be consistent across all column families". The fetched pages do not say what mechanism ensures this under a power crash that loses an unsynced WAL tail while another column family has already been flushed. §5.3 step F2′ states the mechanism this specification requires, and obligation 9 asks whether it is necessary.

---

## 1. Parameters

### 1.1 Instance parameters (fixed for the life of an instance; G-5 applies)

| Parameter | Values in scope | Source |
|---|---|---|
| Comparator | bytewise only: "the default ordering function for key, which orders bytes lexicographically" | [BO] Comparators |
| Merge operator `⊕` | `UInt64AddOperator` on every column family (§1.2) | [MO], [U64] |
| Number of levels `N` | integer ≥ 2 (L0 plus L1..L_{N−1}) | [LC] |
| Level targets | `max_bytes_for_level_base`, `max_bytes_for_level_multiplier T`, `level_compaction_dynamic_level_bytes`; sizes are measured in **entries**, not bytes (§10.1) | [LC] Level Target Sizes |
| `level0_file_num_compaction_trigger` | integer ≥ 1 (used only by the cost tier T-D, §7) | [LC] |
| WAL recovery mode `wrm` | `kPointInTimeRecovery` (default "as of version 6.6"), `kTolerateCorruptedTailRecords`, `kAbsoluteConsistency` | [WRM] |
| `manual_wal_flush` `mwf` | `false` (primary) or `true` | [WAL]; [BO] Non-sync Writes |
| Block capacity `B` | entries per SST data block, integer ≥ 1 (used only by tier T-IO) | [Def], §10.1 |

Out of scope, recorded with RocksDB's own statement: `kSkipAnyCorruptedRecords` ("tries to recover as much data as possible, with no guarantee of consistency", [WRM]); `atomic_flush` (§9); universal and FIFO compaction ([CP] taxonomy); custom comparators; every other merge operator.

### 1.2 The merge operator, and why this one

**Chosen: `UInt64AddOperator`** [U64]. Its exact semantics, read from source:
- `DecodeInteger(s)` is `DecodeFixed64(s)` if `|s| = 8`, and **0 otherwise** (a malformed value is logged, "If value is corrupted, treat it as 0").
- `Merge(key, existing, value)` computes `orig := existing ? DecodeInteger(*existing) : 0`, `operand := DecodeInteger(value)`, and writes `PutFixed64(orig + operand)`; it "Return[s] true always since corruption will be treated as 0".
- `uint64_t` addition wraps modulo 2⁶⁴ [Known, UNVERIFIED (high): C++ unsigned arithmetic]. `PutFixed64`/`DecodeFixed64` are the 8-byte **little-endian** encoding [Known, UNVERIFIED (high): `util/coding.h` was not fetched].
- Write `enc(n)` for the 8-byte little-endian string of `n ∈ [0, 2⁶⁴)`, and `dec(s) := ` the integer it encodes if `|s| = 8`, else 0.
- It is an `AssociativeMergeOperator`. [MO] requires of that class that "The values that are Put() into the RocksDB database have the same format as the merge operands called with Merge()", and that operands may be combined "into a single merge operand using the same user-specified merge operator".

**Why this operator** [Eng]:
1. It is the running example of [MO] (the Counters example), and it is a built-in operator with a short, fully determined source [U64]. No other operator's semantics is as completely documented on the fetched pages.
2. It never fails, so the `Corruption`-on-merge-failure path of [MO] is absent by construction; that path is recorded (§9) rather than specified from an unfetched source.
3. It is **not idempotent**: replaying an operand twice changes the value. That makes WAL-replay boundaries (obligation 8) observable, which an overwrite-only test would hide.
4. Its arithmetic is real: a fixed-width byte encoding and wrap-around. The author knew that C-5.6's Β₅ has no `Str → Int`, no `Int → Str`, and no `mod` (L-12). **The alternative, `StringAppendOperator`** ([SA]: `existing ++ delim ++ value`, or `value` alone when there is no existing value) is native to Β₅ (`++`), would avoid L-12 entirely, and is therefore the operator a specification tailored to C-5.6 would choose. It is **not** used, for that reason (§10.3).

**Merge laws this operator satisfies** [IA from the definitions; to be checked in obligation 2]: for all strings `b` and operand lists, `fold(b, d₁…d_n) = enc((dec(b) + Σ dec(dᵢ)) mod 2⁶⁴)` (with `dec(⊥) = 0`), so any grouping of operands by PartialMerge gives the same final value. Note the asymmetry: a **base Put value with no operand above it is returned as stored**, even if malformed; one operand above it normalises it.

---

## 2. Carrier / concrete state

Four layers, as in the SQLite SPEC. Layers E (engine) and F (files) are **S-level state**; the crash is an S-level environment action on them (§5). Only the observers of §4.3 are visible.

### 2.1 Layer L (logical content) [Def]

- **Keys and values:** `Str` (byte strings), ordered bytewise with a proper prefix smaller ([BO]). This is FS-1.3's `<` on `Str` (C-4.12 §1.9 item 16).
- **Sequence numbers:** a global counter `last_seq ∈ ℕ`, shared by all column families. Each write in a batch consumes one sequence number, consecutively, in batch order [Known, UNVERIFIED (high)].
- **Column families:** a catalogue `CFs : Int ⇀ (name : Str, state ∈ {live, dropped})`. Id 0 is `"default"` ([CF]: pairs written without one "go to the default column family"). New ids are allocated by a monotone counter `next_cf` [Known, UNVERIFIED (medium)].
- **Internal entries** of a column family: `(k, s, t)` with `s` a sequence number and `t ∈ {Put v, Del, SDel, Merge d}`; **range tombstones** `(b, e, s)` over `[b, e)` ([DR]; [DRI]: "a key is covered if it's included in the internal key range and has a seqnum less than the tombstone's seqnum").

### 2.2 Layer E (engine structure) [Def, from [MT], [LC], [CP], [DRI], [SN], [IT]]

Per column family `c`:
- a **mutable memtable** and a list of **immutable memtables** ("Once a memtable is full, it becomes immutable and replaced by a new memtable", [MT]); each holds a finite set of internal entries and a finite set of range tombstones (range tombstones go "to a dedicated memtable", [DRI]);
- **L0**: a list of SST files ordered by age ("L0 holds files flushed from the in-memory write buffer, and its files can overlap", [LC]);
- **L1..L_{N−1}**: each a set of SST files with pairwise disjoint key ranges ("Each level above L0 is a single sorted run split into SST files by key range", [LC]);
- an **SST file** `f` is immutable once written and has: a file number; a finite set of internal entries; a finite set of range tombstones, kept apart from point entries and **fragmented** into non-overlapping fragments at table-reader creation ([DRI] SST Files); `smallest(f)`, `largest(f)` user keys; a seq range; and a **block partition** of its entries in key order into data blocks of at most `B` entries (abstract, §10.1).

Global volatile state: `last_seq`; `next_file`; the **current version** (the installed set of live files per level per family); the set of **snapshots**, each an entity with a sequence number ([SN]: "associated with an internal sequence number"); the set of **iterators**, each an entity with a sequence number, a set of column families and a **pinned version** ([IT]: "Iterators keep memtables and SST files from their creation time alive"); the per-family **log number** `ln(c)` (the oldest WAL file that may hold unflushed data of `c`, §5.3); and, if `mwf = true`, the **WAL write buffer** (writes not yet handed to the OS).

### 2.3 Layer F (files and device) [Def; device behaviour as in the SQLite SPEC §2.3]

- **WAL files** `log(n)`, one per log number `n`. Contents: a list of **records**. A record is one write batch: `(seq₀, ops)` with `ops` the batch's operations in order, each tagged with its column family [Read: [WFF] gives only the physical record format ("a 4-byte CRC32C checksum, a 2-byte length, a 1-byte type, then the payload", types FULL/FIRST/MIDDLE/LAST, 32 KB blocks); that the payload is one write batch with its first sequence number is Known, UNVERIFIED (high)]. A record is **valid** iff all its bytes were written and its checksum is correct; the checksum is idealised to a validity flag (§10.2). Fragmentation of a record across 32 KB blocks is abstracted: a record lands whole, torn (invalid) or not at all.
- **SST files** `sst(n)`: content as §2.2, written once, then synced.
- **MANIFEST files** `manifest(n)`: a list of **version edits**. An edit may record: files added (family, level, number, key range, seq range); files deleted (family, level, number); the WAL log number; the next file number; the last sequence; a column family added (id, name) or dropped ([MAN] "Version edits"). Edits may form an **atomic group**; "RocksDB never applies partial atomic groups" ([MAN] Recovery). Per-family log numbers in edits are [Known, UNVERIFIED (high)].
- **CURRENT**: names the live MANIFEST ("CURRENT is a special file that points to the latest manifest log file", [MAN]).
- **Device:** each file has a durable image, a durable existence bit and a queue of pending operations `append`, `create`, `unlink`, `rename`. `sync(f)` makes every pending operation on `f`'s **content** durable ([BO]: `fsync`/`fdatasync`/`msync(MS_SYNC)`). `sync_dir` makes pending `create`/`unlink`/`rename` durable [Assum, as SQLite's]. A `rename` lands atomically or not at all [Assum; §10.2].

### 2.4 Process memory, OS buffers and the two crash kinds

Three tiers of a write's bytes ([BO] Non-sync Writes):
1. **RocksDB process memory**: memtables; the WAL write buffer under `mwf = true` ("RocksDB only buffers WAL write in OS buffer or internal buffer (when `options.manual_wal_flush` is true)");
2. **OS buffers**: the pending device queue (survives a process crash: "a crash of just the writing process (i.e., not a reboot) will not cause any loss");
3. **durable images** (survive a power crash).

---

## 3. Abstract denotation and identity semantics

### 3.1 The read function [Def; [MOI], [DRI], [SN]]

For a family `c`, a key `k` and a sequence number `p`, let `H(c, k, p)` be the internal entries of `k` in `c` with seq ≤ `p`, together with the range tombstones of `c` covering `k` with seq ≤ `p`, from **every** memtable and live file, ordered by descending seq. Walk `H` newest first, stacking `Merge` operands, until the first **base**: `Put v`, `Del`, `SDel`, or a covering range tombstone; or the end ([MOI]: "stack up the operations until it reaches a Put or a Delete (or the beginning of the key history)"). Then:
- no operand stacked: `Put v` gives `v`; `Del`, `SDel`, a range tombstone or the end gives `⊥`;
- operands `d₁ … d_m` stacked (oldest first): base `Put v` gives `fold(v, d₁…d_m)`; any other base gives `fold(⊥, d₁…d_m)` ([MOI]: a Delete "always bring[s] the key back to its original state - non-existent"; [MO]: "null indicates the key does not exist before this op").

`read(c, k, p)` is that value. Because every operation's effect is keyed by seq, `read` is the **replay denotation**: applying every operation with seq ≤ `p` in seq order to the empty map gives `k ↦ read(c, k, p)` [IA; obligation 1]. The definition is stated over the multiset of entries, so it does not depend on layout. SingleDelete outside its defined use is handled in §4.6.

### 3.2 Views [Def]

- `view(σ)`: for every family that is live or dropped-but-held (§4.5), the map `k ↦ read(c, k, last_seq)`.
- `snap(σ, x)`: for a live snapshot or iterator `x` with seq `p_x`, the map `k ↦ read(c, k, p_x)` on its families.
- `committed(σ)`: the sequence `C₀, C₁, …, C_n` of logical states after each completed write call (one per `put`/…/`write`; a batch is one call).
- `rec(σ, kind)`: the **set** of outcomes that a crash of kind `kind ∈ {app, power}` now, followed by a completed `open()`, can produce: each a logical state, or `Err(Corruption)` (§5.5). This is a **model function used by the obligations**, not a RocksDB call and not required to be an observer (§10.4).

### 3.3 Identity [Def]

- Two engine states are the same database iff they have the same catalogue, the same `view`, the same `snap` for every live snapshot and iterator entity, the same `committed` sequence suffix needed to state durability (the index of the last acknowledged call), and the same `rec(·, app)` and `rec(·, power)`.
- **Layout is observable through durability.** Whether a non-synced write survives a power crash depends on whether its memtable was flushed to a durable SST before the crash (§5.6). So, unlike V3-C5's challenge, file layout is **not** wholly unobservable: it is observable through `rec(·, power)` [IA]. It is unobservable through `view` and `snap`.
- **Not observable** except through cost and `rec`: levels, file numbers, which versions are retained, whether operands are collapsed, fragment boundaries, block partitions, WAL and MANIFEST numbering. Sequence numbers are not returned by any operation of §4 (they order only).
- Snapshots and iterators are **entities** (handles); column families are identified by their `Int` id.

---

## 4. Operations

The interface is a C-API-level interface of a single-writer process, defined by this specification and close to RocksDB's `DB` methods. "Fails with X" leaves the state unchanged. Every operation other than `open` fails with `Closed` (priority 0) when the database is not open. Where several errors apply, the first listed wins.

### 4.1 Write options

`wo = (sync : Bool, disableWAL : Bool)`. `sync ∧ disableWAL` fails with `InvalidArgument` [Known, UNVERIFIED (medium)].

### 4.2 Client operations

| Operation | Returns | Errors (priority) | Effect |
|---|---|---|---|
| `open()` | `Ok` | `Corruption` (by `wrm`, §5.5) | Runs recovery (§5.5); all families in the durable catalogue are opened (RocksDB requires listing them all, [CF] Opening; the list is implicit here) |
| `close()` | `Ok` | — | Volatile state dropped as by an application crash with **no** loss: the WAL buffer is written and synced [Assum; RocksDB's close-time flush is not on the fetched pages] |
| `create_cf(name)` | `id : Int` | `InvalidArgument` (a live family has the name) | Catalogue add; MANIFEST edit + sync before return [Known, UNVERIFIED (medium)] |
| `drop_cf(id)` | `Ok` | `InvalidArgument` (unknown id; `id = 0`) | State `dropped`; MANIFEST edit + sync. Data stays readable through the existing handle until `release_cf(id)` ([CF]: "The data is actually deleted only after you delete all outstanding `ColumnFamilyHandle`s") |
| `release_cf(id)` | `Ok` | `InvalidArgument` (not dropped) | The family's data becomes garbage |
| `put(c, k, v, wo)` · `delete(c, k, wo)` · `single_delete(c, k, wo)` · `merge(c, k, d, wo)` | `Ok` | `InvalidArgument` (`sync ∧ disableWAL`; `c` unknown or dropped [Known, UNVERIFIED (medium)]) | One batch of one operation (§4.4) |
| `delete_range(c, b, e, wo)` | `Ok` | as above, then `InvalidArgument` if `e ≤ b` [Def: the empty and reversed cases are not on the fetched pages] | One range tombstone `(b, e, s)` |
| `write(ops : Seq(tag, c, k, e, v), wo)` | `Ok` | as above for every element; `InvalidArgument` if any element is ill-formed | All operations take consecutive seqs; **atomic** ([BO] "atomically apply a set of updates"; [CF] "writes to multiple column families in that batch are atomic") |
| `get_snapshot()` | snapshot entity | — | Records `p := last_seq` ([SN]) |
| `release_snapshot(x)` | `Ok` | `InvalidArgument` (not a live snapshot) [Def; RocksDB leaves misuse undefined] | Removes it; "can be called on the snapshots in an arbitrary order" ([SN]) |
| `new_iterator(cs : Set(Int), x⊥)` | iterator entity | `InvalidArgument` (unknown family; `x` not live) | Pins `p := p_x` or `last_seq` (an implicit snapshot, [IT]) and the current version ([IT]; [CF]: `NewIterators` share "one consistent view") |
| `release_iterator(i)` | `Ok` | `InvalidArgument` | Unpins |
| `flush_wal(sync)` | `Ok` | — | `mwf = true` only: hand the WAL buffer to the OS; `sync` also syncs the WAL ([WAL] "user must invoke FlushWAL") |
| `sync_wal()` | `Ok` | — | Syncs the current WAL file [Known, UNVERIFIED (high)] |
| `flush(c)` · `compact_range(c, b⊥, e⊥)` | `Ok` | `InvalidArgument` (unknown family) | Client-requested flush (§5.3) and compaction (§4.7) of `[b, e)` (whole family if ⊥) |

### 4.3 Observers (total; read the views)

| Observer | Output |
|---|---|
| `get(c, k, x⊥)` | `{("val", v)}` if `read(c, k, p) = v`; `∅` if `⊥`; `{("corruption")}` if a block needed for the answer is corrupt (§4.8); `{("invalid")}` if `c` or `x` is unknown. `p := p_x` or `last_seq` |
| `iter_seek(i, c, k)` | the least `(k′, v)` with `k′ ≥ k` and `read(c, k′, p_i) = v ≠ ⊥`, as a one-element set, or `∅`; `{("corruption")}` as for `get`, over the blocks the reference scan reads (§4.8) |
| `iter_seek_for_prev(i, c, k)` | the greatest such `(k′, v)` with `k′ ≤ k`, or `∅` |
| `iter_next(i, c, k)` · `iter_prev(i, c, k)` | the least `k′ > k` / the greatest `k′ < k`, as above |
| `scan(i, c, lo, hi)` | the sequence of visible `(k, v)` with `lo ≤ k < hi` in key order (an iterator with `iterate_lower_bound`/`iterate_upper_bound`, [IT]) |
| `list_cfs()` | the set of `(id, name)` of live families |

A RocksDB iterator is a stateful cursor; here its position is the client's argument `k` [Def]. Because the iterator's view is fixed at creation ([IT]: "A consistent-point-in-time view of the database is created when the Iterator is created"), the two presentations return the same sequence [IA]. `Valid()`/`status()` are presented by `∅` and the `("corruption")` tag ([IT]: "if `Iterator::Valid()` is true, `status()` is guaranteed to be `OK()`"). Tags follow G-8.

### 4.4 One write call [Def; [BO], [WAL], [CF]]

A write call `W` with `m` operations and options `wo`, after its error checks:
1. assigns seqs `last_seq + 1 … last_seq + m`;
2. unless `disableWAL`: appends one WAL record `(last_seq + 1, ops)` to the current WAL (`mwf = false`: an OS append; `mwf = true`: into the WAL buffer);
3. if `sync`: `sync(current WAL)` ("not return until" the data "has been pushed all the way to persistent storage", [BO]);
4. inserts the entries into the families' mutable memtables, advances `last_seq`, and returns `Ok` (the **acknowledgement**).

### 4.5 Column families [Doc + Def]

"they share the write-ahead log and don't share memtables and table files" ([CF]). A dropped family keeps answering reads through its handle until `release_cf` [Doc]; writes to it fail (§4.2) [Known, UNVERIFIED]. After a restart a dropped family is absent from the catalogue [Read of [MAN]: the drop is a version edit]. `drop_cf(0)` fails [Known, UNVERIFIED (medium)].

### 4.6 SingleDelete [Doc: [SD]] and its declared presentation

- **Defined use:** `single_delete(c, k)` "only behaves correctly if there has been only one `Put()` for this _key_" since the previous SingleDelete of `k`, with no `Delete` or `Merge` of `k` in between. Then it acts as `delete`. "Calling it on a missing key is not an error."
- **Undefined use** (several Puts, or mixed with Delete or Merge): "whether older versions of the key will come back to life is undefined" ([SD]). FS-13 needs total, deterministic-failure semantics, so this specification **declares** [Def]: in undefined use the key `k` of `c` becomes **poisoned** at seq `s`. Its value for every `p ≥ s` (until the next Put, Delete, Merge or range tombstone of `k` above `s`) is a **demonic choice** from `{⊥} ∪ {values of k visible at some p′ < s}`, fixed by the `single_delete` outcome and **re-chosen demonically** from the same set by every flush or compaction whose inputs contain `k`'s entries. Other keys are unaffected ([SD]).
- **Compaction failure:** "If compaction sees a `SingleDelete` followed by a `Delete` for the same user key, an error message will be logged to the LOG file and compaction will fail" ([SD]). A compaction (or flush) step whose input has an `SDel` of `k` whose next older entry of `k` in the input is a `Del` fails with `CompactionError` and changes nothing [Read: "followed by" read in newest-first order].
- **Removal:** an `SDel` and the `Put` it deletes are dropped together when a compaction lines them up; an `SDel` with nothing below it is dropped only at the bottom-most level for `k` [Read; the two [SD] sentences of §0].

### 4.7 Background and environment actions

All are S-level operations with **demonic** choices resolved by the environment (the scheduler). Each is a fixed sequence of device actions (§5.3, §5.4), and a crash may fall between any two.

| Action | Effect |
|---|---|
| `switch_memtable(c)` | the mutable memtable of `c` becomes immutable; a new WAL file `log(next_file)` is created and becomes current ([WAL]: "a new WAL is created and all future writes to all column families now go to the new WAL") |
| `flush(c)` | the oldest immutable memtable of `c` is written as one L0 file (protocol §5.3); its entries are filtered by §4.9's rules |
| `compact(c, ℓ, In, Out)` | leveled compaction: inputs `In` are some files of level `ℓ` and **every** file of level `ℓ + 1` whose key range overlaps theirs (for `ℓ = 0`: [LC] "all L0 files are merged into L1, since they usually overlap", read as: a set of L0 files closed under overlap, the oldest first); outputs `Out` at level `ℓ + 1` (or the same level for intra-L0, [LC]); protocol §5.4. Which compaction runs, and when, is demonic: RocksDB's scoring ([LC] Compaction Picking) only orders them and is a cost-tier matter (§7, T-D) |
| `roll_manifest()` | a new MANIFEST holding a snapshot of the state; CURRENT switched (§5.4) |
| `crash(app)` · `crash(power, sel)` | §5.1 |
| `corrupt(f, item)` | the named WAL record, SST block or MANIFEST edit becomes invalid on the durable image (media corruption, outside the crash model; used only by obligation 12) |
| `io_error(step)` | the named device action of a flush or compaction fails; the step aborts and changes nothing visible ([CP]-style "the manifest pointing to the old files", as V3-C5's challenge states) [Def] |

### 4.8 Corruption visibility [Read; [IT] Valid/status]

`get(c, k, x)` returns `("corruption")` iff the **reference read path** reads a corrupt block: the path probes, newest first, the memtables and then each live file of `c` whose key range contains `k` (all L0 files by age; at most one file per level ≥ 1), and in each probed file the one data block that would hold `k`; it stops at the first run that yields a base for `k` at `p` or a covering range tombstone ([DRI] Point Lookups: "If a covering tombstone is found, the search stops at that level"). A corrupt block not on the path is invisible. Iterators: the same over the blocks the reference scan reads. Thus **corruption visibility depends on layout** [IA].

### 4.9 What flush and compaction may and must do [Doc + Def]

Output files must leave `view` and every `snap` unchanged (obligation 3). Within that:
- "CompactionIterator is aware of all the snapshots and ensures that the data visible to each snapshot is preserved" ([SN]); versions visible to no live snapshot, no live iterator and not to `last_seq` may be dropped;
- merge operands may be combined (PartialMerge) or collapsed into a base only within one **snapshot stripe**: "When a snapshot is reached, we simply write out the un-merged operands, clear the stack, and continue compacting" ([MOI]);
- a point or range tombstone may be dropped only if no older entry of a covered key exists in any lower level or older run (bottom-most for that key range, [CP]: "a level is considered bottom-most when that level contains data for that key or key-range") and no live snapshot can see an entry it hides [Read; V3-C5 invariant 4];
- range tombstones are written to the output's range-deletion block, fragmented, and truncated at file boundaries ([DRI] File Boundaries) [Doc; boundary details abstracted, §10.1];
- SingleDelete as §4.6.

---

## 5. Failure and crash model

### 5.1 Environment crash actions

| Action | Effect |
|---|---|
| `crash(app)` | The process dies; the OS survives, so every pending device operation lands. Lost: memtables, snapshots, iterators, the current version in memory, and, under `mwf = true`, the WAL buffer ([BO]: "a crash of just the writing process ... will not cause any loss" with `mwf = false` and the WAL enabled; `disableWAL` writes "may be lost in an event of process crash") |
| `crash(power, sel)` | Each pending operation lands or not as `sel` says, in any order; a pending append may land **torn** (the record or block it writes becomes invalid). A pending `rename` lands wholly or not at all. All volatile state is lost |

### 5.2 Excluded (outside the model; recorded)

Lying or lost `fsync` (as FA-1; cf. V3-C11); file-system corruption beyond `corrupt(...)`; deletion of live files by other programs; multiple processes ([BO]: "A database may only be opened by one process at a time"); network file systems.

### 5.3 Flush protocol (device actions in order)

| Step | Action | Source |
|---|---|---|
| F0 | (at `switch_memtable`) `create(log(n′))`; set `current WAL := n′` | [WAL] lifecycle |
| F1 | `create(sst(f))`, append its entries, range-deletion block and blocks | [MT] "flush the content of the memtable into a SST file" |
| F2 | `sync(sst(f))`; `sync_dir` | [Known, UNVERIFIED (high)] |
| F2′ | `sync` every WAL file older than the current one that holds unflushed records of **another** family | [Known, UNVERIFIED (medium)]; the mechanism this SPEC requires for [AF]'s cross-family claim (obligation 9) |
| F3 | append to the MANIFEST the edit {add `f` at L0 of `c`; `ln(c) := n′`} | [MAN] version edits |
| F4 | `sync(manifest)`: **the flush's commit point** | [Read of [MAN] "transactional log"] |
| F5 | install the new version (volatile); drop the flushed memtable | [MT] |
| F6 | `unlink` every WAL file `log(n)` with `n < min_c ln(c)` (optionally later) | [WAL]: "A WAL is deleted ... when all column families have flushed"; [CF]: "We can delete the old WAL only when all Column Families have been flushed" |

### 5.4 Compaction and MANIFEST roll-over

- **Compaction:** K1 create, write and `sync` each output; `sync_dir`; K2 append one edit (or one atomic group) {delete `In`; add `Out`}; K3 `sync(manifest)` (commit point); K4 install; K5 `unlink` each input once no live iterator pins it ([IT] resource pinning). Failure (`io_error`, `CompactionError`) before K3: no edit is durable, outputs become orphans, `view` unchanged.
- **Roll-over:** M1 `create(manifest(m))`, write a snapshot edit, `sync`; M2 write `CURRENT.tmp` naming `m`, `sync`; M3 `rename(CURRENT.tmp, CURRENT)`; M4 `sync_dir` (commit point); M5 `unlink` the old MANIFEST ([MAN]: "Upon successful update to CURRENT file, the redundant manifest logs are purged"). The rename and its temporary file are [Known, UNVERIFIED (high)].

### 5.5 Recovery (`open()`)

R1 read CURRENT, then its MANIFEST. R2 apply its edits in order, **complete atomic groups only** ([MAN]); a torn last edit is ignored [Known, UNVERIFIED (medium)]. This gives the live files per level, the catalogue, every `ln(c)`, `next_file` and a `last_seq`. R3 replay the WAL files with number ≥ `min_c ln(c)`, in order, record by record: a **valid** record `(s₀, ops)` re-inserts each op of family `c` into `c`'s memtable **only if the record's log number is ≥ `ln(c)`** (otherwise that family already has it in an SST) [Known, UNVERIFIED (high)], and sets `last_seq := max(last_seq, s₀ + |ops| − 1)`. An **invalid** record is handled by `wrm` ([WRM]):

| Mode | On an invalid record | [WRM] |
|---|---|---|
| `kPointInTimeRecovery` | stop replay at it; ignore every later record and every later WAL file | "the WAL replay is stopped after encountering an IO error"; "restored to a consistent point in time" |
| `kTolerateCorruptedTailRecords` | if no valid record follows it (in this or a later WAL file): ignore the tail; otherwise `open()` fails with `Corruption` | "ignores any error discovered at the tail of the log"; other errors "count as corruption"; "a heuristic, since it can't tell tail corruption from an incomplete write" |
| `kAbsoluteConsistency` | `open()` fails with `Corruption` | "any IO error during WAL replay is considered as data corruption" |

[Read]: "tail" is read as "followed by no valid record". An empty or missing WAL file is not an error [Assum]. R4 flush the recovered memtables to L0 (optional, demonic) [Known, UNVERIFIED (medium): `avoid_flush_during_recovery`]. R5 delete files that no version references (orphans) [Known, UNVERIFIED (high)]. Snapshots and iterators do not survive ([SN]: "Snapshots do not persist across DB restarts"). A crash during R1–R5 is allowed; recovery re-runs.

### 5.6 Required crash semantics

Let `C₀ … C_n` be the committed logical states (§3.2), `a` the index of the last **acknowledged** call, and `b` the largest index whose call is **durable before the crash**: its WAL record and every earlier one were synced (by its own `sync`, a later `sync`, `sync_wal` or `flush_wal(true)`), or every family's data up to it was in SST files referenced by a durable MANIFEST. For a call `W` with `disableWAL`, "durable" means: flushed to an SST referenced by a durable MANIFEST.

| Configuration and crash | Required outcome after a completed `open()` | Source |
|---|---|---|
| A. `crash(app)`, `mwf = false`, no `disableWAL` call since the last flush of every family | `C_j` with `j ≥ a` (nothing lost), every mode | [BO] Non-sync Writes |
| B. `crash(app)`, `mwf = true` | `C_j`, `j ≥` the last call before the last completed `flush_wal` | [BO]; [WAL] |
| C. `crash(app)` or `crash(power)` with some unflushed `disableWAL` call `W_d` | the state obtained by replaying the recovered WAL prefix onto the durable SSTs; **it need not be any `C_j`** (a later logged call may survive while `W_d` is lost) | [BO]: "may be lost in an event of process crash"; [WAL]: `disableWAL` is for users who "don't care about data loss" |
| D. `crash(power)`, PIT | `C_j` with `b ≤ j ≤ n`, **the same `j` for every family** | [WRM]; [AF] "consistent across all column families" |
| E. `crash(power)`, TolerateTail | as D if the WAL damage is a tail; otherwise `Err(Corruption)` | [WRM] |
| F. `crash(power)`, Absolute | `C_j` with `j ≥ b` if every WAL record that exists is valid; otherwise `Err(Corruption)` (so after a power crash with an unsynced partial record, `open()` fails) | [WRM] |
| G. any mode, `corrupt` of a **synced** WAL record | PIT: `C_j` for the record before it, **possibly `j < b`** (synced calls lost); TolerateTail and Absolute: `Err(Corruption)` unless the record is the last | [WRM] |

In every row except C and the `Err` outcomes the result is a **whole** committed state: a write batch is never partly applied ([BO], [CF]).

---

## 6. Invariants

To hold in every reachable state, between any two device actions (I1–I8 on the installed version; I9–I12 on the durable files):

1. **Level shape.** For each family and each level ≥ 1, file key ranges are pairwise disjoint and the files are sorted ([LC]).
2. **Recency by level.** "A version of a key in L0 must be newer than versions of that same key in all levels below L0"; within L0, newer files hold newer versions; memtables are newer than L0; immutable memtables are older than the mutable one ([CP]).
3. **Unique seqs.** Every internal entry and range tombstone has a seq ≤ `last_seq`; no two entries of one key share a seq.
4. **Tombstone coverage.** A point tombstone hides exactly the older entries of its key; a range tombstone `(b, e, s)` hides exactly the entries of keys in `[b, e)` with seq < `s` ([DRI]).
5. **Snapshot preservation.** For every live snapshot and iterator `x` and every key, `read(c, k, p_x)` equals its value when `x` was created (obligation 11).
6. **Fragments.** The range tombstones of each SST file are stored as non-overlapping fragments that together cover the same (key, seq) pairs as the tombstones written ([DRI]).
7. **Pinned files.** No file of a version pinned by a live iterator is unlinked ([IT]).
8. **Catalogue.** Family ids are unique; names of live families are unique; id 0 is live.
9. **File before MANIFEST.** A MANIFEST edit that adds a file becomes durable only after that file's content is durable (F2 before F4; K1 before K3).
10. **WAL retention.** A WAL file holding a record of family `c` with log number ≥ `ln(c)` is never unlinked ([WAL], [CF]).
11. **No double replay.** For each family, every entry is either in a live SST file or will be replayed from the WAL, never both (`ln(c)` is set in the same edit that adds the flushed file).
12. **CURRENT.** CURRENT always names a MANIFEST whose content is durable (M1–M2 before M3).

---

## 7. Cost guarantees, in four tiers

Costs are stated against an **annotated reference `R_rocks`** [Def]: a word-RAM program that implements §4 by RocksDB's documented structures: a skiplist memtable per family (expected O(log M) per insert and seek; [MT] "Index lookup uses binary search" for the default; the skiplist bound is [Known, UNVERIFIED (high)]); memtable range tombstones kept unfragmented and "fragmented each time a read occurs" ([DRI] Memtable); per SST file, sorted entries, fragmented tombstones "fragmented and cached when the table reader is created", searched by binary search ([DRI]); per level, files searched by "binary-search the file key ranges" ([LC]); a k-way merging iterator with tombstone heaps ([DRI] Range Scans). Notation: `M` entries in a memtable, `T_m` memtable range tombstones, `R` the number of sorted runs of the family (memtables + L0 files + nonempty levels), `n` total entries, `S` live snapshots, `ops(k)` merge operands of `k` above its base.

### Tier T-W (work: FS-12.9 grades against `R_rocks`) [all worst-case unless stated]

| # | Bound on `R_rocks` (the template must be within a constant factor, grade O(1), or say otherwise) | Label |
|---|---|---|
| W1 | `put`/`delete`/`single_delete`/`merge`: O(log M + cells(k, v)) | [Known, UNVERIFIED (high)] skiplist |
| W2 | `delete_range`: O(log T_m + cells(b, e)) (insert into the range-deletion memtable; no read) | [DRI] Memtable |
| W3 | `write` of m operations: Σ of W1/W2 | [IA] |
| W4 | `get(c, k, x)`, current or at any snapshot: O(T_m log T_m + Σ_{probed runs} (log n_run + log F_run) + ops(k)), where the probed runs are those of §4.8 and `F_run` is the run's fragment count. In particular **not** proportional to the number of versions of `k` newer than the snapshot | [DRI] Point Lookups; [LC] |
| W5 | `iter_seek`/`iter_seek_for_prev`: O(T_m log T_m + R·log n); `iter_next`/`iter_prev`: O((1 + skip)·log R), `skip` being the internal entries passed; `scan`: O(T_m log T_m + R·log n + (E_range)·log R), `E_range` the internal entries and fragments of the family in `[lo, hi)` across all runs | [Known, UNVERIFIED (medium)] merging iterator |
| W6 | `get_snapshot`, `release_snapshot`: O(log S); `new_iterator`: O(R); `release_iterator`: O(R) | [Known, UNVERIFIED (medium)] |
| W7 | `flush`: O(M log M + T_m log T_m) | [IA] |
| W8 | `compact`: O(I·log R_in + S), `I` = input entries and fragments, `R_in` the input runs | [Known, UNVERIFIED (medium)] |
| W9 | `open()`: O(|MANIFEST| + Σ replayed records' cells · log M) | [IA from §5.5] |
| W10 | space: O(n + files + S); iterators may pin superseded files ([IT]) | [IA] |

### Tier T-D (the engine's own device actions: S-level counts, G-1(b))

| # | Count | Source |
|---|---|---|
| D1 | a write call: exactly 1 WAL record unless `disableWAL` (0); `sync(WAL)` exactly once if `sync`, else 0; under `mwf = true`, 0 OS appends until `flush_wal` | [BO], [WAL] |
| D2 | a flush: 1 SST create, 1 SST sync, ≤ 1 WAL sync per older WAL file (F2′), 1 MANIFEST append, 1 MANIFEST sync | §5.3 |
| D3 | a compaction: |Out| creates and syncs, 1 MANIFEST edit or atomic group, 1 MANIFEST sync, |In| unlinks | §5.4 |
| D4 | **write amplification** `WA(ρ)` := entries written by flush and compaction ÷ entries written by client calls in an S-run ρ. RocksDB's pages give **no bound** ([LC]: leveled write amplification is "often larger than 10"). Required: the quantity is **expressed**. Optional: for a declared deterministic picking policy with multiplier `T` and `N` levels, `WA = O(T·N)` per entry in the steady state [Known, UNVERIFIED (medium)], proved or marked |
| D5 | **space amplification** := retained entries ÷ entries of `view`. [LC]: dynamic level bytes "aims to keep about 90% of the data in the last level, giving a predictable space amplification bound". Required: expressed; optional: ≤ 1 + 1/(T − 1) + o(1) under that policy with no snapshots [Known, UNVERIFIED (medium)] |
| D6 | recovery: one pass over the MANIFEST and over each replayed WAL file |

### Tier T-IO (block reads by reads)

| # | Bound | Source |
|---|---|---|
| IO1 | `get`: at most one data block per probed file (§4.8), so ≤ (#L0 files + N − 1) blocks; index and filter blocks are assumed cached | [LC]; [DRI] |
| IO2 | `iter_seek`: ≤ one data block per run; `scan`: O(R + Σ_runs ⌈E_run,range / B⌉) blocks | [Known, UNVERIFIED (medium)] |

Bloom filters and their expected I/O are **out of scope** (probabilistic; §9).

### Tier T-H (physical I/O of the construction itself) — recorded, **ungraded**

The bytes and device operations that a construction's own storage (for C-5.6, an FS-16 backend) issues to run the template are a different quantity from T-D and T-IO, which are about RocksDB's modelled files. This tier is stated so that a result can **report** whether it is expressible (it is F-028's G6), but it is **not** part of this specification's grade [Def]. Obligation 14 asks only for the statement.

All bounds are per fixed instance parameters (G-5).

---

## 8. Proof obligations

1. **Read path = replay.** `get`, `iter_*` and `scan`, at the current state and at every live snapshot and iterator, equal the replay denotation (§3.1), with merges, point tombstones, SingleDelete (defined use) and range tombstones applied against older and newer entries; at every reachable state, under every layout.
2. **Merge laws.** State the laws the construction uses and show them for `UInt64AddOperator`: the fold formula of §1.2, independence of grouping (PartialMerge), the `⊥`-base rule, wrap-around (`enc(2⁶⁴ − 1) ⊕ enc(2) = enc(1)`), malformed-as-0 (base and operand), and the un-normalised malformed base with no operand. Show that collapsing within a snapshot stripe is sound and that **collapsing across a stripe is not** (counterexample trace).
3. **Flush and compaction preserve `view` and every `snap`**, including tombstone dropping, SingleDelete pairing and operand collapsing (§4.9). Counterexamples: dropping a tombstone that is not bottom-most resurrects a value; dropping a version visible to a live snapshot changes `snap`.
4. **SingleDelete.** Defined use equals `delete`; undefined use yields exactly the declared demonic set (§4.6); the SDel-over-Del compaction failure is deterministic and changes nothing.
5. **Batch atomicity across families.** No crash outcome, in any mode, contains part of a batch.
6. **Crash table §5.6** rows A–F, for every crash point between device actions of writes, flushes, compactions, roll-overs and recovery, and every `sel` (torn appends included). Counterexample traces: (a) a non-synced acknowledged write lost by `crash(power)` (`j < a`); (b) row C: a recovered state that is **no** `C_j` (`disableWAL` write lost, later logged write kept); (c) `crash(app)` under `mwf = true` losing an acknowledged write; (d) row A: nothing lost on `crash(app)`.
7. **Recovery modes.** For each of the three modes and each WAL damage kind (torn tail; a hole followed by a valid record; a corrupt synced record), the outcome of §5.5/§5.6 rows D–G. Traces: one damage for which PIT opens and TolerateTail fails; one for which TolerateTail opens and Absolute fails; one (row G) in which PIT opens with `j < b`.
8. **No double replay.** Recovery never applies a WAL record to a family that already has it in an SST (invariant 11). Counterexample: without the per-family log-number check, a replayed merge is counted twice.
9. **Cross-family consistency** ([AF]): under PIT, every family recovers to the same `C_j`. State whether step F2′ is necessary: give a trace in which, without F2′, a power crash recovers family A at `C_j` and family B at `C_{j′}`, `j ≠ j′`, or argue that none exists [Unres].
10. **MANIFEST and files.** A crash at any point of F0–F6, K1–K5, M1–M5 and R1–R5 leaves a recoverable installed version that satisfies I1–I12; orphan files are never read; partial atomic groups are never applied; recovery is restartable.
11. **Snapshots and iterators.** `snap` is unchanged by every later write, flush and compaction while the entity lives; release frees the versions it alone pinned; all entities vanish at a crash.
12. **Corruption is never silent.** With perfect checksums (§10.2): a corrupt block on the read path of §4.8 gives `("corruption")`, never a wrong value; a corrupt block off the path does not change the answer; a corrupt WAL record or MANIFEST edit is handled as §5.5/§5.6 row G.
13. **Column families.** Create, drop and release as §4.2 and §4.5; a dropped family's data is readable through its handle until released; it is gone after a restart; families do not interfere (a write to one changes no other's `view`).
14. **Costs expressed.** (a) T-W as FS-12.9 grades against `R_rocks`; (b) T-D as theorems over S-runs; (c) T-IO, stating how it is expressed or that it is not; (d) T-H: **state** whether it is expressible, with no grade attached. Each bound proved, argued or marked unproved.
15. **Assumption ledger** against §5.1–§5.2 and §10.2, including every [Known, UNVERIFIED] item the proofs use.

---

## 9. Scope: what is abstracted away, and what RocksDB does there (recorded)

| Excluded or abstracted | What RocksDB does | Why |
|---|---|---|
| Concurrency: several writer threads, background threads running beside writes, write groups, pipelined writes | "the same `rocksdb::DB` object may be safely shared by multiple concurrent threads" ([BO] Concurrency) | F-028 G2: semantic, single-writer test. Background work is interleaved as atomic device-action steps |
| Write stalls and `no_slowdown` | delays writes when L0 or memtables are full | a timing behaviour, not a state-based failure (V3-C5 modelled `WriteStall`; this test does not) |
| Bloom filters, block cache, index/filter block reads, compression, table formats, prefix extractor, `total_order_seek` | [IT] Prefix Iterating; [LC] | cost-only; probabilistic I/O is out of scope |
| Byte layout of WAL blocks (32 KB, fragments), SST blocks, varints | [WFF] | a semantic test; record validity and block membership are kept |
| `kSkipAnyCorruptedRecords`, WAL recycling and archiving, `max_total_wal_size` | [WRM]; [WFF] recyclable format; [MT] | out of consistency scope / triggers only |
| `atomic_flush` | "either all or no memtables of the column families of interest are persisted" ([AF]) | only needed without the WAL ([AF]); recorded |
| Merge failure (`Corruption` from FullMerge) | "RocksDB will usually reply to the client with a Status::Corruption" ([MO]) | the chosen operator never fails |
| Transactions, 2PC, user timestamps, TTL, compaction filters, blob files, external file ingestion, backups, checkpoints, secondary instances, `MultiGet` | — | out of the engine core tested |
| Universal and FIFO compaction, subcompactions, trivial moves' details | [CP], [LC] | leveled only; a trivial move is a compaction whose outputs equal its inputs (allowed) |
| Compaction picking policy (scores, `max_bytes_for_level_*`) | [LC] Compaction Picking | demonic in §4.7; it matters only to D4–D5 |

## 10. Declared abstractions and assumptions (with their relation to C-5.6)

### 10.1 Size and layout abstractions
1. **Sizes in entries.** Memtable, file and level sizes are counted in entries, not bytes. Byte sizes would need value lengths only (`len` is in Β₅), so this is a simplification, not an avoidance [IA].
2. **Blocks** are an abstract partition of a file's entries into at most `B` consecutive entries. Index blocks, filter blocks and caching are abstracted.
3. **Range-tombstone truncation at file boundaries** ([DRI]) is abstracted to "a file's fragments cover only its key range".

### 10.2 Device-model assumptions
- **Perfect checksums** [Assum]: a torn or corrupt WAL record, SST block or MANIFEST edit is always detected. RocksDB does not claim this. It is the G-3 analogue, an external, undischarged property.
- **Honest sync** (FA-1-like) [Assum]; **atomic rename** [Assum]; **directory sync** makes create/unlink/rename durable [Assum].
- **One crash kind per event**; repeated crashes, including during recovery, are allowed.

### 10.3 Choices the author made knowing C-5.6's limits
1. **UInt64AddOperator, not StringAppendOperator** (§1.2). This makes L-12 (no `Str ↔ Int`, no `mod`) relevant. The opposite choice would have hidden it.
2. **Keys and values are byte strings with the bytewise comparator**, which is FS-1.3's `<` on `Str`. Custom comparators are out of scope; a comparator that is not a fixed L₅ formula would be a function argument (G4).
3. **Iterator positions are client arguments** (§4.3), so iterator steps are observers. RocksDB's cursor is stateful; the presentation is equivalent because the view is fixed [IA]. This avoids any need for an iterator to be an operation with a witness.
4. **SingleDelete misuse is presented demonically** (§4.6), because FS-13 requires total semantics with deterministic failure. RocksDB calls it undefined.
5. **`rec(σ, kind)` is a model function, not an observer** (§3.2). RocksDB has no such call. Requiring it as an L₅ observer would require replaying merges inside an observer, which L-105 and L-12 forbid in C-5.6; that would test the specification's invention, not RocksDB.
6. **Sequence numbers are not returned** (as V3-C5's challenge). RocksDB exposes them (snapshot sequence numbers) [Known, UNVERIFIED (high)]; returning them would add an observer and change no obligation.

### 10.4 Assumptions about RocksDB marked [Known, UNVERIFIED]
Collected from the text: consecutive per-op seqs in a batch; `sync ∧ disableWAL` rejected; writes to dropped families fail; `drop_cf(0)` fails; per-family log numbers and the replay check (R3); F2 directory sync; F2′; CURRENT via temporary file and rename; torn last MANIFEST edit ignored; orphan deletion; recovery-time flush; skiplist costs; merging-iterator costs; WA and space-amplification forms; little-endian fixed64; wrap-around. A result must re-check each one it relies on, or carry it in the assumption ledger (obligation 15).

---

## 11. Example run

Parameters: `N = 3`, `wrm = kPointInTimeRecovery` (with variants), `mwf = false`. `[n]` is `enc(n)`. Families: `0` ("default") and `1` ("meta", created in step 1). Seqs are shown for checking only.

**Part A.**
1. Fresh `open()` → Ok. `create_cf("meta")` → **1**. `list_cfs() = {(0,"default"), (1,"meta")}`.
2. `put(0, "a", [1], ¬sync)` (seq 1); `merge(0, "a", [2], ¬sync)` (seq 2). `get(0, "a") = {("val", [3])}`.
3. `write([put(1, "m", "x"), merge(0, "b", [5])], sync)` (seqs 3, 4). `get(0, "b") = [5]` (no base: 0 + 5); `get(1, "m") = "x"`.
4. `S := get_snapshot()` (p = 4).
5. `delete_range(0, "a", "c", ¬sync)` (seq 5). `get(0, "a") = ∅`; `get(0, "b") = ∅`; `get(0, "a", S) = [3]`; `get(0, "b", S) = [5]`.
6. `merge(0, "a", [7], ¬sync)` (seq 6). `get(0, "a") = [7]` (base: the range tombstone, so 0 + 7).
7. `switch_memtable(0)` (WAL `log(2)` created) and `flush(0)` (F1–F6): family 0's seqs 1, 2, 4, 5, 6 go to one L0 file; the edit sets `ln(0) = 2`; F2′ syncs `log(1)` (it holds family 1's seq 3). `log(1)` is **not** unlinked (`ln(1) = 1`). Every observer is unchanged.
8. `merge(0, "a", [2⁶⁴ − 1], ¬sync)` (seq 7). `get(0, "a") = [6]` (7 + 2⁶⁴ − 1 mod 2⁶⁴).
9. `put(0, "c", "zz", ¬sync)` (seq 8); `merge(0, "c", [1], ¬sync)` (seq 9). `get(0, "c") = [1]` (`|"zz"| ≠ 8`, so the base counts 0).
10. `I := new_iterator({0}, ⊥)` (p = 9). `scan(I, 0, "", "d") = [("a", [6]), ("c", [1])]`; `iter_seek(I, 0, "b") = {("c", [1])}`; `iter_seek_for_prev(I, 0, "b") = {("a", [6])}`.
11. `release_snapshot(S)`. `compact(0, 0, {the L0 file}, Out)` to L1. Allowed (§4.9), among others: `Out` holds the single entry `("a", 6, Put [7])` and nothing else: `a`'s entries collapse within one stripe (no live snapshot below 6; `I` pins 9); `b`'s merge (seq 4) is hidden by the tombstone (seq 5) and no snapshot sees it; the tombstone is bottom-most for `[a, c)` and hides nothing that remains. `scan(I, 0, "", "d")` and every `get` are unchanged.
12. `crash(power, ∅)`: no pending operation lands. Durable: the L1 file and the MANIFEST (step 11's K3), `log(1)` (synced in steps 3 and 7). `log(2)` holds seqs 7–9, unsynced: lost.
13. `open()` (PIT): R2 gives `ln(0) = 2`, `ln(1) = 1`; R3 replays `log(1)`: its records of family 0 are **skipped** (log number 1 < `ln(0) = 2`), seq 3's `("m", "x")` is applied to family 1; `log(2)` is empty. Result: `get(0, "a") = [7]`, `get(0, "b") = ∅`, `get(0, "c") = ∅`, `get(1, "m") = "x"`. This is **`C₆`**: `j = 6`, `a = 9` (acknowledged), `b = 6` (durable through the flush). `I` and `S` no longer exist.

**Variants of step 12.**
- **12′** `crash(app)`: every pending append lands. `open()` replays `log(2)`'s seqs 7–9: `get(0, "a") = [6]`, `get(0, "c") = [1]`: **`C₉`** (row A).
- **12″** `crash(power, sel)` where `sel` lands seq 7's and seq 9's records and not seq 8's (whose bytes are then invalid). PIT: replay seq 7, stop at seq 8: `get(0, "a") = [6]`, `get(0, "c") = ∅`: **`C₇`**. TolerateTail: an invalid record followed by a valid one: `open()` → `Err(Corruption)`. Absolute: `Err(Corruption)`.
- **12‴** As 12″, but no record of `log(2)` lands except a torn seq-7 record: PIT and TolerateTail give `C₆`; Absolute gives `Err(Corruption)`.

**Part B (`disableWAL`, row C), continuing from step 13.**
1. `put(0, "d", [1], disableWAL)` (seq 7); `put(0, "e", "y", sync)` (seq 8).
2. `crash(app)`. `open()`: `log(2)`'s successor holds only seq 8's record. `get(0, "e") = "y"`, `get(0, "d") = ∅`. The calls committed in order were `d` then `e`, so the recovered state is **no `C_j`** (obligation 6(b)).

**Part C (no double replay, obligation 8).** In step 13, a recovery that ignored `ln(0)` would replay `log(1)`'s seqs 1, 2, 4, 5, 6 onto the L1 file. Under the read function of §3.1 over the multiset of entries, the replayed operands of `a` (seqs 2 and 6) sit above or beside the collapsed base, and `get(0, "a")` would not be `[7]`: for example, seq 6's operand `[7]` above the L1 base `Put [7]` at seq 6 gives `[14]` [IA; the exact value depends on how duplicate (key, seq) pairs are read, which RocksDB's pages do not state, so the obligation is "some observer differs from every `C_j`", not this number].

**Consistency self-check** (by the author; not independent, as F-028 §8 item 3 warns).
- Arithmetic: step 2: 1 + 2 = 3. Step 3: no base, 0 + 5 = 5. Step 5: the tombstone (seq 5) covers `a` (seqs 1, 2 < 5) and `b` (seq 4 < 5); at `S` (p = 4) it is invisible, so `a = 3`, `b = 5`. Step 6: seq 6 > 5, base = tombstone, 0 + 7. Step 8: 7 + (2⁶⁴ − 1) = 2⁶⁴ + 6 ≡ 6. Step 9: `dec("zz") = 0`, so 1. Step 10: `b` is covered, `"m"` is in family 1, so the scan has `a` and `c` only; seek-for-prev of `"b"` is the greatest visible key ≤ `"b"`, which is `"a"`.
- Step 11: the collapse `Put [7]` at seq 6 equals `read(0, "a", p)` for every `p ≥ 6`; no live snapshot or iterator has `p < 6` (`S` released, `I` at 9), so §4.9 allows it; the dropped tombstone hides only entries also dropped.
- Step 13: `C₆` is the state after six calls: `a` = 7, `b` and `c` absent, `m = "x"`; the recovered state matches. `j = 6 ≥ b = 6`, and `j < a = 9`: an acknowledged-write loss permitted by row D.
- Step 12″: `C₇` has `a = 6` and no `c`; matches. TolerateTail and Absolute follow §5.5's table with the [Read] of "tail".
- Part B: `C₇` (after `d`) contains `d`; `C₈` contains `d` and `e`; the recovered state has `e` and not `d`, so it is neither. Part B's step 2 needs the record of seq 8 in a WAL that recovery reads: `log(2)` survived step 13 or a new WAL was created by recovery; either way the record is replayed [Read].
- Every error in the run is produced under its §4–§5 condition; every non-determinism (step 11's `Out`, step 12's `sel`) is stated with its allowed set or a concrete choice. No invariant of §6 is contradicted: I9 holds at step 7 (F2 before F4), I10 keeps `log(1)` (step 7), I11 is the reason for step 13's skip.
