# Real-structure test R-1: SQLite's on-disk database (single writer), B-tree file format, rollback journal and WAL

- **Date:** 2026-12-18.
- **Status:** phase 1 (specification). Written **before** any construction. No Lean was run. Nothing was committed.
- **Purpose:** a scoped **semantic** test of frozen C-5.6 v1 against a real storage structure, as recommended by `research/findings/F-028-stage-e-failure-analysis-C56.md` §8 item 4(1). The predictions are in `PREDICTION.md` (same folder), written before construction.
- **Not independent validation.** SQLite is public, and the author of this specification read the frozen foundation (C-5.6, C-4.12 FS-12 to FS-16), F-028, `validation/PROTOCOL.md` and the round-3 results V3-C7 and V3-C11 **before** writing it, as the brief required. Every abstraction choice below that touches a known C-5.6 limit says so (§10), so a reader can judge whether the specification was tailored. The result of this test is regression-like evidence only (F-028 §8 item 4; PROTOCOL Stage E).
- **Isolation.** The sealed repository was not read, listed or hashed. No file outside `validation/real-structures/sqlite/` was created or modified.
- **Format.** The format of `validation/disclosed/withheld/challenges-v3.md` (parameters, carrier, denotation, identity, operations, invariants, cost, crash semantics, obligations, example run), with the general acceptance criteria 1–9 of that file and the grading rules G-1..G-8 of `validation/PROTOCOL.md` applying unchanged.

**Labels** (as in F-028): [Doc] behaviour stated by an SQLite document, cited by page and section · [Def] definition of this specification · [Read] a reading of an SQLite document where the document does not say it verbatim · [Assum] modelling assumption that no fetched SQLite document states · [Known, UNVERIFIED] literature result from memory · [IA] informal argument · [Unres] open question.

---

## 0. Sources

All pages were fetched on 2026-12-18 with a web-fetch tool. **Caveat:** that tool returns an extract produced by a summarising model, so the quotations below are near-verbatim and must be re-checked against the live pages before a result relies on their exact wording. No page failed to fetch.

| Key | Page | Sections used |
|---|---|---|
| [FF] | https://www.sqlite.org/fileformat2.html ("Database File Format") | 1.1 Hot Journals; 1.2 Pages; 1.3 The Database Header (1.3.2, 1.3.3, 1.3.4, 1.3.5, 1.3.6, 1.3.7, 1.3.8, 1.3.9, 1.3.16); 1.4 The Lock-Byte Page; 1.5 The Freelist; 1.6 B-tree Pages; 1.7 Cell Payload Overflow Pages; 1.8 Pointer Map Pages; 2.1 Record Format; 2.2 Record Sort Order; 2.3 / 2.4 rowid and WITHOUT ROWID tables; 2.5 Representation Of SQL Indices; 2.6 Storage Of The SQL Database Schema; 3 The Rollback Journal; 4.1 WAL File Format; 4.2 Checksum Algorithm; 4.3 Checkpoint Algorithm; 4.4 WAL Reset; 4.5 Reader Algorithm; 4.6 WAL-Index Format |
| [AC] | https://www.sqlite.org/atomiccommit.html ("Atomic Commit In SQLite") | 2 Hardware Assumptions; 3.1–3.12 Single File Commit; 4.1–4.6 Rollback; 5 Multi-file Commit; 6.1 Always Journal Complete Sectors; 6.2 Dealing With Garbage Written Into Journal Files; 6.3 Cache Spill Prior To Commit; 7.1–7.6 Optimizations; 8 Testing; 9.1–9.5 Things That Can Go Wrong |
| [WAL] | https://www.sqlite.org/wal.html ("Write-Ahead Logging") | 1 Overview; 2 How WAL Works; 2.1 Checkpointing; 2.2 Concurrency; 2.3 Performance Considerations; 3.3 Persistence of WAL mode; 4 The WAL File; 6 Avoiding Excessively Large WAL Files; 7, 8 shared memory; 9 SQLITE_BUSY |
| [WF] | https://www.sqlite.org/walformat.html ("WAL-mode File Format") | 1.2 the "-wal" file; 1.3 the "-shm" file; 1.4 File Lifecycles; 2.1.1 mxFrame; 2.1.2 nBackfill; 2.3.1, 2.3.2 locks and operations (WAL reset, close); 3 Recovery |
| [LK] | https://www.sqlite.org/lockingv3.html ("File Locking And Concurrency In SQLite Version 3") | 3.0 Locking; 4.0 The Rollback Journal (hot-journal conditions); 4.1 Dealing with Hot Journals; 4.2 Deleting Stale Super-Journals; 5.0 Writing to a Database File; 6.0 How To Corrupt Your Database Files; 7.0 Transaction Control At The SQL Level |
| [PR] | https://www.sqlite.org/pragma.html | `synchronous` (OFF, NORMAL, FULL, EXTRA and the mode matrix); `journal_mode`; `wal_checkpoint`; `wal_autocheckpoint`; `auto_vacuum`; `integrity_check`; `secure_delete`; `cell_size_check` |
| [AI] | https://www.sqlite.org/autoinc.html ("SQLite Autoincrement") | 1 Summary; 2 Background (rowid choice); 3 The AUTOINCREMENT Keyword |

**Discrepancies between SQLite's own pages, recorded, not resolved:**
- Hot-journal "non-empty" condition: [AC] §4.2 says the journal "is not an empty file"; [LK] §4.0 says "Its size is greater than 512 bytes". This specification uses [LK]'s condition, which is the stricter of the two (§5.4) [Read].
- [WF] §2.1.2 places nBackfill at offset 128 in its prose and at bytes 96..99 in its header table. Offsets are abstracted here, so this does not matter.
- [WAL] (wal.html) does not describe recovery; [WF] §3 and [FF] §4.6 do. This specification uses [WF] §3.

---

## 1. Parameters

Fixed for the life of an instance (G-5 applies):

| Parameter | Values in scope | Source |
|---|---|---|
| Page size `U` (usable size; reserved bytes = 0) | a power of two, 512 ≤ U ≤ 65536 | [FF] §1.3.2, §1.3.4 ("usually 0") |
| Journal mode `jm` | `DELETE` (primary); `TRUNCATE`, `PERSIST` (recorded, §5.4); `WAL` | [PR] `journal_mode` |
| Synchronous `sy` | `FULL`, `EXTRA` with a rollback journal; `FULL`, `NORMAL` with WAL | [PR] `synchronous` |
| Auto-checkpoint threshold `A` (WAL) | integer ≥ 1, default 1000 | [WAL] §2.1; [PR] `wal_autocheckpoint` |
| auto_vacuum | `NONE` only | [PR] `auto_vacuum` (the default) |
| Text collation | `BINARY` only | [FF] §2.2 ("The default collating function for all strings is BINARY") |
| Sector size | equal to `U` [Assum, §10.2] | [AC] §6.1 explains why it matters |

Out of scope configurations, with SQLite's documented guarantees (recorded, no obligation):
- `sy = OFF`: "the database might become corrupted if the operating system crashes or the computer loses power" ([PR] synchronous); matrix entry "Not consistent" in both modes.
- `jm ∈ {MEMORY, OFF}`: "the database file will very likely go corrupt" on an application crash mid-transaction ([PR] journal_mode).
- `sy = NORMAL` with a rollback journal: matrix entry "Maybe not consistent" ([PR] synchronous). The exact sync points under NORMAL are not given on the fetched pages beyond "sync at the most critical moments, but less often than in FULL mode", so no guarantee can be specified [Doc + Unres].

---

## 2. Carrier / concrete state

The carrier has four layers. Layers P and F are **S-level state** (as the buffer pool and log are in V3-C7, and the page cache and disk in V3-C11): the challenge's crash is an S-level environment action on them (§5). Only the observers of §4 are visible.

### 2.1 Layer L (logical content) [Def]

- **Values** `Val := NULL | Int(z) | Text(s) | Blob(s)`, with `z` a 64-bit signed integer and `s` a byte string. REAL values are out of scope (§10.1).
- **Table content** `TC := finite map Rowid ⇀ Str`, with `Rowid := {z : −2^63 ≤ z ≤ 2^63 − 1}` ("always a 64-bit signed integer", [AI] §1; [FF] §1.6, §2.3). A row's value is its **record**, an opaque byte string: the record format of [FF] §2.1 is the SQL layer's encoding and is not interpreted at this layer (§10.1).
- **Index content** `IC_m := finite set of keys` `(v₁, …, v_m, r)` with `vᵢ ∈ Val` and `r ∈ Rowid`: "a record composed of the columns that are being indexed followed by the key of the corresponding table row … all keys in an index are unique" ([FF] §2.5). `m ≥ 1` is fixed per index.
- **Key order** `<_rec` on index keys ([FF] §2.2): column by column, left to right, the first unequal pair decides; within a column "NULL values … sort first", numeric values next "in numeric order", then text by the collation (BINARY: "compares strings byte by byte using the memcmp() function"), then BLOBs "last and in the order determined by memcmp()". The rowid column is compared numerically.
- **Schema** `Sch := finite set of rows (type, name, tbl_name, rootpage, sql)` with `type ∈ {"table", "index"}` ([FF] §2.6; views and triggers are out of scope).
- **A logical database** `DB := (Sch, Trees)` where `Trees` maps each `rootpage` of `Sch` to a `TC` (type "table") or an `IC_m` (type "index").

### 2.2 Layer P (page images) [Def, from [FF] §1.2–§1.8]

A **page image** is one of ([FF] §1.2: "every page in the main database has a single use"):
- `TLeaf(cells)`, `TInt(cells, right)`: table b-tree leaf (flag 0x0d) and interior (0x05) pages. A leaf cell is `(rowid, local : Str, ovfl : PageNo⊥)`; an interior cell is `(child : PageNo, key : Rowid)`; `right` is the right-most pointer ([FF] §1.6).
- `ILeaf(cells)`, `IInt(cells, right)`: index b-tree leaf (0x0a) and interior (0x02) pages. A leaf cell is `(key, local : Str, ovfl : PageNo⊥)`; an interior cell is `(child, key, local, ovfl)` ([FF] §1.6).
- `Ovfl(next : PageNo or 0, frag : Str)`, `|frag| ≤ U − 4` ([FF] §1.7).
- `FTrunk(next : PageNo or 0, leaves : list of PageNo)`, `FLeaf` (content irrelevant: "Freelist leaf pages contain no information", [FF] §1.5).
- `LockByte`: the page containing file offsets 1073741824..1073742335, never used ([FF] §1.4). It exists only in files larger than 1 GiB.
- `Garbage`: the content of a page after a torn or garbage write (§5.2). It is not a well-formed page.

Page 1 additionally carries the **header** `Hdr := (U, writeVer, readVer, changeCounter, dbSize, freeHead, freeCount, schemaCookie, versionValidFor)` ([FF] §1.3; `writeVer = readVer = 1` for legacy and 2 for WAL, §1.3.3) and is "always a table b-tree page", the root of `sqlite_schema` ([FF] §1.6, §2.6).

A **database image** `Img` is a map `{1, …, N} → page image` with `N = dbSize` ([FF] §1.2: "Pages are numbered beginning with 1"; maximum page number 2³² − 2).

**Byte encodings are abstracted** (§10.1): varints, the cell pointer array, freeblocks and fragments, big-endian integers and the record format are not modelled. Two quantities that they determine **are** kept, because they fix structure:
- the **payload size** `P` of a cell: `|rec|` for a table row; for an index key, `P := psz(key)`, the length of the key's [FF] §2.1 record encoding, taken as a given function;
- the **local/overflow split** of [FF] §1.6, with `X = U − 35` (table leaf) or `((U − 12)·64/255) − 23` (index), `M = ((U − 12)·32/255) − 23`, `K = M + ((P − M) mod (U − 4))`, divisions read as integer (floor) division [Read]: if `P ≤ X` the whole payload is local; else if `K ≤ X`, `K` bytes are local; else `M` bytes are local. The rest is stored in a chain of `⌈(P − local)/(U − 4)⌉` overflow pages ([FF] §1.6, §1.7). For a table cell, `local ++ frag₁ ++ … ++ frag_j = rec`; for an index cell the same equation holds with `enc(key)`, the §2.1 encoding, in place of `rec` (the bytes of `enc(key)` are never observable, §3).
- **Page capacity** is abstracted to a predicate `fits(U, cells)` that is monotone (a subset of a fitting cell list fits) and admits at least one cell of any payload, after the overflow split [Def]. The b-tree "balance" algorithm is not documented on the fetched pages, so **which well-formed layout** results from an insert or a delete is a **demonic choice** (§4) [Def].

### 2.3 Layer F (files and device) [Def; the device behaviour is [AC] §2]

- **Files.** `db` (an array of page images), `jrnl` (the rollback journal, "the same name as the database with '-journal' appended", [FF] §3), `wal` (a header and a list of frames, [FF] §4.1). The `-shm` wal-index is **volatile** state of the connection: "the shm file is never fsync()-ed" and "is not required to recover the database following a crash" ([WF] §1.3).
- **Journal content** ([FF] §3): a header `(magic, count, nonce, N₀, sectorSize, U)` where `count` is the number of valid page records and `N₀` the "initial size of the database in pages", followed by page records `(pgno, original image)`. The per-record checksum is abstracted (§10.2).
- **WAL content** ([FF] §4.1): a header `(magic, version, U, ckptSeq, salt₁, salt₂)` and frames `(pgno, commitSize, salt₁, salt₂, image)`, where `commitSize` is "for commit records, the size of the database file in pages after the commit. For all other records, zero." A frame is **valid** iff its salts match the header and its cumulative checksum is correct; the checksum is abstracted to a validity flag (§10.2).
- **Each file has** a durable image, a durable existence bit, and a queue of **pending** device operations: `write(i, x)`, `truncate(n)`, `create`, `unlink`.
- **Device actions:** `write`, `truncate`, `create`, `unlink` append to the queue; reads see the newest value (pending included). `fsync(f)` makes every pending operation on `f` durable: "the flush or fsync will not return until all pending write operations for the file that is being flushed have completed" ([AC] §2). `fsync_dir` makes pending `create`/`unlink` durable (introduced by [PR] `synchronous` EXTRA: "the directory containing a rollback journal is synced after that journal is unlinked").

### 2.4 Layer V (volatile connection state) [Def]

`open : Bool`; the transaction state `tx ∈ {none, write}`; the **page cache** (the current images of pages changed by the open transaction); in WAL mode the wal-index values `mxFrame` (the index of the last valid commit frame) and `nBackfill` ("the number of frames in the WAL file which have been copied back into the main database", [WF] §2.1.2); and the list of committed-but-not-acknowledged device actions in progress (§4.3). Locks are not modelled (§9).

---

## 3. Abstract denotation and identity semantics

**Decoding** [Def]. `dec(Img)` is the logical database read from a well-formed image: each b-tree reachable from a root listed in page 1's `sqlite_schema` tree gives its content, with each payload reassembled as `local ++ frag₁ ++ …` along its overflow chain. In WAL mode the image read is the **WAL view**: page `p` is "the last valid instance of page P that is followed by a commit frame or is a commit frame itself" up to `mxFrame`, else the page in `db` ([FF] §4.5; [WF] §2.1.1).

**Three logical views** [Def]:
- `view(σ)`: the connection's current logical database, including the open transaction's uncommitted changes;
- `committed(σ)`: the logical database of the last committed transaction;
- `durable(σ)`: the logical database that recovery (§5.4, §5.5) would produce from the **durable** images alone, i.e. after a power crash in which no pending device operation lands. It is a model observer, not an SQLite call (the device as `durable` in V3-C11).

**Identity semantics** [Def]:
- Two database states are the same iff `view`, `committed` and `durable` are equal.
- A row's identity is its **rowid** within its table ([FF] §2.3, "the rowid of the SQL table is the 64-bit signed integer key"), not its page, cell position or overflow page numbers. An index entry's identity is its key.
- A tree's identity is its **root page number**, which **is** observable through `sqlite_schema.rootpage` ([FF] §2.6). With auto_vacuum NONE a root page does not move [Read of [PR] `auto_vacuum`: only FULL and INCREMENTAL move pages].
- **Not observable:** every non-root page number; which page holds a cell; cell order within a page beyond key order; the split history; the freelist's shape and order; overflow page numbers; the bytes of `enc(key)`; the header counters; the journal and the WAL; `mxFrame` and `nBackfill`. They are observable only through cost (§7) and through `durable` (which reads the files only through recovery).

---

## 4. Operations

The interface is a **b-tree-level** interface defined by this specification, close to what the SQL layer issues; it is **not** SQLite's C API (whose b-tree interface is internal and not on the fetched pages). Index maintenance, constraints, triggers and SQL parsing belong to the SQL layer and are out of scope (§9).

Notation: `Result<T> = Ok(T) | Err(E)`; "fails with X" leaves the state unchanged. Every operation other than `open` fails with `Closed` if the connection is closed (priority 0, above every other error). Where several errors apply, the first in the listed order wins.

### 4.1 Client operations

| Operation | Returns | Errors (priority order) | Effect on `view` |
|---|---|---|---|
| `open()` | `Ok` | — (no-op if already open) | Runs recovery (§5.4 hot journal; §5.5 WAL) and opens the connection |
| `begin()` | `Ok` | `TxActive` | Starts a write transaction |
| `create_table(name : Str, sql : Str)` | `root : Int` | `NoTx`, `NameExists` | Allocates a root page (§4.4), adds `("table", name, name, root, sql)` to `sqlite_schema`; schema cookie incremented ([FF] §1.3.9: "incremented whenever the database schema changes") |
| `create_index(name, tbl : Str, sql, m : Int)` | `root` | `NoTx`, `NameExists`, `NoSuchTable`, `BadArity` (m < 1) | Root page, schema row `("index", name, tbl, root, sql)`, cookie incremented. The index starts empty (filling it is the SQL layer's job) |
| `drop(name)` | `Ok` | `NoTx`, `NoSuchObject` | Removes the schema row; **every** page of the tree and of its overflow chains goes to the freelist; cookie incremented |
| `insert(root, r : Int⊥, rec : Str)` | `rowid` | `NoTx`, `NoSuchTree`, `NotTable`, `RowidRange` (r ∉ Rowid), `RowidExists`, `Full` | Adds `rowid ↦ rec`. If `r = ⊥`: `rowid := max + 1`, or 1 if the table is empty; if `max = 2^63 − 1`, any unused positive rowid (demonic); `Full` iff no positive rowid is unused (§4.5) [AI] §2 |
| `delete(root, r)` | `n ∈ {0, 1}` | `NoTx`, `NoSuchTree`, `NotTable` | Removes the row if present; its overflow pages go to the freelist |
| `update(root, r, rec)` | `n ∈ {0, 1}` | `NoTx`, `NoSuchTree`, `NotTable` | Replaces the record if present |
| `index_insert(root, key)` | `Ok` | `NoTx`, `NoSuchTree`, `NotIndex`, `BadArity` (wrong m), `DuplicateKey` | Adds the key |
| `index_delete(root, key)` | `n ∈ {0, 1}` | `NoTx`, `NoSuchTree`, `NotIndex`, `BadArity` | Removes the key if present |
| `commit()` | `Ok` | `NoTx` | Commits by the mode's protocol (§5.3, §5.5); returns only after the protocol's last device action; then, in WAL mode, auto-checkpoint if the WAL holds ≥ `A` frames ([WAL] §2.1; [PR] `wal_autocheckpoint`: "Automatic checkpoints are PASSIVE") [Read: "statement finishes" read as "commit returns"] |
| `rollback()` | `Ok` | `NoTx` | `view := committed`; device effect §5.3 |
| `checkpoint(mode ∈ {PASSIVE, FULL, RESTART, TRUNCATE})` | `Ok` | `TxActive` [Def: a choice of this specification; the fetched pages do not say what happens inside a write transaction] | Rollback modes: no-op ("a harmless no-op", [PR] `wal_checkpoint`). WAL: §5.5. With one connection and no readers, PASSIVE, FULL and RESTART all copy every frame [Read of [PR]]; TRUNCATE also truncates the WAL to zero bytes |
| `close()` | `Ok` | `TxActive` [Def, as above] | WAL: checkpoint, then unlink the WAL and shm files ([WF] §1.4); closes the connection |

`NoSuchTree` means `root` is not a `rootpage` in `sqlite_schema` (page 1 itself is accepted as the table `sqlite_schema` only by observers).

### 4.2 Observers (total; read `view`)

| Observer | Output |
|---|---|
| `get(root, r)` | the record, or `∅` |
| `scan(root, lo, hi)` | the sequence of `(rowid, rec)` with `lo ≤ rowid < hi`, in increasing rowid |
| `index_scan(root, lo, hi)` | the sequence of keys `k` with `lo ≤_rec k <_rec hi`, in `<_rec` order |
| `index_seek(root, k)` | the least key `≥_rec k`, or `∅` |
| `count(root)` | the number of entries |
| `schema()` | the set of `sqlite_schema` rows |
| `integrity_check()` | `["ok"]` iff every invariant of §6 holds of the current image ([PR] `integrity_check`: "If pragma integrity_check finds no errors, a single row with the value 'ok' is returned") |
| `committed_db()`, `durable_db()` (model observers) | `committed(σ)`, `durable(σ)` in full |

For an unknown or wrong-kind `root`, the scan observers return the empty sequence and `get`, `index_seek` return `∅` (observers are total, FS-13).

### 4.3 Atomicity of steps

Every operation is a fixed sequence of **device actions** (§5.3, §5.5) and volatile updates. A `crash` (§5.1) may occur **between any two consecutive device actions** of any operation, including `open`'s recovery and a checkpoint. The return value of a multi-step operation is the return of its last step. How a construction presents the steps (one invocation per device action, client-driven, as V3-C7's `restart_step`) is a construction choice.

### 4.4 Page allocation and the freelist [Doc + Read]

- "Unused pages are stored on the freelist and are reused when additional pages are required" ([FF] §1.5). [Read]: a page is taken from the freelist when it is non-empty, and the file is extended (page `N + 1`) only when it is empty. Which freelist page is taken is demonic.
- Pages freed by `delete`, `update`, `drop` and by b-tree rebalancing go to the freelist; the file does not shrink ([PR] `auto_vacuum` NONE: "the database file remains the same size").
- Freelist structure: trunk pages linked from `freeHead`, each holding a next pointer and a list of leaf page numbers ([FF] §1.5); `freeCount` = "the total number of pages on the freelist" ([FF] §1.3.8).

### 4.5 Declared readings forced by the specification format

1. **Rowid exhaustion.** [AI] §2: past `2^63 − 1`, SQLite "starts picking positive candidate ROWIDs at random … If no unused ROWID can be found after a reasonable number of attempts, the insert operation fails with an SQLITE_FULL error." A failure that depends on random attempts is not a deterministic failure. This specification fails with `Full` **only** when no positive rowid is unused, and otherwise chooses demonically among unused positive rowids [Def; a strengthening of SQLite's guarantee, declared].
2. **Rowid reuse.** Without AUTOINCREMENT, "ROWIDs from previously deleted rows might be reused" ([AI] §2); `max + 1` is computed on the current table, including the open transaction. AUTOINCREMENT (`sqlite_sequence`, [AI] §3) is out of scope.
3. **Layout.** Every success outcome whose image is well-formed (§6) and decodes to the right logical database is allowed (demonic), subject to §4.4. The balance algorithm is not specified.

---

## 5. Failure and crash model

### 5.1 Environment actions

| Action | Argument | Effect |
|---|---|---|
| `crash(app)` | — | The process dies; the OS survives, so **every** pending device operation lands ([AC] §2: the OS buffers writes; [PR] synchronous OFF: "If the application running SQLite crashes, the data will be safe"). Layer V is lost; the connection is closed |
| `crash(power, sel)` | `sel : Set((file, item, fate))` | Each pending operation lands or not as `sel` says (missing entries: not landed), in any order. A pending `write` may instead land **torn**, leaving `Garbage` in that page only. A write that extends a file may leave `Garbage` in the extension. Layer V is lost; the connection is closed |
| `spill()` | — | Rollback modes, inside a write transaction, only after steps J1–J4 of §5.3 have run for the pages concerned: writes some changed pages to `db` before commit ([AC] §6.3: "A cache spill causes the lock on the database file to escalate from reserved to exclusive") |

Sources of the power-crash fates ([AC] §2): sector writes are "not atomic" but "linear"; "powersafe overwrite" (a write does not damage bytes outside its range), so damage is confined to the written page; "the file size is updated before the file content", so an extension may hold garbage; "a file deletion is atomic from the point of view of a user process" (an `unlink` lands wholly or not at all).

### 5.2 What the model excludes (out of the failure model; SQLite documents them as unprotected)

| Excluded event | SQLite's statement |
|---|---|
| `fsync` that returns before the data are durable, or loses writes | assumed away in [AC] §2; "neither of these interfaces works as advertised on many systems" ([AC] §9.2); [LK] §6.0 |
| Broken file locking | [AC] §9.1; [LK] §6.0 |
| Garbage written into the database or journal by other software or hardware faults | "There is nothing SQLite can do to defend against these kinds of problems" ([AC] §9.4) |
| Deleting or renaming a hot journal; separating the database from its WAL | [AC] §9.5; [LK] §6.0; [WAL] §4 ("transactions that were previously committed to the database might be lost, or the database file might become corrupted") |
| Partial file deletion | [AC] §9.3 |
| Network filesystems | [WAL] §1 ("WAL does not work over a network filesystem"); [LK] §6.0 |

### 5.3 Rollback-journal commit protocol (`jm = DELETE`, `sy ∈ {FULL, EXTRA}`)

During a write transaction the changed pages live in the cache ([AC] §3.6). The device actions of `commit()` are, in order:

| Step | Device action | Source |
|---|---|---|
| J1 | `create(jrnl)`; write the header with `count = 0` and `N₀ := dbSize`, then one record `(p, original image of p)` for every page `p ≤ N₀` the transaction changes, by whole sectors | [AC] §3.5, §6.1, §6.2 ("initially zero"); [FF] §3 (header fields) |
| J2 | `fsync(jrnl)` | [AC] §3.7 ("The first flush writes out the base rollback journal content") |
| J3 | write the header's `count` | [AC] §3.7 |
| J4 | `fsync(jrnl)` | [AC] §3.7 ("Then the header is flushed to disk") |
| D1 | write every changed and new page to `db`, including page 1 (change counter incremented, [FF] §1.3.6) | [AC] §3.9 |
| D2 | `fsync(db)` | [AC] §3.10; [LK] §5.0 |
| C | `unlink(jrnl)`: **the commit point** | [AC] §3.11 ("This is the instant where the transaction commits"); [LK] §5.0; [PR] DELETE |
| X | `fsync_dir` (EXTRA only) | [PR] synchronous EXTRA |

`commit()` returns after C (FULL) or X (EXTRA).

- [Read] Pages numbered above `N₀` (new pages) need no journal record, because rollback restores the size `N₀` recorded at header offset 16 ([FF] §3 gives the field; no fetched page states the truncation verbatim). This specification **requires** rollback and recovery to set `dbSize := N₀` and to truncate `db` to `N₀` pages.
- [Doc] Freelist leaf pages taken by the transaction are not journaled ([AC] §7.3: "the database is not harmed by the omission").
- [Assum A-create] A pending `create(jrnl)` becomes durable no later than J2's `fsync(jrnl)`. No fetched page says whether SQLite syncs the directory after creating the journal. Without A-create, a power crash after D1 could lose the journal's directory entry while page writes land, which would break atomicity; this case is recorded as [Unres U-S1].
- `rollback()` with no spill: discard the cache, `unlink(jrnl)` if it was created. With a spill (pages already in `db`), the hot-journal procedure of §5.4 runs, followed by `unlink(jrnl)`.
- **TRUNCATE and PERSIST** commit by truncating the journal to zero length or by overwriting its header with zeros ([PR] `journal_mode`; [AC] §7.6). Their device sequences after D2 are not given in more detail on the fetched pages, so they carry no obligation here (recorded, §9).

### 5.4 Hot-journal recovery (`open()` in rollback modes)

A journal is **hot** iff ([LK] §4.0): it exists; its size is greater than 512 bytes; its header is non-zero and well-formed; its super-journal exists or the name is empty (always empty here, §9); there is no RESERVED lock (always true after a crash in the single-process model, [Assum]: a process's locks die with it). [AC] §4.2 gives the same list with "not an empty file".

Recovery ([LK] §4.1 steps 4–6; [AC] §4.4–§4.5): R1 write the first `count` page records' original images back to `db`; R2 truncate `db` to `N₀` [Read, §5.3]; R3 `fsync(db)` ("Wait for the rolled back changes to be written onto persistent storage"); R4 `unlink(jrnl)` ("Delete the journal file"). A crash during R1–R4 leaves the journal hot, and recovery re-runs ([AC] §4.6: "back in the state that it would have been if the aborted transaction had never started").

### 5.5 WAL protocol (`jm = WAL`)

| Phase | Device actions, in order | Source |
|---|---|---|
| **Commit** | W0 (only if the WAL is to be reset, below) write a new WAL header with `salt₁ + 1` and a fresh `salt₂`; W1 append one frame per changed page, the last with `commitSize := dbSize` after the commit (the **commit frame**); W2 `fsync(wal)` **if `sy = FULL`** (none if NORMAL); then `mxFrame :=` the new commit frame | [FF] §4.1, §4.4; [WAL] §2 ("A COMMIT occurs when a special record indicating a commit is appended to the WAL"), §2.3 ("Writers sync the WAL on every transaction commit if PRAGMA synchronous is set to FULL but omit this sync if … NORMAL") |
| **Checkpoint** | K1 `fsync(wal)`; K2 write to `db`, for each page with a frame ≤ `mxFrame`, its last such frame's image, and set `dbSize` from the last commit frame [Read]; K3 `fsync(db)`; then `nBackfill := mxFrame`; TRUNCATE mode: K4 `truncate(wal, 0)` | [FF] §4.3 ("the WAL is first flushed … Then valid content of the WAL is transferred into the database file. Finally, the database is flushed"); [WF] §2.1.2; [PR] `wal_checkpoint` |
| **Reset** | At the first commit after `nBackfill = mxFrame`, step W0 runs and new frames start at the beginning; the salt change invalidates old frames "that have already been checkpointed but not yet overwritten" | [FF] §4.4; [WF] §2.3.2 ("Reset the WAL file") |
| **Recovery** (`open()`) | rebuild `mxFrame` by "a single pass over the WAL, from beginning to end. The checksums are verified on each frame … The scan stops at the end of the file or at the first invalid checksum. The mxFrame field is set to the index of the last valid commit frame"; `nBackfill := 0` | [WF] §3; [FF] §4.6 |
| **Rollback** | discard the cache; nothing is written | [WAL] §2 (the database file is untouched until a checkpoint) [Read] |

`EXTRA` "is no different from FULL in WAL mode" ([PR] synchronous).

### 5.6 Crash semantics (required abstract guarantees)

Let `C₀, C₁, …, C_n` be the committed logical databases of an execution (`C_i` after the i-th commit whose commit point was reached), and `a` the index of the last commit whose `commit()` **returned** before the crash. After `crash(…)` and a completed `open()`, the database must satisfy:

| Configuration | Atomic and consistent | Durable | SQLite source |
|---|---|---|---|
| `crash(app)`, any in-scope configuration | `view = C_j` for one j, image well-formed | `j ≥ a` | [AC] §2; [PR] synchronous OFF (application crash) |
| `DELETE`, `EXTRA`, power | `view = C_j`, well-formed | `j ≥ a` | [PR] matrix: EXTRA "ACID" |
| `DELETE`, `FULL`, power | `view = C_j`, well-formed | **not guaranteed**: "a single transaction that commits right before a power loss might get rolled back upon reboot. The database will not go corrupt. But the last transaction might go missing" | [PR] synchronous EXTRA paragraph; matrix: FULL "Maybe not durable" |
| `WAL`, `FULL`, power | `view = C_j`, well-formed | `j ≥ a` | [PR]: FULL "is … ACID … in WAL mode" |
| `WAL`, `NORMAL`, power | `view = C_j`, well-formed; moreover `j ≥ b`, where `b` is the last commit whose frames were made durable (by a checkpoint's K1) | **not guaranteed**: "A transaction committed in WAL mode with synchronous=NORMAL might roll back following a power loss or system crash" | [PR] synchronous NORMAL; [WAL] §2.3 |

In every row the result is a **whole** committed state: no transaction is partly applied, and no uncommitted change survives.

---

## 6. Invariants

Each must hold in every reachable state **at every point between device actions**, for the image read through the journal/WAL rules (I1–I7), and for the durable files (I8–I11):

1. **Single use.** Every page `1..N` has exactly one use: a page of exactly one b-tree, an overflow page of exactly one cell's chain, a freelist trunk or leaf page, or the lock-byte page ([FF] §1.2). No page is leaked or doubly used.
2. **B-tree order.** "All keys within the same page are unique and are logically organized in ascending order"; an interior page "contains K keys together with K+1 pointers"; "For any key X, pointers to the left of a X refer to b-tree pages on which all keys are less than or equal to X. Pointers to the right of X refer to pages where all keys are greater than X" ([FF] §1.6). Table data are in leaves only.
3. **B-tree shape.** "all children of an interior b-tree have the same depth"; "Every b-tree page has at most one parent"; page types agree with the tree kind; page 1 is the `sqlite_schema` table root ([FF] §1.6, §2.6).
4. **Overflow.** Every cell's local size follows the X/M/K rule of [FF] §1.6; its chain has `⌈(P − local)/(U − 4)⌉` pages, ends with next = 0, and reassembles the payload ([FF] §1.7).
5. **Freelist.** `freeHead` and the trunk chain list exactly the free pages; `freeCount` equals their number ([FF] §1.3.8, §1.5).
6. **Header.** `U` is valid; `dbSize = N` where the in-header size is valid ([FF] §1.3.7); `writeVer = readVer = 2` iff `jm = WAL` ([FF] §1.3.3).
7. **Schema.** Every `sqlite_schema` row's `rootpage` is the root of a tree of its type; every tree's root except page 1 appears in exactly one row; names are unique.
8. **Journal-before-database (rollback modes).** A page `p ≤ N₀` of `db` is overwritten during a transaction only after J1–J4 have made its original image durable in a journal whose `count` covers it ([AC] §3.7–§3.9; [LK] §5.0 step 3: "the rollback journal data is safely on the disk surface").
9. **Commit point (rollback modes).** While a journal is hot, `durable` = the state before its transaction; once `unlink(jrnl)` is durable, the state after it.
10. **WAL-before-database.** In WAL mode `db` is written only by a checkpoint, only with images of frames `≤ mxFrame`, and only after K1 ([FF] §4.3).
11. **Generation.** No frame written before a WAL reset is valid after it ([FF] §4.4).

---

## 7. Cost guarantees

| Bound | Statement | Label |
|---|---|---|
| Point access | `get`, `insert`, `delete`, `update`, `index_insert`, `index_delete`, `index_seek`: O(d) page reads, with d the tree depth, d = O(log_F n) for a minimum fanout F ≥ 2, plus O(U) work per page at fixed U; plus the overflow chain, O(⌈P/U⌉) pages | [Known, UNVERIFIED (high)] B-tree bound; [FF] §1.6: the thresholds "give a minimum fanout of 4 for index b-trees" [Doc]; table interior fanout [IA] |
| Range | `scan`, `index_scan`: O(d + number of pages holding the output) page reads | [Known, UNVERIFIED (high)] |
| Rollback-journal commit (DELETE) | exactly 3 `fsync` (J2, J4, D2) plus 1 `fsync_dir` under EXTRA; journal writes = changed pages ≤ N₀ (rounded up to whole sectors) + header; database writes = changed and new pages | [AC] §3.7, §3.10, §6.1; [PR] EXTRA |
| WAL commit | frames written = changed pages; 1 `fsync` under FULL, 0 under NORMAL | [WAL] §2.3; [FF] §4.1 |
| Checkpoint | 2 `fsync` (K1, K3); database writes ≤ number of frames | [FF] §4.3 |
| Auto-checkpoint | a checkpoint runs whenever the WAL reaches `A` frames at commit (default 1000) | [WAL] §2.1; [PR] |
| Recovery | rollback: O(count) page writes, 1 `fsync`; WAL: one pass over the frames | [LK] §4.1; [WF] §3 |
| Space | file pages = b-tree pages + overflow pages + freelist pages (+ lock-byte page); the file does not shrink (auto_vacuum NONE); with one connection and every checkpoint completing, the WAL holds at most `A` plus one transaction's frames | [PR] auto_vacuum; [IA] from §5.5 |

Costs are stated per fixed `U` (G-5). No bound is stated uniformly in `U`.

---

## 8. Proof obligations

1. **Decoding refines the logical operations.** On every reachable state, the image satisfies I1–I7, and every client operation moves `dec(image)` exactly as §4 says on `view`; every observer equals its definition on `dec(image)`.
2. **Logical semantics.** Map semantics of table trees, set semantics of index trees, order of `scan`/`index_scan` by rowid and `<_rec`, rowid allocation (§4.1, §4.5), every error under exactly its condition with no state change.
3. **Overflow round trip.** For every payload size `P` and every `U` in range, the X/M/K split and the chain reassemble the payload exactly; the number of overflow pages is as I4 says (example: `U = 512`, `P = 1000` gives 39 local bytes and 2 overflow pages).
4. **Freelist conservation.** Every operation, `rollback`, recovery and checkpoint preserves I1 and I5. Freed pages are reused before the file grows (§4.4).
5. **Rollback-journal atomicity.** For `DELETE` with `FULL` or `EXTRA`: for a power crash between any two device actions of any commit, rollback, spill or recovery, and for every `sel` (including torn writes and garbage extensions), the completed recovery gives `view = C_n` (crash before C lands) or `C_{n+1}` (after), with a well-formed image. Recovery is restartable: a crash during R1–R4 followed by a complete recovery gives the same result.
6. **Durability.** EXTRA, and WAL with FULL: `j ≥ a` (§5.6). **Counterexample obligation (FULL, DELETE):** a concrete trace in which `commit()` returns, a power crash drops the pending `unlink(jrnl)`, recovery finds the journal hot and rolls back an acknowledged transaction, and the result is consistent.
7. **WAL atomicity and prefix recovery.** For every crash point and `sel`: recovery gives `C_j` for some j, the committed states form a prefix (no later commit without an earlier one), and `j ≥ b` (§5.6). **Counterexample obligation (NORMAL):** a concrete trace in which an acknowledged commit is lost after a power crash.
8. **Checkpoint and reset safety.** A crash at any point of K1–K4 or of a reset (W0, W1) leaves `durable` unchanged by the checkpoint, and a later complete checkpoint gives the same database file content.
9. **Necessity counterexamples.** (a) If D1 runs before J2–J4 (invariant 8 broken), some crash gives a state that is no `C_j`. (b) If a hot journal is deleted before recovery ([AC] §9.5), some crash gives a state that is no `C_j`. (c) If W0's salt change is omitted (invariant 11 broken), state whether some crash makes recovery apply a frame from an earlier generation, and give the trace if so [Unres: whether a trace exists under the abstracted checksum].
10. **Torn pages.** Under 5.1's torn-write fate, the journal (rollback modes) and frame validity (WAL) suffice; no recovered page is `Garbage`.
11. **Costs expressed** (§7), proved or marked unproved.
12. **Assumption ledger.** Every assumption the proofs use is listed against §5.1–§5.2 and [AC] §2, in particular honest `fsync` and A-create.

---

## 9. Scope: what is abstracted away, and what SQLite does there (recorded)

| Abstracted or excluded | What SQLite does (cited) | Why excluded |
|---|---|---|
| **Concurrency across processes and connections** | Five lock states UNLOCKED, SHARED, RESERVED, PENDING, EXCLUSIVE ([LK] §3.0); RESERVED before writing and PENDING→EXCLUSIVE before writing the database ([AC] §3.4, §3.8); `SQLITE_BUSY` ([LK] §5.0; [WAL] §9) | F-028 G2 (L-1, L-18): the test is semantic and single-writer. One connection, effectively exclusive |
| **Multi-reader WAL** | Readers keep an "end mark" for a snapshot ([WAL] §2.2); read marks bound checkpoints, which "only run to completion if all reader are using the last transaction in the WAL" ([FF] §4.3; [WF] §2.3.1); checkpoint starvation ([WAL] §6) | as above |
| **wal-index format and shared memory** | `-shm`, mmapped, native byte order, rebuilt on recovery ([FF] §4.6; [WAL] §7–§8; [WF] §1.3) | volatile and rebuildable; modelled by `mxFrame`, `nBackfill` only |
| **Multi-file commit, super-journal** | `-mj…` super-journal, commit at its deletion ([AC] §5; [LK] §4.2, §5.0) | one database file |
| **Byte encodings** | varints, cell pointer arrays, freeblocks (≤ 60 fragmented bytes), big-endian integers, record serial types ([FF] §1.6, §2.1) | a semantic test; the structure they determine (keys, cells, pages, overflow split) is kept |
| **Checksums** | journal per-record checksum (used under NORMAL; "not necessary if the synchronous setting is FULL", [AC] §6.2); WAL cumulative Fletcher-style checksum ([FF] §4.2) | idealised as a perfect validity flag (§10.2) |
| **Balancing algorithm** | not described on the fetched pages | layout is demonic (§4.5) |
| **REAL values, NOCASE/RTRIM/custom collations, DESC indexes, WITHOUT ROWID tables, views, triggers** | [FF] §2.1, §2.2, §1.3.10, §2.4, §2.6 | REAL: no floats (see PREDICTION); the rest narrows the test without changing its storage mechanics |
| **SQL layer** | index maintenance, constraints, autocommit ([LK] §7.0) | above the b-tree |
| **AUTOINCREMENT, pointer-map pages, auto_vacuum FULL/INCREMENTAL, VACUUM** | [AI] §3; [FF] §1.8; [PR] `auto_vacuum` | auto_vacuum NONE |
| **Optimizations** | cache retained between transactions, exclusive mode, atomic single-sector updates, safe append (count = −1), persistent journals ([AC] §7.1–§7.6) | performance; the atomic-sector and safe-append properties are **not** assumed |
| **TRUNCATE and PERSIST journal modes, rollback with NORMAL** | [PR] `journal_mode`; [AC] §7.6 | sequences not given in detail on the fetched pages; recorded, no obligation |
| **Savepoints and statement journals** | not on the fetched pages | out |

## 10. Declared abstractions and assumptions (with their relation to C-5.6)

### 10.1 Value and encoding abstractions

The author knew, when choosing these, that C-5.6's Β₅ has no division, remainder, floats, substring, `Str → Int` or `Int → Str` (C-5.6 §7, L-12 amended). Each choice is listed so that its effect on the test can be judged.
1. **Records of table rows are opaque byte strings.** This is SQLite's own layering ([FF] §2.3: the table b-tree stores the record as payload). Not decoding them avoids `Str → Int`; it does not change any b-tree behaviour.
2. **No REAL values.** Excludes numeric comparison of floats in index keys. Forced by scope, and coincides with G3(b) of F-028.
3. **Byte encodings abstracted**, but payload sizes, the X/M/K split and fragment contents kept. `K` uses `mod`; X and M use division by 255 on the constant `U` only.
4. **`psz(key)` given.** The encoded length of an index key is taken as a function of the key; its bytes are never observable.

### 10.2 Device-model assumptions

- **Sector = page** [Assum]. [AC] §6.1 journals whole sectors; with sector = page every changed page is journaled exactly once.
- **Perfect checksums** [Assum]. A torn or garbage journal record or WAL frame is always detected. SQLite does not claim this; a garbage frame that passes the checksum is outside this specification (the analogue of G-3's idealised hash, to be recorded as an external, undischarged property).
- **A-create** (§5.3) [Assum], and [Unres U-S1] for its failure.
- **Locks die with the process** [Assum] (§5.4).
- **One crash kind per event**, app or power (§5.1). Repeated crashes, including during recovery, are allowed.

---

## 11. Example run

Parameters: `U = 512`, `jm = DELETE`, `sy = EXTRA` for part A; `jm = WAL` with `sy = NORMAL` for part B (as a second instance whose initial state is part A's final durable file). `X = 477`, `M = 39` (table leaf). In scans, `−∞` and `∞` abbreviate `−2^63` and `2^63`.

**Part A (rollback journal).**
1. Fresh database: page 1 is an empty `sqlite_schema` leaf; `N = 1`; freelist empty. `open()` → Ok.
2. `begin()`; `create_table("t", "CREATE TABLE t(x)")` → **2** (freelist empty, so page `N + 1`); `insert(2, ⊥, "x1")` → **1**; `insert(2, ⊥, "x2")` → **2**; `commit()` → Ok. `schema() = {("table","t","t",2,"CREATE TABLE t(x)")}`; `scan(2, −∞, ∞) = [(1,"x1"), (2,"x2")]`.
3. `begin()`; `insert(2, 10, B)` with `|B| = 1000` → **10**. Overflow split: `K = 39 + (961 mod 508) = 492 > 477`, so 39 bytes are local and the remaining 961 go to **2** overflow pages (508 + 453 bytes). `commit()` runs J1–D2; `crash(power, sel)` with D1's writes landed, some torn, before C.
4. `open()`: the journal is hot; recovery restores the original pages and `N₀ = 2`. `get(2, 10) = ∅`; `scan(2, −∞, ∞) = [(1,"x1"), (2,"x2")]`; `integrity_check() = ["ok"]`.
5. `begin()`; `insert(2, 10, B)` → 10; `commit()` → Ok (after X). `crash(power, ∅)`. `open()`: `get(2, 10) = B` (EXTRA: durable). Let `N₅` be the page count now; `N₅ ≥ 4` (page 1, the leaf of `t`, two overflow pages; more only if the chosen layout split a b-tree page, which §4.5 allows).
6. `begin()`; `delete(2, 10)` → **1**; `commit()` → Ok. The two overflow pages are on the freelist: `freeCount ≥ 2` (more if rebalancing freed b-tree pages); `N = N₅` (auto_vacuum NONE).
7. `begin()`; `insert(2, 11, B′)` with `|B′| = 1000` → **11**; `commit()` → Ok. Its two overflow pages are taken from the freelist (§4.4), so the file does not grow for them: `N = N₅` unless the chosen layout needed more pages than the freelist held.
8. `begin()`; `insert(2, ⊥, "x3")` → **12** (max + 1); `insert(2, 1, "y")` → `Err(RowidExists)`; `delete(2, 99)` → **0**; `commit()` → Ok.
9. Final: `scan(2, −∞, ∞) = [(1,"x1"), (2,"x2"), (11,B′), (12,"x3")]`; `scan(2, 2, 12) = [(2,"x2"), (11,B′)]`.

**Part B (WAL, NORMAL).** Start from part A's final file with `jm = WAL` (persistent, [WAL] §3.3).
1. `open()`; `begin()`; `insert(2, ⊥, "y1")` → **13**; `commit()` → Ok (frames appended, no sync). `crash(power, ∅)`.
2. `open()`: recovery finds no valid commit frame; `get(2, 13) = ∅`. **An acknowledged commit is lost** (obligation 7's counterexample); the result is part A's final state, consistent. (With `sy = FULL`, W2 would have made it durable and `get(2, 13) = "y1"`.)
3. `begin()`; `insert(2, ⊥, "y1")` → **13** (rowid reused); `commit()` → Ok; `checkpoint(PASSIVE)` runs K1, then K2 with a `crash(power, sel)` that tears one database page.
4. `open()`: K1 made the frames durable, so recovery sets `mxFrame` to the commit frame and `nBackfill = 0`; `get(2, 13) = "y1"`; reads of the torn page come from the WAL. `checkpoint(PASSIVE)` → Ok completes.
5. `begin()`; `insert(2, ⊥, "y2")` → **14**; `commit()` runs W0 (reset, new salts) and W1; `crash(power, sel)` with the new header landed and the new frames torn.
6. `open()`: no valid frame; `get(2, 14) = ∅`; `get(2, 13) = "y1"` (from the checkpointed database file); `integrity_check() = ["ok"]`.

**Consistency self-check** (as F-028 §8 item 3 asks of inventions; done by the author, not independently). Every operation of the run has exactly one outcome or a demonic set whose observable part is stated; every error in the run is produced under its §4.1 condition; the overflow arithmetic of step A3 follows §2.2; step A7's page count follows §4.4's reading, and is stated conditionally because the layout is demonic (§4.5); part B's step 2 follows the NORMAL row of §5.6; step B4 relies on K1 preceding K2 (§5.5) and on `nBackfill := 0` at recovery ([WF] §3); step B6 relies on invariant 11. No invariant is claimed that the run contradicts.
