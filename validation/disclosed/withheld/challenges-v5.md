# Validation round 5: sealed challenge set (challenges-v5)

Twelve established data structures and storage mechanisms. Each one is specified so that a grader can decide whether a proposed accommodation meets it. The companion bounded model is `challenges-v5-model.py`, in this folder.

Mix:
- real database or storage-engine mechanisms: items 1, 2, 3, 4, 6 (and the format in item 5);
- classic algorithmic structures with nontrivial cost bounds: items 5, 7, 8, 9, 10;
- composition items: items 11 and 12;
- crash, durability or corruption semantics: items 1, 2, 3, 6, 11 and 12.

Conventions used in every item:
- `⌈log2 n⌉` is written `lg n`, with `lg 1 = 0`.
- "Device write" means one block or page write issued to a storage device. "Flush" means a cache-flush barrier: when it completes, every write issued before it is durable.
- `⊥` means "absent" or "unmapped".

---

## Item 1: ext4 JBD2 journal in ordered mode, with revoke records

**Source.** The Linux JBD2 journalling layer as used by ext4 (`fs/jbd2/commit.c`, `recovery.c`, `revoke.c`, `checkpoint.c`; Linux 6.x) in `data=ordered` mode, with write barriers on, `journal_checksum` on and `journal_async_commit` off. Background: S. Tweedie, "Journaling the Linux ext2fs Filesystem", LinuxExpo 1998.

**Definition.** A block device holds home blocks and a circular journal. Each transaction does three things:
- it journals new contents of metadata blocks (written to the journal first and to their home locations later, at checkpoint);
- it writes data blocks in place, before the transaction's commit record ("ordered" mode);
- it may revoke blocks that it frees.

Recovery replays the committed transactions that have not been checkpointed. A revoke record stops replay of older journalled copies of a block that has since been freed and possibly reused as a data block.

**State.**
- Parameters:
  - `B`: the set of home block numbers;
  - `J`: the number of journal slots;
  - `t`: the descriptor capacity (tags per descriptor block);
  - `t_r`: the revoke-block capacity.
  The model and the examples use `t, t_r ≥ |B|`, so each transaction has one descriptor and at most one revoke block. The cost formulas below are general.
- Durable state:
  - `home: B → Value`;
  - `jr[0..J-1]`, each slot empty or holding one record;
  - journal superblock `sb = (tail_slot, tail_tid)`.
- Journal records:
  - `desc(tid, tags, has_revoke)`, where `tags` is the sorted list of journalled blocks;
  - `rev(tid, blocks)`;
  - `copy(tid, b, v)`;
  - `commit(tid, csum)`, where `csum` is a checksum over the transaction's preceding records (desc, rev, copies).
- Volatile (in-memory) state:
  - `next_tid`;
  - `head` (the next journal slot);
  - `used` (the number of slots from `tail` to `head`);
  - `unchecked` (the list of tids committed but not yet checkpointed);
  - the buffer cache, which holds the logical state.
- Block role (logical): each block is `meta`, `free` or `data`. Every block starts as `meta`, with initial value `init(b)`.

**Operations.**
- `commit(T)`. `T` maps some blocks to one action each: `meta(v)` (journalled), `data(v)` (written in place) or `revoke`.
  - Legality:
    - `revoke` only for a block whose role is `meta`;
    - `data(v)` only for a block whose role is `free` or `data`;
    - `meta(v)` for any block;
    - `T` is non-empty.
  - After the commit, roles become `meta`, `data` and `free` respectively.
  - Let `m = #meta`, `d = #data`, `r = #revoke`, and `need = ⌈m/t⌉·(desc) + m + ⌈r/t_r⌉ + 1`. With one descriptor this is `2 + m + [r>0]`.
  - Protocol:
    1. If `J − used < need`, run `checkpoint()` first.
    2. Issue the `d` data writes to their home locations.
    3. Issue desc, rev (if any) and copies to slots `head, head+1, …` (mod J).
    4. Flush.
    5. Issue `commit(tid, csum)` in the next slot.
    6. Flush.
    7. `commit` returns: `head += need`, `used += need`, append tid to `unchecked`, `next_tid += 1`.
- `checkpoint()`.
  1. For each block whose most recent action, over all committed transactions, is a `meta(v)` in a transaction listed in `unchecked`, issue the home write `v`.
  2. Flush.
  3. Write `sb := (head, next_tid)`.
  4. Flush.
  5. Set `used := 0` and `unchecked := []`.
- `recover()`, run after a crash on the durable state only.
  1. Scan. Start from `sb = (s, tid)`. A transaction at position `pos` is valid if all of these hold:
     - `jr[pos] = desc(tid, …)`;
     - the next records are `rev(tid, …)` (when `has_revoke` is set) and `copy(tid, b, ·)` for each tag `b` in order;
     - they are followed by `commit(tid, csum)` with a matching checksum;
     - the transaction fits in the slots not yet scanned (at most `J` slots in total).
     Valid transactions are accepted in sequence (`tid`, `tid+1`, …). The scan stops at the first one that is not valid.
  2. Revoke pass. `rev[b] := max tid` of the valid revoke records naming `b`.
  3. Replay pass. For each block `b`, find the last copy `copy(t, b, v)` among the valid transactions with `¬(b ∈ rev ∧ t ≤ rev[b])`. Issue one home write of `v` per such block.
  4. Flush.
  5. Write `sb := (pos_end, tid_end + 1)`, where `tid_end` is the first tid that is not valid. The bump by 1 is as in `jbd2_journal_recover`.
  6. Flush.
  7. Volatile state: `next_tid = tid_end+1`, `head = pos_end`, `used = 0`, `unchecked = []`.

**Observers.**
- `read(b)` while running returns the logical value: the value from the latest committed transaction, or the initial value.
- After recovery, `home(b)` and `sb`.

**Invariants.**
- I1. No slot is reused while it belongs to a transaction between `tail` and `head` (`used ≤ J`).
- I2. Within one flush epoch no location is written twice.
- I3. The tids of committed transactions are consecutive from `sb.tail_tid` in journal order starting at `sb.tail_slot`.

**Identity semantics.** Transactions are identified by tid. Tids are never reused: recovery skips one. Home blocks are identified by block number. A block's identity persists across role changes. Only its role and value change.

**Failure semantics.**
- Crash model: a crash may occur before any device write or flush, inside any operation, including inside `recover()`.
  - Writes issued since the last completed flush persist in any subset.
  - Single-block writes are atomic: no tearing.
  - Volatile state is lost.
- Define `S_k` as the state obtained by applying the first `k` transactions in commit order (`T_1..T_k`) to the initial state. Let `c` be the number of transactions whose `commit` had returned before the crash, and `n` the number started.
- After `recover()` completes there exists `k` with `c ≤ k ≤ n` such that, for every block `b`, with `a` = the last action on `b` in `T_1..T_k` (or "initial `meta(init(b))`" if there is none):
  - G1 (metadata atomicity and prefix): if `a = meta(v)` then `home(b) = v`;
  - G2 (ordered data): if `a = data(v)` then `home(b) = v`, or `home(b)` is a value written to `b` by a `data` action of some transaction after `a`, including transactions after `k` that were lost;
  - if `a = revoke`, `home(b)` is unconstrained (the block is free).
- G3 (durability): `k ≥ c`.
- The set of surviving transactions is exactly `T_1..T_k`, a prefix.
- After a crash, lost transactions are removed from the logical history. Their data writes may remain in free or data blocks and are admissible under G2.
- G4 (restartable recovery): if `recover()` is itself interrupted by a crash (any number of times), the next completed `recover()` yields exactly the home state that an uninterrupted `recover()` from the first post-crash device state would have yielded.
- G5 (revoke): a block that was journalled in `T_i`, revoked in `T_j` (`j > i`) and then written as data in `T_l` (`l > j`, `l ≤ k`) ends with `T_l`'s value, or with a later data value. It never ends with `T_i`'s stale copy. This follows from G2 and is listed separately as an obligation.

**Cost bounds.** Parameters: `m, d, r` (per transaction), `t`, `t_r`, `J`, `u`.
- C1. `commit(T)` without a forced checkpoint issues exactly `d + m + ⌈m/t⌉ + ⌈r/t_r⌉ + 1` device writes and 2 flushes, and no device reads. With a forced checkpoint, add C3.
- C2. `recover()` issues at most `J + 1` device reads (superblock plus at most `J` slots), at most `u + 1` writes and 2 flushes, where `u ≤ J` is the number of distinct blocks with a copy in a valid transaction.
- C3. `checkpoint()` issues at most `q + 1` writes and 2 flushes, where `q` is the number of distinct metadata blocks journalled by transactions in `unchecked` (`q ≤ J`).
- Memory-resident state (rule b): during recovery, the revoke table (at most `J·t_r` entries) and the per-block final-copy table (at most `J` entries). During normal operation, the volatile state above and the buffers of the running transaction (`O(m+d)`). Nothing else is assumed cached.

**Proof obligations.**
1. G1 and G3: for every crash point, the surviving set is a prefix `T_1..T_k` with `c ≤ k ≤ n`, and metadata blocks equal `S_k`.
2. G2: data blocks satisfy the ordered-mode constraint.
3. G4: restartability under nested crashes.
4. G5: the revoke-protects-reused-block property.
5. I1–I3 hold in every reachable state.
6. C1–C3.

**Example run.**
- Setup: `J = 9`, `B = {0,1}`, `init = {0:−1, 1:−2}`.
- Transactions:
  - `T1 = {0: meta(A)}`, at slots 0–2: desc1, copy(1,0,A), commit1.
  - `T2 = {0: revoke, 1: meta(B)}`, at slots 3–6: desc2, rev(2,[0]), copy(2,1,B), commit2.
  - `T3 = {0: data(D)}`: home write `0 := D`, then slots 7–8: desc3 (no tags), commit3.
- No checkpoint runs. Crash after `T3` returns.
- Recovery:
  - The scan from `sb = (0,1)` accepts tids 1, 2 and 3. `rev = {0:2}`.
  - Replay skips `copy(1,0,A)` because `1 ≤ 2`, and writes `home(1) := B`.
  - Result: `home = {0:D, 1:B}`, `sb = (0, 5)`.
- Without the revoke record, `home(0)` would be the stale `A`, which violates G2 and G5.

**Abstracted.**
- The jbd2 descriptor-block tag formats, 64-bit block numbers, checksum algorithms (csum v3 is modelled as an exact checksum), `journal_async_commit`, fast commits, and multiple running and committing transactions at once (here commits are sequential).
- Escaped blocks, the journal superblock's other fields, and the data=journal and writeback modes.
- Torn single-block writes; bit-rot inside the journal.
- ext4's allocator (block roles stand in for bitmap state).

---

## Item 2: Linux md RAID-1 with an internal write-intent bitmap

**Source.** Linux md `raid1` personality with internal bitmap (`drivers/md/raid1.c`, `drivers/md/md-bitmap.c`, Linux 6.x; `mdadm --level=1 --bitmap=internal`). Simplified to two members `A` (primary) and `B`.

**Definition.** Two mirrored devices of `N` blocks. A persistent bitmap has one bit per chunk of `C` consecutive blocks. Before any data write to a chunk is issued, the chunk's bit is set and made durable. Bits are cleared lazily once the chunk has no writes in flight. After a crash, or when a failed member is re-added, only the chunks whose bits are set are resynchronised.

**State.**
- Parameters: `N` (blocks), `C` (chunk size, which divides `N`).
- Durable state: `A[0..N−1]`, `B[0..N−1]`, `bm ⊆ {0..N/C−1}` (the on-disk bitmap, stored on every present member).
- Membership: `failed ∈ {false, true}` (whether `B` has failed). While `B` is failed its content is frozen.
- Volatile state: `resyncing` flag, in-flight write.

**Operations.**
- `write(b, v)`.
  1. If `chunk(b) ∉ bm`, set the bit and write the bitmap durably to every present member, completing this before step 2.
  2. Issue `A[b] := v`, and `B[b] := v` unless `B` has failed.
  3. When all issued writes complete, acknowledge.
- `clean()`. If `B` is present, clear all bits and write the bitmap. This is legal only when no write is in flight. md's bitmap daemon does this after a delay.
- `fail()`. `B` fails. While it is failed, writes go to `A` only and bits are never cleared.
- `readd()`. `B` returns with its frozen content. Resync:
  1. Set `resyncing`.
  2. For each chunk in `bm`, copy its `C` blocks `A → B`.
  3. Clear all bits and write the bitmap.
  4. Clear `resyncing`.
- `assemble()` after a crash.
  - If `B` was failed, it stays failed: no resync.
  - Otherwise run the resync of `readd()` steps 1–4, with `A` as the source.

**Observers.** `read(b)`:
- if `B` has failed, or `chunk(b) ∈ bm`, or a resync is running: returns `A[b]`;
- otherwise returns either mirror's value. The two must agree, so the result is the same.

**Invariants.**
- I1 (clean chunks agree). At every instant at which no data write is pending, and in every crash state, for every chunk `c ∉ bm`, `A` and `B` agree on all of `c`'s blocks. This holds whether `B` is present or frozen-failed.
- I2. While `B` has failed, no bit is cleared.

**Identity semantics.** Blocks are identified by number. The same block number on `A` and `B` is one logical block. Chunks are identified by `⌊b/C⌋`. A re-added member is the same member: only dirty chunks are copied.

**Failure semantics.**
- Crash model:
  - Bitmap writes are synchronous and atomic.
  - At a crash, the in-flight data writes (`A[b]`, `B[b]`) persist in any subset.
  - Crashes may also occur during resync, between block copies, and repeatedly.
- Member failure is `fail()`. Its effects are as defined above.
- Guarantees:
  - G1. Between operations, `read(b)` equals the last acknowledged write to `b` (initially 0).
  - G2. After a crash and `assemble()`, for every `b`, `read(b) ∈ {last acknowledged value} ∪ {value of the write to b in flight at the crash}`. From assembly on, repeated reads return the same value, even before the resync completes.
  - G3. When a resync completes, `A = B`.
  - G4. A resync interrupted by a crash restarts from the bitmap, and G2 and G3 still hold.

**Cost bounds.** Parameters: `N`, `C`, `D = |bm|`, number of present members `p ∈ {1,2}`.
- C1. `write`: exactly `p` data writes, plus `p` bitmap writes if the chunk's bit was clear (else 0).
- C2. Resync: exactly `C·D` block reads from `A` and `C·D` writes to `B`, plus `p` bitmap writes. This is independent of `N`.
- C3. `read`: 1 device read.
- Memory-resident: the bitmap (`N/C` bits).

**Proof obligations.**
1. I1 at every reachable and crash state.
2. G1.
3. G2.
4. G3.
5. G4.
6. C1 and C2.

**Example run.**
- Setup: `N = 4`, `C = 2`, all blocks 0.
- `write(1,x)`: sets bit 0 (2 bitmap writes), then `A[1] = B[1] = x`.
- `clean()`: clears the bits.
- `write(2,y)`: sets bit 1. Crash after only `A[2]` persists.
- Assembly resyncs chunk 1, copying blocks 2 and 3 from `A`: 2 reads and 2 writes. Then `A = B = [0,x,y,0]`, and `read(2) = y` (allowed: in flight).
- Alternative: only `B[2]` persisted. Resync copies `A[2] = 0`, giving `A = B = [0,x,0,0]`, and `read(2) = 0` is the last acknowledged value.

**Abstracted.**
- Bitmap chunk-counter details (the in-memory 16-bit counters per chunk) and bitmap daemon timing.
- Read balancing heuristics, write-behind, failfast, bad-block lists, `recovery_offset`, and event counters.
- More than two members; the choice of resync source when both members are "in sync" (fixed to `A`).

---

## Item 3: ClickHouse MergeTree parts with a sparse primary index

**Source.** ClickHouse `MergeTree` table engine (ClickHouse docs, "MergeTree"; source `src/Storages/MergeTree/`, v23–v24). Covered features:
- immutable data parts named `partition_minblock_maxblock_level`;
- `primary.idx` holding the first key of each granule of `index_granularity` rows, and mark files;
- parts written under `tmp_` and atomically renamed;
- merges that produce a covering part;
- at startup, parts covered by another part are treated as outdated.

Simplifications: one partition, one column that is the sort key, fixed granularity `G` (no adaptive granularity), no replication, no deduplication.

**Definition.** Inserted rows become a new immutable part sorted by key. Background merges combine a contiguous run of parts into one part. A query `[lo,hi]` uses each part's sparse index to read only the candidate granules.

**State.**
- Durable state: a set of part directories, each `('tmp'|'final', (minb, maxb, level, rows))`, where `rows` is a sorted multiset of keys.
- Volatile state: `active` (a set of parts); `next_block`.
- Granules of a part: consecutive groups of `G` rows. `first[i]` is the key of row `i·G`. `g_p = ⌈|rows_p|/G⌉`.

**Operations.**
- `insert(batch)`, for a non-empty multiset of keys:
  1. `n := next_block++`.
  2. Write `tmp` part `(n, n, 0, sort(batch))`.
  3. Rename it to final, atomically. In memory, add it to `active`.
  4. Acknowledge.
- `merge(p_1..p_m)`, for `m ≥ 2` parts that are adjacent in block order among `active`:
  1. Write `tmp` part `(p_1.minb, p_m.maxb, max level + 1, sorted union of rows)`.
  2. Rename it to final. In memory, replace the sources by it.
  3. Remove the source directories, one at a time.
- `load()` after a crash:
  1. Delete `tmp` parts.
  2. `active := {final parts not covered by another final part}`, where `q` covers `p` iff `q ≠ p ∧ q.minb ≤ p.minb ∧ p.maxb ≤ q.maxb`.
  3. Delete the covered parts.
  4. `next_block := 1 + max maxb` over the final parts.
- `query(lo, hi)`: for every active part, find the candidate granules by binary search over `first`. Candidate `i` satisfies `first[i] ≤ hi` and (`i = g−1` or `first[i+1] ≥ lo`). Read them and return the multiset of rows `x` with `lo ≤ x ≤ hi`.

**Observers.** `query`, `active` (part names), and the part contents.

**Invariants.**
- I1. The block ranges of active parts are pairwise disjoint.
- I2. Every block number of an acknowledged and surviving insert lies in exactly one active part.
- I3. Each active part's rows equal the sorted multiset union of the batches of the surviving inserts whose block numbers it covers.

**Identity semantics.**
- A part is identified by `(minb, maxb, level)`. An insert is identified by its block number. A merged part's identity names exactly the block range it replaces.
- Rows have no identity beyond their key and multiplicity: duplicates are kept.

**Failure semantics.**
- Crash model: a crash may occur before any directory write, rename or removal. Each of these is atomic. Volatile state is lost. `load()` runs before the next operation.
- G1 (query correctness): at every reachable state, including immediately after `load()`, `query(lo,hi)` equals the multiset of keys in `[lo,hi]` over all surviving inserts.
- G2 (insert atomicity): an insert in flight at a crash is entirely visible iff its rename happened. Acknowledged inserts survive.
- G3 (merge atomicity): a merge interrupted at any point leaves every row visible exactly once. If the merged part's rename happened, the sources (even if still on disk) are inactive. Otherwise the sources stay active.

**Cost bounds.** Parameters: `G`, `g_p`, `P_a` (number of active parts), `r_p` (rows of part `p` in `[lo,hi]`), `s` (batch size).
- C1. `query` reads at most `Σ_p (⌈r_p/G⌉ + 2)` granules over the active parts.
- C2. Locating the candidates in part `p` takes at most `2·(lg g_p + 1)` key comparisons. With C1, the CPU cost is `O(Σ_p lg g_p + rows read)`.
- C3. `insert` writes `⌈s/G⌉` granules plus `O(1)` metadata, including one rename. `merge` reads `Σ g_{p_i}` granules and writes `⌈Σ|rows|/G⌉` granules, plus `O(m)` directory operations.
- Memory-resident: the primary indexes of all active parts, `Σ_p g_p` keys. Marks are part of the primary index for this purpose. Granule data is not memory-resident.

**Proof obligations.**
1. I1, I2 and I3 at every reachable state.
2. G1.
3. G2.
4. G3.
5. C1 and C2.

**Example run.**
- Setup: `G = 2`.
- `insert([2,0,1])` gives part `(1,1,0,[0,1,2])`.
- `insert([1,1])` gives part `(2,2,0,[1,1])`.
- `merge` writes `(1,2,1,[0,1,1,1,2])` and renames it. Crash before the sources are removed: the disk holds all three final parts.
- `load()` makes `active = {(1,2,1)}`.
- `query(1,1)`: `first = [0,1,2]`, the candidates are granules 0..1 (2 reads ≤ `⌈3/2⌉+2`), and the result is `{1,1,1}`.

**Abstracted.**
- Multiple partitions and columns, column files and compression, adaptive granularity, skip indexes, and `FINAL`.
- Replacing, Summing and Collapsing variants, replication and ZooKeeper coordination, insert deduplication, mutations, TTL, and part mutation versions.
- The delay before outdated parts are deleted.

---

## Item 4: ZooKeeper data tree with sessions, ephemeral and sequential znodes, watches and multi

**Source.** Apache ZooKeeper 3.8 (Programmer's Guide; `DataTree.java`, `WatchManager.java`). P. Hunt et al., "ZooKeeper: Wait-free coordination for Internet-scale systems", USENIX ATC 2010.

**Definition.** A hierarchical namespace of znodes. Each znode has data, a version, a child version and an optional ephemeral owner (a session). Updates are totally ordered by a transaction id (`zxid`). Sequential znodes get a 10-digit suffix taken from the parent's child version. Watches are one-shot notifications.

**State.**
- `nodes: path → (data, version, cversion, ephemeralOwner, czxid, mzxid, pzxid)`. `"/"` always exists. `ephemeralOwner = 0` means persistent.
- `alive`: a set of session ids.
- `zxid`: an integer.
- `watches`: a set of `(session, kind, path)`, with `kind ∈ {data, exist, child}`.
- Ghost: `seqever`, the set of all sequential names ever created.

**Operations.** Each successful mutation is one transaction: `zxid += 1`, and every timestamp it sets uses the new zxid. Failed operations change nothing.
- `create(s, path, data, ephemeral, sequential)`.
  - Errors are checked in this order:
    - `SESSIONEXPIRED` if `s ∉ alive`;
    - `NONODE` if the parent is missing;
    - `NOCHILDRENFOREPHEMERALS` if the parent is ephemeral;
    - `NODEEXISTS`.
  - The name is `path` (plus `%010d` of the parent's `cversion` if sequential).
  - New node `(data, 0, 0, s if ephemeral else 0, z, z, z)`.
  - Parent: `cversion += 1`, `pzxid := z`.
  - Returns the name.
- `delete(s, path, ver)`, with `path ≠ /`.
  - Errors are checked in this order:
    - `NONODE`;
    - `BADVERSION` if `ver ≠ −1 ∧ ver ≠ version`;
    - `NOTEMPTY`.
  - Parent: `cversion += 1`, `pzxid := z`.
- `setData(s, path, data, ver)`.
  - Errors: `NONODE`, `BADVERSION`.
  - Effect: `version += 1`, `mzxid := z`. Returns the new version.
- `getData(s, path, watch)`, `getChildren(s, path, watch)` and `exists(s, path, watch)`.
  - They read. Errors: `NONODE` (except for `exists`), `SESSIONEXPIRED`.
  - With `watch`, they register `(s, data, path)`, `(s, child, path)`, or for `exists`: `data` if the node exists, else `exist`.
- `multi(ops)`. All operations are applied in order in one transaction, with one zxid. If any fails, none takes effect, no zxid is consumed, no events fire, and the error of the first failing op (in op order) is returned.
- `closeSession(s)`. One transaction:
  - delete every ephemeral owned by `s`;
  - remove `s` from `alive`;
  - discard `s`'s watches.

**Observers.** Results and errors of operations, stat fields, and watch events `(session, type, path)`.

Watch triggering for a change in a successful transaction:
- NodeCreated(p) fires `exist` watches on `p`.
- NodeDataChanged(p) fires `data` and `exist` watches on `p`.
- NodeDeleted(p) fires every watch on `p`.
- NodeChildrenChanged(q) fires `child` watches on `q`, when a child of `q` is created or deleted.

A fired watch is removed. Within one transaction, at most one event per `(session, type, path)` is delivered, even if the session had several matching watches.

**Invariants.**
- I1. Every non-root node's parent exists.
- I2. Ephemeral nodes have no children.
- I3. Every ephemeral node's owner is in `alive`.
- I4. `version` equals the number of successful `setData` calls on the node since its creation. `cversion` equals the number of child creates and deletes under it.
- I5. Under a given parent znode (identified by path and `czxid`), sequential names are never reused, even after the child is deleted. A parent that is deleted and recreated is a new znode, and its counter restarts at 0.
- I6. `pzxid` equals the zxid of the last child change, or `czxid` if there has been none.
- I7. `zxid` increases by exactly 1 per successful mutating transaction, including `multi` and `closeSession`, and by 0 otherwise. `czxid ≤ mzxid ≤ zxid`.

**Identity semantics.**
- A znode is identified by its path plus `czxid`. A deleted and recreated path is a new znode, with new `czxid`, `version` 0 and `cversion` 0.
- Sessions are identified by id and are never revived.
- A sequential znode's name is assigned by the server and is unique for the parent's lifetime.

**Failure semantics.**
- Session expiry (client partial failure) is `closeSession` and is atomic.
- Connection loss: a mutation whose response is lost may or may not have been applied. If applied, it was applied exactly once. A retried sequential `create` may therefore create a second node: that is allowed and the client cannot distinguish the cases.
- Server-side durability is abstracted: acknowledged transactions are never lost or reordered.
- G1 (per-session order): each session observes the results of its own operations and the events delivered to it in zxid order. An event triggered by transaction `z` is delivered before the response to any later read by the same session.
- G2: multi atomicity, as defined above.
- G3: each registered watch fires at most once, and only for a change by a transaction after its registration.

**Cost bounds.** Parameters: `c` (children of the target), `e` (ephemerals owned by the session), `w` (watches triggered), `L_max` (maximum path length, declared constant).
- C1. `create`, `delete`, `setData`, `getData`, `exists`: `O(1 + w)` expected hash-map operations on full-path keys.
- C2. `getChildren`: `O(c)`.
- C3. `closeSession`: `O(e + w + |watches of s|)`.
- C4. `multi` of `k` ops: the sum of its ops' costs.
- Memory-resident: the whole data tree, the session table and the watch table, as in ZooKeeper. No device reads are bounded here. Each transaction costs one append to the transaction log, which is abstracted.

**Proof obligations.**
1. I1–I7 at every reachable state.
2. G2.
3. G3, including the one-event-per-(session, type, path) rule.
4. The error precedence of each operation as listed.
5. C1–C4.

**Example run.** Sessions 1 and 2.
1. `create(1,/a)` returns `/a` (zxid 1).
2. `getChildren(2,/a,watch)` returns `[]`.
3. `create(1,/a/s,eph,seq)` returns `/a/s0000000000` (zxid 2). Session 2 receives `NodeChildrenChanged(/a)`.
4. Again: `/a/s0000000001` (zxid 3). No event: the watch was consumed.
5. `delete(1,/a/s0000000000,−1)` (zxid 4). `/a.cversion = 3`.
6. `create(1,/a/s,eph,seq)` returns `/a/s0000000003` (zxid 5).
7. `closeSession(1)` (zxid 6) deletes both remaining ephemerals. `/a.cversion = 6`.
8. `multi[create(2,/a/x), setData(2,/a,version 1)]` fails with `BADVERSION`: `/a` has version 0. `/a/x` is not created and zxid stays 6.

**Abstracted.**
- Replication (Zab), leader election, snapshots and the log format, ACLs, quotas.
- Containers, TTL nodes, persistent watches (3.6+), `sync`, client libraries, chroot, and 32-bit overflow of the version and sequence counters.

---

## Item 5: Roaring bitmap (array, bitmap and run containers)

**Source.** D. Lemire et al., "Roaring Bitmaps: Implementation of an Optimized Software Library", Software: Practice and Experience 48(4), 2018. Also: S. Chambi et al., SPE 2016; CRoaring v2–v4; the RoaringFormatSpec.

Generalised by a parameter `h`. Real Roaring has `h = 16` and threshold `T = 4096`.

**Definition.** A set of non-negative integers below `2^(h+κ)`, partitioned by high bits `x >> h` into containers holding the low `h` bits. Three container types:
- array: a sorted list of distinct low parts;
- bitmap: `2^h` bits;
- run: a sorted list of maximal runs `[start, end]`.

**State.**
- A sorted list of `(key, container)`.
- Parameters: `h`, `T = 2^h/16`, word size `w` (bits).
- Byte model:
  - `bytes(array) = 2c`;
  - `bytes(bitmap) = 2^h/8`;
  - `bytes(run) = 2 + 4r`.
  Here `c` is the cardinality and `r` the number of runs.
- Canonical non-run form of a non-empty set `V`: array if `|V| ≤ T`, else bitmap. Note that `2|V| ≤ 2^h/8 ⇔ |V| ≤ T`.

**Operations.**
- `add(x)`, `remove(x)`.
  - If the container is missing, `add` creates an array.
  - Array and bitmap containers are re-normalised to canonical non-run form after the change.
  - A run container stays a run container, with its runs recomputed maximal.
  - A container that becomes empty is removed.
- `run_optimize()`. Each container becomes run if `bytes(run form) < bytes(canonical form)`, else canonical. Ties go to canonical.
- `and`, `or`, `andnot`, `xor` of two bitmaps. This challenge fixes the result to be in canonical non-run form for every container.
- Observers: `contains(x)`, `cardinality()`, `rank(x)` (the number of elements `≤ x`), `select(i)` (the `i`-th smallest element, 0-based), `to_list()`, `serialized_bytes() = Σ bytes`.

**Observers.** As listed in Operations.

**Invariants.**
- I1. Keys are strictly increasing.
- I2. There are no empty containers.
- I3. Array: `1 ≤ c ≤ T`, sorted and distinct.
- I4. Bitmap: `c > T`.
- I5. Run: its runs are exactly the maximal runs of its contents (sorted, disjoint, non-adjacent).
- G1 (semantics). Every operation's result denotes the mathematically correct set. Every observer agrees with that set.
- G2. Immediately after `run_optimize`, every container has minimum `bytes` among its array or bitmap form (whichever is canonical) and its run form.

**Identity semantics.**
- Pure value semantics: two bitmaps are equal iff they denote the same set.
- Container type is representation. It is observable only through `serialized_bytes` and the costs.

**Failure semantics.** None (in memory).

**Cost bounds.** Parameters: `K` (number of containers), `c`, `r`, `h`, `w`. `T` is derived from `h`.
- C1. `contains`:
  - at most `lg(K+1)` key comparisons;
  - then at most `lg(c+1)` comparisons (array), or 1 word probe (bitmap), or at most `lg(r+1)` comparisons (run).
- C2. `add` and `remove`: as C1 plus
  - `O(T)` element moves (array);
  - `O(1)` (bitmap);
  - `O(r)` (run);
  - plus `O(2^h/w + T)` when converting between array and bitmap;
  - plus `O(K)` container-list moves when a container is created or removed.
- C3. Binary operations: `O(K_1 + K_2)` key comparisons, plus per matched key:
  - `O(c_1 + c_2)` (array with array);
  - `O(2^h/w)` (any pair involving a bitmap);
  - `O(r_1 + r_2 + c_1 + c_2)` (run with run or array);
  - plus `O(2^h/w + T)` for normalising the result.
- C4. `cardinality`: `O(K)`, with per-container cardinalities cached.
- C5. `rank(x)`: `O(K)` plus a container rank in `O(lg c)`, `O(2^h/w)` or `O(r)`.
- C6. `select(i)`: `O(K)` plus a container select in `O(1)`, `O(2^h/w)` or `O(r)`.
- C7. `run_optimize`: `O(Σ (c or 2^h/w or r))`.
- All state is memory-resident. No device bounds.

**Proof obligations.**
1. I1–I5 after every operation.
2. G1 for every operation and observer.
3. G2.
4. C1–C7.

**Example run.**
- Setup: `h = 16`, `T = 4096`. `S = {0..9} ∪ {65541}`.
- Containers: key 0 is an array of 10 elements (20 bytes); key 1 is the array `[5]` (2 bytes).
- `run_optimize`: key 0 becomes run `[(0,9)]` (6 < 20 bytes). Key 1 stays an array (6 ≥ 2).
- `contains(65541) = true`, `rank(65541) = 11`, `select(10) = 65541`.

**Abstracted.**
- The exact serialized format (cookies, offsets, headers) and SIMD algorithms.
- CRoaring's rule for run-container outputs of binary operations (replaced here by the canonical-result rule above).
- Lazy operations, copy-on-write, 64-bit Roaring, frozen views.

---

## Item 6: page-mapped flash translation layer with greedy GC and out-of-band recovery

**Source.** Page-level FTL on NAND as the baseline in:
- A. Gupta, Y. Kim, B. Urgaonkar, "DFTL", ASPLOS 2009;
- N. Agrawal et al., "Design Tradeoffs for SSD Performance", USENIX ATC 2008 (greedy cleaning, out-of-band (OOB) page metadata with sequence numbers).

NAND constraints: erase before program, sequential programming within a block, erase at block granularity. TRIM made durable by tombstone pages.

**Definition.** Logical pages `0..L−1` map to physical pages. Writes go out of place to the next free page of the active block. Each programmed page stores OOB metadata `(lpn, seq, kind ∈ {D,T}, value)`, where `T` is a trim tombstone. The RAM mapping table is rebuilt after a crash by scanning OOB areas: for each lpn, the highest `seq` wins.

**State.**
- Parameters: `E` (erase blocks), `P` (pages per block), `L` (logical pages), with the precondition `L ≤ (E−1)(P−1)`. Let `V = ⌊L/(E−1)⌋`.
- Device: `dev[e][p] ∈ {erased} ∪ {(lpn, seq, kind, value)}`.
- RAM: `map: lpn ⇀ (e,p)`, `active` (block or none), `wp` (next page), `seq` counter.
- A page is valid iff `map` points to it.

**Operations.**
- `write(l, v)` and `trim(l)` share the same path, with kind `D` (value `v`) or `T`. Allocation:
  - If `active` is none or full:
    - if at least 2 fully erased blocks (other than `active`) exist, the lowest-numbered one becomes `active`;
    - otherwise exactly 1 exists (I2). GC: that block becomes `active`, the victim is the full block with the fewest valid pages (ties go to the lowest index), every valid page of the victim is copied into `active` with a fresh `seq` and its map entry is updated, then the victim is erased.
  - Then program `(l, seq++, kind, v)` at `(active, wp++)`, update `map[l]`, and acknowledge.
- `read(l)`: `⊥` if `l ∉ map` or the mapped page is a tombstone; else the page's value.
- `recover()` after a crash:
  1. Scan every page's OOB. `map[l]` := the page with the highest seq for `l`.
  2. `active` := the unique block that is partially programmed (a programmed prefix followed by an erased suffix), if any. `wp` := its first erased page.
  3. `seq := max+1`.
  4. If no fully erased block exists, resume GC: the victim is the full non-active block with the fewest valid pages. Copy its valid pages into `active`, then erase it.

**Observers.** `read(l)`. The device contents and mapping are internal.

**Invariants.**
- I1. Each lpn has at most one valid page. The number of valid pages is at most `L`.
- I2. Between operations (and after `recover()`), at least one fully erased block other than `active` exists.
- I3. At most one block is partially programmed. Every block's programmed pages form a prefix. Programs occur only on erased pages, in page order.
- I4. Only blocks without valid pages are erased.

**Identity semantics.**
- A logical page is identified by its lpn. Its physical location changes on every write and on every GC copy, and is not observable.
- `seq` orders versions globally. A GC copy is a new version with the same content.

**Failure semantics.**
- Crash model: a crash may occur before any program, erase or RAM-only step, including during the GC resume in `recover()`, any number of times.
  - Page programs and block erases are atomic with respect to crashes.
  - RAM is lost.
- G1. Between operations, `read(l)` equals the last acknowledged write or trim of `l`. Initially `⊥`.
- G2. After `recover()`, `read(l) ∈ {last acknowledged value or ⊥ for a trim} ∪ {the in-flight operation's value for l}`. In particular, a trimmed lpn never resurrects an older value, and a value overwritten before the crash never reappears.
- G3. An interrupted `recover()` followed by a completed one yields the same `read` results as the interrupted one would have.
- G4. I2 is restored by `recover()`.

**Cost bounds.** Parameters: `E`, `P`, `L`, `V`.
- C1. `write` and `trim`: at most `1 + V` page programs, at most `V` page reads (GC copies), at most 1 erase. The GC victim has at most `V` valid pages.
- C2. `read`: exactly 1 page read, using the RAM-resident map (`L` entries).
- C3. `recover()`: exactly `E·P` OOB reads, plus at most `V` copies and 1 erase for the GC resume.
- Memory-resident: `map` (`L` entries), `active`, `wp`, `seq`. During recovery, also the per-lpn best-seq table (`L` entries).

**Proof obligations.**
1. I1–I4 at every reachable state.
2. G1.
3. G2.
4. G3.
5. G4.
6. C1–C3, including the existence of room for every GC copy, both in normal operation and when resumed in recovery.

**Example run.**
- Setup: `E = 3`, `P = 2`, `L = 2`.
- `write(0,a)` goes to block 0, page 0. `write(1,b)` goes to block 0, page 1.
- `write(0,c)`: block 0 is full and blocks 1 and 2 are free, so block 1 becomes active. Page (1,0) gets `c`.
- `trim(1)`: tombstone at (1,1).
- `write(0,d)`: block 1 is full and only block 2 is free, so GC runs. Block 2 becomes active. The victim is block 0 (0 valid pages), which is erased. `d` goes to (2,0).
- Crash. Recovery: `read(0) = d`, `read(1) = ⊥` (the tombstone has seq 4 > 2). Active block 2 with `wp = 1`. Free: block 0.

**Abstracted.**
- Wear levelling, bad blocks, ECC, read disturb, multi-plane and parallelism, and demand-cached mapping (DFTL's CMT).
- Torn programs and interrupted erases. Here programs and erases are atomic.
- Dropping tombstones (kept here until the lpn is rewritten), and the capacitor-backed flush of real SSDs.

---

## Item 7: extendible hashing

**Source.** R. Fagin, J. Nievergelt, N. Pippenger, H. R. Strong, "Extendible Hashing: A Fast Access Method for Dynamic Files", ACM TODS 4(3), 1979.

**Definition.** A directory of `2^d` pointers (global depth `d`) indexed by the low `d` bits of a `W`-bit hash `h(k)`. Buckets hold at most `b` keys. Each has a local depth `l ≤ d` and a pattern of `l` bits. A full bucket splits on bit `l`, doubling the directory if `l = d`. Deletes merge buddy buckets and halve the directory when possible.

**State.**
- Parameters: `W`, `b`, a hash `h`. Precondition: at most `b` keys in the key universe share a full hash value.
- `d`; `dir[0..2^d−1]` (bucket ids); buckets `id → (l, pattern, keys)`.

**Operations.**
- `lookup(k)`: read bucket `dir[h(k) mod 2^d]`.
- `insert(k)`:
  - If `k` is already present, nothing changes.
  - If its bucket has room, add `k`.
  - Otherwise, if `l = d`, double the directory (`dir := dir ++ dir`, `d += 1`). Then split the bucket into `(l+1, pattern)` and `(l+1, pattern | 2^l)`, redistribute by bit `l`, and repoint the directory entries with bit `l` set. Retry. This may cascade.
- `delete(k)`:
  1. Remove `k`.
  2. While the bucket's buddy (same `l`, pattern differing in bit `l−1`) exists and the combined size is `≤ b`, merge them into `(l−1, pattern mod 2^(l−1))`.
  3. While `d > 0` and every local depth is `< d`, halve the directory.

**Observers.** `lookup`, the set of all keys, `d`, and the bucket structure (for cost purposes).

**Invariants.**
- I1. A bucket with depth `l` and pattern `π` is referenced by exactly `2^(d−l)` directory entries: exactly those `i` with `i mod 2^l = π`.
- I2. Every key in a bucket has `h(k) mod 2^l = π`.
- I3. Every bucket has at most `b` keys.
- I4. `d = max local depth` (`0` if there is one bucket).
- I5. No two buddies with equal local depth have combined size `≤ b`.
- G1. `lookup(k)` is true iff `k` is in the set, after any operation sequence.

**Identity semantics.**
- Keys are identified by value.
- Bucket ids are representation. A merge keeps one id. A split creates one new id.
- The set is the only observable value.

**Failure semantics.** None (crash consistency is not required). Buckets are device pages; the directory is in memory.

**Cost bounds.** Parameters: `W`, `b`, `d`, `l_0` (local depth of the bucket first reached), `s` (number of splits), `μ` (number of merges).
- C1. `lookup`: exactly 1 bucket read.
- C2. `insert`: exactly 1 bucket read, at most `2s + 1` bucket writes, and `s ≤ W − l_0`. In-memory directory work: `O(2^d)` per doubling.
- C3. `delete`: at most `2 + μ` bucket reads, at most `1 + μ` bucket writes, and `μ ≤ l_0`. Directory work: `O(2^d)` per halving.
- Memory-resident: the directory, `2^d ≤ 2^W` entries. Buckets are not memory-resident: one bucket is one device page.

**Proof obligations.**
1. I1–I5 after every operation.
2. G1.
3. C1, C2 (including `s ≤ W − l_0`), and C3.

**Example run.**
- Setup: `W = 3`, `b = 2`, `h(k) = 5k mod 8`, so `h(0)=0`, `h(2)=2`, `h(4)=4`.
- Insert 0 and 2, then insert 4. The first split (`d` becomes 1) sends all three keys to pattern 0. The second split (`d` becomes 2) gives buckets `(2,00):{0,4}`, `(1,1):{}`, `(2,10):{2}`. `s = 2`.
- `delete(2)`:
  - merges `(2,10)` with `(2,00)`, giving `(1,0):{0,4}`;
  - merges that with `(1,1)`, giving `(0,0):{0,4}`;
  - halves the directory to `d = 0`. `μ = 2`.

**Abstracted.**
- Overflow chains for more than `b` equal hashes (excluded by the precondition), concurrency, recovery, and directory paging.
- Linear hashing variants.

---

## Item 8: wavelet tree

**Source.** R. Grossi, A. Gupta, J. S. Vitter, "High-order entropy-compressed text indexes", SODA 2003. G. Navarro, "Wavelet trees for all", JDA 25, 2014. Binary rank and select in O(1) with o(n) extra bits: G. Jacobson, FOCS 1989; D. Clark, PhD thesis 1996.

**Definition.** A static sequence `S[0..n−1]` over the alphabet `[0,σ)`. Each node covers a symbol range `[lo,hi)` with `mid = ⌊(lo+hi)/2⌋` and stores a bitvector marking which positions of its subsequence have symbol `≥ mid`. Its left and right children cover `[lo,mid)` and `[mid,hi)`. A node with `hi − lo = 1` is a leaf.

**State.** The tree of bitvectors with binary `rank` and `select` support. Parameters: `n`, `σ`.

**Operations.** All static (queries only), plus `build(S)`.
- `access(i) = S[i]`.
- `rank_c(i) = #{j < i : S[j] = c}`.
- `select_c(j)`: the position of the `j`-th occurrence of `c` (1-based), or `⊥`.
- `range_count(i, j, x, y) = #{p ∈ [i,j) : x ≤ S[p] ≤ y}`.

**Observers.** The four queries.

**Invariants.**
- I1. Tree depth is at most `lg σ`.
- I2. Each node's bitvector length equals the number of positions with symbols in its range.
- G1. All four queries return their mathematical definition, for every `S`, `i`, `j`, `c`, `x`, `y` in range.

**Identity semantics.** Positions `0..n−1` identify elements. The structure is a value determined by `S`.

**Failure semantics.** None.

**Cost bounds.** Parameters: `n`, `σ`.
- C1. `access` and `rank_c`: at most `lg σ` binary rank operations, each `O(1)`.
- C2. `select_c`: at most `lg σ` binary select operations, each `O(1)`.
- C3. `range_count`: at most `4·lg σ` binary rank operations.
- C4. Space: `n·lg σ + o(n·lg σ)` bits. Build: `O(n·lg σ)`.
- All memory-resident.

**Proof obligations.**
1. G1 for all queries.
2. I1 and I2.
3. C1–C4.

**Example run.**
- `S = [2,0,3,1,2]`, `σ = 4`.
- Root bits: `[1,0,1,0,1]`. Left child (symbols 0–1) has subsequence `[0,1]` and bits `[0,1]`. Right child (symbols 2–3) has subsequence `[2,3,2]` and bits `[0,1,0]`.
- `access(2) = 3`.
- `rank_2(5) = 2`.
- `select_2(2) = 4`.
- `range_count(1,4,1,2) = 1`.

**Abstracted.**
- Compressed bitvectors (RRR), Huffman-shaped trees, and wavelet matrices.
- Dynamic updates.

---

## Item 9: fully persistent array by path copying, with version release

**Source.** J. R. Driscoll, N. Sarnak, D. D. Sleator, R. E. Tarjan, "Making Data Structures Persistent", JCSS 38, 1989 (path copying). C. Okasaki, *Purely Functional Data Structures*, 1998.

**Definition.** An array of size `n` represented as a balanced binary tree over `[0,n)`, split at `mid = ⌊(lo+hi)/2⌋`, with values at the leaves. `set` copies the root-to-leaf path and shares every other node. Every version remains readable and updatable (full persistence) until it is released.

**State.**
- A node store: leaves `(value)` and internal nodes `(left, right)`.
- A version table `vid → root`.
- The set of live versions.

**Operations.**
- `new(n)` creates `v0` with all values 0.
- `get(v, i)`.
- `set(v, i, x)` returns a fresh `vid` whose array equals `v`'s except at `i`. It always path-copies, even if `x` equals the old value.
- `release(v)`: `v` is no longer live, and every node unreachable from all live versions is reclaimed.

**Observers.** `get`, the set of live versions, and `space()` (the number of stored nodes).

**Invariants.**
- G1 (immutability). For every live `v` and every `i`, `get(v,i)` equals the value defined by `v`'s creation history, whatever operations happen later.
- G2. Every live version's tree has exactly `n` leaves.
- G3 (sharing). After `v' = set(v,i,x)`, the nodes reachable from `v'` but not from `v` are exactly the `depth(i) + 1` new path nodes.
- G4 (reclamation). After any `release`, `space()` equals the size of the union of the node sets reachable from the live versions.

**Identity semantics.**
- Versions are identified by `vid`, and every `set` creates a new one.
- Nodes have identity. Sharing is part of the specification (G3, G4), not just an optimisation.

**Failure semantics.** None.

**Cost bounds.** Parameters: `n`, `f` (number of nodes freed).
- C1. `get`: at most `lg n + 1` node visits.
- C2. `set`: exactly `depth(i) + 1 ≤ lg n + 1` node allocations, and `O(lg n)` time.
- C3. `release`: `O(1 + f)` with reference counts.
- C4. Space after `m` sets with no releases: `(2n − 1) + Σ (depth(i_j) + 1) ≤ 2n − 1 + m·(lg n + 1)`.
- All memory-resident.

**Proof obligations.**
1. G1.
2. G2.
3. G3.
4. G4.
5. C1–C4.

**Example run.**
- `n = 4`. `v0` has 7 nodes.
- `v1 = set(v0,2,5)` creates 3 nodes. `v2 = set(v0,0,7)` creates 3 nodes.
- `get(v1,2) = 5`, `get(v0,2) = 0`, `get(v2,0) = 7`. Space is 13.
- `release(v0)` frees only `v0`'s root, because `v1` shares `v0`'s left half and `v2` shares its right half. Space becomes 12.

**Abstracted.**
- Fat-node persistence, confluent persistence (no meld of versions), and amortised GC.
- Concurrency.

---

## Item 10: segment tree with lazy propagation

**Source.** The classic segment tree (J. L. Bentley, 1977), with lazy propagation as in the standard competitive-programming and textbook treatments (e.g. M. de Berg et al., *Computational Geometry*, ch. 10, for the static tree).

**Definition.** An array `a[0..n−1]` of integers, initially 0. A binary tree over `[0,n)` split at `mid = ⌊(lo+hi)/2⌋`. Each node stores the sum and the minimum of its range and a pending addend (`lazy`). A node fully covered by an update absorbs it in `O(1)`. Pending addends are pushed to the children before descending.

**State.**
- Node arrays `sum`, `min`, `lazy`, indexed by heap position.
- Parameter: `n`.

**Operations.**
- `add(i, j, x)` adds `x` to `a[p]` for `p ∈ [i,j)`, with `0 ≤ i < j ≤ n`.
- `range_sum(i, j)`.
- `range_min(i, j)`.

**Observers.** `range_sum`, `range_min`.

**Invariants.**
- I1. For each node, `sum` and `min` equal the true sum and min of its range, minus the effect of pending addends at its strict ancestors.
- G1. Every query returns the true sum or min of the current `a`.

**Identity semantics.** Positions identify elements. Value semantics otherwise.

**Failure semantics.** None.

**Cost bounds.** Parameter: `n`.
- C1. Each operation visits at most `4·lg n + 1` nodes. A visit is one call on a node, including calls that return immediately on a disjoint range.
- C2. Space: at most `2^(lg n + 1) − 1` nodes.
- All memory-resident.

**Proof obligations.**
1. G1.
2. I1.
3. C1 and C2.

**Example run.**
- `n = 5`. `add(1,4,+2)` gives `[0,2,2,2,0]`. `add(0,2,−1)` gives `[−1,1,2,2,0]`.
- `range_sum(0,5) = 4`, `range_min(1,5) = 0`, `range_sum(2,3) = 2`.

**Abstracted.**
- Other monoids or assignment updates, persistent and dynamic variants.

---

## Item 11 (composition): transactional outbox, message broker and idempotent consumer

**Source.** The Transactional Outbox and Idempotent Consumer patterns (C. Richardson, *Microservices Patterns*, Manning 2018, ch. 3 and 4). Debezium documentation, "Outbox Event Router". Broker semantics follow a single Kafka-style partition with committed consumer offsets.

**Definition.** Two independently owned components communicate only through a broker.
- Component A (the order service): its database holds a business table and an `outbox` table. A business change and its outbox row `(id, payload, sent=false)` commit in one local transaction. A relay process inside A publishes unsent rows to the broker in id order and then marks them sent.
- Component C (the projection service): its database holds a `projection` and a `processed_ids` table. It consumes broker messages in log order. For each message it applies the message's effect and records its id in one local transaction, skipping ids already processed. Afterwards it commits its consumer offset at the broker.

**State.**
- A: `committed` (business changes `1..committed`); `outbox` (rows `1..committed`, with a `sent` flag); relay memory (`batch`, `idx`).
- Broker: `log` (a durable, append-only sequence of ids); `offset` (C's committed consumer offset).
- C: `processed ⊆ ids`; `projection` (the sequence of applied ids); consumer memory `pos`.
- Parameters: `M` (number of business changes), `K` (relay batch size).
- Assumption: outbox ids are assigned at commit time, in commit order (a single writer).

**Operations.**
- A.commit: one local transaction inserts business change `i` and outbox row `i`.
- relay.fetch: when the relay is idle, `batch :=` the lowest `≤ K` unsent row ids.
- relay.publish: append `batch[idx]` to the log, then `idx += 1`.
- relay.mark: once the whole batch is published, one transaction sets those rows to `sent`.
- C.process: take message `log[pos]`, where `pos` defaults to `offset`. In one local transaction: if its id is not in `processed`, append it to `projection` and add it to `processed`. Then `pos += 1`.
- C.ack: `offset := pos`.
- relay.crash: relay memory is lost.
- C.crash: `pos` is lost and restarts from `offset`.

**Observers.** `projection`, `outbox`, `log`.

**Invariants.**
- I1. `set(projection) = processed`.
- I2. Every id in `log` is `≤ committed`.

**Identity semantics.** A message is identified by its outbox id. The same id published twice is the same message. Duplicates are recognised by id only.

**Failure semantics.** Crashes of the relay or of C may occur between any two steps, any number of times. Local transactions are atomic and durable. The broker is durable and never loses or reorders appended messages.
- G1 (atomic publication intent): outbox row `i` exists iff business change `i` committed.
- G2 (eventual exactly-once effect): from every reachable state, if crashes stop and steps keep being scheduled, a state is reached in which `projection = [1..committed]`. With `committed = M`, it equals `[1..M]`.
- G3 (order and safety at all times): `projection` is always `[1..j]` for some `j`: ids in increasing order, no gap and no duplicate.
- G4: `projection ⊆ [1..committed]`.

**Ownership (rule c).** A and C must be separately registered, as frozen extensions installed by different owners. A's state (business table, outbox, relay) may be read and written only by A's operations, and C's state only by C's. The broker is shared infrastructure: it may be a third separately registered component or an environment assumption, but it may not be folded into A's or C's private state. A single construction that merely satisfies the properties above is not enough.

**Cost bounds.** Parameters: `K`, `ρ` (number of relay crashes), `M`.
- C1. Duplicates in `log` (`|log| − |set(log)|`) are at most `K·ρ`.
- C2. Per batch of `k ≤ K` rows: 1 relay query, `k` publishes and 1 local mark transaction.
- C3. Per delivery: 1 local transaction at C. Per ack: 1 offset commit. Without crashes there are exactly `M` deliveries.
- No device-read bounds are stated. The `processed_ids` lookup is an indexed `O(1)`-expected lookup in C's database.

**Proof obligations.**
1. G1.
2. G2.
3. G3.
4. G4.
5. I1 and I2.
6. C1–C3.
7. The ownership separation of rule (c).

**Example run.**
- Setup: `M = 2`, `K = 2`.
- A commits 1 and 2. The relay fetches `[1,2]` and publishes 1 and 2, then crashes before marking.
- The relay fetches `[1,2]` again, publishes 1 and 2 and marks them. `log = [1,2,1,2]`.
- C processes 4 deliveries. It applies 1 and 2 and skips the duplicates. `projection = [1,2]`. Duplicates = 2 ≤ `K·1`.

**Abstracted.**
- Payload contents and effects (an id stands for its effect).
- Multiple relay instances, multiple partitions, broker retention, change-data-capture log tailing in place of polling, and outbox cleanup.

---

## Item 12 (composition): orchestrated saga over two separately owned services

**Source.** H. Garcia-Molina, K. Salem, "Sagas", SIGMOD 1987. C. Richardson, *Microservices Patterns* (2018), ch. 4 (orchestration, compensations, the pivot step, idempotent handlers). The "compensation before forward action" anomaly is handled with a cancellation marker, as described there and in many saga frameworks.

**Definition.** Several sagas, each a two-step process:
- `T1 = reserve(s)` at Inventory, with compensation `C1 = release(s)`;
- `T2 = charge(s)` at Payment, the pivot, which is never compensated.

An orchestrator with a durable per-saga log drives each saga. The network may lose, duplicate and reorder messages. Every handler is idempotent per saga id.

**State.**
- Inventory: `stock`; `res` (saga ids holding one unit); `invdone: saga → result`; `marker` (sagas cancelled by `release`).
- Payment: `bal`; `charges` (saga ids charged one unit); `paydone: saga → result`.
- Orchestrator log, per saga: `R` (reserving), `C` (charging), `X` (compensating), `OK`, `COMP`.
- Network: a multiset of messages.
- Parameters: the number of sagas, the initial `stock` and `bal`. The model uses 2 sagas with `stock = bal = 1`, so at most one saga can complete.

**Operations.**
- Inventory handler `reserve(s)`. One local transaction:
  - if `s ∈ invdone`, reply the recorded result;
  - else if `s ∈ marker`, record and reply `aborted` (no effect);
  - else if `stock ≥ 1`, `stock −= 1`, add `s` to `res`, record `ok`;
  - else record `fail`.
- Inventory handler `release(s)`: if `s ∈ res`, `stock += 1` and remove `s` from `res`. Add `s` to `marker`. Reply.
- Payment handler `charge(s)`. Idempotent via `paydone`: if `bal ≥ 1`, `bal −= 1`, add `s` to `charges`, `ok`; else `fail`.
- Orchestrator. Every transition is one durable log write, followed by its send:
  - `R` + reserve `ok` → `C` (send `charge`);
  - `R` + `fail` or `aborted` → `COMP`;
  - `C` + charge `ok` → `OK`;
  - `C` + `fail` → `X` (send `release`);
  - `X` + release reply → `COMP`;
  - in `R`, a timeout may move to `X` (send `release`);
  - in `R`, `C` or `X`, the current request is re-sent while no message about the saga is in flight;
  - stale replies are ignored.
- Network faults: deliver any message, duplicate a message, drop a message.

**Observers.** The orchestrator states and the participants' tables.

**Invariants.**
- G1 (conservation and non-negativity): `stock + |res| = stock_0`, `bal + |charges| = bal_0`, and both are `≥ 0`.
- G5: `s ∈ charges ⇒ s ∈ res`.

**Identity semantics.**
- A saga is identified by its id. Requests carry the id. A duplicate request is the same request and gets the recorded result.
- A compensation is tied to the saga id, not to a particular delivery.

**Failure semantics.**
- Messages may be lost, duplicated or reordered without bound in the specification. The model bounds this to 1 duplication and 1 loss.
- Orchestrator crash: its durable log survives and in-flight sends are lost. This is equivalent to message loss followed by a re-send.
- Participant handlers are atomic local transactions.
- Guarantees:
  - G2: `OK ⇒ s ∈ res ∧ s ∈ charges`, and this stays true.
  - G3: `COMP ⇒ s ∉ res ∧ s ∉ charges`, and this stays true even if delayed `reserve(s)` messages arrive later.
  - G4 (termination): from every reachable state, a state in which every saga is `OK` or `COMP` is reachable (assuming fair delivery and re-sending).
  - G6: after every saga has terminated, delivering any remaining message changes neither `res` nor `charges`.
- Lack of isolation is allowed: another saga may observe a reservation that is later released.

**Ownership (rule c).** Inventory and Payment must be separately registered, as frozen extensions installed by different owners. Each participant's tables are modified only by its own handlers. The orchestrator may belong to a third owner, or to one of the two. It communicates with the participants only by messages. One construction that merely satisfies the stated properties is not enough.

**Cost bounds.** Parameters: `ρ` (number of re-sends and duplicates affecting a saga), `σ_n` (number of sagas).
- C1. Without faults, per saga: at most 2 forward requests, at most 1 compensation request, at most 3 replies, and at most 3 orchestrator log writes.
- C2. Each extra delivery costs one `O(1)`-expected local transaction, idempotent.
- C3. Participant state: `O(σ_n)` entries (`invdone`, `marker`, `paydone`).
- No device-read bounds are stated.

**Proof obligations.**
1. G1.
2. G2.
3. G3.
4. G4.
5. G5.
6. G6.
7. The ownership separation of rule (c).
8. C1–C3.

**Example run.**
- Setup: sagas 1 and 2, `stock = bal = 1`.
- Saga 1: reserve `ok`, charge `ok`, `OK`.
- Saga 2: reserve `fail` (stock 0), `COMP`.
- Variant: saga 1's `reserve` is delayed. The orchestrator times out and moves to `X`, then sends `release(1)`, which is processed first and sets the marker. The delayed `reserve(1)` then returns `aborted` with no effect, and the release reply leads to `COMP`. Final state: `stock = 1`, no charge.

**Abstracted.**
- Payloads and amounts (unit quantities), multi-step sagas beyond the pivot, semantic locks and countermeasures, and timeouts as real time.
- Orchestrator replication.

---

## General acceptance criteria

An accommodation meets an item only if all of the following hold.

1. **Representation.** Every state component listed under State is represented. Distinct states that some listed observer can distinguish stay distinct. Ghost components (marked "ghost" or "logical") may be represented as proof-level state.
2. **Operations and observers.** Every listed operation and observer is provided with exactly the stated results, including error codes and their precedence where listed (item 4) and tie-breaking rules where listed (items 3, 5, 6, 7).
3. **Invariants and guarantees.** Every invariant (I-), guarantee (G-) and numbered proof obligation is established for all parameter values satisfying the stated preconditions, not only within the model's bounds.
4. **Identity.** The identity semantics hold as written. Where node or version sharing is part of the specification (items 1, 6, 9), it must be preserved, not just simulated by copying.
5. **Failure semantics.** The crash and fault models are exactly as written: neither weaker nor stronger adversaries. Guarantees must hold for every crash point that the model admits, including crashes during recovery where stated.
6. **Cost bounds.** Each bound holds with constants independent of every parameter that the bound does not name. Device-read bounds count only reads of state not declared memory-resident. Memory-resident state must fit the stated size bound.
7. **Composition.** For items 11 and 12 the ownership requirement of rule (c) holds as written. The components must be separately registered, and neither may access the other's private state.
8. **Example runs.** Each example run is reproduced exactly by the construction.
9. **Abstractions.** Only the features listed under Abstracted may be omitted. Nothing else may be omitted or weakened.

---

## Self-check

The model file is `challenges-v5-model.py` (one file, one model per item). Run it with `python challenges-v5-model.py`. It first re-runs every example (`examples()`), then runs every model and asserts every guarantee listed below on all runs within the bounds. Final run: every item PASS. Times range from 0.1 s to about 55 s per item, and memory stays well under 2 GB.

### (a) Bounded model: bounds and verdicts per item

The models were also checked for sensitivity by injecting faults. Each of these mutations makes the model fail:
- removing the revoke check in item 1 (G2);
- skipping the bitmap set in item 2 (I1);
- keeping covered parts active in item 3 (I1);
- picking the lowest instead of the highest seq in item 6 (G2);
- dropping deduplication in item 11 (G3);
- dropping the cancellation marker in item 12 (G3).

The mutated copies are not kept.

**Item 1 (JBD2).**
- Bounds:
  - `B = {0,1}`;
  - up to 3 operations, chosen from: commit of every legal transaction (every combination of meta, data and revoke actions per block allowed by the roles), or checkpoint;
  - crash points before any device write or flush (including inside forced checkpoints and inside recovery), with every subset of unflushed writes persisting;
  - two configurations: `J = 8` with up to 2 crashes, and `J = 5` with up to 1 crash (the small journal forces wrap-around and forced checkpoints);
  - operations continue after recovery.
- Checked: I1–I3 (by assertion on construction and scan), G1, G2, G3, G4, G5, C1 (exact write and flush counts of every commit) and the read bound of C2.
- Verdict: PASS.
- Not checked by the model: C2's write count and C3 are by construction, as counted in the protocol. The checksum is modelled as exact.
- Note: an earlier run with `J = 6` did not reach the revoke scenario, so the bounds were raised to `J = 8`. The fault-injection check confirmed that G2 is now exercised.

**Item 2 (md RAID-1).**
- Bounds: `N = 4`, `C = 2`; up to 4 operations from `write(b, fresh)` for every `b`, `clean`, `fail`/`readd`; up to 2 crashes at every step, including during resync, with every subset of in-flight data writes.
- Checked: I1 (every durable state), I2 (by construction), G1 (every block, every state), G2, G3, G4, C1 and C2 (counts).
- Verdict: PASS.

**Item 3 (ClickHouse MergeTree).**
- Bounds: `G = 2`, keys `{0,1,2}`; up to 3 operations from every insert batch of size 1–3 (19 batches) and every merge of a contiguous run of at least 2 active parts; 1 crash at every directory step, followed by `load()` and further operations; every query `lo ≤ hi`.
- Checked: I1–I3, G1, G2, G3, C1 and C2.
- Verdict: PASS.

**Item 4 (ZooKeeper).**
- Bounds: BFS over every sequence of up to 7 operations, deduplicated by state, from an alphabet of 21 operations (94,733 distinct states). The alphabet covers:
  - two sessions;
  - persistent, ephemeral and sequential creates under `/a` and `/a/x`;
  - versioned deletes and sets;
  - three kinds of watch registration;
  - `closeSession`;
  - two multis, one of which can fail.
- Checked: I1–I7, G2 and G3 (each delivered event consumes a registered watch; one event per (session, type, path)), and error precedence through the definitional step function.
- Verdict: PASS, after one repair. I5 was first written as "sequential names are never reused, even after deletion". The model refuted that at depth 6: deleting and recreating `/a` restarts the parent's `cversion`, and ZooKeeper behaves the same way. I5 is now scoped to one parent znode's lifetime, and the model checks the repaired form.
- Not checked by the model:
  - G1 (delivery order relative to later reads) is a property of the client channel. It is not modelled beyond events being emitted with their transaction.
  - Connection-loss nondeterminism is not enumerated: it is "applied or not" of the same transitions.
  - C1–C4 are asymptotic.

**Item 5 (Roaring).**
- Bounds: `h = 6` (so `T = 4`, bitmap 8 bytes). Every state reachable by add, remove and `run_optimize` over the 11-element domain `{0..5, 64..67, 120}`: 8001 states, with run containers reached. Every binary operation on every pair of states reachable over `{0..4, 64, 65}`: 63,504 pairs × 4 operations.
- Checked: I1–I5, G1 (contains over the whole universe, add and remove results, rank and select, binary results), G2, and C1 (comparison counts).
- Verdict: PASS.
- Not checked by the model: C2–C7 are asymptotic.

**Item 6 (FTL).**
- Bounds: `E = 3`, `P = 2`, `L = 2` (so `V = 1`); up to 6 operations from `write(l, fresh)` and `trim(l)` for every `l` (GC first triggers at operation 5); up to 2 crashes before any program, erase or RAM step, including during the GC resumed by recovery; operations continue after recovery.
- Checked: I1–I4, G1, G2, G3, G4, C1 (program, erase and victim counts), the room for every GC copy, and the C3 resume bound.
- Verdict: PASS.

**Item 7 (extendible hashing).**
- Bounds: `W = 3`, `b = 2`, `h(k) = 5k mod 8`, keys `0..9` (at most 2 per hash value); every sequence of up to 5 inserts and deletes (220,871 states).
- Checked: I1–I5, G1, C1, C2 (`s ≤ W − l_0`, writes `≤ 2s+1`) and C3.
- Verdict: PASS.

**Item 8 (wavelet tree).**
- Bounds: `σ ∈ {1..5}`; every sequence with `n ≤ 5`; every argument.
- Checked: I1, G1 for all four queries, and the rank and select counts of C1, C2 and C3.
- Verdict: PASS.
- Not checked by the model: C4 (space) is by construction.

**Item 9 (persistent array).**
- Bounds: `n ∈ {1..5}`, values `{0,1}`; every sequence of up to 4 operations (up to 3 for `n ≥ 4`) of `set` on any live version and `release` of any live version.
- Checked: G1–G4, C1 and C2.
- Verdict: PASS.
- Not checked by the model: C3 and C4 are by construction.

**Item 10 (segment tree).**
- Bounds: `n ∈ {1..6}`; every sequence of up to 3 range additions with `x ∈ {−1, 2}` over every range; every query over every range at every state.
- Checked: G1 and C1. The observed maximum visits are `2n − 1` for `n ≤ 6`, within `4·lg n + 1`.
- Verdict: PASS.
- Not checked by the model: I1 is implied by G1 on all ranges and is not separately asserted. C2 is by construction.

**Item 11 (outbox).**
- Bounds: `M = 3`, `K = 2`; at most 2 crashes (relay or consumer) in total; full BFS (5821 states).
- Checked: G1 (by construction), G3, G4, I1, I2 and C1 at every state. G2 by backward reachability from the goal states over crash-free edges, holding from every reachable state.
- Verdict: PASS.
- Not checked by the model: G2 is stated under fairness. The model checks its finite counterpart (the goal is reachable from everywhere). C2 and C3 are counts by construction.

**Item 12 (saga).**
- Bounds: 2 sagas, `stock = bal = 1`, at most 1 duplication and 1 loss, re-send allowed whenever nothing about the saga is in flight, timeout-abort in `R`; full BFS (14,365 states).
- Checked: G1, G2, G3, G5 at every state; G4 by backward reachability; G6 on every terminal state.
- Verdict: PASS.
- Not checked by the model: G4 under unbounded faults with fairness is an infinite-schedule property. The model checks the bounded finite counterpart. C1–C3 are counts.

### (b) Reference sketch per cost bound

- **Item 1.**
  - C1: the protocol as written issues `d` data writes, the descriptor(s), the revoke block(s), `m` copies and 1 commit, with 2 flushes. Nothing depends on `J` or on journal contents.
  - C2: a linear scan from the tail reads each slot at most once (at most `J`), plus the superblock. The replay table holds at most one entry per distinct block, giving `u` writes, plus the superblock write.
  - C3: a per-block "latest meta in unchecked" table gives `q` writes, plus the superblock.
- **Item 2.**
  - C1: one write per present member, plus a bitmap write per member only on a clear→set transition.
  - C2: iterate over the set bits only (a bitmap scan is in memory). Each chunk is `C` reads plus `C` writes. Independent of `N`.
- **Item 3.**
  - C1: candidates form a contiguous granule range. Only the granule before the range and the granules containing matching rows can be candidates. Rows in range span at most `⌈r_p/G⌉ + 1` granules, plus the one before, giving `⌈r_p/G⌉ + 2`.
  - C2: two binary searches over the resident `first[]` array.
  - C3: streaming merge of sorted parts.
- **Item 4.** Hash map from full path to node, a children set per node, and an ephemeral set per session. The watch tables are hash maps from path to the set of `(session, kind)`. Each mutation touches `O(1)` entries plus the triggered watches. Path length is constant by declaration.
- **Item 5.**
  - C1: binary search over the key array, then binary search or a bit probe.
  - C2: array insertion shifts at most `T` elements. Conversion scans `2^h/w` words.
  - C3: merge the key lists, then the per-type pair algorithms of Lemire et al.
  - C4: cached cardinalities.
  - C5 and C6: prefix sums over containers in `O(K)`, then container-local rank or select. For a bitmap, popcount over `2^h/w` words.
  - C7: a per-container run count.
- **Item 6.**
  - C1: the GC victim is the min-valid among the `E−1` full blocks holding at most `L` valid pages, so it has at most `⌊L/(E−1)⌋ = V` valid pages. Copy those, erase once, program the host page.
  - C2: the RAM map gives the location.
  - C3: one OOB read per page. The resumed victim has at most the original victim's remaining valid pages (at most `V`), and `active` has room because each copy already made used exactly one page.
- **Item 7.**
  - C1: the resident directory gives the bucket id, then 1 page read.
  - C2: each split writes the two halves. A cascade ends after at most `W − l_0` splits by the precondition. One final write if the last insertion lands in a bucket that is not freshly written.
  - C3: each merge reads the buddy and writes the merged bucket. One extra buddy read when the merge test fails.
- **Item 8.** Bitvectors with Jacobson/Clark `O(1)` rank and select in `o(n)` extra bits.
  - access and rank: one binary rank per level, at most `lg σ` levels.
  - select: one binary select per level, bottom-up.
  - range_count: the canonical decomposition has at most 2 partially overlapped nodes per level, each using 2 ranks, giving `4·lg σ`.
- **Item 9.**
  - C1 and C2: tree depth is at most `lg n`.
  - C3: reference counts on nodes. Releasing decrements the root and recursively frees nodes whose count reaches 0, costing `O(1)` per freed node.
  - C4: sums of C2.
- **Item 10.** At most 2 nodes per level are partially covered and recursed into. Each recursion makes 2 child calls, so there are at most 4 calls per level below the root, plus the root call: `4·lg n + 1`. Push is `O(1)`.
- **Item 11.** As written in the protocol.
  - C1: a relay crash repeats at most the current batch's published prefix, which is fewer than `K` messages.
  - C2 and C3: one statement per step.
- **Item 12.** One message per step. Idempotency tables are hash maps keyed by saga id.

### (c) Re-run of the examples

`examples()` in the model file re-executes every example:
- items 1, 3, 4, 6 and 7 through the model's own definitional implementation, in script mode;
- items 2, 5 and 8–12 by independent re-computation from the definitions.

It asserts every stated output, including:
- item 1: the journal slot layout, the valid tids, the final home state and the superblock;
- item 4: the zxids, cversions, names and events;
- item 6: the GC actions and post-crash reads;
- item 7: the bucket structure and the split and merge counts;
- item 9: the node counts and the space before and after release.

One discrepancy was found and repaired before sealing (separately from the I5 repair in (a)): item 4's example originally stated `/a.cversion = 5` after `closeSession`. The correct value is 6, because two child deletes happen in that transaction. All examples pass.

**Self-check result: every self-check passed.**
