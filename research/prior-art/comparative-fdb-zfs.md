# Comparative foundations: FoundationDB's ordered KV map, the ZFS DMU, and four other committed-state abstractions

Status: comparative prior-art study for Quintessence, version 1 (2026-12-10). Access date for every source: 2026-12-10.
Sibling documents: `foundationdb.md` (FDB survey), `mathematical-foundations.md` (theory survey). A separate ZFS survey (`zfs.md`) is being written concurrently by another agent. This file does not depend on it and was written without reading it. Every ZFS claim here was checked against OpenZFS source, OpenZFS manual pages or the 2003 ZFS paper.

Context only: `foundations/candidates/C-4.3.md`. Section 6 relates the findings to it and does not defend it.

## Claim labels

| Tag | Meaning |
|---|---|
| **[SF]** | Sourced fact. Stated in a source in §8, quoted or closely paraphrased. The source key is given, e.g. [SF: OZ-txg] |
| **[Def]** | Definition, stipulated by us. Not true or false |
| **[IA]** | Informal argument. Our reasoning, including hand proofs. Not machine-checked |
| **[Hyp]** | Hypothesis. Intended to be tested or formalised |
| **[Conj]** | Conjecture. A precise statement we believe but have not proved |
| **[Unres]** | Unresolved question |

"UNVERIFIED (confidence)" marks anything we could not confirm against a primary source this session. Code identifiers come from OpenZFS `master` on the access date, and line-level details may drift.

---

# Part I: The six abstractions, profiled on axes (a) to (h)

The axes are: (a) state space; (b) identity; (c) transitions and unit of atomicity; (d) ordering and versioning; (e) observability and isolation; (f) persistence and recovery; (g) integrity; (h) what is built above.

## 1. FoundationDB: ordered transactional key-value map (FDB-KV)

**(a) State space.**
- [SF: D-dev] "FoundationDB's core data model is an ordered key-value store." Keys and values are byte strings, and keys are "members of a total order, the lexicographic order over the underlying bytes".
- [SF: D-lim, via foundationdb.md] Keys are at most 10,000 bytes and values at most 100,000 bytes.
- [Def] Let `B` be the set of bytes, `K := B^{≤10⁴}` and `V := B^{≤10⁵}`. A **KV state** is a finite partial map `m : K ⇀ V`. Write `Σ_KV` for the set of KV states. `K` is ordered lexicographically, with a proper prefix smaller.
- [IA] `(K, <_lex)` is a finite total order with `|K| = Σ_{ℓ≤10⁴} 256^ℓ > 2^{80000}`. It is not dense: nothing lies strictly between `s` and `s·0x00`. Every interval `[p, strinc(p))` is exactly the set of keys with prefix `p`. That is what makes "prefix = range = subtree" work (foundationdb.md §11).

**(b) Identity.**
- [IA] The only identity is the key, which is a structural name chosen by the client.
- [SF: D-capi] The only identity the system itself generates is the versionstamp: "a 10 byte, unique, monotonically (but not sequentially) increasing value for each committed transaction". It is 8 bytes of commit version plus 2 bytes of order within the batch, and it is known only after commit.

**(c) Transitions and atomicity.**
- [SF: P21] "Client writes are buffered locally without contacting the cluster." At commit the client sends "read and write sets (i.e., key ranges)".
- [Def] A transaction `t` consists of:
  - a read version `r_t`;
  - a set `R_t` of read intervals of `K`;
  - a finite mutation word `μ_t` over these generators: `set(k,v)`, `clear(k)`, `clearRange(a,b)`, and atomic ops `atomic_f(k, x)` for fixed `f : V⊥ × V → V⊥` (ADD, AND, OR, XOR, MAX, MIN, BYTE_MAX, BYTE_MIN, COMPARE_AND_CLEAR) together with versionstamped set.
  - The mutation word acts on `Σ_KV` as a monoid action. Its effect is `m ↦ μ_t · m`.
- [IA] Atomic ops are evaluated against the value current at *commit* time, not at read time. That is why they create no read conflicts ([SF: P21] "eliminate read-write conflicts with other atomic operations on the same data item").
- [SF: P21] The unit of atomicity is the transaction. Commits are processed in batches, and each batch shares one commit version (§"Transaction batching").
- [SF: D-lim, via foundationdb.md] Transactions are limited to 10 MB of affected data and 5 seconds.

**(d) Ordering and versioning.**
- [SF: P21] The commit version "is larger than any existing read or commit versions", and it "defines a serial history for transactions and serves as Log Sequence Number (LSN)".
- [SF: P21] "The Sequencer chooses the commit version by advancing it at a rate of one million versions per second."
- [IA] So versions are *time-like and sparse*: not consecutive, and not one per transaction. The 2-byte batch order in a versionstamp refines them to a per-transaction total order.

**(e) Observability and isolation.**
- [SF: P21] A transaction reads at its read version, which is "no less than any committed version when [it] starts". The read set is "checked against the modified key ranges of concurrent committed transactions ... which prevents phantom reads". "FDB achieves strict serializability." Snapshot reads are left out of the read set.
- [SF: D-dev] "By default, FoundationDB supports read-your-writes".
- [Def] The **validation rule**: `t` with read version `r` and commit version `c` commits iff no transaction committed with a version in `(r, c)` wrote a key in `⋃R_t`. Its effect is then `m_c := μ_t · m_{c⁻}`.
- [IA] The rule makes `t` equivalent to executing at `c`. Its reads are unchanged between `r` and `c`, and its writes are blind words applied at `c`.
- [SF: P21] Past versions are readable only inside a 5-second MVCC window. So history is observable only briefly. There is no API for durable time travel.
- [SF: D-dev] On failure, "a client may be unable to determine whether a transaction succeeded" (`commit_unknown_result`).

**(f) Persistence and recovery.**
- [SF: P21] "A transaction is considered committed after all designated LogServers have replied". StorageServers pull the log asynchronously. Recovery has "no checkpoint, and no need to re-apply redo or undo log". StorageServers roll back in-memory versions newer than the recovery version.
- [SF: P21] Physical state: "The current FDB storage engine consists of an unversioned SQLite B-tree and in-memory multi-versioned redo log data. Only mutations leaving the MVCC window ... are written to SQLite."
- [IA] Persistence is therefore *log-based*: the durable truth is the committed log prefix plus an unversioned materialisation of an older prefix.
- A versioned B-tree engine called "Redwood" exists in later FDB releases. UNVERIFIED (medium): only unofficial mirrors were reachable, and nothing below depends on it.

**(g) Integrity.**
- [SF: P21] The paper reports integrity *operationally*: "we constantly perform data consistency checks by comparing replicas of data records". It also relies on deterministic simulation with fault injection.
- [IA] No source we read describes an authenticated (hash-chained or Merkle) commitment to the state. Integrity means replica agreement plus a tested implementation, not a verifiable digest. UNVERIFIED whether FDB's storage engines checksum pages; we did not find this in the sources read.

**(h) Built above.**
- [SF: P21, P19, via foundationdb.md] Stateless layers: Record Layer, Document Layer, the directory and tuple layers, and others.
- [IA] Layer invariants (index = f(data)) are kept by putting the source update and the derived update in the same transaction.

## 2. ZFS Data Management Unit (DMU): transactional objects

**(a) State space.**
- [SF: ZFS03 §3.3] "The DMU consumes blocks from the SPA and exports objects (flat files). Objects live within the context of a particular dataset. A dataset provides a private namespace for the objects contained by the dataset. Objects are identified by 64-bit numbers, contain up to 2⁶⁴ bytes of data, and can be created, destroyed, read, and written."
- [SF: OZ-dmu] `dmu_read(os, object, offset, size, buf, …)`, `dmu_write(os, object, offset, size, buf, tx, …)` and `dmu_free_range(os, object, offset, size, tx)`, all with `uint64_t` offset and size. `dmu_object_alloc(os, type, blocksize, bonus_type, bonus_len, tx)` returns a `uint64_t`. "Object 0 is the meta-dnode."
- [SF: OZ-dmu] Each object has a bonus buffer, which "is accessed more or less like a regular buffer". [SF: OZ-dnode] A dnode records its type, indirect block shift, number of levels, data block size, max block id and a `dn_blkptr` array, which shares a union with `dn_bonus`.
- [SF: OZ-spa] "A block is a hole when it has either 1) never been written to, or 2) is zero-filled. In both cases, ZFS can return all zeroes for all reads". Birth times "are all also stored for holes".
- [Def] Model a **DMU state** as follows:
  - `Σ_DMU := Fin(DS ⇀ ObjSet)`, where `DS` is a set of dataset ids;
  - `ObjSet := Fin(ℕ_{<2^64} ⇀ Obj)`;
  - `Obj := (type, blksz, bonus ∈ B^{≤L_b}, c : ℕ_{<2^64} → B, holes ⊆ blocks)`;
  - `c` is zero outside a finite set of non-hole blocks.

  The `holes` component is representational. It is observable only through `dmu_offset_next` ([SF: OZ-dmu] "Find the next hole or data block"), and zero-filled data may be represented as a hole.
- [IA] Contents are byte-addressable, sparse and bounded only by `2^64`. Partial overwrite (`write` at any offset and length) is primitive.

**(b) Identity.**
- [SF: OZ-dmu] Object numbers are allocated by the DMU (`dmu_object_alloc`) within an objset. [SF: OZ-dmu] "Find the next allocated or free object" (`dmu_object_next`) shows that object numbers are ordered and enumerable.
- [IA] Identity is *nominal and system-allocated*, like database oids, and scoped per dataset. Contents are addressed positionally by (object, offset).

**(c) Transitions and atomicity.**
- [SF: OZ-dmu] "You must create a transaction, then hold the objects which you will (or might) modify as part of this transaction." "You can abort the transaction before it has been assigned." `dmu_tx_assign` assigns it to a txg.
- [SF: OZ-dmu] `DMU_MAX_ACCESS` is 64 MB: "the maximum number of bytes that can be accessed as part of one operation, including metadata".
- [SF: ZFS03 fn. 10] A transaction is "a group of changes with the guarantee that either of all of the changes will complete (be visible ondisk) or none of the changes will complete, even in the face of hardware failure or system crash" (sic, as extracted).
- [SF: OZ-txg] "ZFS asserts consistency at the granularity of these transaction groups." "New transactions -- updates to in-memory structures -- are assigned to the currently open txg."
- [IA] There are two atomicity units:
  - The **DMU tx** is the unit the *consumer* reasons with.
  - The **TXG** is the unit of *crash* atomicity.

  A tx is crash-atomic because it lies wholly inside one TXG. Many txs share a TXG.
- [Def] A DMU tx is a mutation word over `write(o, off, bytes)`, `free_range(o, off, len)`, `alloc(o, type, …)`, `free_obj(o)` and `set_bonus(o, bytes)`, preceded by a declared footprint (the holds).

**(d) Ordering and versioning.**
- [SF: OZ-txg] "Each successive transaction group (txg) is assigned a 64-bit consecutive identifier." "There may be up to three active txgs", in the open, quiescing and syncing states.
- [SF: OZ-spa] Every block pointer records a *logical birth* ("transaction group in which the block was logically born") and a *physical birth*.
- [IA] TXG numbers are consecutive, coarse (many transactions each), and assigned *before* durability. Contrast FDB, where versions are sparse, time-like and per commit batch.
- [IA] Birth times are per-block summaries. Under copy-on-write, a write to a block rewrites every ancestor in the same TXG. So, absent mechanisms that rewrite blocks without changing data, a parent's logical birth is at least each child's.
- [Hyp] Hence "the subtree under `bp` changed after txg `s`" iff `birth(bp) > s`. This is the pruning test that cheap snapshot deletion and incremental send rely on.
  - [SF: OZ-dsl] `dsl_dataset_block_kill` tests `BP_GET_BIRTH(bp) > ds_prev_snap_txg`. If true the block is freed, otherwise it goes on the dead list.
  - [SF: OZ-send] `zfs send -i` generates "an incremental stream from the first snapshot ... to the second snapshot".
  - The claim that send prunes by birth is UNVERIFIED (high); we did not read `dmu_send.c`.

**(e) Observability and isolation.**
- [SF: OZ-dmu] Callbacks registered on a tx are "called after the transaction has been safely written to stable storage". So `dmu_tx_commit` returning does *not* mean the tx is durable.
- [SF: OZ-rlock] Concurrency control is done above the DMU. For example, the ZPL implements "file range locking", with ranges "locked for exclusive (writer) or shared (reader) use".
- [Hyp] (UNVERIFIED, high) The DMU gives no isolation between concurrent txs. Holds are footprint declarations for space and throttling accounting, not locks. In-memory readers see dirty (unsynced) data.
- [IA] If that holds, DMU "transactions" are *crash-atomic but not isolated*. Isolation is the consumer's job.
- [SF: OZ-concepts] Historical states are observable durably through snapshots, which are read-only, "can be created extremely quickly, and initially consume no additional space", and through writable clones of snapshots.

**(f) Persistence and recovery.**
- [SF: ZFS03 §3.3] The DMU "keeps the on-disk data consistent at all times by treating all blocks as copy-on-write". Rewriting the uberblock switches "atomically from the old tree of blocks to the new tree". The DMU "groups many transactions together, so the uberblock and other indirect blocks are only rewritten once for many data block writes".
- [SF: OZ-txg] At sync, ZFS "writes out a new uberblock, the root of the tree of blocks that comprise all state stored on the ZFS pool".
- [SF: OZ-label] Current OpenZFS does not overwrite one uberblock in place, unlike the 2003 description:
  - "The latter half of the label consists of a redundant array of uberblocks."
  - The write slot is chosen "based on the txg".
  - On load, "we scan each vdev for the 'best' uberblock". The comparator orders by `ub_txg`, then timestamp.
  - Candidates must pass `uberblock_verify` and a label checksum.
- [SF: OZ-zil] Synchronous semantics come from the ZIL: itxs are "committed to the on-disk ZIL ... (e.g. due to an fsync, O_DSYNC ...)" and are replayed on first instantiation of the dataset after a crash.
- [IA] Persistence is *root-publication based* (shadow paging in Lorie's sense [SF: Lorie77, bibliographic only]), with an optional intent log for low-latency durability.

**(g) Integrity.**
- [SF: ZFS03 §3.2.1] "A block's checksum is stored in its parent indirect block." "The überblock is the only block that stores its checksum in itself." This "makes the checksums self-validating because each checksum is itself checksummed by its parent block".
- [SF: OZ-spa] A blkptr holds a "256-bit checksum of the data this bp describes", plus up to 3 DVAs (`SPA_DVAS_PER_BP 3`).
- [IA] The pool is a Merkle tree rooted at the uberblock. It is an *authenticated* commitment only if the checksum function is collision-resistant. ZFS03 names 64-bit Fletcher as the 2003 default, which detects errors but is not adversarial. Current defaults are UNVERIFIED (high: fletcher4 by default, SHA-256 and others selectable).

**(h) Built above.**
- [SF: ZFS03 §3.4] The ZPL "uses the DMU's object-based transactional interface to store all of its data and metadata."
- [SF: OZ-zap] ZAP "sits on top of the DMU ... and implements a higher-level storage primitive using DMU objects". It stores name-value pairs whose values are integer arrays.
- [SF: ZFS03, closing section] "Databases or NFS servers could use the DMU's transactional object interface directly."
- [IA] ZFS builds a key-value map (ZAP) *on top of* byte-addressable objects. This is the converse of building objects on KV (§4.1). ZAP is hash-based, so it has no lexicographic range order: UNVERIFIED (high; the zap.h header does not say).

## 3. Four further abstractions (shorter profiles)

### 3.1 Persistent (purely functional) structures with root-pointer publication (PFDS+root)
- [SF: via mathematical-foundations.md §7.1] Driscoll, Sarnak, Sleator and Tarjan give general fat-node, node-copying and path-copying transformations. For bounded in-degree, partial persistence costs O(1) amortised.
- [SF: Lorie77, Rodeh08, bibliographic only] On-disk shadowing, and copy-on-write B-trees with clones, are the storage-level forms.
- [Def] (a) The state is an immutable value `x ∈ Σ_A` of an ADT `A`, for example a balanced search tree. (b) Identity is logical (keys) over physical (node references). (c) An update builds `x′` with structural sharing. Publication is an atomic compare-and-swap of a root cell `r : Ref(Σ_A)`. The atomicity unit is a single root swap of arbitrary extent.
- [IA] (d) The version order is the CAS linearisation order. (e) A reader that dereferences `r` once gets an immutable consistent snapshot, which is snapshot isolation for readers at no cost. Writers conflict at *whole-root* granularity (first CAS wins) unless they merge. (f) The structure is volatile unless the nodes and the root write are made durable, which gives shadow paging. (g) There is no integrity unless nodes carry hashes, which turns it into §3.4.

### 3.2 Log-structured and LSM storage
- [SF: ONeil96, bibliographic only] The LSM-tree, Acta Informatica 33(4), 1996. [SF: LFS91, bibliographic only] The log-structured file system, SOSP '91.
- Content beyond bibliographic data is UNVERIFIED (high): memtable plus sorted runs, tombstones, merge-based compaction, and sequence-number snapshots in LevelDB/RocksDB-style engines.
- [Def] **Override monoid.** Let `P := Fin(K ⇀ V + {†})`, finite maps whose values may be tombstones `†`. Define `(p ▷ q)(k) := p(k)` if `k ∈ dom p`, else `q(k)`. Then `(P, ▷, ∅)` is a monoid: associative, not commutative, with `∅` as identity. The *logical* state of runs `p₁, …, p_n` (newest first) is `norm(p₁ ▷ … ▷ p_n)`, where `norm` erases tombstones.
- [IA] Compaction is re-bracketing plus partial evaluation. Associativity makes it semantics-preserving. A tombstone may be dropped only when no older run remains under it, because `norm` does not commute with `▷`.
- [IA] (a) The logical state is a finite ordered map, the same as FDB-KV. (c) Atomicity is a write batch appended to the WAL. (d) Versions are sequence numbers. (e) A snapshot is a sequence-number filter. (f) Recovery is WAL replay. (g) Integrity is per-block checksums in common engines, UNVERIFIED.
- [SF: P21] FDB's own StorageServer is a two-level instance: an in-memory versioned delta over an unversioned B-tree.

### 3.3 Datomic-style immutable fact log
- [SF: Datomic-DM] A datom is "an immutable atomic fact that represents the addition or retraction of a relation between an entity" and a value. It has E, A, V, Tx and Op. "A db is a point-in-time, immutable value and will never change." "New transactions only Accumulate new data." "Transactions are fully serialized, and transaction ids increase over time." "a database value is a set of datoms".
- [Def] Log `L` is a finite set of datoms `(e, a, v, tx, op)`. Then `db_as_of(t) := {(e,a,v) : the datom for (e,a,v) with the greatest tx ≤ t has op = add}`.
- [IA] (a) The state is the *entire history*. Current state is a derived view. (b) Entity ids are nominal. (c) The atomicity unit is a transaction, which adds datoms with one tx. (d) Versioning is the tx id, totally ordered and serialized. (e) Any `db_as_of(t)` is observable indefinitely. (f) and (g) are vendor-internal and UNVERIFIED. (h) Query languages are vendor-documented, UNVERIFIED.
- [IA] Of all six, Datomic is closest to C-4.3's "finite set of facts" (§6).

### 3.4 Content-addressed Merkle DAG with mutable refs (git)
- [SF: Git-obj] "Git is a content-addressable filesystem ... at the core of Git is a simple key-value data store." The key is "a checksum of the content you're storing plus a header". A tree's entries are "the SHA-1 hash of a blob or subtree with its associated mode, type, and filename". A commit "specifies the top-level tree for the snapshot of the project at that point; the parent commits".
- [SF: Git-ref] `update-ref` stores the new oid "after verifying that the current value of the <ref> matches <old-oid>", which is a compare-and-swap. With `--stdin` transactions, "If all <ref>s can be locked with matching <old-oid>s simultaneously, all modifications are performed. Otherwise, no modifications are performed. Note that while each individual <ref> is updated or deleted atomically, a concurrent reader may still see a subset of the modifications."
- [Def] (a) The state is a pair: a content store `Obj : H ⇀ Bytes` with `dom` closed under references, and a ref map `Refs : Name ⇀ H`.
- [IA] (b) Object identity is *structural*: the content hash, injective up to collisions. Ref identity is nominal. (c) Objects are add-only. Publication is ref CAS. Multi-ref transactions are failure-atomic but **not isolated for readers**, per [SF: Git-ref] quoted above. (d) The version structure is a DAG (partial order), not a total order. (e) A ref read gives an immutable snapshot. (f) Durability is per object plus ref files, with mechanics UNVERIFIED. (g) A ref's hash authenticates everything reachable from it, given collision resistance; SHA-1 strength is not assessed here. (h) Higher layers are worktrees, merges and packfiles.

## 4. Comparison table

| Axis | FDB-KV | ZFS DMU | PFDS+root | LSM | Datomic | Git |
|---|---|---|---|---|---|---|
| State | finite ordered map `K ⇀ V` | datasets → objnum → sparse byte array + bonus | ADT value | finite ordered map (as fold of runs) | set of datoms (history) | Merkle DAG + ref map |
| Identity | client key (structural name) | allocated objnum + offset (nominal + positional) | logical key over node refs | key | allocated entity id (nominal) | content hash (structural) / ref name |
| Atomic unit | transaction (≤10 MB, ≤5 s) | tx (≤64 MB/op) inside TXG (crash unit) | one root CAS | WAL batch | transaction | ref CAS / ref batch |
| Version index | sparse, time-like commit version (+batch order) | consecutive TXG; per-block birth | CAS order | sequence number | tx id | commit DAG |
| Isolation | strict serializable (OCC+MVCC), RYW | none in DMU (consumer locks) [Hyp] | readers: snapshot; writers: whole-root CAS | engine-specific | serialized txs | ref-level CAS; batch readers may see a subset |
| History observable | 5 s window | snapshots/clones, indefinite | all retained versions | snapshots while held | all, as-of `t` | all reachable |
| Durability point | log quorum before ack | TXG sync (or ZIL) after tx commit | none intrinsic | WAL fsync | vendor | object+ref write |
| Recovery | reconfigure; no redo/undo replay | pick best valid uberblock; replay ZIL | n/a | WAL replay | vendor | n/a (refs) |
| Integrity | replica comparison + simulation | Merkle checksums in parent bps | none intrinsic | block checksums (UNVERIFIED) | UNVERIFIED | Merkle DAG (hash) |
| Built above | layers (records, docs, graphs) | ZPL, ZAP, zvol | arbitrary ADTs | KV stores, MVCC engines | Datalog queries (UNVERIFIED) | VCS workflows |

All cells are [SF] where Part I tags them so, and [IA] summaries otherwise.

---

# Part II: Is there a more fundamental common construction?

## 5. Setting up the question precisely

### 5.1 Four equivalence notions [Def]

Let `A` and `B` be two abstractions, each given by states `Σ`, a mutation monoid `M` acting on `Σ`, and observations `Obs`. An **encoding** `A → B` is a relation `ρ ⊆ Σ_A × Σ_B`, with a translation of each `A`-operation into a `B`-program, possibly state-dependent.

1. **Representational.** There is a definable (generic) injection, or section and retraction, `Σ_A ↪ Σ_B`. By mathematical-foundations.md §8.1 this alone is trivial for any Turing-complete host. It is recorded only so that it can be rejected as evidence.
2. **Semantic (sequential).** `ρ` is a forward simulation. For every sequential operation trace, `ρ`-related states stay related, and `A`'s observations are recovered from `B`'s by a fixed decoder.
3. **Operational.** Semantic, plus a declared overhead bound per operation in a declared cost model (block or key I/Os, bytes moved, round trips).
4. **Observational.** For every client context, including concurrent clients and crash/restart, every observable trace of `B`-under-encoding is a trace of `A`. That is *refinement*, i.e. trace inclusion. **Equivalence** is inclusion both ways.

Notions 2 to 4 are strictly stronger in that order. Notion 4 needs a concurrency and failure model, which notions 1 and 2 ignore.

### 5.2 A candidate common schema [Def]

A **linearly versioned root-published store** is a tuple `𝒱 = (I, ≤_I, V, M, ⊨, Pub, Ret)` where:
- `I` is an identity space with an order `≤_I`;
- `V` is a set of values;
- the state space is `Σ = Fin(I ⇀ V)`;
- `M` is a mutation monoid acting on `Σ`;
- `⊨` is a **validation predicate** deciding whether a proposed (read footprint, mutation) pair may be published at the current version;
- `Pub` is the **publication granularity**: how many validated mutations share one durable version step;
- `Ret` is the **retention policy**: which past versions remain observable.

A run is a sequence `σ₀, σ₁, …` with `σ_{i+1} = w_i · σ_i`, where each `w_i` is a product of validated mutations.

[IA] Instances:

| | `I` | `V` | `⊨` | `Pub` | `Ret` |
|---|---|---|---|---|---|
| FDB-KV | `B^{≤10⁴}`, lex | `B^{≤10⁵}` | read intervals unchanged in `(r,c)` | batch per commit version; each tx durable at ack | 5 s window |
| DMU | `DS × ℕ₆₄ × ℕ₆₄` (dataset, object, block), lex; plus per-object metadata | blocks ∪ {hole} | trivial (always true) | TXG | named snapshots |
| PFDS+root | ADT keys | ADT values | root unchanged since read (whole-root CAS) | one CAS | while referenced |
| LSM | `K`, lex | `V + {†}` | engine-specific | WAL batch | snapshot handles |
| Datomic | `E × A × V × Tx` | `{add, retract}` | serialized (transactor) | tx | all |
| Git | `H` (unordered) ∪ ref names | object bytes / `H` | ref old-oid = expected | ref batch | all reachable |

[IA] Every abstraction studied *is* an instance of `𝒱`. But `𝒱` has seven free parameters, and almost any transactional store is an instance of it. So "both are instances of `𝒱`" is a classification, not a derivation (§5.4). The real question is whether one fixed choice of parameters can implement the others with acceptable equivalence grades (§5.1 notions 2 to 4).

### 5.3 Two structural facts

**Fact O (order-embedding asymmetry).** [IA, hand proof]
- There is an order embedding of DMU identities into FDB keys. Fixed-width big-endian encoding `(d, o, b) ↦ be64(d)·be64(o)·be64(b)` (24 bytes) is order-preserving and injective. This is the tuple layer's idea [SF: D-tuple, via foundationdb.md].
- There is *no* injection, and so no order embedding, of `K` into DMU identities. `|K| > 2^{80000}` while `|DS × ℕ₆₄ × ℕ₆₄| ≤ 2^{192}`, assuming dataset ids are at most 64-bit: UNVERIFIED (high). Object numbers and offsets are `uint64_t` [SF: OZ-dmu].
- Consequence: any encoding of FDB-KV into the DMU must put **keys inside values** (bytes in objects) and keep a *search structure* mapping keys to positions. Identities alone cannot address them. Range order becomes a property of that data structure, not of the DMU's addressing.

**Fact R (the two "transactions" are different primitives).** [IA]
- An FDB transaction is a *concurrency-control and crash* atomicity unit: validated isolation plus durable-at-ack.
- A DMU tx is a *crash* atomicity unit (via its TXG) with a declared write footprint and no validation. This depends on the [Hyp] in §2(e).
- So `⊨_DMU ≡ true`, and DMU durability is decoupled from commit return: [SF: OZ-dmu] callbacks fire "after the transaction has been safely written to stable storage".

### 5.4 Encoding E1: DMU objects over FDB-KV

**Construction [Def].** Use the tuple layer with chunk size `C ≤ 10⁵` bytes:
- `(d, o, "m") ↦ enc(type, blksz, bonus)`;
- `(d, o, "c", j) ↦ chunk j` of the object's bytes;
- an absent chunk key denotes a hole;
- `(d, "alloc") ↦` allocator state, or the alternative given under object allocation below.

**Translation [IA].**
- `read(o, off, len)` is **one** range read over `[(d,o,"c",⌊off/C⌋), (d,o,"c",⌈(off+len)/C⌉))`. Missing chunks read as zeros. This uses range order essentially: blocks of one object are contiguous in `K`.
- `free_range(o, off, len)` is one `clearRange` over whole chunks, plus read-modify-write of the two partial end chunks.
- `write(o, off, bytes)` is a `set` for each chunk wholly covered, and a **read-modify-write** for each partially covered chunk.
- `alloc` and `free_obj` are `set` / `clearRange((d,o), strinc((d,o)))`.
- A DMU tx becomes one FDB transaction.

**What is preserved.**
- Semantic (sequential) [IA]: yes, for every tx within FDB's limits. Abstraction: `c(off) := chunk_{⌊off/C⌋}[off mod C]` or 0. Each operation commutes with abstraction by construction.
- Observational [IA]: FDB's executions are a subset of the DMU's, because FDB is serializable and the DMU is unisolated. So E1 is a **refinement** (trace inclusion), not an equivalence. Likewise, FDB loses no acknowledged transaction, while the DMU may lose txs whose TXG had not synced. FDB's crash outcomes are a subset of the DMU's, so E1 refines on crash too.
- Snapshots: not native, but encodable [IA] by fat-node versioning in the key:
  - store `(d, o, "c", j, birth) ↦ chunk`;
  - read at snapshot `s` with a reverse range read, limit 1, or the key selector `last_less_or_equal((d,o,"c",j,s))` [SF: D-dev via foundationdb.md]. The ordered map supplies the predecessor query that fat-node persistence needs (Driscoll et al.);
  - snapshot creation is O(1), one record `s ↦ txg`;
  - reads cost one range read;
  - block freeing needs an explicit dead-list analogue, a garbage-collection layer.
  - FDB's 5-second window is irrelevant here because the versions are *data*, not MVCC.

**Costs and losses.**
1. **Transaction size** [SF + IA]. `DMU_MAX_ACCESS = 64 MB` per operation, against FDB's 10 MB per transaction. A DMU tx between roughly 10 and 64 MB has no single-transaction image, so its atomicity must be rebuilt with a multi-transaction protocol (intent record plus roll-forward). That is a *loss of native atomicity*.
2. **Partial writes are state-dependent** [IA]. FDB has no blind "splice bytes at offset" mutation, so a sub-chunk write must read the chunk. That adds a read-conflict range on the chunk, and concurrent sub-chunk writers to one chunk conflict. In monoid terms, the translation of `write` is a function `Σ × M_DMU → M_KV*`, not a monoid homomorphism `M_DMU → M_KV*`.
   - The choice `C = 1`, one key per byte, makes the translation a pure homomorphism, but each byte then pays the key overhead of about 26 bytes plus per-key storage costs.
   - [Conj] *For chunked encodings, state-independence of the write translation and constant per-byte overhead cannot both hold without a byte-splice atomic mutation in the host.*
3. **Allocation inside the transaction** [SF + IA]. A DMU consumer allocates an object and writes its number elsewhere *in the same tx*. FDB versionstamps are known only after commit: reading a versionstamped key in the same transaction raises `accessed_unreadable` [SF: D-capi via foundationdb.md]. So E1 must allocate by other means:
   - a counter key, which serializes all allocators;
   - random 64-bit ids with an existence read, which adds a read conflict and some collision probability;
   - a layer-level allocator in the style of the directory layer: UNVERIFIED (medium) that FDB ships a "high contention allocator".
4. **Integrity.** The Merkle checksum tree is not carried over. Hashes can be stored as values, but FDB does not check them [IA].
5. **Lost but non-abstract.** Physical layout (block size as an I/O unit), compression, deduplication, RAID-Z and DVAs. None is in the DMU's abstract interface except block size, which E1 keeps as a parameter.

**Cost summary (operational) [IA].**
- `read(len)` is one range request costing `O(len/C + 1)` key-values.
- `write(len)` costs `O(len/C + 1)` sets, plus at most 2 reads.
- Snapshot read adds O(1) range requests per chunk run.
- The DMU's TXG batching amortises indirect-block rewrites across txs ([SF: ZFS03 §3.3]). FDB amortises commit-version assignment across batches ([SF: P21]). These amortisations are not comparable without a shared cost model ([Unres]).

### 5.5 Encoding E2: FDB-KV over DMU objects

**Construction [Def].** Keys and values are stored as bytes in DMU objects, under a search structure. By Fact O this is forced. The two natural choices:
- **E2a.** A B+-tree laid out in one DMU object or several, one node per block, with copy-on-write *inside* the object if MVCC reads are wanted (Rodeh-style shadowing).
- **E2b.** ZAP plus a separate ordered index, because ZAP alone is (UNVERIFIED) unordered.

**Translation [IA].** `get` is `O(log_b n)` block reads. `getRange(a, b, limit)` is `O(log_b n + k/b)`. `set` and `clear` are a root-to-leaf rewrite in one DMU tx. `clearRange` is `O(log_b n + k/b)` node work, or `O(log_b n)` with subtree detachment.

**What is preserved.**
- Semantic (sequential) [IA]: yes. It is the textbook B-tree refinement of a finite ordered map.
- Observational, concurrent: **no, unless a concurrency-control protocol is added** (Fact R). The DMU validates nothing.
  - FDB's strict serializability needs one of: (i) a global writer lock, giving serial execution; (ii) per-key or range locks, i.e. 2PL with phantom protection via range or next-key locking; or (iii) OCC with read versions and a resolver, i.e. FDB's own design.
  - In each case the protocol lives **above** the DMU. It is a semantic addition, not a data-structure encoding.
- MVCC reads at read version `r`: the DMU's snapshots are dataset-level, administrative, and taken at TXG boundaries. They are not per-transaction. Read versions must be implemented in the B-tree (E2a with retained roots) or as an in-memory versioned delta, as FDB itself does ([SF: P21]).
- Durability at acknowledgement: a DMU tx is not durable when it commits. Acknowledging only after the TXG syncs, or after a ZIL-style log record, is needed to match FDB's "committed = durable" ([SF: P21; OZ-dmu; OZ-zil]). Commit latency is then bounded below by TXG sync or log write latency.
- Versionstamps: the TXG id is known once the tx is assigned. It is shared by many txs and is consecutive, while FDB's versions are sparse and unique per batch. A unique per-transaction order needs `(txg, sequence-in-txg)`. Because the DMU does not isolate, that pair is a serialization order only if the CC layer makes it one [IA].

**Costs and losses.** A logarithmic factor per point operation, relative to a hash, comes with the order requirement in any host. The main *non-local* cost is that a concurrency-control protocol must be built. Value-size limits disappear, which is a gain.

### 5.6 Verdict on derivability

[IA] The two encodings are asymmetric.

| | E1: DMU over FDB | E2: FDB over DMU |
|---|---|---|
| Representational | yes, order-embedding on identities (Fact O) | yes, but only via a search structure |
| Semantic (sequential) | yes, within 10 MB / 5 s | yes |
| Operational | `O(1)` range ops per contiguous access; extra read for partial chunks | `O(log_b n)` per point op |
| Observational (concurrent) | refinement: FDB is stronger | **fails** without an added CC protocol |
| Observational (crash) | refinement: FDB is stronger | needs ack-after-sync or a log |
| What must be built | chunking; versioned keys for snapshots; allocator; GC of dead versions; multi-tx protocol for >10 MB txs | ordered index; CC protocol; MVCC versions; durable-ack path |
| Native features lost | Merkle integrity; >10 MB atomic txs; in-tx allocation without contention; blind partial writes | none of FDB's *semantics* once CC is added; FDB's distribution and scale are out of scope |

[Hyp] **H-ASYM.** Relative to the requirement set in §5.7, FDB-KV is the *semantically stronger* abstraction because it includes validated isolation. The DMU is the *representationally richer* one because it includes nominal allocated identity, byte-addressable sparse contents and durable snapshots. Each reduces to the other only by adding what the other has natively:
- DMU→FDB adds data structures (chunks, versioned keys) and loses only size-bounded atomicity and integrity.
- FDB→DMU adds a *protocol* (concurrency control), which is a different kind of addition. It cannot be expressed as an encoding of states.

[IA] **Neither "derived from a common construction" nor "irreducibly complementary" holds unconditionally.** The precise statements:
1. **Common schema.** Both are instances of `𝒱` (§5.2). This holds but is weak (§5.2).
2. **Common substrate below both.** [SF: P21; ZFS03] Both are implemented over (i) an unversioned or copy-on-write page store and (ii) a durable publication mechanism: a log for FDB, an uberblock for ZFS.
   - [IA] These are the two classical recovery disciplines, write-ahead logging and shadow paging. Each can implement the other's publication: a log can be checkpointed into shadow pages, and a shadow root can carry an intent log, as ZFS's ZIL does.
   - So at the level of *publication*, `log ⊣⊢ root` is an engineering choice, not an abstraction boundary [Hyp].
3. **A candidate "more fundamental" construction** [Hyp, H-PVM]: a persistent ordered map with structural sharing and root publication, plus a validation predicate on (read intervals, write intervals) at publication. Instantiated:
   - with `Ret = window` and `⊨ = interval validation` it yields FDB-KV semantics, via E1-style reasoning in reverse;
   - with identities `DS × ℕ₆₄ × ℕ₆₄`, chunk values, `⊨ = true`, `Pub = TXG` and `Ret = snapshots` it yields DMU semantics;
   - with node hashes it yields Merkle integrity (git, ZFS).

   The construction does **not** make byte-splice, in-transaction allocation or large atomic transactions free. Those remain parameters with cost (§5.4 items 1 to 3).
4. **Irreducible relative to requirements.** Under requirement **R-iso** ("concurrent clients observe strict serializability with no layer protocol") together with requirement **R-byte** ("blind sub-value byte writes with constant overhead and no read conflicts"), neither abstraction meets both natively:
   - FDB lacks R-byte (§5.4 item 2);
   - the DMU lacks R-iso (§5.5).

   In that sense they are complementary [IA, relative to R-iso ∧ R-byte]. Drop either requirement and one of them suffices.

### 5.7 Requirement checklist (native = no layer protocol, overhead O(1) per unit) [IA]

| Req | Description | FDB | DMU | PFDS+root | LSM | Datomic | Git |
|---|---|---|---|---|---|---|---|
| R-ord | range enumeration in identity order | ✓ | within object offsets and objnums only | if the ADT is ordered | ✓ | via indexes (UNVERIFIED) | ✗ |
| R-byte | blind partial byte writes in large values | ✗ | ✓ | depends on ADT | ✗ | ✗ | ✗ (new object) |
| R-hole | sparse contents, zero-read holes | absent keys only | ✓ | ✗ | absent keys | ✗ | ✗ |
| R-alloc | system identity usable within the tx | ✗ (versionstamp after commit) | ✓ (`dmu_object_alloc`) | ✗ | ✗ | ✓ (tempids, UNVERIFIED) | ✓ (hash, structural) |
| R-iso | serializable concurrent txs | ✓ | ✗ [Hyp] | whole-root only | engine | ✓ (serialized) | ✗ for readers of batches |
| R-snap | durable cheap snapshots | ✗ (5 s) | ✓ | ✓ | while held | ✓ | ✓ |
| R-diff | cheap diff between versions | ✗ | ✓ (birth pruning; [Hyp] for send) | ✗ unless hashed | ✗ | ✓ (log since `t`) | ✓ (hash pruning) |
| R-auth | verifiable integrity of whole state | ✗ | ✓ if crypto checksum | ✗ | ✗ | UNVERIFIED | ✓ |
| R-big | atomic tx ≥ 64 MB | ✗ (10 MB) | ✗ (64 MB per op; per-tx bound UNVERIFIED) | ✓ | engine | UNVERIFIED | ✓ |
| R-ack | durable at commit acknowledgement | ✓ | ✗ (needs ZIL / sync) | ✗ | if WAL fsync | UNVERIFIED | depends on fsync |

[IA] There are three distinct **change-detection** mechanisms:
- **version summaries**: ZFS birth times. They are ordered and need a trusted writer;
- **hash inequality**: Merkle DAGs. Unordered and trustless;
- **log scanning**: FDB, LSM, Datomic. Ordered and linear in the number of changes.

They have different costs and trust assumptions, and none subsumes the others [Hyp].

---

# Part III: Relation to the Quintessence candidate line (C-4.3)

## 6. Correspondences

Sources: C-4.3 FS-1, FS-2, FS-7 and FS-8, read for context only.

**6.1 State.** [SF: C-4.3 FS-2.1] "A state is `σ = (F, Alloc)`, where `F` is a finite **set** of facts and `Alloc ⊆ Ident` is finite." [SF: C-4.3 FS-1.1] `Ident` has "equality only". No formula, decoder or core rule may use an order on it.
- [IA] `Σ_Q` is a finite relational structure (ground atoms `h(v̄)`) together with an allocation set. In the six-way comparison it is nearest to **Datomic's current-state view** and to RDF triples, not to FDB-KV or the DMU.
  - vs FDB: C-4.3 has ordered *values* (`Str` and `Int` have `<`) but unordered *identities*. FDB has ordered identities (keys) and opaque values. A C-4.3 range over identities is inexpressible by design. Range over values is expressible in L₀.
  - vs DMU: C-4.3 identity is *nominal and minted by an allocator*, with every guarantee stated "for every allocator" [SF: C-4.3 FS-0]. That is the DMU's `dmu_object_alloc` model, not FDB's. Of the six, the DMU and Datomic are the only ones with native system-allocated identity (R-alloc). C-4.3 matches them, and in-transaction use of minted Idents is native ([SF: C-4.3 FS-7 step 6–7]: `Z` is available to the delta queries).
  - C-4.3 has no byte-addressable values. A `Str` is stored and replaced whole. Large mutable byte objects must be encoded as chunk facts, exactly as in E1, with E1's state-dependent partial-write translation. This is consistent with C-4.3's own negative cost result for a single-blob encoding [SF: C-4.3 G1c / MC-T16, a *target*, not yet proved on Model-C4.3].

**6.2 Transitions and atomicity.** [SF: C-4.3 FS-2.8] "A commit is atomic." "A failed commit leaves the state unchanged, `Alloc` included." "Commits form a linearisable stream."
- [IA] The candidate's commit corresponds to a *serially executed stored procedure*: the code runs inside the core against `S_pre`, then a guarded delta `F′ = (F \ del) ∪ ins`. It is not FDB's interactive client transaction validated by OCC. In FDB terms, every C-4.3 commit executes at its own commit version, with no read version distinct from it.
- [IA] The model is sequential, so validation (`⊨`) is vacuous *in the model*, while it is not vacuous in an implementation. C-4.3 programs declare static `Rd(code)` and `W(code)` head sets [SF: C-4.3 FS-7 step 1]. These are exactly the footprint information that concurrent implementations need:
  - like FDB conflict ranges, but at head granularity;
  - like DMU holds, but enforced.

  [Hyp] **H-Q1.** Any implementation executing invocations concurrently is correct iff it is serializable with respect to the commit stream. Head-level `Rd`/`W` suffice for a 2PL or OCC scheme whose conflict granularity is one head. Finer, fact-level granularity needs predicate or range validation, which is FDB's resolver problem.
- [IA] So the candidate's "abstract state + atomic commit" corresponds to the *semantic* content of FDB's transaction (§5.3 Fact R, the isolation part) and to the *crash* content of the DMU tx only once a durability contract is added (§6.3). As written it specifies neither durability nor concurrency. Both are implementation obligations hidden behind "linearisable stream".

**6.3 Ordering and versioning.**
- [IA] The commit stream is indexed by ℕ, consecutive like TXG numbers. C-4.3 exposes no commit index to formulas or clients, as far as FS-2.6 and FS-7 show. There is no analogue of versionstamps or tx ids.
- [Unres] **U-Q1.** Do layers need a commit-order observable (versionstamp or tx id) in the core? In the sequential model a layer can keep a counter fact, but that serializes every writer on one head. The model's cost model cannot see the contention, because it has no concurrency. FDB added atomic ops and versionstamps for precisely this contention ([SF: P21] "ideal for ... keys that are frequently modified, such as a ... counter"). A sequential cost model cannot motivate or refute such primitives.

**6.4 Persistence, snapshots and integrity: what they would add, and where they should live.**

[SF: C-4.3, by search] C-4.3 contains no durability, crash, recovery or snapshot clause. Its histories appear only meta-theoretically: in the allocator's argument, and in invariants quantified over later states (Inv-NOABA, Inv-NORES).

| Concern | What it adds semantically | Recommended home | Reason |
|---|---|---|---|
| **Crash-atomic durability** | After any crash the recovered state is `σ_j` for some `j ≥` the last acknowledged commit, and `(F, Alloc)` are restored *together* | **Core contract (refinement obligation), replaceable mechanism** | [IA] Inv-NOABA ("No Ident is minted twice") and Inv-NORES are *history* invariants. An implementation that persisted `F` but lost an `Alloc` update could re-mint an Ident after a crash, breaking both invariants even though every individual state looked well-formed. So the durability contract must make `Alloc` part of the atomically published state, like the DMU's objset metadata, which is inside the uberblock-rooted tree ([SF: OZ-ub] `ub_rootbp` is the "MOS objset_phys_t"). WAL vs shadow paging is an engineering choice (§5.6 point 2) |
| **Acknowledgement semantics** | When a client may treat a commit as durable; what an ambiguous outcome means (FDB's `commit_unknown_result`) | Core contract | [IA] An observable client-facing property. Without it, "atomic" is underdetermined across failures |
| **Snapshots / history reads** | `read_at(t) := σ_t` | **Derived service with a core-specified interface** | [IA] Defining `σ_t` is a conservative extension of observations, since the commit stream already exists. But (i) old snapshots re-expose dead Idents, which complicates anything built on Inv-NORES reasoning; (ii) retention is a space/cost policy (FS-12 has no space-over-time term); (iii) the DMU (snapshots) and Datomic (as-of) show two workable designs with different cost profiles. [Hyp] Retention should stay outside the core, while *what a snapshot denotes* should be fixed by the core |
| **Corruption detection (checksums)** | Nothing abstract: abstract states do not corrupt | **Replaceable implementation service** | [IA] A fidelity mechanism between the representation and the abstract state, like ZFS checksums or FDB replica comparison |
| **Authenticated state digest (Merkle commitment)** | A verifiable digest `d(σ)` that clients can compare | **Derived service; not core identity** | [IA] Two obstacles, both from C-4.3's own definitions. (1) Content addressing as the *identity* notion (git) contradicts nominal minting: identical content would get identical ids, so Inv-NOABA would be meaningless. (2) A digest of `F` needs a canonical serialization of a finite set over Idents. C-4.3 forbids using an Ident order in formulas but lets specifications fix one [SF: C-4.3 FS-1.1]. Such a digest is a digest of the *representation*. It is not invariant under the Ident permutations that C-4.3's determinism target is stated up to [SF: C-4.3 FS-7, MC-T2b(a)]. A permutation-invariant digest is a canonical-labelling problem of the kind RDF dataset canonicalization faces (mathematical-foundations.md §11.1). [Conj] **C-Q1.** For states whose Idents are not distinguished by any genesis-rooted path, no polynomial-time permutation-invariant digest is known (it reduces to graph canonization); a per-allocator-run digest is easy |
| **Change detection / diff between versions** | `diff(σ_s, σ_t)` | Derived service | [IA] Any of the three mechanisms in §5.7 works over a commit log of deltas `(Δ⁻, Δ⁺)`, which FS-7 step 7 already defines per commit. The log-scanning variant is directly derivable |

[Hyp] **H-Q2 (placement).** Specify, as core obligations:
- the crash/recovery refinement: recovered state is a committed `σ_j`, with `(F, Alloc)` atomic;
- the acknowledgement contract.

Specify as derived, replaceable services, each with a core-fixed denotation:
- `σ_t` for snapshots;
- `(Δ⁻_t, Δ⁺_t)` for change feeds.

Implement as replaceable services with no core semantics:
- retention, compaction, physical integrity (checksums) and authenticated digests.

Do not adopt content-addressed identity in the core.

**6.5 What the comparison says about the candidate's choices.** [IA]
- C-4.3's unordered, equality-only Ident is the opposite of FDB's central design bet ("order makes structure addressable", foundationdb.md §11). The candidate gets order from *values* and from L₀ queries, not from identities. That gives up FDB's range = prefix = subtree property for identity-keyed structures. Whether L₀ plus indexes recovers it at constant overhead is a cost question for FS-12 ([Unres] **U-Q2**).
- The candidate's minted identity matches the DMU and Datomic. That is a strength relative to FDB on R-alloc (§5.7).
- The candidate has none of R-byte, R-hole or R-snap natively. R-snap is derivable as a service (§6.4). R-byte is the same obstacle as E1's item 2. [Conj] C-4.3 inherits §5.4 Conj: chunked byte objects over whole-value facts cannot have both state-independent write translation and constant per-byte overhead.

## 7. Unresolved questions and next steps

- [Unres] **U1.** Confirm or refute the §2(e) [Hyp] that DMU txs have no isolation and that holds are not locks. Read `module/zfs/dmu_tx.c` and `dbuf.c`.
- [Unres] **U2.** Confirm that `zfs send -i` prunes by birth time. Read `module/zfs/dmu_send.c`, `dmu_traverse.c`.
- [Unres] **U3.** Is §5.4 Conj (splice-free hosts cannot have both state-independent partial writes and O(1) per-byte overhead) provable in a cell-probe-like model? This needs a precise notion of "state-independent translation".
- [Unres] **U4.** A shared cost model in which TXG batching (ZFS) and commit-version batching (FDB) can be compared. Without it, the operational row of §5.6 is only asymptotic per operation.
- [Unres] **U5.** Formalise `𝒱` (§5.2) in Lean, with E1 as a forward simulation. This is a small model: finite maps, monoid actions, a refinement theorem for sequential traces. It would turn §5.4's semantic claims into machine-checked theorems *about the model*.
- [Unres] U-Q1, U-Q2 (§6) and C-Q1 (§6.4).

---

## 8. References (accessed 2026-12-10)

| Key | Source | Locator | Status |
|---|---|---|---|
| ZFS03 | J. Bonwick, M. Ahrens, V. Henson, M. Maybee, M. Shellenbaum. "The Zettabyte File System." | https://web.mit.edu/6.033/www/papers/zfs.pdf | VERIFIED: full text extracted and quoted passages checked. Venue: the paper itself names none. MIT 6.033's recitation page says "Usenix Symposium on File and Storage Technologies" 2003; the exact venue/track is UNVERIFIED (medium). It describes a pre-release design ("We plan to deliver all these features plus snapshots in our first release of ZFS, sometime in 2004"), and some details (in-place uberblock rewrite, 64-bit Fletcher default) differ from current OpenZFS |
| OZ-dmu | OpenZFS `include/sys/dmu.h` | https://github.com/openzfs/zfs/blob/master/include/sys/dmu.h | VERIFIED (raw file fetched) |
| OZ-spa | OpenZFS `include/sys/spa.h` (blkptr layout comment) | …/include/sys/spa.h | VERIFIED |
| OZ-ub | OpenZFS `include/sys/uberblock_impl.h` | …/include/sys/uberblock_impl.h | VERIFIED (fields `ub_txg` "txg of last sync", `ub_rootbp` "MOS objset_phys_t") |
| OZ-txg | OpenZFS `module/zfs/txg.c` (header comment) | …/module/zfs/txg.c | VERIFIED |
| OZ-label | OpenZFS `module/zfs/vdev_label.c` (label/uberblock ring; `vdev_uberblock_compare`) | …/module/zfs/vdev_label.c | VERIFIED |
| OZ-dsl | OpenZFS `module/zfs/dsl_dataset.c` (`dsl_dataset_block_kill`) | …/module/zfs/dsl_dataset.c | VERIFIED (first 100k chars read; the function was in range) |
| OZ-zil | OpenZFS `module/zfs/zil.c` (header comment) | …/module/zfs/zil.c | VERIFIED |
| OZ-zap | OpenZFS `include/sys/zap.h` (header comment) | …/include/sys/zap.h | VERIFIED; the claim that ZAP is hash-ordered is UNVERIFIED (high) |
| OZ-dnode | OpenZFS `include/sys/dnode.h` (`dnode_phys_t`) | …/include/sys/dnode.h | VERIFIED; the numeric value of `DN_MAX_OBJECT_SHIFT` was not checked |
| OZ-rlock | OpenZFS `module/zfs/zfs_rlock.c` (header comment) | …/module/zfs/zfs_rlock.c | VERIFIED |
| OZ-concepts | OpenZFS man page zfsconcepts(7), Snapshots / Clones | https://openzfs.github.io/openzfs-docs/man/master/7/zfsconcepts.7.html | VERIFIED |
| OZ-send | OpenZFS man page zfs-send(8), `-i` | https://openzfs.github.io/openzfs-docs/man/master/8/zfs-send.8.html | VERIFIED |
| P21 | J. Zhou et al. "FoundationDB: A Distributed Unbundled Transactional Key Value Store." SIGMOD '21. DOI 10.1145/3448016.3457559 | https://www.foundationdb.org/files/fdb-paper.pdf | VERIFIED: re-extracted this session; §2.3–2.4, recovery, batching, atomic ops, consistency checks and MVCC-window passages re-read |
| D-dev | FDB Developer Guide | https://apple.github.io/foundationdb/developer-guide.html | VERIFIED (re-fetched: ordered model, lexicographic order, read-your-writes, snapshot reads, unknown commit result) |
| D-capi | FDB C API | https://apple.github.io/foundationdb/api-c.html | VERIFIED (re-fetched: versionstamp structure, `get_committed_version`, `set_read_version`) |
| D-lim, D-tuple, P19 | FDB Known Limitations; tuple spec; Record Layer paper | see foundationdb.md §16 | VERIFIED by foundationdb.md this session; **not re-fetched by this agent** |
| Datomic-DM | Datomic, "Datomic Data Model" | https://docs.datomic.com/whatis/data-model.html | VERIFIED (vendor documentation, not peer-reviewed) |
| Git-obj | S. Chacon, B. Straub, *Pro Git*, 2nd ed., §10.2 "Git Objects" | https://git-scm.com/book/en/v2/Git-Internals-Git-Objects | VERIFIED |
| Git-ref | git-update-ref(1) | https://git-scm.com/docs/git-update-ref | VERIFIED |
| Lorie77 | R. A. Lorie. "Physical Integrity in a Large Segmented Database." *ACM TODS* 2(1):91–104, 1977. DOI 10.1145/320521.320540 | Crossref | VERIFIED (bibliographic only; content not re-read) |
| Rodeh08 | O. Rodeh. "B-trees, Shadowing, and Clones." *ACM TOS* 3(4), 2008. DOI 10.1145/1326542.1326544 | Crossref | VERIFIED (bibliographic only) |
| ONeil96 | P. O'Neil, E. Cheng, D. Gawlick, E. O'Neil. "The Log-Structured Merge-Tree (LSM-Tree)." *Acta Informatica* 33(4):351–385, 1996. DOI 10.1007/s002360050048 | Crossref | VERIFIED (bibliographic only; content claims in §3.2 UNVERIFIED) |
| LFS91 | M. Rosenblum, J. K. Ousterhout. "The Design and Implementation of a Log-Structured File System." SOSP '91, pp. 1–15. DOI 10.1145/121132.121137 | Crossref | VERIFIED (bibliographic only). The TOCS 1992 journal version was not checked |
| Merkle88 | R. C. Merkle. "A Digital Signature Based on a Conventional Encryption Function." CRYPTO '87, LNCS, pp. 369–378, 1988. DOI 10.1007/3-540-48184-2_32 | Crossref | VERIFIED (bibliographic; LNCS volume number not shown by Crossref) |
| Berenson95 | H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil. "A Critique of ANSI SQL Isolation Levels." SIGMOD '95, pp. 1–10. DOI 10.1145/223784.223785 | Crossref | VERIFIED (bibliographic). Background for "snapshot isolation"; not quoted |
| DSST89, Pippenger97 | Driscoll et al. 1989; Pippenger 1997 | see mathematical-foundations.md §7 | VERIFIED there; not re-checked here |
| WAFL94 | D. Hitz, J. Lau, M. Malcolm. "File System Design for an NFS File Server Appliance." USENIX Winter 1994 | cited as ref. [8] of ZFS03 | UNVERIFIED independently (seen only as ZFS03's citation) |
| Redwood | FDB "Redwood" versioned storage engine | https://apple.github.io/foundationdb/redwood.html (body not retrievable) | UNVERIFIED (medium); not relied on |
| C-4.3 | `foundations/candidates/C-4.3.md` (FS-0, FS-1.1, FS-2, FS-7, FS-8) | this repository | Read for context |

Verification notes: DBLP refused automated access this session, so bibliographic checks used Crossref. OpenZFS quotations come from `master` raw files fetched on the access date. Quotations were matched against the fetched text. Where only a fetched summary was available, the claim is paraphrased and carries its source key, not quotation marks.
