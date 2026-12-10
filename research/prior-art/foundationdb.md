# Prior Art: FoundationDB (ordered transactional key-value store + layers)

Status: prior-art survey for Quintessence. Access date for all sources: 2026-12-10.

## Claim classification

Each substantive claim carries a tag:

- **[SF]** Sourced fact. Stated in a primary source listed in the references. Quotes are verbatim.
- **[IA]** Informal argument. Our reasoning, not proven.
- **[H]** Hypothesis. A conjecture that could be tested or formalised.
- **[UQ]** Unresolved question.

Part I (sections 1 to 10) contains sourced material only. Part II (sections 11 to 15) is our analysis and is kept separate. A source tag such as [P21] points to the references list in section 16.

---

# Part I: Sourced facts

## 1. What FDB is and its design stance

- [SF][P21] The SIGMOD 2021 paper describes FDB as using "an unbundled architecture that decouples an in-memory transaction management system, a distributed storage system, and a built-in distributed configuration system".
- [SF][P21] It says FDB "offers a minimal and carefully chosen feature set, which has enabled a range of disparate systems (from semi-relational databases, document and object stores, to graph databases and more) to be built as layers on top."
- [SF][P21] It lists what the core leaves out: FDB "provides no structured semantics, no query language, data model or schema management, secondary indices or many other features one normally finds in a transactional database." The stated rationale is: "Offering these would benefit some applications but others that do not require them (or do so in a slightly different form) would need to work around."
- [SF][P21] The paper calls layers "stateless applications developed on top to provide various data models and other capabilities". It describes FDB's focus as the "lower half" of a database.
- [SF][P21] The name comes from "providing what we saw as the foundational set of building blocks required to build higher-level distributed systems."
- [SF][D-anti] The anti-features page says "FoundationDB's core exposes a single data model: an ordered key-value store." It says the core includes "no separate query language", and that analytic frameworks and disconnected operation are out of scope.
- [SF][D-layer] The layer-concept page says "FoundationDB decouples its data storage technology from its data model." It also says "FoundationDB's core provides no indexing and never will."

## 2. Ordered key-value semantics

- [SF][D-dev] "Both keys and values in FoundationDB are simple byte strings." Keys are ordered by "the lexicographic order over the underlying bytes."
- [SF][D-feat] "Because keys are kept in lexicographical (sorted) order, ranges of key-value pairs can be read efficiently."
- [SF][D-lim] Keys "cannot exceed 10,000 bytes in size", and values "cannot exceed 100,000 bytes in size."
- [SF][D-model] The data-modeling guide advises: "If your value sizes are above 10 kB, consider splitting the value across multiple keys." It points to a blob layer for large data.

### 2.1 Range reads and key selectors

- [SF][D-dev] A key selector describes a key relative to a reference key. The four common forms are `last_less_than`, `last_less_or_equal`, `first_greater_than` and `first_greater_or_equal`. Offsets can be added, and selectors can serve as range boundaries.
- [SF][D-lim] Key selectors with large offsets resolve in O(offset) time. The docs recommend limits or range iterators for paging instead.

## 3. Transactional guarantees

- [SF][D-feat] "All reads and writes in FoundationDB are accomplished using transactions", and they are "fully ACID". The page also says "FoundationDB's isolation is the highest available; transactions appear to occur sequentially."
- [SF][P21] "FDB achieves strict serializability through a combination of optimistic concurrency control (OCC) and multi-version concurrency control (MVCC)." The paper describes this as implementing Serializable Snapshot Isolation by combining OCC with MVCC.
- [SF][P21] On versions: "The Sequencer assigns a read version and a commit version to each transaction." The read version "is guaranteed to be no less than any committed version". The commit version "is larger than any existing read or commit versions", and "This commit version defines a serial history for transactions and serves as Log Sequence Number (LSN)."
- [SF][P21] On conflict detection, Resolvers keep a history of recently modified key ranges. A transaction's read set is "checked against the modified key ranges of concurrent committed transactions ... which prevents phantom reads". Snapshot reads are left out of the read set.
- [SF][P21] On false positives, Resolvers are range-partitioned. An aborted transaction that some Resolvers admitted can cause false conflicts, but these are "limited to only happen within the short MVCC window time (i.e., 5 seconds)."
- [SF][P21] On the cost of OCC, the paper names "not guaranteeing that transactions will commit" as a drawback. It reports that conflict rates in its production workload are "less than 1%".
- [SF][D-dev] On conflict ranges, "FoundationDB tracks the ranges of keys each transaction reads and writes." Applications can shrink conflict ranges with snapshot reads or options, or add ranges explicitly. [SF][D-capi] `fdb_transaction_add_conflict_range` takes a READ or WRITE type.
- [SF][P21] On relaxing isolation: "While FDB defaults to strictly serializable transactions, it allows relaxing these semantics ... with flexible, fine-grained controls over conflicts."
- [SF][P19] The Record Layer paper warns: "Bugs due to incorrect manual conflict ranges are very hard to find ... layers should generally define abstractions, such as indexes, for such patterns rather than relying on individual client applications to relax isolation requirements."
- [SF][D-dev] Retry loop: `@fdb.transactional` "encapsulates retrying errors". Non-transactional side effects inside the function are not rolled back when it retries.

### 3.1 Limits

- [SF][D-lim] "Transaction size cannot exceed 10,000,000 bytes of affected data." Written keys, values and ranges count toward this, as do read keys and ranges. Read values do not. Transactions above 1 MB are discouraged.
- [SF][D-lim][D-anti] Transactions are not supported beyond five seconds. Later reads typically fail with `transaction_too_old`.
- [SF][P21] On why: "FDB chooses a 5-second MVCC window to limit the memory usage of the transaction system and storage servers, because the multiversion data is stored in the memory of Resolvers and StorageServers, which in turn restricts transaction sizes." The paper adds that exceeding the limit "often exposes inefficiency in the application."
- [SF][D-lim] The 5-second limit is listed under "Current Limitations", which the docs describe as likely to be resolved or mitigated. The size limits are listed under "Design Limitations", which stem from fundamental design decisions.

## 4. Atomic operations and versionstamps

- [SF][D-capi] The atomic mutation types are:
  - ADD: little-endian integer addition
  - AND, OR, XOR: bitwise operations
  - MAX, MIN: unsigned integer comparison
  - BYTE_MAX, BYTE_MIN: lexicographic byte-string comparison
  - COMPARE_AND_CLEAR
  - SET_VERSIONSTAMPED_KEY and SET_VERSIONSTAMPED_VALUE
- [SF][D-dev] Atomic operations "do not expose the current value of the key to the client". Because they do not read the key, they do not create read conflicts.
- [SF][D-capi] A versionstamp is 10 bytes: an 8-byte big-endian commit version followed by a 2-byte order within the batch. It is known only after commit. Reading a versionstamped key inside the same transaction raises `accessed_unreadable`.
- [SF][P21][P19] The Record Layer maintains many aggregate indexes (for example SUM, using ADD) with atomic mutations, "allowing concurrent, conflict-free updates". It uses the set-versionstamp operation for VERSION indexes and synchronisation indexes.

## 5. Tuple layer and order-preserving encoding

- [SF][D-dev] "The tuple layer automatically encodes each of these tuple as a byte string that preserves its intended order."
- [SF][D-model] "The tuple layer preserves the ordering of tuples sorted by element from left to right". This makes tuple prefixes into key-space prefixes, and so into ranges. The guide also says "The tuple layer's encoding is compatible between languages", though some types are not available in every language.
- [SF][D-tuple] The encoding spec works as follows:
  - Every element starts with a type code. Examples: null `0x00`, bytes `0x01`, unicode `0x02`, nested tuple `0x05`, integers `0x0c` to `0x1c` with zero at `0x14`, floats `0x20` and `0x21`, false and true `0x26` and `0x27`, UUID `0x30`, versionstamp `0x33`. User-defined types use `0x40` to `0x4f`.
  - Byte strings end with `0x00`. Embedded nulls are escaped as `0x00 0xFF` so that order is kept.
  - Negative integers use one's complement.
  - Floats follow IEEE total order, so -0.0 sorts before 0.0.
  - Arbitrary-precision decimals make "almost no guarantees about ordering".
  - The nested-tuple encoding was revised to fix a prefix-ordering bug.

## 6. Subspaces and the directory layer

- [SF][D-dev] "Subspaces provide the recommended way to define namespaces for different categories of data." A subspace adds a prefix when packing keys and removes it when unpacking.
- [SF][D-dev] The directory layer manages related subspaces by path: "the directory layer maps each path to a short prefix used for the corresponding subspace." Directories can be moved, and subdirectories are not physically nested under their parents. This is a level of indirection: a logical path is not the same as a physical prefix.

## 7. Watches

- [SF][D-dev] "Watches guarantee only that a value was changed; they make no guarantee about values you may subsequently read."
- [SF][D-capi] A watch reports changes relative to the value its creating transaction saw. It becomes active only after that transaction commits. By default each database connection can have at most 10,000 outstanding watches (the `MAX_WATCHES` option). Watches are disabled when read-your-writes is disabled.

## 8. Persistence, durability and recovery

- [SF][P21] The architecture has three subsystems:
  - Transaction System (TS): a Sequencer, Proxies and Resolvers, "all of which are stateless processes".
  - Log System (LS): LogServers, described as "replicated, sharded, distributed persistent queues" that hold the write-ahead log.
  - Storage System (SS): StorageServers. The storage engine is "a modified version of SQLite".

  A separate control plane uses Coordinators running "Active Disk Paxos", plus a ClusterController, DataDistributor and Ratekeeper.
- [SF][P21] On commit durability: "A transaction is considered committed after all designated LogServers have replied to the Proxy". [SF][D-feat] Similarly, the features page says "all transactions are redundantly stored to disk before they are considered committed."
- [SF][P21] On log shipping: "StorageServers continuously pull mutation logs" from LogServers in the background, outside the commit path.
- [SF][P21] Recovery has "no checkpoint, and no need to re-apply redo or undo log during recovery". Reconfiguration times have a median of 3.08 s and a 90th percentile of 5.28 s. Recovery is "not bounded by the data or transaction log size". FDB tolerates f failures with f+1 replicas, because it reconfigures instead of relying on quorums.
- [SF][P21] On testing, FDB runs "the real database software ... together with randomized synthetic workloads and fault injection, in a deterministic discrete-event simulation." The paper notes that FDB "offers a very strong concurrency control contract, any failure of which can produce almost arbitrary corruption in systems layered on top." [SF][D-test] The testing page says simulation runs an entire cluster single-threaded, and "Determinism is crucial in that it allows perfect repeatability". [SF][P21] The paper also lists the limits of simulation: it cannot reliably detect performance issues, and it cannot test third-party libraries or code not written in Flow.

## 9. Layers built on FDB

- [SF][D-layer] The canonical example keeps a data key `people/alice/eye_color` and an index key `eye_color/blue/alice`. Ordering turns the index lookup into a single prefix range read. Transactions let a layer "update both the data and the index in a single transaction".
- [SF][D-model] The data-modeling guide says to "just update the index in the same transaction that updates the data". It also notes that stale index entries must be deleted by the update code.
- [SF][P19] Record Layer (SIGMOD 2019):
  - It provides "a record-oriented data store with semantics similar to a relational database".
  - Records are Protocol Buffer messages.
  - It offers schema management and evolution, indexes (VALUE, atomic-mutation aggregates, VERSION, RANK, TEXT) and a query planner.
  - It "is stateless", and it isolates each tenant's state in a separate "record store". CloudKit hosts "billions of independent databases" on it.
  - "Index maintenance occurs in the same transaction as the record change itself, ensuring that indexes are always consistent with the data."
  - It splits large records across contiguous keys "to avoid exposing FoundationDB's limits on key and value sizes".
  - It works around the 5-second limit with continuations and background index builds that span many transactions. During a build the index is "disabled" until it is complete.
  - Metadata is versioned in a store header. Out-of-date caches have to be detected.
  - It provides no in-memory joins or sorts. Those "must be assisted by appropriate index definitions".
- [SF][DocL] The Document Layer is "a stateless microserver that exposes a document-oriented database API". It speaks the MongoDB wire protocol for a subset of the MongoDB 3.0.0 API. Whether it is still maintained could not be determined ([UQ]).
- [SF][P21] The paper also names JanusGraph, which has an FDB storage adapter, and CouchDB, which was being rebuilt on FDB, as examples of layers.

## 10. Documented limitations of the abstraction

- [SF][D-lim] Size limits: keys up to 10 kB, values up to 100 kB, transactions up to 10 MB.
- [SF][D-lim] Duration: transactions longer than 5 s are not supported.
- [SF][D-lim] Hot keys: frequently read keys get no extra replicas. A key or small contiguous key set is limited to about 100,000 reads per second with triple replication. The suggested workaround is to spread data across subspaces.
- [SF][D-lim] Security: "FoundationDB is not a security boundary". Anyone who can connect can read and write every key.
- [SF][D-layer][P21] No indexing, schema, data model or query language in the core. All of these live in layers.
- [SF][D-model][P19] Index consistency depends on the layer's code updating data and index together in one transaction.
- [SF][P21] OCC gives no guarantee of commit progress under contention.
- [SF][D-lim] Testing envelope: clusters of up to 500 cores and databases of up to 100 TB.

---

# Part II: Analysis (not sourced; classified)

## 11. Why ordered transactional KV can host many data models

- [IA] **Order makes structure addressable.** With lexicographic order, the set of keys sharing a prefix p is exactly the interval [p, strinc(p)). Under a prefix-closed, order-preserving encoding such as the tuple layer, a prefix corresponds to a subtree in a hierarchy. So one primitive, the range read, gives several things at once:
  - enumerating a subtree, such as a table, a document or a tenant
  - scanning an index
  - range predicates on encoded values
  - clearing a whole subtree in one operation (the Record Layer drops indexes this way)

  In this way, hierarchy, sets, tables and sorted indexes all become intervals of a single line.
- [IA] **Byte strings form a free monoid.** Concatenating prefixes composes namespaces: subspace inside directory inside tenant. Order-preserving codecs then embed typed tuples into that monoid as an order embedding. One key space can therefore hold many independently named structures without coordination beyond prefix allocation.
- [IA] **Serializable multi-key transactions turn redundancy into an invariant.** Every derived structure is redundant data that must stay consistent with its source: secondary indexes, inverse edges in a graph, aggregates, materialised views. Serializable transactions let a layer state "source and derived change together" as a local, per-transaction obligation. Each layer transaction then preserves the invariant, and serialisability composes these into a global guarantee. Without multi-key atomicity, each layer would need its own consensus or repair protocol.
- [IA] **Conflict-free mutations and versionstamps extend this to high-contention cases.** Commutative atomic operations let aggregates be updated without read conflicts. Versionstamps provide a globally ordered, unique identifier that the database itself supplies, which is useful for logs, queues and change feeds.
- [IA] **Stateless layers keep the semantics in the code, not the store.** Layers are pure mappings from model operations to KV transactions. That makes them replaceable and composable over the same store, at the cost discussed in section 13.

## 12. Essential vs. incidental properties

| Property | Classification | Reason |
|---|---|---|
| Total order on keys, with efficient range reads | [H] Essential | Without it, prefix and subtree enumeration and sorted indexes would need auxiliary structures. A hash KV would need a layer-maintained ordered index, which itself needs ordering. |
| Keys as byte strings with prefix concatenation (free monoid) and lexicographic order | [H] Essential, or at least one minimal realisation | It allows hierarchical namespaces and order-embedding codecs. An open question is whether any totally ordered monoid where prefix-closure matches interval-closure would do just as well. |
| Serializable (or at least atomic plus isolated) multi-key, multi-range transactions over the whole key space | [H] Essential | Layer-maintained invariants (indexes, referential integrity) need atomicity across arbitrary keys. Phantom protection on ranges is needed for "no entry exists in this range" reasoning, such as uniqueness checks. |
| *Strict* serializability (real-time order) | [IA] Probably essential for composing independent clients and layers; possibly weaker inside a single layer | Without real-time order, clients coordinating out of band could observe anomalies. |
| Atomic commutative mutations, versionstamps | [IA] Strongly useful, not strictly essential for expressiveness | Expressiveness: an ADD can be emulated by read-modify-write. Performance: they matter under contention. Versionstamps add a database-assigned total order that clients cannot otherwise get without a central counter. |
| Watches | [IA] Convenience | They can be emulated by polling, with weaker guarantees, since a watch already guarantees only that a change happened. |
| Distribution, unbundled TS/LS/SS, OCC vs. locking, SQLite engine, f+1 replication | [IA] Implementation and architecture | They affect scale, availability and latency, not the logical expressiveness of the interface. |
| The 5 s, 10 MB, 10 kB and 100 kB limits | [IA] Implementation artefacts | They come from the MVCC-in-memory design ([SF][P21]). They push extra encoding work onto layers (chunking, continuations, multi-transaction builds), and that work weakens layer guarantees (see section 13). |

## 13. What the abstraction does not provide

- [IA] **Invariants are only as trustworthy as every writer.** The core enforces no schema, index consistency or referential integrity, and "FoundationDB is not a security boundary" ([SF][D-lim]). So any client with access can break a layer's invariants by writing raw keys or by using an outdated layer version. Layer invariants are cooperative conventions, not properties enforced by the store.
- [IA] **No native identity beyond keys.** An entity's identity is its key, or a layer-defined id embedded in keys. Moving or renaming data means rewriting keys, unless a layer adds indirection as the directory layer does ([SF][D-dev]). Versionstamps are the only identity the system generates.
- [IA] **Encoding has a cost and its correctness is a convention.** Order-preservation holds only if every writer uses the same codec. The tuple spec has needed bug fixes ([SF][D-tuple]: nested-tuple prefix order) and gives up on ordering for some types (decimals). Codec mismatch between languages or versions is a silent corruption risk ([UQ] how often this happens in practice).
- [IA] **Long or large operations lose atomicity.** Work that exceeds the limits, such as index builds and big scans, is split across transactions. Index readiness then becomes a layer-managed state machine ([SF][P19]: indexes stay "disabled" during a build). Atomicity, and therefore the invariant, holds only within each step.
- [IA] **No guarantee of observational equivalence across layers.** Two layers that map the "same" model differently give no common semantics: a document seen through the Document Layer and through the Record Layer are different things. Nothing in FDB relates the meanings of layers. Bidirectional consistency between models must be programmed by hand.
- [IA] **Layers compose by convention.** Coexistence relies on agreeing prefixes, directory allocation and codecs. Nothing in the store stops one layer from writing inside another layer's subspace. Atomic transactions across layers are possible mechanically, since everything is one key space, but there is no interface contract for combining layer invariants.
- [IA] **Manual conflict-range control is a hazard.** Relaxing isolation is allowed ([SF][P21]). The Record Layer authors call the resulting bugs "very hard to find" ([SF][P19]), which shows the gap between what the base offers and what is safe.
- [IA] **Physical concerns leak through.** Hot keys, hot ranges and sequential-key write hotspots shape how layers design their key layouts ([SF][D-lim] on hot keys). So the logical encoding is not independent of performance.

## 14. What FDB demonstrates vs. what it does not establish

- [IA] **Demonstrates:**
  - One small core (an ordered byte-string map plus serializable transactions) can host production relational-like, document, graph and queue models without changing the core. Supporting evidence: the Record Layer and CloudKit, the Document Layer, JanusGraph and CouchDB ([SF][P19][P21][DocL]).
  - Stateless layers over a single store are operationally viable at very large scale ([SF][P19]).
  - Pushing semantics up and keeping the core minimal is compatible with high reliability, aided by deterministic simulation ([SF][P21][D-test]).
- [IA] **Does not establish:**
  - *Minimality.* No argument shows that a smaller or different interface could not suffice. The feature set was "carefully chosen" by engineering judgement ([SF][P21]), not derived.
  - *Universality.* There is no proof that every data model can be embedded efficiently. Examples of difficult cases: high-dimensional or spatial order without space-filling-curve tricks, large blobs, long-lived analytic snapshots, and in-memory joins ([SF][P19] lacks these).
  - *Semantic soundness of layers.* Layer correctness relies on testing and convention, not on a formal refinement relation to the KV model.
  - *Future data structures without foundation change.* FDB did change its interface over time: versionstamps, atomic-op variants and the nested-tuple fix all came after the original design ([UQ] full history not verified here). That suggests the core interface was not closed under new needs.

## 15. Implications and open questions for Quintessence

- [H] A foundation candidate is (ordered free-monoid key space) × (serializable multi-range transactions). Range = prefix = subtree should be a theorem of the foundation, not an accident of the encoding.
- [H] Invariant enforcement may need to live in the foundation, for example declared constraints over key ranges checked at commit, if layer-maintained invariants are to be trustworthy and not just cooperative. This is the main gap FDB leaves open by design.
- [UQ] Can order-preserving codecs be specified once, as part of the foundation, so that codec agreement is not left to each client?
- [UQ] What is the right notion of layer equivalence or refinement, so that two layers' views of one key space can be related or proven consistent?
- [UQ] Are commutative mutations and versionstamps derivable from the core, or are they genuinely primitive? Atomic operations look derivable (except for their conflict behaviour). Versionstamps appear to need commit-order knowledge, which only the system has.
- [UQ] Can identity that is independent of key placement (in the spirit of the directory layer's indirection) be primitive without breaking range = subtree?

---

## 16. References (accessed 2026-12-10)

| Tag | Source | URL | Status |
|---|---|---|---|
| P21 | J. Zhou, M. Xu, A. Shraer, B. Namasivayam, A. Miller, E. Tschannen, S. Atherton, A. J. Beamon, R. Sears, J. Leach, D. Rosenthal, X. Dong, W. Wilson, B. Collins, D. Scherer, A. Grieser, Y. Liu, A. Moore, B. Muppana, X. Su, V. Yadav. "FoundationDB: A Distributed Unbundled Transactional Key Value Store." SIGMOD '21, pp. 2653–2666. DOI 10.1145/3448016.3457559 | https://www.foundationdb.org/files/fdb-paper.pdf ; https://doi.org/10.1145/3448016.3457559 | VERIFIED (full text read; page range from researchr listing) |
| P19 | C. Chrysafis et al. "FoundationDB Record Layer: A Multi-Tenant Structured Datastore." SIGMOD '19, pp. 1787–1802. DOI 10.1145/3299869.3314039 | https://arxiv.org/abs/1901.04452 | VERIFIED (arXiv v2 full text read; venue and pages per reference [28] in P21) |
| D-feat | FDB docs: Features | https://apple.github.io/foundationdb/features.html | VERIFIED |
| D-lim | FDB docs: Known Limitations | https://apple.github.io/foundationdb/known-limitations.html | VERIFIED |
| D-dev | FDB docs: Developer Guide | https://apple.github.io/foundationdb/developer-guide.html | VERIFIED |
| D-model | FDB docs: Data Modeling | https://apple.github.io/foundationdb/data-modeling.html | VERIFIED |
| D-layer | FDB docs: The Layer Concept | https://apple.github.io/foundationdb/layer-concept.html | VERIFIED |
| D-anti | FDB docs: Anti-Features | https://apple.github.io/foundationdb/anti-features.html | VERIFIED |
| D-capi | FDB docs: C API | https://apple.github.io/foundationdb/api-c.html | VERIFIED |
| D-test | FDB docs: Simulation and Testing | https://apple.github.io/foundationdb/testing.html | VERIFIED |
| D-tuple | FDB repo: design/tuple.md (tuple encoding spec) | https://github.com/apple/foundationdb/blob/main/design/tuple.md | VERIFIED |
| DocL | FoundationDB Document Layer repository README | https://github.com/FoundationDB/fdb-document-layer | VERIFIED (existence and description); maintenance status UNVERIFIED |
| — | JanusGraph FDB storage adapter; CouchDB-on-FDB | cited as P21 refs [8], [2] | UNVERIFIED (not fetched directly; only P21's mention verified) |
| — | W. Wilson, "Testing Distributed Systems w/ Deterministic Simulation" (Strange Loop 2014 talk) | — | UNVERIFIED (not fetched; not relied on) |

Notes on verification: quotations were checked against text fetched on the access date. The FDB paper text was extracted from the PDF hosted at foundationdb.org. Paraphrases of the docs come from the fetched pages and may lag later doc revisions.
