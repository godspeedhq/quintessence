# H-020 mapping, batch D (round 5)

- **Batch:** D, 20 items: V5-C1..V5-C12 (withheld challenges), V5-I1..V5-I8 (blind inventions).
- **Files read:** `research/hypotheses/H-020-three-primitives.md` (including Amendment A1), `validation/disclosed/withheld/challenges-v5.md`, `validation/disclosed/blind-invention/inventions-v5.md`. The two `*-model.py` files were not opened. Nothing under `validation/results/`, `research/findings/`, `research/reviews/`, `foundations/`, `formal/`, `FINAL-REPORT.md` or the sealed folder was read.
- **Date:** 2026-12-19. Mapper: Claude (desk exercise, [IA]). No code was run.
- **Amendment A2 applied.** The column `Missing primitive` is blank for every item, because this batch has no C or G item (only E and Z). For the growth signal: round 5 needed **0** new primitives beyond P1–P3. Two near-misses were resolved inside P1–P3 and are not candidates. Expected-O(1) hashing was replaced by a fixed-depth radix trie in P3 (V5-C4, V5-C12). Physical redundancy for RAID was moot, because V5-C2 is Z.
- **Amendment A1 applied.** Requirements about crash behaviour, torn writes, corruption, media or device semantics, flush or fsync, and recovery procedures were dropped before grading. They are listed in the column `Z-dropped`. An item whose core is only such behaviour is graded Z.

**Conventions used throughout**
- *P3 + layer = word RAM.* A P3 word read or write costs O(1), and layer computation is charged as RAM steps. Any RAM structure stored in P3 arrays therefore runs at its RAM cost. For in-memory items this is what gives strict E. It is not vacuous, because each item below names the arrays and the operation that binds the cost.
- *Where P1 is used,* its O(log n) is over the whole key space. This counts against the lenient allowance only; strict grades use P3 layouts.
- *Deterministic substitute for "expected O(1)" hashing:* a fixed-depth radix trie in P3 over keys of constant length. For a 64-bit key with 256-way fan-out that is 8 levels; for ZooKeeper paths of declared constant length `L_max` it is `L_max` levels. It is O(1) worst case, with O(n) space and a large constant (up to 256 words per node per level).
- *Trusted-layer flag* is "yes" for every item. Every invariant here (representation, roles, ownership) holds only if all writers use the layer. The flag matters most for the composition items (rule (c) ownership: V5-C11, V5-C12, V5-I5, V5-I6), where T3 has no registration or owner mechanism of its own.

## Summary

| Id | Name | Lenient | Strict | Primitives | Binding op | Trusted layer | FDB limit bites | Z-dropped | Missing primitive |
|---|---|---|---|---|---|---|---|---|---|
| V5-C1 | ext4 JBD2 ordered journal + revoke | Z | Z | (P3) | (recover) | yes | n/a | Crash model, G1–G5, I1–I3, recover, checkpoint, flush counts C1–C3. This is the whole item. | |
| V5-C2 | md RAID-1 write-intent bitmap | Z | Z | (P3) | (resync) | yes | n/a | Crash and in-flight subset persistence, member fail and re-add, assemble and resync, I1, G2–G4, C2 | |
| V5-C3 | ClickHouse MergeTree + sparse index | E | E | P3, P1 | query (binary search + granule reads) | yes | yes, for big merges and inserts (split across transactions; switch is one small transaction) | tmp parts, atomic rename, load() after crash, G2, G3 crash clauses | |
| V5-C4 | ZooKeeper tree, sessions, watches, multi | E | E | P3, P2 | create/delete with watch firing | yes | no | (already abstracted) server durability, txn-log append | |
| V5-C5 | Roaring bitmap | E | E | P3 | binary ops / rank (popcount) | yes | no | none | |
| V5-C6 | Page-mapped FTL, greedy GC, OOB recovery | Z | Z | (P3) | (recover scan) | yes | n/a | NAND erase and program rules, OOB scan recovery, crash points, G2–G4, C3. The remaining "map" is trivial. | |
| V5-C7 | Extendible hashing | E | E | P3 | insert with split cascade / doubling | yes | at d ≳ 20 (directory doubling > 8 MB) | none | |
| V5-C8 | Wavelet tree | E | E | P3 | select_c (O(1) binary select) | yes | build for large n (split; static) | none | |
| V5-C9 | Persistent array (path copying, release) | E | E | P3 | release O(1+f) | yes | release with very large f | none | |
| V5-C10 | Lazy segment tree | E | E | P3 | add / range query (4 lg n + 1 visits) | yes | no | none | |
| V5-C11 | Outbox → broker → idempotent consumer | E | E | P1, P2, P3 | C.process (dedup check) | yes (rule c) | no | relay and consumer crash steps, C1 (dup ≤ K·ρ) | |
| V5-C12 | Orchestrated saga, two owners | E | E | P1, P3 | handler idempotency lookup | yes (rule c) | no | orchestrator crash (durable log survival) | |
| V5-I1 | Gap-bounded coverage set | E | E | P3 (or P1) | move (pred/succ + gap-tree update) | yes | no | none | |
| V5-I2 | Rollback-evident stamped map | Z | Z | (P2, P3) | (recovery) | yes | n/a | Crash suffix loss, epochs, fork table, LOST/VOLATILE semantics, sync, flush, recovery. This is the whole item. | |
| V5-I3 | Burn-on-open envelope store | E | E | P3 | open of a SEALED envelope | yes | no | atomic durable block write, crash-after-mark and before-mark clauses (PO-2 crash parts, PO-6) | |
| V5-I4 | Refit-continuity assemblies | E | E | P3 | refit (REMINTED) | yes | no | none | |
| V5-I5 | Coupled lending token buckets | E | E | P3 | borrow (cross-owner) | yes (rule c) | no | none | |
| V5-I6 | Cross-owner pinned catalog references | E | E | P3, P1 | reconcile | yes (rule c) | reconcile over large P (chunkable, idempotent) | crash between X's two writes, orphan-pin obligations, I5's crash clause | |
| V5-I7 | Unit-marked co-owned register | E | E | P3 | approve / revoke | yes | no | none | |
| V5-I8 | Lead-locked ascending bid book | E | E | P3 | place / retract | yes | no | none | |

---

## V5-C1 ext4 JBD2 journal, ordered mode, revoke — Z
- **Requirements:** commit, checkpoint and recover over a block device with a circular journal. G1–G5 cover prefix atomicity, ordered data, durability, restartable recovery and revoke. The costs count device writes, reads and flushes.
- **A1:** every guarantee, every invariant and every cost bound concerns crash behaviour, the device, flushes or recovery. Without them, what remains is "a map from blocks to values, updated by transactions". That is one P1/P3 transaction per commit and has no data-structure content.
- **Grade:** Z (persistence-only).
- *Pre-amendment note, for the record:* this was mappable as E/E. Each device write would be its own T3 transaction on a P3 device image, with flush meaning "wait for acks", so T3's crash outcomes are a subset of the item's.

## V5-C2 md RAID-1 with internal write-intent bitmap — Z
- **Requirements:** mirrored writes guarded by a dirty-chunk bitmap; fail, re-add, assemble and resync. I1 says clean chunks agree in every crash state. G2–G4 cover crash and resync behaviour. C2 is the resync cost.
- **A1:** the bitmap exists only to bound resync after a crash or member failure, which is device semantics plus recovery. Dropping those leaves "write to two arrays", where `A = B` always. There is no core left.
- **Grade:** Z.
- *Note:* the members share T3's failure domain. The physical redundancy that RAID exists for could not be provided by T3 in any case (replication is out of scope).

## V5-C3 ClickHouse MergeTree with sparse primary index — E / E
- **Reading:** sort keys are single words.
- **Core kept:** immutable sorted parts, merges of adjacent parts, covering-part activation, sparse-index query, I1–I3, G1.
- **Dropped:** tmp/rename crash protocol, load(), and the crash clauses of G2 and G3.
- **Layout:**
  - each part is a P3 array `part<id>` of sorted keys; its granule `i` is words `[iG, (i+1)G)`;
  - `first[]` for each part is a P3 array (memory-resident per the spec, Σ g_p words);
  - the active set is in P1 under `active/<minb,maxb,level>` → part id; `next_block` is a P3 word.
- **Costs:**
  - insert: sort in the layer, O(s lg s); write ⌈s/G⌉ granules by bulk copy, O(s) words; 1 P1 set. This matches C3.
  - merge: k-way streaming merge, O(total rows) word steps plus O(m) P1 ops. Matches.
  - query: per active part, two binary searches over `first[]` give ≤ 2(lg g_p + 1) comparisons (C2 exact). Candidate granules are read by word addressing, O(G) each, so at most Σ(⌈r_p/G⌉+2) granule reads (C1 exact).
  - Enumerating the active set is a P1 range read, O(log n + P_a). That is within the Σ_p term.
- **Guarantees:** I1–I3 and G1 are maintained by the layer (covering check at merge commit). Each insert or merge commits atomically as one transaction.
- **FDB:** a merge or insert over 10 MB cannot be one transaction. Writing the new P3 array across many transactions and then flipping `active/` in one small transaction keeps G1. In effect this is ClickHouse's own tmp-then-rename.
- **Grade:** E lenient, E strict.

## V5-C4 ZooKeeper data tree — E / E
- **Requirements:**
  - create, delete, setData, get and exists with exact error precedence;
  - sequential names from parent `cversion`;
  - watches with one-shot firing and at most one event per (session, type, path) per transaction;
  - atomic multi; closeSession;
  - I1–I7, G1–G3;
  - C1 is O(1+w) *expected* hash operations; C2 is getChildren O(c); C3 is closeSession O(e + w + |watches of s|).
- **Dropped:** server durability and txn-log append (already abstracted in the item). Connection loss is client-side and is kept trivially: an op is applied or not.
- **Layout:**
  - node table: fixed-depth radix trie in P3 over full paths (`L_max` constant), giving node records (data, version, cversion, owner, czxid, mzxid, pzxid);
  - each node has a doubly linked child list in P3;
  - each session has a doubly linked ephemeral list and a watch list;
  - watches: per path, three P3 lists (data, exist, child) of (session, node) cells, each cell also linked into its session's watch list;
  - `zxid` is a P3 word; events are appended to the P2 log `ev/<sid>`.
- **Costs:**
  - point ops are O(L_max) = O(1) worst case plus O(w) to fire watches, which is a deterministic substitute for C1's expected bound;
  - getChildren O(c); closeSession O(e + w + |watches of s|);
  - multi is the sum of its ops: the layer validates ops in order against a staged overlay and aborts on the first error, leaving no change and consuming no zxid.
  - Per-transaction event dedup: mark (session, type, path) in a scratch set cleared at transaction end, O(w).
- **Guarantees:**
  - I1–I7 are layer-maintained.
  - G1: events are appended to `ev/<sid>` in zxid order inside the triggering transaction. A session's read first drains its event log, so per-session order holds.
  - G2: multi runs in one T3 transaction.
  - G3: a fired watch is removed in the same transaction.
- **Grade:** E / E.

## V5-C5 Roaring bitmap — E / E
- **Requirements:** add, remove, run_optimize, and/or/andnot/xor (canonical results), contains, cardinality, rank, select, serialized_bytes. I1–I5, G1, G2. Costs C1–C7.
- **Layout:**
  - P3 arrays `keys[]`, `type[]`, `card[]` and container handles;
  - each container is its own P3 array: array containers as packed 16-bit values, bitmaps as 2^h/64 words, runs as (start, end) word pairs.
- **Costs:**
  - C1 is binary search over `keys` (lg(K+1)), then binary search or a single word probe;
  - C2: array shifts by bulk copy, O(T); conversion O(2^h/w + T); container-list insert or delete by bulk copy, O(K);
  - C3: two-pointer key merge plus the per-type algorithms, with bitmap ops word-parallel (AND/OR/XOR/NOT on P3 words);
  - C4 from cached `card`;
  - C5/C6: prefix over `card` in O(K), then a popcount scan for bitmaps (O(2^h/w)), with select-in-word by popcount, ctz and broadword;
  - C7 counts runs per container (bitmap runs via XOR with a shifted copy and popcount).
  - Every bound is met exactly.
- **Guarantees:** G1 and G2 are algorithmic.
- **Grade:** E / E.

## V5-C6 Page-mapped FTL — Z
- **Requirements:** out-of-place writes under NAND program and erase rules, greedy GC, rebuilding the map from an OOB scan after a crash, G1–G4, C1–C3.
- **A1:** the NAND constraints are media semantics, the OOB-seq scan is a recovery procedure, and G2–G4 and C3 are crash requirements. Without them, `write` and `read` reduce to a map from lpn to value, and GC has no reason to exist.
- **Grade:** Z.
- *Pre-amendment, E/E was available:* a P3 device image with one transaction per program or erase, whose atomicity matches the item's.

## V5-C7 Extendible hashing — E / E
- **Requirements:** lookup with 1 bucket read; insert with cascaded splits, `s ≤ W − l_0`, ≤ 2s+1 bucket writes, O(2^d) per doubling; delete with merges and halving; I1–I5, G1.
- **Layout:**
  - directory: P3 array of 2^d bucket ids;
  - buckets: P3 array of fixed-size bucket records (l, pattern, count, b keys), one record standing for one device page;
  - free list of bucket ids in P3.
- **Costs:**
  - lookup: hash, then 1 directory word, then 1 bucket record read, O(b) = 1 page;
  - doubling is a bulk copy of 2^d words; halving truncates;
  - split and merge read and write whole bucket records with exactly the counts of C2 and C3; repointing touches 2^(d−l) entries, which is within the O(2^d) directory allowance.
- **Guarantees:** I1–I5 and G1 hold by the algorithm.
- **FDB:** doubling at d ≈ 20 writes 8 MB in one transaction. This bites near the limit; the directory is memory-resident in the spec, so it could live in layer RAM instead.
- **Grade:** E / E.

## V5-C8 Wavelet tree — E / E
- **Requirements:** access, rank_c, select_c, range_count with ≤ lg σ (or 4 lg σ) O(1) binary rank or select; space n lg σ + o(n lg σ) bits; build O(n lg σ).
- **Layout:** level-wise concatenated bitvectors, one packed P3 array per level, plus Jacobson/Clark directories in P3: superblock and block popcount counts, and select samples with a broadword in-word select. Node boundaries come from ranks and a per-level count of zeros.
- **Costs:**
  - binary rank is two directory reads plus one masked popcount, O(1);
  - binary select is Clark's structure, O(1) worst case and deterministic, using popcount, ctz and in-word select over 64-bit words;
  - query counts are as in the reference;
  - space is n lg σ bits packed 64 per word plus o(n lg σ) directories;
  - build is O(n lg σ) by stable partition per level.
- **FDB:** building over a large n exceeds one transaction. The structure is static, so the build can be chunked before first query.
- **Grade:** E / E.

## V5-C9 Fully persistent array (path copying, release) — E / E
- **Requirements:** get in ≤ lg n + 1 visits; set allocates exactly depth(i)+1 nodes; release O(1+f) with exact reclamation (G4); sharing as identity (G3); space C4.
- **Layout:** node store as P3 arrays `left`, `right`, `val`, `rc` (reference count) plus a free list; version table as P3 arrays `root[vid]` and `live[vid]`. Node identity is the array index, so sharing is real, not copied.
- **Costs:**
  - get: lg n + 1 word-indexed visits;
  - set: depth+1 allocations from the free list, O(lg n), incrementing `rc` of the shared siblings;
  - release: decrement, then free recursively at rc = 0, O(1+f);
  - space is node-count × 4 words, so C4 holds up to a constant factor.
- **FDB:** a release freeing more than about 10^5 nodes exceeds 10 MB in one transaction. G4 requires space to be exact when release returns, so this bites.
- **Grade:** E / E.

## V5-C10 Segment tree with lazy propagation — E / E
- **Layout:** P3 arrays `sum`, `min`, `lazy`, heap-indexed, of size 2^(lg n+1) − 1.
- **Costs:** the textbook recursion, ≤ 4 lg n + 1 visits, each O(1) word ops. Space meets C2 exactly.
- **Guarantees:** G1 and I1 are algorithmic.
- **Grade:** E / E.

## V5-C11 Transactional outbox, broker, idempotent consumer — E / E
- **Core kept:** atomic business change plus outbox row (G1); relay in id order; broker log; dedup-by-id consumption with projection `[1..j]` (G3, G4); eventual completeness (G2) under fair scheduling; ownership rule (c); C2, C3.
- **Dropped:** relay and consumer crash steps and the duplicate bound C1, which only arises from crashes.
- **Layout:**
  - A: P1 prefix `A/biz/<i>`, P3 array `A.sent[]` over dense ids, P3 word `A.committed`;
  - broker: P2 log `broker` plus a P3 word `broker.offset`;
  - C: P3 bitmap `C.processed` over dense ids (ids are dense, assigned in commit order) and P2 log `C.projection`.
- **Costs:**
  - A.commit is one transaction, O(1) plus payload;
  - relay batch: 1 query (scan `sent` from a cursor, O(k)), k appends, 1 mark transaction (C2);
  - C.process is one transaction with an O(1) bitmap test and set plus one append (C3; this deterministic test replaces the expected O(1) index);
  - ack is 1 word write.
- **Guarantees:** G1–G4 and I1–I2 are achievable as written.
  - Rule (c) is enforced by layers: A's, the broker's and C's code each touch only their own prefix. T3's cross-owner transactions are deliberately not used, so the pattern stays faithful.
  - Trusted layer: yes. T3 has no owner registration.
- **Grade:** E / E.

## V5-C12 Orchestrated saga over two owners — E / E
- **Reading:**
  - the unreliable network (drop, duplicate, reorder) is the environment adversary, modelled as data, not a guarantee T3 must provide;
  - the timeout is a nondeterministic transition, because the item abstracts it from real time.
  - So the core is not distribution in T3's sense: no replication, no consensus.
- **Dropped:** orchestrator crash (durable log survival). The item itself reduces it to message loss plus re-send, which is kept.
- **Layout:**
  - Inventory: P3 words `stock`; radix-trie sets in P3 keyed by saga id for `res`, `invdone`, `marker`;
  - Payment: `bal`, `charges`, `paydone`, laid out the same way;
  - orchestrator: radix-trie map saga → state;
  - network: P1 multiset `net/<msgid>`.
  - Each handler is one T3 transaction confined to its owner's region.
- **Costs:**
  - C1 counts are as in the protocol;
  - C2: each duplicate delivery is one transaction with O(1) worst-case trie lookups, a deterministic substitute for the expected O(1);
  - C3: O(σ_n) entries.
- **Guarantees:** G1–G6 come from the handlers as specified; the marker covers G3. Rule (c) is enforced by layers (trusted: yes), and communication is only via `net/`.
- **Alternative reading:** a mapper who reads "saga ⇒ distributed protocol" would grade O. I do not, because the item asks only for local atomic handlers plus an abstract network.
- **Grade:** E / E.

## V5-I1 Gap-bounded coverage set — E / E
- **Requirements:**
  - add, remove, move (atomic, not decomposable) and is_removable in O(log n);
  - redundant_count and max_gap in O(1); members O(n); space O(n);
  - incremental `red` via the locality lemma.
- **Layout:** in P3, a red-black tree over P with pred/succ links; a second balanced tree over the gap multiset with a cached max word; a cached `red` word.
- **Costs:**
  - each op is O(log n) of tree work plus re-evaluating ≤ 6 points in O(1) each;
  - move checks cov((P∖{x})∪{y}) locally (new neighbours of y, old neighbours of x, min and max) before mutating, so it is atomic;
  - max_gap and redundant_count read cached words, O(1); members is an in-order walk, O(n).
  - A P1 variant (ordered keys `pos/<x>`, `gap/<g>/<p>`) is O(log n_total) and also lenient E.
- **Grade:** E / E.

## V5-I2 Rollback-evident stamped map — Z
- **Requirements:** stamps that validate DURABLE, VOLATILE or LOST across crashes that lose a suffix of acknowledged writes; epochs; fork table; sync and flush; recovery costs.
- **A1:** every distinguishing requirement concerns crash loss, durability or recovery. Without crashes, `F` stays empty, nothing is LOST, and the item is a map with a version counter.
- **Grade:** Z.
- *Pre-amendment, E/E was available:* volatile tail in layer RAM, durable prefix in a P2 log, F in a P3 array.

## V5-I3 Burn-on-open envelope store — E / E
- **Core kept:**
  - seal, open (at most one PAYLOAD; terminal states with fixed info), destroy;
  - pure observers including fingerprints and same_content;
  - I1–I7 apart from their crash clauses;
  - costs.
- **Dropped:** "one atomic durable block write per op" and the crash-before-mark and crash-after-mark cases.
- **Layout:**
  - P3 arrays indexed by dense id: `status`, `fp`, `info_t`, `info_reader`;
  - payloads in a P3 array of fixed-size payload slots (payload size is a declared constant);
  - `t` and `next_id` as P3 words.
  - `fp` is a deterministic hash computed by the layer in O(1) per constant-size payload; it uses no secret.
- **Costs:**
  - seal is O(1), one slot write;
  - open of a SEALED envelope is one transaction: read the slot, zero it, set status and info, return the payload. That is O(1), 1 slot read and 1 write;
  - open of a non-SEALED envelope and all observers are O(1) table reads.
- **Guarantees:** I3 burn is a zeroing overwrite in the same transaction. Physical remanence is abstracted by the item, so T3's MVCC history is not a concern under A1. At-most-once delivery holds because the status is checked and set in one serializable transaction.
- **Grade:** E / E.

## V5-I4 Refit-continuity assemblies — E / E
- **Layout:**
  - P3 arrays indexed by dense asset id: `slots[k·a+i]`, `base[k·a+i]`, a retained bit per slot, a retained counter, `status`, `pred`, `succ`, `chain`;
  - `chains[]` in P3;
  - `loc` as a P3 red-black tree over serials, or P1 keys `loc/<s>` (O(log S)).
- **Costs:**
  - KEPT refit: c slot updates with bit and counter maintenance, O(c), plus c `loc` updates for each of the new and removed parts, O(c log S);
  - REMINTED adds an O(k) copy into the new id;
  - commission and decommission O(k log S); certify O(k), resetting bits and counter;
  - current O(1) via `chains[chain[a]]`; lineage walks `pred`, O(output).
  - All bounds are met exactly.
- **Guarantees:** I1–I4 are layer-maintained.
- **Grade:** E / E.

## V5-I5 Coupled lending token buckets (composition) — E / E
- **Layout:**
  - P3 words in three owner regions: A `{a}`, B `{b, β}`, desk `{h, d, β_lb}`;
  - ghost counters are proof-level, or optional words.
- **Costs:** every operation is a fixed number of word ops in one transaction, O(1). `borrow` atomically touches B's `b` and the desk, which T3's cross-key transactions give directly.
- **Guarantees:**
  - I1–I4 are arithmetic. F1–F5 are layer frames: OA's code never writes `β`, OB's never writes `a`, and only `borrow` decrements `b`, after checking the offer.
  - Rule (c): separate registration is layer-enforced, trusted yes.
- **Grade:** E / E.

## V5-I6 Cross-owner pinned catalog references (composition) — E / E
- **Core kept:** catalog versions; a pin registry guarding retire_version and retire_entry; X documents whose refs are always backed by pins (I1–I4); I6 ownership frame; reconcile; costs.
- **Dropped:** crash between X's two writes, crash during delete_doc unpins or reconcile, and the crash clause of I5. Without crashes, pins = refs always.
- **Layout:**
  - Y: P3 status and latest tables per entry; a P3 per-version pin-counter array addressed through the memory-resident (e, v) → slot index, a radix trie; per-version content slots; the pin registry as a packed P3 array of triples, with a tombstone on unpin;
  - X: document records in P3 (≤ R refs per record), each ref storing the slot of its pin.
- **Costs:**
  - add_ref is O(1): status check, append pin, bump counter, write the doc record;
  - drop_ref: rewrite the doc and tombstone the stored pin slot, O(1);
  - delete_doc: 1 X write and ≤ R unpins;
  - retire: O(1) counter checks;
  - resolve: 1 content read;
  - reconcile: D doc reads, a scan of ⌈P/B⌉ registry blocks, a balanced set of refs in RAM, O(D + P log P); compaction is also done here.
- **Guarantees:** I1–I4 and I6 are layer-maintained. Y's code has no path that writes pins or X records (trusted: yes).
- **Grade:** E / E.

## V5-I7 Unit-marked co-owned register — E / E
- **Layout:**
  - P3 arrays: `owner[u]`; each holder has a doubly linked unit list (`next`, `prev`, `head[h]`);
  - `marks(u)`: a per-unit red-black tree in P3 over proposal ids;
  - proposal table as P3 arrays (proposer, expected, new, status, weight), with `v` and `next_pid` as words.
- **Costs:**
  - transfer is an O(1) unlink and relink, leaving marks untouched (I4);
  - approve and revoke: walk u_h units, doing an O(log Q) tree insert or delete each, and changing `weight` only on an actual change. The threshold test and CAS are O(1);
  - propose, withdraw and weight are O(1).
  - All bounds are met exactly.
- **Guarantees:** I1–I6 hold by construction. I5 follows from the majority threshold.
- **Grade:** E / E.

## V5-I8 Lead-locked ascending bid book — E / E
- **Layout:** a doubly linked list in P3 (`next`, `prev`, `amt`, `bidder`, `tail`), a handle array `node_of[x]` of size M, and words `now`, `closed`, `winner`, `led_since`.
- **Costs:**
  - place: unlink the old bid via its handle and append at the tail, O(1);
  - retract: O(1) unlink, with lead fall-back to the new tail;
  - the observers read the tail.
  - No priority queue is used (PO-6). Space is O(M + n).
- **Guarantees:** I1–I5 by the algorithm. Refusals check before mutating.
- **Grade:** E / E.

---

**Totals (batch D, 20 items):**
- **Lenient:** E 16, C 0, G 0, O 0, X 0, Z 4 (V5-C1, V5-C2, V5-C6, V5-I2).
- **Strict:** E 16, C 0, G 0, O 0, X 0, Z 4.
