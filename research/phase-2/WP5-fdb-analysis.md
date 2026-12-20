# WP5: FoundationDB's ordered transactional KV, classified by the phase-2 taxonomy

*Written 2026-12-20 by the WP5 analyst. Inputs: `research/phase-2/DIRECTIVE.md`, `research/phase-2/README.md`, `research/hypotheses/H-021-fdb-core-plus-essences.md`, `validation/results/H021/batch-A.md` … `batch-D.md`. Challenge texts under `validation/disclosed/` were consulted for V4-C4, V3-C10, V3-I1, V5-C4, V5-I2, V5-I3 and V5-I4. No other result, finding, review or report file was read. No Lean was run.*

Labels: **[Emp]** counted from the batch files; **[IA]** informal argument; **[Lit]** literature or general knowledge of FoundationDB, not checked against a source in this repository.

Notation:
- **B** is the H-021 base: an ordered byte-string KV, strictly serializable optimistic transactions, read-your-writes, and the limits 10 KB key, 100 KB value, 10 MB per transaction, 5 s per transaction.
- In phase 2, B also carries **durability**. An acknowledged commit survives the failures that the store's fault model covers, and recovery yields the state after a committed prefix. This is what real FoundationDB gives [Lit]: a commit is acknowledged only after it is made durable on the transaction logs at the configured replication, and recovery advances to a version above every acknowledged commit.
- The proposed essences are abbreviated:
  - **M**: commutative merge, or atomic add / min / max / bitwise;
  - **G+**: guarded add;
  - **S**: commit stamp;
  - **D**: dense sequence stamp;
  - **P**: pinned snapshot;
  - **F**: server-side pointer chase (FOLLOW);
  - **Clk**: clock;
  - **Coin**: randomness.

---

## 0. Rulings on the points where the mapper batches disagree

Each ruling is one stated rule, applied everywhere below.

**R-1. Dense identifiers.**
- *When density is required.* Density is required by a specification exactly when it is **observable**:
  - a returned id or offset whose value is specified, such as "next", "+1", or consecutive offsets;
  - a boundary observer such as `Fail:Unknown` / `UNKNOWN` for `n ≥ next_id`;
  - an invariant like "zxid increases by exactly 1 per mutation".
- *Density is never relaxed.* Where it is only a RAM costing device ("dense, array-indexed"), it is not required: any unique keys will do in an ordered KV.
- *The conflict it causes is avoidable.* Density does **not** make the abort conflict between concurrent allocators *required*. Every commit order of two allocations yields a legal outcome; the two outcomes differ only in which caller gets which number. B aborts one of them only because B forces the client to read the counter before commit.
- *So the limitation is computational.* It is a throughput limit (§2), and a server-side sequencer removes the aborts. What remains is inherent: one serialization point per sequence.
- *Applied to the batches.*
  - Batch B's V3-I1 ruling, that the conflict on `meta.nx` is required, is **overruled**. Density is required (`Fail:Unknown` makes it observable), but the conflict is avoidable.
  - Batches C and D's dense rulings (V4-C1, V4-C3, V5-C4, V5-I3, V5-I4) are **upheld**. In V5-I3 and V5-I4 density is observable (I1 "ids `1..next_id-1` all exist", and `UNKNOWN`); I checked the challenge text.

**R-2. Read-only transactions that never commit.**
- *What such a transaction is.* A transaction that only reads and is never committed:
  - reads a consistent snapshot at its read version;
  - aborts nobody;
  - is itself serializable at that version.
- *Strict serializability.* It is strictly serializable if its read version is obtained after the operation is invoked. FoundationDB's GRV returns a version at least as new as every commit acknowledged before the request [Lit].
- *The window.* It is bounded by the MVCC window (5 s), which is an implementation limit (§1, P).
- *What it does not replace.* It is **not** a substitute for a non-conflicting read *inside a write transaction*, except when the write's correctness is stable under later commits: a monotone or stable decision. Batch examples are the R-tree descent (C7), the reclaim decision (PB2-4) and compaction (P-A3). Otherwise the conflict is required.
- *Applied to the batches.* All four batches assumed the first part, and that is upheld [Emp]. FoundationDB's in-transaction "snapshot reads" [Lit] add exactly one thing: atomicity with the same transaction's writes for reads whose staleness is acceptable. That is a conflict-footprint refinement, so it is a computational matter, not an operational one.

**R-3. Bucket-local conflicts.**
- *What passes (c).* Consider a conflict confined to one bounded-size locality unit (bucket, page, container, tree node) that the natural RAM design must also latch. If unrelated operations collide there with probability O(1/#units) under uniform load, it is **not an avoidable hot spot**. It passes (c), recorded as computational contention under skew.
- *What fails (c).* Only conflicts on a key shared by an unbounded number of unrelated operations fail (c): global counters, roots, tails, popular shared nodes.
- *Applied to the batches.*
  - **V5-C7** (extendible hashing; batch D itself says "only locally … about 1/#buckets") and **V5-C5** (Roaring; the count is per container, and a container is bounded by 2^16 values and is the natural unit of mutation) are regraded **E**.
  - Batch B's V3-C2 same-bucket ruling is upheld.

**R-4. Uniqueness versus commit order.**
- Unique identifiers that need not follow commit order come from environment inputs (a per-operation random value or a client identity), by R-5. No essence is needed for them.
- S is needed only where **commit-order monotonicity** is observable.
- This removes S from the following uses [IA]:
  - C9 occurrence ids;
  - V4-C10 list ids;
  - V5-C9 version ids;
  - V5-I7 proposal ids.

**R-5. Time, coins and secrets are inputs.**
- A memory machine `(S, Op, step, obs)` (WP1) takes them as operation arguments. Batch examples:
  - V4-I4 "time is an input, not a clock";
  - C3's caller-supplied seed;
  - PB2-5's client-side signing.
- They are therefore not limitations of a store. G items are classified **environmental**, not as one of the four classes.

**R-6. Hot spots.**
- An avoidable hot spot on a correct, strictly serializable store is **computational** (conflicts limit throughput).
- The exception is a specification that states non-conflict or concurrent progress as an obligation. Then failing to provide it is **operational** (concurrency semantics).
- Only two items state such an obligation [Emp, from challenge text]:
  - **V4-C4**, obligation 2: "Concurrent versionstamped appends never conflict".
  - **V3-C10**: "Lock-freedom: in any infinite execution, infinitely many operations complete."
- B meets V3-C10's obligation at transaction granularity [IA]. Under optimistic validation a transaction aborts only if a conflicting transaction committed after its read version, so every abort witnesses a commit. A client that stalls or crashes mid-transaction holds no lock. That is lock-freedom, but not wait-freedom.

---

## 1. Classification of every C, G and O item

Counts [Emp]:
- across the four batches: C 37 (A 14, B 7, C 5, D 11), G 2, O 4;
- E 26, X 8 and Z 13 make up the other 47 of the 90 items.

Column "Need" gives the essence needed after the rulings in §0. "M(sl)" means the semilattice instances (min, max, or).

### 1.1 C items

| Id | Mapper grade / essence | Class (after rulings) | Need | Argument |
|---|---|---|---|---|
| C1 | C(c) STAMP | computational | S | Transaction time must follow commit order. A shared `now` counter serializes unrelated asserts, and the spec does not order them. |
| C3 | C(c) MERGE | computational | M | Commuting counter updates abort each other. |
| C4 | C(c) MERGE | computational | M | Per-dimension counts. |
| C7 | C(c) MERGE | computational | M(sl) | MBR enlargement is a max/min, which is a semilattice join. Restoring minimality after deletes is a background job (residual, not graded). |
| C9 | C(c) STAMP, MERGE | computational | M | Occurrence ids need only uniqueness (R-4). `size` is a counter. |
| BI-1 | C(b) FOLLOW | computational (round trips) | (F) | The O(log² n) dependent depth is the natural RAM design's own critical path. A client–server store charges one round trip per dependent step. |
| BI-2 | C(d) none | **implementation** | — | The size and time limits block an atomic Θ(affected) re-identification. Fix, keeping (c): tag each link's writes with a per-link id, made visible by one small commit of that link's status key; readers check status (batched; this is the PostgreSQL xact-status pattern of V4-C1). Disjoint links touch disjoint keys; overlapping links conflict, as required. This is WP5's "indirection plus one small commit". |
| P-A2 | C(c) STAMP | computational | S | `commit_ts` must follow commit order. With durability back, "ts monotone across restart" is met: versions stay monotone across recovery [Lit]. |
| P-A3 | C(c) dense STAMP | computational | D | Consecutive offsets are observable (L4, "no gaps"). R-1. |
| P-A4 | C(c) MERGE | computational | M | Space-accounting counters. |
| P-A5 | C(c) dense STAMP | computational | D | Leaf index `i` is dense by definition. |
| PB2-2 | C(c) MERGE | computational | M | `U` total. |
| PB2-4 | C(c) MERGE | computational | M | Reference-count increments; the sweeper's read of a zero count is a required race. |
| PB2-6 | C(c) MERGE | computational | M | Modular add into an additive fingerprint (an abelian group). |
| V3-C2 | C(c) ATOMIC-ADD | computational | M | The `load` counter. The bucket conflict passes (R-3). |
| V3-C3 | C(c) none small | computational, **residual** | — | Cached aggregates over a non-commutative monoid along a top-tree path. Each parent is recomputed as `f(children)`, a multi-key function, not a single-key monoid action. |
| V3-C5 | C(c,d) COMMIT-STAMP, PINNED | computational (c) + implementation (d) | S | (c) Merge operands are blind writes under stamped keys; the compactor bounds its range at its read version. (d) The long iterator is the 5 s window. With S, a layered MVCC (stamped versions plus an interval-stabbing index for range tombstones, as in C1's layout) gives O(log U) extra keys per read [IA]. So P is not needed. |
| V3-I1 | C(c) ATOMIC-ADD | computational | D, M | Ids are dense and observable (`Fail:Unknown`); R-1 overrules "required". `live` and the adjustment cells are counters. |
| V3-I5 | C(c) ATOMIC-ADD; residual | computational (+ residual) | M | `ncells`, and cell values when M is a group. For a non-invertible M: residual, as in V3-C3. |
| V3-I6 | C(c) ATOMIC-ADD | computational | M | Radix-trie counters. |
| V3-I7 | C(c) ATOMIC-ADD | computational | M | `nclasses`. |
| V4-C1 | C(c) seq stamp | computational | D (+S) | "Next xid" is dense in the specified examples. Visibility uses commit order. |
| V4-C3 | C(c) seq stamp | computational | D | Partition offsets are consecutive positions (markers take offsets). |
| V4-C4 | C(c) commit stamp | **operational (by spec)** | S | Obligation 2 demands non-conflict outright (R-6). This is circular: the item *is* FoundationDB's versionstamp. `commit_unknown_result` is handled by a guard key, which is plain B. |
| V4-I1 | C(c) atomic add | computational | M | `size`. |
| V4-I8 | C(c) atomic add | computational | M | Counts. `version` is observed only through equality, so a blind S stamp or M works. |
| V5-C3 | C(c) commit-stamp | computational | S | Block numbers are unique and increase in commit order. |
| V5-C4 | C(c) sequence-stamp | computational | D | zxid (I7, "+1 exactly") and per-parent `cversion`. Watches: an idle waiter polls, which is computational and is the role of FoundationDB watches [Lit]. |
| V5-C5 | C(c) guarded-add | → **E** by R-3 | — | Container-local conflicts. |
| V5-C7 | C(c) guarded-add | → **E** by R-3 | — | Bucket-local conflicts. |
| V5-C9 | C(c) stamp, add, guarded | computational | M (+G+) | Version ids need only uniqueness (R-4). Increments and `SPACE` are M. A release decrement must detect zero to cascade; on popular shared nodes that read is a hot spot. G+ or weighted reference counting [Lit] would remove it. |
| V5-C10 | C(c) add; min none | computational (+ residual) | M | Sum via Fenwick arrays with M. Min: `min(left+lazy, right+lazy)` is a multi-key recomputation, the same residual as V3-C3. |
| V5-I1 | C(c) atomic-add | computational | M | `RED`. |
| V5-I3 | C(c) seq-stamp, add | computational | D, M | Ids and the logical clock `t` are both dense and observable. `CNT/*` are counters. |
| V5-I4 | C(c) seq-stamp | computational | D | Dense asset ids, `1, 2, …`. |
| V5-I5 | C(c) guarded-add | computational | (G+) | Bounded counter. Escrow sharding *is* layerable once a random shard choice is an input (R-5). The slow path reads all shards near the bound, where operations no longer commute. That is the V5-C12 saga design, which batch D graded E [IA]. |
| V5-I7 | C(c) commit-stamp, guarded | computational | (G+) | Proposal ids need only uniqueness (R-4). Threshold approvals are a bounded counter: layerable escrow as in V5-I5. |

Tally of C items [Emp, from the table]:

| Class | Count | Items |
|---|---|---|
| Regraded E (R-3) | 2 | V5-C5, V5-C7 |
| Implementation | 1 | BI-2 |
| Implementation part only | (1) | V3-C5 (d) |
| Operational, by spec | 1 | V4-C4 |
| Computational | 33 | the rest |
| Representational | 0 | — |

- No item is **representational** [IA]. Every batch exhibits a layout that stores the full state and answers every observation. The mapper failures are all about conflicts, round trips or limits, never about what can be stored.
- Four items keep a **residual**: a computational gap that no single-key essence closes. They are V3-C3, V3-I5 (non-invertible M), V5-C10 (min) and C7 (minimality). All four maintain a derived aggregate over a non-commutative or non-invertible combine across several keys.

### 1.2 G items

| Id | Need | Class | Argument |
|---|---|---|---|
| V3-C12 leases + fencing | Clk | environmental (R-5) | The safety part, fencing, is plain B (a compare on one key). Lease expiry needs elapsed real time with a drift bound, which is a property of the environment's clocks. Given `now` as an input with bound ρ, it is E on B. |
| V4-C10 skip list | Coin; M | environmental + computational | Coins against an oblivious adversary are inputs. Client-drawn coins stored in B are hidden from an oblivious adversary. The span hot spot needs M. |

### 1.3 O items

| Id | Class | Argument |
|---|---|---|
| C2 RGA | **operational, distribution** (outside any single store) | The core is accepting writes at replicas that cannot communicate, then converging. No strictly serializable store can accept conflicting writes on both sides of a partition (CAP [Lit]), so no store essence fixes it. Each replica's state is representable in B, and merge is a semilattice join run by layer code between stores. The 10 KB key limit on path keys is **implementation**, removable by order-maintenance labels. |
| V3-C8 ABD register | **satisfied** | The observable is a linearizable register that survives minority crashes. FoundationDB is itself such a register under its fault model [Lit]. The quorum protocol is a mechanism, not an observable. |
| V3-C9 MV-register | **operational, distribution** | As C2: divergence under partition plus join-semilattice merge. |
| V3-C10 MS queue | **satisfied (operational)**; computational for enqueue | Lock-freedom holds at transaction granularity (R-6). Hazard-pointer reclamation is an implementation detail with no observable, and MVCC garbage collection plays that role. FIFO enqueues conflict on the tail on bare B, which is computational: S removes it. |

### 1.4 Z items, now that durability is back

Phase 2 brings these 13 items back into scope [Emp].

| Id(s) | Verdict on B with durability | Class if not met |
|---|---|---|
| P-B1, V4-C5, V4-C11, V5-C1, V5-C6 | Satisfied. A multi-key atomic durable commit subsumes torn writes, doublewrite, journalling, rename-plus-fsync and FTL mapping updates [Lit]. | — |
| P-B3 | Satisfied. Recovery is internal and idempotent; the recovered state is a committed prefix [Lit]. | — |
| P-B4 | Satisfied. Serializability covers the race. Space exhaustion is a refused commit, which a layer reports. | — |
| P-B2 | Satisfied *within the fault model*: replicated, checksummed storage [Lit]. Corruption of every copy defeats every mechanism (F-010-style). | operational, universal (not specific to FoundationDB) |
| V3-C11, V5-C2 | Satisfied as observables (no acknowledged write lost). Their device-level views can be hosted as modelled state (representational, fine). | — |
| V4-C6, V5-I2 | Satisfied by refinement. Both specify a *weaker* durability (acknowledgement before durability, and evident loss). Immediate durability is one of the allowed behaviours, so on B V5-I2's `validate` never returns `LOST`. What they buy is commit latency, which FoundationDB cannot trade off per transaction. | implementation (latency) |
| PB2-3 | Satisfied given a client-held secret as input (R-5). | environmental |

---

## 2. Requirement table

| # | Requirement (from the directive and the items) | B (FoundationDB core) | Class if not met | Notes |
|---|---|---|---|---|
| Q1 | Represent arbitrary memory-based structures (state as a finite map, pointers as keys) | **Adequate** | — | No representational failure among 90 items [Emp]. WP5's Lean refinement (paged memory on an ordered KV) is the formal check. |
| Q2 | Failure-atomic multi-location update | **Adequate**, within 10 MB / 5 s | implementation | Indirection (shadow, or per-writer status) plus one small commit publishes any size atomically (BI-2, V4-C1, V5-C8) [IA; WP5 Lean target]. |
| Q3 | Isolation | **Adequate**: strict serializability | — | Phantom protection by range conflicts. A limited range read conflicts only up to its last returned key [Lit]. |
| Q4 | Durability of acknowledged operations under partial failure | **Adequate within the fault model** | operational (universal) beyond it | Loss of every replica defeats every mechanism (F-010). `commit_unknown_result` needs idempotency keys, which are layerable (V4-C4 obligation 4). |
| Q5 | Recovery to a committed prefix, with invariants intact | **Adequate** | — | Invariants maintained by every transaction hold after recovery. |
| Q6 | Consistent reads that do not disturb writers | **Adequate** for reads of 5 s or less (R-2) | implementation (window) | Long reads: S plus layered MVCC, O(log U) overhead [IA]. |
| Q7 | Structures larger than RAM; bounded memory | **Adequate** | — | Storage is disk-resident and RAM is a cache [Lit]. Cost is a WP4 question. |
| Q8 | Locality and ordered range access | **Adequate** | implementation (10 KB key, 100 KB value) | Chunking and order-maintenance labels. |
| Q9 | Commuting single-key updates without conflict (counters, sizes, min/max) | **Not met** | computational | 19 C items, plus V4-C10 [Emp, §1.1]. M fixes it. |
| Q10 | Commit-order-monotone identifiers without a hot spot | **Not met** | computational (operational only for V4-C4) | 5 C items (C1, P-A2, V3-C5, V4-C4, V5-C3), plus V3-C10 and the visibility part of V4-C1. S fixes it. |
| Q11 | Observable dense numbering without aborts | **Not met** (B and B+S both fail if the number must be returned at once) | computational | 8 items: P-A3, P-A5, V3-I1, V4-C1, V4-C3, V5-C4, V5-I3, V5-I4 [Emp]. |
| Q12 | Bounded counters, commutative away from the bound | **Met at amortised cost** | computational | Random-shard escrow, with a full read near the bound (R-5). V5-C9's zero-detecting release on popular nodes is the hardest case. |
| Q13 | Derived aggregates over a non-commutative or non-invertible combine, under concurrent updates | **Not met, and not by any small essence** | computational (residual) | V3-C3, V3-I5, V5-C10, C7. It needs server-evaluated multi-key recomputation, which is a materialised view. |
| Q14 | Few dependent round trips for pointer chasing | **Matches the algorithm's dependency depth** | computational (latency) | One item, BI-1. |
| Q15 | Waiting for change (notification) | **Not met** (polling) | computational | V5-C4. Watches fix it [Lit]. Not proposed as an essence by any mapper. |
| Q16 | Unique ids | **Adequate**, given environment randomness or identity (R-4, R-5) | environmental | Without them, deterministic anonymous clients cannot break symmetry [Lit: Angluin 1980]. |
| Q17 | Time, randomness, secrets | Outside the store | environmental | Inputs to operations. |
| Q18 | Write availability under partition; coordination-free replicas | **Not met by any strictly serializable store** | operational (distribution) | C2, V3-C9. Layer semilattice merges across separate stores; this is not a store essence. |
| Q19 | Lock-free progress | **Adequate** at transaction granularity (R-6) | — | Not wait-free. M operations never abort one another. |
| Q20 | Durability traded for latency per transaction | Not offered | implementation | V4-C6, V5-I2 are met by refinement; only latency differs. |

Summary [IA]:
- For **meaning**, B is sufficient on every well-posed item. That covers representational and operational requirements, including durability, atomicity, isolation and recovery.
- Three things fall outside this:
  - distribution (partition availability), which no single store can address;
  - environment inputs (time, coins, secrets);
  - V4-C4, whose specification demands the primitive by name.
- Every other failure is **computational** (Q9–Q15) or **implementation** (Q2, Q6, Q8, Q20).

---

## 3. The essence proposals, merged

| Essence | Merged from | Established structure | Remedies | Reducible? | Real FoundationDB [Lit] |
|---|---|---|---|---|---|
| **M**: commutative merge `atomic(op, k, a)` | A: MERGE; B, C: ATOMIC-ADD; D: E1 | A **commutative monoid action** on values: `op (op v a) b = op (op v b) a`. Add on ℤ/2^64 is an abelian group; min, max, or and and are **semilattices** (idempotent); xor is a group of exponent 2. These are the update algebras of op-based and state-based CRDT counters and registers, but used here inside one serializable store. | computational (Q9) | Not at full cost on B: every client update is get+set. Reducible *in meaning* to S plus a stamped operand log plus compaction. Reads then cost O(uncompacted operands), so M is a cost improvement over S, not new expressiveness [IA]. | **Yes**: atomic ADD, BIT_AND/OR/XOR, MIN, MAX, BYTE_MIN/MAX, APPEND_IF_FITS. They add no read conflict and are applied by storage servers. (COMPARE_AND_CLEAR also exists but is not commutative.) |
| **G+**: guarded add `add_guarded(k, δ, lo, hi)` | D: E2 | The **escrow method** (O'Neil 1986) and the **bounded counter** (Balegas et al. 2015): a commutative action restricted to an invariant-safe region; order matters only at the boundary. | computational (Q12) | Reducible at amortised cost to M plus random-shard escrow plus a read-all slow path near the bound [IA]. In its synchronous form it is an instance of "single-key read-modify-write at commit, with outcome" (see D). | **No.** FoundationDB's atomic ops never fail. A guard needs values on the commit path, but resolvers see only key ranges, so this is an architectural cost [IA]. |
| **S**: commit stamp | A: STAMP (non-dense); B: COMMIT-STAMP; C: Commit stamp; D: E3 | An **order embedding of the serialization order** into a total order: Lamport-style timestamps consistent with commit order, the version order of MVCC. | computational (Q10). Operational only where a spec demands non-conflict (V4-C4). | **No.** The stamp depends on an order fixed only at commit, and M has no output. S is not derivable from B+M [IA]. | **Yes**: versionstamps (8-byte commit version + 2-byte batch order + 2-byte user part), SET_VERSIONSTAMPED_KEY/VALUE, `get_versionstamp`. |
| **D**: dense sequence stamp | A: STAMP (dense variant); C: Sequence stamp; D: E4 | The **rank map** of a well-order (an order isomorphism onto an initial segment of ℕ), i.e. **fetch-and-add evaluated at the serialization point**. Fetch-and-add has consensus number 2 [Lit: Herlihy 1991]; the store's serializability already supplies the rest. | computational (Q11) | Reducible in meaning to S plus rank: `rank(s) = #{stamps ≤ s}`, kept by a single background densifier. But then the dense number is available only *after* commit, which breaks synchronous return. Synchronously it is **M with an output**. Outputs make operations non-commuting as observations, but every order is legal, so the store can evaluate them in commit order without aborts [IA]. | **No.** Versionstamps are unique and monotone but not dense. |
| **P**: pinned snapshot | B: PINNED-SNAPSHOT | **MVCC snapshot** reads at a fixed version (multiversion serializability, Bernstein–Goodman). | **implementation** (Q6: the 5 s window) | Yes: S plus layered versioned keys plus an interval index for range tombstones, O(log U) overhead (V3-C5) [IA]. | Partly: snapshot reads at a read version within the 5 s MVCC window; in-transaction snapshot (non-conflicting) reads. No long-lived client pins. |
| **F**: server-side pointer chase | A: FOLLOW | Iterated function application (path traversal, pointer jumping). | computational (Q14, latency) | Not on B: each hop is a dependent round trip. It fails H-021's own generality test, needed by 1 item [Emp]. | Partly: `getMappedRange` (7.1+, one index→record hop, server-side) [Lit, moderate confidence]. |
| **Clk** | B: CLOCK | Real time with a drift bound. | environmental (R-5) | Not a store primitive. | No clock guarantee. Versions advance at about 10^6 per second of wall time, but loosely and without a bound [Lit]. |
| **Coin** | C: Randomness | Independent random bits (oblivious adversary). | environmental (R-5) | Not a store primitive. | No. |
| *(residual)* general merge operator | B: Residual; D: V5-C10 min | Maintaining a monoid homomorphism over a tree, i.e. a materialised view; multi-key. | computational (Q13) | Not small. | No. RocksDB's associative single-key merge operator [Lit] is the nearest relative and does not cover multi-key recomputation. |

Cross-cutting observations:

- **One generic primitive underlies M, G+ and D** [IA]: a single-key function `f : V × A → V × Out`, evaluated by the store at the serialization point, with `Out` optionally substituted into the same transaction's writes and returned.
  - M is the case `Out = unit` with `f` commutative. Only this case can be applied blindly and off the commit path. That is why it is cheap in FoundationDB: storage servers apply it after commit.
  - D is `f(v) = (v+1, v+1)`.
  - G+ is `f(v, δ) = if lo ≤ v+δ ≤ hi then (v+δ, ok) else (v, abort)`.
  - S is the special case where `v` is the commit-version counter that the store already maintains, so it is free.
- **Durability interaction.**
  - After `commit_unknown_result`, a retried *semilattice* M (min, max, or) is safe because it is idempotent.
  - A retried *add* or D double-applies unless an idempotency key guards it. The guard is a per-request key, so it introduces no hot spot.
  - S and D stay monotone across recovery because recovery only advances versions [Lit].
- **Relation to H-021's P-1 rediscovery prediction.** The merged set contains close equivalents of atomic mutations (M) and versionstamps (S), and a long form of snapshot reads (P). No mapper proposed watches; V5-C4 notes polling. The predicted order-statistic aggregate did not appear as an essence; the mappers built it from M on fixed-shape count tries (V3-I6, V4-I8) [Emp]. FoundationDB lacks D [Lit]. The paused audit should report P-1 itself.

---

## 4. Recommendation for WP6

**Strict reading of the README's admission rule.** The rule is: "a genuine foundational deficiency that is operational, not implementation-level". Under it, **no essence is admitted**.
- Every proposal remedies a computational deficiency (M, G+, S, D, F), an implementation one (P), or an environmental need (Clk, Coin).
- The only operational case, V4-C4, is FoundationDB's own versionstamp specification restated, so it is circular.
- B, carrying durability, is sufficient for meaning on every well-posed item. Distribution and environment inputs lie outside any store.

**Recommended smallest family: B + {M, S}, admitted explicitly as *cost* essences and labelled computational.**
1. **Use.** They remove the dominant measured cost failures:
   - M is needed by 19 C items plus V4-C10;
   - S is needed by 5 C items plus V3-C10 [Emp, §1.1].
2. **Established structures.** Each is a textbook structure: a commutative monoid / semilattice action, and an order embedding of the commit order.
3. **Independence.** S does not follow from B+M, and M does not follow from B+S at equal read cost.
4. **Existing practice.** Both already exist in FoundationDB, which supports their smallness and implementability [Lit].
5. **Neither changes meaning.** Both refine plain read-modify-write in observable outcomes. They change only the abort set. WP6 should prove this, so that the family's admission does not contradict "B suffices for meaning".

**Not admitted:**
- **D**: an instance of "M with output". It is computational only, and an inherently sequential point per counter remains. Record it as the one cost gap FoundationDB has: 8 items.
- **G+**: reducible to M plus random-shard escrow at amortised cost.
- **P**: an implementation limit, reducible to S.
- **F**: 1 item, latency only.
- **Clk and Coin**: inputs.
- **The residual merge operator**: not small.

### What to formalise in Lean (statement level)

**For B, so that "B suffices for meaning" is a theorem and not only a tally:**
- **L-B1** (WP5's planned theorem): indirection plus one small commit publishes a state of any size atomically. Readers see either the old or the new state, and every stage transaction stays under a size bound. This makes the 10 MB / 5 s limits implementation-class.
- **L-B2**: a read-only transaction at read version `r` returns the state after the committed prefix up to `r`, and never causes an abort (R-2).
- **L-B3**: optimistic validation is lock-free. If a transaction aborts, some conflicting transaction committed after its read version (R-6).
- **L-B4**: per-writer status indirection (BI-2). Writes tagged with an id become visible iff that id's status key commits. Writers with disjoint footprints have disjoint write and read sets, so they never conflict.

**For M (commutative monoid action `act : V → A → V`):**
- **L-M1**: if `act (act v a) b = act (act v b) a` for all `a, b`, then `l₁ ~ l₂` (`List.Perm`) implies `l₁.foldl act v = l₂.foldl act v`.
- **L-M2**: commutative updates commute under any serialization. In a transaction model where a blind M-update registers no read, any set of committed transactions whose only shared key is M-updated gives the same final state in every serial order. Validation therefore needs no conflict between them.
- **L-M3 (transparency)**: replacing M by `get`+`set` in the same transaction gives the same committed state for every committed schedule. Only the set of aborted schedules grows. M changes cost, not meaning.
- **L-M4 (durability)**: if `act` is idempotent (`act (act v a) a = act v a`, the semilattice case), re-applying after an unknown commit outcome is harmless. A counterexample shows this fails for add on ℕ.
- **L-M5 (boundary of M)**: fetch-and-add (with output) does not commute observationally; give a two-operation counterexample. This is why D is not an instance of plain M.

**For S (stamp `σ : committed txns → T`, `T` a linear order):**
- **L-S1**: σ is injective and strictly monotone in commit order.
- **L-S2**: stamped writes from distinct committed transactions never collide on a key, so they never conflict with each other.
- **L-S3 (snapshot by stamp)**: in a layered MVCC, reading "the latest version with stamp ≤ s" for every key yields the state after the committed prefix ending at stamp s. This ties S to WP3's committed-prefix contract and gives the reduction of P.
- **L-S4 (density gap)**: σ need not be dense, and `rank(s) = #{s' ≤ s}` is a dense, order-preserving renumbering. It is computable only after the prefix up to `s` is known, which formally separates D from S.

---

## 5. Limits of this analysis

- **Desk classification, informal.** Every class assignment is [IA] over the mappers' layouts. It inherits their judgements of "natural design", apart from the six rulings in §0.
- **[Lit] claims about FoundationDB are from general knowledge** and were not checked against its documentation in this session. These are the atomic-op list, versionstamp layout, GRV guarantee, durability at acknowledgement, `getMappedRange` and watches. `getMappedRange` and automatic idempotency ids are the least certain.
- **R-4 and R-5 change the H-021 frame.** Treating randomness and client identity as inputs departs from batch D's assumption that B has neither. Under the original frame, S (or G+) would also be needed for uniqueness-only ids: C9, V4-C10, V5-C9, V5-I7, and escrow shard choice in V5-I5 and V5-I7.
- **Rulings that move items.** R-3 moves two items to E (V5-C5, V5-C7). A stricter reader who counts container-level contention in Roaring as a hot spot would restore V5-C5 to C(c) with need M or G+.
- **The paused H-021 audit's decision-rule tallies are not computed here.** The rulings above are its inputs.
