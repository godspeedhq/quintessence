# H-021 mapper output, batch A

- Batch: A (round 1 and round 2), 30 items.
- Items: C1–C9; BI-1..BI-6; P-A1..P-A5, P-B1..P-B4; PB2-1..PB2-6.
- Files read (only these, plus the mapper brief):
  - validation/disclosed/withheld/challenges-v1.md
  - validation/disclosed/blind-invention/inventions-v1.md (its B1–B6 are graded here as BI-1..BI-6)
  - validation/disclosed/withheld/challenges-v2-persistence.md
  - validation/disclosed/blind-invention/inventions-v2-persistence.md (its B2-1..B2-6 are graded here as PB2-1..PB2-6)
- Not read: research/, validation/results/ (including the other batch files), foundations/, formal/, and the sealed folder.
- Date: 2026-12-20.

Conventions used throughout:
- `n` is the structure's size.
- "Stale read" means reads done in a separate read-only B transaction that is never committed. It returns a consistent snapshot as of its read version and cannot make any writer abort. So B already serves readers that tolerate stale data, and no item below needs a separate "read without conflict" essence.
- Crash, torn-write, corruption, fsync and recovery clauses are dropped wherever they appear. They are listed in the Dropped column.
- Cryptographic hashes are deterministic functions. They are not secrets, so using them is not a G need.

## Summary table

| Id | Name | Grade | Fails | Essence(s) | Single writer? | Dropped |
|---|---|---|---|---|---|---|
| C1 | Bitemporal relation | C(c) | c | STAMP | no | — |
| C2 | RGA sequence CRDT | O | — | — | no | — |
| C3 | Count-Min sketch | C(c) | c | MERGE | no | counter-overflow reporting (kept as typing) |
| C4 | Abstract simplicial complex | C(c) | c | MERGE | no | — |
| C5 | Union-find | E | — | — | no | — |
| C6 | ROBDD | E | — | — | no | node-table exhaustion |
| C7 | R-tree | C(c) | c | MERGE | no | — |
| C8 | Rational trees, bisimulation | E | — | — | no | — |
| C9 | Meldable priority queue | C(c) | c | STAMP, MERGE | no | — |
| BI-1 | Flat torsor graph FT(G) | C(b) | b | FOLLOW | no | — |
| BI-2 | Bisimulation-canonical store | C(d) | d | none would help | no | — |
| BI-3 | Polyhedral envelope store | E | — | — | no | — |
| BI-4 | Matroid-independent store | E | — | — | no | — |
| BI-5 | Trace-identity event store | E | — | — | no | — |
| BI-6 | Closure-generated concept store | E | — | — | no | — |
| P-A1 | Commit DAG, CAS refs, merge3, GC | E | — | — | no | crash/D_T, durable-before-ack |
| P-A2 | MVCC with SI, time travel, vacuum | C(c) | c | STAMP | no | crash, ts monotone across restart, vacuum interruption |
| P-A3 | Offset log, truncation, compaction | C(c) | c | STAMP | no | crash during append/compaction |
| P-A4 | COW block store, snapshots, clones | C(c) | c | MERGE | no | crash during txg/destroy, pending-free durability |
| P-A5 | Merkle verifiable log | C(c) | c | STAMP | no | crash, corruption detection, durability ordering |
| P-B1 | Crash during multi-block atomic op | Z | — | — | — | all (persistence-only) |
| P-B2 | Corruption, lost and misdirected writes | Z | — | — | — | all |
| P-B3 | Nested/repeated recovery | Z | — | — | — | all |
| P-B4 | Reclamation racing snapshots under exhaustion | Z | — | — | — | all |
| PB2-1 | Lineage-identified cells | E | — | — | no | commit-marker crash recovery |
| PB2-2 | Escrowed multi-value branching | C(c) | c | MERGE | no | orphan discard after crash |
| PB2-3 | Polynomial-sealed block store | Z | — | — | — | all |
| PB2-4 | LCA-closed retention | C(c) | c | MERGE | no | crash idempotence of reclaim/sweep |
| PB2-5 | Glued authority regions | E | — | — | no | 2PC logs, coordinator crash |
| PB2-6 | Nested lineage cells | C(c) | c | MERGE | no | nested commit markers |

## Per-item sections

### C1. Bitemporal relation
- Operations: assert, retract and correct at `now`; as_of(x); valid_at(y); snapshot(x, y); coalesce; temporal join and aggregate.
- B layout:
  - by key: `(R, K, v_start, tt_start)` → tuple and its interval ends, so the key-constraint check is one per-key range read;
  - interval-stabbing index: a static centred interval tree over the 64-bit time domain, one prefix per node, with entries sorted by start and by end. The node path for a point x is computable, so as_of(x) and valid_at(y) are one batched round trip and output-sensitive.
- (a) Passes: stabbing reads touch the result plus O(log U) node ranges; coalesce is per key; join and aggregate are pointwise over the snapshot read.
- (b) Passes: O(1) batched round trips.
- (c) Binding: every assert, retract or correct needs `now`, a transaction time that grows monotonically in commit order. On B, `now` is a shared counter key that every update reads and writes, so asserts on unrelated keys all conflict. The spec does not order them. This hot spot is avoidable.
- (d) Passes: one update writes O(1) intervals.
- Grade: C(c).
- Essence: STAMP. The commit-order position of the transaction is written into tt_start (and into the closing tt_end) at commit.

### C2. Replicated sequence CRDT (RGA)
- The core is replica divergence and convergence without coordination: merge as a join, causal delivery and buffering. That is distribution, so the grade is O.
- Hosting one replica's state in B is ordinary: elements keyed by id, a per-replica single-writer Lamport counter, and merge as a union of key sets in O(|S2|).
- The one hard storage issue is keeping DFS order readable by range. A path-key encoding grows with insertion-chain depth, and typing text makes depth about n, which breaks the 10 KB key limit. An order-maintenance relabelling layer is then needed.
- Grade: O.

### C3. Count-Min sketch
- Operations: update(x, c), estimate(x), merge, total, new(w, d, seed).
- B layout: `(S, i, j)` → counter, `(S, total)`, and `(S, params)` holding the seed.
- (a) Passes: O(d) keys per update and estimate; merge reads w·d counters, as the natural design does.
- (b) Passes: O(1) round trips, since the d keys are computable.
- (c) Binding: concurrent updates commute, but each one does a get+set on the same counters and on `total`, so updates conflict. Rows share the total, which makes a permanent hot spot.
- (d) Passes.
- Randomness: the hash choice comes from the caller through `new(..., seed)`, so B itself needs no randomness. Not G.
- Grade: C(c).
- Essence: MERGE (atomic add on the counters and total).

### C4. Abstract simplicial complex
- B layout:
  - `(K, sorted vertex list)` → present, with facet flag;
  - up and down Hasse adjacency `(K, up, s, v)`;
  - per-dimension counts `(K, count, k)`.
- (a) Passes:
  - add(s) writes 2^|s| faces, which is inherent to the spec;
  - cofaces and link walk the up-adjacency, output-sensitive;
  - Euler characteristic reads the O(dim) counts;
  - Betti numbers read the whole complex, as the natural design does.
- (b) Passes: up-walks take O(dim) rounds.
- (c) Binding: every add or remove changes the shared per-dimension counts, so concurrent adds of unrelated simplices conflict. The alternative, counting by scanning, fails (a).
- (d) Passes at reasonable dimension (dim ≤ ~15 keeps add under 10 MB; the spec makes add atomic). A whole-complex Betti read must fit in 5 s.
- Grade: C(c).
- Essence: MERGE (atomic add on counts). The face-existence read that decides whether to add is a real per-face dependency and stays.

### C5. Disjoint-set forest
- B layout: `(U, x)` → (parent, rank or size).
- Design: union by rank, with no path compression inside user transactions. Optional compression runs as separate best-effort transactions, because it is invisible to the semantics.
- (a) Passes: find reads O(log n) keys and union writes O(1). blocks() scans everything, which is its result size.
- (b) Passes: depth is at most log n, so find takes O(log n) dependent round trips.
- (c) Passes:
  - unions on disjoint blocks touch disjoint roots;
  - unions on the same block contend on its root's link, which a RAM design must also serialise (a CAS on the root);
  - same() can run as a stale read.
- (d) Passes.
- Grade: E. The amortised α(n) cost is a RAM step count and is not graded.

### C6. ROBDD
- B layout: content-addressed nodes `(M, H(var, lo, hi))` → (var, lo, hi). The id is the hash, so the unique table is the key space itself and needs no id allocation.
- (a) Passes:
  - apply memoises over reachable pairs, touching O(|u||v|) nodes, which is the natural design;
  - sat_count and size read |u| nodes.
- (b) Passes: apply runs level by level, one batched round per variable. Rounds are O(#vars), a fixed parameter of the manager, and equal the natural recursion depth. equal() is O(1) by comparing ids.
- (c) Passes: two clients creating the same node do idempotent blind sets of identical values, so they never conflict.
- (d) Passes: nodes are immutable and orphans are harmless, so apply writes bottom-up across several transactions.
- Grade: E. Collision resistance of H is assumed; it is deterministic, not secret.

### C7. R-tree
- B layout: `(T, node)` → entries (mbr, child) with parent pointer. Each MBR coordinate is its own key, stored in an order-preserving encoding.
- Insert:
  1. descend with a stale read;
  2. in the write transaction, read the leaf and the parent pointers up to the root (registered), and write the leaf entry;
  3. enlarge the ancestors' MBRs.
- (a) Passes: insert and delete touch O(log_m N) nodes; queries prune exactly as the natural design does.
- (b) Passes: O(height) rounds; nearest expands best-first in batches per level.
- (c) Binding: enlarging an ancestor MBR is a read-modify-write of shared upper nodes. Inserts into unrelated leaves near the space's edge therefore all conflict on the root and its children, although they commute.
- (d) Passes. bulk_load is chunked (the spec does not make it atomic).
- Grade: C(c).
- Essence: MERGE (atomic min on lo, max on hi), which makes enlargements blind and commutative. Deletes leave MBRs that still contain their children; a background condense restores minimality.

### C8. Rational trees with bisimulation equality
- B layout: each presentation stored contiguously, `(P, id, node)` → (label, succ list).
- (a) Passes: equal, minimise and unify read both presentations, O(n), as partition refinement does.
- (b) Passes: one range read per presentation.
- (c) Passes: values are immutable, and new values are written under fresh client-chosen ids. A deterministic content hash of the minimal form works as the id.
- (d) Passes at reasonable presentation sizes.
- Grade: E.

### C9. Meldable priority queue
- B layout uses the logarithmic method:
  - queue Q owns at most O(log n) segments, each an ordered key range `(seg, prio, stamp)` → value;
  - handles live at `(H, stamp)` → (seg, prio);
  - `(Q, size)` holds the size.
- Operations:
  - find_min and extract_min do one batched first-key read across segments;
  - insert writes blindly into Q's insert segment;
  - meld unions the segment lists, O(log n) keys;
  - background chunked small-to-large segment merges keep the segment count logarithmic;
  - decrease_key and delete go through the handle, O(1).
- (a) Passes: O(log n) keys amortised. (b) Passes: O(1) rounds.
- (c) Binding:
  - duplicates and handles need a unique occurrence id, and on B that comes from a shared counter, which every insert reads and writes;
  - size() must be O(1), and on B the size key is another shared get+set;
  - both conflict among commuting inserts;
  - concurrent extract_mins really do compete for the same minimum, so that conflict is required.
- (d) Passes: segment merges are chunked. A flat single-range layout would instead fail (a) and (d) on a large meld.
- Grade: C(c).
- Essences: STAMP (occurrence ids) and MERGE (size).

### BI-1. Flat torsor graph FT(G)
- B layout:
  - Holm–de Lichtenberg–Thorup levels;
  - per level, an Euler-tour tree stored as balanced-tree nodes with group-product aggregates kept in tour order, which handles non-abelian G;
  - adjacency keys per vertex and level.
- (a) Passes: polylog keys amortised.
- (b) Binding: rel and conn walk an Euler-tour-tree path to the root, O(log n) dependent rounds. A retract that removes a tree edge searches for a replacement over up to log n levels, each needing such walks. That is O(log² n) dependent round trips, above O(log n).
- (c) Passes: redundant asserts write only adjacency; tree changes and replacements are genuinely order-dependent.
- (d) Passes at reasonable sizes.
- Without retract, BI-1 is weighted union-find and grades E.
- Grade: C(b). The RAM design has the same polylog critical path.
- Essence: FOLLOW (server-side pointer chase). Each Euler-tour-tree root walk becomes one round trip; candidates within a level are batched, so the total is O(log n).

### BI-2. Bisimulation-canonical store
- B layout: nodes and transitions `(N, n, l, m)`, names `(R, a)`, and a class id per node.
- (a) Passes relative to the natural design: link or unlink may re-identify every ancestor of r(a). The best known incremental design is Θ(affected) in the worst case, and B matches it.
- (b) Passes: refinement rounds equal the natural design's.
- (c) Passes as a direct design: re-identification can reach the whole graph, so links read overlapping regions.
- (d) Binding: link must re-identify the affected set atomically. At 10^6 nodes with a large ancestor set, that exceeds 10 MB and 5 s.
  - Shadow-copy then flip one pointer key fixes atomicity, but then every link serialises on that pointer, including links on disjoint subgraphs, which fails (c).
  - Lazy normalisation instead makes same() Θ(reachable), which fails (a).
- Grade: C(d).
- Essence: none would help. No small primitive shrinks an inherently Θ(affected) atomic re-identification; only larger transaction limits would.

### BI-3. Polyhedral envelope store
- B layout: `(X, var)`, `(C, kid)` → (a, b) as exact rationals; optionally a cached tableau.
- (a) Passes: tighten and env solve an LP over all constraints. The natural design (an incremental exact simplex) also reads the whole system.
- (b) Passes: one range read.
- (c) Passes:
  - tighten must see every constraint (a global feasibility invariant), so the conflict is required;
  - relax and addVar are blind;
  - env queries can be stale reads.
- (d) Passes at reasonable sizes (≲10^4 constraints).
- Grade: E.

### BI-4. Matroid-independent store MI(M, w)
- B layout: `(S, e)` membership plus an instance-specific index:
  - graphic: balanced Euler-tour trees with min-priority path aggregates;
  - linear: a maintained echelon basis;
  - uniform: escrow-sharded capacity keys.
- (a) Passes: insert, delete, exchange and spans match the natural design. A generic oracle reads S, as the oracle model does.
- (b) Passes: O(log n) tree depth for graphic.
- (c) Passes:
  - graphic: inserts in different components touch different trees;
  - uniform: escrow shards avoid a single size counter far from capacity;
  - near capacity, the conflict is required.
- (d) Passes.
- Grade: E.

### BI-5. Trace-identity event store TR(Σ, D)
- B layout:
  - per-letter count `(T, cnt, a)`;
  - events `(T, ev, a, k)` → vector clock over Σ;
  - Foata step index `(T, step, s, a, k)`.
- (a) Passes:
  - append(a) reads the counts and latest clocks of D(a), which is O(|Σ|);
  - before() compares clocks in O(1);
  - eq, proj and foata are linear in |t|, as the natural design is.
- (b) Passes: O(1) rounds.
- (c) Passes: append(a) and append(b) with (a, b) ∈ I touch disjoint keys, because append(a) reads only the counts of D(a). Dependent appends conflict, and that is exactly the spec's dependence.
- (d) Passes.
- Grade: E.

### BI-6. Closure-generated concept store
- B layout: incidence by object `(R, g, m)` and by attribute `(Ri, m, g)`.
- (a) Passes: deref intersects posting lists and reads the rows of the extent; stemBase reads the whole context. Both are the natural closure computations.
- (b) Passes: two batched rounds per derivation.
- (c) Passes: incidence edits on different pairs touch different keys.
- (d) Passes at reasonable context sizes. The stem base is computed client-side after the read.
- Grade: E.

### P-A1. Content-addressed commit DAG
- B layout:
  - objects `(O, H(enc))` → enc, written by blind put;
  - refs `(R, name)` → id;
  - reflog `(L, name, seq)`;
  - per commit, a hash-consed persistent treap of its ancestor set. Union happens at merges; a linear commit adds O(log n) nodes.
- (a) Passes:
  - ancestors(c) reads the result through the treap;
  - merge_bases diffs the two ancestor treaps, skipping shared subtrees, then takes the maximal parents of the difference, O(|Δ| log n);
  - merge3 diffs trees by shared ids;
  - gc is a full mark, as natural.
- (b) Passes: O(log n) rounds. A plain walk over parent pointers would fail (b) on long histories.
- (c) Passes:
  - put is idempotent and blind;
  - update_ref is a CAS on one key, so the conflict is required;
  - put reads the existence of the objects it references, which races correctly with chunked gc deletes (the gc race is safe by serialisability).
- (d) Passes: gc is chunked.
- Grade: E. The commit-structure sharing obligation (≤ d+2 objects) holds with content-addressed trees.

### P-A2. MVCC with snapshot isolation
- B layout:
  - versions `(V, k, begin)` → value or ⊥;
  - commit log `(CL, ts)`;
  - active registry `(A, start_ts, txid)`;
  - a vacuum-horizon key.
- Operations:
  - begin reads the last commit-log key in a stale read;
  - layer reads use reverse range-limit-1 at start_ts and need no registered conflict, which allows write skew;
  - commit, in one B transaction, reads the latest begin of each key in W_T (first-committer-wins, which rejects lost updates) and writes the new versions.
- (a) Passes: read and as_of take O(1) keys; commit writes O(|W_T|).
- (b) Passes: O(1) rounds.
- (c) Binding: commit_ts must exceed every earlier timestamp and follow commit order. On B, that is a shared counter that every commit reads and writes, so commits with disjoint write sets conflict.
- (d) Passes: vacuum is chunked.
- Grade: C(c).
- Essence: STAMP (commit_ts = commit-order position, written into the version keys and the commit log).

### P-A3. Offset-addressed log with truncation and compaction
- B layout:
  - records `(L, offset)` → (k, v, τ);
  - key index `(KI, k, offset)`;
  - start and cp keys;
  - consumer positions `(G, g)`.
- (a) Passes:
  - read is one range read;
  - compaction reads its range plus index entries, O(range);
  - truncate is a clear_range.
- (b) Passes: O(1) rounds.
- (c) Binding: append must assign dense consecutive offsets `next, next+1, …` in commit order. On B, that is a read-modify-write of `next`, so every concurrent append conflicts.
  - Compaction itself is conflict-free: its decisions are made on a stale read and stay valid (a later record of the key cannot vanish), and its clears are blind.
- (d) Passes: compaction is chunked.
- Grade: C(c).
- Essence: STAMP, dense per-sequence variant (offset positions substituted into the record keys at commit, returned after commit).

### P-A4. Copy-on-write block store
- B layout:
  - versioned blocks `(D, ds, lbn, birth)` → data;
  - a dead-list index `(DL, ds, death, birth, lbn)`;
  - snapshots `(S, ds, txg)`;
  - clone origin chains;
  - counters for used, referenced and unique.
- Operations:
  - read takes the latest version with birth ≤ txg, batched across the clone chain;
  - snapshot and clone write O(1) keys;
  - destroy and diff scan the birth and death ranges, proportional to the blocks born;
  - rollback adds an O(1) invisibility marker and cleans up in the background.
- (a) Passes. (b) Passes: O(1) rounds.
- (c) Binding: used, referenced and unique(s) must be exact and O(1) to read. On B, every allocating write and every free does a get+set on shared counter keys, so writes to unrelated lbns conflict.
- (d) Passes: destroy frees in chunks after an O(1) logical delete.
- Grade: C(c).
- Essence: MERGE (atomic add on the accounting counters).

### P-A5. Append-only Merkle log
- B layout:
  - leaves `(ML, i)`;
  - node hashes for complete subtrees `(MN, level, idx)`, which are immutable and written by any client idempotently;
  - published heads.
- (a) Passes:
  - append writes the leaf plus its newly completed nodes, O(1) amortised;
  - proofs read O(log n) nodes.
- (b) Passes: proof positions are computable, so one round trip.
- (c) Binding: append must return a dense index i in commit order. On B, that is a shared counter read and written by every append, so concurrent appends conflict, although only commit order matters.
  - With dense positions, T1 holds by construction: leaves are immutable and any head is computed from leaves 0..n−1.
- (d) Passes.
- Grade: C(c).
- Essence: STAMP, dense variant.

### P-B1..P-B4 (Z)
- P-B1: Z. Persistence-only. Its data-structure core, an atomic multi-key transfer, is exactly what B's transactions already provide.
- P-B2: Z. Persistence-only (block corruption, lost writes, misdirected writes).
- P-B3: Z. Persistence-only (nested recovery, reserve space).
- P-B4: Z. Persistence-only. Its non-crash core, reclamation racing snapshot creation, is covered by P-A4 and P-A2 under serialisable transactions.

### PB2-1. Lineage-identified cells
- B layout:
  - `(C, value)`;
  - per-letter occurrence counts;
  - for each dependent pair {a, b}, a chained hash of the projection of w onto {a, b}, which only ever grows at its end;
  - the log `(C, log, pos)`.
- Identity is the tuple of projection hashes, by the projection lemma.
- (a) Passes: apply(u) touches O(|u|·|D|) keys; same() compares O(|D|) hashes.
- (b) Passes: O(1) rounds.
- (c) Passes: S is opaque, and apply's all-or-nothing definedness check reads the whole value. No layout can avoid that dependence without per-letter footprints, which the spec does not give, so the conflict is inherent to the spec.
- (d) Passes for bounded transactions.
- Grade: E.

### PB2-2. Escrowed multi-value branching
- B layout:
  - each version is a hash-consed persistent map with dots, holding (r_v, ρ_v, n_v);
  - one key per head (not one table);
  - version ids derived deterministically from (head lineage, per-head sequence), with fork and merge ids derived from their parents;
  - ancestry as persistent ancestor sets;
  - `(U)` holding the total.
- (a) Passes: write O(log |K|); merge diffs the two maps over the differing keys only.
- (b) Passes: O(log n) rounds.
- (c) Binding: U, the total committed consumption, is an O(1) observation updated by every consume. Consumes on different heads commute but conflict on U. Recomputing U as B − Σ H_h instead reads every head, which fails (a).
- (d) Passes.
- Grade: C(c).
- Essence: MERGE (atomic add on U).
- Note: the spec's single CAS over the whole head table is part of its crash mechanism (dropped). With one key per head, operations on different heads do not conflict.

### PB2-3. Polynomial-sealed block store
- Z (persistence and integrity). Its data-structure core is a secret-keyed polynomial MAC, which would grade G: it needs a secret r and randomness.

### PB2-4. LCA-closed retention
- B layout:
  - heap nodes, content-addressed, each with a reference count `(RC, node)`;
  - `(R, v)`, `(Hd, v)`, `(P, v)`;
  - persistent ancestor sets for exact multi-LCA.
- Operations:
  - reclaim decides "v is not in any LCA of R−{v}" on a stale read of v's retained descendants. Commits create no new LCAs, and other reclaims only shrink R, so the decision stays valid;
  - reclaim registers reads only on v's own head and pin keys, so the conflict with pin(v) is required.
- (a) Passes: reclaim reads v's retained descendants, as the natural check does.
- (b) Passes: O(log n) rounds.
- (c) Binding: commits that share a popular subtree must increment its reference count. On B that is a get+set on a shared key, so concurrent commits conflict. Tracing GC instead would fail (a). The sweeper's registered read of a zero count is a real race with re-sharing and stays.
- (d) Passes: the sweep is chunked.
- Grade: C(c).
- Essence: MERGE (atomic add on reference counts).

### PB2-5. Glued authority regions
- B layout:
  - one value per key, `(K, k)`, so gluing (G1) holds by construction;
  - regions `(Reg, i)` → (U(i), owner, φ);
  - key-to-regions index `(KR, k, i)`;
  - used consent ids `(T, id)`.
- Operations:
  - txn reads the touched regions' sections to check φ_i, which is arbitrary, so this is the natural cost, and writes D;
  - consent signatures are verified client-side with public keys;
  - replay is blocked by the stored T ids;
  - compose identifies keys through an indirection map, O(|ι|).
- (a) Passes. (b) Passes: two rounds.
- (c) Passes: transactions on disjoint regions touch disjoint keys; within a region, φ is global, so the conflict is required.
- (d) Passes at reasonable region sizes.
- Grade: E. Enforcing authority against clients that bypass the layer would need server-side access control, which is outside (a)–(d). Signing happens at the principals, so B holds no secrets.

### PB2-6. Nested lineage cells LIC^(n)
- B layout:
  - per sub-cell j: its value and, per footprint atom, a "last step" map;
  - a letter is (j, fingerprint of the level-n normal form, footprint);
  - identity is an additive multiset hash over (Foata step, letter) pairs. The step for a letter is 1 + the maximum last step over its dependent atoms.
- (a) Passes: an apply touches O(|footprint|) keys.
- (b) Passes: O(1) rounds.
- (c) Binding: applies on different sub-cells commute and touch disjoint value keys, but every apply updates the single cell-identity fingerprint. On B that is a get+set on one shared key, an avoidable hot spot.
- (d) Passes.
- Grade: C(c).
- Essence: MERGE (atomic modular add on the additive fingerprint).

## Essences proposed

1. **MERGE: commutative merge-write.**
   - Operation: `atomic(op, k, operand)`, with op ∈ {add (two's-complement or modular), min, max, bit-or/and} applied by the server at commit.
   - Cost: one key written, no read, O(1).
   - Conflict: registers no read. It never conflicts with other merge-writes on k; it conflicts only with transactions that READ k (they abort).
   - Irreducible: on B, any update of k is get+set, so two concurrent updates both read k and one aborts. Sharding into m keys still collides with every reader of the total, and reading the total then costs Θ(m).
   - Needed by: C3, C4, C7, C9, P-A4, PB2-2, PB2-4, PB2-6.
2. **STAMP: commit-order sequence stamp.**
   - Operation: `set_stamped(key-template, value-template, seq)`. At commit the server writes the next position(s) of a named sequence into the key or value. Positions are unique, dense per sequence and in commit order; the global sequence is the commit version. The positions are returned after commit.
   - Cost: O(1).
   - Conflict: none. Stamped writes never conflict with each other.
   - Irreducible: on B, a counter is a shared read-modify-write key. No transaction can know its own commit position, and B has no randomness for unique ids.
   - Needed by: C1, C9, P-A2, P-A3 (dense), P-A5 (dense).
3. **FOLLOW: server-side pointer chase.**
   - Operation: `get_follow(k, pointer-field, max_hops)` returns the chain of keys reached by repeatedly reading a pointer out of the value.
   - Cost: one round trip; data = keys visited.
   - Conflict: registers a read on every key visited, the same as client reads.
   - Irreducible: on B, each hop's key is known only after the previous read, so L hops cost L dependent round trips.
   - Needed by: BI-1.

No essence would help BI-2 (stated above).

## Totals

E 10, C 14, G 0, O 1, X 0, Z 5 (30 items).
