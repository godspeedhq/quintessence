# Sealed withheld challenge set v3

- Date: 2026-12-14
- Author: independent challenge-selection agent
- Provenance: written without reading, listing or searching the research repository (or any other existing file under the projects folder). It draws only on established CS literature and practice, recalled from the author's own knowledge. No web sources were used.
- Number of challenges: 12

Coverage:

| # | Challenge | Category |
|---|-----------|----------|
| C1 | Monoid-annotated 2-3 finger tree | (a) general / algorithmic |
| C2 | Cuckoo filter with deletion and victim slot | (a) general / algorithmic |
| C3 | Link-cut tree over a dynamic rooted forest | (a) general / algorithmic |
| C4 | Suffix automaton (DAWG) built online | (a) general / algorithmic |
| C5 | LSM-tree with merge operators and range tombstones | (b) storage engine |
| C6 | Segmented inverted index (near-real-time search, commit points) | (b) storage engine |
| C7 | ARIES-recoverable B+-tree with transactions, savepoints and nested top actions | (b) storage engine |
| C8 | ABD multi-writer atomic register over crash-prone replicas | (c) distribution / replication |
| C9 | Replicated multi-value register with dotted causal contexts | (c) distribution / replication |
| C10 | Michael-Scott lock-free queue with hazard-pointer reclamation | (c) concurrency |
| C11 | fsync error semantics ("fsyncgate"): lost writeback errors | (d) failure scenario |
| C12 | Split-brain under leases: process pauses, clock drift and fencing tokens | (d) failure scenario |

Notation: `A ⇀ B` is a partial function. `Result<T> = Ok(T) | Err(E)`, with every named error listed. "Fails with X" means the operation returns `Err(X)` and leaves the abstract state unchanged unless the spec says otherwise. `⊥` means "absent". Sequences are written `[x1,…,xn]`.

---

## C1. Monoid-annotated 2-3 finger tree (Hinze–Paterson)

**Parameters.** An element type `A`. A monoid `(M, ⊕, ε)`: associative, but **not** necessarily commutative. A measure `μ : A → M`.

**Carrier / concrete states.** `FT ::= Empty | Single(x) | Deep(m, pr, mid, sf)`. Here `pr` and `sf` are digits holding 1–4 items, `mid : FT` holds `Node`s, a `Node` is `Node2(m,a,b)` or `Node3(m,a,b,c)`, and each `m` caches a measure. Level 0 holds elements of `A`. Level k+1 holds nodes over level-k items.

**Abstract denotation.** `⟦t⟧ ∈ A*`, the finite sequence read left to right (in-order through prefix, middle and suffix, flattening nodes). The measure of a sequence is `‖[x1..xn]‖ = μ(x1) ⊕ … ⊕ μ(xn)`, with `‖[]‖ = ε`.

**Identity semantics.** Two trees are the same value iff `⟦t1⟧ = ⟦t2⟧`. Equal sequences can have many tree shapes (different digit sizes, different node groupings). Shape must not be observable through any operation below. Element identity is positional: equal elements at different positions are different occurrences.

**Operations** (all persistent: inputs are never mutated).
- `empty : FT`
- `cons : A × FT → FT`, `snoc : FT × A → FT`
- `viewl : FT → EmptyL | ConsL(A, FT)`, `viewr : FT → EmptyR | SnocR(FT, A)`. These are total. The empty case is an explicit observable outcome, not an error.
- `append : FT × FT → FT` (`⟦append(s,t)⟧ = ⟦s⟧ ++ ⟦t⟧`)
- `measure : FT → M` (`= ‖⟦t⟧‖`)
- `split : (M → Bool) × FT → Result<(FT, A, FT)>`. Precondition: `p` is monotone, meaning `p(x) ⇒ p(x ⊕ y)` for all x, y.
  - Fails with `TrivialPredicate` if `p(ε)` holds.
  - Fails with `NoSplitPoint` if `t` is empty or `¬p(measure t)`.
  - Otherwise it returns `(l, x, r)` with `⟦l⟧ ++ [x] ++ ⟦r⟧ = ⟦t⟧`, `¬p(‖⟦l⟧‖)` and `p(‖⟦l⟧‖ ⊕ μ(x))`. So `x` is the first element at which the prefix measure turns `p` true.
- `lookup_index : ℕ × FT → Result<A>`. This instance is available only when `M ⊇ (ℕ,+,0)` with `μ ≡ 1`. It fails with `IndexOutOfRange`.

**Observations.** `viewl`, `viewr`, `measure`, `split` results (up to identity), and `toList = ⟦·⟧`.

**Invariants.**
1. Digits have 1–4 items. Nodes have 2–3 children. Every level-k node has uniform depth k.
2. Every cached `m` equals the ⊕-fold of its children's measures, **in left-to-right order**.
3. A `Deep` node's cached measure is `‖pr‖ ⊕ measure(mid) ⊕ ‖sf‖`.

**Cost guarantees (contract).**
- `cons`, `snoc`, `viewl`, `viewr`: amortised O(1), worst case O(log n). The amortised bound must hold **under persistent (non-linear) use**. That requires lazy, memoised middle subtrees (or an equivalent mechanism). A construction that only achieves ephemeral amortisation must say so.
- `append`: O(log min(n1, n2)).
- `split` at split position i: O(log min(i, n−i)).
- `measure`: O(1).

These assume ⊕ and μ cost O(1).

**Proof obligations.**
1. Denotation: each operation satisfies its stated equation on `⟦·⟧`.
2. Measure-cache soundness: invariant 2 is preserved by every operation, using only associativity. Commutativity must not be assumed. The non-commutative instance `M = (A*, ++, [])`, `μ(x) = [x]` must pass.
3. Split correctness: for monotone `p`, the returned `x` is the unique first position where the prefix predicate flips. Both failure conditions are reported exactly when stated.
4. Shape non-observability: if `⟦t1⟧ = ⟦t2⟧`, then every observation sequence applied to t1 and t2 gives identical results.
5. Persistence: after any operation, all earlier versions still denote their original sequences.
6. Cost: the bounds above, including amortised O(1) deque operations under persistence (by a debit or banker's argument, or an equivalent one).

**Example run.**
- Size monoid `(ℕ,+,0)`, `μ ≡ 1`. Let `t = fromList[a,b,c,d,e]`.
  - `split(λn. n>2, t) = Ok(([a,b], c, [d,e]))`.
  - `split(λn. n>9, t) = Err(NoSplitPoint)`.
  - `split(λn. n≥0, t) = Err(TrivialPredicate)`.
- Max-priority monoid `(ℤ∪{−∞}, max, −∞)` with priorities a:3, b:7, c:7, d:1. Let `u = fromList[a,b,c,d]`.
  - `split(λp. p≥7, u) = Ok(([a], b, [c,d]))`. The first maximum is chosen, not c.
- Free monoid `μ(x)=[x]`: `measure(append(fromList[a,b], fromList[c])) = [a,b,c]`. The result `[c,a,b]` would be wrong.
- `viewl(empty) = EmptyL`.
- Persistence: after `t' = cons(z, t)`, `toList t = [a,b,c,d,e]` still holds.

---

## C2. Cuckoo filter with deletion and victim slot (Fan, Andersen, Kaminsky, Mitzenmacher 2014)

**Parameters.**
- `m` buckets, with `m` a power of two.
- `b` slots per bucket.
- `f`-bit fingerprints. Value 0 is reserved for "empty", so `fp : U → {1..2^f−1}`.
- Hash functions `h : U → ℕ` and `g : {1..2^f−1} → ℕ`.
- An eviction bound `MaxKicks`.
- Candidate buckets: `i1(x) = h(x) mod m` and `i2(x) = alt(i1(x), fp(x))`, where `alt(i, φ) = i XOR (g(φ) mod m)`.

**Carrier / concrete state.**
- `B : [0..m) → Multiset(fingerprint)`, with `|B[i]| ≤ b`.
- `victim : ⊥ | (index, fingerprint)`.

**Abstract denotation.** A multiset `S` over `U` of currently inserted items, given by the insert and delete history. The filter represents S only approximately, through the observation `lookup`.

**Identity semantics.**
- Two states are the same iff they have the same per-bucket fingerprint **multisets** and the same victim. Slot order inside a bucket is not part of identity.
- Two states with equal per-bucket multisets and victim give identical lookups for all of U.
- Items are not identified by value inside the filter. Distinct items with the same `(fp, {i1,i2})` are indistinguishable. This is the source of false positives and of the danger in deletion.
- Duplicate inserts of the same item are stored as separate copies.

**Operations.**
- `new(m, b, f) : Filter`
- `insert : Filter × U → Result<Filter>`. Errors: `Full`.
  - If `victim ≠ ⊥`, fail with `Full`. The state is unchanged.
  - Otherwise, place `fp(x)` in `B[i1]` or `B[i2]` if either has a free slot.
  - Otherwise run cuckoo eviction: repeatedly swap the fingerprint into a random slot of the current bucket and move the evicted fingerprint φ to `alt(i, φ)`, for up to `MaxKicks` steps.
  - If eviction runs out of steps, park the last homeless `(i, φ)` in `victim` and return `Ok`. The item **is** represented. Later inserts then fail with `Full`.
- `lookup : Filter × U → Bool`. True iff `fp(x) ∈ B[i1] ∪ B[i2]`, or `victim = (i, fp(x))` with `i ∈ {i1, i2}`.
- `delete : Filter × U → Result<Filter>`. Errors: `NotPresent` (no matching fingerprint in either candidate bucket or the victim). On success it removes **one** copy. If the victim is set, it then tries to re-insert the victim.
  - Contract precondition: x ∈ S. Deleting an item that was never inserted is a **contract violation**. It may silently remove a colliding item's fingerprint. The spec must state that consequence and must not hide it.
- `load : Filter → ℚ` (occupied slots / (m·b)).

**Observations.** `lookup`, `load`, insert outcomes.

**Invariants.**
1. Every stored fingerprint φ in bucket i satisfies i ∈ {i1(y), i2(y)} for some inserted y with fp(y)=φ. Every inserted copy is represented exactly once, in a bucket or the victim slot.
2. Partial-key involution: `alt(alt(i,φ),φ) = i`. This needs `m` to be a power of two (XOR inside the index range).
3. No stored fingerprint equals 0. `|B[i]| ≤ b`.

**Cost guarantees.**
- `lookup` and `delete`: O(b), touching exactly two buckets and the victim.
- `insert`: expected O(1) while load stays below a threshold (about 95% for b=4 with high probability). Worst case O(MaxKicks).
- False-positive rate ≤ 1 − (1 − 2^{−f})^{2b} ≈ 2b/2^f.
- Space: m·b·f bits plus the victim.
- At most 2b copies of a given `(fp, bucket-pair)` fit, so the (2b+1)-th duplicate insert must end in a parked victim or `Full`.

**Failure semantics.** `Full` never loses a previously inserted item. When insert returns `Ok` with a parked victim, the new item and all old items are still found.

**Proof obligations.**
1. No false negatives: for every reachable state with only contract-respecting deletes, x ∈ S ⇒ lookup(x) = true. This includes after eviction chains and with a parked victim.
2. The involution (inv. 2) holds, and eviction preserves invariant 1.
3. Deleting an inserted item preserves "no false negatives" for every other item in S, including items with colliding fingerprints.
4. Failure semantics: `Full` changes nothing. Victim parking makes `Ok` honest.
5. Slot-order non-observability (identity as per-bucket multisets).
6. The false-positive bound and the duplicate-capacity limit (2b) are stated and justified.

**Example run.** Parameters: m=4, b=2, f=4. Assumed hashes: g(0x3) mod 4 = 2, g(0x5) mod 4 = 1, g(0x9) mod 4 = 3, g(0xC) mod 4 = 2.

| Item | fp | i1 | i2 |
|------|----|----|----|
| x | 0x3 | 1 | 1⊕2 = 3 |
| y | 0x5 | 1 | 1⊕1 = 0 |
| z | 0x9 | 1 | 1⊕3 = 2 |
| u | 0xC | 3 | 3⊕2 = 1 |

1. insert x → B1 = {3}.
2. insert y → B1 = {3,5}.
3. insert z → B1 full, B2 = {9}.
4. insert u → B3 = {C}.
5. lookup(w), where w was never inserted, fp(w)=0x3 and i1(w)=3: i2(w) = 3⊕2 = 1, and B1 holds 3, so the result is **true**. This is a false positive.
6. insert x again: B1 full, so B3 = {C,3}.
7. delete(x) removes one copy of 3 (from B1 or B3; which one is implementation-defined and not observable). lookup(x) is still true.
8. A second delete(x) leaves no copy of 3 at buckets 1 or 3. lookup(x) is now false unless another 0x3 fingerprint lands there.
9. If instead `delete(w)` ran after step 6 (a contract violation), it would remove x's fingerprint. A later `delete(x)` plus that violation can produce a false negative for x. The spec must flag this.

---

## C3. Link-cut tree over a dynamic rooted forest (Sleator–Tarjan)

**Parameters.**
- Node set `V = {1..n}`, fixed at creation.
- A monoid `(M, ⊕, ε)`, not necessarily commutative.
- Node values `val : V → M`.

**Carrier / concrete state.** Any representation, for example auxiliary splay trees over preferred paths with path-parent pointers, lazy reversal bits, and cached aggregates in **both** directions.

**Abstract denotation.**
- A rooted forest `parent : V ⇀ V` (acyclic, so each tree has exactly one root), together with `val`.
- `path(v) = [v, parent(v), parent²(v), …, root(v)]`.
- `agg(v) = val(v) ⊕ val(parent v) ⊕ … ⊕ val(root v)`, folded in that order.

**Identity semantics.**
- Two states are the same iff they have the same `parent` function and the same `val`.
- Preferred-path decomposition, splay shapes and reversal bits are **not** observable.
- Nodes have stable identity (their name in V) under every operation, including `evert`.

**Operations.**
- `link(v, w)` → Ok. Afterwards `parent(v) = w`.
  - Errors: `NoSuchNode`; `NotRoot(v)` if v has a parent; `WouldCreateCycle` if `root(w) = v`, i.e. w is in v's tree.
- `cut(v)` → Ok. Afterwards `parent(v) = ⊥`.
  - Errors: `NoSuchNode`; `IsRoot(v)`.
- `findroot(v) : V`.
- `path_aggregate(v) : M` (= `agg(v)`).
- `set_value(v, x)`.
- `lca(u, v)` → `Ok(V)`. Errors: `DifferentTrees`.
- `evert(v)`: makes v the root of its tree by reversing the parent pointers on `path(v)`. Afterwards, aggregates must reflect the **reversed orientation** of that path.
- `connected(u, v) : Bool`.

**Observations.** `findroot`, `path_aggregate`, `lca`, `connected`, and the `parent` relation derived from them.

**Invariants.**
1. `parent` is acyclic.
2. Every cached aggregate equals the ordered fold of the abstract path segment it summarises, in both orientations, where it is kept.
3. Lazy reversal flags, once fully applied, give exactly the abstract orientation.

**Cost guarantees.** Every operation runs in amortised O(log n), over any sequence of m operations: O((m+n) log n) total. Worst-case per-operation bounds are not required. An implementation achieving them must say so.

**Proof obligations.**
1. Each operation implements its stated effect on (`parent`, `val`). Each failure is reported exactly when its condition holds.
2. Aggregate correctness for a **non-commutative** monoid, including after `evert`. Reversal must swap the forward and backward aggregates.
3. Representation independence: any two concrete states with the same (`parent`, `val`) give identical observations.
4. Acyclicity is preserved. Neither `link` nor `evert` can create a cycle.
5. Amortised O(log n) bound (access lemma or potential argument), or an explicit statement of what is proved instead.

**Example run.** Values (string monoid, concatenation): 1:"a", 2:"b", 3:"c", 4:"d".
1. `link(2,1)`, `link(3,2)`, `link(4,1)`.
2. `path_aggregate(3) = "cba"`. `path_aggregate(4) = "da"`. `lca(3,4) = 1`.
3. `evert(3)`. Now parent(2)=3, parent(1)=2, parent(4)=1.
   - `findroot(4) = 3`.
   - `path_aggregate(4) = "dabc"`.
4. `cut(1)`. The trees are now {3,2} (root 3) and {1,4} (root 1).
   - `path_aggregate(4) = "da"`.
   - `connected(4,2) = false`.
   - `lca(4,2) = Err(DifferentTrees)`.
5. `link(1,4) = Err(WouldCreateCycle)`. `link(4,3) = Err(NotRoot(4))`.
6. `link(1,3)`. Now `path_aggregate(4) = "dac"` and `lca(4,2) = 3`.

---

## C4. Suffix automaton (directed acyclic word graph), built online (Blumer et al.)

**Parameters.** A finite alphabet Σ.

**Carrier / concrete state.**
- A set of states Q, an initial state `q0`, and a partial transition function `δ : Q × Σ ⇀ Q`.
- `len : Q → ℕ` and suffix link `link : Q∖{q0} → Q`.
- `last ∈ Q`.
- Optionally, occurrence counts `cnt : Q → ℕ`.

**Abstract denotation.**
- The word `w ∈ Σ*` read so far.
- Its factor set `F(w)`, the set of substrings including ε.
- For each factor u, its end-position set `endpos_w(u) ⊆ {0..|w|}`.

The accepted language (with terminal states) is `Suff(w)`.

**Identity semantics (subtle).**
- **States are identified with equivalence classes of factors under `u ~ v ⇔ endpos(u) = endpos(v)`.** A state is not "a string". It is a set of factors, namely the suffixes of its longest member, with lengths in `(len(link q), len q]`.
- Two automata are the same iff they are isomorphic as DFAs, with initial states and terminal sets matching. State names are irrelevant.
- The whole structure denotes w. The factor set determines w, since w is its unique longest factor.
- **Clone** states, created on extension, represent a split of a class: an existing state's endpos class splits once w grows.

**Operations.**
- `init : SAM` (w = ε).
- `extend : SAM × Σ → SAM` (w := w·c). Errors: `NotInAlphabet`.
- `contains : SAM × Σ* → Bool` (u ∈ F(w)).
- `count : SAM × Σ* → ℕ`. This is |endpos(u)| for u ≠ ε, i.e. the number of occurrences, and 0 if u ∉ F(w). By convention, `count(ε) = |w| + 1`.
- `first_end : SAM × Σ* → Result<ℕ>`, the minimum end position. Errors: `NotAFactor`.
- `distinct_factors : SAM → ℕ` (= |F(w)∖{ε}|).
- `is_suffix : SAM × Σ* → Bool`.
- `state_of : SAM × Σ* → Result<Q>`. Errors: `NotAFactor`.

**Observations.** All of the query operations above. Two automata are observationally equal iff they denote the same w.

**Invariants.**
1. The automaton is the minimal DFA for Suff(w).
2. `len(link q) < len q`. Suffix links form a tree rooted at q0.
3. `distinct_factors = Σ_{q≠q0} (len q − len(link q))`.
4. Size bounds for |w| = n: |Q| ≤ max(1, 2n−1), and |δ| ≤ 3n−4 for n ≥ 3.
5. Terminal states are exactly those on the suffix-link chain from `last`.

**Cost guarantees.**
- Construction over n characters: O(n) total time for constant |Σ|, i.e. amortised O(1) per `extend`. With map transitions, O(n log|Σ|).
- `contains`, `state_of`, `count` (once counts are finalised): O(|u|).
- Counts are finalised in O(n) by propagating along suffix links in decreasing `len`. A construction must say whether counts are maintained incrementally or finalised on demand, and what each costs.

**Proof obligations.**
1. Language: the automaton accepts exactly Suff(w), and its partial runs accept exactly F(w).
2. State identity: every state corresponds to exactly one endpos class. A clone has the correct `len` and transitions, and redirected transitions preserve the class correspondence.
3. Minimality, and hence identity up to isomorphism.
4. The size bounds (inv. 4).
5. Amortised linear construction.
6. `count` and `first_end` correctness.

**Example run** (w = "abb").

Construction:
- After "a": states 0 (len 0) and 1 (len 1, link 0). Transition 0 –a→ 1.
- After "ab": state 2 (len 2). 1 –b→ 2 and 0 –b→ 2. link(2) = 0.
- After "abb": new state 3 (len 3), with 2 –b→ 3. From 0, the existing transition 0 –b→ 2 has len(0)+1 = 1 ≠ len(2) = 2, so **clone** state 4 (len 1, transitions copied from 2: 4 –b→ 3, link(4) = 0). Redirect 0 –b→ 4. Set link(2) = 4 and link(3) = 4.

Resulting classes:

| State | Factors | endpos |
|-------|---------|--------|
| 0 | {ε} | — |
| 1 | {a} | {1} |
| 2 | {ab} | {2} |
| 3 | {abb, bb} | {3} |
| 4 | {b} | {2,3} |

Queries:
- `distinct_factors` = 1 + 1 + 2 + 1 = 5 (a, b, ab, bb, abb).
- `count("b") = 2`, `count("bb") = 1`.
- `first_end("b") = 2`. `first_end("ba") = Err(NotAFactor)`.
- Terminal states {3, 4, 0}. So `is_suffix("bb") = true` and `is_suffix("ab") = false`.
- `state_of("bb") = state_of("abb")`: same state, because the endpos classes coincide.

---

## C5. LSM-tree with merge operators, range tombstones, WAL and leveled compaction

**Parameters.**
- A total order on keys K and a value type V.
- A merge-operator triple:
  - `FullMerge : V⊥ × Δ⁺ → Result<V>`, where `V⊥ = V ∪ {⊥}`.
  - `PartialMerge : Δ × Δ → Δ` (optional).
  - Error `MergeOperatorFailure`.
- Fan-out T, number of levels L, L0 file limit `L0_stop`.

**Carrier / concrete state.**
- A write-ahead log (WAL).
- An active memtable and immutable memtables.
- Level L0, containing SSTables whose key ranges may overlap.
- Levels L1..Ln, each a sorted run of non-overlapping SSTables.
- Each entry is `(key, seq, kind ∈ {Put v, Del, Merge δ})`. Range tombstones are `(lo, hi, seq)` over `[lo, hi)`.
- Per-SSTable block checksums and Bloom filters.
- A manifest naming the live files.
- A monotone global sequence counter.

**Abstract denotation.** A finite partial map `K ⇀ V`, obtained by applying all acknowledged writes in `seq` order:
- `Put` sets the value.
- `Del` removes the key.
- `DeleteRange` removes all keys in `[lo,hi)`.
- `Merge δ` sets `k ↦ FullMerge(current(k), [δ])`, where `current(k)` may be ⊥.

Batches of consecutive merges must agree: `FullMerge(b, [δ1..δn]) = FullMerge(FullMerge(b,[δ1..δn−1]), [δn])`.

**Identity semantics.**
- Two engine states are the same database iff they denote the same map and have the same durable prefix (see crash semantics).
- File layout, number of versions retained, which level a key is in, and whether operands are collapsed are **not** observable, except through cost.
- Sequence numbers are internal. They are not observable as data.

**Operations.**
- `put(k, v, sync?)`, `delete(k, sync?)`, `delete_range(lo, hi, sync?)`, `merge(k, δ, sync?)` → `Ok(seq)`.
  - Errors: `WriteStall` (the L0 count reached `L0_stop`, or the memtable budget is exhausted and flush cannot proceed); `IOError`.
  - `delete_range` with lo ≥ hi fails with `InvalidRange`.
- `write_batch([ops], sync?)` → Ok. The batch is atomic: all or none of it is visible and durable.
- `get(k)` → `Ok(V⊥)`.
  - Errors: `Corruption` (checksum mismatch on a block needed for the answer); `MergeOperatorFailure`.
- `iterator(lo, hi)` → a stream of `(k, v)` in key order. It observes a single consistent point (pinned at creation), even while flushes and compactions run concurrently.
- `flush()`, `compact(range)`: background operations. They change no observation.

**Observations.** `get`, iterator contents, error results, `seq` returned by writes (for ordering only).

**Invariants.**
1. Within each L≥1 level, SSTables are disjoint and sorted.
2. For a given key, the newer versions sit in the memtable, then L0 by file age, then lower levels. The highest seq always wins.
3. A point tombstone or range tombstone with sequence s hides exactly the entries for covered keys with seq < s.
4. Compaction may drop a tombstone, or a version shadowed by a newer one, only if no live iterator pins a sequence number that could still see it. It may drop a tombstone itself only at the bottommost level that could hold older data for that key range.
5. Merge operands may be collapsed with PartialMerge only if associativity holds for that operator. They collapse into a base value only once the base (Put, Del or bottom-of-tree) is reached.

**Cost guarantees (to be expressed).**
- Leveled write amplification is O(T·L).
- A point lookup probes at most (#L0 files + L) runs. With Bloom filters at false-positive rate p, the expected I/Os for a missing key are ≤ (#runs)·p.
- A range scan costs O(#runs + output/blocksize) I/Os.
- Space amplification is about 1 + 1/T for leveled compaction.

**Crash / failure semantics.**
- After a crash, recovery yields the state after **some prefix** of the acknowledged write sequence (no holes). That prefix includes every write acknowledged with `sync=true`, and every write before it.
- `write_batch` is never partially applied.
- A checksum failure must surface as `Corruption`. It must never be returned as a wrong value.
- A compaction that fails (I/O error) leaves the manifest pointing to the old files. Denotation is unchanged.

**Proof obligations.**
1. Read-path correctness: `get` and iterators equal the denotation obtained by replaying writes in seq order, with range tombstones applied correctly against older and newer entries.
2. Compaction and flush preserve the denotation (invariants 4 and 5), including tombstone dropping and operand collapsing.
3. Merge-operator laws: state exactly which laws the construction needs, and show that collapsing is sound under them.
4. Crash recovery prefix property, durability of synced writes, and batch atomicity.
5. Corruption is never silent.
6. Iterator consistency under concurrent flush and compaction.
7. Cost guarantees expressed, and proved or explicitly marked.

**Example run** (merge operator: integer addition; `FullMerge(⊥, ds) = Σds`, `FullMerge(b, ds) = b + Σds`).
1. `put(a,1)` → seq 1. `merge(a,+2)` → seq 2. `get(a) = 3`.
2. Flush to L0.
3. `delete_range(a,c)` → seq 3. `get(a) = ⊥`.
4. `put(b,5)` → seq 4, with sync. `get(b) = 5`, because seq 4 > 3.
5. `merge(a,+3)` → seq 5, without sync. `get(a) = 3` (that is, ⊥ + 3).
6. Iterator I opened here yields `[(a,3),(b,5)]`.
7. `put(a,100)` → seq 6. I still yields a=3, while `get(a) = 100`.
8. Close I. Full compaction to the bottom level can drop entries 1, 2, 3 and 5. The denotation is unchanged.
9. Crash immediately after seq 6 (unsynced): recovery yields the state after prefix 1..4, 1..5 or 1..6. It never yields a=103, never a missing b, and never a state containing 6 but not 5.

---

## C6. Segmented inverted index with near-real-time search and commit points (Lucene-style)

**Parameters.**
- A tokenizer producing token sequences per field.
- A scoring function (BM25) with parameters k1 and b.
- A merge policy.

**Carrier / concrete state.**
- A set of immutable **segments**. Each holds: a term dictionary; posting lists of segment-local docIDs with term frequencies and positions; stored fields; norms; per-segment statistics.
- Per-segment **live-docs** bitsets, versioned by deletion generation.
- An in-memory buffer of pending documents and buffered deletes, tagged with sequence numbers.
- Commit points `segments_N` listing segments plus deletion generations. The highest fully written and checksum-valid N is the current commit.
- A single-writer lock.

**Abstract denotation.** A finite set of live documents. Each document has an external key `id` (a designated field) and a map `field → token sequence`. Queries denote sets of live documents:
- term(f,t): documents whose field f contains t.
- phrase(f,[t1..tk]): documents with consecutive positions.
- Boolean AND / OR / NOT.

**Identity semantics (subtle).**
- **Document identity is the external `id`, not the internal docID.** Internal docIDs are segment-local, and they are renumbered by merges.
- Two index states are the same iff their live-document sets are equal.
- **Scores are not part of identity.** BM25 statistics (docFreq, avg field length) count deleted-but-not-yet-merged documents. So equal live sets can give different scores, and merging can change scores without changing any hit set. A construction must model this explicitly. It must not claim scores are a function of the denotation.

**Operations.**
- `add_document(doc)` → `Ok(seq)`. Errors: `TooManyDocs` (more than 2³¹−1 docs per index); `IOError`.
- `update_document(id, doc)` → `Ok(seq)`. Equivalent to delete-by-term(id) then add. **Atomic** with respect to every searcher.
- `delete_by_term(f, t)` and `delete_by_query(q)` → `Ok(seq)`. These delete only matching documents whose add has a **lower** sequence number than the delete.
- `refresh()` → `Searcher`. Near-real-time: makes all operations so far visible to **new** searchers. It does not make them durable.
- `commit()` → Ok. Errors: `IOError`, after which the previous commit remains current. Writes the segments and live-docs files, fsyncs them, then atomically publishes `segments_N+1`.
- `rollback()`: discards everything since the last commit.
- `merge()` (background, or `force_merge(k)`): rewrites segments, expunges deleted documents and renumbers docIDs. Errors: `IOError` or `DiskFull` (the merge is abandoned, and the index stays as before the merge).
- `open_writer()`. Errors: `LockObtainFailed` if another writer holds the lock.
- `open_reader(commit)`. Errors: `CorruptIndex` (checksum failure) or `IndexNotFound`.
- `Searcher.search(q, k)` → the top-k `(id, score)` pairs and the total hit count.

**Observations.** Hit sets (by id), hit counts, scores (noted as layout-dependent), stored fields, the set of commit points.

**Invariants.**
1. A segment is immutable once written. Only new live-docs generations are added.
2. Posting lists are strictly increasing by docID. Positions are strictly increasing within each document.
3. If ids are only ever written via `update_document`, every searcher sees at most one live document per id.
4. A searcher is a point-in-time view. Its results never change after it is opened.

**Cost guarantees (to be expressed).**
- A term query costs O(|posting list|), with skip lists for conjunctions: O(min list · log) in the best case.
- Under a tiered merge policy with factor F, each document is rewritten O(log_F N) times (write amplification).
- `refresh` costs are proportional to buffered data, not to index size.

**Crash semantics.**
- After a crash, opening the index yields exactly the state of the last successfully published commit.
- A partially written `segments_N+1` is ignored.
- No state mixes segments from two commits.

**Proof obligations.**
1. Searcher isolation (inv. 4) under concurrent indexing, refresh and merges.
2. Update atomicity: no searcher sees 0 or 2 live documents for an updated id. (Showing 0 is allowed only if the id was absent before.)
3. Merges preserve every hit set for every query and renumber docIDs consistently. The external-id identity survives renumbering.
4. Commit atomicity and crash recovery to the last commit. Rollback correctness.
5. Phrase-query correctness from positions.
6. Score dependence on physical layout is modelled explicitly, and hit sets are proved independent of it.
7. Sequence semantics of deletes: a delete never removes a document added after it.

**Example run.**
1. add d1 `{id:1, body:"the quick brown fox"}`. add d2 `{id:2, body:"quick brown dogs"}`. `refresh` → S1.
2. `update_document(1, {id:1, body:"lazy fox"})`. On S1, term "quick" → {1,2}, and phrase "brown fox" → {1}.
3. `refresh` → S2. Term "quick" → {2}. Term "fox" → {1}. Phrase "brown fox" → {}. S1 is unchanged.
4. On S2, docFreq("quick") may still be 2, because old d1 is deleted but not merged. After `force_merge(1)` and refresh → S3, docFreq("quick") = 1. Hit sets are identical across S2 and S3, but scores may differ.
5. add d5 `{id:5}`. `delete_by_term(id,5)`. add d5' `{id:5, body:"x"}`. refresh: exactly d5' is live.
6. `commit()`. add d3 `{id:3}`. refresh (d3 is visible). Crash. Reopen: d3 is absent, and d5' and the updated d1 are present.

---

## C7. ARIES-recoverable B+-tree with transactions, savepoints and nested top actions

**Parameters.**
- Page size and leaf capacity c.
- A buffer pool with **steal** and **no-force** policies.
- Strict two-phase locking on keys, with next-key locking for ranges.

**Carrier / concrete state.**
- Disk pages, each with a `pageLSN`: B+-tree leaves and internal nodes.
- A buffer pool.
- A write-ahead log of records `(LSN, txid, prevLSN, type, page, redo, undo)`, where type ∈ {begin, update, CLR(undoNextLSN), commit, abort, end, dummy-CLR (nested top action end), begin_ckpt, end_ckpt(TxnTable, DirtyPageTable)}.
- `flushedLSN`.
- A transaction table and a dirty page table (`recLSN`).
- A lock table.

**Abstract denotation.**
- The committed state is a finite ordered map `K ⇀ V`, equal to the effects of committed transactions applied in a serial order consistent with their conflicts.
- Each active transaction additionally sees its own uncommitted effects.

**Identity semantics.**
- Two database states are the same iff their committed maps are equal, and (for in-flight comparison) each active transaction's view is equal.
- Page layout, split history, which page holds a key, and log contents are not observable, except through cost.
- A key's identity is its value in K. It is **not** its (page, slot) position. Splits move keys between pages, which is why undo must be logical.

**Operations.**
- `begin()` → T.
- `insert(T, k, v)` → Ok. Errors: `DuplicateKey`; `Deadlock` (T is chosen as victim and rolled back); `LockTimeout`.
- `delete(T, k)` → Ok. Errors: `NotFound`, `Deadlock`, `LockTimeout`.
- `update(T, k, v)` → Ok. Errors: `NotFound`, `Deadlock`, `LockTimeout`.
- `lookup(T, k)` → `V⊥`.
- `range(T, lo, hi)` → an ordered list. This is phantom-protected: repeating it within T gives the same result.
- `savepoint(T)` → S.
- `rollback_to(T, S)` → Ok. Errors: `UnknownSavepoint`. Undoes T's effects after S, writes CLRs, and keeps T active and its earlier locks.
- `commit(T)` → Ok. Returns only after the log is forced through T's commit record. Group commit is allowed.
- `abort(T)` → Ok.
- `crash()` (environment): loses the buffer pool and the unflushed log tail.
- `restart()`: analysis, then redo (repeating history from the minimum recLSN), then undo of losers.

**Invariants.**
1. **WAL rule**: a page is written to disk only if `flushedLSN ≥ pageLSN`.
2. **Commit rule**: commit is acknowledged only once `flushedLSN ≥ commitLSN`.
3. `pageLSN` is monotone per page. Redo applies a record to a page iff `pageLSN < LSN`.
4. B+-tree invariants: keys are sorted, all leaves are at equal depth, and separators are correct. Underflow handling may be lazy, but it must be stated.
5. CLRs are redo-only and never undone. `undoNextLSN` skips already-compensated work.
6. Structure modifications (splits) run as **nested top actions**. Once the dummy CLR is logged, a split survives the rollback of the enclosing transaction. An incomplete split is rolled back physically.

**Cost guarantees.**
- Point operations: O(log_B N) page accesses.
- Commit: one log force (amortisable by group commit).
- Restart: O(log length since the last checkpoint's minimum recLSN) for redo, plus the losers' undo work.
- Rollback: proportional to the work being undone.

**Crash semantics.** After `crash(); restart()`:
- The committed map equals the effects of exactly the transactions whose commit record was durable.
- No loser effect remains.
- The tree satisfies invariant 4.

**Proof obligations.**
1. Atomicity and durability: the restart outcome equals the committed-only state, for a crash at any log position and any set of stolen or unwritten pages.
2. Idempotence of redo via `pageLSN`: replaying any record twice is harmless.
3. Logical undo: an undo is correct even after the key's page was split, possibly by another transaction's activity, between the do and the undo.
4. Nested top actions: a completed split is never undone by a later rollback. An incomplete split leaves no structural damage.
5. Partial rollback: `rollback_to` followed by further work and `commit` yields exactly the effects before S plus the effects after the rollback.
6. Serializability, including phantom protection via next-key locking.
7. Cost guarantees expressed.

**Example run.** Leaf capacity c = 4. The initial committed tree is a single leaf {5, 15, 30}.
1. T1: `insert(10)` → leaf {5,10,15,30}.
2. T1: `S = savepoint`. T1: `insert(12)` → overflow. Split as a nested top action into L1 {5,10} and L2 {12,15,30} with separator 12; the dummy CLR is logged. Then `rollback_to(S)`: logically delete 12 from L2 and write a CLR. The split stays: L1 {5,10}, L2 {15,30}.
3. T1: `insert(20)` → L2 {15,20,30}.
4. T2: `insert(25)` → L2 {15,20,25,30}. T2 commits, and the log is forced.
5. Crash. T1 is uncommitted. Some pages may already have been stolen to disk.
6. Restart: redo everything (repeating history). Undo T1 logically: delete 20 from wherever it now lives, then delete 10. 12 is skipped via `undoNextLSN`.
7. Committed map = {5, 15, 25, 30}. The two-leaf structure may remain, and that is valid.
8. A second `insert(T3, 25)` → `Err(DuplicateKey)`.

---

## C8. ABD multi-writer atomic register over crash-prone replicas (Attiya–Bar-Noy–Dolev; multi-writer extension)

**Parameters.**
- n server replicas, of which at most f < n/2 may crash (crash-stop).
- Any number of clients, which may also crash.
- Asynchronous reliable channels between correct processes.
- Initial value v0.

**Carrier / concrete state.**
- Each server s holds `(ts_s, val_s)`, where `ts = (counter ∈ ℕ, writerId)` is ordered lexicographically.
- Clients hold transient operation state.

**Abstract denotation.** A single **linearizable read/write register**, whose value is a function of the linearized history.

**Identity semantics.**
- The register's identity is its value at each point in the linearization. Replica states need not agree.
- Two system configurations are equivalent iff every possible future read, given no new writes, must return the same value. That value is the one with the maximal ts present on a majority-intersecting set, as made precise by the protocol.
- Written values are identified by their timestamp, not by their contents. Two writes of the same value are distinct events.

**Operations.**
- `write(v)` by writer w.
  - Phase 1: query a majority for ts and take the maximum c.
  - Phase 2: send `((c+1, w), v)` to all servers and wait for acks from a majority. Servers adopt the pair iff its ts is greater than their own.
  - Returns Ok.
- `read()`.
  - Phase 1: query a majority for (ts, val) and select the pair with maximal ts.
  - Phase 2 (**write-back**): propagate that pair to a majority and wait for acks.
  - Returns val.
- Failure behaviour: if fewer than a majority of servers are reachable, the operation **does not return** (blocks). It never returns a wrong value. A client crash leaves a partial operation, which may or may not take effect.

**Observations.** The returned values and the real-time order of invocation and response events.

**Invariants.**
1. Every server's ts is monotone non-decreasing.
2. Timestamps chosen by distinct writes are distinct.
3. After a write or read completes with pair (t, v), a majority holds ts ≥ t.

**Cost guarantees.**
- Writes and reads each take 2 round trips and O(n) messages.
- Liveness holds iff a majority of servers is correct and reachable.

**Proof obligations.**
1. Linearizability of every execution with at most f crashes, including incomplete operations of crashed clients.
2. Quorum intersection is the key lemma. Show where f < n/2 is used, and give a counterexample for f ≥ n/2.
3. Necessity of read write-back: without it there is a new–old inversion. Give the counterexample.
4. Uniqueness and monotonicity of timestamps (inv. 1–2), and why multiple writers need the writerId tiebreak and the query phase.
5. Safety never depends on timing. Liveness requires a majority.

**Example run** (n=3, f=1, initial ts (0,–), value ⊥).
1. Writer w1 runs `write(x)`. Phase 1 reads {s1,s2} and gets max counter 0. Phase 2 delivers `((1,w1), x)` to s1 only, then w1 crashes.
2. R1 runs `read()`. It queries {s1,s2} and sees (1,w1):x at s1. It writes back to {s1,s2}, gets acks and returns x.
3. R2 (which starts after R1 returned) queries {s2,s3}. s2 has (1,w1):x, so it returns x.
4. **Without write-back**, R2 could return ⊥ after R1 returned x, which is not linearizable. This must be shown impossible with write-back.
5. Writer w2 then runs `write(y)`. It sees max counter 1 and uses (2,w2). Every subsequent read returns y.
6. If s1 and s2 both crash, any later operation blocks. It does not return.

---

## C9. Replicated multi-value register with dotted causal contexts (Dynamo/Riak-style "siblings")

**Parameters.** A replica set R. Each client operation goes through some replica r ∈ R.

**Carrier / concrete state per replica.**
- `(Sib, CC)`.
- `Sib ⊆ Dot × Value` is the set of siblings. A dot `(r, n)` uniquely names one write event.
- `CC : R → ℕ` is the causal context, a version vector. It denotes the down-closed dot set `{(r,n) | n ≤ CC[r]}`.

**Abstract denotation.** A **multi-value register**. Let the set of write events be partially ordered by causality, where a write causally follows everything in the context its client presented. The register's value is the set of **maximal** writes among those delivered: concurrent writes all survive.

**Identity semantics.**
- Write events are identified by their dot, not by their value. Two concurrent writes of the same value are two siblings.
- Two replica states are the same iff they have equal `Sib` (as dot-value pairs) and equal `CC`.
- Two replicas are *converged* iff their states are equal. Equality of the visible value set alone is not sufficient.

**Operations.**
- `get(r)` → `(values(Sib_r), ctx = CC_r)`. The context is opaque to clients.
- `put(r, v, ctx)` → Ok.
  - Let `n = max(CC_r[r], ctx[r]) + 1` and `d = (r, n)`.
  - `Sib_r := {(d',v') ∈ Sib_r | d' ∉ ctx} ∪ {(d, v)}`.
  - `CC_r := CC_r ⊔ ctx ⊔ {d}`.
  - Failure: `ReplicaUnavailable` (the client may retry elsewhere).
  - A **blind put** (empty ctx) is allowed. It must create a sibling, not overwrite.
- `sync(r, s)`: replica s merges r's state.
  - `Sib := {(d,v) ∈ Sib_s | d ∈ dots(Sib_r) ∨ d ∉ CC_r} ∪ {(d,v) ∈ Sib_r | d ∉ CC_s}`.
  - `CC := CC_s ⊔ CC_r`.
- `delete(r, ctx)` = `put` of a tombstone value that is hidden from `get`'s value set. It is still a dot.

**Observations.** `get` value sets. The "siblings count".

**Invariants.**
1. Every sibling's dot is in CC.
2. No sibling's dot is covered by the context of a write that superseded it.
3. `CC` remains a version vector (down-closed).
4. Merge is a join: commutative, associative and idempotent.

**Cost guarantees.**
- Metadata size is O(|R| + |Sib|), independent of the number of clients. This is the point of server-issued dots, compared with per-client version vectors.
- Sibling count is bounded by the number of genuinely concurrent writes. There is no "false concurrency" from replays or retries with the same context.

**Failure semantics.**
- Replicas may be partitioned for arbitrary time. After reconnection, `sync` in any order and multiplicity converges.
- A put retried with the same ctx at the same replica creates a new dot. The spec must state whether retries are de-duplicated. Default: they are not; idempotency is the client's responsibility.

**Proof obligations.**
1. Merge is a join-semilattice operation. Replicas converge under any delivery order and duplication.
2. No lost updates: a write survives until a write whose context covers its dot is merged.
3. No false concurrency: writes that are causally ordered via contexts never coexist as siblings.
4. The denotation equals the maximal-elements set of the causal order of delivered writes.
5. Metadata bound O(|R| + |Sib|).
6. Contrast: show that a scheme storing one value per key with per-server version vectors and last-writer-wins loses one of two concurrent blind writes, and that this design does not.

**Example run.**
1. At replica A: client1 `get` → ({}, {}). client1 `put(v1, {})` → dot (A,1). client2 does a blind `put(v2, {})` → dot (A,2).
2. `get(A)` → values {v1, v2}, ctx {A:2}. Concurrent writes are both kept.
3. client3 `put(v3, {A:2})` → dot (A,3). Sib_A = {(A,3):v3}.
4. Meanwhile at replica B: `put(w, {})` → dot (B,1).
5. `sync(B, A)` → Sib_A = {(A,3):v3, (B,1):w}, CC_A = {A:3, B:1}.
6. `sync(A, B)` → B's state is equal to A's.
7. `get` → {v3, w}. `put(z, {A:3, B:1})` at B → {(B,2):z}. After sync, both replicas hold {z}.
8. Re-delivering the old state from step 1 to A changes nothing: (A,1) and (A,2) are covered by CC_A and absent from Sib_A.

---

## C10. Michael–Scott lock-free FIFO queue with hazard-pointer memory reclamation

**Parameters.**
- P threads, each with K = 2 hazard-pointer slots, so H = P·K hazard pointers in total.
- Retire-scan threshold R (for example R = 2H).
- An allocator that may fail.

**Carrier / concrete state.**
- A singly linked list of nodes `(value, next)`.
- A permanent dummy-at-head discipline: `Head` points to the dummy, and the first real element is `Head.next`.
- `Tail` points to the last node or the one before it (it lags by at most one).
- Per-thread hazard slots and retire lists.
- The free pool.

**Abstract denotation.** A FIFO sequence `Q ∈ Value*`. Operations are **linearizable** with respect to the sequential queue specification.

**Identity semantics.**
- Queue identity is the abstract sequence.
- Each enqueued element is identified by its **enqueue event**, not its value. Duplicate values are distinct elements, and each is dequeued exactly once.
- Node addresses are not observable. They may be reused after reclamation, which is exactly the ABA hazard.

**Operations.**
- `enqueue(v)` → Ok. Errors: `OutOfMemory` (node allocation failed; the queue is unchanged).
- `dequeue()` → `Ok(v)` or `Empty`. `Empty` is an observable outcome, not an error.
- Memory: `retire(node)` (internal), `scan()` (internal; frees retired nodes that no hazard pointer protects).

**Linearization points.**
- `enqueue`: the successful CAS of `last.next` from null to the new node.
- Successful `dequeue`: the successful CAS of `Head`.
- `Empty` dequeue: the read of `Head.next = null`, performed while `Head` was validated unchanged.

**Observations.** The results of operations, and their invocation/response real-time order.

**Invariants.**
1. The list from Head is acyclic and reaches Tail. `Tail` is Head's last or second-to-last node.
2. Nodes reachable from Head are never freed.
3. A node is freed only if it has been retired and no hazard pointer has protected it continuously since before its retirement.
4. Hazard publication is validated: a thread re-reads the source pointer after publishing the hazard.

**Cost / progress guarantees.**
- **Lock-freedom**: in any infinite execution, infinitely many operations complete.
- Retired-but-unfreed nodes ≤ P·(R + H) at any time. That is bounded garbage, independent of the number of operations.
- `scan` is amortised O(1) per retired node (expected, with a hash set of hazards).
- `enqueue` and `dequeue` are O(1) steps when uncontended.

**Failure semantics.**
- A thread may stall or crash at any point. Other threads still make progress (lock-freedom).
- A stalled thread holding hazard pointers prevents reclamation of at most K nodes.
- `OutOfMemory` leaves Q unchanged.

**Proof obligations.**
1. Linearizability with the stated linearization points, including the lagging-Tail helping step.
2. ABA-freedom: no CAS succeeds on a reused address in a way that corrupts the list. Give the concrete ABA counterexample without hazard pointers.
3. Memory safety: no thread dereferences a freed node (inv. 2–4).
4. Lock-freedom.
5. Bounded garbage (the P·(R+H) bound), or an explicitly stated weaker bound.
6. Element identity: each enqueue event is dequeued at most once, and FIFO order holds per linearization.

**Example run.**
1. Initial Q = [] (dummy only). T1 runs `enqueue(a)`, then `enqueue(a)`. Q = [a, a], with two distinct elements.
2. T2 and T3 run concurrent `dequeue()`s. One returns a (element 1), the other returns a (element 2). Neither returns `Empty`. Neither element is returned twice.
3. T4 `dequeue()` runs concurrently with T5 `enqueue(c)` on an empty queue. The result may be `Empty` or `c`. If it is `Empty`, the history linearizes T4 before T5's enqueue. A later `dequeue()` must then return c.
4. ABA scenario without hazard pointers:
   - T6 reads Head = n1 and n1.next = n2, then is preempted.
   - Others dequeue n2's element and then the next one. n1 and n2 are retired and freed, and n1's address is reallocated as a new tail node.
   - T6's `CAS(Head, n1, n2)` succeeds and makes the freed n2 the head.
   With hazard pointers protecting n1 and n2, n1 cannot be freed while T6 holds the hazard, so the CAS fails or is safe. The construction must show this.
5. Allocation fails during `enqueue(d)` → `OutOfMemory`. Q is unchanged.

---

## C11. fsync error semantics ("fsyncgate"): lost writeback errors and the illusion of durability

**Scenario.** A buffered-I/O file system with a page cache. The device suffers a **transient write error** during writeback. On widely deployed kernels:
- The failed dirty pages are marked clean, or discarded, after the error.
- The error is reported to a given open file description **at most once**.
- A later `fsync` returns success even though the data never reached the disk.
- Reads may keep returning the cached, never-persisted data until the page is evicted. After eviction they return the old disk contents.

This is the failure that led PostgreSQL (2018) to treat any fsync failure as fatal.

**Carrier / state.**
- Per file and page p:
  - `disk[p]`: the durable content.
  - `cache[p] ∈ ⊥ | (content, dirty ∈ {dirty, clean})`.
- Per file: an error sequence counter `errseq`.
- Per open file description fd: `seen[fd]`, the last errseq reported to it.
- Device behaviour: each writeback attempt is `Ok` or `EIO`, chosen adversarially.

**Abstract denotation.** Two views must be distinguished:
- The **visible view** `vis(p) = cache[p].content if cached, else disk[p]`.
- The **durable view** `disk[p]`, which is what survives a crash.

The application's correctness claim is about which of its *acknowledged* states are guaranteed to be within the durable view.

**Identity semantics.** Two file states are the same only if **both** views agree. States with identical visible content and different durable content are different states. The scenario turns on such pairs.

**Operations.**
- `open(file)` → fd. Initialise `seen[fd]`. The policy is a model parameter:
  - **P1**: `seen = current errseq`. A new fd never sees older errors.
  - **P2**: `seen = (errseq if the error was already reported to anyone, else errseq−1)`. The first opener sees an unreported error.
  The construction must handle at least P1, and state its behaviour under P2.
- `write(fd, p, data)` → Ok. Sets `cache[p] = (data, dirty)`.
- `read(fd, p)` → `vis(p)`.
- `writeback(p)` (the environment, or inside fsync):
  - On Ok: `disk[p] := content` and mark the page clean.
  - On EIO: increment errseq, mark the page **clean without updating disk**. A variant may evict the page. Both variants must be admitted.
- `fsync(fd)`: write back all dirty pages of the file. Return `EIO` if errseq has advanced past `seen[fd]`, setting `seen[fd] := errseq`. Otherwise return Ok.
- `evict(p)` (environment): drops clean pages only.
- `crash()`: `cache := ⊥` everywhere. Only `disk` survives.

**Invariants (of the model).**
1. `disk[p]` changes only by successful writeback.
2. Each error increment is reported at most once per fd.
3. After a failed writeback, the page is not dirty. So no later fsync will retry it.

**Application-level contract to be checked.** An application **acknowledges** a record r as durable only if every write making up r was followed by a successful fsync on that file. The question is whether that rule suffices.

**Proof obligations.**
1. The model represents both views, and the identity of states includes both.
2. **Unsoundness of naive retry**: construct the trace "write; fsync → EIO; fsync → Ok; acknowledge; crash", and show that the acknowledged data is absent from `disk`.
3. **Read-your-writes is not evidence of durability**: show a trace in which `read` returns the new data after a successful fsync, yet a crash loses it.
4. **Soundness of the fatal-error protocol**: an application that, on any fsync `EIO`, stops acknowledging, crashes deliberately, and recovers by replaying its own write-ahead log (whose earlier fsyncs succeeded) loses no acknowledged record. State the assumptions, including that the WAL's own fsync errors are also treated as fatal.
5. Dependence on open-policy P1/P2. Under P1, show that a process which closes and reopens the file (for example a checkpointer using a fresh fd) can miss the error entirely. State the mitigation (keep fds open across the critical window, or use direct I/O with explicit error handling).
6. Express the alternative design using O_DIRECT / synchronous writes, and show which obligations it discharges.

**Example run.**
1. `disk[p] = "OLD"`. fd1 = open. `write(fd1, p, "NEW")`.
2. Background writeback hits EIO: errseq 0→1, page clean with "NEW" in cache, disk still "OLD".
3. fd2 = open (under P1, `seen[fd2] = 1`).
4. `fsync(fd2)` → **Ok**. `fsync(fd1)` → **EIO**. `fsync(fd1)` → **Ok**.
5. `read(fd1, p)` → "NEW".
6. `evict(p)`. `read(fd1, p)` → "OLD".
7. Without the eviction, `crash()` instead → `disk[p] = "OLD"`.

An application that acknowledged after step 4's second fsync has lost an acknowledged write.

---

## C12. Split-brain under leases: process pauses, bounded clock drift and fencing tokens

**Scenario.** A lock or leader-lease service grants exclusive leases with a time-to-live (TTL) to clients, which then write to a shared storage service.
- Clients may pause for arbitrarily long periods (GC, VM suspension, page faults).
- Networks may partition and delay messages without bound.
- Each local clock drifts at a bounded rate ρ < 1: a real duration Δ measures locally in [(1−ρ)Δ, (1+ρ)Δ].
- There is no global clock.

**Carrier / state.**
- Lock service: `holder ∈ ⊥ | client`, `granted_at` (service-local time), `next_token ∈ ℕ`. It is replicated by consensus, so `next_token` survives failover.
- Client c: `token_c`, `lease_start_c` (the local time at which **the acquire request was sent**), and `believes_holder_c`.
- Storage: `data`, `max_token`.

**Abstract denotation.** A sequence of storage effects. The safety property is **mutual exclusion of effects**: the accepted writes, ordered by acceptance, are grouped into contiguous epochs of non-decreasing token. No write with token t is accepted after a write with token t' > t.

**Identity semantics.**
- A lease epoch is identified by its fencing token, **not** by the client identity. The same client re-acquiring gets a new epoch.
- Two storage histories are equivalent iff their sequences of (token, effect) agree.
- A client's belief that it holds the lease is not an observable fact about the system. It must not be treated as one.

**Operations.**
- `acquire(c)` → `Ok(token, ttl)`. Errors: `Busy`; `Unavailable` (no quorum).
  - The service grants iff `holder = ⊥`, or its local elapsed time since `granted_at` is ≥ TTL·(1+ρ).
  - Each grant issues `token = next_token++`, so tokens are strictly increasing.
- `renew(c, token)` → Ok. Errors: `LeaseLost`.
- `release(c, token)` → Ok. Errors: `LeaseLost`.
- `valid_c()` (client-local): true iff the local elapsed time since `lease_start_c` is < TTL·(1−ρ).
- `storage.write(token, x)` → Ok. Errors: `StaleToken` (token < max_token).
  - On Ok, `max_token := max(max_token, token)` and `data := x`.
- `storage.read()` → data.
- Environment: `pause(c, Δ)`, `partition(…)`, `crash(c)`, `failover(lock service)`.

**Invariants.**
1. Fencing tokens are strictly increasing across grants, including across lock-service failover.
2. `max_token` is monotone.
3. **Lease non-overlap in real time**: with the rules above, the real interval during which `valid_c()` is true ends no later than (send time + TTL). A re-grant happens no earlier than (grant time + TTL). So no two clients both have `valid()` true at the same real instant.

**Cost / liveness guarantees.**
- After a holder crashes or partitions, the lease becomes grantable again within TTL·(1+ρ)/(1−ρ) of real time after the grant (worst case), plus message delay.
- Each write costs one token comparison at storage.

**Proof obligations.**
1. Invariant 3 from the drift bound. Show that measuring the lease from **receipt** of the grant instead of the request **send** time breaks it.
2. **Insufficiency of leases alone**: give a trace in which, because of a pause between the `valid()` check and the write, two holders' writes interleave at storage without fencing. That is a lost update.
3. **Fencing safety without timing assumptions**: with the token check, the effect-ordering property holds under arbitrary pauses, delays, drift violations and partitions. Timing affects only liveness.
4. Token monotonicity across lock-service failover. State what is required (for example, consensus-backed or durably persisted counters) and show that a failover which resets `next_token` breaks obligation 3.
5. Liveness bound after holder failure, under the drift and delay assumptions.
6. Storage that checks `token ≤ max_token` per key rather than globally, or that does not check at all. State exactly which guarantee is lost.

**Example run** (TTL = 10 s, ρ = 0.01).
1. Real t=0: A sends acquire and receives token 33. `lease_start_A` is A's local time at send.
2. t=1: `valid_A()` = true. A prepares a write, then **pauses** from t=1 to t=15.
3. t≈10.1: the service's local elapsed time reaches 10.1 ≥ TTL·(1+ρ). B acquires token 34.
4. t=11: B writes "B1" with 34 → Ok. max_token = 34.
5. t=15: A resumes and, without re-checking, writes "A1" with 33 → **StaleToken**. data = "B1".
6. Without fencing, the write in step 5 succeeds. data = "A1", B's update is silently lost, and two "holders" have acted. This must be exhibited.
7. If A re-checks `valid_A()` at t=15, it gets false. But the check-then-act window still exists, which is why obligation 3 must rely on fencing, not on checks.
8. A lock-service failover at t=20 that reset `next_token` to 1 would let C write with token 1, which storage must reject. If storage instead accepted it after a reset of its own state, safety would be violated. Exhibit both outcomes.

---

## General acceptance criteria

A construction counts as **genuinely accommodating** a challenge only if it meets all of the following:

1. **Identity semantics preserved, not encoded.** The challenge's notion of "same state" and "same element" must be the construction's notion of equality or identity. Examples:
   - finger-tree shape is not observable (C1);
   - per-bucket multisets (C2);
   - stable node names under evert (C3);
   - endpos-class states (C4);
   - external id rather than docID (C6);
   - key rather than page slot (C7);
   - timestamp or dot rather than value (C8, C9);
   - enqueue event rather than node address (C10);
   - the pair of visible and durable views (C11);
   - token epoch rather than client (C12).

   Equality of some serialised encoding does not count, nor does a coarser or finer equality adopted silently.
2. **Every operation is defined, including every failure.** Each operation listed in the challenge is given with its signature and partiality. Every named error is produced exactly under its stated condition, with its stated effect on state (usually none). Observable non-error outcomes such as `EmptyL`, `Empty` and `Busy` stay distinct from errors.
3. **Invariants are stated and preserved.** Each invariant is formulated in the construction's own terms, and its preservation is shown for every operation, including failure paths, environment actions (crash, pause, partition, evict) and background actions (compaction, merge, flush, reclamation).
4. **Obligations are discharged or explicitly marked.** Each numbered proof obligation is either proved (formally or rigorously) or explicitly marked as assumed, partial or not discharged, with the reason. Silent omission counts as failure. Counterexample obligations must show the concrete counterexample trace.
5. **Cost guarantees are at least expressed.** Where a challenge states cost, progress or space bounds (amortised under persistence, expected, worst-case, I/O, amplification, message rounds, lock-freedom, bounded garbage), the construction must be able to state them in its own vocabulary. It should prove them or mark them as unproved. A construction that cannot even express them fails this criterion.
6. **Failure and crash semantics are modelled, not elided.** Where the challenge defines crash, corruption, partial failure, pauses, partitions or resource exhaustion, the construction must model those environment actions. It must define the surviving state, for example the durable prefix, the last commit or the durable view.
7. **No mere serialisation.** Flattening the structure into a generic finite map, table, tree or graph, and then claiming accommodation through that encoding, does not count. The construction must carry the challenge's own operations, observations, invariants and identity semantics. Representation detail must stay unobservable wherever the challenge says it is unobservable, for example shapes, layouts, internal ids and node addresses.
8. **The example run reproduces.** Executed in the construction (mechanically or by a faithful hand trace), the example run must produce exactly the stated results, including the stated non-determinism (for example "one of 1..4, 1..5, 1..6" in C5, or "Empty or c" in C10) and the stated error outcomes.
9. **Internal consistency.** The construction must not add assumptions that trivialise a challenge without declaring them. Examples: assuming a commutative monoid in C1 or C3, a single writer in C8, no pauses in C12, or no eviction in C11.
