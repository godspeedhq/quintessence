# Sealed withheld challenge set v1

- Date: 2026-12-10
- Selector: independent agent (challenge-selection agent; did not read the research repository)
- Status: SEALED. Do not disclose to the orchestrator or the foundational-discovery agents until the foundation is frozen.

## Visible set (EXCLUDED from this challenge set)

The discovery agents are shown only these four structures. None of the challenges below is one of them or a trivial variant of them:

1. Finite key-value map
2. Finite relation / table with a schema
3. Rooted ordered labelled tree (document)
4. Directed labelled graph

## Selection rationale

The challenges were chosen for diversity of hard mathematical properties, independent of any guess about the foundation. Coverage:

| # | Challenge | Main hard properties |
|---|-----------|----------------------|
| C1 | Bitemporal relation | time and history, two independent time axes, interval coalescing, non-destructive correction |
| C2 | Replicated sequence CRDT (RGA-style) | concurrency, merge as a join, convergence, ordering not derived from keys, tombstones |
| C3 | Count-Min sketch | probabilistic and approximate semantics, one-sided error, multiplicity, mergeability, fixed space |
| C4 | Abstract simplicial complex | global closure invariant, topology, homology invariants, identity up to isomorphism vs. labels |
| C5 | Disjoint-set forest (union-find) | identity as a quotient, representative non-canonical, amortized cost as part of the contract |
| C6 | Reduced ordered binary decision diagram (ROBDD) | canonical forms, hash-consing, structural equality equals semantic equality, sharing, order-dependent size |
| C7 | R-tree over axis-aligned rectangles | geometric/metric semantics, overlap and nearest-neighbour queries, balance invariant, non-unique valid shapes |
| C8 | Rational (regular) infinite trees with bisimulation | cyclic/infinite structure, coinductive equality, minimisation, finite presentation of infinite objects |
| C9 | Mergeable priority queue (pairing/binomial heap semantics) | multiset cardinality, order on priorities with ties, partial operations on empty, cost guarantees |

---

## C1. Bitemporal relation

**Definition.** Fix a schema of attributes A with domains, a key K subset of A, and two time domains: valid time V and transaction time T, both totally ordered, with T discrete and monotonically advancing (a clock). Let Int(X) be the set of half-open intervals [a, b) over X with a < b, where b may be the sentinel +inf. A bitemporal relation is a finite set R of tuples (t, v, tt) where t is a tuple over A, v in Int(V) is the valid-time interval, and tt in Int(T) is the transaction-time interval. Semantically, R denotes a function

  snap_R : T x V -> finite relations over A,  snap_R(x, y) = { t | exists (t, v, tt) in R with y in v and x in tt }.

**Distinguishing properties.**
- Two orthogonal time axes: "when was it true in the world" (valid) and "when did the database believe it" (transaction).
- Transaction time is append-only: past beliefs are never destroyed, only closed.
- The same denotation admits many representations (fragmented vs. coalesced intervals).

**Required operations.**
- `assert(t, v)` at current transaction time now: for all x >= now, snap(x, y) includes t for y in v (subject to key constraints, see below). Prior beliefs (x < now) unchanged.
- `retract(t, v)` at now: for all x >= now, t removed from snap(x, y) for y in v; may split existing valid intervals.
- `correct(t, t', v)`: retract then assert atomically at the same now.
- `as_of(x)`: the valid-time relation (a uni-temporal relation) believed at transaction time x.
- `valid_at(y)`: the transaction-time history of what was believed about valid time y.
- `snapshot(x, y)`: a plain relation.
- `coalesce`: produce a representation in which no two tuples with equal t and equal tt have adjacent or overlapping v (and symmetrically for tt with equal v), without changing snap.
- Temporal join and temporal aggregation (pointwise lifting of relational join/aggregation over (x, y)).

**Invariants.**
- Key constraint per point: for every (x, y), snap(x, y) satisfies key K (no two tuples share a key value).
- Transaction-time immutability: for any operation performed at now, snap(x, ·) is unchanged for all x < now.
- Every tt interval's start is a transaction time at which the corresponding operation occurred; only the open end (+inf) may be closed later, and only to a value >= its start.
- Intervals are non-empty.

**Identity semantics.** Two bitemporal relations are equal iff their snap functions are equal (denotational identity), NOT iff their tuple sets are equal. Representations differing only by interval fragmentation are the same relation. Coalesced form is a canonical representative.

**Failure / partial semantics.**
- `assert` that would violate the key constraint at some point fails atomically (no partial state) or, under an explicitly chosen policy, overrides the conflicting valid-time portions; the policy must be stated.
- Operations with transaction time < current clock are rejected (no rewriting of history).
- Empty interval arguments are rejected.

**Proof obligations for genuine accommodation.**
1. Denotational soundness: the construction's equality coincides with equality of snap functions.
2. Coalescing is idempotent, denotation-preserving, and yields a unique normal form.
3. Transaction-time immutability holds for every operation.
4. Pointwise lifting: temporal join/aggregation equals the pointwise relational operation for all (x, y).
5. Key constraint is preserved by every successful operation.
6. Restriction to a single transaction time gives a uni-temporal (valid-time) relation and restriction to a single point gives an ordinary relation; these are homomorphisms of the respective operations.

**Known relationships.** Generalises uni-temporal (valid-time or transaction-time) relations; studied in temporal database literature (e.g. TSQL2 era work, and SQL:2011 system-versioned and application-time period tables). Not a trivial variant of a relation because identity is denotational and history is immutable.

---

## C2. Replicated sequence CRDT (RGA-style)

**Definition.** A set of replicas each hold a state S. Let Id = (counter in N, replica in Rep) with a total order: (c1, r1) > (c2, r2) iff c1 > c2 or (c1 = c2 and r1 > r2), where Rep is totally ordered. A state is a finite set of elements e = (id, value, origin, deleted), where origin in Id or the root sentinel, and deleted is a boolean. The state determines a sequence via a deterministic linearisation: perform a depth-first traversal of the tree in which each element's parent is its origin, visiting children in DESCENDING id order; the visible sequence is the list of values of non-deleted elements in this traversal order.

Operations generate ids with a Lamport-style counter: a fresh id has counter strictly greater than every counter the replica has seen.

**Distinguishing properties.**
- Order is determined by causal insertion history and id tie-breaking, not by keys or values.
- Deletion leaves tombstones; the structure carries more information than its visible sequence.
- Replicas may diverge temporarily and must converge without coordination.

**Required operations.**
- `insert_after(p, value)` where p is the id of an element (visible or deleted) or root: creates a new element with origin p and fresh id; locally the new value appears immediately after p's position among visible elements (in the local state at the time of insertion).
- `delete(id)`: sets deleted = true.
- `read()`: visible sequence.
- `merge(S1, S2)`: union of element sets, with deleted flags combined by OR (elements with the same id must otherwise be identical).
- Operation-based delivery: applying an operation message to a state, assuming causal delivery (insert's origin already present; delete's target already present).

**Invariants.**
- Ids are unique across all replicas; an id determines value and origin.
- The origin relation is acyclic and every origin is present (or root).
- An element's id is greater than its origin's id (counter strictly increases).
- The deleted flag is monotone (never reverts to false).

**Identity semantics.** Two replica states are identical iff their element sets (with tombstones) are equal. Two states with the same visible sequence but different element sets are NOT the same state (they will behave differently under future concurrent operations). The visible sequence is an observation, not the identity.

**Failure / partial semantics.**
- `insert_after` with an unknown origin, or `delete` of an unknown id, is not applicable; under operation-based delivery it must be buffered until causally ready, never silently dropped or applied out of order.
- Deleting an already deleted element is a no-op (idempotent).
- Merging states containing the same id with conflicting value/origin is a protocol violation and must be detected or excluded by construction.

**Proof obligations for genuine accommodation.**
1. States form a join-semilattice under merge: merge is associative, commutative and idempotent, and operations are inflationary.
2. Strong eventual consistency: any two replicas that have received the same set of operations (in any causally consistent order) have equal states and hence equal `read()`.
3. Intention preservation for insert: immediately after a local `insert_after(p, v)`, v is directly after the element p in the traversal order (ignoring deleted status in between only as specified).
4. Linearisation is a total order on all elements, deterministic given the element set.
5. Concurrent inserts at the same origin are ordered by id descending, so later (higher counter) inserts appear first, consistently on all replicas.
6. Tombstone monotonicity and that `read()` is a function of state only.

**Known relationships.** Replicated Growable Array (Roh et al., 2011) is the basis; the formulation above is the common tree-based characterisation of RGA. Related to other sequence CRDTs (e.g. Logoot, Treedoc, YATA) and to state-based CRDTs as join-semilattices (Shapiro et al., 2011).

---

## C3. Count-Min sketch

**Definition.** Parameters: width w >= 1, depth d >= 1, a universe U, and d hash functions h_1..h_d : U -> {0..w-1} drawn independently from a pairwise-independent family. The state is a d x w matrix C of non-negative integers (or naturals). It summarises a multiset (frequency vector) f : U -> N, observed as a stream of updates (x, c) with c in N (cash-register model).

- `update(x, c)`: for each i, C[i][h_i(x)] += c.
- `estimate(x)`: min over i of C[i][h_i(x)].

With w = ceil(e / eps) and d = ceil(ln(1/delta)), for every x: f(x) <= estimate(x), and with probability at least 1 - delta, estimate(x) <= f(x) + eps * ||f||_1.

**Distinguishing properties.**
- Approximate, probabilistic semantics with a one-sided error guarantee.
- Fixed space independent of |U| and of stream length (up to counter width).
- Many-to-one: distinct multisets map to the same sketch; the sketch does not determine f.
- Semantics depend on a random choice (the hash functions) made at construction time.

**Required operations.**
- `new(w, d, seed)` or `new(eps, delta, seed)`.
- `update(x, c)`: O(d) time.
- `estimate(x)`: O(d) time.
- `merge(S1, S2)`: entrywise sum; defined only when (w, d, hash functions) agree. Result is the sketch of f1 + f2.
- `total()`: ||f||_1, maintainable exactly as a scalar.
- Optional: inner-product estimate between two compatible sketches.
- Space: O(w * d) counters; this is part of the contract.

**Invariants.**
- Each row sums to ||f||_1 (in the cash-register model).
- Counters are non-negative and monotone non-decreasing under updates.
- C equals sum over x of f(x) times the indicator matrix of x (linearity): the sketch is a linear function of f for fixed hashes.

**Identity semantics.** Two sketches are the same sketch iff they have identical parameters, identical hash functions (e.g. identical seed under a fixed family), and identical matrices. Two sketches with equal matrices but different hash functions are NOT the same and are not mergeable. A sketch is NOT identified with the multiset it summarises; equality of sketches does not imply equality of underlying multisets.

**Failure / partial semantics.**
- `merge` of incompatible sketches is undefined and must be rejected, not silently computed.
- Negative updates are outside the contract (the one-sided guarantee fails in the turnstile model with min-estimator); must be rejected or the variant explicitly changed.
- Counter overflow must be either impossible by typing or reported.
- The probabilistic guarantee is per query over the randomness of hash selection; it is NOT a guarantee for adversarially chosen queries after the hashes are revealed.

**Proof obligations for genuine accommodation.**
1. One-sided error: estimate(x) >= f(x) for all x, deterministically.
2. Probabilistic bound: P[estimate(x) > f(x) + eps ||f||_1] <= delta under pairwise independence, with the stated w and d. The construction must be able to express the probability space (choice of hashes) and the statement, not just the algorithm.
3. Linearity / homomorphism: sketch(f1 + f2) = merge(sketch(f1), sketch(f2)); merge is associative and commutative with the zero matrix as identity.
4. Compatibility is enforced: merge is a partial operation defined exactly on compatible pairs.
5. Space and time bounds are stated and hold.
6. The abstraction map (sketch to set of multisets consistent with it) is correctly characterised: the construction must not claim the sketch determines f.

**Known relationships.** Introduced by Cormode and Muthukrishnan (2005). Related to Count sketch (Charikar, Chen, Farach-Colton) and Bloom filters (a Bloom filter is analogous with boolean entries and set membership). A linear sketch, i.e. a random linear projection of the frequency vector.

---

## C4. Abstract simplicial complex

**Definition.** Given a finite vertex set V, an abstract simplicial complex is a family K of non-empty subsets of V (simplices) such that (i) every singleton {v} for v in V is in K (optional convention; state which is used), and (ii) downward closure: if s in K and non-empty t subset of s then t in K. The dimension of s is |s| - 1; dim K is the maximum. A simplicial map f : K -> L is a vertex map V_K -> V_L sending every simplex to a simplex (image may have smaller dimension).

**Distinguishing properties.**
- A global closure invariant over the powerset structure; insertion of one simplex implies insertion of all its faces.
- Rich invariants (Euler characteristic, Betti numbers / simplicial homology over a field) that are global and not determined locally.
- Natural notion of identity up to isomorphism (relabelling of vertices) distinct from literal equality.
- Higher-arity than a graph; a graph is exactly a 1-dimensional complex, so the challenge is the higher-dimensional closure and homology.

**Required operations.**
- `add(s)`: insert s and all its non-empty faces (closure).
- `remove(s)`: remove s and all simplices containing s (star removal) so the result is still a complex.
- `faces(s)`, `cofaces(s)` (star), `link(s)` = { t in K | t ∩ s = ∅, t ∪ s in K }.
- `skeleton(k)`: all simplices of dimension <= k.
- `join`, `union`, `intersection` of complexes on compatible vertex sets.
- `euler_characteristic()` = sum over k of (-1)^k * (number of k-simplices).
- `betti(k, field)`: rank of the k-th simplicial homology group over a field, via boundary matrices with ∂∂ = 0.
- `maximal_simplices()` (facets): K is determined by its facets.
- Simplicial map application and checking.

**Invariants.**
- Downward closure holds after every operation.
- Facets form an antichain under inclusion and generate K.
- Boundary operator satisfies ∂_{k-1} ∘ ∂_k = 0 with a chosen orientation (vertex order).

**Identity semantics.** Two layers must be distinguished:
- Literal equality: equal as families of vertex subsets over the same V.
- Isomorphism: there is a bijection of vertices inducing a bijection of simplices. Homology and Euler characteristic are invariants of isomorphism (indeed of homotopy type for the geometric realisation, which is a weaker equivalence still).
A construction must make clear which notion its "equality" captures and provide the others as derived relations. Representation by facet list and by full simplex set must denote the same complex.

**Failure / partial semantics.**
- Adding the empty set (if excluded by convention) is rejected.
- Removing a simplex not in K is a no-op or reported error (state which).
- A purported simplicial map that sends some simplex to a non-simplex is rejected.
- Operations on complexes over different vertex universes require explicit vertex identification.

**Proof obligations for genuine accommodation.**
1. Every operation preserves downward closure.
2. Facet representation and full representation are mutually inverse up to the denotation (K = closure(facets(K)), facets(closure(F)) = antichain-reduction of F).
3. ∂∂ = 0 holds in the constructed chain complex.
4. Euler characteristic equals alternating sum of Betti numbers (Euler–Poincaré) for the constructed objects.
5. Isomorphism invariance: isomorphic complexes have equal Betti numbers and Euler characteristic.
6. Simplicial maps compose and preserve closure; identity maps exist (category structure).
7. A 1-dimensional complex corresponds to a simple undirected graph, and this correspondence is explicit (showing the construction subsumes rather than merely re-serialises).

**Known relationships.** Standard object in algebraic and combinatorial topology. Hypergraphs are a generalisation without downward closure. Used in topological data analysis (e.g. Vietoris–Rips and Čech complexes built from point clouds).

---

## C5. Disjoint-set forest (union-find)

**Definition.** Abstractly: a partition P of a finite set X into non-empty, pairwise disjoint blocks, together with a representative function rep : X -> X such that rep(x) is in the block of x and rep is constant on each block. Concretely: a forest given by parent : X -> X (roots have parent(x) = x), with rank : X -> N (or size), where the blocks are the trees and rep(x) is the root of x's tree.

**Distinguishing properties.**
- Identity of elements is replaced by a quotient: the observable question is "are x and y equivalent", not "what is x's block".
- The representative is not canonical: different union orders give different roots for the same partition; observers must not depend on which root.
- Mutating queries: `find` with path compression changes the concrete representation without changing the abstract partition.
- Inverse-Ackermann amortised cost is part of the expected contract.

**Required operations.**
- `make_set(x)`: add x as a singleton block. O(1).
- `find(x)`: returns rep(x); may compress paths.
- `union(x, y)`: merge the blocks of x and y; by rank or size.
- `same(x, y)`: find(x) = find(y).
- `blocks()`: enumerate the partition.
- Complexity: any sequence of m operations on n elements runs in O(m * alpha(n)) total time with union by rank and path compression (alpha is the inverse Ackermann function).

**Invariants.**
- parent is acyclic except for root self-loops; every element reaches a root.
- rank(x) < rank(parent(x)) for non-roots; a root of rank r has at least 2^r elements in its tree (with union by rank).
- The induced partition is unchanged by `find` (path compression is semantically invisible).

**Identity semantics.** Two union-find structures are equal as abstract values iff they induce the same partition of the same carrier set X. Parent pointers, ranks and choice of roots are representation, not identity. The value returned by `find` is only meaningful relative to the current state; comparing finds across states is not meaningful.

**Failure / partial semantics.**
- `find`, `union`, `same` on an element not previously made are undefined; must be rejected.
- `make_set` on an existing element is rejected or a no-op (state which).
- `union` of already-equivalent elements is a no-op.
- There is no `split`/de-union operation; the structure is monotone (partitions only coarsen). Any construction offering split is a different structure.

**Proof obligations for genuine accommodation.**
1. Abstraction function: concrete forest to partition is well defined, and every operation commutes with it (find leaves it unchanged; union joins exactly two blocks).
2. The induced relation same is an equivalence relation, and after union(x, y) it is the least equivalence relation containing the previous one and (x, y).
3. Observational independence from representative choice: any client property expressible via `same` and `blocks` is invariant under different valid concrete states.
4. The rank invariant and size lower bound hold.
5. The amortised O(alpha(n)) bound is stated and justified (or the construction explicitly states it only accommodates the abstract partition semantics, which counts as partial accommodation).
6. Monotonicity: partitions form a lattice and union moves upward (coarser) in it.

**Known relationships.** Galler and Fischer (1964); amortised analysis by Tarjan (1975). Abstractly a monotone equivalence relation, i.e. an element of the partition lattice. Used in Kruskal's algorithm and in unification / congruence closure.

---

## C6. Reduced ordered binary decision diagram (ROBDD)

**Definition.** Fix a finite ordered set of boolean variables x_1 < x_2 < ... < x_n. An OBDD is a rooted DAG whose nodes are either terminals (0 or 1) or decision nodes (var, low, high) with var in {x_i}, and along every path from root to terminal variables strictly increase in the order. A node denotes a boolean function: [[0]] = false, [[1]] = true, [[(x, l, h)]] = (not x and [[l]]) or (x and [[h]]). The OBDD is reduced iff (R1) no node has low = high, and (R2) no two distinct nodes have the same (var, low, high) (no duplicate subgraphs). A ROBDD manager stores a shared forest of such nodes with a unique table enforcing R2.

**Distinguishing properties.**
- Canonicity: for a fixed variable order, every boolean function over x_1..x_n has exactly one ROBDD. Hence structural (pointer) equality coincides with semantic (functional) equality.
- Maximal sharing (hash-consing): structural identity is node identity.
- Size can vary exponentially with variable order; the order is part of the structure.
- A DAG, not a tree: sharing is semantically essential to size guarantees.

**Required operations.**
- `var(i)`, `const(b)`.
- `apply(op, u, v)` for binary boolean op: returns the ROBDD of [[u]] op [[v]]; with memoisation runs in O(|u| * |v|) time.
- `not(u)`, `ite(f, g, h)`.
- `restrict(u, x_i, b)`, `exists(x_i, u)`, `forall(x_i, u)`.
- `equal(u, v)`: O(1) by node identity.
- `sat_count(u)`: number of satisfying assignments over n variables, linear in |u|.
- `any_sat(u)`: one satisfying assignment, or failure if u = 0.
- `size(u)`: number of nodes reachable from u.

**Invariants.**
- Variable ordering strictly increasing along every path.
- Reduction rules R1 and R2 hold for every node in the manager.
- Terminals are unique (exactly one 0 node and one 1 node).

**Identity semantics.** Within one manager (fixed variable order), two nodes are equal iff they are the same node iff they denote the same boolean function. Across managers with different orders, ROBDDs for the same function may differ in shape and size; identity is then functional equality, not structure. An unreduced OBDD denotes a function but is not a ROBDD; equality on unreduced OBDDs must be semantic.

**Failure / partial semantics.**
- `any_sat(0)` fails (no satisfying assignment).
- Combining nodes from managers with different variable orders is undefined without reordering.
- Referencing a variable outside the declared set is rejected.
- Resource exhaustion (node table full) is a possible failure; operations must not leave the manager violating R1/R2 on failure.

**Proof obligations for genuine accommodation.**
1. Canonicity theorem: for fixed order, [[u]] = [[v]] implies u = v in the constructed representation, for all reduced u, v.
2. Every operation returns a reduced, ordered diagram and is correct w.r.t. denotation (e.g. [[apply(op,u,v)]] = [[u]] op [[v]]).
3. Sharing is real: the construction's equality on nodes is decidable in O(1) (or constant w.r.t. diagram size) and coincides with functional equality, i.e. it does not degrade to a tree expansion.
4. sat_count correctness accounting for skipped variables.
5. Complexity of apply bounded by product of sizes under memoisation.
6. Order dependence is expressible: the construction can represent the same function under two orders and relate them by semantic equality.

**Known relationships.** Bryant (1986). Canonical form for boolean functions under fixed order. Related to hash-consing, to binary decision trees (the unreduced, unshared expansion), and to zero-suppressed decision diagrams (ZDDs, Minato), which use a different reduction rule suited to sparse set families.

---

## C7. R-tree over axis-aligned rectangles

**Definition.** Fix dimension k >= 1 and space R^k (or a finite-precision subset). A rectangle is a product of closed intervals [l_1, u_1] x ... x [l_k, u_k] with l_i <= u_i. Abstractly, an R-tree stores a finite multiset of entries (rect, payload). Concretely, it is a height-balanced tree with parameters m <= M/2: each node holds between m and M entries (the root at least 2 unless it is a leaf); leaf entries are data (rect, payload); internal entries are (mbr, child) where mbr is the minimum bounding rectangle of all rectangles in the child subtree.

**Distinguishing properties.**
- Geometric semantics: queries are by spatial relationships (intersection, containment, distance), not by key equality or total order.
- No total order on rectangles makes the queries prefix/range queries; the structure is inherently multidimensional.
- Many valid tree shapes for the same multiset of entries (insertion-order dependent, split-heuristic dependent).
- Bounding boxes of siblings may overlap; queries may need to explore several branches.

**Required operations.**
- `insert(rect, payload)`, `delete(rect, payload)`.
- `search_intersects(q)`: all entries whose rect intersects q.
- `search_contained_in(q)`, `search_contains(q)`.
- `nearest(p, j)`: the j entries with smallest distance from point p to their rectangle (Euclidean distance from a point to a rectangle; ties broken by a stated rule or all ties returned).
- `bulk_load(entries)`.
- Cost expectations: height O(log_m N); insert and delete touch O(log_m N) nodes plus split/condense work; queries have no worst-case sublinear guarantee in general (due to overlap), but must never visit a subtree whose mbr fails the query predicate's necessary condition (pruning soundness).

**Invariants.**
- All leaves at the same depth.
- Node occupancy between m and M (root exempt as above).
- Every internal entry's mbr equals (is the minimum bounding rectangle of) its child's contents; at minimum it must contain them (containment is required for correctness; minimality for the definition).
- Leaf entries are exactly the stored multiset.

**Identity semantics.** Two R-trees are equal as abstract values iff they store the same multiset of (rect, payload) entries. Tree shape, node grouping and mbr layout are representation. Duplicates (same rect, same payload) are counted with multiplicity unless the variant states set semantics.

**Failure / partial semantics.**
- `delete` of an absent entry is a no-op or reported (state which); deleting one copy of a duplicated entry removes exactly one.
- Malformed rectangles (l_i > u_i) or dimension mismatch are rejected.
- `nearest(p, j)` with j larger than the number of entries returns all entries.
- Floating-point: if coordinates are finite-precision, intersection and distance tests must be stated with respect to that precision; results must be exact with respect to the stated arithmetic.

**Proof obligations for genuine accommodation.**
1. Abstraction: query results depend only on the abstract multiset, never on tree shape (shape independence of observations).
2. Pruning soundness: if a query predicate holds for some rect in a subtree, it holds (in its necessary form) for the subtree's mbr; therefore pruned subtrees contain no answers.
3. Nearest-neighbour correctness via the lower bound mindist(p, mbr) <= dist(p, r) for every r in the subtree, and correctness of best-first search ordering.
4. Balance and occupancy preserved by insert (with split) and delete (with condense and reinsert).
5. Height bound O(log_m N).
6. Metric properties of the distance used (point-to-rectangle distance is non-negative and zero iff the point lies in the rectangle).

**Known relationships.** Guttman (1984). Variants include R*-tree (Beckmann et al., 1990) and R+-tree. Related to B-trees (balanced multiway structure) and to k-d trees and quadtrees (space-partitioning rather than data-partitioning).

---

## C8. Rational (regular) infinite trees with bisimulation equality

**Definition.** Fix a ranked signature Σ (each symbol f has arity ar(f) in N). A (possibly infinite) Σ-tree is a partial function t : N* -> Σ whose domain is prefix-closed and such that position p has children exactly p.0 .. p.(ar(t(p)) - 1). A tree is rational (regular) iff it has finitely many distinct subtrees. Every rational tree has a finite presentation as a finite rooted graph G = (N, root, lab, succ) with lab : N -> Σ and succ(n) a list of nodes of length ar(lab(n)); cycles allowed. The tree denoted by G is its unfolding from root. Two presentations denote the same tree iff they are bisimilar: there is a relation B with (root1, root2) in B such that (n1, n2) in B implies lab(n1) = lab(n2) and (succ(n1)_i, succ(n2)_i) in B for each i.

**Distinguishing properties.**
- Infinite objects with finite presentations; cycles are semantic, not merely an encoding device.
- Equality is coinductive (greatest fixed point), not inductive structural recursion.
- Many presentations, one canonical minimal one (the quotient by the largest bisimulation).
- Not a graph value: two non-isomorphic graphs (e.g. a 1-cycle and a 2-cycle with same labels) are the SAME value.

**Required operations.**
- `node(f, children)`, and a cyclic binder: `fix(x. t)` / mutually recursive equations solved uniquely (for guarded equations).
- `label(t)`, `child(t, i)`: observations; always defined for the label's arity.
- `equal(t1, t2)`: decidable; e.g. via partition refinement in O(n log n) for n total nodes (Hopcroft-style) or union-find based near-linear algorithms.
- `minimise(G)`: canonical minimal presentation.
- `subtree_count(t)`: number of distinct subtrees (finite by rationality).
- `unify(t1, t2)` for rational trees with variables (unification without occurs check), returning a most general unifier or failure.
- `map_labels(g, t)` for a label renaming preserving arity: result is rational.

**Invariants.**
- Every node's successor list length equals its label's arity.
- Every presented node reachable from the root (or unreachable nodes are semantically ignored).
- Recursive equations are guarded (each recursion variable occurs under at least one constructor), ensuring unique solutions.

**Identity semantics.** Identity is bisimilarity of presentations, equivalently equality of the denoted infinite trees, equivalently isomorphism of minimal presentations. Node identity within a presentation is NOT part of the value. Finite trees are the special case of acyclic presentations, with the same equality.

**Failure / partial semantics.**
- Unguarded equations (e.g. x = x) do not define a tree and must be rejected.
- `child(t, i)` with i >= arity is undefined and rejected.
- `unify` fails on label clash; it must not fail on cyclic solutions (no occurs check), and must terminate.
- Any operation that would require infinite unfolding (e.g. computing size of the denoted tree) must be either rejected or defined as returning infinity; it must not diverge.

**Proof obligations for genuine accommodation.**
1. Equality defined by the construction coincides with bisimilarity (coinductive equality), and is an equivalence relation and a congruence for the constructors.
2. Guarded equation systems have unique solutions in the construction.
3. Minimisation yields a presentation unique up to isomorphism and denoting the same tree.
4. Termination of equal, minimise and unify on finite presentations, with stated complexity.
5. Finite trees embed faithfully (the acyclic case agrees with ordinary structural equality).
6. The construction does not identify values merely by presentation graph equality or isomorphism (a 1-cycle and its 2-fold unrolling must be equal).

**Known relationships.** Courcelle's work on infinite trees (1983) characterises regular trees. Unification over rational trees (no occurs check) is used in Prolog II and related systems. Equi-recursive types are compared by the same bisimulation-based equality. Bisimilarity minimisation relates to DFA minimisation.

---

## C9. Mergeable priority queue (meldable heap)

**Definition.** Fix a total preorder (P, <=) on priorities (ties allowed) and a set of values. Abstractly the queue is a finite multiset Q of (priority, value) pairs. Concretely, it is a heap-ordered forest/tree (e.g. binomial heap, pairing heap) in which every node's priority is <= the priorities of its children (min-heap).

**Distinguishing properties.**
- Multiplicity matters: duplicate (priority, value) pairs are distinct occurrences.
- Only the minimum is observable cheaply; the structure is deliberately not fully ordered.
- Ties: when several entries share the minimal priority, which one `extract_min` returns is unspecified (non-deterministic at the abstract level) unless a stable variant is stated.
- Handles: `decrease_key` refers to a specific occurrence, introducing occurrence identity beyond value equality.
- Cost guarantees are part of the contract.

**Required operations (with contract complexity for the binomial-heap variant; amortised bounds for pairing-heap variant stated separately).**
- `empty()`, `is_empty()`: O(1).
- `insert(p, v)`: returns a handle; O(1) amortised (binomial: O(log n) worst case, O(1) amortised).
- `find_min()`: an entry of minimal priority; O(1) (with cached min) or O(log n).
- `extract_min()`: removes and returns one minimal-priority occurrence; O(log n).
- `meld(Q1, Q2)`: multiset union; O(log n) for binomial heaps. Consumes inputs (linear use) or is persistent; state which.
- `decrease_key(h, p')` with p' <= current priority of h; O(log n) binomial, o(log n) amortised for pairing heaps (exact bound a known open-ish area; do not over-claim), O(1) amortised for Fibonacci heaps.
- `delete(h)`.
- `size()`: O(1).

**Invariants.**
- Heap order: priority(parent) <= priority(child) for every edge.
- Structural invariant of the chosen variant (e.g. binomial heap: at most one binomial tree of each order, tree of order k has exactly 2^k nodes).
- size() equals multiset cardinality.

**Identity semantics.** As an abstract value, two queues are equal iff they hold the same multiset of (priority, value) occurrences. Internal shape is representation. Because of handles, an occurrence additionally has an identity distinct from its (priority, value) content; two equal-content occurrences are distinct for `decrease_key`/`delete`. Under a preorder with ties, observations by `extract_min` are equal up to the choice among tied minima; a construction must model this as either a specified tie-break or nondeterminism, not silently as a function of internal shape that leaks into the abstract semantics.

**Failure / partial semantics.**
- `find_min` and `extract_min` on the empty queue are undefined; they must be rejected (option/error), never return a default.
- `decrease_key` with a larger priority is rejected.
- Using a handle after its occurrence has been extracted or deleted, or with a different queue, is invalid and must be detected or excluded by typing.
- `meld` under linear (destructive) semantics invalidates the inputs; reusing them is an error.

**Proof obligations for genuine accommodation.**
1. Abstraction: each operation commutes with the map to multisets (insert adds one occurrence, extract_min removes exactly one occurrence of minimal priority, meld is multiset sum).
2. extract_min returns an element whose priority is <= every remaining priority.
3. Heap order and variant structural invariant preserved by every operation.
4. Multiplicity: inserting the same pair twice yields size increased by 2, and two extractions are needed to remove both.
5. Handle validity and occurrence identity are modelled.
6. Stated complexity bounds hold (worst-case or amortised as stated, via a potential function for amortised bounds).
7. meld is associative and commutative with empty as identity at the abstract level.

**Known relationships.** Binomial heaps (Vuillemin, 1978); pairing heaps (Fredman, Sedgewick, Sleator, Tarjan, 1986); Fibonacci heaps (Fredman and Tarjan, 1987). Used in Dijkstra's and Prim's algorithms, where decrease_key cost governs overall complexity.

---

## General acceptance criteria (apply to every challenge)

A construction counts as genuine accommodation only if, for the challenge in question:

1. It defines the carrier (the set of values) and an abstraction or denotation, and its equality coincides with the challenge's stated identity semantics, not with the equality of some encoding.
2. All required operations are defined, including their partiality, with failure cases represented explicitly.
3. All invariants are stated within the foundation and shown preserved.
4. All listed proof obligations are discharged or explicitly marked as not discharged (partial accommodation must be declared as such).
5. Where cost guarantees are part of the contract, the foundation can at least state them; a construction that cannot even express them must declare that limitation.
6. Serialisation to one of the visible structures (map, relation, tree, graph) without the above does not count.
