# H-020 mapping, batch A (rounds 1 and 2)

- Batch: A. Items (30): C1–C9; BI-1..BI-6; P-A1..P-A5, P-B1..P-B4; PB2-1..PB2-6.
- Files read: `research/hypotheses/H-020-three-primitives.md` (including Amendments A1 and A2); `validation/disclosed/withheld/challenges-v1.md`; `validation/disclosed/blind-invention/inventions-v1.md`; `validation/disclosed/withheld/challenges-v2-persistence.md`; `validation/disclosed/blind-invention/inventions-v2-persistence.md`. Nothing else was read.
- Date: 2026-12-19. No ill-posed items in this batch.

## Conventions used throughout

- **RAM emulation by P3.** P3 word arrays give O(1) read/write per word, so a pointer-based RAM algorithm whose data lives in P3 (with node slots allocated from a free list held in the same array) keeps its exact asymptotic cost. P1 costs O(log n) per point operation, so data reached by arbitrary byte-string keys pays a log factor unless the key is first turned into a dense id.
- **Write-count bounds.** Where a challenge bounds *blocks written* (A1, A2, A3, A4), one primitive write (a P1 `set`, a P2 `append`, a P3 bulk copy of one block) counts as one write. Lookup cost is then compared only where the challenge bounds it.
- **No stated bound.** Where a challenge states no cost bound, the textbook algorithm is used as the reference. The item is E only if the layout is not wholesale (vacuity guard) and matches that algorithm. 15 items in this batch state no cost bound: C1, C2, C4, BI-1..BI-6, P-B1, PB2-1, PB2-2, PB2-4, PB2-5, PB2-6.
- **Amendment A1.** Requirements about crash behaviour, torn or misdirected writes, corruption detection, media or device semantics, fsync and recovery procedures are dropped before grading and listed in `Z-dropped`. Items whose core is only such behaviour are graded Z.
- **Amendment A2.** Every C or G item names its missing primitive. Here all three strict-C items need the same one, **P4** (defined after the table).
- **Logical time.** Where a challenge uses a "time" that can be a discrete counter (C1 transaction time, A2 timestamps, A3 τ), I read it as a logical counter held in one P1 key and bumped inside the transaction. No wall clock is assumed. If wall-clock semantics were required, these items would get G on that requirement only.

## Summary table

| Id | Name | Lenient | Strict | Primitives | Binding op | Trusted layer | FDB limit bites | Z-dropped | Missing primitive |
|---|---|---|---|---|---|---|---|---|---|
| C1 | Bitemporal relation | E | E | P1 | `assert`/`retract` overlap scan | yes | no | none | |
| C2 | RGA sequence CRDT | E | E | P1, P3 | `read` (DFS) | yes | no | none | |
| C3 | Count-Min sketch | E | E | P3, P1 | `update`/`estimate` O(d) | yes | no | none | |
| C4 | Abstract simplicial complex | E | E | P1, P3 | `betti` (elimination) | yes | yes (betti, 5 s) | none | |
| C5 | Union-find | E | E | P3 | `find` | yes | no | none | |
| C6 | ROBDD | E | C | P3, P1 | `apply` (unique and memo tables) | yes | yes (large apply) | none | P4 |
| C7 | R-tree | E | E | P3, P1 | `insert`/`delete` node touches | yes | no | none | |
| C8 | Rational trees, bisimulation | E | E | P3 | `equal`/`minimise` O(n log n) | yes | yes (large minimise) | none | |
| C9 | Meldable heap | E | E | P3 | `extract_min`/`meld` O(log n) | yes | no | none | |
| BI-1 | Flat torsor graph FT(G) | E | E | P3, P1 | `retract` (connectivity) | yes | no | none | |
| BI-2 | Bisimulation-canonical store | E | E | P3, P1 | normalisation (refinement) | yes | yes (global normalise) | none | |
| BI-3 | Polyhedral envelope store | E | E | P1 | `tighten`/`env` (exact LP) | yes | yes (exact LP) | none | |
| BI-4 | Matroid-independent store | E | E | P1, P3 | `exchange` (circuit) | yes | no | none | |
| BI-5 | Trace-identity event store | E | E | P1, P3 | `eq` (Foata compare) | yes | no | none | |
| BI-6 | Closure-generated concept store | E | E | P1, P3 | `stemBase` | yes | yes (stemBase) | none | |
| P-A1 | Content-addressed commit DAG | E | E | P1, P2 | `gc` mark/sweep; `merge_bases` | yes | yes (gc) | crash/recovery outcome sets; "success only after durability" | |
| P-A2 | MVCC, exact SI, vacuum | E | C | P1 | `read`/`as_of` lookup | yes | yes (vacuum, big commits) | crash S (a)–(c), ts monotone across restart, interrupted vacuum | P4 |
| P-A3 | Offset log, truncation, compaction | E | C | P2, P1 | `compact` (latest-per-key test) | yes | yes (compaction, chunked) | crash prefix/batch, crash during compaction/truncation | P4 |
| P-A4 | COW block store, snapshots, clones | E | E | P3, P2, P1 | `destroy_snapshot`/`diff` (birth-bounded) | yes | yes (txg size, destroy) | txg crash atomicity, pending-free recovery, "across crashes" in C1 | |
| P-A5 | Verifiable Merkle log | E | E | P3, P2, P1 | `append`, proof generation | yes | no | crash n′ ≥ n_pub, corruption → `Corrupt`, durability ordering | |
| P-B1 | Crash at every point (xfer) | Z | Z | — | — | — | — | entire item (crash and tear outcomes) | |
| P-B2 | Corruption, lost, misdirected writes | Z | Z | — | — | — | — | entire item (K1–K4 detection) | |
| P-B3 | Nested recovery, bounded resources | Z | Z | — | — | — | — | entire item (recovery idempotence and bounds) | |
| P-B4 | Reclamation race under exhaustion with crashes | Z | Z | — | — | — | — | entire item (crash-interleaved reclamation; its cost parts are A4's) | |
| PB2-1 | Lineage-identified cells | E | E | P2, P1 | `apply` + Foata update; `same` | yes | no | commit-marker crash recovery (obligation 3) | |
| PB2-2 | Escrowed multi-value branching | E | E | P1, P3 | `merge` (raw merge + ancestry) | yes | no | orphan-record recovery, CAS durability ordering | |
| PB2-3 | Polynomial-sealed block store | Z | Z | — | — | — | — | entire item (tamper detection on untrusted storage, pend recovery) | |
| PB2-4 | LCA-closed retention | E | E | P1, P3 | `reclaim` precondition | yes | no | intent-record recovery, crash idempotence of sweep | |
| PB2-5 | Glued authority regions | E | E | P1 | `txn` (touched regions) | yes | no | 2PC presumed-abort recovery | |
| PB2-6 | Nested lineage cells LIC^(n) | E | E | P2, P1 | outer `apply` (letter normal forms) | yes | rarely (huge letters) | nested commit-marker crash discipline | |

**Candidate P4 (Amendment A2): unordered keyed map.** It holds any number of named maps from byte-string keys to byte-string values. Operations are `get`, `set` and `clear`, with **no ordering and no range reads**. Each operation costs O(|k| + |v|) worst case, and space is O(live bytes).
- *Irreducible:* to build it at E strict from P1–P3 you need a deterministic dynamic dictionary with O(1) cost per word of key. No such dictionary is known: the O(1)-expected methods need randomness, which T3 excludes, and P1 costs O(log n).
- *General:* it makes C6 (unique and memo tables), P-A2 (key → version-chain head) and P-A3 (key → latest offset) strict-E. All three come from batch A.
- *Small:* it is one access method with a one-line cost model.

## Per-item sections

### C1. Bitemporal relation
- **Requirements:** `assert`, `retract`, `correct`, `as_of`, `valid_at`, `snapshot`, `coalesce`, temporal join and aggregation. No cost bounds are stated. Guarantees: the per-point key constraint, transaction-time immutability, atomic failure, and rejection of tt < now.
- **Reading:** transaction time is a logical commit counter, kept in key `clock`.
- **Layout:**
  - `cur/(K)/(v_start) → (t, v_end, tt_start)` for open beliefs;
  - `hist/(tt_start)/(K)/(v_start) → (t, v_end, tt_end)` for every tuple ever made;
  - `hend/(tt_end)/…` as a secondary index for closed beliefs.
- **Costs:**
  - `assert`/`retract`: a range over `cur/(K)/` for overlapping valid intervals, O(log n + m) where m is the number of overlaps. Splits write O(m) keys.
  - `snapshot(x, y)`/`as_of(x)`: a range over `hist` with tt_start ≤ x, filtered by tt_end > x. That is O(log n + tuples begun by x). With no stated bound, this matches a textbook unindexed transaction-time scan. An interval index (tt_start, tt_end) on P1 gives O(log n + output) if required.
  - `coalesce`: a sort-merge pass over `hist`, O(N log N).
- **Guarantees:**
  - The key check and the write happen in one serializable transaction, so they are atomic.
  - Immutability holds because the layer never rewrites a closed `hist` entry and only closes tt_end = ∞. Trusted layer: yes.
- **Grade: E / E.** There is no bound to miss, and every operation uses its own index; nothing is serialized wholesale.

### C2. RGA sequence CRDT
- **Requirements:** `insert_after`, `delete`, `read`, `merge`, causal buffering of operation-based delivery. No cost bounds. Guarantees: id uniqueness, acyclic origins, monotone tombstones, convergence.
- **Reading:** each replica is a key prefix (or a separate T3 store). The CRDT's obligations are algebraic properties of local state and `merge`, so no coordination is needed. Moving messages between sites is outside T3 but is not required by any listed operation.
- **Layout:**
  - `r/(rep)/el/(id) → (value, origin, deleted)`;
  - `r/(rep)/ch/(origin)/(¬id) → ·`, children in descending id order;
  - `r/(rep)/lamport → counter`;
  - `r/(rep)/buf/…` for operations that are not yet causally ready.
- **Costs:**
  - `insert_after`/`delete`: O(log n).
  - `read`: DFS by range over `ch/`, O(n log n). With nodes in P3 arrays (first-child and sibling pointers) it is O(n), the textbook bound.
  - `merge`: O(|S2| log n).
- **Guarantees:** the "same id with conflicting content" check happens inside the merge transaction. The OR of deleted flags is monotone. Trusted layer: yes.
- **Grade: E / E.**

### C3. Count-Min sketch
- **Requirements:**
  - `update` and `estimate` in O(d); `merge` entrywise; exact `total`; space O(wd);
  - compatibility rejection and overflow reporting;
  - the probabilistic bound, taken over the choice of hashes.
- **Reading:** `new(w, d, seed)` takes the seed as an input, so the random choice is made by the caller. T3 only evaluates a fixed pairwise-independent family, h_i(x) = ((a_i·x + b_i) mod p) mod w with p = 2^61 − 1. Reduction uses 32-bit limbs, which is O(1) P3 multiply/shift steps.
- **Layout:**
  - P3 array `cm/(id)` holding d·w counters;
  - P1 `cm/(id)/meta → (w, d, seed, total)`.
- **Costs:**
  - `update`/`estimate`: O(d) word operations, plus O(|x|) to fold x into a word.
  - `merge`: O(wd).
  - Space: wd words.
- **Guarantees:**
  - `merge` checks that (w, d, seed) agree before combining.
  - Overflow is detected with an add-and-compare.
  - The one-sided error holds deterministically. The δ-bound holds over the seed's distribution, and no secrecy is needed (the challenge itself excludes adaptive queries).
- **Grade: E / E.** Flag: if an auditor required T3 to *draw* the seed itself, this would be G (randomness).

### C4. Abstract simplicial complex
- **Requirements:** `add` with closure, `remove` with star removal, faces, cofaces, link, skeleton, union/intersection/join, Euler characteristic, `betti` over a field, facets, simplicial maps. No cost bounds.
- **Layout:**
  - `sx/(dim)/(sorted vertex tuple) → ·`;
  - `vx/(v)/(simplex) → ·`, a vertex-to-simplex index for cofaces;
  - per-dimension counters in P1.
- **Costs:**
  - `add(s)`: 2^|s| − 1 point inserts, which the full-representation semantics forces.
  - `cofaces`: range over `vx/(v)` for the rarest vertex, then filter.
  - Euler characteristic: O(1) from the counters.
  - `betti`: build boundary matrices in P3 and run Gaussian elimination in layer RAM, O(n_k^3). That is the textbook bound.
- **Guarantees:** downward closure is held by the layer. Trusted layer: yes.
- **FDB limit:** `betti` on a large complex exceeds 5 s. It has to run outside a single transaction, on a pinned snapshot copy.
- **Grade: E / E.**

### C5. Union-find
- **Requirements:** O(1) `make_set`; m operations in O(m α(n)) using rank and path compression; `blocks`; rejection of unknown elements.
- **Reading:** elements are dense ids (or the handle that `make_set` returns), as in the pointer model the bound assumes. If elements were arbitrary keys, a P1 lookup at O(log n) would be needed and the strict grade would be C.
- **Layout:** P3 arrays `parent[]` and `rank[]`, plus `n` (the element count).
- **Costs:** every operation is exactly the textbook pointer algorithm on O(1) words, so m operations cost O(m α(n)). `blocks` is an O(n) scan.
- **Guarantees:** unknown elements are rejected by a bounds check against n. The invariants are maintained by the layer. Trusted layer: yes.
- **Grade: E / E.**

### C6. ROBDD
- **Requirements:**
  - `apply` in O(|u||v|) with memoisation;
  - `equal` in O(1);
  - `sat_count` linear in |u|;
  - `restrict`, `exists`, `ite`, `any_sat`, `size`;
  - the R1/R2 invariants, kept on failure as well.
- **Layout:**
  - nodes in P3 arrays `var[]`, `lo[]`, `hi[]`, indexed by node id;
  - the unique table in P1, `u/(var,lo,hi) → id`;
  - the apply memo in P1 or in layer RAM, keyed by (u, v).
- **Costs:**
  - `equal`: O(1) id compare.
  - `sat_count`: O(|u|), using a P3 memo with a stamp array.
  - `apply`: O(|u||v|) memo and unique-table probes, each O(log n), so O(|u||v| log n) in total.
  - The reference's O(|u||v|) assumes O(1) hash tables. A deterministic O(1) dynamic dictionary is not available from P1–P3, and expected O(1) needs randomness.
- **Guarantees:** canonicity holds because every node goes through the unique table. Failure atomicity comes from the transaction. Trusted layer: yes.
- **Grade: E lenient (within log n), C strict.** Missing primitive: P4. With an O(1) unique table and memo, `apply` meets O(|u||v|).

### C7. R-tree
- **Requirements:** height O(log_m N); `insert`/`delete` touch O(log_m N) nodes; pruning-sound searches; `nearest` (best-first); `bulk_load`; exact arithmetic.
- **Reading:** coordinates are fixed-precision integers, so squared distances are exact in words (multi-word if needed).
- **Layout:**
  - P3 node slots of M entries × (2k coordinates + child or payload id);
  - root id and height in P1;
  - payloads in P1 `pl/(id)`.
- **Costs:**
  - Each node access is O(Mk) words, so `insert`/`delete` touch O(log_m N) nodes, which is the reference bound.
  - `nearest` uses a binary heap in layer RAM.
  - `bulk_load` uses STR sort.
- **Guarantees:** occupancy and MBR invariants are held by the layer. Trusted layer: yes.
- **Grade: E / E.**

### C8. Rational trees, bisimulation equality
- **Requirements:**
  - `node`, `fix` (guarded);
  - `equal` decidable, with O(n log n) partition refinement as the reference;
  - `minimise`, `subtree_count`;
  - `unify` without occurs check (near-linear with union-find);
  - `map_labels`.
- **Layout:** presentation graphs in P3 in CSR form (`lab[]`, `succ_off[]`, `succ[]`).
- **Costs:**
  - `equal` and `minimise`: Hopcroft-style refinement over P3 arrays plus layer RAM, O(m log n).
  - `unify`: union-find in P3, O(m α(n)).
  - `subtree_count`: the size of the minimised graph.
- **Guarantees:**
  - Guardedness and arity are checked when a term is built.
  - Equality never compares presentation graphs directly. Trusted layer: yes (for the arity invariant).
- **FDB limit:** minimising very large graphs in one transaction exceeds 5 s.
- **Grade: E / E.**

### C9. Meldable priority queue
- **Requirements:**
  - `insert` O(1) amortised;
  - `find_min` O(1);
  - `extract_min`, `meld`, `decrease_key` and `delete` in O(log n);
  - `size` O(1);
  - handles that detect invalid use; rejection of an empty queue.
- **Layout:**
  - binomial-heap nodes in P3 (priority, value ref, parent, child, sibling, degree, gen);
  - handle = (slot, gen);
  - per-queue root list head, cached min and size in P3.
- **Costs:** exactly the binomial-heap bounds on O(1)-cost words. `meld` splices root lists inside the shared arrays.
- **Guarantees:** a stale handle is detected by a generation mismatch. `extract_min` on an empty queue returns an error. Trusted layer: yes.
- **Grade: E / E.**

### BI-1. Flat torsor graph FT(G)
- **Requirements:** `addVertex`, `assert` with exact rejection, `retract`, `removeVertex`, `rel`, `conn`; non-abelian order; gauge blindness. No cost bounds.
- **Layout:**
  - P1 `e/(id) → (s, t, λ)` and `adj/(v)/(e)`;
  - a P3 component-id array and potentials φ (group elements as words or bytes in P1);
  - φ is never returned to clients.
- **Costs:**
  - `rel`: O(log n), computed as φ(u)⁻¹φ(v).
  - `assert`: O(log n) when u and v are connected and agree. In the disconnected case it re-gauges the smaller component, O(min size), which amortises to O(log n) per vertex (small-to-large).
  - `retract`: BFS on the affected component, O(component). The textbook deterministic alternative is the Holm–de Lichtenberg–Thorup structure, O(log² n) amortised, buildable on P3.
- **Guarantees:**
  - Products are taken in walk order.
  - Exact rejection, because the conflict test compares rel with g.
  - Trusted layer: yes.
- **Grade: E / E.**

### BI-2. Bisimulation-canonical store BC(L)
- **Requirements:** `mk`, `mkCyclic`, `link`, `unlink`, `unbind`, each followed by normalisation; `same`; `sat` (Hennessy–Milner); `labels`; confluent normalisation. No cost bounds.
- **Layout:** the transition graph in P3 (CSR plus an edit buffer), the root binding in P1 `r/(name) → node`, and a P3 class id per node.
- **Costs:**
  - Normalisation by Paige–Tarjan refinement, O(m log n) per mutation. That is the textbook bound, deterministic, with no hashing.
  - `same`: O(log n).
  - `sat`: O(|φ|·m).
- **Guarantees:** quotient and reachability are recomputed, so (I1) and (I2) hold. Trusted layer: yes.
- **FDB limit:** global normalisation of a large graph inside one transaction exceeds 5 s.
- **Grade: E / E.**

### BI-3. Polyhedral envelope store PE
- **Requirements:** `addVar`, `removeVar`, `tighten` with an exact infeasibility test, `relax`, `tightenOrClip`; `env`, `entails`, `envOf`, `dim`; exact ℚ arithmetic. No cost bounds.
- **Layout:** P1 `c/(kid) → (a, b)` with bignum rationals, and `x/(var) → use count`.
- **Costs:** each observation is one exact LP solved in layer RAM (bignum rational simplex, or an exact interior-point method for a polynomial bound). That is the same as the textbook incremental-LP approach. `relax` is O(log n).
- **Guarantees:** feasibility is checked inside the `tighten` transaction. Constraint identity is the kid. Trusted layer: yes.
- **FDB limit:** large exact LPs exceed 5 s.
- **Grade: E / E.**

### BI-4. Matroid-independent store MI(M, w)
- **Requirements:** `insert` (independence test), `delete`, `exchange` (fundamental circuit, argmin w), `rank(A)`, `spans`, `isBasis`, `circuit`. The cost depends on the matroid oracle, and no bounds are stated.
- **Layout:** S as P1 keys `s/(e)`, or as a P3 bitset over the finite E; the oracle is layer code for M.
- **Costs:**
  - Circuit: O(|S|) oracle calls (remove each f and test S + e − f).
  - Rank by greedy, O(|A|) oracle calls.
  - Both are textbook.
- **Guarantees:** independence holds inside the transaction. Tie-breaking is deterministic because w is injective. Trusted layer: yes.
- **Grade: E / E.**

### BI-5. Trace-identity event store TR(Σ, D)
- **Requirements:** `append`, `undo` at maximal events, `undoEvent`; `eq` up to ≡_I; `before`, `proj`, `foata`, `count`. No cost bounds.
- **Layout:**
  - per trace, a Foata form in P1 `f/(t)/(step)/(letter) → multiplicity`;
  - P3 per-letter arrays `last_step[a]` and `count[a]`.
- **Costs:**
  - `append`: the step is 1 + max over b D a of `last_step[b]`, O(|D(a)|).
  - `eq`: O(|t|) by a range compare of the two Foata forms.
  - `before`: via occurrence step numbers plus a dependency closure query, O(|t|) worst case.
- **Guarantees:** observations are computed from the normal form, so they do not depend on the representative. Trusted layer: yes.
- **Grade: E / E.**

### BI-6. Closure-generated concept store CC
- **Requirements:** `addObject`, `addAttribute`, `setIncidence`, `remove*`; `deref` against the current state; `leq`, `meet`, `join`, `implies`; `stemBase`. No cost bounds.
- **Layout:** the incidence as P3 bit-rows, one row per object over the attribute ids, with P1 name-to-id maps.
- **Costs:**
  - `deref`/`implies`: derivation by bitwise AND over the rows, O(|O|·|A|/64).
  - `stemBase`: Ganter's NextClosure, worst-case exponential, but the same as the textbook algorithm.
- **Guarantees:** nothing is cached across mutations, so obligation 1 holds trivially. Trusted layer: yes (for referential integrity C1).
- **FDB limit:** `stemBase` on a large context exceeds 5 s.
- **Grade: E / E.**

### P-A1. Content-addressed commit DAG
- **Dropped (A1):** the post-crash ref outcome sets, durability-before-success and the torn-write model.
- **Kept requirements:**
  - `put`/`commit` (idempotent, closure precondition) and CAS `update_ref` with exactly one winner;
  - `ancestors`, `merge_bases` (several bases allowed), `merge3` with laws M1–M4, deterministic `merge`;
  - `gc` with pins, safe against a concurrent commit and ref update;
  - structural sharing: at most d + 2 new objects per one-path change, and space O(s + k(d + 2)·maxnode);
  - `update_ref` writes O(1);
  - I3 derived from CR and construction order.
- **Layout:**
  - `o/(id) → enc(object)`;
  - `ref/(name) → id`;
  - a P2 reflog per ref, whose retained entries make up L;
  - `pin/(op)/(id)`;
  - `born/(epoch)/(id)` for grace-based gc.
- **Costs:**
  - `put`: one hash plus one `set`.
  - A one-path commit: d + 2 sets.
  - `update_ref`: one get and one set, plus one append (O(1) writes).
  - `merge_bases`: BFS over parents, O(|ancestors| log n).
  - `gc`: mark from R ∪ L ∪ P, then sweep. O(|O| log n), which is textbook mark-and-sweep with a log factor.
- **Guarantees:**
  - CAS comes from the serializable transaction.
  - I3 holds because parents must exist when a commit is created, so they are earlier, and CR excludes cycles.
  - GC race: sweep frees only objects born before the gc epoch and unpinned.
  - Trusted layer: yes (I1, I2).
- **FDB limit:** gc must be chunked into many transactions. The grace/pin rule above covers this.
- **Grade: E / E.** Under the write-count reading, `update_ref` meets O(1) writes.

### P-A2. Multi-version store, exact snapshot isolation, vacuum
- **Dropped (A1):** post-crash S conditions (a)–(c), timestamp monotonicity across restart, and correctness of interrupted vacuum.
- **Kept requirements:**
  - `begin`, `read`, `write`/`delete`, first-committer-wins `commit`, `as_of` with `TooOld`, `vacuum`, V1–V4;
  - **exactly** SI: write skew is allowed and lost update is rejected;
  - `read`/`as_of` cost independent of other keys (log in versions of k is fine);
  - a commit writes O(|W_T|) + O(1).
- **Layout:**
  - `v/(k)/(¬begin) → (val, end, txn)`;
  - `ts → counter`;
  - `act/(start_ts)/(T)` for active transactions;
  - `F`;
  - the write buffer in client memory or under `w/(T)/(k)`.
- **SI construction:** each SI operation is a *separate* T3 transaction. `read` uses a reverse range from start_ts, limit 1. `commit` is one T3 transaction that:
  1. checks, for every k in W_T, that the newest begin is ≤ start_ts; otherwise it aborts;
  2. assigns c = ts + 1;
  3. closes and inserts the versions.

  Disjoint write sets never conflict, so write skew commits. The same key written twice is caught by the check, so lost update aborts. T3's own serializability applies only to the short transactions, not to the SI transaction, so the result is not narrowed to serializable.
- **Costs:**
  - `read`/`as_of`: O(log n_total + log versions). The log over *all* keys breaks "independent of the number of other keys" strictly.
  - `commit`: O(|W_T|) writes.
  - `vacuum`: O(removed · log n).
- **Guarantees:** V2 holds because commit order equals counter order inside atomic transactions. Trusted layer: yes.
- **FDB limit:** vacuum must be chunked, and a commit over 10 MB is impossible.
- **Grade: E lenient, C strict.** Missing primitive: P4, holding `head/(k) → per-key version index`. A P4 lookup at O(|k|), followed by a per-key search in P3 or P1 over versions of k only, removes the dependence on other keys.

### P-A3. Offset-addressed log, retention truncation, key compaction
- **Dropped (A1):** the crash prefix/batch guarantees, crash during compaction or truncation, and `next′` after recovery.
- **Kept requirements:**
  - atomic batch `append`, `read(o, max)`, `truncate_before`, `compact(cp′)`, consumer positions;
  - L1–L4;
  - append amortised O(batch) writes;
  - compaction O(size of compacted range).
- **Reading:** τ is a logical append counter.
- **Layout:**
  - the tail above cp in a P2 log, with record = (o, k, v, τ);
  - the compacted region in P1, `c/(o) → (k, v, τ)`;
  - `meta → (start, cp, next)`;
  - `grp/(g) → pos`.
- **Costs:**
  - `append`: P2, O(batch bytes), strict.
  - `read(o)`: P1 seek O(log n), then sequential reads.
  - `truncate_before`: `clear_range` plus `trim_prefix`, O(log n).
  - `compact`: each record in [cp, cp′) needs "does a later record with this key exist?". That takes a key → latest-offset map. Kept in P1, it costs O(log n) per lookup (and per append if it is updated there). So compaction is O(range · log n).
- **Guarantees:**
  - Offsets come from `next` and are never reused.
  - L2 holds by the latest-offset rule.
  - Trusted layer: yes.
- **FDB limit:** compaction must be chunked. Partial compaction is allowed by the spec.
- **Grade: E lenient, C strict.** Missing primitive: P4 for the key → latest-offset map. With it, both `append` and `compact` meet their bounds strictly.

### P-A4. Copy-on-write block store, snapshots, clones, birth-time accounting
- **Dropped (A1):** txg crash atomicity, crash during `destroy_snapshot`, pending-free recovery, and the "across crashes" clause of C1.
- **Kept requirements:**
  - `write`/`read`, `snapshot` and `clone` in O(1) writes, `destroy_snapshot` with `HasDependents`, `rollback`, `diff`;
  - exact `referenced`/`unique`/`used`;
  - one-lbn write in O(depth) new blocks;
  - destroy and diff proportional to blocks born between the relevant txgs (+ O(depth) per block);
  - C1–C5 (minus crash).
- **Layout:**
  - the pool in P3 (N block slots, `birth[]`, allocation bitmap);
  - block-pointer trees in P3, with each pointer holding (address, birth);
  - P1 `ds/(id) → (head root, prev snapshot txg, counters)` and `snap/(ds)/(txg) → (root, counters)`;
  - per (dataset or snapshot), P2 deadlists bucketed by the birth interval between existing snapshots, as in ZFS.
- **Costs:**
  - `snapshot`/`clone`: O(1) writes.
  - `write`: O(depth) P3 block copies.
  - `destroy_snapshot`: walks the next deadlist's bucket of blocks born after the previous snapshot. Cost is O(that count), plus the bucket lookup O(log #snapshots), which the witness design pays too.
  - `diff`: tree walk pruned at birth ≤ txg_A, O(changed · depth).
  - `unique`/`referenced`: kept as counters.
- **Guarantees:**
  - C1 because snapshot roots are immutable.
  - C5 by COW.
  - C3/C4 from deadlist exactness.
  - Trusted layer: yes.
- **FDB limit:** a txg or a destroy over 10 MB / 5 s needs a multi-transaction root switch or chunking.
- **Grade: E / E.**

### P-A5. Append-only verifiable log (RFC 6962)
- **Dropped (A1):** crash n′ ≥ n_pub, corruption detection (`Corrupt`/`Unavailable`), and the durability-ordering obligation.
- **Kept requirements:**
  - `append`, `head`, `get`;
  - inclusion and consistency proofs with their verification;
  - T1–T4 (CR declared, which the challenge allows);
  - append amortised O(log n) hashes and O(1) writes;
  - proof generation in O(log n) reads.
- **Layout:**
  - leaves in a P2 log, with an offset index in P3;
  - hashes of complete subtrees in a P3 append-only array in post-order position, 4 words per hash;
  - published heads in P1.
- **Costs:**
  - `append`: amortised O(1) new complete-subtree hashes and words. `head` combines O(log n) perfect-subtree roots, O(log n) hashes.
  - Proofs: O(log n) P3 reads at O(1) each.
- **Guarantees:** T1 holds because the arrays are append-only. T3/T4 come from RFC 6962 under CR. Trusted layer: yes (append-only).
- **Grade: E / E.** Before A1 this was G: a stale self-consistent head cannot be detected without control over physical placement.

### P-B1. Crash at every point of a multi-block atomic operation
- The core is crash, reorder and tear outcomes. It is dropped entirely by A1, so the grade is **Z**.
- How T3 would fare: `xfer` is one transaction with three point operations, so atomicity comes from the T axiom.

### P-B2. Single-block corruption, stale and misdirected writes
- The core is detection of faults K1–K4. It is dropped by A1, so the grade is **Z**.
- How T3 would fare: before A1 it would have been G. T3 excludes storage faults and offers no placement control, so a layer cannot guarantee independent root copies.

### P-B3. Interrupted, nested and repeated recovery
- The core is the properties of the recovery procedure: idempotence, decision stability, and the reserve and action bounds. It is dropped by A1, so the grade is **Z**.
- How T3 would fare: layer recovery is empty, and T3's own recovery cost is unspecified.

### P-B4. Reclamation racing with snapshots, exhaustion and crashes
- The core is crash-interleaved reclamation, its reserve and exhaustion under crashes. It is dropped by A1, so the grade is **Z**.
- How T3 would fare without crashes:
  - the race reduces to serializable chunked destroy transactions;
  - NoSpace comes from a layer quota counter over the A4 pool;
  - the cost parts are graded under P-A4 (E).

### PB2-1. Lineage-identified cells
- **Dropped (A1):** commit-marker recovery (obligation 3).
- **Kept requirements:**
  - atomic `apply(c, u)`;
  - `value`, `id`, `same` and `occurs`;
  - identity exactly [w]≡, by normal form, or by a fingerprint under CR. No bounds.
- **Layout:**
  - a P2 log of letters per cell (one transaction per `apply`, so no marker is needed);
  - the materialised value in P1;
  - the Foata form in P1 `nf/(c)/(step)/(a) → count`;
  - P3 `last_step[a]` and `occ[a]`.
- **Costs:**
  - `apply`: evaluate ⟦u⟧ on the stored value, append |u| letters, place each in its Foata step in O(|D(a)|).
  - `same`: O(|w|) normal-form compare.
  - `occurs`: O(1).
- **Guarantees:** CH is an obligation on the instance. Identity is computed from the normal form. Trusted layer: yes (no history rewrite).
- **Grade: E / E.**

### PB2-2. Escrowed multi-value branching
- **Dropped (A1):** orphan-record recovery, and the durability ordering of the version record before the CAS.
- **Kept requirements:**
  - `write`, `delete`, `consume`, `fork`, `merge` (raw causal merge with budget-bounded surfacing);
  - a linearizable multi-head CAS;
  - exact ancestry;
  - deterministic truncation;
  - conservation C1–C4.
  - No bounds.
- **Layout:**
  - P1 `ver/(v) → (par, r, n)`, with the map stored as a per-version diff;
  - materialised head maps `hm/(h)/(k) → set of (x, dot)`;
  - `heads` in one key-set;
  - P3 per-version ancestor bitsets (or BFS).
- **Costs:**
  - `write`/`consume`: O(log n).
  - `fork`: copy-on-write head-map sharing, or O(|K|).
  - `merge`: O(|K| · entries · ancestry test), with ancestry in O(1) by bitset (space O(V²/64) words) or O(V) by BFS.
- **Guarantees:**
  - Version creation and the head update are one T3 transaction, so the CAS covers all heads touched.
  - C1 holds atomically.
  - Trusted layer: yes.
- **Grade: E / E.**

### PB2-3. Polynomial-sealed block store
- The core is tamper detection on untrusted storage, with a secret uniform r and pend recovery. That is storage integrity, dropped by A1, so the grade is **Z**.
- How T3 would fare: before A1 it would have been G (secret randomness, plus an adversary who can rewrite storage). The arithmetic itself (seal update O(1), verify O(n), with mod p done by P3 multiply and shift) would be E.

### PB2-4. LCA-closed retention
- **Dropped (A1):** intent-record recovery, and crash idempotence of reclaim and sweep (obligation 4).
- **Kept requirements:**
  - `commit` (with sharing), `branch`, `drop_head`, `pin`/`unpin`, `reclaim` with the LCA precondition, `merge_base`;
  - exact multi-LCA;
  - a linearizable pin against reclaim;
  - sweep soundness and completeness.
  - No bounds.
- **Layout:**
  - P1 `ver/(v) → (par, root)`, `R/(v)`, `Hd/(v)`, `pin/(v) → count`;
  - heap nodes in P3 with reference counts.
- **Costs:**
  - `reclaim(v)`: check v ∉ Hd ∪ P, then test whether v ∈ LCA(a, b) for a, b ∈ R − {v}. By the characterisation, this is the same as v ∉ cl(Hd ∪ P) when v is maximal in R − cl. Computing cl is O(|R|² · LCA). Textbook, no bound.
  - Sweep: freeing by reference count is O(freed).
- **Guarantees:** pin and reclaim are serializable transactions. Trusted layer: yes.
- **Grade: E / E.**

### PB2-5. Glued authority regions
- **Dropped (A1):** the 2PC presumed-abort recovery and coordinator-crash cases. Cross-region atomicity itself is kept and comes from T, so no 2PC is needed.
- **Kept requirements:**
  - `txn` (Uncovered, Unauthorised, Invalid), `split`, `rehome`, `compose`, `read`;
  - G1/G2;
  - authority property (A);
  - consent bound to (T, D), not replayable.
  - No bounds.
- **Layout:** P1 `reg/(i) → (owner, φ)`, `cov/(k)/(i)` (the key → regions index), `sec/(i)/(k) → val`, and `used/(T)` for replay.
- **Costs:**
  - `txn`: O(|D| · regions per key · log n), plus φ checks.
  - `compose`: O(|dom ι| log n) for the coherence check, plus the union-find pushout closure that the flag asks for.
- **Guarantees:**
  - Consent is checked by deterministic signature verification. No secret is needed in T3: unforgeability is the principals' assumption.
  - Replay is blocked by `used/(T)`.
  - Trusted layer: **yes**. Property (A) holds only if every writer goes through the layer.
- **Grade: E / E.**

### PB2-6. Nested lineage cells LIC^(n)
- **Dropped (A1):** the nested commit-marker crash discipline (obligation 2).
- **Kept requirements:** a level-(n+1) `apply` with letters that are level-n traces; identity at every level; batch boundaries stored; letter equality and independence decidable. No bounds.
- **Layout:**
  - P2 log per cell at each level, one entry per outer letter, holding (j, level-n normal form);
  - outer Foata form in P1 `nf/(c)/(step)/(letter-digest-or-id)`;
  - letters interned by normal form in P1 `lt/(nf) → id`.
- **Costs:**
  - letter equality: O(1) by interned id;
  - independence: O(|alph t| · |alph t′|);
  - outer placement: O(steps · checks);
  - batch boundaries are explicit in the P2 entries (obligation 4).
- **Guarantees:** one outer transaction is one T3 transaction, so a letter is never partly exposed. Trusted layer: yes.
- **FDB limit:** only for enormous letters (over 10 MB).
- **Grade: E / E.**

## Totals

- Lenient: E 25, C 0, G 0, O 0, X 0, Z 5. Over the non-Z items (N = 25), E is 25/25.
- Strict: E 22, C 3, G 0, O 0, X 0, Z 5. Strict E is 22/25.
- The 3 strict-C items are C6, P-A2 and P-A3. All three have the same missing primitive, P4 (unordered keyed map, O(|k| + |v|) per operation).
- Growth signal within the batch: round 1 introduced P4 (C6). Round 2 needed no primitive beyond P1–P4.
- Pre-A1 grades, for continuity: P-A5, P-B2 and PB2-3 would have been G. P-B1, P-B3 and P-B4 would have been E, with P-B3 sensitive to whether T3's own recovery cost must be bounded.
