# Sealed withheld challenge set v2 (persistence)

- Date: 2026-12-10
- Selector: independent agent (challenge-selection agent; did not read the research repository)
- Visible set shown to foundation designers (excluded here, together with trivial variants): finite key-value map; finite relation/table; rooted ordered labelled tree; directed labelled graph.
- Composition: 9 challenges. Kind A (established persistent/versioned structures or persistence semantics): A1-A5. Kind B (failure scenarios): B1-B4.

---

## 0. Common framework (binding on all challenges)

### 0.1 Durable medium model D (the ONLY hardware model a proof may use unless an extra assumption is explicitly declared)

- Medium: blocks `0..N-1`, `N` finite and fixed. Each block holds `S >= 1` sectors; a sector holds a fixed-length byte string. Volatile state (all memory, caches, process state) is lost at a crash.
- Primitive actions: `write(a, v)` (issue a write of block value `v` to address `a`), `barrier()` (returns only after every write issued before it is durable), `read(a)`.
- Epoch: the sequence `W = w_1..w_m` of writes issued since the last completed `barrier()`.
- Crash semantics (adversarial reordering): at a crash, for every address `a`, the durable content of `a` becomes either its content at the start of the epoch, or the value of ANY ONE write to `a` in `W` (not necessarily the last). Choices for distinct addresses are independent. No ordering among writes of the same epoch is guaranteed.
- Tearing (mode D_T): if `S > 1`, the choice above is made per sector rather than per block. Single-sector atomicity MAY be assumed only if declared (assumption `SA`); multi-sector atomicity may NOT be assumed.
- Lost/misdirected writes and bit corruption are NOT part of D; they are separately injected faults (B2).
- Allocation: there is a fixed number of blocks; allocation beyond `N` fails with `NoSpace`.

### 0.2 Accommodation, abstraction and outcomes

An accommodation of a challenge must supply:

1. The abstract state space `Σ` and abstract operations exactly as defined in the challenge, expressed in the foundation without changes to the foundation itself.
2. A representation on D and an abstraction function `α : MediumState -> Σ ∪ {Err(e)}` that depends ONLY on durable medium content (not on volatile state, not on an oracle of "what happened before the crash").
3. A recovery procedure `recover` built from primitive actions.
4. For each guarantee: a theorem of the form "for every execution and every fault schedule admitted by the stated fault model, `α(recover(m)) ∈ Allowed`", where `Allowed` is the set given in the challenge.

### 0.3 Global proof obligations distinguishing genuine accommodation

- G1 (No structure-specific foundation change). The foundation text, axioms and primitive definitions are identical before and after the accommodation is added. Any new primitive, axiom, special-case rule or "built-in" for the challenge structure is a FAIL.
- G2 (Not mere serialization). Accommodations that encode the entire abstract state as one opaque value and rewrite it wholesale on every operation fail the per-challenge cost bounds; the cost bounds are part of the guarantee, not optional. Identity (as defined per challenge) must be a first-class notion in the accommodation, not "byte offset in a blob".
- G3 (Assumption disclosure). Every assumption beyond D (e.g. `SA`, collision resistance of a hash, a checksum width, a monotonic clock, a single writer) must be listed. A proof whose correctness depends on in-order persistence, atomic multi-block writes, atomic multi-sector writes, non-volatile caches, or "the disk does not lie" without declaring it is a FAIL. Declared assumptions are allowed only where the challenge permits them.
- G4 (Universality over faults). Guarantees must be proven for all fault schedules in the model (symbolically or by exhaustive enumeration of a finite schedule space shown to be complete), not demonstrated by testing samples.
- G5 (Exact outcome sets). The accommodation may NOT widen the allowed outcome set (e.g., by adding "undefined" or "may return any value"). It MAY narrow it (be stronger).
- G6 (Same foundation for all). The same foundation must serve all nine challenges; per-challenge representations are expected, per-challenge foundations are not.

Satisfiability note: every challenge below has at least one known class of real implementations satisfying it (indicated as "Witness"); the witness indicates satisfiability, not a required design.

---

## A1. Content-addressed commit DAG with references, compare-and-swap ref updates, three-way merge and reachability GC

### Definition
- `H : Bytes -> {0,1}^h` a hash function. Declared assumption permitted: `CR` (H is injective on every set of encodings that ever occurs in an execution). No other use of H is permitted.
- Objects: `Blob(bytes)`; `Tree(entries)` where `entries` is a finite map from names (non-empty byte strings without `/`) to `(kind ∈ {blob, tree}, id)`; `Commit(tree_id, parents, meta)` where `parents` is a finite ORDERED list of commit ids (possibly empty) and `meta` is an opaque byte string.
- `id(o) = H(enc(o))` with `enc` a fixed canonical injective encoding (tree entries sorted by name).
- Store `O`: finite partial map `id -> object` with `O(id(o)) = o`.
- Refs `R`: finite partial map `refname -> commit id`.
- Reflog retention set `L`: finite set of commit ids (previous ref values retained for a declared policy; may be empty).

### Operations
- `put(o) -> id(o)`. Idempotent. Precondition: every id referenced by `o` is in `dom(O)`.
- `commit(tree_id, parents, meta) -> id`: equals `put(Commit(...))`; precondition `tree_id` is a tree in O, each parent is a commit in O.
- `update_ref(name, expected, new)`: `expected ∈ CommitId ∪ {absent}`. Atomic compare-and-swap: succeeds iff `R(name) = expected` (or `name ∉ dom(R)` when `expected = absent`); on success `R(name) := new` and the old value is added to `L` per policy; otherwise returns `Conflict(R(name))` and changes nothing. `new` must be a commit whose closure is in O.
- `ancestors(c)`: reflexive-transitive closure over parents. `merge_bases(c1, c2)`: the set of maximal elements (w.r.t. ancestor order) of `ancestors(c1) ∩ ancestors(c2)`. This set may have more than one element (criss-cross histories).
- `merge3(b, x, y)` on trees, defined path-wise over the union of paths (full paths to blobs): for path `p` with values `b_p, x_p, y_p ∈ Id ∪ {missing}`: if `x_p = y_p` result `x_p`; else if `x_p = b_p` result `y_p`; else if `y_p = b_p` result `x_p`; else `Conflict(p)`. Additionally a path that is a blob on one side and a prefix of a path on the other side is `Conflict(p)`. Result: a tree, or a non-empty finite set of conflict paths.
- `merge(c1, c2)`: if `c1 ∈ ancestors(c2)` return fast-forward `c2` (symmetrically); if `|merge_bases| = 1` use that base; if `> 1` the accommodation must choose ONE of: (i) reject with `AmbiguousBase`, or (ii) recursively merge the bases pairwise in a declared deterministic order to form a virtual base (if that recursive merge conflicts, return `AmbiguousBase`). The choice must be declared and is then part of the specification.
- `gc()`: removes from O every object not reachable from `ran(R) ∪ L ∪ P`, where `P` is the set of "pinned" ids of in-progress operations (see failure semantics).

### Invariants
- I1 Closure: every id referenced by any object in O, by R, or by L is in `dom(O)`.
- I2 Immutability: once `O(i) = o`, `O(i) = o` at every later time while `i ∈ dom(O)`.
- I3 Acyclicity of the parent relation (must be PROVEN from CR and the construction order, not assumed).
- I4 Refs point to commits.

### Identity semantics
- Objects: identity is content. Two puts of equal objects are the same object; there is no notion of a "copy".
- A commit's identity includes its parents and meta: the same tree with different history is a different commit.
- Refs: identity is the name; the value is mutable. Deleting and recreating a ref yields the same ref identity.

### Failure semantics
- Crash at any point (model D, D_T allowed with declared SA) during any sequence of `put`/`commit`/`update_ref`/`gc`.
- After recovery: for every ref, `R'(name) ∈ {value before the last in-flight update_ref on name, value after it}`; every update_ref that returned success is durable (success may be returned only after durability). Orphan objects (written but unreferenced) are allowed. I1-I4 hold.
- GC race: if a `commit` and a subsequent successful `update_ref` referencing new objects run concurrently with `gc`, no object reachable from the resulting R may have been removed. The pinning mechanism `P` (or an equivalent grace rule) must be defined and its correctness proven.
- Concurrent `update_ref` calls with the same `expected` on the same name: exactly one succeeds.

### Guarantee and allowed outcomes
- Allowed post-recovery states: `(O', R', L')` such that I1-I4 hold, each `R'(n)` is as stated above, and `O' ⊇ closure(ran(R') ∪ L')`.
- `merge3` laws must hold as theorems: (M1) `merge3(b, x, x) = x`; (M2) `merge3(b, b, y) = y`; (M3) `merge3(b, x, y) = merge3(b, y, x)` (including the identical conflict set); (M4) the result of a non-conflicting merge contains, for every path where exactly one side changed relative to `b`, that side's value.
- Determinism: `merge(c1, c2)` is a function of `(O, c1, c2)` only.

### Proof obligations (anti-serialization)
- Structural sharing: a commit whose tree differs from its parent's tree at exactly one path of depth `d` must add at most `d + 2` new objects to O (prove). Storing `k` such commits on a base of total size `s` uses `O(s + k*(d+2)*maxnode)` space.
- `update_ref` must write O(1) medium blocks independent of `|O|`.
- I3 must be derived; a model that takes acyclicity as an axiom of the representation does not count.
- Witness: distributed version-control systems based on content-addressed commit graphs (e.g. git) with lock-file or CAS ref updates.

---

## A2. Multi-version store with snapshot isolation, time-travel reads and horizon-based version reclamation

### Definition
- Keys `K`, values `V`, tombstone `⊥ ∉ V`. Timestamps: a totally ordered, strictly increasing counter `ts ∈ ℕ`.
- Version: `(k, val ∈ V ∪ {⊥}, begin, end ∈ ℕ ∪ {∞}, txn)`.
- Committed history for key `k`: set of committed versions whose `[begin, end)` intervals are pairwise disjoint, contiguous (each `end` equals the next `begin`), and the latest has `end = ∞`.
- Transaction `T`: `start_ts(T)` assigned at begin; buffer of writes `W_T : K -> V ∪ {⊥}`; `commit_ts(T)` assigned at commit, strictly greater than every timestamp previously assigned.
- Retention floor `F ∈ ℕ` (administratively set, monotonically non-decreasing). Horizon `h = min({start_ts(T) : T active} ∪ {F})`.

### Operations
- `begin() -> T`.
- `read(T, k)`: if `k ∈ dom(W_T)` return `W_T(k)` (as "absent" for ⊥); else return the value of the committed version of `k` with `begin <= start_ts(T) < end`, or "absent" if none or it is ⊥.
- `write(T, k, v)`, `delete(T, k)` (writes ⊥).
- `commit(T)`: First-committer-wins: abort with `WriteConflict` iff some committed `T'` has `start_ts(T) < commit_ts(T')` and `dom(W_T') ∩ dom(W_T) ≠ ∅`. Otherwise atomically: for each `k ∈ dom(W_T)`, close the current version (`end := c`) and add `(k, W_T(k), c, ∞, T)` where `c = commit_ts(T)`.
- `abort(T)`.
- `as_of(t, k)`: if `t < h` return `TooOld`; else the value of the committed version with `begin <= t < end`.
- `vacuum()`: physically removes committed versions with `end <= h`, except that for each key it keeps the version visible at `h` (the one with `begin <= h < end`). Tombstone versions with `end = ∞` and `begin <= h` may be removed together with the key's entire chain only if no version is visible at any `t >= h` other than ⊥.

### Invariants
- V1 Interval discipline for committed versions per key (disjoint, contiguous, last ends at ∞).
- V2 Snapshot consistency: the set of committed values visible to `T` equals the state obtained by applying, in `commit_ts` order, all transactions with `commit_ts <= start_ts(T)`.
- V3 Monotonic timestamps, including across crash/restart.
- V4 Vacuum preserves `as_of(t, k)` for all `t >= h` and all k.

### Identity semantics
- Key identity is the key value; delete-then-reinsert continues the same key's chain.
- Version identity is `(k, begin)`.
- Transaction identity is its id; a transaction is never committed twice.

### Failure semantics
- Commit acknowledgement is given only after the commit is durable.
- Crash (D, D_T with declared SA) at any point, including during vacuum.
- After recovery: the set of committed transactions `S` satisfies: (a) `S ⊇` all acknowledged commits; (b) `S ⊆` all transactions that requested commit; (c) `S` is downward closed in `commit_ts` order among requested commits (no "holes": if `T ∈ S` and `T'` requested commit with `commit_ts(T') < commit_ts(T)` and `T'` was not aborted, then `T' ∈ S`). Non-members of S leave no visible trace.
- After recovery, the next timestamp issued exceeds every timestamp present on the medium.
- Vacuum interrupted at any point: for all `t >= h` (h as of vacuum start) and all `k`, `as_of(t, k)` is unchanged.

### Guarantee and allowed outcomes
- Post-recovery abstract state ∈ { state(S) : S satisfies (a)-(c) }.
- Isolation is EXACTLY snapshot isolation: the accommodation must exhibit that the classical write-skew history (two transactions each reading x and y, one writing x, the other writing y, disjoint write sets, both commit) is ALLOWED, and that the lost-update history (both write x) is REJECTED (one aborts). Claiming serializability is a failed specification match (G5 forbids widening and the specification fixes the exact level; narrowing to serializable is NOT acceptable here because the challenge is SI's exact semantics: both outcomes of the write-skew test must be reachable).
- `as_of` never returns a wrong value: for `t < h` the only allowed answer is `TooOld`.

### Proof obligations
- V2 and V4 as theorems; vacuum safety: no version visible to an active snapshot or to any `t >= h` is removed.
- Cost: `read`/`as_of` cost independent of the number of OTHER keys and of versions of k outside the relevant interval search (logarithmic in versions of k is acceptable); a commit writes O(|W_T|) blocks plus O(1), independent of the store size.
- Witness: MVCC databases with snapshot isolation and vacuum/garbage collection based on oldest-active-snapshot horizon. (Snapshot isolation anomalies including write skew are described in Berenson et al., "A Critique of ANSI SQL Isolation Levels", SIGMOD 1995.)

---

## A3. Offset-addressed append-only log with retention truncation and key-based compaction

### Definition
- Record: `(o ∈ ℕ, k ∈ K ∪ {null}, v ∈ V ∪ {⊥}, τ ∈ ℕ)` (offset, key, value or tombstone, append time).
- Log `L`: finite sequence of records with strictly increasing offsets. `next` = next offset to assign (`next > ` every offset ever assigned). `start` = log start offset. `cp` = cleaner point (`start <= cp <= next`). Delete-retention `d ∈ ℕ`.
- `keymap(L)`: fold over L in offset order, `null`-key records ignored, `⊥` removes the key.

### Operations
- `append(batch of (k, v)) -> offsets`: assigns consecutive offsets `next, next+1, ...`; the batch is atomic (all or none).
- `read(o, max)`: returns records with offset `>= max(o, start)` in offset order, up to `max` records. If `o > next` returns `OffsetOutOfRange`.
- `truncate_before(o)`: `start := max(start, min(o, next))`; removes records with offset `< start`.
- `compact(cp')` with `cp <= cp' <= next`: for every record `r` with `r.o < cp'` and `r.k ≠ null`: remove `r` if some record `r'` with the same key has `r'.o > r.o`; remove a tombstone `r` (sole remaining record of its key below `cp'`) if `now - r.τ >= d` and no later record of that key exists. Null-key records below `cp'` are removed. Records with `o >= cp'` are untouched. `cp := cp'`.
- Consumer groups: `commit_pos(g, o)`, `pos(g)`.

### Invariants
- L1 Offsets strictly increasing; never reassigned, never reused, even after truncation, compaction or crash.
- L2 Compaction equivalence: `keymap(compact(L)) = keymap(L)` up to removal of tombstoned keys (i.e., equal as maps from keys to V).
- L3 Surviving records keep their offsets and contents.
- L4 Tail integrity: records with `o >= cp` form exactly the appended records in that offset range with no gaps.

### Identity semantics
- A record's identity is its offset. A record removed by compaction no longer exists; a read starting at its offset returns the next surviving record.
- Consumer positions are offsets; they remain meaningful across compaction (L1, L3).

### Failure semantics
- Crash (D, D_T) during append: durable log after recovery is a prefix-by-offset of the appended records (no holes in `[cp, next')`), contains every append acknowledged as durable, and never contains a partial batch.
- Crash during compaction or truncation: for every key, after recovery, `keymap` equals the pre-compaction `keymap` (compaction is never observable as data loss), and every surviving record has its original offset and content. A compaction may be partially applied (some segments compacted, others not).
- After recovery `next' >= ` every offset ever returned to a client, and no offset returned to a client is reassigned to a different record.

### Guarantee and allowed outcomes
- Post-recovery `L'` such that: L1, L3, L4 hold; `L'` is a subsequence of `L_app` (the records appended up to some prefix `P` with acked ⊆ P ⊆ requested, batch-closed); `keymap(L') = keymap(P)` restricted to offsets `>= start`; `start'` and `cp'` each equal their pre-crash value or the value being installed by the in-flight operation.

### Proof obligations
- L2 as a theorem; offset stability across all three mutations and crash.
- Cost: append writes amortised O(size of batch) blocks plus O(1); compaction work is O(size of compacted range); a full-log rewrite on append or compaction of untouched ranges is a FAIL.
- Witness: log-structured message brokers with retention and log compaction.

---

## A4. Copy-on-write block store with snapshots, writable clones, birth-time space accounting and atomic transaction groups

### Definition
- Logical content of a dataset: total map `lbn ∈ [0, M) -> data block` (unwritten = zero block).
- Physical pool: `N` blocks; each allocated block has `birth ∈ ℕ` (transaction-group number when written).
- Representation contract (abstract, not prescriptive): a dataset is a root reference to an immutable pointer structure mapping lbn to physical blocks; updates are copy-on-write.
- Transaction group (txg) `g ∈ ℕ`: all mutations issued in a txg commit atomically.
- Objects: datasets (with mutable head), snapshots `(dataset id, txg)` (immutable), clones (datasets whose initial content is a snapshot's content; a clone has `origin = snapshot`).

### Operations
- `write(ds, lbn, data)`; `read(ds|snap, lbn)`.
- `snapshot(ds, name)`: records the head content as of the current txg boundary.
- `clone(snap, name)` -> new dataset.
- `destroy_snapshot(snap)`: fails with `HasDependents` if any clone has this origin; otherwise removes it and frees exactly the blocks referenced only by it.
- `destroy_dataset(ds)`: fails if it has snapshots with dependent clones.
- `rollback(ds, snap)`: allowed only if `snap` is the most recent snapshot of `ds`; head content := snap content.
- `diff(snapA, snapB)` (A older, same lineage): set of lbns whose content differs.
- Accounting: `referenced(x)` = number of distinct physical blocks reachable from x; `unique(x)` = number of blocks that would be freed by destroying x alone; `used` = number of allocated blocks.

### Invariants
- C1 Snapshot immutability: for every snapshot s and lbn, `read(s, lbn)` never changes over s's lifetime (including across crashes).
- C2 No dangling: every block reachable from any head, snapshot or clone is allocated.
- C3 No leak (after recovery and completion of pending frees): every allocated block is reachable. `used = |⋃ reachable|`.
- C4 Accounting exactness: `unique(s)` equals the number of blocks actually freed by `destroy_snapshot(s)` executed immediately.
- C5 Clone independence: writes to a clone never change its origin or any other dataset, and vice versa.

### Identity semantics
- Dataset and snapshot identities are internal ids distinct from names; renaming does not change identity.
- Snapshot identity is `(dataset id, txg)`; a clone is a distinct dataset that shares blocks with its origin.
- Block identity is `(physical address, birth)`: a reused address with a new birth is a different block.

### Failure semantics
- Crash during txg `g` (D, D_T with declared SA): after recovery the pool is exactly the committed state of txg `g-1` or of txg `g` (the latter only if g's commit point became durable). Nothing from a partially written txg is visible.
- Crash during destroy_snapshot (which may span txgs via a durable pending-free list): after recovery, the snapshot either exists with full content or does not exist; in the latter case each block it uniquely owned is either free or on a durable pending-free list that recovery drains (C3 then holds after draining).

### Guarantee and allowed outcomes
- Post-recovery state ∈ {committed(g-1), committed(g)} satisfying C1-C5 (C3 after draining).
- `diff`, `unique`, `referenced` answers are exact.

### Proof obligations (anti-serialization; cost guarantees)
- `snapshot` and `clone` write O(1) blocks, independent of dataset size (no copying).
- A write of one lbn writes O(depth) new blocks.
- `destroy_snapshot(s)` and `diff(a, b)` do work proportional to the number of blocks born between the relevant txgs (plus O(depth) per such block), NOT proportional to dataset size. Prove using birth times or an equivalent mechanism.
- C1-C5 as theorems quantified over all operation sequences and crash points.
- Witness: copy-on-write file systems/volume managers with birth-time-based snapshot and space accounting (ZFS-style designs).

---

## A5. Append-only verifiable log (Merkle tree hash with inclusion and consistency proofs)

### Definition
- Leaves `D = (d_0, ..., d_{n-1})`, byte strings. Hash `H` with declared assumption `CR` (collision resistance; stated as: the adversary/environment cannot exhibit two distinct inputs with equal H outputs).
- Merkle tree hash exactly as in RFC 6962 (Certificate Transparency), section 2.1: `MTH({}) = H("")`; `MTH({d_0}) = H(0x00 || d_0)`; for `n > 1`, with `k` the largest power of two strictly less than `n`, `MTH(D[0:n]) = H(0x01 || MTH(D[0:k]) || MTH(D[k:n]))`.
- Tree head: `(n, MTH(D[0:n]))`. A tree head is "published" when returned to any client.

### Operations
- `append(d) -> index`.
- `head() -> (n, root)`.
- `inclusion_proof(i, n)` and `consistency_proof(m, n)` (for `0 < m <= n`) as in RFC 6962 section 2.1.1/2.1.2; `verify_inclusion(d, i, n, root, proof)`, `verify_consistency(m, root_m, n, root_n, proof)`.
- `get(i)`.

### Invariants
- T1 Append-only: for every two heads `(m, r_m)`, `(n, r_n)` ever published with `m <= n`, `D_n[0:m] = D_m`.
- T2 Completeness: every honest proof verifies.
- T3 Soundness (under CR): if `verify_inclusion(d, i, n, r, π)` succeeds then `d = D[i]` for the D with `MTH(D[0:n]) = r`; analogous for consistency.
- T4 Proof size `O(log n)` hashes.

### Identity semantics
- Leaf identity = index. Head identity = `(n, root)`. Two heads with equal n and different roots constitute equivocation.

### Failure semantics
- Crash (D, D_T) at any point, including between computing a head and returning it.
- After recovery the log has size `n' >= n_pub` (the largest published n) and `D'[0:n_pub] = D[0:n_pub]`. Rolling back below a published head, or presenting a different prefix, is equivocation.
- Corruption of stored leaf/node data (B2 faults applied to this structure): any served proof or leaf that would not verify against a published head must be detected and reported as `Corrupt`, never served as valid.

### Guarantee and allowed outcomes
- Post-recovery: `(n', D')` with `n' >= n_pub`, `D'[0:n_pub] = D[0:n_pub]`; or the explicit state `Unavailable(Corrupt)`. Forbidden: any `D'` with a different `n_pub`-prefix, or `n' < n_pub` without `Unavailable`.

### Proof obligations
- T1-T4 as theorems; T3 must be reduced to CR explicitly.
- Durability ordering: a head is published only after leaves `[0, n)` and enough state to regenerate proofs are durable (proven from the D barrier semantics, not assumed).
- Cost: append amortised O(log n) hash computations and O(1) amortised block writes; proof generation O(log n) reads. Recomputing the whole tree per append is a FAIL.
- Witness: Certificate Transparency logs (RFC 6962).

---

## B1. Crash at every point of a multi-block atomic operation under adversarial reordering and tearing

### Scenario (precise)
- Abstract state: a finite set of accounts `A = {a_1, ..., a_r}` with `r >= 3`, balances in ℤ, plus an operation counter `c ∈ ℕ`. This is used only as the abstract specification of the test operation; the accommodation must host it inside AT LEAST TWO of A1-A5 accommodations' representations (e.g., as a tree in A1, as keys in A2) and, separately, generically.
- Operation `xfer(i, j, x)`: `bal(a_i) -= x; bal(a_j) += x; c += 1`, atomically. The representation must be such that `a_i`, `a_j` and `c` reside in pairwise distinct medium blocks (the accommodation must exhibit layouts forcing this; e.g. by making each account large enough to fill a block).
- Fault schedule: let `σ = p_1 ... p_L` be the primitive action sequence issued by `xfer` up to and including its acknowledgement. For every `t ∈ {0, ..., L}`, crash immediately after `p_t`; for each crash, every durable outcome admitted by D (per-block choice) AND by D_T (per-sector choice, with the accommodation's declared SA if any). Then run `recover` once without faults.
- Variant B1-S: the crash is replaced by service termination (process killed; issued writes behave as in D). Same allowed outcomes.

### Allowed outcome set
- If the crash is before acknowledgement: `α(recover(m)) ∈ {s_0, s_1}` where `s_0` is the pre-state and `s_1 = xfer(s_0)`.
- If the crash is after acknowledgement: `α(recover(m)) = s_1`.
- In both cases: `Σ bal` unchanged; `c ∈ {c_0, c_0 + 1}` and `c = c_0 + 1 ⇔` balances equal those of `s_1`.
- Forbidden: any state with exactly one of the two balance changes, any state where `c` disagrees with balances, any `Err`.

### Proof obligations
- The proof must not assume ordered persistence within an epoch; it must cover the case where a later-issued write (e.g. a commit record or root pointer) persists while an earlier-issued write in the same epoch does not.
- If the accommodation relies on a checksum to recognise an incomplete commit record, the checksum width `w` must be declared and the guarantee stated as holding except with probability `<= 2^-w` per crash for non-adversarial torn content; this is allowed and must be explicit.
- The number of crash points and outcomes is finite; an exhaustive or symbolic case analysis proven complete is required (G4).
- Satisfiability: write-ahead logging with a checksummed commit record and a barrier before acknowledgement, or shadow paging with a barrier before a checksummed root switch, satisfies the outcome set.

---

## B2. Single-block corruption, stale (lost) writes and misdirected writes: detect, correct or report, never lie

### Scenario (precise)
- Start from a durable state `s` (all barriers complete) of any A1-A5 accommodation (the accommodation must cover all five, or prove a generic theorem that applies to all five representations).
- Inject exactly ONE of the following faults on exactly one block `a` (any block, including roots, superblocks, allocation metadata, logs, indices):
  - K1 bit corruption: content replaced by an arbitrary different value.
  - K2 lost write (stale block): the most recent write to `a` (which was acknowledged by a completed barrier) is lost; `a` contains its previous, self-consistent content (a block that was valid at an earlier time).
  - K3 misdirected write: a write intended for `a` landed at `a'` instead; `a` holds its previous content and `a'` holds a self-consistent block that belongs at `a`.
  - K4 zeroing: content becomes all zeros.
- Then perform `recover` and an arbitrary sequence of read operations of the structure.

### Allowed outcome set (for every read)
- The correct answer per `s`; OR
- `IntegrityError` for that read (the accommodation may refuse to answer reads whose result depends on the damaged block); OR
- if the damaged block is a root/superblock and the accommodation falls back to an older durable root: the explicit state `RolledBack(t)` reported to the caller BEFORE any read is served, where `t` identifies the earlier state, and all subsequent reads are correct for that earlier state. For A5, `RolledBack` below a published head is forbidden (must be `Unavailable(Corrupt)`).
- If the accommodation declares redundancy (e.g., `k >= 2` copies or parity) for some blocks, the correct answer is REQUIRED for faults on those blocks.
- Forbidden: returning any wrong value as valid; silently presenting an older state as current; recovery modifying undamaged data to agree with damaged data.

### Proof obligations
- K2 and K3 must be covered explicitly: a checksum stored inside the block itself does not detect a self-consistent stale or misdirected block; the proof must show the mechanism used (e.g., checksum or generation number held in the referencing parent, or address bound into the checksum) detects them.
- Detection guarantees relying on a w-bit non-cryptographic checksum must be stated as probabilistic for K1 (failure `<= 2^-w`); for adversarial K1, a cryptographic hash and CR must be declared. K2, K3, K4 must be detected deterministically (no probabilistic escape) when the parent's integrity data is intact.
- The theorem must be quantified over every block address and every fault kind; "the superblock is replicated so it can't fail" is not a proof unless replication is in the representation and covered.
- Satisfiability: Merkle-style parent-held checksums with birth/generation numbers plus a ring of root copies satisfy all allowed outcomes.

---

## B3. Interrupted, nested and repeated recovery (idempotence, decision stability, bounded resources)

### Scenario (precise)
- Start from any crash medium state `m_0` reachable in B1 (any crash point, any reordering/tearing outcome) or in any A1-A5 failure semantics.
- Run `recover`. Inject a crash (D, D_T) after each primitive action `q_u` of recovery, for every `u`. Recover again from that state, again injecting crashes at every point, to nesting depth 3. At depth 3 recovery runs to completion without faults.
- Additionally: the medium has ZERO free blocks at `m_0` (all allocatable blocks in use, apart from whatever the accommodation declares as a fixed reserve `r` set aside at format time and counted in `N`).
- Service termination may substitute for any crash.

### Allowed outcome set
- Let `Allowed(m_0)` be the allowed set for the original crash (from B1 or the relevant A-challenge). The final `α` value after the fault-free completion must be in `Allowed(m_0)`.
- Decision stability: the accommodation declares a durable decision point in recovery (the moment it is committed to one member of `Allowed(m_0)`). If any recovery attempt passed that point, every subsequent completion yields that same member. (E.g., once recovery durably chose `s_1`, a later crash must not yield `s_0`.)
- Idempotence: `α(recover(recover(m))) = α(recover(m))`, and for all interrupted intermediates `m'` produced by crashing recovery, `α(recover(m')) ∈ Allowed(m_0)` and respects decision stability.
- Resources: recovery completes using at most the declared reserve `r` of blocks; it never fails with `NoSpace`. Recovery performs at most `f(size of the un-checkpointed region)` primitive actions for a declared function `f`, independent of the total structure size.
- No reads or writes from clients are served until a recovery completes.

### Proof obligations
- Idempotence and decision stability as theorems over all nested crash points (finite but large: a symbolic argument with a proven-complete case split is required).
- Termination and the resource bound must be proven, including at zero free space.
- A recovery that "works" only because a crash cannot happen during it (e.g., assuming recovery is short) is a FAIL under G3.
- Satisfiability: redo-only (or idempotent redo/undo with logged compensation) recovery with a pre-reserved log/scratch area satisfies these.

---

## B4. Interrupted reclamation racing with snapshot creation and mutation, under space exhaustion

### Scenario (precise)
- Use the accommodation of A4 (mandatory) and of A2 (mandatory; snapshots = active transactions / retention floor, reclamation = vacuum).
- Initial state: dataset head `H_0`; old snapshot `S_old` sharing some blocks with `H_0` and uniquely owning others; free blocks = `f_0`.
- Interleaving (all interleavings of the following are to be covered, at primitive-action granularity):
  1. `destroy(S_old)` (A4: destroy_snapshot; A2: raise F / end the oldest transaction then vacuum).
  2. `snapshot(H)` creating `S_new` (A4: snapshot; A2: begin a transaction / as_of at current ts).
  3. a sequence of mutations of the head that overwrites blocks shared with both `S_old` and `S_new`.
  4. the free count is driven to 0 during step 3 (e.g., `f_0` small), so some allocation fails.
- Crashes injected at every primitive action (D, D_T), including during recovery (per B3 rules, depth 1 suffices here).

### Allowed outcome set
- Safety: after recovery, every surviving snapshot's content equals its content at creation (C1 / V2), and every surviving head equals the head after some prefix of the acknowledged-or-in-flight mutations.
- `S_new`: exists with content equal to the head at its declared linearisation point if its creation was acknowledged; if in flight, either exists (with that content) or does not exist.
- `S_old`: either exists with full content or is gone; never partially present.
- Exhaustion: a mutation that cannot allocate returns `NoSpace` and leaves the abstract state unchanged (atomic failure); the store remains usable; `destroy(S_old)` MUST be able to complete even when free = 0 at its start (it may use only the declared reserve `r`), so that space can always be recovered.
- Space exactness: after recovery and completion of pending frees, `free = N - r - |reachable|` exactly. Forbidden: any leak, any double free, any block reachable from a surviving snapshot/head that is free or reused.

### Proof obligations
- The free-space accounting invariant across all interleavings and crash points.
- Proof that freeing in `destroy` never frees a block referenced by `S_new` regardless of whether `S_new` was created before or after `destroy` started (the classic reclamation/snapshot race); a global lock that serialises everything is acceptable only if its effect on the stated cost bounds of A4 is shown to still meet them.
- Reserve sufficiency: a declared bound `r` and a proof that every reclamation and recovery completes within it.
- Satisfiability: birth-time-based frees with a durable deferred-free list, linearised snapshot creation at txg boundaries, and a format-time reserve (slop space) satisfy the outcome set.

---

## Consistency and satisfiability check (selector's record)

- Each challenge's allowed set is non-empty and contains at least the outcome produced by the named witness design under model D with at most the assumptions the challenge permits (SA, CR, declared checksum width).
- No challenge requires a property that contradicts another: A2 fixes SI (not serialisable) intentionally; A4's atomic-txg crash semantics are compatible with B1, B3 and B4; A5 forbids rollback below a published head while B2 permits declared rollback elsewhere, and B2 states the A5 exception explicitly.
- Visible-set exclusion: none of A1-A5 is a finite key-value map, relation/table, rooted ordered labelled tree, or directed labelled graph as such; each adds history, identity, reclamation, integrity or crash semantics that are the substance of the challenge. B1 uses a balance map only as the specification of a test operation hosted inside A-challenge representations.
- Citations used: RFC 6962 (Certificate Transparency); Berenson et al., SIGMOD 1995. No other specific publications are cited.
