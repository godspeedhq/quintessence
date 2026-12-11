# Sealed blind invention set v2 (persistence)

- Date: 2026-12-10
- Author: independent blind agent
- Status: SEALED. Written without access to the candidate foundation or to any file in the
  programme repositories other than this one.
- Count: 6 inventions (B2-1 to B2-6).

Requirement coverage:

| Requirement | Invention(s) |
|---|---|
| Identity defined through history | B2-1, and B2-6 (recursive) |
| Branching with a non-trivial merge or reconciliation rule | B2-2 |
| Integrity guarantee partial or probabilistic by design | B2-3 |
| Reclamation of old state constrained by a global invariant | B2-4 (and B2-2's conservation law constrains orphan discard) |
| Recursive family built from another invention | B2-6 (built from B2-1) |
| Authority and composition | B2-5 (and authority for merges in B2-2) |

Conventions. `A ⇀ B` is a partial function. `anc*(v)` is the set of reflexive ancestors of a version `v`
in a finite acyclic history graph. `max(X)` is the set of maximal elements of a finite poset subset.
"Fails" always means: the operation returns an error value and the durable state is unchanged.
"Crash" means: the process stops at an arbitrary point, volatile memory is lost, and durable
storage holds whatever writes completed. Each completed write is assumed atomic at its granularity
(a single log record or a single pointer word). That assumption is part of what a faithful
implementation must justify.

---

## B2-1. Lineage-identified cells (identity is a trace class of the history)

### Intuition
An object *is* its history, modulo reordering of independent steps. Two objects with equal current
values but non-equivalent histories are different objects. Two histories that differ only by
swapping commuting steps are the same object.

### Definition
Parameters:
- a set `S` of values and an initial value `s0 ∈ S`;
- an operation alphabet `Σ` (finite or countable); each `a ∈ Σ` has a partial transition `⟦a⟧ : S ⇀ S`
  (undefined means "the operation fails in this value");
- an independence relation `I ⊆ Σ × Σ`, symmetric and irreflexive.

**Commutation hypothesis (CH).** For all `(a,b) ∈ I`: `⟦a⟧∘⟦b⟧ = ⟦b⟧∘⟦a⟧` as partial functions,
*including definedness*: for every `s`, `⟦b⟧(⟦a⟧(s))` is defined iff `⟦a⟧(⟦b⟧(s))` is defined, and then they are equal.

Let `≡` be the least congruence on `Σ*` with `ab ≡ ba` for `(a,b) ∈ I`; `M = Σ*/≡` is the trace monoid.
Extend `⟦·⟧` to words by composition (`⟦ε⟧ = id`).

**State space.** A cell is a pair `(s0, w)` with `w ∈ Σ*` and `⟦w⟧(s0)` defined. Durable
representation: the log `w` plus transaction markers (below).

**Observations.**
- `value(s0,w) = ⟦w⟧(s0)`.
- `id(s0,w) = (s0, [w]≡)`.
- `same(c1,c2)` iff `id(c1) = id(c2)`.
- `occurs(c, a)` = number of occurrences of `a` in `w` (invariant under `≡`).

**Operations.**
- `apply(c, u)` for a word `u ∈ Σ+` (a transaction). If `⟦u⟧(value(c))` is defined, the result is
  `(s0, w·u)`; otherwise it fails. All-or-nothing: no prefix of `u` is ever observable.
- There is no deletion or rewrite of history. "Undo" is a new letter whose transition inverts another;
  identity records it.

**Crash behaviour.** Durable log: a sequence of letters, each transaction followed by a commit marker
`†`. `apply` appends the letters of `u` and then `†`, then returns. Recovery truncates the log after the
last `†`. The recovered cell is the cell of the last committed transaction. A crash before `†` is
durable leaves the cell as it was before the call; a crash after `†` leaves it as after the call.

### Invariants
- (I1) `⟦w⟧(s0)` is defined (the log replays).
- (I2) The log is a concatenation of committed transactions followed by at most one uncommitted suffix,
  and only the committed part is ever observed.

### Well-definedness
Lemma. If `w ≡ w'` and `⟦w⟧(s)` is defined, then `⟦w'⟧(s)` is defined and equal.
Proof: `≡` is the reflexive-transitive closure of single swaps `x a b y ↦ x b a y` with `(a,b) ∈ I`. One
swap preserves the composite partial function by (CH) and congruence of composition. Induct on the
number of swaps. ∎

So `value` factors through `id`: equal identity implies equal value. The converse fails, by design.
`apply` respects `≡`: if `w ≡ w'` then `wu ≡ w'u`, so `id(apply(c,u))` depends only on `id(c)` and `u`.

Deciding identity. By the projection lemma for trace monoids (stated from memory; see the flag), `w ≡ w'`
iff for every pair `{a,b}` with `(a,b) ∉ I` (including `a = b`) the projections of `w` and `w'` onto
`{a,b}` are equal. A canonical representative is the lexicographic or Foata normal form, so a digest of
the normal form can serve as a fingerprint.

### Small model
`S = ℕ²`, `s0 = (0,0)`, `Σ = {x+, x-, y+}`. `x+` adds 1 to the first coordinate. `x-` subtracts 1 from it
and is undefined at 0. `y+` adds 1 to the second coordinate. `I = {(x+,y+),(y+,x+),(x-,y+),(y+,x-)}`.
(CH) holds: `y+` neither reads nor writes the first coordinate, and `x±` touches only the first.
- `x+ y+ ≡ y+ x+`: the same object.
- `ε` and `x+ x-` both have value `(0,0)` but different identities (`occurs(x+)` is 0 versus 1).
- `x- x+` is not a cell: `⟦x-⟧(0,0)` is undefined.
- `apply(c, x+ x- x-)` from value `(0,0)` fails as a whole, although its prefix `x+ x-` alone would succeed.

### What a faithful implementation must prove
1. (CH) for the implemented transitions, including that failure behaviour commutes. A transition that
   fails on resource exhaustion in one order but not the other breaks (CH).
2. The identity fingerprint is a function of `[w]≡` (normal form correctly computed). If the fingerprint
   is a hash, injectivity holds only up to collision resistance, which is an assumption and not a theorem.
3. Recovery returns exactly the committed prefix. The commit marker is written after, and is durable
   no earlier than, all letters of its transaction.
4. The replay engine computes `⟦w⟧(s0)`, the same function the specification uses.

### Resemblance
Mazurkiewicz trace theory, and partial-commutation patch theories in version control
(Darcs-style or Pijul-style commutation). Also hash-chained commit identities, which are the
degenerate case `I = ∅`. No novelty is claimed. The deliberate choice is to make the trace class,
not the value or the linear log, the object's identity.

### Flags
- I recall the projection lemma as standard, but I state it without re-deriving it here.
- With countable `Σ`, normal forms still exist for finite words, because only finitely many letters occur.

---

## B2-2. Escrowed multi-value branching with budget-bounded conflict surfacing

### Intuition
A repository of branches over a key-value map. Every branch also holds a share of a global
conserved budget `B`. Concurrent writes merge as multi-value entries. Each surfaced conflict ties up
one budget unit until it is resolved. A merge that would surface more conflicts than the merging
branches can pay for must reconcile the excess deterministically. The conservation law is a global
invariant that no single branch can check locally, yet every local operation preserves it.

### Definition
Fixed: a finite key set `K`, a value set `Val`, a budget `B ∈ ℕ`, and a strict total order `<_K` on `K`.

**Versions.** A finite acyclic graph of versions. Each version `v` has a parent set `par(v)` (size 0, 1 or 2) and
content `(M_v, r_v, n_v)`:
- `M_v : K → P_fin(Val × V)` is the multi-value map; entries are `(x, d)`, where the *dot* `d` is the
  version that wrote `x`;
- `r_v ∈ ℕ` is free budget;
- `n_v ∈ ℕ` is the consumption recorded *by this version itself* (0 unless `v` is a consume step).

Derived: `ρ_v = |{k : |M_v(k)| ≥ 2}|` (reserved budget = number of conflicted keys), and the holding
`H_v = r_v + ρ_v`.

**Repository state.** `(V, par, content, Heads)`, where `Heads ⊆ V` is a set of pairwise distinct versions
(a head table; names are omitted for brevity). The genesis version `g0` has `M = ∅`-sets everywhere,
`r = B`, `n = 0`, and `Heads = {g0}`.

**Observations.**
- `read(h,k)`: `Absent` if `M_h(k) = ∅`; `Val x` if `M_h(k) = {(x,d)}`; `Conflict(X)` with
  `X = {x : (x,_) ∈ M_h(k)}` if `|M_h(k)| ≥ 2`.
- `free(h) = r_h` and `reserved(h) = ρ_h`.
- `U = Σ_{v ∈ anc*(Heads)} n_v` (total committed consumption; each version is counted once).

**Operations** (each, on success, creates fresh versions and atomically updates `Heads`; on failure nothing changes):
- `write(h, k, x)`, with `h ∈ Heads`: new `v` with `par = {h}`, `M_v = M_h[k ↦ {(x,v)}]`, `n_v = 0`, and
  `r_v = r_h + (1 if |M_h(k)| ≥ 2 else 0)`. Resolving a conflict releases its reservation into free budget.
  `Heads := Heads − {h} + {v}`.
- `delete(h, k)`: as `write`, but `M_v(k) = ∅`.
- `consume(h, q)`: fails if `q > r_h`; else new `v`, `M_v = M_h`, `r_v = r_h − q`, `n_v = q`.
- `fork(h, q)`: fails if `ρ_h > 0` (a conflicted branch cannot fork, so that each reservation lives on
  exactly one head) or if `q > r_h`. Else two new versions `v1, v2` with `par = {h}`, both with map `M_h`;
  `r_{v1} = r_h − q`, `r_{v2} = q`, `n = 0`. `Heads := Heads − {h} + {v1, v2}`.
- `merge(h, g, pref)`, with `h ≠ g ∈ Heads` and `pref ∈ {h, g}`:
  1. **Raw merge.** Let `C_h = anc*(h)` and `C_g = anc*(g)`. For each `k`:
     `M*(k) = {(x,d) ∈ M_h(k) : d ∉ C_g or (x,d) ∈ M_g(k)} ∪ {(x,d) ∈ M_g(k) : d ∉ C_h or (x,d) ∈ M_h(k)}`.
     (An entry survives unless the other side has seen its dot and dropped it.)
  2. Let `Avail = H_h + H_g` and `Cf = {k : |M*(k)| ≥ 2}`.
  3. **Budget-bounded surfacing.** If `|Cf| ≤ Avail`, then `M_v = M*`. Otherwise, take the `|Cf| − Avail` keys
     of `Cf` that are greatest under `<_K`. For each such key `k`, set `M_v(k) = M_pref(k)` restricted to entries in
     `M*(k)`. If that restriction is empty or still has ≥ 2 entries, keep the single entry of `M*(k)` with
     the largest dot under a fixed total order on version identifiers. All other keys take `M*`.
  4. New `v` with `par = {h, g}`, `n_v = 0`, `r_v = Avail − ρ_v`. `Heads := Heads − {h, g} + {v}`.
  - The merge never fails for budget reasons. Step 3 guarantees `ρ_v ≤ Avail`, so `r_v ≥ 0`.
    It fails only if `h = g` or a head is stale.

**Crash behaviour.** Each operation (a) durably writes its new version record(s), then (b) performs one
atomic compare-and-swap on the whole head table, conditional on the heads it read. A crash before (b)
leaves orphan version records that are not in `anc*(Heads)`. Recovery deletes them. Because `U` is
defined only over `anc*(Heads)`, an orphaned `consume` never counted. A concurrent operation whose CAS
loses fails and must be retried against the new heads.

### Invariants
- (C1, conservation) `Σ_{h ∈ Heads} H_h + U = B`.
- (C2) `r_v ≥ 0` for every version.
- (C3) Every dot in `M_v(k)` belongs to `anc*(v)`, and the dots in any `M_v(k)` are pairwise distinct.
- (C4) Heads are pairwise incomparable under ancestry. Proof sketch: fork creates two siblings; merge
  removes both parents; write and consume replace one head by its child. It remains to check that
  no other head is an ancestor of the new version. The new version's parents are heads, which were
  removed, and by induction no remaining head is an ancestor of a removed head. This last step is
  the one to check carefully; see Flags.

### Invariant preservation (sketch)
- write/delete: `H_v = r_v + ρ_v`. Writing to a conflicted key lowers `ρ` by 1 and raises `r` by 1.
  Writing to an unconflicted key changes neither, because `M_v(k)` has one entry. `H` is unchanged and so is `U`.
- consume: `H` drops by `q`, while `U` rises by `n_v = q` (`v` is a new ancestor of the heads). The sum is unchanged.
- fork: `ρ_h = 0`, so `H_{v1} + H_{v2} = r_h = H_h`. `U` is unchanged (`n = 0`).
- merge: `H_v = r_v + ρ_v = Avail = H_h + H_g`. `U` over `anc*(Heads)` is unchanged: the new ancestor set
  is the old union plus `v`, and `n_v = 0`, with each version counted once.
- orphan discard: does not touch `anc*(Heads)`.

### Merge properties
- With no truncation (`|Cf| ≤ Avail`), the raw merge `M*` is commutative and idempotent in the sense
  `merge(h,h')` with `h' ∈ anc*(h)` yields `M_h`. It is the standard causal multi-value merge.
- With truncation, the result depends on `pref`, and associativity of a three-way merge sequence fails in general.
  Counterexample shape: with `Avail = 1` at the first merge, the order in which branches are merged
  decides which conflicts surface. This is intended. Reconciliation is *budget-path-dependent*, and
  the budget is a real conserved quantity.

### Small model
`B = 2`, `K = {k1 < k2}`. From `g0`: `fork(g0, 0)` yields `a` (`r = 2`) and `b` (`r = 0`). In `a`: `write k1 := 1`,
`write k2 := 1`. In `b`: `write k1 := 2`, `write k2 := 2`. Now `merge(a', b', pref = a')`: `Cf = {k1, k2}`,
`Avail = 2 + 0 = 2`, so both conflicts surface, with `r_v = 0` and `ρ_v = 2`. Conservation gives `2 + 0 = 2`.
In a variant where `a` first does `consume(1)`, `Avail = 1` and `U = 1`. Then only `k1` surfaces, `k2`
resolves to `a`'s value 1, `r_v = 0`, `ρ_v = 1`, and `H + U = 1 + 1 = 2`. A later `write(v, k1, 7)` gives `r = 1`, `ρ = 0`.

### What a faithful implementation must prove
1. The head-table CAS is linearizable and covers *all* heads touched (fork and merge change several entries at once).
2. Ancestry tests `d ∈ anc*(h)` are exact. Version vectors or digests may summarise ancestry only if
   they decide ancestry exactly on the reachable graph.
3. Recovery deletes exactly the versions outside `anc*(Heads)`, and never deletes an ancestor.
4. Conservation (C1) holds across crash points. This follows from the single-CAS commit point,
   but the proof must cover the durability ordering of the version record before the CAS.
5. Determinism of truncation. It requires the same `<_K` and the same dot order on every replica, or merges
   computed at different sites diverge.

### Resemblance
Multi-value registers with causal contexts (as in Dynamo-style systems and CRDT literature); escrow
transactions and reservation-based numeric constraints; three-way merge in version control. The
conflict-reservation coupling and budget-bounded surfacing are my combination. No novelty claim.

### Flags
- (C4) relies on every operation consuming the heads it extends. With only the listed operations I believe it holds,
  but I have not mechanised it.
- `delete` on a conflicted key releases the reservation. This is consistent with the `write` rule, since
  `M_v(k) = ∅` is unconflicted, but the formula above must add the release too. Read `delete` as using the same `r_v` rule as `write`.

---

## B2-3. Polynomial-sealed block store (integrity is probabilistic and non-localizing by design)

### Intuition
Bulk data lives in untrusted storage. A tiny trusted cell holds a secret evaluation point and a
fixed-size seal. Updates cost O(1) field operations on the seal. Verification is O(n) and detects any
tampering that is chosen independently of the secret, with error at most `n/p`. It deliberately does
*not* say which block was tampered with. After a failed check the store is permanently *tainted*: no repair is possible from the seal alone.

### Definition
Fixed: a prime `p`. Blocks are elements of `F_p`; larger payloads are split, see the obligations.

**State.**
- Untrusted: an array `b = (b_1, …, b_n) ∈ F_p^n`.
- Trusted (small, durable, secret): `T = (r, n, σ, pend, status)` with `r ∈ F_p` chosen uniformly at
  initialisation; `σ ∈ F_p`; `pend ∈ {none} ∪ {(i, old, new, σ_old)}`; `status ∈ {Ok, Tainted}`.

**Seal function.** `Seal_r(b) = Σ_{i=1..n} b_i · r^i`. Length is protected separately by `n ∈ T`.

**Operations** (all fail with `Tainted` if `status = Tainted`):
- `init`: draw `r`, `n := 0`, `σ := 0`, `status := Ok`.
- `append(x)`: set `pend := (n+1, 0, x, σ)`, write `b_{n+1} := x` to untrusted storage, then in one trusted write set
  `n := n+1`, `σ := σ + x·r^{n+1}`, `pend := none`.
- `update(i, x)` (fails `Range` if `i ∉ [1,n]`): read `y := b_i` (unverified); set `pend := (i, y, x, σ)`; write `b_i := x`;
  then atomically set `σ := σ + (x − y)·r^i`, `pend := none`.
  Note: if `y` was already tampered with, the new `σ` *absorbs* the tampering at position `i`. This is
  accepted. The guarantee covers only tampering that occurs *after* the last seal update touching that position;
  see Guarantee.
- `read(i)`: returns `b_i` *unverified*. There is no per-read integrity.
- `verify()`: computes `Seal_r(b)` over the first `n` untrusted blocks, also checking that the untrusted array has
  length exactly `n`. If it equals `σ`, returns `Ok`; else sets `status := Tainted` durably and returns `Tampered`.

**Crash behaviour.** On recovery, if `pend = (i, old, new, σ_old)`, then:
- if position `i` holds `new`, the untrusted write completed. Finish the trusted step:
  `σ := σ_old + (new − old)·r^i`; for an append, also `n := i`.
- if it holds `old` (or `i > n` for an append with absent data), roll back: discard `pend` (`σ = σ_old` already),
  and for an append truncate to length `n`.
- otherwise set `status := Tainted`.

Recovery is per-position and O(1). It does not verify the rest of the store.

### Guarantee (the precise partial statement)
Let `b` be the array the trusted state describes, meaning the unique array consistent with the history of
`append`/`update` applied to the values *written*. Let `b' ≠ b` be the array present at `verify`, with the same
length, where `b'` is chosen by an adversary whose choice is independent of `r`. Then
`Pr_r[Seal_r(b') = σ] = Pr_r[Σ (b'_i − b_i) r^i = 0] ≤ n/p`. The difference is a non-zero polynomial of
degree ≤ n with zero constant term, so it has at most `n` roots. A length mismatch is detected with certainty.

Explicitly *not* guaranteed:
- detection for adversaries that learn `r` or `σ` (e.g. via side channels);
- detection of tampering at position `i` that occurred before a later `update(i, ·)` read the tampered value;
- *localisation* of the tampered block;
- multi-shot security. An adversary that may tamper, observe a passing `verify`, and tamper again
  gains information about `r` from each pass. Taint-on-fail prevents learning from failures. For `q`
  independent tamper/verify rounds I believe the union bound `q·n/p` applies to the probability that *some*
  round goes undetected, but I flag that adaptivity across passing rounds needs care.

### Invariants
- (P1) If `status = Ok` and `pend = none`, then `σ = Seal_r(b)` for the trusted-view array `b`.
- (P2) `n` equals the trusted-view length.
- (P3) `Tainted` is absorbing.

Preservation: `append` adds `x·r^{n+1}` with `b_{n+1} = x`. `update` adds `(x − y)·r^i`, which changes the
trusted view at `i` from `y` to `x` (the view is defined via the values read and written). Recovery's
three cases restore (P1) or taint.

### Small model
`p = 7`, `r = 3`, `b = (1, 2)`: `σ = 1·3 + 2·9 = 21 ≡ 0`. Tamper to `(1, 5)`: the difference is
`3·r^2 = 27 ≡ 6 ≠ 0`, so it is detected. An undetected double tamper `(δ1, δ2)` needs `r(δ1 + δ2 r) = 0`.
For fixed non-zero `(δ1, δ2)` that is at most 2 roots `r` out of 7, so the probability is ≤ 2/7 = n/p.

### What a faithful implementation must prove
1. `r` is uniform, secret, and never leaves the trusted cell (including through timing).
2. Field arithmetic is exact (reduction mod `p`) and `r^i` is computed correctly for large `i`.
3. The block encoding into `F_p` is injective. If blocks are hashed into `F_p` instead, the bound becomes
   `n/p + Pr[hash collision]`, and the result rests on a computational assumption.
4. The trusted write in `append`/`update` is atomic, and `pend` is durable before the untrusted write.
5. The independence premise (tampering chosen independently of `r`) is a *modelling assumption*. The
   implementation can only document which threat model satisfies it.

### Resemblance
Polynomial-evaluation MACs (Carter–Wegman style universal hashing; constructions such as GHASH and
Poly1305 are in this family), the Schwartz–Zippel / root-counting bound, and offline memory checking.
No novelty claim. The deliberate design choices are non-localisation and taint absorption.

### Flags
- The absorption behaviour of `update` weakens the guarantee. A variant verifies before every update,
  at O(n) per update, and removes it. I chose the weaker semantics on purpose and have stated it.
- The multi-round bound is not proved here.

---

## B2-4. LCA-closed retention (reclamation is constrained by merge-base availability)

### Intuition
Old versions may be reclaimed, but the set of retained versions must stay closed under lowest common
ancestors. Then any two retained versions always have their merge-base(s) available for a three-way
merge. Whether one version can be reclaimed depends on *all* other retained versions: a global invariant.
The result below characterises exactly what can be reclaimed.

### Definition
**State.** `(V, par, root, Heap, R, Hd, P)`:
- `(V, par)` is a finite acyclic version graph. `≤` is the ancestry order (reflexive-transitive closure of
  `par`).
- `Heap` is a finite set of immutable nodes with child pointers; `root : V ⇀ Heap` gives each retained
  version its content root, enabling structural sharing between versions.
- `R ⊆ V` is the retained versions (content materialised).
- `Hd ⊆ V` is the heads; `P ⊆ V` is the pins, a multiset of reader pins whose support is used here.
- `LCA(a,b) = max(anc*(a) ∩ anc*(b))`. It may have several elements, and it is empty if the versions
  share no ancestor.

**Invariants.**
- (L1) `Hd ∪ P ⊆ R`.
- (L2, LCA-closure) for all `a, b ∈ R`: `LCA(a,b) ⊆ R`.
- (L3, heap) every node reachable from `root(v)` for `v ∈ R` is allocated. `root(v)` is defined exactly for `v ∈ R`.

**Operations.**
- `commit(ps, content)`: fails `Reclaimed` unless `ps ⊆ R`. Otherwise it allocates new nodes (possibly sharing existing
  nodes reachable from roots in `R`), creates a fresh `v` with `par(v) = ps`, and sets `R := R + {v}`, `Hd := Hd − ps + {v}`.
- `branch(v)`: fails unless `v ∈ R`; `Hd := Hd + {v}`.
- `drop_head(v)`: `Hd := Hd − {v}`. Content stays retained until reclaimed.
- `pin(v)`: fails `Reclaimed` unless `v ∈ R`; adds a pin. `unpin` removes one pin.
- `reclaim(v)`: fails `Required` unless `v ∈ R − (Hd ∪ P)` and `v ∉ LCA(a,b)` for all `a, b ∈ R − {v}`.
  Effect: `R := R − {v}`, `root(v)` undefined, then a sweep frees nodes unreachable from `{root(u) : u ∈ R}`.
- `merge_base(a,b)`: for `a, b ∈ R`, returns the contents of `LCA(a,b)`. It never fails with `Reclaimed`, by (L2).

**Crash behaviour.** One log record per `commit`: new nodes are written first, then the version record that
adds `v` to `R` (atomic). A crash before the version record leaves unreachable nodes, which the sweep
frees. `reclaim` writes an intent record `(v)`, then the `R`-update record, then sweeps. Recovery
reapplies a logged `R`-update and reruns the sweep from scratch. The sweep is idempotent: it is a function
of durable `R` and `root`. `pin` is durable before it returns; volatile pins could instead be dropped at crash.

### Invariant preservation
- **commit.** For `x ∈ R`: `anc*(v) = {v} ∪ ⋃_{p ∈ ps} anc*(p)`, and `v ∉ anc*(x)` because `v` is fresh. So
  `anc*(v) ∩ anc*(x) = ⋃_p (anc*(p) ∩ anc*(x))`. Any maximal element `m` of a union lies in some `A_p` and is maximal there, so
  `LCA(v,x) ⊆ ⋃_p LCA(p,x) ⊆ R` by (L2). Also `LCA(v,v) = {v}`. (L1): the new head `v ∈ R`. (L3): new
  nodes are allocated, and shared nodes were reachable from retained roots.
- **reclaim.** For `a, b ∈ R − {v}`: `LCA(a,b) ⊆ R` by (L2), and `v ∉ LCA(a,b)` by the precondition, so
  `LCA(a,b) ⊆ R − {v}`. (L1) holds by the precondition. (L3) holds by the sweep, which frees only unreachable nodes.
- pin, branch: these require `v ∈ R`. drop_head and unpin only shrink `Hd ∪ P`.

### Characterisation theorem (reclaimable-to-minimum)
Let `cl(X)` be the least LCA-closed superset of `X`. It is well defined: the version graph is finite and the
operator is monotone; iterate `X_{i+1} = X_i ∪ ⋃_{a,b ∈ X_i} LCA(a,b)` to a fixpoint.

Claim. If `R` satisfies (L1)–(L2), then:
1. `cl(Hd ∪ P) ⊆ R`.
2. No `v ∈ cl(Hd ∪ P)` is reclaimable.
3. If `R ≠ cl(Hd ∪ P)`, every maximal element of `R − cl(Hd ∪ P)` is reclaimable.

Hence repeated reclamation from any state reaches exactly `cl(Hd ∪ P)`, and nothing smaller.

Proof sketch.
1. `R` is closed and contains `Hd ∪ P`, while `cl` is the least such set.
2. If `v ∈ Hd ∪ P`, the precondition fails. Otherwise `v` first enters `cl` at some stage `i+1` as an element of
   `LCA(a,b)` with `a, b ∈ X_i`, `v ∉ X_i`. So `a, b ≠ v` and `a, b ∈ R`, and the precondition fails.
3. Let `v` be maximal in `R − cl(Hd ∪ P)`. Then `v ∉ Hd ∪ P`. Suppose `v ∈ LCA(a,b)` with `a, b ∈ R − {v}`. Then
   `v < a` and `v < b` strictly. If both `a` and `b` were in `cl`, then `v ∈ LCA(a,b) ⊆ cl`, a contradiction. So
   one of them, say `a`, lies in `R − cl` and `a > v`, contradicting maximality. ∎

**Corollary (skeleton contraction).** For `a, b ∈ R`, `LCA(a,b)` computed in the full graph equals `LCA` computed
in the induced subposet `(R, ≤|R)`. Every common ancestor lies below some maximal common ancestor,
and the maximal ones lie in `R`. Since `commit` only takes parents in `R`, the non-retained part of the
version graph can be discarded entirely, replaced by the induced order on `R`, without changing any
future answer. (This should be checked: new versions' ancestor sets in the contracted order are
`{v} ∪ ↓ps ∩ R`, and the commit argument above goes through verbatim in the subposet.)

### Small model
Root `o`; versions `a` and `b`, each with parent `o`; `Hd = {a, b}`. Then `cl(Hd) = {o, a, b}`: `o` cannot be reclaimed
while both heads live. Then `commit({a,b})` produces `m`, with `Hd = {m}`. `R = {o, a, b, m}`, and the maximal elements
of `R − cl({m}) = {o, a, b}` are `a` and `b`. `reclaim(a)` is OK: `LCA(b,m) = {b}`, `LCA(o,·) = {o}`. Then `b`, then `o`,
leaving `R = {m}`. With instead `P = {a}` and `Hd = {b}`, `o` is required, although no one pins it.

### What a faithful implementation must prove
1. Exact multi-element LCA computation, including criss-cross histories with ≥ 2 LCAs.
2. Linearizability of `pin(v)` against a concurrent `reclaim(v)`. One must win, and a pin must never
   reference a reclaimed version.
3. Sweep soundness (never frees a reachable node) and completeness (eventually frees every unreachable node).
4. Crash-idempotence of reclaim and sweep, and atomicity of the commit record relative to node writes.
5. If skeleton contraction is used, the corollary must be proved, not assumed.

### Resemblance
Tracing garbage collection with roots; epoch- and pin-based reclamation; version-control garbage collection
and merge-base computation; closure operators on posets. The LCA-closure retention policy and its
characterisation are my construction as far as I know. No novelty claim.

### Flags
- The corollary is sketched, not verified in full detail.
- Pins as a multiset versus a set changes nothing above. Only the support matters.

---

## B2-5. Glued authority regions (joint custody over overlapping sections)

### Intuition
The global state is assembled from *sections*, each owned by one principal and covering a region of
keys. Overlapping regions must agree on their overlap, as in gluing. Writing a key requires the consent of
*every* owner whose region contains it, so overlaps are joint custody. Stores compose by gluing along an
identification of keys. The composite inherits the authority requirements of both sides.

### Definition
**State.** `Σ = (K, Reg, U, own, s, φ)`:
- a finite key set `K` and a finite region index set `Reg`;
- `U : Reg → P(K)`, `own : Reg → Principals`;
- sections `s_i : U(i) → Val`;
- local validity predicates `φ_i` on sections of `U(i)`.

**Invariants.**
- (G1, gluing) `∀ i, j: s_i|_{U(i) ∩ U(j)} = s_j|_{U(i) ∩ U(j)}`.
- (G2) `∀ i: φ_i(s_i)`.

**Observation.** `read(k)` returns `s_i(k)` for any `i` with `k ∈ U(i)`. It is well defined by (G1).
It fails with `Uncovered` if no region contains `k`. `glob(Σ)` is the glued partial function `K ⇀ Val`.

**Operations.**
- `txn(D, S)`, with `D : K ⇀ Val` finite and `S` a set of consenting principals.
  Let `touched(D) = {i : U(i) ∩ dom D ≠ ∅}`. The transaction fails:
  - `Uncovered` if some `k ∈ dom D` lies in no region;
  - `Unauthorised` if `own(touched(D)) ⊄ S`;
  - `Invalid` if some `i ∈ touched(D)` has `¬φ_i(s_i[D|_{U(i)}])`.
  Otherwise, for each `i ∈ touched(D)` simultaneously, `s_i := s_i[D|_{U(i)}]`.
- `split(i, U', U'', S)`, with `U' ∪ U'' = U(i)`: requires `own(i) ∈ S` and that `φ_i` factors, that is, the owner
  supplies `φ'` and `φ''` with `φ'(s|U') ∧ φ''(s|U'') ⇒ φ_i(s)`, both holding now. It replaces `i` by two regions
  with the same owner and the restricted sections.
- `rehome(i, a, S)`: requires `{own(i), a} ⊆ S`; sets `own(i) := a`.
- `compose(Σ1, Σ2, ι)`, with `ι : K1 ⇀ K2` an injective partial identification. It fails `Incoherent` unless
  `glob(Σ1)(k) = glob(Σ2)(ι k)` for every `k ∈ dom ι` covered on both sides. Result: key set `K = (K1 ⊔ K2)/(k ~ ι k)`
  (pushout of sets), regions `Reg1 ⊔ Reg2` with their images, and the same owners, sections and predicates.

**Crash behaviour.** Each region has its own durable log, and `txn` uses a coordinator log:
1. coordinator writes `begin(T, touched)`;
2. each touched region durably logs `prepared(T, new section)` after checking `φ_i`. Any check failure
   leads to abort;
3. coordinator writes `commit(T)` or `abort(T)`, which is the commit point;
4. regions apply the change and log `done(T)`.

Recovery uses presumed abort: a `T` without a `commit(T)` record is aborted, and its prepared records are discarded.
A `T` with `commit(T)` is redone in every touched region (idempotent: install the logged new section).
Readers see only committed sections, through a read barrier that blocks on regions in a prepared state.
This 2PC protocol blocks if the coordinator crashes after a prepare; that is a known limitation, accepted here.

### Invariant preservation
- `txn`. For an overlap `U(i) ∩ U(j)` and a key `k` in it: if `k ∈ dom D`, then both `i` and `j` are touched and both get
  `D(k)`. Otherwise neither changes at `k`. So (G1) holds, and (G2) is checked explicitly. Atomicity across regions
  comes from the commit point.
- `split`. The restrictions of a section agree on `U' ∩ U''`. (G2) holds by the supplied factorisation.
- `compose`. Old overlaps within each side are unchanged. New overlaps arise only at identified keys, where the
  values agree by the precondition. Regions of `Σ1` and `Σ2` overlap only at identified keys.

**Authority property (A).** In every reachable state, a change of `glob(k)` was authorised by all owners
whose regions contained `k` *at the time of the change*. Ownership can move only with the consent of both
old and new owners.

### Small model
`K = {x, y, z}`; region 1 is `{x, y}` owned by Alice; region 2 is `{y, z}` owned by Bob. All values are integers,
`φ_1` is `x + y ≤ 10`, and `φ_2` is `true`. Writing `x` needs Alice only, writing `y` needs Alice and Bob, writing `z` needs Bob.
`txn({y ↦ 9}, {Alice, Bob})` from `x = 2` fails `Invalid` (2 + 9 > 10), even though Bob's region would accept it.
Compose this with a second store `{w}` owned by Carol, identifying `w ~ z` while both equal 0. Afterwards,
writing `z` needs Bob and Carol.

### What a faithful implementation must prove
1. The 2PC commit point and presumed-abort recovery give all-or-nothing installation across regions,
   including the coordinator-crash cases.
2. The read barrier hides prepared but undecided sections (otherwise (G1) is observably violated mid-transaction).
3. Consent `S` is authenticated, for example with signatures bound to `(T, D)`. Replay of consent for a different
   `D` must be impossible.
4. Associativity of `compose` up to isomorphism of the key pushouts, if multi-way composition is to be order-independent.
   I believe pushouts of sets along injective partial maps compose associatively up to isomorphism when the
   identifications are compatible, but see the flag.

### Resemblance
Sheaf and presheaf gluing; multi-signature or joint-custody authorisation; two-phase commit with presumed
abort; capability ownership transfer. No novelty claim.

### Flags
- `compose` along *partial* identifications, where two keys of `K1` map toward chains through `K2`, could
  identify more keys than intended in a three-way composition. The pushout must be taken as an equivalence
  closure. I have not checked that the coherence precondition is sufficient in that case. It may need to be
  checked on the closure.
- Liveness is not guaranteed. A single owner can veto every write to shared keys, by design.

---

## B2-6. Nested lineage cells LIC^(n) (recursive family built from B2-1)

### Intuition
Apply B2-1 to itself. A level-(n+1) cell is a family of level-n sub-cells. Its letters are whole level-n
*traces* applied atomically to one sub-cell. Its identity is a trace class over those letters. As a result,
*transaction boundaries become part of identity* at higher levels, while flattening to level 0 forgets them.

### Definition (by induction)
**Level 0.** Any B2-1 system `L0 = (S_0, s0_0, Σ_0, I_0, ⟦·⟧_0)` satisfying (CH).

**Level n+1.** Given a level-n system `L_n = (S_n, s0_n, Σ_n, I_n, ⟦·⟧_n)` satisfying (CH), and a finite index set `J`:
- `S_{n+1} = S_n^J` and `s0_{n+1} = (s0_n)_{j ∈ J}`;
- `Σ_{n+1} = {(j, t) : j ∈ J, t ∈ M_n − {1}}`, where `M_n = Σ_n*/≡_n` and `1` is the empty trace;
- `⟦(j,t)⟧_{n+1}(σ) = σ[j ↦ ⟦t⟧_n(σ_j)]`, defined iff `⟦t⟧_n(σ_j)` is defined. This is well defined on traces by the B2-1 lemma
  at level `n`, and it is all-or-nothing;
- `(j,t) I_{n+1} (j',t')` iff `j ≠ j'`, or `j = j'` and `∀ a ∈ alph(t), b ∈ alph(t'): (a,b) ∈ I_n`.
  Here `alph(t)` is the set of letters occurring; it is invariant under `≡_n`.

Operations, observations and crash behaviour are those of B2-1 instantiated at level `n+1`. The commit marker
is written per level-(n+1) transaction, which is a word of level-(n+1) letters. Each letter is itself an atomic
level-n trace application, so a crash never exposes part of a letter.

### Lemma (the family is well formed)
`L_{n+1}` satisfies the B2-1 hypotheses.
- `I_{n+1}` is symmetric (by its definition) and irreflexive: `t ≠ 1` has some letter `a`, and `(a,a) ∉ I_n`.
- (CH) at level `n+1`:
  - If `j ≠ j'`, the two transitions act on different coordinates of a product, so they commute,
    and definedness is coordinate-wise.
  - If `j = j'` with pairwise independent alphabets, then `t t' ≡_n t' t`. Any representative words can be
    reordered letter by letter using `I_n` swaps. By the B2-1 lemma at level `n`, `⟦t⟧∘⟦t'⟧ = ⟦t'⟧∘⟦t⟧` as partial
    functions, including definedness.

By induction every level satisfies (CH), so `value` and `id` are well defined at every level. ∎

### Flattening and the identity refinement
Let `Flat_{n+1}` be the B2-1 system with alphabet `J × Σ_n`, independence `(j,a) I (j',b)` iff `j ≠ j'` or `(a,b) ∈ I_n`,
and product state. Define `φ : Σ_{n+1}* → (J × Σ_n)*` by `φ(j,t) = tag_j(w)` for any representative `w` of `t`.
- `φ` is well defined on traces. Representatives of `t` differ by `I_n` swaps, which become `I_flat` swaps.
  And `φ` maps `I_{n+1}`-independent pairs to words whose letters are pairwise `I_flat`-independent, so it
  induces a monoid morphism `φ̂ : M_{n+1} → M_flat`.
- **Value compatibility.** `value_{n+1}(c) = value_flat(φ̂(c))` (by the definition of the transitions).
- **Strict refinement.** `φ̂` is not injective in general: `(j, ab)` and `(j,a)(j,b)` have the same flattening
  but different level-(n+1) identities, since they are different letters and words of different length. Identity at
  level `n+1` therefore records *how history was batched into atomic steps*.
- **Atomicity difference.** `(j, a b)` may be applicable where `(j,a)` alone would succeed and `(j,b)` would then
  fail, or vice versa. Batching changes which histories exist, not only how they are named.

### Deciding identity
Equality of letters `(j,t) = (j',t')` reduces to `j = j'` and equality in `M_n`, which is decidable by induction
(base: B2-1 normal forms). Then level-(n+1) equality is decided with normal forms over the finite set of
letters that occur, applying the projection lemma to that finite sub-alphabet.

### Small model
`L0` is the counter model of B2-1, with `J = {1, 2}`.
- `(1, x+ y+) (2, x+)` ≡ `(2, x+) (1, x+ y+)`: different sub-cells.
- `(1, x+) (1, y+)` ≡ `(1, y+) (1, x+)`: the alphabets `{x+}` and `{y+}` are independent.
- `(1, x+ y+)` ≢ `(1, x+)(1, y+)`, yet both flatten to `(1,x+)(1,y+)` and have value `((1,1),(0,0))`.
- `(1, x+ x-)` is a single letter whose net effect is the identity on value, but it is recorded in identity.
  `(1, x-)` from 0 fails, while `(1, x+ x-)` succeeds atomically.

### What a faithful implementation must prove
1. Everything required by B2-1, at every level used.
2. The nested commit discipline. An inner trace applied as one outer letter must be atomic under crash, with no
   inner commit marker treated as an outer commit point.
3. The fingerprint at level `n+1` is computed from normal forms of normal forms (a hash-of-normal-form
   recursion), and it distinguishes batching.
4. If the implementation stores only the flattened log, it cannot recover level-(n+1) identity (by non-injectivity).
   The boundaries must be stored.

### Resemblance
Nested and multi-level transactions (closed and open nesting), and trace monoids over alphabets of traces.
The latter appears related to known work on hierarchical traces, but I cite nothing specific. Here,
batching is treated as an identity-bearing structure. No novelty claim.

### Flags
- The alphabet `Σ_{n+1}` is infinite (countable). B2-1 allows that, and all words are finite.
- I have not investigated whether `I_{n+1}` should also let letters that *partially* overlap commute
  when they act on independent parts of the state. I deliberately chose the conservative definition
  (all letter pairs independent).

---

## Consistency summary (author's own assessment)

| Invention | Small model given | Main invariant proved (sketch) | Least certain point |
|---|---|---|---|
| B2-1 | yes | value factors through identity | projection lemma stated from memory |
| B2-2 | yes | conservation `ΣH + U = B` | head incomparability (C4) not mechanised; `delete` release rule must mirror `write` |
| B2-3 | yes | seal correctness; root-count bound | multi-round adaptive bound |
| B2-4 | yes | LCA-closure preservation; exact reclaimable minimum | skeleton-contraction corollary |
| B2-5 | yes | gluing preserved; authority property | compose along chained partial identifications |
| B2-6 | yes | every level satisfies (CH); flattening is a refining morphism | none major; the conservative independence choice |
