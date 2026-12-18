# Sealed blind invention set v3

- Date: 2026-12-14
- Author: independent blind agent
- Provenance: written without reading, listing or searching the research repository (or any other existing file under the parent `github` directory), and without web search. The candidate foundation is unknown to the author.

## Conventions

- **⊥** denotes "undefined / no value". A partial function `f : A ⇀ B` returns ⊥ outside its domain. Observations never return ⊥ silently. When an observation is undefined it returns a named failure.
- **Atomic failure.** Every operation either succeeds and produces the stated post-state, or fails with a *named* failure (written `Fail:Name`). A failed operation leaves the abstract state unchanged unless its spec explicitly says otherwise. When more than one failure applies, the spec gives the precedence order. If none is given, the first listed failure that applies wins.
- **Observational equivalence.** Two states `S`, `S'` of the same structure are observationally equivalent (`S ≈ S'`) iff every finite sequence of operations and observations applied to both yields identical results, failures included. The *denotation* of a structure is its carrier modulo `≈`. When a spec gives a canonical abstract state, distinct canonical states are claimed to be non-equivalent.
- **Crash model** (used where stated). Durable media are made of records, each written atomically. Writes issued by one operation persist in program order (as if fenced). A crash may happen between any two record writes. Recovery runs before any further operation. "Roll-forward" means recovery yields the post-state, and "roll-back" means it yields the pre-state.
- Integers: `⌊·⌋` is floor (toward −∞). `[a,b]` is an integer interval. `[n] = {0,…,n−1}` unless stated.
- "(unverified)" marks a claim the author has not checked in full.

## Coverage table

| Requirement | Inventions satisfying it |
|---|---|
| ≥ 2 parameterised families | I1 GFL(b,A,E,Cap); I3 PMB(N,w,m); I4 EKS(G,q); I5 TCS(d,ε,M); I8 TRC(h,δ,GFL-params) |
| ≥ 2 with identity not a stable atomic key | I4 (anonymous colour classes, canonical labels drift); I5 (cells = tolerance components; merge/split); I7 (identity = homotopy class; refines/coarsens with punctures) |
| ≥ 3 with observations other than "read stored value" | I1 (sum_bounds, assert); I2 (cycle_type, sign, order, check); I3 (output, memory, predict); I6 (quantile, admissible_insert, deadlock); I7 (homotopic, relative_winding); I5 (diameter, identity deltas) |
| ≥ 2 with a global invariant coupling many elements | I2 (bijection + mutual inverse); I4 (proper + equitable colouring); I5 (ε-separation of cells); I6 (all quantile contracts hold) |
| ≥ 3 with persistence / crash / failure semantics | I1 (retention, roll-forward forgetting); I2 (log-free torn-swap recovery, corruption repair); I3 (idempotent journal replay); I8 (tier-crossing crash consistency, durability modes) |
| ≥ 1 composition with non-product semantics | I8 (hot exact ring ▷ cold forgetting ledger) |

---

## I1. Graceful-Forgetting Ledger — GFL(b, A, E, Cap)

**Parameters.**
- `b ≥ 2`: integer base.
- `A = (a_1 < a_2 < … < a_K)`: positive integer ages, `K ≥ 1`, `a_1 ≥ 1`.
- `E ∈ ℕ ∪ {∞}`: expunge age, with `E > a_K`.
- `Cap ∈ ℕ ∪ {∞}`: live-entry capacity.

**Auxiliary definitions.**
- `level(age) = max{ j : a_j ≤ age }`, and 0 if no `a_j ≤ age`.
- `block_j(v) = [b^j·⌊v/b^j⌋ , b^j·⌊v/b^j⌋ + b^j − 1]` for `v ∈ ℤ`. Level 0 is exact: `block_0(v) = [v,v]`.

**Carrier / states.** `S = (c, nx, L)` where:
- `c ∈ ℕ` is the clock;
- `nx ∈ ℕ` is the next id;
- `L : ℕ ⇀ (t ∈ ℕ, ℓ ∈ {0..K}, I = [lo,hi])` maps live ids to entries.

**Denotation.** Each live id `n` denotes "a value `v` was recorded at tick `t_n`, of which only `v ∈ I_n` is still known". The original `v` is *not* part of the state. Forgetting is real.

**Identity.** Ids are stable atomic keys, assigned 0, 1, 2, … and never reused. An id passes through three phases: *live*, then *expunged* (`n < nx`, `n ∉ dom L`), and before that it is *unknown* (`n ≥ nx`).

**Invariants.**
- G1: for each live `n`, `t_n ≤ c` and `ℓ_n = level(c − t_n)`.
- G2: `I_n` is an aligned `b^{ℓ_n}`-block, i.e. `lo_n ≡ 0 (mod b^{ℓ_n})` and `hi_n = lo_n + b^{ℓ_n} − 1`.
- G3: no live `n` has `c − t_n ≥ E`.
- G4: `|dom L| ≤ Cap`.
- G5: `t` is non-decreasing in id.

**Operations.**
- `append(v : ℤ) → id`. On success: `L[nx] := (c, 0, [v,v])`, return `nx`, then `nx := nx+1`. Failure: `Fail:Full` if `|dom L| = Cap`.
- `tick(k : ℕ)`. Failure: `Fail:ZeroTick` if `k = 0`. On success: `c := c+k`. Every live entry with `c − t ≥ E` is removed. Every other entry is coarsened to `level(c−t)` via `coarsen_j([lo,hi]) = block_j(lo)`.
- `expire_now(n)`: voluntary early expunge. Failures: `Fail:Unknown` if `n ≥ nx`, then `Fail:Expunged` if `n` is not live.

**Observations.**
- `observe(n) → (I_n, ℓ_n)`. Failures: `Fail:Unknown` if `n ≥ nx`, `Fail:Expunged` if `n < nx` and `n` is not live.
- `precision(n) = b^{ℓ_n}`. Same failures as `observe`.
- `assert(n, v) → Consistent | Inconsistent`, according to whether `v ∈ I_n`. Same failures as `observe`.
- `sum_bounds(t1, t2) → [Σ lo_n, Σ hi_n]` over live `n` with `t1 ≤ t_n ≤ t2`. Returns `[0,0]` if there are none.
- `live_count()`.

**Cost expectations.**
- `append` O(1).
- `tick` O(live) when done eagerly. An implementation may be lazy (a bucket per level boundary gives amortised O(entries crossing a boundary)), but observations must match the eager semantics.
- `sum_bounds` O(log n + k), or O(log n) with per-level prefix sums (unverified).

**Failure / crash semantics.**
- `append` is one record. After a crash the entry is either wholly present or absent. It is absent only if it was not acknowledged.
- `tick` is **roll-forward only**. It first durably writes the new clock `c'` (the forgetting horizon), then rewrites entries.
- Recovery reads `c'` and re-applies expunge and coarsening to every entry from its *current* stored interval.
- Rolling back to the pre-tick state is forbidden, because it would preserve information the spec requires to be forgotten.
- Persistence requirement: the durable image after any completed operation (or completed recovery) is a function of the abstract state `S` alone. There is no residual finer data.

**Proof obligations.**
1. Nesting: for `i, j ≥ 0`, `block_{j+i}(lo(block_j(v))) = block_{j+i}(v)`. Hence coarsening from the stored interval is exact, and `tick(k1); tick(k2) ≈ tick(k1+k2)`.
2. Soundness: the original appended value `v` of a live entry `n` lies in `I_n` at all times.
3. Monotone forgetting: if `c ≤ c'`, then `I_n` at clock `c` is contained in `I_n` at clock `c'`.
4. Recovery idempotence: running recovery twice equals running it once, and it equals the completed tick, for any crash point during `tick`.
5. `sum_bounds(t1,t2)` contains the true sum of the original values. Its width is `Σ (b^{ℓ_n} − 1)`.
6. No residue: two operation histories that reach the same abstract `S` produce identical durable images (requirement on the representation).
7. Expunged ids are a prefix of the id order, i.e. `{n < nx : n not live}` is downward closed, provided `expire_now` is never used (follows from G5).

**Example run.** `b=10, A=(5,20), E=50, Cap=∞`, starting from `c=0`.

| Step | Result | State after |
|---|---|---|
| `append(1234)` | id 0 | `L[0] = (0, 0, [1234,1234])` |
| `tick(3)` | ok | `c=3`; id 0 has age 3, level 0 |
| `append(−7)` | id 1 | `L[1] = (3, 0, [−7,−7])` |
| `tick(2)` | ok | `c=5`. id 0 has age 5, level 1, `[1230,1239]`. id 1 has age 2, level 0 |
| `tick(18)` | ok | `c=23`. id 0 has age 23, level 2, `[1200,1299]`. id 1 has age 20, level 2, `block_2(−7) = [−100,−1]` (path via level 1: `[−10,−1]`, then `[−100,−1]`, which agrees) |

Observations at `c=23`:
- `observe(0) = ([1200,1299], 2)`
- `assert(0,1250) = Consistent`
- `assert(0,1300) = Inconsistent`
- `sum_bounds(0,23) = [1100, 1298]`. The true sum is 1227 and lies inside. The width is 198 = 99 + 99.

Further steps:
- `tick(27)`: `c=50`. id 0 has age 50 ≥ E and is expunged. id 1 has age 47 and stays at level 2.
- `observe(0) = Fail:Expunged`, `observe(5) = Fail:Unknown`, `sum_bounds(0,50) = [−100,−1]`.
- Crash during a subsequent `tick(1)` after the clock record `c'=51` is written: recovery gives `c=51` and id 1 at `[−100,−1]`. This is the roll-forward state.

---

## I2. Twin-Inverse Permutation Store — TIPS(n)

**Parameters.** `n ≥ 1`.

**Carrier / states.** The concrete state is two arrays `π, σ : [n] → ℤ` (durable words). The abstract state is a permutation `π ∈ S_n`.

**Denotation.** The concrete state denotes `π`. In a quiescent state `σ` is redundant, since `σ = π⁻¹`. It exists for log-free crash recovery and corruption repair.

**Identity.** Positions `i ∈ [n]` and values `x ∈ [n]` are stable atomic keys. There are two dual address spaces.

**Invariants (quiescent).**
- P1: `π` is a bijection `[n] → [n]`.
- P2: `σ ∘ π = id`.

These couple all `n` cells globally: a single value can change only if at least one other value changes too.

**Operations.**
- `swap(i, j)`: right-multiply by a transposition. Failure: `Fail:OutOfRange`. If `i = j` it is a no-op success.
  - Otherwise let `a = π[i]`, `b = π[j]`.
  - Writes, in this order: W1 `π[i] := b`; W2 `π[j] := a`; W3 `σ[a] := j`; W4 `σ[b] := i`.
- `transpose_values(x, y) = swap(σ[x], σ[y])`: left-multiplication. Failure: `Fail:OutOfRange`.
- `sort()`: for `x = 0..n−1`, if `π[x] ≠ x` then `swap(x, σ[x])`. Returns the number of swaps.
  - It is **crash-progressive, not atomic**: a crash leaves the state at some prefix of its swap sequence.
- `scrub()`: runs the repair rule R (below). Failure: `Fail:Unrecoverable`, in which case the state is left as found and the store enters read-only mode `Damaged`.

**Observations.**
- `at(i) = π[i]` and `where(x) = σ[x]`. Failure: `Fail:OutOfRange`.
- `cycle_type()`: the partition of `n` given by cycle lengths, listed in non-increasing order.
- `sign() ∈ {+1, −1}`.
- `order() = lcm(cycle lengths)`.
- `check() → Clean | Repairable(π) | Repairable(σ) | Unrecoverable`.

**Repair rule R** (used by recovery and `scrub`):
1. If `π` is a bijection, set `σ := π⁻¹`.
2. Else, if `σ` is a bijection, set `π := σ⁻¹`.
3. Else, `Unrecoverable`.

**Cost expectations.**
- `swap` O(1), with 4 word writes.
- `cycle_type`, `sign`, `order`, `check`, `scrub` O(n).
- `sort` O(n) swaps.

**Crash semantics.** A crash during `swap(i,j)` with `i ≠ j`, followed by R, yields:
- after 0 writes: the old state;
- after W1: `π` has a duplicate `b`, `σ` is still a bijection, so R rolls back to the old state;
- after W2, W3 or W4: `π` is a bijection and new, so R rolls forward to the new state.

No log is needed.

**Integrity semantics.**
- In a quiescent state, any corruption confined to `σ` (any number of cells) is repaired.
- Any corruption of a **single** cell of `π` is repaired. A single changed cell always breaks bijectivity.
- Corruption of ≥ 2 cells of `π` that leaves `π` a bijection is *mis-repaired silently*. This is an explicit non-guarantee.

**Proof obligations.**
1. Every completed `swap` preserves P1 and P2.
2. Torn-swap recovery: for each crash point in W1..W4, R yields exactly the old state or exactly the new state, as tabulated above.
3. A single-cell corruption of a bijection is never a bijection. Hence R repairs it.
4. `sign` flips on every `swap` with `i ≠ j`. `cycle_type` changes by merging two cycles into one or splitting one into two.
5. `sort` terminates in ≤ n − (number of cycles) swaps and ends at the identity. Every crash-intermediate state is a permutation lying on the swap path.
6. `transpose_values(x,y)` equals left-multiplication by `(x y)`, i.e. `π' = (x y) ∘ π`.

**Example run.** `n = 4`, starting from `π = σ = [0,1,2,3]`.

| Step | `π` | `σ` | Notes |
|---|---|---|---|
| `swap(0,1)` | `[1,0,2,3]` | `[1,0,2,3]` | |
| `swap(1,2)` | `[1,2,0,3]` | `[2,0,1,3]` | `a=0`, `b=2` |

Observations after these two swaps:
- `cycle_type() = (3,1)`
- `sign() = +1`
- `order() = 3`
- `at(1) = 2`, `where(0) = 2`

Crash test. Run `swap(0,3)`, with `a=1`, `b=3`, and crash after W1:
- Durable state: `π=[3,2,0,3]`, `σ=[2,0,1,3]`.
- R: `π` is not a bijection and `σ` is, so `π := σ⁻¹ = [1,2,0,3]`. This is the old state.

Corruption test. Corrupt `σ[2] := 3`:
- `check() = Repairable(σ)`.
- `scrub()` restores `σ = [2,0,1,3]`.

Sorting. `sort()` from `π=[1,2,0,3]`:
- `x=0`: `swap(0, σ[0]=2)` gives `π=[0,2,1,3]`.
- `x=1`: `swap(1, σ[1]=2)` gives `π=[0,1,2,3]`.
- Returns 2.

---

## I3. Preisach Memory Bank — PMB(N, w, m)

**Parameters.**
- `N ≥ 1`: inputs are `u ∈ {0..N}`.
- `H = {(α,β) : 0 ≤ β < α ≤ N}`: the hysterons, `|H| = N(N+1)/2`.
- `w : H → ℤ`: weights.
- `m ≥ 1`: number of cells.

**Carrier / states.** Each cell `c ∈ [m]` holds an input history `h_0 = 0, h_1, …, h_T`. Only its quotient is state: the relay configuration `s_c : H → {0,1}` together with the current input `u_c = h_T`.

**Denotation.** The semantics of a relay is defined from the history:

`s(α,β) = 1` iff ∃τ with `h_τ ≥ α` and `h_τ' > β` for all `τ' > τ`.

The initial state is `h_0 = 0`, which gives all relays at 0 ("negative saturation").

**Identity.**
- Cells are stable atomic keys.
- The *state* of a cell is a history modulo the congruence "same relay configuration and same current input". Two very different histories can be the same state, because of the wiping-out effect.

**Operations.**
- `apply(c, u)`: append `u` to the history of `c`. Failures: `Fail:NoCell`, `Fail:OutOfRange` if `u ∉ [0,N]`.
  - Relay update: `u ≥ α` sets the relay to 1. `u ≤ β` sets it to 0. Otherwise the relay is unchanged.
- `sweep(c, [u_1..u_k])`: performs `apply` k times. Same failures, checked on the whole list before any effect.
  - It is crash-progressive: a crash leaves the cell at some prefix of the sweep.

**Observations.**
- `output(c) = Σ_{(α,β)∈H} w(α,β)·s_c(α,β)`.
- `input(c) = u_c`.
- `memory(c) = D`: the dominant-extremum sequence, defined as follows. Let `τ_0 = 0`.
  1. `M_1` is the maximum of `h[0..T]`, at its last attaining index `τ_1`.
  2. `m_1` is the minimum of `h[τ_1..T]`, at its last attaining index `τ_1'`.
  3. `M_2` is the maximum of `h[τ_1'..T]`, and so on, alternating.
  4. Stop when the remaining window is `{T}`.
  5. `D` lists these values with consecutive duplicates removed. Its last element is `u_c`.
- `predict(c, [u_1..u_k])`: the list of outputs that a `sweep` would produce. The state is unchanged.
- `config_equal(c1, c2)`: true iff `s_{c1} = s_{c2}` and `u_{c1} = u_{c2}`.
- `bank_total() = Σ_c output(c)`.

**Invariants.**
- Q1, consistency with input: `s(α,β) = 1` for all `α ≤ u`, and `s(α,β) = 0` for all `β ≥ u`.
- Q2, down-set: `s(α,β) = 1`, `β' < α' ≤ α` and `β' ≤ β` together imply `s(α',β') = 1`.
- Q3: `D` is strictly alternating, with `M_1 > M_2 > …` and `m_1 < m_2 < …`. Every `m_i` is less than every `M_j`. Hence `|D| ≤ N+1`. This was checked by the author: the values are pairwise distinct in `[0,N]`.
- Q4, wiping-out: `s_c` is a function of `D` alone (unverified in general; checked on the example).

**Cost expectations.**
- Persist `D` (≤ N+1 integers) instead of `|H|` bits.
- `apply` is O(N) worst case: it pops wiped extrema from the tail of `D`.
- `output` is O(|D|) using precomputed triangle sums of `w` (unverified).

**Crash semantics.**
- Each `apply` journals `(c, u)` and then rewrites `D_c` as one record.
- Recovery replays the last journaled input of each cell, whether or not it was already applied.
- This is safe by idempotence (PO3). A crash therefore never yields a state outside {pre, post}.

**Proof obligations.**
1. The history-based definition of `s` agrees with the incremental relay update rule under `apply`.
2. Q1 and Q2 hold for all reachable states.
3. Idempotence: `apply(c,u); apply(c,u) ≈ apply(c,u)`.
4. Wiping-out: if `u ≥ max(D)` then after `apply(c,u)`, `D = (u)` and all relays with `α ≤ u` are 1. Dually, `u = 0` makes all relays 0.
5. `|D| ≤ N+1`.
6. Q4: two histories with equal `D` give equal configurations (unverified in general).
7. `predict` does not modify state, and equals the outputs of the corresponding `sweep`.

**Example run.** `N = 4`, `w ≡ 1` (so `|H| = 10`), `m = 1`, cell 0, starting from `output = 0` and `D = (0)`.

| Step | `output` | `D` | Relays on |
|---|---|---|---|
| `apply(0,4)` | 10 | (4) | all |
| `apply(0,1)` | 4 | (4,1) | `(1,0),(2,0),(3,0),(4,0)` |
| `apply(0,3)` | 7 | (4,1,3) | all except `(4,1),(4,2),(4,3)` |
| `apply(0,2)` | 6 | (4,1,3,2) | `(1,0),(2,0),(2,1),(3,0),(3,1),(4,0)` |
| `apply(0,4)` | 10 | (4) | all; wiped out |

- Equivalence check: history `0,4,2,1,3` gives the same configuration (7 relays on) and the same `D = (4,1,3)` as `0,4,1,3`. The intermediate 2 is wiped.
- `predict(0,[2,4])` from the `D=(4,1,3)` state returns `[6,10]`.
- `apply(0,5) = Fail:OutOfRange`.
- Crash after journaling `(0,3)` but before rewriting `D`: replay gives `D=(4,1,3)`, `output=7`. A crash after the rewrite, followed by replay, gives the same result.

---

## I4. Equitable Kempe-Coloured Store — EKS(G, q)

**Parameters.**
- A finite simple graph `G = (V, E)` with `V = {0..n−1}` totally ordered.
- An integer `q ≥ 1`.

**Carrier / states.**
- Concrete: a colouring `f : V → [q]`.
- Abstract: the partition `𝒫 = {f⁻¹(k)}` into exactly `q` classes, empty ones included. That is, `f` modulo the palette group `S_q`.

**Denotation.** A partition of `V` into `q` anonymous, pairwise non-adjacent, near-equal-size classes.

**Identity.** Colour classes have **no stable key**.
- A class is identified only by its current member set.
- Clients address classes by *canonical labels*, recomputed after every operation. Non-empty classes are numbered 1, 2, … in increasing order of their least vertex. Empty classes take the remaining labels.
- An operation on one class can therefore change the label of an untouched class.
- Vertices are stable keys.

**Invariants.**
- K1, proper: `uv ∈ E ⇒ f(u) ≠ f(v)`.
- K2, equitable: all `q` class sizes lie in `{⌊n/q⌋, ⌈n/q⌉}`. This is a global coupling, since every move touches the balance of all classes.

**Operations.** Precedence of failures: `BadVertex`/`BadLabel`, then `SameClass`, then `Improper`, then `Unbalanced`.
- `create(f)` (initialisation). Failures: `Fail:Improper`, `Fail:Unbalanced`.
- `move(v, k)`: put `v` into the class with label `k`.
- `swap_vertices(u, v)`: exchange the classes of `u` and `v`. The sizes are unchanged, so it fails only with `SameClass` or `Improper`.
- `kempe(v, k)`: let `A` be the class of `v` and `B` the class labelled `k`, with `A ≠ B`. Let `K` be the connected component of `G[A ∪ B]` containing `v`. Swap `A∩K` and `B∩K`. The result is always proper. It fails with `Fail:Unbalanced` iff `||A| − |B| − 2(|A∩K| − |B∩K|)|`, the new size difference of `A` and `B`, breaks K2.

**Observations.**
- `same_class(u,v)`.
- `partition()`: the canonical labelled partition.
- `label_of(v)`.
- `kempe_components(k1,k2)`: the number of connected components of `G[class k1 ∪ class k2]`.
- `mobility(v)`: the number of labels `k` for which `kempe(v,k)` would succeed.
- `profile()`: the multiset of class sizes.

**Cost expectations.**
- `kempe` O(n + |E|) using BFS.
- Relabelling O(n).
- `move` and `swap_vertices` O(deg).
- `mobility` O(q·(n+|E|)).

**Proof obligations.**
1. Kempe swaps preserve K1.
2. Equivariance: for every `π ∈ S_q`, every operation and observation gives identical results on `f` and `π∘f`. Hence the abstract state is well defined.
3. `profile()` is invariant. It is determined by `(n, q)`: `n mod q` classes of size `⌈n/q⌉`.
4. Failure atomicity: every failing operation leaves `f`, and therefore all labels, unchanged.
5. `swap_vertices` never fails with `Unbalanced`.
6. Canonical labels are a function of `𝒫` only. They are not a function of the history.

**Example run.** `G = C_6` (edges `i ~ i+1 mod 6`), `q = 3`.

`create(f)` with `f = [A,B,C,A,B,C]` gives:
- classes `{0,3}`, `{1,4}`, `{2,5}`, with labels 1, 2, 3;
- `profile() = {2,2,2}`.

`kempe(0, 2)`:
- `G[{0,1,3,4}]` has edges `0–1` and `3–4`. The component of 0 is `{0,1}`. Swap it.
- New classes: `{0,4}` (label 1), `{1,3}` (label 2), `{2,5}` (label 3).
- The class `{0,3}` no longer exists. Label 2 now denotes a different set.

Further operations on the new state:

| Operation | Result |
|---|---|
| `same_class(1,3)` | true |
| `kempe_components(1,2)` | 2 (components `{0,1}` and `{3,4}`) |
| `move(2, 1)` | `Fail:Unbalanced`: it would give sizes 3, 2, 1. Vertex 2's neighbours 1 and 3 are not in class 1, so it is not `Improper`. State unchanged |
| `swap_vertices(2, 4)` | `Fail:Improper`: 4 would join 5's class and `4~5` |
| `swap_vertices(0, 3)` | `Fail:Improper`: `0~1` |

---

## I5. Tolerance-Chained Identity Store — TCS(d, ε, M)

**Parameters.**
- Dimension `d ≥ 1`.
- Tolerance `ε ∈ ℕ`.
- A commutative monoid `(M, ⊕, 0)`.
- Keys are points of `ℤ^d`, with distance `‖x − y‖∞`.

**Carrier / states.** A finite partial map `ρ : ℤ^d ⇀ M` of per-key contributions.

Derived structure:
- the graph `Γ_ρ` on `dom ρ`, with `x ~ y` iff `0 < ‖x−y‖∞ ≤ ε`;
- **cells**, which are the connected components of `Γ_ρ`.

**Denotation.** A set of cells. Each cell has a value `⊕_{x∈cell} ρ(x)`. The abstract state is `ρ` itself, and cells are a function of `ρ`, so the structure is history-independent.

**Identity.** A cell has **no atomic key**. It is identified by its member set, which operations change.
- `put` can merge many cells into one. `del` can split one cell into several.
- Every mutating operation returns an *identity delta*: a list of events `Born(C)`, `Died(C)`, `Merge([C_1..C_k] → C)`, `Split(C → [C_1..C_k])`.
- A cell not mentioned in the delta keeps its identity.

**Invariants.**
- T1: cells partition `dom ρ`.
- T2: each cell is ε-connected.
- T3, global separation: distinct cells are at distance `> ε`.
- T4: the cell value equals the ⊕ of its member contributions.

**Operations.**
- `put(x, m) → delta`. Failure: `Fail:Occupied` if `x ∈ dom ρ`.
- `update(x, m) → delta` (always empty). Failure: `Fail:Absent`.
- `del(x) → delta`. Failure: `Fail:Absent`.

**Observations.** The keyed observations fail with `Fail:Absent` if their key is not stored.
- `value(x)`: the value of the cell containing `x`.
- `cell(x)`: its member set.
- `same(x,y)`.
- `diameter(x)`: the maximum pairwise `‖·‖∞` within the cell of `x`.
- `count_cells()`.

**Cost expectations.**
- Grid hashing with buckets of side ε gives `put` O(3^d + merge cost) with union-find.
- `del` needs a connectivity re-check, O(|cell|) worst case. Polylogarithmic dynamic connectivity is plausible (unverified).

**Proof obligations.**
1. History independence: the cell structure after any operation sequence depends only on the resulting `ρ`. Hence `put(x,m); del(x) ≈ id` on states where `x ∉ dom ρ`.
2. T3 holds after every operation. `put` merges exactly the cells containing a point within ε of `x`.
3. For `L∞`, `del(x)` splits a cell into at most `2^d` cells. Proof sketch: pairwise >ε-separated points within the ε-ball of `x` occupy distinct closed orthants of side ε.
4. Value conservation: the sum over cells of the cell values equals the ⊕ over all contributions, before and after every operation.
5. The identity deltas are exact. Old cells are mapped to new cells by member-set inclusion, and no unmentioned cell changes its member set.

**Example run.** `d = 1`, `ε = 2`, `M = (ℤ, +)`.

| Operation | Delta | Cells after (value) |
|---|---|---|
| `put(0,5)` | `Born({0})` | `{0}`:5 |
| `put(5,1)` | `Born({5})` | `{0}`:5, `{5}`:1 |
| `put(10,2)` | `Born({10})` | `{0}`:5, `{5}`:1, `{10}`:2 |
| `put(3,4)` | `Merge([{5}] → {3,5})`, since `|3−5| = 2` | `{0}`:5, `{3,5}`:5, `{10}`:2 |
| `put(2,1)` | `Merge([{0},{3,5}] → {0,2,3,5})` | `{0,2,3,5}`:11, `{10}`:2 |
| `put(7,0)` | `Merge([{0,2,3,5}] → {0,2,3,5,7})` | `{0,2,3,5,7}`:11, `{10}`:2 |
| `put(8,3)` | `Merge([{0,2,3,5,7},{10}] → {0,2,3,5,7,8,10})` | one cell, value 16 |

After the last `put`: `count_cells() = 1`, `diameter(0) = 10`.

Deleting the bridge:
- `del(5)` returns `Split({0,2,3,5,7,8,10} → [{0,2,3},{7,8,10}])`, because `|3−7| = 4 > 2`.
- After it: `value(0) = 10`, `value(10) = 5`, `same(0,10) = false`.

Failures: `put(3,9) = Fail:Occupied`, `del(4) = Fail:Absent`.

---

## I6. Quantile-Contract Multiset — QCM

**Parameters.**
- The value domain `ℤ`.
- Rational quantiles `q ∈ (0,1]`.

**Carrier / states.** `(X, C, nc)` where:
- `X` is a finite multiset over `ℤ`;
- `C : ℕ ⇀ (q, lo, hi)` holds the contracts, with `lo ≤ hi`;
- `nc` is the next contract id.

**Definitions.**
- For `|X| = m ≥ 1` sorted as `x_1 ≤ … ≤ x_m`, the quantile is `Q_q(X) = x_{⌈q·m⌉}`.
- Contract `(q,lo,hi)` is *satisfied* by `X` iff `X = ∅` or `lo ≤ Q_q(X) ≤ hi`.

**Denotation.** A multiset whose distribution is constrained by a set of quantile corridors.

**Identity.** Elements are anonymous, since this is a multiset. Contracts have stable atomic ids.

**Invariant.** CQ: every contract in `C` is satisfied by `X`. This is a global coupling: inserting or removing one element shifts the index `⌈q·m⌉` of every contract simultaneously.

**Operations.** Each `Breach` lists every violated contract id, in ascending order.
- `insert(x)`. Failure: `Fail:Breach(ids)`.
- `remove(x)`. Failures: `Fail:Absent`, then `Fail:Breach(ids)`.
- `replace(x, y)`: atomically remove one `x` and insert `y`. Failures: `Fail:Absent`, then `Fail:Breach(ids)`. It may succeed where both two-step orders fail.
- `sign(q, lo, hi) → id`. Failures: `Fail:BadQuantile` if `q ∉ (0,1]`, `Fail:BadRange` if `lo > hi`, `Fail:Breach([])` if it is unsatisfied on the current non-empty `X`.
- `release(id)`. Failure: `Fail:Unknown`.

**Observations.**
- `quantile(q)`. Failure: `Fail:Empty`.
- `size()`.
- `admissible_insert() → [L,U] ∪ {±∞} or ∅`: the exact set of `x` for which `insert(x)` would succeed. It is always an interval (PO2).
- `admissible_remove()`: the set of distinct present values whose removal would succeed.
- `deadlock()`: true iff `admissible_insert() = ∅` and `admissible_remove() = ∅`. `replace` may still succeed in a deadlocked state.

**Cost expectations.**
- With an order-statistic tree, `insert`, `remove` and `replace` cost O(|C| log m).
- `admissible_insert` costs O(|C| log m) via PO2.
- `admissible_remove` costs O(|C| · distinct-values · log m) naively. It could be O(|C| log m) by grouping values between order-statistic breakpoints (unverified).

**Proof obligations.**
1. Every successful operation preserves CQ, and failed operations change nothing.
2. Insertion formula: with old sorted `x_1..x_m`, `x_0 = −∞`, `x_{m+1} = +∞` and `k = ⌈q(m+1)⌉`, `Q_q(X ⊎ {x}) = median(x_{k−1}, x, x_k)`. This is monotone in `x`, so each contract admits an interval of `x`, and `admissible_insert` is an intersection of intervals.
3. `replace` is not derivable: there exist states and contracts where `replace(x,y)` succeeds but both `remove(x); insert(y)` and `insert(y); remove(x)` fail at their first step (see example).
4. `release` never fails with `Breach`. Releasing contracts can only enlarge the admissible sets.
5. If `X = ∅`, `insert(x)` succeeds iff `x ∈ ⋂_c [lo_c, hi_c]`.

**Example run.**

Building the state:
- `insert(10)`, `insert(20)`, `insert(30)`, with no contracts yet, give `X = {10,20,30}`.
- `sign(1/2, 20, 20)` returns c0: `⌈1.5⌉ = 2`, so `Q = 20`.
- `sign(1/3, 10, 10)` returns c1: `⌈1⌉ = 1`, so `Q = 10`.

Operations:

| Operation | Result |
|---|---|
| `insert(40)` | `Fail:Breach([1])`: `m=4`, and c1 has `k = ⌈4/3⌉ = 2`, so `Q = 20 ≠ 10` |
| `remove(30)` | `Fail:Breach([0])`: `m=2`, and c0 has `k=1`, so `Q = 10 ≠ 20` |
| `replace(30, 40)` | succeeds, `X = {10,20,40}`: c0 gives 20 and c1 gives 10 |

Observations on `X = {10,20,40}`:
- `admissible_insert()`: c0 needs `median(10,x,20) = 20`, i.e. `x ≥ 20`. c1 needs `median(10,x,20) = 10`, i.e. `x ≤ 10`. The result is `∅`.
- `admissible_remove()`: removing 10 breaks c1, and removing 20 or 40 breaks c0. The result is `∅`.
- `deadlock() = true`.
- `replace(40, 50)` succeeds.
- `quantile(1/2) = 20`.

Further steps:
- `release(1)`, then `insert(25)`: `m=4`, and c0 has `k=2`, so `Q = 20`. Succeeds.
- `sign(0, 1, 2) = Fail:BadQuantile`.
- Note that the state `{10,20,30}` under {c0, c1} cannot be built by single inserts once both contracts exist. For example, `insert(10)` on `∅` breaks c0.

---

## I7. Homotopy-Class Route Store — HRS(s, t, P₀, L)

**Parameters.**
- Basepoints `s, t ∈ ℚ²`.
- An initial finite puncture set `P₀ ⊂ ℚ²` with pairwise distinct x-coordinates.
- A value set `L`. For `Join` merges, `L` must be a join-semilattice `(L, ⊔)`.

**Geometry.**
- Each puncture `p_i` has the upward ray `R_i = {p_i + (0,λ) : λ ≥ 0}`.
- A *generic path* is a polyline `s = v_0, …, v_r = t` with rational vertices such that no segment meets a puncture and no vertex lies on any ray.
- `s` and `t` are required not to lie on any ray.
- Under these conditions every segment meets every ray transversally in at most one point.

**Words.**
- Traverse the path. At each ray crossing, emit `g_i` if the crossing goes in the +x direction and `g_i⁻¹` if it goes in the −x direction.
- Within a segment, crossings are ordered by position.
- `w(γ)` is the freely reduced result, an element of the free group `F(P)`.
- Letter order for shortlex: `g_1 < g_1⁻¹ < g_2 < g_2⁻¹ < …`, with punctures indexed in insertion order.

**Carrier / states.** `(P, Φ)` where `Φ` maps reduced words to `(representative path, value)`.

**Denotation.** A partial map from homotopy classes of paths `s → t` rel endpoints in `ℝ² ∖ P` to `L`.

Classical fact relied on: `γ ≃ γ'` iff `w(γ) = w(γ')`. The plane minus the rays is simply connected, and the rays form a cut system. This is standard, but the author has not re-derived it here (unverified).

**Identity.**
- Keys are not paths. A key is an equivalence class of paths, infinitely many geometric objects.
- Identity is *time-varying*:
  - Adding a puncture **refines** classes: paths previously equal become distinct, and stored classes keep their representative.
  - Removing a puncture **coarsens** classes: stored classes may collide.

**Invariants.**
- H1: every key equals `w(rep)` of its stored representative under the current `P`.
- H2: keys are pairwise distinct reduced words.
- H3: every representative is generic with respect to the current `P`.

**Operations.**
- `put(γ, v) → (word, Created | Overwritten)`. The first bound path stays the representative. Failure: `Fail:NotGeneric`.
- `erase(γ)`. Failures: `Fail:NotGeneric`, `Fail:Absent`.
- `add_puncture(p)`. Failures:
  - `Fail:Degenerate` if any of these hold: `p` equals an existing puncture, `s` or `t`; its x-coordinate equals an existing one; `p` lies on a representative; or the new ray contains `s`, `t` or a representative vertex.
  - On success, every key is recomputed from its representative.
- `remove_puncture(p, mode ∈ {Strict, Join})`. Failure: `Fail:NoPuncture`.
  - Delete `g_p` from all keys and re-reduce.
  - Colliding classes are merged. The values are joined with `⊔`, and the representative of the class with the shortlex-least old key is kept.
  - In `Strict` mode any collision gives `Fail:MergeConflict`, with the state unchanged.

**Observations.**
- `get(γ)`. Failures: `Fail:NotGeneric`, `Fail:Absent`.
- `class_word(γ)`.
- `homotopic(γ, γ')`.
- `classes()`: the number of stored classes.
- `relative_winding(γ, γ', p)`: the exponent sum of `g_p` in `w(γ)·w(γ')⁻¹`. This should equal the winding number of the loop `γ·γ'⁻¹` around `p`, up to a global sign convention (unverified).

**Cost expectations.**
- Computing a word costs O(r·|P|) naively, or O(r log |P| + crossings) with a sweep (unverified). Reduction is O(length) with a stack.
- `add_puncture` costs O(Σ representative sizes).
- `remove_puncture` costs O(Σ key lengths + classes·log) with hashing.

**Proof obligations.**
1. `w(γ)` is independent of the path's subdivision. Adding a vertex inside a segment does not change crossings.
2. Refinement: after a successful `add_puncture`, keys that were distinct stay distinct, since deleting the new generator recovers the old words. So no merge can occur.
3. Coarsening: `remove_puncture` sends `w ↦ w|_{g_p := 1}` reduced. This is a group homomorphism, so equal classes stay equal.
4. `Join` merging is associative and commutative in its result, regardless of the order in which collisions are processed. `Strict` mode is atomic.
5. H1–H3 are preserved by all successful operations.
6. `relative_winding(γ,γ,p) = 0`, and the function is antisymmetric in `(γ, γ')`.

**Example run.** `s = (0,0)`, `t = (10,0)`, `P₀ = {p1 = (5,0)}`, `L = (ℕ, max)`.

Paths, with p1 only:

| Path | Vertices | Crossings | Word |
|---|---|---|---|
| γb | `s → (5,−1) → t` | x=5 at y=−1 and y=−5/6, both below p1, so none | `ε` |
| γc | `s → (4,1) → (6,1) → t` | x=5 at y=1, going +x | `g1` |
| γd | `s → (4,1) → (6,1) → (6,−1) → (4,−1) → (4,1) → (6,1) → t` | x=5 at y=1, +x, twice | `g1²` |
| γf | `s → (6,−1) → (6,1) → (4,1) → (4,−1) → t` | `(6,1)→(4,1)` goes −x | `g1⁻¹` |
| γe | `s → (3,5) → (8,5) → t` | x=5 at y=5, +x | `g1` |

Also, the straight segment `s → t` passes through p1, so `put` on it gives `Fail:NotGeneric`.

Initial operations:
- `put(γb,1)`, `put(γc,2)`, `put(γd,3)`, `put(γf,4)` give `classes() = 4`.
- `get(γe) = 2` and `homotopic(γc, γe) = true`.
- `relative_winding(γd, γb, p1) = 2`.

`add_puncture(p2 = (7,3))` succeeds. All representatives cross x=7 below y=3:
- `(5,−1)→t` at y=−0.6;
- `(6,1)→t` at y=0.75;
- `(4,−1)→t` at y=−0.5.

So the keys are unchanged.

After adding p2:
- `class_word(γe) = g1 g2`, which differs from `g1`, so `homotopic(γc, γe) = false`. This is refinement.
- `get(γe) = Fail:Absent`.
- `put(γe, 7)` returns `(g1 g2, Created)`, and `classes() = 5`.

Removing p1:
- `remove_puncture(p1, Strict)` gives `Fail:MergeConflict`, with the state unchanged.
- `remove_puncture(p1, Join)`: the keys `ε, g1, g1², g1⁻¹` all collapse to `ε`, with value `max(1,2,3,4) = 4` and representative γb (shortlex-least old key `ε`). The key `g1 g2` becomes `g2`, with value 7.
- Afterwards `classes() = 2` and `get(γc) = 4`.

---

## I8. Tiered Retention Composite — TRC(h, δ, b, A, E, Cap) = HotRing(h) ▷ GFL(b, A, E, Cap)

**Components.**
- *Hot tier* `Hₜ`: a ring of capacity `h ≥ 1` holding exact entries `(id, t, v)`. It is exempt from coarsening.
- *Cold tier* `C`: a GFL as in I1, reusing `level`, `block_j`, the coarsening rule and the roll-forward tick.

**Parameters.**
- `h ≥ 1`.
- Durability mode `δ ∈ {Durable, Volatile}`. In `Durable` mode the hot tier is durable. In `Volatile` mode it is lost on crash.
- The GFL parameters `b, A, E, Cap`. `Cap` bounds the cold tier.

**Carrier / states.** `(c, nx, Hₜ, C)` with one composite clock and one global id counter.

**Denotation.** A ledger in which an entry's precision depends jointly on its **age** and its **recency rank**:
- The `h` newest live entries are exact no matter how old they are.
- Once an entry is displaced it immediately takes on the precision its *birth-time age* dictates ("catch-up forgetting").
- Retention (expunge at age `E`) applies in both tiers.

This joint law is not expressible in the product `HotRing × GFL`: in the product, no operation on one component changes observations of the other.

**Identity.** Global ids are stable atomic keys. Each id has a phase: Hot, Cold, Expunged, Lost (Volatile mode only) or Unknown.

**Invariants.**
- R1, partition: every live id is in exactly one tier.
- R2, suffix: every hot id is greater than every cold id.
- R3: `|Hₜ| ≤ h`.
- R4: the cold entries satisfy the GFL invariants G1–G3 with respect to their **birth** tick and the composite clock.
- R5: no live entry, hot or cold, has age `≥ E`.

**Operations.**
- `append(v) → id`. If `|Hₜ| = h`, the oldest hot entry `e` is *demoted*: `C` gains `(t_e, ℓ, block_ℓ(v_e))` with `ℓ = level(c − t_e)`. Then `(nx, c, v)` is added to `Hₜ`. Failure: `Fail:Full` if demotion is needed and the cold tier is at `Cap`. The whole operation is atomic.
- `tick(k)`: `c += k`. Expunge entries with age `≥ E` in both tiers, then coarsen `C`. Failure: `Fail:ZeroTick`.
- `flush()`: demote all hot entries, oldest first. Failure: `Fail:Full`, in which case nothing is demoted. The all-or-nothing behaviour is checked before any effect.

**Observations.**
- `observe(id) → (interval, level, tier)`. A hot entry gives `([v,v], 0, Hot)`. Failures: `Fail:Unknown`, `Fail:Expunged`, `Fail:Lost`.
- `sum_bounds(t1,t2)` over both tiers. Hot entries contribute exact values.
- `durable_watermark()`: the largest `d` such that every id `≤ d` is cold, expunged or lost-acknowledged. In `Durable` mode this equals `nx − 1`.

**Cost expectations.**
- `append` O(1) amortised.
- `tick` as in GFL, plus O(h) for hot expunge.
- `flush` O(h).

**Crash semantics.**
- Demotion protocol:
  1. Write the cold record of the victim.
  2. Delete the hot record.
  3. Write the new hot record.
  4. Acknowledge.
- Recovery rules:
  - (i) If an id is in both tiers, drop the hot copy. Forgetting wins, which is roll-forward.
  - (ii) Run GFL roll-forward recovery on `C`.
  - (iii) In `Volatile` mode, every hot id is marked Lost.
- Allowed post-crash states for an interrupted `append` or `flush`: the pre-state or the post-state, **plus possibly extra oldest-first demotions** that are already complete. A demotion only loses precision and never loses or duplicates an id (in `Durable` mode). This is a deliberate weakening of atomicity, and it is observable as a level change.

**Proof obligations.**
1. R1–R5 are preserved by `append`, `tick` and `flush`. Failed operations change nothing.
2. Catch-up correctness: a demoted entry's cold interval equals the interval it would have in a GFL that received it at its birth tick (from I1, PO1).
3. Precision law: if no `flush` has happened and nothing has crashed, an id is Hot iff it is live and among the `h` most recently appended ids.
4. Non-product witness: in the product, an append to the hot component never changes observations of cold or older entries. Here `append` changes `observe(id_old)` from exact to coarse (see example).
5. Crash safety (`Durable` mode): after recovery, no acknowledged id is lost, no id is duplicated, and no id holds finer information than in the pre-crash state's demoted or coarsened form.
6. `sum_bounds` contains the true sum of the original values of live entries.
7. `Volatile` mode: `durable_watermark()` never decreases, and only ids greater than it can become Lost.

**Example run.** `h = 2`, `δ = Durable`, `b = 10`, `A = (5,20)`, `E = 50`, `Cap = ∞`, starting from `c = 0`.

| Step | Result | State after |
|---|---|---|
| `append(1234)` | id 0 | Hot |
| `tick(30)` | ok | `c=30`; `observe(0) = ([1234,1234], 0, Hot)`, despite age 30 |
| `append(56)` | id 1 | Hot, `t=30` |
| `append(−7)` | id 2 | Hot is full, so id 0 is demoted at age 30 (level 2): `observe(0) = ([1200,1299], 2, Cold)`. This append changed an older id's observation (PO4) |
| `tick(20)` | ok | `c=50`. id 0 has age 50 and is expunged. ids 1 and 2 have age 20 and are still exact in Hot |
| `flush()` | ok | id 1 becomes `[0,99]` and id 2 becomes `[−100,−1]`, both level 2, Cold |

Observations at the end:
- `observe(0) = Fail:Expunged`.
- `observe(1) = ([56,56], 0, Hot)` just before the flush.
- `sum_bounds(0,50) = [−100, 98]` after the flush. The true sum of the live entries is 49 and lies inside.

Crash variant. Crash during `append(−7)` after protocol step 1:
- Durable image: id 0 is in both tiers and id 1 is hot.
- Recovery drops the hot copy of id 0.
- Result: `Hₜ = {1}`, `C = {0: [1200,1299]}`, and id 2 does not exist (never acknowledged).
- This is the pre-state plus one extra oldest-first demotion, which is allowed. A subsequent `append(−7)` returns id 2 without demotion.

Volatile variant. Same run with `δ = Volatile` and a crash after the third append, without a flush:
- id 0 stays cold. ids 1 and 2 become Lost: `observe(1) = Fail:Lost`.
- `durable_watermark() = 0`.

---

## Consistency check (performed before sealing)

- Every example was recomputed by hand against its own spec:
  - I1: block arithmetic with negative values via floor.
  - I2: every intermediate `π`/`σ`, the torn state and the sort.
  - I3: relay counts 10, 4, 7, 6, 10 recomputed from the history definition.
  - I4: Kempe component and labels.
  - I5: the delta sequence and value totals (16, then 10 + 5).
  - I6: indices `⌈q·m⌉` at each size.
  - I7: crossing y-values.
  - I8: ages and levels.
- Failure precedence is stated wherever two failures can apply at once.
- The claims marked (unverified) are:
  - I3 Q4 and PO6, and the output cost;
  - I5 dynamic-connectivity cost;
  - I6 grouped-removal cost;
  - I7 homotopy–word correspondence, winding sign, and sweep cost;
  - I1 prefix-sum cost.
