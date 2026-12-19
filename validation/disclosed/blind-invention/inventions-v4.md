# Blind inventions, v4

These are eight invented data structures and storage abstractions. Each one is written to stress a candidate foundation from a direction it may not have been designed for. The ideas on the v4 exclusion list were avoided. Notation: `Err(X)` is a failed operation that leaves the state unchanged (all operations here are atomic unless a failure model says otherwise); `ℚ` is the exact rationals; `|S|` is cardinality.

Three of the inventions are compositions of separately owned components: #3 (CRT-Sharded Residue Counter), #6 (Tethered Overlay Map) and #7 (Counter-Signed Twin Journals).

---

## 1. Deferred-Choice Bag

**Intuition.** `pick()` removes *some* element from a set but does not say which. It returns a ticket that stands for an unknown element. Later operations narrow the possibilities. The structure stores the non-determinism as state and only collapses it when asked (`resolve`). Its central invariant is existential: there must exist at least one consistent world.

**State.** The universe `U` is totally ordered.
- `E ⊆ U` is finite: the *pool* (elements inserted and not removed or resolved away; this includes elements that may already have been picked).
- `T : TicketId ⇀ P(U)`: the unresolved tickets, each with a candidate set `C(t)`.
- `R : TicketId ⇀ U`: the resolved tickets.
- `next ∈ ℕ`: the next ticket id. Initially `E=∅, T=∅, R=∅, next=0`.

`Feasible(E,T)` means there is an injective `f : dom T → E` with `f(t) ∈ C(t)` for every `t`. Such an `f` is a *world*. *Fixing* `t→y` means `E' = E∖{y}`, `T' = (T without t)` with `y` deleted from every remaining `C`.

**Operations.**
- `insert(x) → ok | Err(AlreadyPooled)`: fails if `x ∈ E`. Otherwise `E := E ∪ {x}`. Existing candidate sets are **not** extended, because tickets issued earlier could not have picked `x`.
- `pick() → TicketId | Err(Empty)`: fails if `|E| − |dom T| = 0`. Otherwise `t := next; next := next+1; C(t) := E` (a copy).
- `remove(x) → ok | Err(Absent) | Err(Contradiction)`: `Absent` if `x ∉ E`. Let `E' = E∖{x}` and `T'` = `T` with `x` deleted from every `C`. `Contradiction` if `¬Feasible(E',T')`, meaning `x` has certainly been picked. Otherwise commit.
- `resolve(t) → U | Err(UnknownTicket)`: if `t ∈ dom R`, return `R(t)` (idempotent). If `t ∉ dom T`, return `UnknownTicket`. Otherwise let `x = min{ y ∈ C(t) : fixing t→y is feasible }`, commit the fixing, set `R(t) := x` and return `x`.

**Observers.**
- `size() = |E| − |dom T|`: the number of elements still in the bag. It is the same in every world.
- `contains(x) ∈ {Yes, No, Maybe}`:
  - `No` if `x ∉ E`, or if every world uses `x`.
  - `Yes` if `x ∈ E` and no world uses `x`.
  - `Maybe` otherwise.
- `candidates(t) = { y ∈ C(t) : fixing t→y is feasible }`. This can be strictly smaller than `C(t)`.

**Invariants.**
- I1 `Feasible(E,T)`.
- I2 `C(t) ⊆ E` for every `t`.
- I3 `dom T ∩ dom R = ∅`, and every id in either is `< next`.

Preservation sketch:
- `insert` leaves `T` alone and enlarges `E`, so a world remains a world.
- `pick`: a world `f` uses `|T|` elements and `|E| > |T|`, so some `z ∈ E` is unused, and `f ∪ {t↦z}` is a world for the new ticket.
- `remove` commits only after checking feasibility.
- `resolve`: a minimum `x` exists by I1, because any world `f` shows that fixing `t→f(t)` is feasible. Feasibility is then checked by construction.
- I2 holds because `pick` copies `E`, while `remove` and `resolve` delete the element from every `C` as they delete it from `E`.
- I3 holds because `resolve` moves `t` from `T` to `R`.

**Identity semantics.** Elements are identified by value. A ticket is identified by its issue number and denotes "the element drawn by the t-th draw", whose value may be undetermined. Two unresolved tickets with equal candidate sets are still distinct, because they must map to distinct elements.

**Failure semantics.** Every operation is atomic. A crash between operations loses nothing if the state `(E,T,R,next)` is persisted as a unit. A durable implementation must persist the *candidate sets*, not just a chosen matching: if the matching were persisted and the candidates lost, later `resolve` calls would turn into arbitrary choices and could break the deterministic min-rule.

**Cost requirements.** Keep a maximum matching `M` that saturates `dom T`.
- `pick` must be amortised O(1) plus the O(|E|) candidate copy (or O(1) with persistent sharing of `E`).
- `remove`, `resolve` and `contains` must each take one augmenting or alternating-path search: O(|T|·|E|) worst case. Enumerating worlds (exponential) is forbidden.
- `size` must be O(1).

**What a faithful implementation must prove.**
1. I1 to I3 hold after every operation.
2. `size()` equals `|E| − |image f|` for every world `f`. This value does not depend on which world is chosen.
3. `contains` is sound and complete with respect to the set of worlds, as defined above.
4. `remove(x)` succeeds iff some world leaves `x` unused.
5. `resolve` is deterministic (the min-rule) and idempotent, and after `resolve(t)` every earlier `Yes` and `No` answer of `contains` for other elements is unchanged. Collapsing a choice only removes worlds, so a definite answer stays definite.
6. The matching-based algorithms compute exactly the world-quantified definitions.

**Small model and example run.** Order: `a < b < c < d`.

| # | operation | result | state after |
|---|---|---|---|
| 1 | insert a; insert b; insert c | ok ×3 | E={a,b,c} |
| 2 | pick() | 0 | C(0)={a,b,c}; size=2 |
| 3 | contains(a) | Maybe | (world 0→a uses a; world 0→b does not) |
| 4 | remove(a) | ok | E={b,c}; C(0)={b,c}; size=1 |
| 5 | pick() | 1 | C(1)={b,c}; size=0 |
| 6 | pick() | Err(Empty) | unchanged |
| 7 | contains(b) | No | worlds {0→b,1→c} and {0→c,1→b} both use b |
| 8 | remove(c) | Err(Contradiction) | C(0)=C(1)={b}: infeasible |
| 9 | insert(d) | ok | E={b,c,d}; C unchanged; size=1 |
| 10 | contains(d) | Yes | d is in no candidate set |
| 11 | candidates(1) | {b,c} | |
| 12 | resolve(1) | b | fixing 1→b leaves C(0)={c}: feasible; E={c,d}; T={0:{c}} |
| 13 | contains(c) | No | the only world is 0→c |
| 14 | size() | 1 | 2 − 1 |
| 15 | resolve(0) | c | E={d}; T=∅ |
| 16 | resolve(1) | b | idempotent |
| 17 | remove(d) | ok | E=∅; size=0 |

**Resemblance.** Bipartite matching and Hall's theorem; the Dulmage–Mendelsohn decomposition; "lazy" or "quantum" choice in constraint stores; oblivious transfer. No known container returns a draw ticket whose identity is resolved later under a feasibility invariant.

**Flags.** Non-determinism as first-class state; an existential invariant; three-valued observers; identity of an unresolved "something"; a cost bound that forbids the naive enumeration.

---

## 2. Observer-Quotient Store

**Intuition.** Records do not carry their own identity. Two records are "the same" iff every currently registered observer gives them the same output. Registering an observer refines identity. Unregistering one coarsens it, and that forces the merges to be explicit and lossy. Deduplication at insert time is permanent: information discarded under a coarse identity cannot be recovered when identity is later refined.

**Definitions.**
- A record is a finite map from field names to values (integers or strings).
- The observer library:
  - `proj(f)`: the value of `f`, or `⊥` if absent.
  - `bucket(f,w)` for integer `w ≥ 1`: `⌊r.f / w⌋`, or `⊥` if `f` is absent or not an integer.
  - `fold(f)`: lower-cased `r.f`, or `⊥` if `f` is absent or not a string.
- `⊥ = ⊥`.

**State.**
- `O : Name ⇀ ObserverSpec`.
- `S : Handle ⇀ Record`, the live records.
- `fwd : Handle ⇀ Handle`, forwarding for merged-away handles.
- `next ∈ ℕ`.

`r ~_O s` iff `o(r) = o(s)` for every `o ∈ range O`. When `O = ∅`, all records are equivalent.

**Operations.**
- `put(r) → New(h) | Existing(h)`: if some live `h` has `S(h) ~_O r`, return `Existing(h)` and **discard** `r`; the stored record is not modified. Otherwise `h := next++`, `S(h) := r`, and return `New(h)`.
- `register(name, spec) → ok | Err(NameTaken) | Err(BadSpec)`. `BadSpec` covers `w < 1`.
- `unregister(name) → [(lost, survivor)] | Err(UnknownName)`: remove `name` from `O`, then partition `dom S` into `~_{O'}` classes. In each class keep the **minimum** handle `s`; for every other handle `h` in the class, delete `S(h)` and set `fwd(h) := s`. Return the pairs in ascending `lost` order.
- `get(h) → Record | Err(Gone(s)) | Err(UnknownHandle)`: if `h ∈ dom S`, return `S(h)`. If `h ∈ dom fwd`, follow `fwd` until a live handle `s` and return `Gone(s)`. Otherwise `UnknownHandle`.
- `observe(name, h) → value | Err(UnknownName) | Err(Gone(s)) | Err(UnknownHandle)`.
- `count() = |dom S|`.

**Invariants.**
- Q1 (no duplicates): distinct live handles hold `~_O`-inequivalent records.
- Q2 (forward descent): `fwd(h) < h`, and the targets of chains are live.

Preservation:
- `put` adds only when no equivalent record exists.
- `register` refines `~`: if `r ≁_O s` then `r ≁_{O∪{o}} s`, so Q1 persists.
- `unregister` leaves exactly one handle per class by construction.
- Q2: survivors are class minima, so `fwd(h) = s < h`. A chain is strictly decreasing, so it terminates, and its end is live: a survivor that is later merged forwards again to a still smaller handle.

**Identity semantics.** The identity of a datum is its `~_O` class, a quotient that moves with `O`. A handle is a representative, not an identity: after coarsening, several handles denote one datum (`Gone(s)`). Equality of handles is therefore not decidable from handles alone; it needs `get`.

**Failure semantics.** `unregister` is a destructive schema change. It must be atomic: a crash must leave either the old `O` with all records, or the new `O` with the merges and `fwd`. It must never leave the new `O` with duplicates, which would violate Q1, or deleted records without `fwd` entries, which would make handles dangle. Records discarded by `put(Existing)` are never stored, so no recovery can resurrect them.

**Cost requirements.**
- `put` takes expected O(|O|) using a hash index on the tuple of observer outputs.
- `register` takes O(|S|·cost(o)) to rebuild the index. Splitting is never needed, by Q1.
- `unregister` takes O(|S|·|O|).
- `get` takes O(chain length). With path compression the amortised cost is near O(1); the obligation is only that the result is correct.

**What a faithful implementation must prove.**
1. Q1 and Q2 hold after every operation.
2. `put` returns `Existing(h)` iff an equivalent live record exists, and that `h` is unique by Q1.
3. `register` never changes `S`, `fwd` or `count()`.
4. `unregister` returns exactly the pairs `(h, min class(h))` for the non-minimal members of each new class, and `count()` after it equals the number of classes.
5. `get` on any handle ever issued returns either its record or `Gone(s)`, where `s` is live and `S(s) ~_O` (the record the handle originally held), under the current `O`.
6. Information monotonicity: there is no operation sequence after which `get` returns a record that was discarded by `put(Existing)`.

**Small model and example run.** Initially `O = ∅`.

| # | operation | result |
|---|---|---|
| 1 | register("city", fold(city)) | ok |
| 2 | put({name:"Ann", city:"Oslo", age:31}) | New(0) |
| 3 | put({name:"Bo", city:"OSLO", age:45}) | Existing(0) (both fold to "oslo"; "Bo" is discarded) |
| 4 | register("decade", bucket(age,10)) | ok |
| 5 | put({name:"Cy", city:"oslo", age:38}) | Existing(0) ("oslo" = "oslo", ⌊38/10⌋ = 3 = ⌊31/10⌋) |
| 6 | put({name:"Di", city:"Rome", age:38}) | New(1) |
| 7 | put({name:"Ed", city:"Oslo", age:52}) | New(2) (decade 5 ≠ 3; city ≠ rome) |
| 8 | count() | 3 |
| 9 | observe("city", 0) | "oslo" |
| 10 | unregister("decade") | [(2,0)] (classes by city: {0,2} → keep 0; {1}) |
| 11 | get(2) | Err(Gone(0)) |
| 12 | get(0) | {name:"Ann", city:"Oslo", age:31} |
| 13 | unregister("city") | [(1,0)] (O = ∅: the single class is {0,1}) |
| 14 | count() | 1 |
| 15 | get(1); get(2) | Err(Gone(0)); Err(Gone(0)) |
| 16 | put({x:1}) | Existing(0) |

**Resemblance.** Quotient types; deduplicating stores; schema-dependent keys; hash-consing. The novelty is identity defined by a *mutable observer set*, together with lossy forwarding merges on coarsening.

**Flags.** Identity as a quotient by mutable observers; schema change that destroys data; forwarding handles; a degenerate store holding at most one record when no observers are registered.

---

## 3. CRT-Sharded Residue Counter (composition of separately owned shards)

**Intuition.** An integer counter is split, by the Chinese Remainder Theorem, into residues held by independent parties, one modulus each. No shard knows the value. A coordinator owns only a log of deltas. Shards lag independently. Reads reconstruct the value by CRT. With a declared *range promise*, one lost shard can be rebuilt from the others, and promise violations are *detectable* when all shards are present but *undetectable* when one is missing.

**Parameters.**
- Pairwise coprime moduli `m_1..m_k`, each owned by a separate shard owner, with `M = ∏ m_i`.
- A range promise `L` such that the product of any `k−1` moduli is `≥ L`.

Running instance: `k=3`, moduli `(3,5,7)`, `M=105`, `L=15` (pair products are 15, 21 and 35).

**State.**
- The coordinator log holds the deltas `δ_{base+1..n} ∈ ℤ` (owned by the coordinator).
- Per shard: `avail_i ∈ {up, lost}`, a residue `r_i ∈ ℤ/m_i`, and a sequence number `s_i`.
- Abstract truth: `v_s = Σ_{j≤s} δ_j ∈ ℤ`, with `v_0 = 0`.

**Operations.**
- `add(δ)` (coordinator): append `δ`; `n := n+1`.
- `sync(i)` (shard owner i) `→ ok | Err(Unavailable) | Err(UpToDate)`: `r_i := (r_i + δ_{s_i+1}) mod m_i`; `s_i := s_i + 1`.
- `truncate(n0) → ok | Err(Lagging)`: requires `base ≤ n0 ≤ n` and `s_i ≥ n0` for every **up** shard. It drops `δ_{≤ n0}` and sets `base := n0`.
- `lose(i) → ok | Err(AlreadyLost)`: shard i's state is destroyed.
- `rebuild(i) → ok | Err(NotLost) | Err(TooFewShards) | Err(RangeViolation(x))`: requires every other shard to be up. Compute `x` as in a two-shard read below. If `x ≥ L`, return `RangeViolation(x)`. Otherwise set `r_i := x mod m_i`, `s_i := n` and mark the shard up.

**Observer `read()`.** First bring each up shard forward without mutating it: `ρ_i = (r_i + Σ_{j=s_i+1}^{n} δ_j) mod m_i`. Let `P` be the set of up shards and `M_P = ∏_{i∈P} m_i`. Let `x` be the unique element of `[0, M_P)` with `x ≡ ρ_i (mod m_i)` for all `i ∈ P`. Then:
- `|P| = k`: `Checked(x)` if `x < L`, else `Err(RangeViolation(x))`.
- `|P| = k−1`: `Assumed(x)` if `x < L`, else `Err(RangeViolation(x))`.
- `|P| < k−1`: `Class(x, M_P)`, the residue class `{v : v ≡ x mod M_P}`. With `P = ∅`, this is `Class(0,1)`.

**Invariants.**
- C1: for every up shard, `r_i ≡ v_{s_i} (mod m_i)`.
- C2: `base ≤ s_i ≤ n` for every up shard.

Preservation:
- `sync` adds exactly `δ_{s_i+1}`.
- `truncate` checks C2.
- `rebuild` sets `s_i = n ≥ base`. It sets `r_i ≡ x`, and `x ≡ v_n (mod M_P)`. So C1 holds for the rebuilt shard iff `x ≡ v_n (mod m_i)`, which is guaranteed when `v_n ∈ [0,L)`, since then `x = v_n` by uniqueness in `[0, M_P) ⊇ [0,L)`. Rebuild is therefore correct *under the promise*. If the promise is violated silently, C1 can break. Obligation 4 states this exactly.

**Exact meaning of the outputs.**
- In every case, `x ≡ v_n (mod M_P)`.
- `Checked(x)` ⇒ `x = v_n mod M` and `x < L`.
- `RangeViolation` is reported with all shards up iff `v_n mod M ≥ L`.
- `Assumed(x)` ⇒ `x ≡ v_n (mod M_P)` and `x < L`. It equals `v_n` **if** `v_n ∈ [0,L)`.

None of these claims says `x = v_n` without the promise.

**Identity semantics.** The datum is an element of `ℤ/M`. Its integer meaning comes only from the promise. A shard's residue is meaningful only together with its sequence number `s_i`: two shards with equal residues but different `s_i` describe different moments.

**Failure semantics.**
- Shards fail independently (`lose`).
- The log suffix plus `k−1` shards suffice to rebuild one shard under the promise.
- Losing two shards makes the value unrecoverable beyond a residue class (`Class`).
- The coordinator never learns `v` except through `read`.

**Cost requirements.**
- `add` and `sync`: O(1).
- `read`: O(Σ lag) to bring shards forward plus O(k²) CRT arithmetic on numbers below `M`.
- Log space: O(n − base).

**What a faithful implementation must prove.**
1. C1 and C2 hold after every operation, given that `rebuild` happens only while `v_n ∈ [0,L)`. Without that, C1 holds for every shard not rebuilt during a violation.
2. CRT uniqueness: for pairwise coprime moduli, `x` exists and is unique in `[0, M_P)`.
3. The "exact meaning" statements above.
4. If `rebuild` succeeds while `v_n ∉ [0,L)`, the rebuilt residue may differ from `v_n mod m_i`. Exhibit or exclude the case for the given moduli.
5. A shard's mutations depend only on its own state and the log. No operation by one owner writes another owner's state.
6. Wraparound: `add` is addition in `ℤ` on the abstract truth and in `ℤ/m_i` on shards; the two agree mod `m_i`.

**Example run.** Moduli `(3,5,7)`, `L=15`. All shards start at `r=0`, `s=0`.

| # | operation | result / state |
|---|---|---|
| 1 | add(9); add(4) | log [9,4], n=2 |
| 2 | sync each shard twice | r = (13 mod 3, 13 mod 5, 13 mod 7) = (1,3,6), s=2 |
| 3 | read() | Checked(13) |
| 4 | add(−6); read() | ρ = (1−6 mod 3, 3−6 mod 5, 6−6 mod 7) = (1,2,0) → Checked(7) |
| 5 | truncate(2) | ok; log [−6], base=2 |
| 6 | lose(shard5); sync(shard3); sync(shard7) | shard3 r=1, s=3; shard7 r=0, s=3 |
| 7 | read() | P={3,7}: x≡1 (mod 3), x≡0 (mod 7), x∈[0,21) → 7 → Assumed(7) |
| 8 | rebuild(shard5); read() | r_5 = 7 mod 5 = 2, s=3; Checked(7) |
| 9 | add(20); sync all; read() | r = (21 mod 3, 22 mod 5, 20 mod 7) = (0,2,6) → x=27 ≥ 15 → Err(RangeViolation(27)) |
| 10 | lose(shard7); read() | P={3,5}: x≡0 (mod 3), x≡2 (mod 5) in [0,15) → 12 → Assumed(12) (the true v=27 breaks the promise undetectably; 27 mod 15 = 12) |

**Resemblance.** Residue number systems and redundant RNS (error detection); additive secret sharing; Chinese-remainder-based distributed counters. The specific combination is new: independently lagging owner-held residues, a truncatable delta log, and a promise-dependent rebuild with distinct `Checked` and `Assumed` outcomes.

**Flags.** Arithmetic in `ℤ/m`, not ℤ; a value that no component holds; correctness conditional on an application promise; detectability that depends on how many parts are available; composition of separately owned parts with independent failure.

---

## 4. Clock-Fed Vesting Ledger

**Intuition.** Quantities vest continuously over time. Time is not ambient: every operation carries the caller's `now`, and the ledger rejects regressions. Observers can be asked about any instant. The answer is tagged `Settled` (no future operation can change it) or `Provisional` (a future freeze could change it). All arithmetic is exact rational.

**State.**
- `τ ∈ ℚ`: the last accepted time, initially 0.
- `G : Id ⇀ Grant`, where a grant has `amount A ∈ ℚ>0`, `start s`, `cliff c`, `end e` with `s ≤ c ≤ e` and `s < e`, a creation time `created`, an optional freeze time `f`, and `withdrawn W ∈ ℚ≥0`.

**Definition.** For a grant `g` and time `t`, let `u = min(t, f)` if frozen, else `u = t`. Then:
`vested(g,t) = 0` if `u < c`, else `A · (min(u,e) − s) / (e − s)`.

**Operations.** Every mutating operation takes `t`. If `t < τ`, it returns `Err(ClockRegression)`. On **success** it sets `τ := t`. Failures change nothing, including `τ`.
- `grant(t, id, A, s, c, e) → ok | Err(Duplicate) | Err(BadSchedule)`: sets `created := t`, `W := 0`, not frozen. A backdated `s < t` is allowed.
- `withdraw(t, id, q) → ok | Err(Unknown) | Err(BadAmount) | Err(Insufficient(avail))`: requires `q > 0` and `W + q ≤ vested(id,t)`. Here `avail = vested(id,t) − W`. Sets `W := W + q`.
- `freeze(t, id) → clawback ∈ ℚ | Err(Unknown) | Err(AlreadyFrozen)`: sets `f := t` and returns `A − vested(id,t)`.

**Observers (pure; they do not move `τ`).**
- `vested_at(id, t) → (value, Settled|Provisional) | Err(Unknown) | Err(NotYetGranted)`: `NotYetGranted` if `t < created`. The tag is `Settled` iff `t ≤ τ` or the grant is frozen.
- `available(id) = vested(id, τ) − W`.

**Invariants.**
- V1: `0 ≤ W ≤ vested(g, τ) ≤ A` for every grant.
- V2: `vested(g, ·)` is non-decreasing.
- V3 (historical stability): once `vested_at(id,t)` has returned `(x, Settled)`, every later call with the same arguments returns `(x, Settled)`.

Preservation sketch:
- V2 holds because the formula is non-decreasing in `u`, and `u` is non-decreasing in `t`.
- V1: `withdraw` checks at the new `τ = t`. Advancing `τ` only raises `vested` (V2). `freeze` at `t = τ` leaves `vested(τ)` unchanged, since `min(τ,τ) = τ`, and caps the future at that value, which is still `≥ W`.
- V3: the only operation that changes `vested(g,·)` for an existing grant is `freeze(t')` with `t' ≥ τ`.
  - Case `t ≤ τ` (Settled because past): `t ≤ τ ≤ t'`, so `min(t,t') = t` and the value is unchanged.
  - Case frozen: there is no second freeze.
  - A grant created later cannot be observed before its `created` time, because that returns `NotYetGranted`. Since `created ≥ τ_old`, the instants that were `Settled` earlier still return `NotYetGranted`, both before and after.

  Correction recorded at self-check: without `created`, a later backdated grant would change earlier answers from `Err(Unknown)` to values.

**Identity semantics.** A grant is identified by its id. A *quantity* has no identity: withdrawn units are fungible. "The same instant" is equality in `ℚ`, so times are exact and there is no float jitter.

**Failure semantics.** Operations are atomic. A durable log of accepted operations must be replayed with its recorded times, never with replay-time clocks. Replaying with a new clock could produce `ClockRegression` or different vested amounts. Clock skew between callers shows up as an explicit `ClockRegression`, never as silent reordering.

**Cost requirements.**
- Every operation and observer is O(1) rational operations per grant.
- Numerators and denominators must stay polynomial in the input sizes. No unbounded growth: `vested` is computed from the inputs, not accumulated.

**What a faithful implementation must prove.**
1. V1 to V3.
2. Arithmetic is exact over ℚ. Any representation must be order-preserving and lossless.
3. Clock monotonicity: the sequence of `τ` values over successful operations is non-decreasing, and failed operations leave `τ` unchanged.
4. `freeze` clawback plus `vested(id, f)` equals `A`.
5. The `Settled` tag is sound (V3). The `Provisional` tag is not required to be tight: a provisional value may never actually change.

**Example run.**

| # | operation | result | τ after |
|---|---|---|---|
| 1 | grant(0, g, 1200, s=0, c=3, e=12) | ok | 0 |
| 2 | vested_at(g, 2) | (0, Provisional) | 0 |
| 3 | withdraw(2, g, 1) | Err(Insufficient(0)) | 0 |
| 4 | withdraw(3, g, 300) | ok (vested(3) = 1200·3/12 = 300) | 3 |
| 5 | withdraw(2, g, 1) | Err(ClockRegression) | 3 |
| 6 | vested_at(g, 11/2) | (550, Provisional) | 3 |
| 7 | freeze(7, g) | 500 (vested(7) = 700) | 7 |
| 8 | vested_at(g, 10) | (700, Settled) (frozen) | 7 |
| 9 | vested_at(g, 5) | (500, Settled) (5 ≤ τ) | 7 |
| 10 | withdraw(10, g, 400) | ok (700 − 300 = 400 available) | 10 |
| 11 | withdraw(11, g, 1/3) | Err(Insufficient(0)) | 10 |
| 12 | grant(10, h, 100, s=10, c=10, e=13) | ok | 10 |
| 13 | withdraw(11, h, 100/3) | ok (vested = 100·1/3) | 11 |
| 14 | available(h) | 0 | 11 |
| 15 | vested_at(h, 12) | (200/3, Provisional) | 11 |
| 16 | vested_at(h, 9) | Err(NotYetGranted) | 11 |

**Resemblance.** Equity vesting schedules; token-vesting contracts; temporal databases. The structural novelty is caller-fed monotone time, combined with stability-tagged observers at arbitrary instants and exact rational accrual.

**Flags.** Time as an explicit input; observers that vary without any mutation; a `Settled`/`Provisional` epistemic tag; exact rationals; failures that must not advance the clock.

---

## 5. Digest-Journaled Self-Auditing Map

**Intuition.** Values are written lazily to a device that may lose or tear recent writes. Each put durably journals only a *digest*, which is small. After a crash, the map cannot always restore lost values, but it can always tell the truth about every key: `Exact`, `Stale(n)` (n acknowledged writes behind) or `Lost`. Doubt is durable state that survives later checkpoints until a client resolves it.

**Model assumptions.** `h` is a digest function, assumed injective over the values that occur (a specification idealisation), with `h(⊥)` the digest of "absent".

**State.**
- Logical spec `Lg : Key ⇀ Value`: the last acknowledged value.
- Durable checkpoint: `dv : Key ⇀ Value` and digest table `dd(k) = h(dv(k))`.
- Durable journal `J`: the sequence of `(seq, key, digest)` since the checkpoint.
- Volatile write history `H(k)`: the values put to `k` since the checkpoint.
- Durable doubt registry `D : Key ⇀ {Stale(n), Lost}`.

**Operations.**
- `put(k, v)`: durably append `(seq, k, h(v))` to `J`, then buffer `v`, and acknowledge. Sets `Lg(k) := v` and deletes `D(k)`.
- `delete(k)` = `put(k, ⊥)`.
- `get(k) → (Value|None, Exact|Stale(n)|Lost)`:
  - If `k ∉ dom D`, return `(current value, Exact)`.
  - If `D(k) = Stale(n)`, return `(current value, Stale(n))`.
  - If `D(k) = Lost`, return `(None, Lost)`.
- `checkpoint()`: flush current values into `dv`/`dd`, clear `J` and `H`, and persist `D` unchanged.
- `acknowledge(k) → ok | Err(NotInDoubt) | Err(NothingToAcknowledge)`: for `Stale`, set `Lg(k) :=` the current value and delete `D(k)`. For `Lost`, return `NothingToAcknowledge`: garbage cannot be accepted, so only `put`/`delete` resolves it.
- `doubts() → D`.
- `crash(choice)`: for every `k` with non-empty `H(k)`, an adversary chooses the surviving durable value from `{dv(k)} ∪ H(k) ∪ {garbage}`, independently per key. `J`, `dd` and `D` survive intact. Keys with empty `H(k)` keep `dv(k)`.
- `recover()`: for each key `k` that occurs in `J`, let `d_0 = dd(k)` and let `d_1..d_m` be its journal digests in order. Let `x = h(survivor)`.
  - If `x = d_m`, the key is Exact (and `D(k)` is cleared).
  - Otherwise, if some `i < m` has `d_i = x`, take the largest such `i` and set `D(k) := Stale(m−i)`.
  - Otherwise set `D(k) := Lost`.

  Recovery ends with `checkpoint()`.

**Invariants.**
- A1 (honesty):
  - `get(k) = (v, Exact)` ⇒ `v = Lg(k)`.
  - `get(k) = (v, Stale(n))` ⇒ `v` is the value acknowledged by the n-th-from-last put to `k` that preceded the crash in which the doubt arose. Counting n = 0 as the last put, and the checkpoint value as position 0, `v` is the value at journal position `m−n`.
- A2: `J` contains an entry for every put since the last checkpoint, in order.

Sketch:
- Keys absent from `J` at crash time have had no puts since the checkpoint, so `dv(k) = Lg(k)`.
- For keys in `J`, injectivity of `h` makes a digest match identify the value. A repeated value matches its latest position. That is logically indistinguishable, because identity is by value.
- `checkpoint` and `put` maintain `D`, so a doubt is never silently lost.

**Identity semantics.** Writes are identified by value, through the digest. Two acknowledged writes of the same value at different times are the *same* for staleness purposes, which is why the largest matching `i` is used. Keys are identified by name.

**Failure semantics.**
- Per-key arbitrary loss with no cross-key ordering, plus torn (garbage) values.
- The journal and the doubt registry are synchronous and never lost. This is the model's trusted base.
- Recovery never invents values and never upgrades a doubt.
- Recovery is idempotent: running `recover` again after it has finished changes nothing, because `J` is empty.

**Cost requirements.**
- `put` writes O(|key| + |digest|) bytes synchronously, independent of `|v|`.
- `recover` is O(|J|).
- `checkpoint` is O(dirty keys + |D|).
- `get` is O(1) expected.

**What a faithful implementation must prove.**
1. A1 and A2 across any interleaving of puts, checkpoints, crashes (with any adversary choice) and recoveries.
2. Completeness: every key whose durable value differs from `Lg(k)` after recovery is in `D`.
3. Doubt persistence: `D(k)` is removed only by `put`, `delete` or `acknowledge` of `k`.
4. Recovery idempotence and interruptibility: a crash during `recover` followed by a new `recover` yields the same `D`. This requires the per-key classification to depend only on durable inputs.
5. The `put` cost bound is independent of value size.

**Example run.** Checkpoint C0: `dv = {a:"1", b:"2"}`.

| # | operation | result |
|---|---|---|
| 1 | put(a,"3"); put(a,"4"); put(b,"5"); put(c,"6") | J = [(1,a,h3),(2,a,h4),(3,b,h5),(4,c,h6)] |
| 2 | get(a) | ("4", Exact) |
| 3 | crash: a→"3", b→"5", c→garbage | |
| 4 | recover() | a: d=[h1,h3,h4], x=h3 → Stale(1); b: d=[h2,h5], x=h5 → Exact; c: d=[h(⊥),h6], garbage → Lost |
| 5 | get(a); get(b); get(c) | ("3", Stale(1)); ("5", Exact); (None, Lost) |
| 6 | doubts() | {a: Stale(1), c: Lost} |
| 7 | checkpoint(); crash (no survivors to choose); recover() | doubts() still {a: Stale(1), c: Lost} |
| 8 | acknowledge(c) | Err(NothingToAcknowledge) |
| 9 | acknowledge(a); put(c,"7") | ok; ok |
| 10 | get(a); get(c); doubts() | ("3", Exact); ("7", Exact); {} |

**Resemblance.** Write-ahead logging; checksummed journals; ZFS-style self-healing (without redundancy). The novelty is a digest-only intent journal, combined with a graded, durable, client-resolvable *doubt* observable instead of repair or rollback.

**Flags.** Failure outcome as an observable; honesty as the invariant instead of correctness; identity of writes by value; durable epistemic state; per-key adversarial crash model.

---

## 6. Tethered Overlay Map (composition of two owners)

**Intuition.** Owner B owns a base map, and owner O owns an overlay that customises it. Each overlay entry is *tethered* to the base version it was written against. When B changes a key underneath, the composite neither silently shadows B's new value nor silently drops O's override. It reports the key as `Orphaned` until O re-tethers or releases it. Neither owner can write the other's part.

**State.**
- Base (B): `bv : Key → ℕ`, a per-key version that starts at 0 for a never-written key and never decreases; `bval : Key ⇀ Value`, where absent means not present.
- Overlay (O): `ov : Key ⇀ (Value | Tombstone, tether ∈ ℕ)`.
- Availability flags `upB` and `upO`.

**Operations.**
- `B.put(k,v)`: `bv(k)++`; `bval(k) := v`.
- `B.delete(k) → ok | Err(NotFound)`: `bv(k)++` and remove `bval(k)`.
- `O.override(k, v, expect) → ok | Err(TetherMismatch(bv(k)))`: requires `expect = bv(k)`. Sets `ov(k) := (v, expect)`.
- `O.hide(k, expect)`: the same check; sets `ov(k) := (Tombstone, expect)`.
- `O.retether(k, expect) → ok | Err(NoOverlay) | Err(TetherMismatch(bv(k)))`: sets the tether to `expect`.
- `O.release(k) → ok | Err(NoOverlay)`: removes `ov(k)`.

**Observers.**
- `read(k)`:
  - `B` down: `Unverified(overlay value)` if `ov(k)` exists, else `Err(BaseUnavailable)`.
  - `O` down: `Err(OverlayUnavailable)`.
  - Both up:
    - If there is no `ov(k)`: `Base(bval(k))` if present, else `NotFound`.
    - If `ov(k) = (x, t)` and `t = bv(k)`: `Overridden(x)` if `x` is a value, `NotFound` if `x` is a Tombstone.
    - If `t < bv(k)`: `Orphaned{overlay: x, tether: t, base: bval(k) or Absent, base_version: bv(k)}`.
- `orphans() = { k : ov(k) = (_, t) ∧ t < bv(k) }`.
- `effective_keys() = { k : read(k) ∈ Base(_) ∪ Overridden(_) }`.

**Invariants.**
- T1: for every `ov(k) = (_, t)`, `t ≤ bv(k)`.
- T2 (no silent shadowing): `read(k)` returns `Overridden` only if the tether equals the current base version.
- T3 (ownership separation): B's operations do not modify `ov`, and O's operations do not modify `bv` or `bval`.

Preservation: O sets a tether only equal to the current `bv(k)`, and B only increases `bv`, so T1 holds. T2 holds by the definition of `read`. T3 holds by the operation signatures.

**Identity semantics.** A key's identity spans both owners. A base *value's* identity is `(k, bv(k))`. A delete followed by a re-put creates a new identity even if the value is equal, so ABA is visible. An overlay entry refers to a base identity, not to a base value.

**Failure semantics.** The two parts fail independently. With the base down, reads degrade to `Unverified`; with the overlay down, reads fail, because whether a key is overridden is unknown. Recovery of either part must preserve `bv` monotonicity. Restoring the base from an older backup that lowers `bv` could un-orphan entries and violate T1, so it must be forbidden or the versions must be re-based upward.

**Cost requirements.**
- `read` and all operations: O(1) expected.
- `orphans()`: O(|orphans|) output-sensitive, using an index maintained on `B.put`/`B.delete`. Scanning `ov` is not allowed.

**What a faithful implementation must prove.**
1. T1 to T3.
2. `read` is a total function of `(bv, bval, ov, upB, upO)`.
3. The `orphans()` index equals the set definition after every operation by either owner.
4. Any B update to a key with an overlay entry makes that key orphaned. There is no ABA blindness, even across delete and re-put.
5. Version monotonicity survives B's crash and recovery.

**Example run.** Both owners up; all keys start at version 0.

| # | operation | result |
|---|---|---|
| 1 | B.put(x,"red"); B.put(y,"blue") | bv(x)=1, bv(y)=1 |
| 2 | read(x) | Base("red") |
| 3 | O.override(x,"green",1); read(x) | ok; Overridden("green") |
| 4 | O.override(y,"pink",0) | Err(TetherMismatch(1)) |
| 5 | O.hide(z,0); read(z) | ok; NotFound |
| 6 | B.put(x,"crimson"); read(x) | bv(x)=2; Orphaned{overlay:"green", tether:1, base:"crimson", base_version:2} |
| 7 | orphans() | {x} |
| 8 | B.put(z,"gold"); read(z) | bv(z)=1; Orphaned{overlay:Tombstone, tether:0, base:"gold", base_version:1} |
| 9 | orphans() | {x, z} |
| 10 | O.retether(x,2); read(x); orphans() | ok; Overridden("green"); {z} |
| 11 | O.release(z); read(z) | ok; Base("gold") |
| 12 | effective_keys() | {x, y, z} |
| 13 | B.delete(y); read(y); effective_keys() | bv(y)=2; NotFound; {x, z} |

**Resemblance.** Union and overlay filesystems; copy-on-write layers; optimistic concurrency (expected version); vendor-branch patch queues. The novelty is a *persistent* tether, together with a third `Orphaned` read outcome that is not resolved automatically, across owner boundaries.

**Flags.** Composition with separate owners; a read outcome that is neither value nor absence; version identity versus value identity (ABA); independent partial availability.

---

## 7. Counter-Signed Twin Journals (composition of two owners)

**Intuition.** Two parties each own an append-only journal. A transaction is real only when both have claimed it with matching amounts. Each entry records how much of the *other* party's journal its author had seen. That watermark makes a party's voids honest ("I had not seen your counterpart") and makes finality a provable function of both journals, with no global clock or coordinator.

**State.**
- Journals `J_A` and `J_B`, each owned by its party, are append-only sequences indexed from 0.
- Entry kinds:
  - `Claim(n, q, seen)`: nonce `n`, amount `q ∈ ℤ∖{0}` signed from the author's perspective (positive means the author receives), and `seen ∈ ℕ`.
  - `Void(n, seen)`.
- For a party X with other party Y, `lastSeen_X` is the `seen` value of X's latest entry, or 0 if there is none.

**Append rules (X appends to `J_X`).**
- Every entry requires `lastSeen_X ≤ seen ≤ |J_Y|`. Violations: `Err(StaleView)` if `seen < lastSeen_X`; `Err(BadView)` if `seen > |J_Y|`.
- `Claim(n, q, seen)`: `Err(DuplicateNonce)` if `J_X` already has a Claim with nonce `n`.
- `Void(n, seen)`:
  - `Err(NoSuchClaim)` if X has no Claim `n`.
  - `Err(AlreadyVoid)` if X has already voided `n`.
  - `Err(SeenCounterpart)` if `J_Y[0..seen)` contains a Claim with nonce `n`.

**Observers (functions of the pair of journals).**
- `status(n)`. Let `a` and `b` be A's and B's Claims for `n`, if any.
  - `Unknown` if neither exists.
  - `Voided` if either existing claim has a Void.
  - `PendingA` or `PendingB` if exactly one exists and it is unvoided.
  - With both existing and unvoided: `Disputed(q_a, q_b)` if `q_a + q_b ≠ 0`, else `Settled(q_a)` (from A's perspective).
- `race(n)`: true iff `status = Voided` and both claims exist.
- `final(n)`: true iff `status(n) = Voided`, or both claims exist unvoided and `lastSeen_A > index_B(b)` and `lastSeen_B > index_A(a)`.
- `settled_balance_A = Σ q_a` over the Settled nonces.
- `consistency() → ok | Err(PeerRegressed(X))`: `PeerRegressed(X)` if some entry of `J_Y` has `seen > |J_X|`. This detects that X lost part of its own tail.

**Invariants.**
- W1: within each journal the `seen` values are non-decreasing and bounded by the other journal's length at append time.
- W2: each journal has at most one Claim and at most one Void per nonce, and every Void follows its Claim.
- W3 (finality is stable): if `final(n)` holds, then `status(n)` and `final(n)` never change under any later valid appends.

Proof sketch for W3:
- Voided: Voids are permanent, so the status stays Voided whatever claims appear.
- Final non-void: a new Claim `n` is rejected as `DuplicateNonce`. A Void by A needs `seen ≥ lastSeen_A > index_B(b)`, so the prefix contains `b`, giving `SeenCounterpart`. The same holds for B.
- Watermarks only grow, so the `final` condition persists.

**Identity semantics.** A transaction is identified by its nonce across two independently owned namespaces. An entry is identified by `(owner, index)`. "The same transaction" requires agreement from both owners, and neither alone can create it.

**Failure semantics.**
- Each party is responsible for its own journal's durability.
- Each party keeps a mirror of the other's prefix up to its `lastSeen`, so a party that lost its tail can restore up to the peer's watermark from the peer's mirror. Entries the peer never saw are unrecoverable, and the protocol treats them as never having existed: `PeerRegressed` is cleared once the restore reaches the peer's watermark.
- While one journal is unreachable, observers computed on the latest known prefix are *as-of* answers. Only `final` answers are safe to act on.

**Cost requirements.**
- Append: O(1) expected, with a nonce index per journal and the prefix check done by index comparison.
- `status` and `final`: O(1) expected.
- `settled_balance_A`: O(1) when maintained incrementally, with adjustments on Void.

**What a faithful implementation must prove.**
1. W1 to W3.
2. `status`, `race` and `final` are total functions of `(J_A, J_B)`.
3. Ownership: no operation of A writes `J_B`, and vice versa.
4. `settled_balance_A + settled_balance_B = 0`, where B's balance sums `q_b` over Settled nonces.
5. `consistency` detects exactly the tail losses that the peer had observed.
6. The incremental balance equals the definitional sum.

**Example run.**

| # | operation | result | notes |
|---|---|---|---|
| 1 | A: Claim(n1, +50, seen=0) | J_A[0] | status(n1)=PendingA |
| 2 | B: Claim(n1, −50, seen=1) | J_B[0] | status(n1)=Settled(50); final? lastSeen_A=0 > 0 false → no |
| 3 | B: Claim(n2, +20, seen=1) | J_B[1] | PendingB |
| 4 | A: Claim(n2, −25, seen=2) | J_A[1] | status(n2)=Disputed(−25, 20); final(n2): 2>1 yes, lastSeen_B=1>1 no → false; final(n1): 2>0 and 1>0 → true |
| 5 | A: Claim(n3, +10, seen=2) | J_A[2] | PendingA |
| 6 | B: Claim(n3, −10, seen=1) | J_B[2] | Settled(10) (B saw only J_A[0]) |
| 7 | A: Void(n3, seen=2) | J_A[3] | J_B[0..2) has no n3 → allowed; status(n3)=Voided, race(n3)=true, final(n3)=true |
| 8 | A: Void(n1, seen=3) | Err(SeenCounterpart) | J_B[0..3) contains n1 |
| 9 | A: Claim(n4, 5, seen=1) | Err(StaleView) | lastSeen_A=2 |
| 10 | B: Void(n2, seen=4) | Err(SeenCounterpart) | J_A[0..4) has n2 at index 1 |
| 11 | settled_balance_A | 50 | n1 only (n2 disputed, n3 voided) |
| 12 | consistency() | ok | max seen in J_B is 1 ≤ 4; in J_A it is 2 ≤ 3 |

**Resemblance.** Double-entry bookkeeping; bank reconciliation; vector clocks and watermarks; two-party contract channels. The novel elements are watermark-gated voids and a finality predicate that needs no coordinator and is provably stable.

**Flags.** Composition of separately owned append-only parts; identity by cross-owner agreement; knowledge (watermarks) as part of the state; stability theorems instead of state invariants; detection of a peer's amnesia.

---

## 8. Budget-Certified Range Counter

**Intuition.** A range-count query is paid for with an explicit work budget. With too little budget it returns a *certified interval* `[lo, hi]` that contains the true count, together with a continuation token. More budget gives a nested, tighter interval, and enough budget gives the exact answer. Cost is part of the semantics: the answer is a deterministic function of the state, the range and the budget.

**State.**
- Height `h ≥ 1` and key universe `[0, 2^h)`.
- A complete binary trie of node counts, `cnt(node)` = the multiset count of keys in the node's interval. A node at depth `d`, index `i`, covers `[i·2^{h−d}, (i+1)·2^{h−d})`.
- `version ∈ ℕ`.

**Operations.**
- `insert(k) → ok | Err(OutOfRange)`.
- `delete(k) → ok | Err(OutOfRange) | Err(Absent)`.

Each successful mutation updates the `h+1` counts on the path and increments `version`.

**Observers.**

`count(l, r, b) → (lo, hi, token?) | Err(BadRange)`, for the range `[l, r)` with `0 ≤ l ≤ r ≤ 2^h` and budget `b ∈ ℕ`. It runs this procedure:
1. Classify a node `x`:
   - *inside* if its interval is contained in `[l,r)`;
   - *disjoint* if the intersection is empty or `cnt(x) = 0`;
   - *partial* otherwise.
2. Initialise from the root: inside → `lo = cnt(root)` and `F = []`; disjoint → `lo = 0` and `F = []`; partial → `lo = 0` and `F = [root]`.
3. While `b > 0` and `F ≠ []`: remove the node of `F` with the smallest interval start (an *expansion*), set `b := b−1`, and classify both of its children. Inside children add their counts to `lo`, partial children join `F`, disjoint children are dropped.
4. Return `lo` and `hi = lo + Σ_{x∈F} cnt(x)`, plus `token = (version, F, lo)` if `F ≠ []`.

`resume(token, b) → (lo, hi, token?) | Err(StaleToken)`: `StaleToken` if `token.version ≠ version`. Otherwise it continues the loop from `(F, lo)`.

**Invariants and properties.**
- B1 (count consistency): `cnt(x) = cnt(left) + cnt(right)` for every internal node, and leaf counts equal the multiplicities.
- B2 (certification): `lo ≤ true count ≤ hi` at every step.
- B3 (refinement): the intervals for budgets `b ≤ b'` are nested.
- B4 (exactness bound): at most `2h − 1` expansions are ever performed, so `b ≥ 2h−1` gives `lo = hi`.
- B5 (resumption): `resume(token from count(l,r,b1), b2) = count(l,r,b1+b2)` while `version` is unchanged.

Sketches:
- B2: the true count equals `lo` plus the in-range count of the nodes in `F`, and each of those lies in `[0, cnt(x)]`.
- B3: an expansion moves the counts of inside children into `lo` and drops disjoint ones, so `lo` does not decrease and `hi` does not increase.
- B4: a partial node must contain `l` or `r−1` strictly inside its interval boundary-wise. Each depth has at most two such nodes and depth 0 has one, and leaves are never partial. That gives at most `1 + 2(h−1)` expansions.
- B5: the loop is deterministic, and the token carries all the loop state.

**Identity semantics.** Keys are integers with multiplicity; equal keys are indistinguishable. Query answers are identified by `(version, l, r, b)`. A token is bound to one version, so it identifies a computation, not data.

**Failure semantics.** A query has no side effects. A token from a changed version is refused (`StaleToken`); it is never silently continued against a different state. If a crash happens mid-mutation, recovery must re-establish B1, for example by recomputing the path counts from the leaves.

**Cost requirements.**
- `insert` and `delete`: O(h).
- Each expansion: O(1), plus O(log |F|) or O(1) for the min-start selection (`|F| ≤ 2`, so O(1)).
- `count` with budget `b`: O(min(b, 2h−1)).
- Token size: O(h) words. In fact `|F| ≤ 2`, so the token is O(1) nodes.
- An implementation that computes the exact answer and then fakes an interval violates nothing semantically, but it violates the cost requirement that work is O(b).

**What a faithful implementation must prove.**
1. B1 to B5.
2. Determinism: `count` is a function of `(trie counts, l, r, b)`.
3. `|F| ≤ 2` at all times.
4. The work performed is O(min(b, 2h−1)) node visits.
5. `StaleToken` is returned exactly when the version differs.

**Example run.** `h = 3`. Insert 1, 2, 2, 5, 6, 7.
- Leaves 0..7: `[0,1,2,0,0,1,1,1]`.
- Depth 2: `[0,2):1`, `[2,4):2`, `[4,6):1`, `[6,8):2`.
- Depth 1: `[0,4):3`, `[4,8):3`.
- Root: 6.
- Range `[1,6)`; the true count is 4 (keys 1, 2, 2, 5).

| # | query | trace | result |
|---|---|---|---|
| 1 | count(1,6,0) | F=[root], lo=0 | (0, 6, tok) |
| 2 | count(1,6,1) | expand root → [0,4) partial (3), [4,8) partial (3) | (0, 6, tok) |
| 3 | count(1,6,2) | expand [0,4) → [0,2) partial (1), [2,4) inside: lo=2; F=[[0,2),[4,8)] | (2, 6, tok₂) |
| 4 | count(1,6,3) | expand [0,2) → [0,1) disjoint, [1,2) inside: lo=3; F=[[4,8)] | (3, 6, tok) |
| 5 | count(1,6,4) | expand [4,8) → [4,6) inside: lo=4, [6,8) disjoint; F=[] | (4, 4) |
| 6 | resume(tok₂, 2) | same two expansions as rows 4 and 5 | (4, 4) |
| 7 | insert(3); resume(tok₂, 2) | version changed | Err(StaleToken) |
| 8 | count(1,6,4) | root 7; [0,4) count 4: [2,4) inside 3 → lo=3; [1,2) → 4; [4,6) → 5 | (5, 5) |
| 9 | count(3,3,0) | empty range: root disjoint | (0, 0) |
| 10 | count(5,2,1) | l > r | Err(BadRange) |

The exact answer took 4 expansions, within `2h−1 = 5`.

**Resemblance.** Segment trees and binary indexed tries; anytime algorithms; approximate range counting; paginated cursors. The novelty is a budget parameter that is part of a deterministic observer's signature, with certified nested intervals and version-bound resumable continuations.

**Flags.** Cost as semantics; observers indexed by a resource parameter; interval-valued answers; continuation tokens bound to state identity; a provable work bound.

---

## Consistency self-check (performed before sealing)

For each invention, I re-ran the example by hand against its own definition, checked every stated output, invariant and "always"/"equals" claim for contradictions, and confirmed that every observer is a function of the declared state.

**1. Deferred-Choice Bag.**
- Re-ran rows 1 to 17.
  - Row 7: the only worlds after row 5 are `{0→b,1→c}` and `{0→c,1→b}`. Both use `b`, so the answer is No, consistent with row 8's Contradiction for `c`; symmetrically, `c` is used in both worlds.
  - Row 10: `d` was inserted after both picks, so it is in no `C`: Yes.
  - Row 12: the min-rule tries `b` first, and the remaining `C(0)={c}` is feasible, so the result is `b`.
  - Row 13: the only world is `0→c`: No.
  - Row 14: `|E|−|T| = 2−1 = 1`.
- `size` was checked to be the same in every world (always `|E|−|T|`, because worlds are injective with domain `dom T`).
- `contains` was checked to be total with three mutually exclusive cases.
- Defect found and fixed: an earlier draft had invariant "I4: resolved elements are not in E", which `insert` contradicts after a resolve (re-insertion is allowed). I4 was dropped.
- Obligation 5 checked: collapsing a choice removes worlds, so "every world uses x" and "no world uses x" stay true. A Maybe can become definite; a definite answer cannot flip.

**2. Observer-Quotient Store.**
- Re-ran rows 1 to 16.
  - fold("OSLO") = "oslo".
  - ⌊31/10⌋ = ⌊38/10⌋ = 3, and ⌊52/10⌋ = 5.
  - Row 7: Ed differs from 0 by decade and from 1 by city, so New(2).
  - Row 10: the classes under city are {0,2} and {1}; the min survivor is 0.
  - Row 13: with O = ∅, {0,1} is one class.
  - Row 15: the chains are 1→0 and 2→0.
- Q2 (`fwd(h) < h`) holds because survivors are minima.
- The claim "register never splits" is consistent with Q1.
- Obligation 5 was worded "equivalent to the record the handle originally held under the current O". It was checked on row 15: record 2 (Ed, Oslo, 52) and record 0 are equivalent under O = ∅.

**3. CRT-Sharded Residue Counter.**
- Recomputed every residue:
  - 13 → (1,3,6).
  - −5 mod 3 = 1, −3 mod 5 = 2, 0 mod 7 = 0 → 7, which checks: 7 = (1,2,0).
  - The pair (3,7) solution in [0,21) is 7.
  - Rebuild: 7 mod 5 = 2.
  - 21 mod 3 = 0, 22 mod 5 = 2, 20 mod 7 = 6 → 27, which checks.
  - The pair (3,5) solution in [0,15) is 12.
- Defect found and fixed: an earlier draft claimed that "Checked(x) means x = v". That is false when `v ∉ [0, M)`: for example, v = 110 gives Checked(5). The outputs section now states only `x ≡ v (mod M_P)`, with equality conditional on the promise.
- C1 is stated as conditional for rebuilt shards (obligation 1), consistent with row 10, where the shard invariants still hold but the read is wrong. That is allowed by the `Assumed` semantics.
- `truncate` was checked to require only up shards, and the lost shard is rebuilt with `s = n ≥ base`.

**4. Clock-Fed Vesting Ledger.**
- Re-ran rows 1 to 16.
  - Row 3 fails, so τ stays 0, and row 4 at t = 3 is allowed.
  - Row 6: 1200·5.5/12 = 550, Provisional (5.5 > τ = 3, not frozen).
  - Row 7 clawback: 1200 − 700 = 500.
  - Row 9: min(5,7) = 5 → 500, Settled.
  - Row 11: the failure leaves τ = 10, so row 12 at t = 10 is allowed.
  - Row 13: 100·(11−10)/3 = 100/3.
  - Row 15: 200/3 with t = 12 > τ = 11, not frozen, so Provisional.
  - Row 16: 9 < created = 10, so NotYetGranted.
- Defect found and fixed: V3 originally failed because a backdated grant created later would change earlier `Err(Unknown)` answers. The `created` field and `NotYetGranted` were added.
- Obligation 4 checked: clawback + vested(f) = A (500 + 700 = 1200).

**5. Digest-Journaled Self-Auditing Map.**
- Re-ran rows 1 to 10.
  - a: digests [h1, h3, h4], survivor h3, largest i = 1, m = 2 → Stale(1). The value "3" is the value at position m − n = 1, which matches A1's definition.
  - b: the survivor equals the last write → Exact.
  - c: d0 = h(⊥) because c was absent at the checkpoint; garbage matches nothing → Lost.
  - Row 7: D persists through checkpoint and recovery.
  - Row 8: acknowledging a Lost key is refused, as specified.
- Checked that `get`'s output is a function of the state (current value, D). Checked that keys not in J are Exact, with `Lg = dv`.

**6. Tethered Overlay Map.**
- Re-ran rows 1 to 13.
  - z was never written, so `bv = 0` and hide with expect 0 succeeds.
  - Row 8: z gets bv = 1 > tether 0, so it is Orphaned with a Tombstone overlay.
  - Row 10: retether to 2 equals bv(x) = 2.
  - Row 12: x is Overridden, y is Base("blue"), z is Base("gold").
  - Row 13: y has bv = 2, no overlay, base absent → NotFound.
- T1 is consistent: no tether exceeds its version anywhere in the run.
- `read` is defined for every combination of availability and overlay state.

**7. Counter-Signed Twin Journals.**
- Re-ran rows 1 to 12.
  - The seen bounds hold at each append: row 2 seen = 1 ≤ |J_A| = 1; row 4 seen = 2 ≤ |J_B| = 2; row 6 seen = 1 ≥ lastSeen_B = 1 and ≤ 3.
  - Row 4: finality for n1 uses lastSeen_A = 2 > 0 and lastSeen_B = 1 > 0, so it is final. For n2: lastSeen_B = 1 is not > a-index 1, so it is not final.
  - Row 7: J_B[0..2) = {n1, n2}, so the void is allowed.
  - Row 8: J_B[0..3) contains n1, so the void is refused. This is consistent with W3, since n1 was already final.
  - Row 11: only n1 is Settled.
  - Row 12: the max seen values are within bounds.
- Obligation 4 checked: Settled requires q_a = −q_b, so the balances sum to 0 (50 + (−50) = 0).

**8. Budget-Certified Range Counter.**
- Recomputed the node counts from the leaves [0,1,2,0,0,1,1,1] and re-traced rows 1 to 10.
  - Every intermediate `lo ≤ 4 ≤ hi` holds.
  - The intervals are nested: (0,6) ⊇ (0,6) ⊇ (2,6) ⊇ (3,6) ⊇ (4,4).
  - Row 6 equals row 5 (B5: 2 + 2 = 4 expansions).
  - After insert(3): root 7, [0,4) = 4, [2,4) = 3 → (5,5), and the true count is 5 (keys 1, 2, 2, 3, 5).
  - An empty range is disjoint at the root.
- The B4 bound of 5 is not exceeded (4 used). `|F| ≤ 2` is confirmed throughout.
- The disjoint rule includes `cnt = 0`. That is consistent with B2, since such nodes contribute 0 to both bounds.

Result: every example output re-derived matched its definition. The four defects found (#1 I4, #3 overclaimed Checked, #4 V3 without `created`, and #2's handle-equivalence wording) were corrected in the text above before sealing.
