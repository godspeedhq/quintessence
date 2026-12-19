# Round 5 blind inventions (sealed)

Eight invented structures. Conventions used by every item:

- **Machine model for cost bounds.** Word RAM: every integer, identifier, position, amount and key used below fits in one machine word, and a comparison, an arithmetic operation, or one array access costs O(1). Identifiers that the item says are "dense" are integers `0..N-1` or `1..N` and index arrays directly. "O(f)" means at most `c * f` primitive steps, where `c` is a constant independent of every parameter listed for that item.
- **Device model** (items V5-2, V5-3, V5-6 only). A device is an array of blocks. A block holds up to `B` records (`B` is a parameter of the item wherever it appears). A single block write is atomic: after a crash a block holds either its old or its new contents, never a mix. Corruption is not modelled except where the item says so. "Reads" and "writes" count whole-block device operations.
- **Return values.** Every operation returns a status. A refused operation (any status other than `OK`, `KEPT`, `REMINTED`, `PENDING`, `COMMITTED`, `FAILED` or a returned value) leaves the state unchanged, unless the item says otherwise.
- Bounded models for all eight items are in `inventions-v5-model.py` in this folder.

---

## V5-1 Gap-bounded coverage set

### Source
Invented. Motivating scenario: relay stations along a pipeline or rail line of length `L`. Each station covers radius `r`. Operators add, decommission and relocate stations, but the line must stay fully covered at every instant. A decommission that would open a hole is refused, not repaired later. The control room also needs to know at once how many stations are redundant, meaning they could be removed on their own.

### Definition
A coverage set over the integer segment `[0, L]` with radius `r` is a finite set `P` of integer positions that **covers** the segment. Here `cov(P)` holds iff:
1. `P` is nonempty;
2. `min P <= r`;
3. `max P >= L - r`;
4. any two consecutive elements `p < q` of `P` (with no element of `P` strictly between them) satisfy `q - p <= 2r`.

Parameters: `L >= 0` and `r >= 1`, both integers fixed at creation.

### State
- `L`, `r` (immutable).
- `P`, a set of integers in `[0, L]` with `cov(P)`.
- `red`, a cached integer (the redundant count, see Observers).

### Operations
- `create(L, r, P0)`: requires `cov(P0)` and `P0` within `[0, L]`; otherwise `REFUSED`.
- `add(x)`: if `x` is not in `[0, L]`, returns `OUT_OF_RANGE`. If `x` is in `P`, returns `DUP`. Otherwise sets `P := P ∪ {x}` and returns `OK`.
- `remove(x)`: if `x` is not in `P`, returns `ABSENT`. If `cov(P \ {x})` fails, returns `REFUSED`. Otherwise sets `P := P \ {x}` and returns `OK`.
- `move(x, y)`: the checks run in this order:
  1. `x` not in `P`: returns `ABSENT`;
  2. `y` not in `[0, L]`: returns `OUT_OF_RANGE`;
  3. `y` in `P`: returns `DUP` (this includes `y = x`);
  4. `cov((P \ {x}) ∪ {y})` fails: returns `REFUSED`;
  5. otherwise sets `P := (P \ {x}) ∪ {y}` atomically and returns `OK`.

### Observers
- `members()`: `P` in ascending order.
- `is_removable(x)`: true iff `x ∈ P` and `cov(P \ {x})`.
- `redundant_count()`: `|{x ∈ P : is_removable(x)}|`.
- `max_gap()`: the largest difference between consecutive elements of `P`, or `0` if `|P| = 1`.

### Invariants
- I1: `cov(P)` holds in every reachable state.
- I2: `red = redundant_count()` as defined above (the cache is exact).

### Identity semantics
Positions are values. A station has no identity apart from its position. `move(x, y)` does not carry any identity from `x` to `y`: the resulting state equals the state reached by any other route to the same `P`. Two coverage sets are equal iff they have the same `L`, `r` and `P`. The cache `red` is derived, not identity-bearing.

### Failure semantics
None (purely in-memory).

### Cost bounds
Parameters: `n = |P|`. `L` and `r` do not affect any bound (word-RAM arithmetic). No device.
- `add`, `remove`, `move`, `is_removable`: O(log n) worst case.
- `redundant_count`: O(1) worst case.
- `max_gap`: O(1) worst case.
- `members`: O(n).
- Space: O(n).

### Proof obligations
1. Every operation preserves I1.
2. `remove(x)` with `x ∈ P` returns `OK` iff `cov(P \ {x})`.
3. Locality lemma: for `x ∈ P`, `cov(P \ {x})` holds iff
   - `x` has both a predecessor `p` and a successor `q` in `P` with `q - p <= 2r`; or
   - `x = min P`, a successor `q` exists, and `q <= r`; or
   - `x = max P`, a predecessor `p` exists, and `p >= L - r`.

   (A singleton `P` is never removable.)
4. I2 is preserved by every operation, where the operation updates `red` by re-evaluating only the changed points and their old and new neighbours (at most 6 points per operation).
5. On every non-`OK` return the state (including `red`) is unchanged; `move` is atomic.
6. `move` is not decomposable: there exist states where `remove(x)` returns `REFUSED` but `move(x, y)` returns `OK`. A construction must not implement `move` as `remove` followed by `add`.
7. `add(x)` with `x` in range and not in `P` always returns `OK`.
8. `max_gap()` equals the maximum consecutive difference (0 for a singleton).

### Example run
`L = 10`, `r = 2`, `P0 = {1, 4, 6, 9}`. Gaps are 3, 2 and 3, all at most 4; `1 <= 2`; `9 >= 8`. So `red = 0`: no single point can be removed.

| Step | Result | `P` after | `red` after |
|---|---|---|---|
| `remove(4)` | `REFUSED` (gap 6 − 1 = 5 > 4) | unchanged | 0 |
| `add(5)` | `OK` | `{1,4,5,6,9}` | 3 (4, 5 and 6 are removable) |
| `remove(6)` | `OK` | `{1,4,5,9}` | 1 (only 4) |
| `move(9, 8)` | `OK` | `{1,4,5,8}` | |
| `remove(1)` | `REFUSED` (new min 4 > 2) | unchanged | |
| `move(1, 2)` | `OK` (PO-6 witness) | `{2,4,5,8}` | 2 (4 and 5) |

Final `max_gap() = 3`.

### Abstracted
- Real-valued positions.
- Two-dimensional coverage.
- Station capacity.
- Concurrent operators.
- Coverage by heterogeneous radii.

---

## V5-2 Rollback-evident stamped map

### Source
Invented. Motivating scenario: a configuration store on a single machine acknowledges writes before they are durable (for latency). It can therefore lose a suffix of acknowledged writes in a crash. Clients cache values and act on them. The store cannot prevent the loss, but it must make the loss **evident**. Every write and read hands out a stamp, and any client can later ask whether the history its stamp witnessed still exists, or was rolled back.

### Definition
A key-value map over a write log. Write identity is `(issuing epoch, seq)`. Sequence numbers restart from the durable point after each crash, so the same `seq` may name different writes in different epochs. A **stamp** `(e', s)` names "the first `s` writes of the history as it stood in epoch `e'`".

### State
- `e`: the current epoch, durable. Initially 0.
- `H`: the current history, a list of writes `(ie, seq, key, value)`. `seq` runs densely `1..|H|`. Write `j` has issuing epoch `ie ≤ e`.
- `sd`: the durable length, `0 ≤ sd ≤ |H|`. Writes `1..sd` are on the device.
- `F`: the fork table, durable. `F[e']` for each past epoch `e' < e` is the durable length at the crash that ended `e'`. Invariant: `|F| = e`.
- The current map, derived from `H`: for each key, the value of its last write in `H`.

### Operations
- `put(k, v)`: appends `(e, |H|+1, k, v)` to `H` and returns stamp `(e, |H|)` (after the append). No device write is required.
- `sync()`: `sd := |H|`.
- `flush(j)`, for `sd < j ≤ |H|`: `sd := j`. This models the device persisting a prefix on its own. It is environment-driven, not client-invoked.
- `crash()` (environment), followed by recovery. The effect, made visible atomically:
  1. append `F[e] := sd`;
  2. set `e := e + 1`;
  3. set `H := H[1..sd]`.

  Volatile writes are lost. The epoch bump and the fork-table append are one atomic durable record. Recovery is complete before any new operation is accepted.
- `get(k)`: returns `(value of k in H, or ⊥; stamp (e, |H|))`.

### Observers
`validate(stamp (e', s))` returns one of `DURABLE`, `VOLATILE`, `LOST` or `INVALID`:
- `INVALID` if `e' > e`, or if `e' = e` and `s > |H|`, or if `s < 0`;
- if `e' = e`: `DURABLE` if `s ≤ sd`, else `VOLATILE`;
- if `e' < e`: `DURABLE` if `s ≤ F[e']`, else `LOST`.

Other observers: `epoch()`, `durable_length()`, `get`.

### Invariants
- I1: `|F| = e`.
- I2: `0 ≤ sd ≤ |H|`.
- I3: `F` is nondecreasing, and `F[e-1] ≤ sd` when `e > 0`.
- I4: `seq` values in `H` are exactly `1..|H|`.
- I5 (evidence guarantee): for every stamp `σ = (e', s)` ever issued, let `W(σ)` be the list of write identities of the first `s` writes of `H` at issue time. Then at every later point:
  - `validate(σ) = LOST` iff `W(σ)` is not a prefix of the current `H` (by identity);
  - otherwise `validate(σ)` is `DURABLE` if `s ≤ sd` and `VOLATILE` if not.
- I6 (stability): once `validate(σ) = DURABLE` it stays `DURABLE` forever, and once it is `LOST` it stays `LOST` forever.
- I7: no issued stamp ever validates as `INVALID`.

### Identity semantics
- A write's identity is `(issuing epoch, seq)`, never its content. A lost write and a later write with equal key, value and `seq` are different writes, and a stamp that witnessed the lost one must validate `LOST` even if the content coincides.
- The map's observable equality is on `(e, H by identity, sd, F)`. Two stores with equal current maps but different `F` are different, because they validate stamps differently.

### Failure semantics
- Crash may occur between any two operations. Device assumptions:
  - the log device persists a **prefix** of appended records;
  - a torn final record is detected by a per-record checksum and discarded, so it does not count as persisted;
  - the fork-table record (which carries the epoch) is written in one atomic block write.
- After a crash and recovery:
  - (a) `H` equals exactly the durable prefix `H[1..sd]` from before the crash;
  - (b) I1–I7 hold;
  - (c) every stamp whose witnessed prefix extended past `sd` validates `LOST`.
- A crash during recovery, before the fork record is written, leaves the device as it was before recovery, so recovery reruns with the same result. A crash after the fork record is written finds the recovery already complete.
- No new write is acknowledged in epoch `e+1` before the fork record for `e` is durable.

### Cost bounds
Parameters:
- `B`: records per block (log records and fork records each fit one record slot);
- `K`: distinct keys in `H`;
- `m`: `|H| - sd` (volatile writes) at the time of `sync`;
- `N`: `sd` at crash time;
- `E`: `e`, the number of crashes so far.

Memory-resident state: the current map (O(K) words), `F` (E words) and the volatile tail (O(m) records). Nothing else is memory-resident.
- `put`: O(log K) steps, 0 device I/O.
- `get`: O(log K) steps, 0 device I/O.
- `validate`: O(1) steps, 0 device I/O.
- `sync`: at most `ceil(m / B) + 1` block writes.
- Recovery: at most `ceil(N / B) + 1` log block reads, `ceil(E / B) + 1` fork-table block reads, 1 block write, and O(N log K) steps.

### Proof obligations
1. Every operation and crash preserves I1–I4.
2. I5 holds for every issued stamp after every step.
3. I6 holds.
4. I7 holds.
5. After `crash()`, `H` equals the pre-crash durable prefix.
6. `get(k)` returns the value of the last write to `k` in the current `H`; no lost write is ever returned after the crash that lost it.
7. `validate` uses only `e`, `|H|`, `sd` and `F` (O(1) words read), with no history scan.

### Example run
| Step | Effect |
|---|---|
| `put(a,1)` | stamp `(0,1)` |
| `put(b,2)` | stamp `(0,2)` |
| `flush(1)` | `sd = 1` |
| `get(b)` | `(2, (0,2))` |
| `validate((0,1))` | `DURABLE` |
| `validate((0,2))` | `VOLATILE` |
| `crash()` | `F = [1]`, `e = 1`, `H = [(0,1,a,1)]` |
| `get(b)` | `⊥` |
| `put(b,3)` | stamp `(1,2)`: same seq 2, different write |
| `validate((0,2))` | `LOST` |
| `validate((0,1))` | `DURABLE` |
| `validate((1,2))` | `VOLATILE` |
| `sync()` | `validate((1,2)) = DURABLE` |
| `validate((2,0))` | `INVALID` |

### Abstracted
- Multiple clients and network delivery of stamps.
- Log truncation, checkpointing and compaction (the log grows without bound).
- Stamp forgery and authentication.
- Byte-level torn-write detection (assumed by checksum).
- Bounded `F` (it grows with the number of crashes).

---

## V5-3 Burn-on-open envelope store

### Source
Invented. Motivating scenario: one-time secret hand-off (recovery codes, one-time credentials) between services. The store holds sealed envelopes. Opening one returns its payload exactly once and destroys the payload in the same durable step. Auditors can see that an envelope exists, who opened it and when, and whether two envelopes hold the same secret (via fingerprints), all without opening it. Observation is split into **pure observers** and one **consuming observer**.

### Definition
A store of envelopes indexed by dense identifiers. `fp` is a fingerprint function on payloads, assumed injective on the payloads in use: a collision-resistant hash treated as injective. In the bounded model it is literally injective.

### State
- `t`: a logical clock. It increments by one at the start of every `seal`, `open` and `destroy` call.
- `next_id`: starts at 1.
- For each id `i` in `1..next_id-1`, a record `(payload_i ∈ Payload ∪ {⊥}, fp_i, status_i, info_i)`, where `status ∈ {SEALED, OPENED, DESTROYED}`.
  - `info` is `(t, reader)` for `OPENED`, `(t)` for `DESTROYED`, and `⊥` for `SEALED`.

### Operations
- `seal(p)`: allocates `i := next_id`, increments `next_id`, and stores `(p, fp(p), SEALED, ⊥)`. Returns `i`.
- `open(i, reader)` (consuming observer):
  - unknown `i`: returns `UNKNOWN`;
  - status `OPENED`: returns `ALREADY_OPENED(t0, r0)` with the `info` of the first open, and changes nothing;
  - status `DESTROYED`: returns `DESTROYED`;
  - status `SEALED`: in one atomic durable step, sets `payload := ⊥`, `status := OPENED` and `info := (t, reader)`. Only then does it return `PAYLOAD(p)`.
- `destroy(i)`: if `SEALED`, sets `payload := ⊥`, `status := DESTROYED` and `info := (t)`, and returns `OK`. Otherwise returns `NOT_SEALED` (or `UNKNOWN`) and changes nothing.

### Observers
These are pure: they never change state.
- `status(i)`;
- `opened_info(i)`;
- `fingerprint(i)`;
- `same_content(i, j)`: `fp_i = fp_j`;
- `count_by_status()`.

There is no pure observer that returns a payload.

### Invariants
- I1: identifiers `1..next_id-1` all exist, and none is ever reused or deleted.
- I2: `status` moves only along `SEALED → OPENED` or `SEALED → DESTROYED`; `OPENED` and `DESTROYED` are terminal, and their `info` never changes.
- I3 (burn): `payload_i = ⊥` iff `status_i ≠ SEALED`.
- I4: `fp_i` is fixed at seal time and never changes, whatever the status.
- I5: `same_content(i, j)` iff the payloads sealed into `i` and `j` were equal.
- I6 (at-most-once): over any run, including crashes, the number of `PAYLOAD` returns for any `i` is at most 1, and a returned payload equals the payload sealed into `i`.
- I7: if `i` ever returned `PAYLOAD`, then `status_i = OPENED`.

### Identity semantics
- Envelope identity is the id, not the content. Two envelopes with equal payloads are distinct, but `same_content` reports them as equal.
- Observational equality of two stores is equality of `(next_id, and for every i: fp_i, status_i, info_i, payload_i)`. By I3 the payloads of opened and destroyed envelopes are not part of the state at all. A store in which envelope 2 was opened is indistinguishable from one in which envelope 2 held a different payload with the same fingerprint and was opened at the same `(t, reader)`.

### Failure semantics
- Every operation's state change is one atomic durable block write, and the call returns only after that write.
- A crash may occur:
  - (a) before the write: no effect, and the call is not acknowledged. In particular a `seal` id allocated by an unacknowledged `seal` may be allocated again, because it was never observed;
  - (b) after the write and before the reply.
- For `open`, case (b) means the envelope is `OPENED` (with the intended reader recorded) but the payload was **never delivered**. The store must not redeliver it: a retry returns `ALREADY_OPENED`. Loss is preferred to duplication.
- After any crash, I1–I7 hold. No recovery action is needed beyond reading the record table.

### Cost bounds
Parameters: `N = next_id - 1` (number of envelopes). Payloads fit in one block (declared constant size). Memory-resident: the status/fingerprint/info table, O(N) words. Payloads are **not** memory-resident.
- `seal`: O(1) steps, 1 block write.
- `open` of a `SEALED` envelope: O(1) steps, 1 block read and 1 block write.
- `open` of a non-sealed envelope: O(1) steps, 0 I/O.
- `destroy`: O(1) steps, 1 block write.
- All pure observers: O(1) steps, 0 I/O.

### Proof obligations
1. I1–I5 hold in every reachable state.
2. I6 and I7 hold on every run, including runs that crash between the mark and the reply of `open` and runs that crash before the mark.
3. `open` on an `OPENED` envelope returns exactly the `(t, reader)` of its first open and changes nothing.
4. `destroy` on a terminal envelope changes nothing.
5. Pure observers do not change state.
6. A crash before the mark leaves the envelope `SEALED`, with payload intact.

### Example run
| Step | Effect |
|---|---|
| `seal(k1)` | 1 |
| `seal(k1)` | 2 |
| `seal(k2)` | 3 |
| `same_content(1,2)` | true |
| `same_content(1,3)` | false |
| `open(1, r1)` (t=4) | `PAYLOAD(k1)` |
| `open(1, r2)` (t=5) | `ALREADY_OPENED(4, r1)` |
| `open(2, r2)` (t=6) | crashes after the mark: nothing delivered |
| `open(2, r2)` (t=7) | `ALREADY_OPENED(6, r2)`; payload of 2 is `⊥` |
| `destroy(3)` | `OK` |
| `open(3, r1)` | `DESTROYED` |

### Abstracted
- Authentication of readers.
- Physical erasure on media with remanence (in-place overwrite is assumed to erase).
- Expiry of unopened envelopes.
- Fingerprint collisions.
- Multi-party (m-of-n) opening.

---

## V5-4 Refit-continuity assemblies

### Source
Invented. Motivating scenario: fleet maintenance (locomotives, aircraft engines, server chassis). An asset is a set of serialised parts in `k` slots. Parts are swapped during refits. Regulation says an asset keeps its identity (registration) only while enough of its **baseline** parts remain. A refit that drops below the threshold creates a new registered asset, linked to the old one. Recertification resets the baseline. Identity is thus decided by history (drift from the baseline), not by the current contents alone and not by the size of a single step.

### Definition
- Parameters: `k ≥ 1` (slots per asset) and `θ` with `0 ≤ θ < k` (tolerated drift).
- For slot tuples `x` and `y` of length `k`, `retained(x, y) = |{i : x[i] = y[i]}|`.

### State
- `assets`: id → `(status ∈ {LIVE, RETIRED}, slots: k-tuple of serials, base: k-tuple, pred: id or ⊥, succ: id or ⊥, chain: chain-id)`. Ids are dense, allocated `1, 2, …`.
- `chains`: chain-id → id of the LIVE member, or `⊥`.
- `loc`: serial → `SPARE`, `SCRAPPED`, or a LIVE asset id.
- `unseen`: serials not yet received.

### Operations
- `receive(s)`: `s ∈ unseen` → `loc[s] := SPARE`. Otherwise `REFUSED`.
- `commission(parts)`: requires `k` distinct serials, all `SPARE`. Mints a new id `a` with `slots = base = parts`, `pred = ⊥` and a fresh chain. Parts move to `a`. Returns `(OK, a)`.
- `refit(a, changes)`, where `changes` maps some slot indices to serials:
  - Requires `a` LIVE, valid indices, and replacement serials that are distinct and all `SPARE`. Otherwise `REFUSED`.
  - Empty `changes` returns `(KEPT, a)` with no change.
  - Let `cur'` be the slots after replacement. The removed parts become `SPARE`.
  - If `retained(cur', base_a) ≥ k − θ`: `slots_a := cur'`, and the call returns `(KEPT, a)`.
  - Otherwise:
    1. `a` becomes `RETIRED` and keeps its pre-refit `slots` as its final configuration;
    2. a new id `b` is minted with `slots = base = cur'`, `pred = a` and the same chain;
    3. `succ_a := b` and `chains[chain] := b`;
    4. the new parts move to `b`, and the call returns `(REMINTED, b)`.
- `certify(a)`: `a` LIVE → `base_a := slots_a`.
- `decommission(a)`: `a` LIVE → `RETIRED`, `succ = ⊥`, `chains[chain] := ⊥`, and all its parts become `SPARE`.
- `scrap(s)`: `SPARE` → `SCRAPPED` (terminal).

### Observers
- `current(a)`: for any id `a` ever minted, the LIVE end of `a`'s chain, or `⊥` if the chain ended in a decommission.
- `lineage(a)`: `[a, pred(a), pred(pred(a)), …]`.
- `slots(a)`, `base(a)`, `where(s)`, `retained_now(a)`.

### Invariants
- I1: every LIVE asset has `k` distinct serials. A serial is in at most one LIVE asset. `loc[s] = a` iff `s ∈ slots(a)` for LIVE `a`, and `SPARE` and `SCRAPPED` serials are in no LIVE asset.
- I2 (identity condition): every LIVE `a` has `retained(slots_a, base_a) ≥ k − θ`.
- I3:
  - `pred` and `succ` are mutually inverse;
  - `succ_a ≠ ⊥` implies `a` is RETIRED and `succ_a` is in the same chain;
  - each chain is a linear list in id order, with at most one LIVE member, which is its last;
  - ids are never reused.
- I4: `current(a)` equals the result of walking `succ` from `a` to the end, returning that end if it is LIVE and `⊥` otherwise.

### Identity semantics
- Asset identity is **not** a function of contents. Two assets with identical slots are distinct if they have different ids. The same id persists through any sequence of refits that keeps `retained ≥ k − θ` against the current baseline, even if, through intermediate `certify` calls, every original part has long been replaced.
- Identity breaks (a new id is minted) exactly when a refit makes the drift from the baseline exceed `θ`.
- The old id stays observable: as RETIRED, with its final configuration and `succ`, and through `current` it resolves to the successor.
- Part identity is the serial and is independent of assets.

### Failure semantics
None (purely in-memory).

### Cost bounds
Parameters: `k`; `c = |changes|`; `S` = number of serials ever received. Ids are dense (array-indexed); serials are arbitrary words, so `loc` is a balanced search tree over `S` entries.
- `refit` that returns `KEPT`: O(c · log S) steps, using `retained` maintained incrementally per slot.
- `refit` that returns `REMINTED`: O(k + c · log S) steps.
- `commission`: O(k log S).
- `certify`: O(k).
- `decommission`: O(k log S).
- `receive` and `scrap`: O(log S).
- `current`: O(1) (each id stores its chain, and the chain record stores the live id).
- `lineage(a)`: O(length of output).

### Proof obligations
1. I1–I4 hold in every reachable state.
2. `refit` returns `KEPT` iff `retained(cur', base) ≥ k − θ`; otherwise `REMINTED`.
3. On `REMINTED`, the new asset's `base` equals `cur'`, and the retired asset's `slots` are its pre-refit configuration.
4. Every removed part is `SPARE` after the refit.
5. `current` is O(1) and agrees with the chain walk (I4) after every operation, including a remint or decommission of a chain whose members were minted long ago.
6. `lineage` is strictly decreasing in id and has no repeats.

### Example run
`k = 3`, `θ = 1`.

| Step | Effect |
|---|---|
| `commission([10,11,12])` | `(OK, 1)` |
| `refit(1, {0:13})` | `cur' = (13,11,12)`, retained 2 ≥ 2: `(KEPT, 1)` |
| `refit(1, {1:14})` | `cur' = (13,14,12)`, retained 1 < 2: `(REMINTED, 2)`. Asset 1 RETIRED with final slots `(13,11,12)`; `current(1) = 2`; `lineage(2) = [2,1]`; 10 and 11 SPARE |
| `refit(2, {2:10})` | `(KEPT, 2)` (retained 2) |
| `certify(2)` | base `(13,14,10)` |
| `refit(2, {0:11})` | `(KEPT, 2)` |
| `decommission(2)` | `current(1) = ⊥` |

### Abstracted
- Slot-to-slot swaps within an asset.
- Empty slots.
- Part types and compatibility.
- Time-based recertification.
- Concurrency.
- Persistence.

---

## V5-5 Coupled lending token buckets (composition)

### Source
Invented. Motivating scenario: two teams each own an API rate-limit bucket. Team B publishes an offer letting team A borrow up to `β` tokens of B's unused capacity during bursts. Borrowed tokens that A spends are repaid automatically from A's future refill. B can lower the offer or recall unspent borrowed tokens at any time. Neither team can directly change the other's bucket. The coupling must never raise the combined rate above the sum of the two buckets.

### Definition
Three parts:
- bucket A, owned by owner OA;
- bucket B, owned by owner OB;
- a lending desk holding the loan state.

Operations are partitioned by owner:
- OA: `consume_A`, `borrow`, `return_unspent`;
- OB: `consume_B`, `set_offer`, `recall`;
- environment: `tick`.

Parameters: capacities `C_A, C_B ≥ 1` and refill rates `ρ_A, ρ_B ≥ 1` (tokens per tick), all integers.

### State
- `a ∈ [0, C_A]`: A's own tokens.
- `b ∈ [0, C_B]`: B's tokens.
- `h`: borrowed tokens held by A and not yet spent.
- `d`: A's outstanding debt (principal).
- `β`: B's current offer.
- Ghost counters for the guarantees:
  - `consA`, `consB`: tokens consumed;
  - `over`: tokens discarded by capacity caps;
  - `T`: ticks so far;
  - `β_lb`: `β` at the latest successful borrow.
- Initial state: `a = C_A`, `b = C_B`, `h = d = β = 0`.

### Operations
- `consume_A(n)`: if `1 ≤ n ≤ a + h`, takes `min(n, a)` from `a` and the rest from `h`, and returns `OK`. Otherwise `DENIED`.
- `borrow(m)`: if `m ≥ 1`, `d + m ≤ β` and `m ≤ b`, then `b −= m`, `h += m`, `d += m`, and returns `OK`. Otherwise `DENIED`.
- `return_unspent()`: `b := min(C_B, b + h)` (the excess goes to `over`), `d −= h`, `h := 0`.
- `consume_B(n)`: if `1 ≤ n ≤ b`, `b −= n` and returns `OK`. Otherwise `DENIED`.
- `set_offer(β')`: `β := β'`, with `β' ≥ 0`. Lowering the offer below `d` is allowed. It blocks further borrowing but claws back nothing.
- `recall()`: same effect as `return_unspent`, invoked by OB.
- `tick()`:
  1. `r := min(ρ_A, d − h)` (repayment of spent debt);
  2. `d −= r`;
  3. `a := min(C_A, a + ρ_A − r)`;
  4. `b := min(C_B, b + r + ρ_B)`.

  The excess from the caps goes to `over`, and `T += 1`.

### Observers
`a`, `b`, `h`, `d`, `β`, `spent_debt() = d − h`, and A's spendable total `a + h`.

### Invariants
- I1: `0 ≤ a ≤ C_A`, `0 ≤ b ≤ C_B`, `0 ≤ h ≤ d`.
- I2 (exposure): `d ≤ β_lb`. Debt only grows through a borrow checked against the offer then in force.
- I3 (conservation): `a + b + h + consA + consB + over = C_A + C_B + T · (ρ_A + ρ_B)`.
- I4 (aggregate rate): `consA + consB ≤ C_A + C_B + T · (ρ_A + ρ_B)` over the whole run from the initial state.

### Identity semantics
Tokens are fungible: no token has identity. The loan has no identity beyond `(h, d)`. The two buckets are distinct components with distinct owners, and the composite's state is the tuple of the three parts. Equality is componentwise.

### Failure semantics
None (purely in-memory).

### Ownership and composition
- Frame properties, binding on any construction:
  - (F1) no OB operation changes `a`;
  - (F2) no OA operation changes `β`;
  - (F3) `consume_A` does not change `b`;
  - (F4) `consume_B` does not change `h` or `d`;
  - (F5) the only OA operation that decreases `b` is `borrow`, and it does so only within B's published offer.
- **Registration requirement (c):** buckets A and B **must be separately registered**, installed as separate frozen extensions by different owners (OA and OB). The lending desk may be registered by either owner or a third party, but it may change B's state only in the ways F5 allows. A single construction that merely satisfies F1–F5 internally does **not** meet this item.

### Cost bounds
Every operation is O(1) steps. No parameter affects any bound (`C_A`, `C_B`, `ρ_A`, `ρ_B` and `β` are word-sized). No device.

### Proof obligations
1. I1–I4 hold in every reachable state.
2. `borrow(m)` returns `OK` iff `m ≥ 1`, `d + m ≤ β` and `m ≤ b`.
3. F1–F4 hold for every operation.
4. Repayment schedule: from any state with spent debt `s0 = d − h`, any run that contains only `tick`, `consume_B`, and `consume_A(n)` with `n ≤ a` (paid from own tokens), and that contains `t` ticks, ends with spent debt exactly `max(0, s0 − t · ρ_A)`.
5. `set_offer` never changes `a`, `b`, `h` or `d`.

### Example run
`C_A = 3`, `C_B = 4`, `ρ_A = ρ_B = 1`.

| Step | Result |
|---|---|
| `set_offer(2)` | |
| `consume_A(3)` | `a = 0` |
| `borrow(3)` | `DENIED` (3 > β) |
| `borrow(2)` | `(a,b,h,d) = (0,2,2,2)` |
| `consume_A(1)` | paid from `h`: `h = 1`, `d = 2` |
| `tick()` | `r = min(1, 2 − 1) = 1`, `d = 1`, `a = 0`, `b = min(4, 2 + 1 + 1) = 4`, `over = 0` |
| `recall()` | `b` stays 4 and `over = 1`; `h = d = 0` |

Check of I3: `0 + 4 + 0 + 4 + 0 + 1 = 3 + 4 + 1·2 = 9`.

### Abstracted
- Real time and fractional refill.
- Interest on loans.
- More than two buckets.
- Lending in both directions at once.
- Distributed placement of the buckets.

---

## V5-6 Cross-owner pinned catalog references (composition)

### Source
Invented. Motivating scenario: a parts or schema catalog owned by one team (Y) is referenced, at specific versions, by assembly documents owned by another team (X). Y may publish new versions, deprecate entries and retire old versions to free storage. Y must never retire a version an X document still references. Y also cannot forcibly remove X's references. X's two-store updates may crash halfway, so the protocol must leave no dangling reference: at worst a stale pin, which X can reconcile.

### Definition
Two separately owned durable stores:
- **Y store** (catalog):
  - entries `e` with `status ∈ {ACTIVE, DEPRECATED, RETIRED}`;
  - versions `1..latest_e`, each holding content or `⊥` (retired);
  - a **pin registry**: a set of triples `(d, e, v)`.
- **X store** (documents): documents `d`, each holding a set `refs(d)` of pairs `(e, v)`.

### State
`entries`, `pins` (Y store) and `docs` (X store), as above. Each store has its own atomic single-record writes. No write is atomic across stores.

### Operations
Y (catalog owner):
- `create_entry(e)`: creates version 1 with content, status ACTIVE.
- `publish(e)`: requires ACTIVE; adds version `latest+1`.
- `deprecate(e)`: ACTIVE → DEPRECATED.
- `retire_version(e, v)`: allowed iff all of the following hold; then sets content `:= ⊥`:
  - version `v` exists and is not retired;
  - no pin `(·, e, v)` exists;
  - not (`e` ACTIVE and `v = latest_e`).
- `retire_entry(e)`: allowed iff `e` is DEPRECATED and no pin `(·, e, ·)` exists. Sets `e` RETIRED and all contents `⊥`.

Capabilities that Y exposes only to X:
- `pin(d, e, v)`: succeeds iff `e` is ACTIVE and version `v` exists and is not retired. Adds `(d, e, v)`.
- `unpin(d, e, v)`.

X (document owner):
- `create_doc(d)`.
- `add_ref(d, e, v)`: requires `d` to exist and `(e, v) ∉ refs(d)`.
  1. Write 1: `pin(d, e, v)` in the Y store. If this is refused, `add_ref` returns `REFUSED`.
  2. Write 2: add `(e, v)` to `refs(d)` in the X store.
- `drop_ref(d, e, v)`:
  1. Write 1: remove `(e, v)` from `refs(d)` (X store).
  2. Write 2: `unpin(d, e, v)` (Y store).
- `delete_doc(d)`:
  1. Write 1: remove `d` and its refs (X store).
  2. Then one `unpin` per former ref (Y store).
- `reconcile()`: removes every pin `(d, e, v)` such that `d` does not exist or `(e, v) ∉ refs(d)`. Only X invokes it.

### Observers
- `resolve(d, e, v)`: the content of version `v` of `e`, for `(e, v) ∈ refs(d)`.
- `pin_count(e, v)`.
- `status(e)`.
- `refs(d)`.

### Invariants
These hold in every reachable state, including states right after a crash and before `reconcile`.
- I1 (no dangling reference): every `(e, v) ∈ refs(d)` resolves to content (not `⊥`).
- I2: `refs ⊆ pins`, as sets of triples `(d, e, v)`.
- I3: no pin is on a retired version.
- I4: the latest version of an ACTIVE entry is never retired.
- I5: if no X operation has been interrupted since the last complete `reconcile` (or since the start), then `pins = refs` exactly.
- I6 (ownership frame): no Y operation adds or removes pins. Pins change only through X's operations.

### Identity semantics
- A reference's identity is `(d, e, v)`. A pin is tagged with the document that holds it, so two documents referencing the same version hold two distinct pins.
- An entry version's identity is `(e, v)`. Versions are never renumbered.
- Retirement erases content but keeps the version number, which is never reused.

### Failure semantics
- Either store's process may crash between X's two writes of `add_ref` or `drop_ref`, or between any two unpins of `delete_doc`.
- The write ordering (pin before ref, unref before unpin) guarantees that a crash leaves at most **orphan pins** (pins without refs) and never a ref without a pin.
- Orphan pins can block Y's retirements until X runs `reconcile`. `reconcile` is idempotent and may itself be interrupted after removing any subset of the orphans.
- After any crash, I1–I4 and I6 hold. After a complete `reconcile` with no interrupted X operation since, I5 holds.

### Ownership and composition
**Registration requirement (c):** the catalog (Y store, including the pin registry and the pin/unpin capabilities) and the document store (X store) **must be separately registered**, installed as separate frozen extensions by different owners. X's only means of writing to Y's store are `pin` and `unpin`. Y has no operation that writes X's store or removes pins.

### Cost bounds
Parameters:
- `B`: records per block;
- `P`: total pins;
- `D`: number of documents;
- `R`: maximum refs per document, a declared constant such that a document fits in one block.

Memory-resident:
- the per-version pin counters and the entry status/latest table: O(number of versions + number of entries) words;
- the catalog's index from `(e, v)` to block address.

Version content and documents are not memory-resident.
- `add_ref`: O(1) steps, 1 Y block write and 1 X block write. The pin check uses memory-resident status.
- `drop_ref`: 1 X write and 1 Y write.
- `delete_doc(d)`: 1 X write and at most R Y writes.
- `retire_version` / `retire_entry`: O(1) pin check, and 1 write per retired version.
- `resolve`: 1 block read.
- `reconcile`: at most `D` document block reads, `ceil(P / B)` pin-registry block reads, at most `ceil(P / B)` block writes, and O(D + P log P) steps (R constant). The pin registry is stored packed, B pins per block.

### Proof obligations
1. I1–I4 and I6 hold after every step of every run, including runs interrupted between the two writes of `add_ref` and `drop_ref` and after any prefix of `delete_doc`'s unpins.
2. I5 holds.
3. `retire_version` and `retire_entry` are refused exactly when their preconditions fail.
4. `reconcile`, complete or partial, never removes a pin that has a matching ref.
5. No Y operation changes `pins`.

### Example run
| Step | Effect |
|---|---|
| `create_entry(e1)`, `create_doc(d1)` | |
| `add_ref(d1, e1, 1)` | |
| `publish(e1)` | version 2 |
| `retire_version(e1, 1)` | `REFUSED` (pinned) |
| `add_ref(d1, e1, 2)` | crashes after write 1: pin `(d1,e1,2)` exists, ref does not (orphan) |
| `deprecate(e1)` | |
| `retire_entry(e1)` | `REFUSED` (pins) |
| `reconcile()` | pins = `{(d1,e1,1)}` |
| `drop_ref(d1, e1, 1)` | |
| `retire_entry(e1)` | `OK` |

### Abstracted
- Concurrency between X's operations, which are sequential.
- Multiple document owners.
- Network partitions (calls either complete or crash).
- Authorisation of capabilities.
- Content storage layout.

---

## V5-7 Unit-marked co-owned register

### Source
Invented. Motivating scenario: a jointly owned asset record (a shared vehicle, a property title, a treasury setting) whose `S` ownership units are traded while change proposals are pending. Approvals are attached to **units**, not to people. A unit that is sold carries its approval marks to the buyer, who can revoke them. A share therefore can never be counted twice, and no snapshot of the cap table is needed.

### Definition
- Units `1..S` (fixed). Each unit is owned by exactly one holder.
- A register value `v`.
- Proposals `p = (proposer, expected, new, status)`, with `status ∈ {PENDING, COMMITTED, FAILED, WITHDRAWN}`.
- Each unit `u` carries a set `marks(u)` of proposal ids.
- `weight(p) = |{u : p ∈ marks(u)}|`.

### State
`owner: unit → holder`, `marks`, `props`, `v` and `next_pid`.

### Operations
- `transfer(h, u, g)`: requires `owner(u) = h` and `g ≠ h`. Sets `owner(u) := g`. `marks(u)` is unchanged: the marks travel with the unit.
- `propose(h, expected, new)`: requires `h` to hold at least one unit. Creates a `PENDING` proposal with a fresh id.
- `approve(h, p)`: requires `p` PENDING and `h` holding at least one unit. Adds `p` to `marks(u)` for every unit `h` holds. Then:
  - if `2 · weight(p) > S`: if `v = expected_p`, then `status := COMMITTED` and `v := new_p`; otherwise `status := FAILED`;
  - returns the resulting status.
- `revoke(h, p)`: requires `p` PENDING. Removes `p` from `marks(u)` for every unit `h` holds, including marks placed by earlier holders of those units.
- `withdraw(h, p)`: requires `p` PENDING and `h` its proposer. Sets `status := WITHDRAWN`.

### Observers
- `v`;
- `status(p)`;
- `weight(p)`;
- `units_of(h)`;
- `marks(u)`.

### Invariants
- I1: `0 ≤ weight(p) ≤ S`. A PENDING proposal has `2 · weight(p) ≤ S`.
- I2: terminal statuses (COMMITTED, FAILED, WITHDRAWN) are never left, and a terminal proposal's fields never change.
- I3: `v` equals `new` of the most recently committed proposal, or the initial value if none has committed.
- I4: `transfer` changes no proposal's weight.
- I5 (quorum intersection): for any two COMMITTED proposals `p` and `q`, some unit was marked for `p` at `p`'s commit and marked for `q` at `q`'s commit.
- I6: a proposal becomes terminal through `approve` only in a step where `2 · weight > S`, and it is COMMITTED in that step iff `v = expected` at that moment.

### Identity semantics
- Units have identity (they are numbered, not fungible). Approval belongs to the unit, not to whoever placed it.
- Holder identity matters only through current ownership.
- A proposal's identity is its id. Two proposals with equal fields are distinct.

### Failure semantics
None (purely in-memory).

### Cost bounds
Parameters:
- `S`: units;
- `u_h`: units held by `h`;
- `Q`: number of proposals.

Holders and units are dense (array-indexed). Each holder keeps a list of its units. `marks(u)` is a balanced set of proposal ids, giving O(log Q) per insert or delete.
- `transfer`: O(1), with an O(1)-removable unit list per holder.
- `approve`, `revoke`: O(u_h · log Q).
- `propose`, `withdraw`: O(1).
- `weight(p)`: O(1), using a per-proposal counter updated by approve and revoke.

### Proof obligations
1. I1–I6 hold on every run.
2. `approve` marks exactly the units `h` holds at that moment.
3. Weight changes only through `approve` (increase) and `revoke` (decrease).
4. A threshold crossing with a CAS mismatch yields FAILED and leaves `v` unchanged.

### Example run
`S = 5`, with `h1 = {1,2}`, `h2 = {3}`, `h3 = {4,5}`, and `v = 0`.

| Step | Result |
|---|---|
| `propose(h1, 0, 7)` | `p1` |
| `approve(h1, p1)` | weight 2, PENDING |
| `transfer(h1, 2, h2)` | weight still 2 |
| `approve(h2, p1)` | marks unit 3; weight 3; 6 > 5 and `v = 0`: COMMITTED, `v = 7` |
| `propose(h3, 0, 9)` | `p2` |
| `approve(h3, p2)` | weight 2, PENDING |
| `approve(h1, p2)` | weight 3; `v = 7 ≠ 0`: FAILED, `v` stays 7 |

### Abstracted
- Fractional units.
- Time limits on proposals.
- Delegation.
- Persistence.
- Authentication.

---

## V5-8 Lead-locked ascending bid book

### Source
Invented. Motivating scenario: an open ascending auction for a single lot. Every new bid must beat the standing bid by at least `δ`. Any bidder may withdraw a non-leading bid at any time. The **leading** bid is binding for `W` ticks after it took the lead, and may be withdrawn only after that, in which case the lead falls back to the next-highest standing bid. The design point is that these rules make the book a list sorted by placement time, so price, leader and retraction all run in O(1) worst case without a heap.

### Definition
Parameters: reserve `R`, increment `δ ≥ 1` and lock window `W ≥ 0`, all integers. Bidders are dense identifiers `0..M−1`.

### State
- `now`: the tick counter.
- `closed`: boolean.
- `winner`.
- An ordered list of active bids `(bidder, amount)`, in placement order, with at most one active bid per bidder.
- `led_since`: the tick at which the current leader took the lead, or `⊥` if the list is empty.

### Operations
- `place(x, amt)`:
  - closed: `CLOSED`;
  - with `need = R` if the list is empty, else `amount(leader) + δ`: if `amt < need`, returns `TOO_LOW`;
  - otherwise removes `x`'s existing bid, if any, appends `(x, amt)`, sets `led_since := now`, and returns `OK`.
- `retract(x)`:
  - closed: `CLOSED`;
  - `x` has no active bid: `ABSENT`;
  - `x` is the leader and `now − led_since < W`: `LOCKED`;
  - otherwise removes `x`'s bid. If `x` was the leader: `led_since := now` if the list is nonempty, else `⊥`. Returns `OK`.
- `tick()`: `now += 1`. Allowed after close.
- `close()`: closed: `CLOSED`. Otherwise `closed := true`, `winner := leader` (or `⊥`).

### Observers
- `leader()`: the last bid in the list.
- `price()`: the leader's amount, or `⊥`.
- `led_since()`.
- `bid_of(x)`.
- `winner()`.

### Invariants
- I1: list amounts strictly increase along placement order, and consecutive amounts differ by at least `δ`. The first amount is at least `R`.
- I2: the leader is the maximum-amount active bid and is the last in the list.
- I3: `led_since ≤ now` when the list is nonempty, and `⊥` when it is empty.
- I4: after `close`, every `place`, `retract` and `close` returns `CLOSED` and changes nothing.
- I5 (price monotonicity with one exception): `price()` decreases only in a step that is an `OK` retraction of the leader.

### Identity semantics
- A bidder's identity is persistent. A bid has no identity apart from `(bidder, amount)`.
- A raise by a bidder replaces its bid: the old bid ceases to exist, and the new one is a fresh bid at the end of the list.
- The leadership period is tied to the bid, not to the bidder. A leader that raises gets a new `led_since`.

### Failure semantics
None (purely in-memory).

### Cost bounds
Parameters: `M` (bidders) and `n` (active bids). No parameter appears in any bound; `R`, `δ`, `W` and amounts are word-sized. Space is O(M) for the per-bidder handle array plus O(n) for list nodes.
- `place`: O(1) worst case.
- `retract`: O(1) worst case.
- `tick`, `close`: O(1) worst case.
- `price`, `leader`, `led_since`, `bid_of`: O(1) worst case.

### Proof obligations
1. I1–I5 hold on every run.
2. `retract(x)` of an active bid returns `LOCKED` iff `x` is the leader and `now − led_since < W`.
3. A successful `place` makes the placer the leader with `led_since = now`.
4. `close` sets `winner` to the leader at that moment.
5. Every refused call leaves the state unchanged.
6. The O(1) bounds are achievable because of I1: no search for the maximum is ever needed. The construction must not depend on a priority queue.

### Example run
`R = 10`, `δ = 5`, `W = 2`.

| Step | Result |
|---|---|
| `place(x,10)` | `OK` |
| `place(y,12)` | `TOO_LOW` (needs 15) |
| `place(y,15)` | `OK` |
| `retract(y)` | `LOCKED` |
| `retract(x)` | `OK` (non-leader); price 15 |
| `place(z,20)` | `OK` |
| `place(y,25)` | `OK` (y's 15 is replaced); list `[z:20, y:25]` |
| `tick()`, `tick()` | `now = 2` |
| `retract(y)` | `OK` (2 − 0 ≥ 2); z leads with `led_since = 2`; price 20 |
| `retract(z)` | `LOCKED` |
| `close()` | winner z |
| `place(x,99)` | `CLOSED` |

### Abstracted
- Proxy (maximum) bidding.
- Multiple lots.
- Persistence.
- Payment.
- Ties (impossible since `δ ≥ 1`).

---

## Self-check

Model file: `inventions-v5-model.py`, in this folder. Run with `python inventions-v5-model.py`, or name items, e.g. `python inventions-v5-model.py V5-2`.

The model explores **every** operation sequence within the stated bounds by exhaustive DFS. It asserts:
- every listed invariant after every step;
- every transition obligation (refusal leaves the state unchanged, iff-conditions, frame properties) on every step.

For items V5-4 to V5-8, the DFS skips a state already explored with at least as much remaining depth. The state key includes every ghost variable, so the set of continuations is identical, and this is still exhaustive over all runs of at most the stated length.

### (a) Bounded model, per item

Each model is under 45 s; the whole file runs in about 175 s, well under 2 GB. Verdicts from the final run:

- **V5-1: PASS.**
  - Bounds: every covering state for `L ≤ 6` and `r ≤ 3`, with every `add`, `remove` and `move` over arguments in `[-1, L+1]` (40,715 single steps); and every 3-operation sequence from every covering initial state for `L ≤ 2`, `r ≤ 2` (604,194 runs).
  - Checked: I1, I2, PO-1, PO-2, PO-3 (`is_removable` against brute-force `cov`), PO-4 (the incremental `red` against brute force), PO-5, PO-7 and PO-8. A witness for PO-6 was found.
  - Why single steps cover all runs: every covering set is a legal initial state, so single steps from every state, including the cache, cover all reachable transitions within the `L` and `r` bounds.
- **V5-2: PASS.**
  - Bounds: all runs of at most 7 operations over `put(a,0)`, `put(a,1)`, `put(b,0)`, `sync`, `flush(j)` (every legal `j`), `crash`, `get(a)` and `get(b)` (1,305,860 states).
  - Checked: I1–I7, with I5 checked for every stamp issued so far against ghost witnessed-prefix identities, plus PO-5 and PO-6.
- **V5-3: PASS.**
  - Bounds: all runs of at most 5 operations, payloads `{x, y}`, at most 3 envelopes, readers `{r1, r2}`. Each `open` comes in three variants: complete, crash after mark, and crash before mark (334,090 states).
  - Checked: I1–I7 and PO-3, PO-4 and PO-6. For PO-5, the model has no state-changing code path in its observers.
- **V5-4: PASS.**
  - Bounds: `(k, θ, depth)` ∈ {(2,0,5), (2,1,5), (3,1,4), (3,2,4)}, spares `1..k+2` and one unseen serial; all `receive`, `scrap`, `commission`, `refit` (every subset of slots × every assignment of spares), `certify` and `decommission` (190,331 states).
  - Checked: I1–I4 and PO-2 to PO-6.
- **V5-5: PASS.**
  - Bounds: `C_A, C_B ∈ {1, 2}`, `ρ_A ∈ {1, 2}`, `ρ_B = 1`, `β ∈ {0, 1, 2}`, `n, m ∈ {1, 2}`; all runs of at most 8 operations (49,283 states).
  - Checked: I1–I4, PO-2, PO-3 (F1–F4), PO-5, and PO-4 by a 3-step lookahead from every reachable state.
- **V5-6: PASS.**
  - Bounds: (1 entry, 2 documents, at most 2 versions, at most 9 operations) and (2 entries, 1 document, at most 2 versions, at most 8 operations). Every X operation includes crash-between-writes variants, `delete_doc` crashes after every prefix of its unpins, and `reconcile` has full and partial variants (7,173 distinct states).
  - Checked: I1–I6 and PO-1 to PO-5.
- **V5-7: PASS.**
  - Bounds: S = 3 (at most 5 operations) and S = 4 (at most 4 operations); holders h1–h3, values {0, 1}, at most 2 proposals; all `transfer`, `propose`, `approve`, `revoke` and `withdraw` (53,361 states).
  - Checked: I1–I6 (I5 through ghost commit-time mark sets) and PO-2 to PO-4.
- **V5-8: PASS.**
  - Bounds: `(R, δ, W, depth)` ∈ {(1,1,1,5), (1,2,2,5), (2,1,0,4)}, bidders x, y, z, amounts 0..7 (13,691 states).
  - Checked: I1–I5 and PO-2 to PO-5. The implementation checked is the linked list without a priority queue, which is the basis for PO-6.

Not checkable by a bounded model (all cost bounds, for every item): asymptotic step counts and device I/O counts are not properties of finite runs of the abstract model. They are covered by (b).

The following are checked only within the bounds above, not for all parameter values:
- V5-1: PO-3 for all `L` and `r`. The local rule is checked against brute-force `cov` for `L ≤ 6` and `r ≤ 3`.
- V5-5: I4 over unbounded runs. It follows from I3, which is checked on every step.

The model refuted nothing in the final item texts. During development the model found errors in my own example arithmetic (V5-1 redundant counts; the V5-3 clock value). The examples were corrected; no guarantee needed repair.

### (b) Reference sketch per cost bound

**V5-1.**
- Keep `P` in a balanced BST with predecessor/successor links: `add`, `remove`, `move` and `is_removable` are O(log n).
- Keep the gap multiset in a second balanced BST with a cached maximum: each update changes at most 3 gaps, at O(log n) each, and `max_gap` is O(1) from the cache.
- `red` is updated by re-evaluating the local rule (PO-3) for at most 6 affected points, each O(1) given BST neighbour links: O(1) beyond the BST work.
- `L` and `r` enter only as word arithmetic.

**V5-2.**
- The map is a balanced BST over K keys: `put` and `get` are O(log K).
- `F` is an array indexed by epoch, so `validate` reads `F[e']`, `e`, `|H|` and `sd`: O(1).
- `sync` writes the volatile tail packed `B` per block, plus at most 1 rewrite of the partially filled last block: `ceil(m / B) + 1`.
- Recovery:
  - scan the fork-table blocks: `ceil(E / B) + 1` reads (the +1 covers a partially filled block);
  - scan the log until the first record that is invalid (bad checksum or epoch tag) or past the end: `ceil(N / B) + 1` reads;
  - rebuild the map: O(N log K);
  - append one fork record: 1 write.

**V5-3.**
- The status table is an array indexed by dense id: O(1).
- Each envelope's payload, status and info share one device block. `open` reads that block (1 read) and rewrites it with the payload zeroed and the status set (1 write). `seal` and `destroy` each write 1 block.
- The memory-resident table mirrors status, info and fingerprint, so pure observers do no I/O.

**V5-4.**
- Assets live in an array indexed by dense id. Each asset stores `slots`, `base`, and a per-slot "retained" bit with a retained counter.
- A refit with `c` changes updates `c` slots, bits and the counter (O(c)) and `c` entries of `loc`, a balanced tree over S serials (O(c log S)). The removed parts' `loc` entries are also O(c log S).
- A remint additionally copies `k` slots into the new asset and recomputes its bits: O(k).
- `current(a)` reads `chain(a)`, then `chains[chain]`: O(1). A remint or decommission updates one chain record: O(1).

**V5-5.** Each operation is a fixed number of word operations: O(1), with constants independent of `C_A`, `C_B`, `ρ_A`, `ρ_B` and `β`.

**V5-6.**
- `add_ref`: the pin check uses the memory-resident status table and version table (O(1)). It then writes 1 pin record (1 Y block) and 1 document block (1 X block), since a document has at most R refs and fits a block.
- Per-version pin counters (memory-resident, O(1) update) make the retire checks O(1). An entry-level counter of pins (sum over versions) supports `retire_entry`.
- `reconcile`: read all D documents (D reads) and insert their at most `D · R` refs into a balanced set. Every ref has a pin (I2), so `D · R`-many refs means at most P of them: O(D + P log P) steps. Scan the packed pin registry (`ceil(P / B)` reads) and test each pin against the set: O(P log P). Rewrite each registry block that contains an orphan (at most `ceil(P / B)` writes).
- `resolve`: index lookup in memory, then 1 content block read.

**V5-7.**
- Owner array indexed by dense unit id. Each holder has a doubly linked list of units, with each unit storing its node: `transfer` is O(1).
- `marks(u)` is a balanced set: `approve` and `revoke` touch `u_h` units at O(log Q) each.
- A per-proposal weight counter is incremented only when a mark is newly added and decremented only when a mark is actually removed, so `weight` is O(1).
- `propose` and `withdraw` are O(1).

**V5-8.**
- A doubly linked list in placement order, plus a per-bidder handle array of size M: `place` unlinks the old node via its handle (O(1)) and appends at the tail (O(1)).
- `retract` unlinks via the handle (O(1)). Leader promotion reads the new tail (O(1)).
- `price` and `leader` read the tail (O(1)).
- Correctness of tail = maximum follows from I1, which the model checks on all runs within its bounds.

### (c) Example re-runs
The `examples()` function in the model replays all eight example runs exactly as written above, asserting every stated intermediate result:

Result: `examples: PASS  all 8 example runs reproduced`.

### Verdict
Every self-check passed: (a) all eight bounded models pass on all runs within their stated bounds; (b) each cost bound has a reference sketch with constants independent of unnamed parameters; (c) all eight examples re-run as written.
