# Stage D result: P-A3, offset-addressed append-only log with retention truncation and key compaction

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §A3; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | `K_log` (τ = frozen, κ = opaque, ν = strict), **fixed-batch fragment only** |
| Lean | `Quintessence.Validation.PA3.Log` (written; watchdog check **killed** for low free RAM, so not certified); `PA1.MediumD` (checked) |
| **Outcome** | **Not accommodated (inherent).** `append(batch)` takes a batch of **any** length and must be atomic (all or none). FS-13 operations take tuples of atoms only (L-70; round-1 recurring limit 1), and A3's batch atomicity rules out splitting a batch into several operations: M-op allows one invocation per operation, and a client-side sequence of single appends is visible to readers and to crashes as a partial batch. Everything else in A3 is constructible on a fragment with batches of exactly one and exactly two records: offsets, `read(o, max)`, truncation, compaction with L2/L3/L4, consumer positions, and crash atomicity through FS-16. The fragment's run is written but **not certified**, because the watchdog killed its check (§6). The compaction and read cost bounds hold only for an unencoded segment/index design, and the block bounds only for an unproved incremental backend (as in P-A2 §5) |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of log-structured brokers was not removed. The construction uses only FS¹¹. No frozen file or existing file was changed. P-A3 was built on its own. It cites `PA1/MediumD.lean`, which is challenge-independent.

## 1. Subject (FS-13) and interpretation choices

**The literal subject `S_log`.**
- `τ = {Rec(o, k?, v?, τ), Next(n), Start(s), Cp(c), Pos(g, o)}`. There are no entities: a record's identity is its offset, an `Int`.
- `append(batch) → offsets`, where `batch` is a list of `(k, v)` pairs of any length. **This is not an FS-13 argument domain.**

The fragment `S_log^frag` replaces it with `append1(hk, k, del, v, τ)` and `append2(r₁, r₂, τ)`. The other operations are A3's:
- `read(o, max)`;
- `truncate_before(o)`;
- `compact(cp′, now)`;
- `commit_pos(g, o)`, with `pos(g)` as an observer.

`keymap` is an observer.

**Why there is no workaround.**
- A witness cannot carry the batch. `W_K(θ, F, arg)` is a function of the S-argument, and unverifiable content from a non-honest client would break FS-14 A2.
- A staged protocol (`stage(b, k, v)`, then `append_commit(b)`) is a different interface, which would bend the challenge, and it breaks "offsets returned by `append`".
- Encoding the batch in one `Str` would need parsing, and L₀ has no substring operations (L-12).

**Interpretation choices (fragment).**
1. **Time is an argument.** `τ` is passed to `append*` and `now` to `compact`. FS-13 has no ambient clock, and A3 does not say where `τ` comes from.
2. **Null key.** `hk = false`; its `k` is ignored. Tombstone: `del = true`.
3. **Delete retention `d` is a template constant** (`d = 10` in Lean). A3 makes it a parameter of the structure.
4. **`truncate_before` also sets `cp := max(cp, start′)`.** A3's `truncate_before` sets only `start`. When `o > cp`, that breaks A3's own invariant `start ≤ cp ≤ next`, and with it L4 (records in `[cp, start)` are gone). This is a **gap in A3's text**. The choice keeps the invariant and narrows nothing else.
5. **`compact(cp′)` with `cp′ ∉ [cp, next]` fails with `BadCleanerPoint`.** A3 states the range only as a precondition.
6. **"Never reassigned, even after crash" (L1) is read through α.** An offset assigned only in a state that a crash discarded was never released (D3, D4), and FS-16 D1 continues the committed sequence from the recovered state. A3's failure clause ("no offset returned to a client is reassigned") is met exactly.
7. **Compaction is atomic.** A3 allows partial compaction. All-or-nothing narrows the outcome set (G5 allows this).

## 2. Template `K_log` (fragment)

**Heads** (one MO1, frozen; missing counters read 0):
- `Nxt(n)` 7, `Sta(s)` 8, `Cpt(c)` 9;
- `Rec(o, hk, k, del, v, τ)` 10;
- `Pos(g, o)` 11.

**Programs**, all L₀ with no witnesses:
- **`append1`**: inserts `Rec(n, …)` and replaces `Nxt(n)` with `Nxt(n+1)`. Out `{n}`.
- **`append2`**: inserts `Rec(n, r₁)` and `Rec(n+1, r₂)` from one insertion query (FS-5.2(5) requires distinct `In` keys) and sets `Nxt(n+2)`. Out `[{n}, {n+1}]`. Offsets are `n + j` with `j ∈ {0, 1}`; both constants occur in the query, so they are in its local domain (R-DOM).
- **`truncate_before(o)`**: `start′ = max(start, min(o, next))`. It deletes `Rec` below `start′` and sets `Cpt := max(cp, start′)` (choice 4).
- **`compact(cp′, now)`** (guard `BadCleanerPoint`): for every record with `o < cp′`, it deletes the record when any of these holds:
  - it has a null key;
  - a later record with the same key exists;
  - it is a tombstone with no later record and `now − τ ≥ d`.

  All three conditions are evaluated on the pre-state, so they apply simultaneously. It then sets `Cpt := cp′`.
- **`commit_pos(g, o)`**: replaces `Pos(g, ·)`.

**Observers.**
- **`keymap()`**: the latest surviving keyed record per key, minus tombstones.
- **`read(o, max)`**: `{(−1, …, "oor", …)}` if `o > next`; otherwise the records with offset `≥ lo = max(o, start)` up to and including the `max`-th; `∅` if `max < 1`. Decoder `sort(0)`.

  **How L₀ expresses "the first `max`".** A count cannot be compared with an `Int` argument: counts are `Num`, and FS-1.3's `<` is false across sorts. A `Σ` whose value is bound to a variable fails whenever that value is not in the local domain (R-DOM). The template instead identifies the `max`-th record `x` by `max − 1 = Σ_{o₂}[1 : Rec(o₂) ∧ lo ≤ o₂ < x]`, an `Int` comparison against a **ground** term. This is a reusable pattern for "top-n" observers.
- **`bounds()`** returns `(start, cp, next)` and **`pos(g)`** the consumer position.

## 3. Obligations

### 3.1 FS-14 clauses for the fragment (τ = frozen, ν = strict, κ = opaque)

| Clause | Argument | Status |
|---|---|---|
| A0 | One meta-commit; `α(σ₀)` is the empty log | IA (`install_ok` written, uncertified) |
| A1 | `α` reads `V_K`; there are no entities, so equivariance is trivial | IA |
| A2 | Each program is one S-outcome; there are no witnesses | IA |
| A3 | Every S-success is admitted; `BadCleanerPoint` is the only failure | IA |
| A4 | `read`, `keymap`, `pos`, `bounds` equal S's observers | IA; run written, uncertified |
| A5 | No entities | — |

### 3.2 A3's obligations

| Obligation | Status |
|---|---|
| L1 offsets strictly increasing, never reused | IA: `Nxt` only increases, and truncation and compaction never lower it. Across crashes, choice 6 and FS-16 D1/D2 apply |
| L2 `keymap(compact(L)) = keymap(L)` | IA: a removed keyed record either has a later record of its key, which still exists (the latest record of a key is removed only as a tombstone, and then the key is absent in both maps), or is a tombstone with no later record, so the key is absent before and after. Null-key records do not affect `keymap`. Run: `compact1`, `compact_tomb` (uncertified) |
| L3 survivors keep offset and content | IA: compaction and truncation only delete `Rec` facts |
| L4 tail integrity at and above `cp` | IA: compaction touches only `o < cp′`, and truncation keeps `start ≤ cp` (choice 4) |
| Identity: a read at a removed offset returns the next surviving record | Run: `read(0, 1)` after compaction returns offset 2 (`compact1`, uncertified) |
| Consumer positions stay meaningful | IA (L1, L3); run: `pos(g) = 4`, and `read(4, ·)` after record 4's removal returns 5 (`tail_run`, uncertified) |
| Append cost: amortised O(batch) + O(1) blocks | E₀ O(batch) and facts O(batch). **Blocks: not expressible in FS-12; Θ(\|σ\|) with the proved backends** (P-A2 §5) |
| Compaction work O(compacted range); no rewrite of untouched ranges | **No rewrite**: `Δ` is exactly the removed records plus `Cpt`. **Work**: as encoded, the delete query scans every `Rec` fact, because `o < cp′` is a range and FS-12.7 has only hash indexes, and `laterSame` scans the key's records. So it costs O(\|L\| · max records per key). **Fails as encoded.** A bounded design [IA, not encoded]: segment ids with a chain from `cp`'s segment (ground TC start), `Lat(k, o)` for "a later record exists" in O(1), and a `Superseded` mark set at append time for keys whose survivor lies below `cp`, so that compaction does O(range + appends since the last compaction) work, amortisable to appends |

### 3.3 Persistence obligations (§0 and A3's failure semantics) against FS-16

| Obligation | How | Status |
|---|---|---|
| Medium D | D = FA-2's crash relation, barrier = FA-1 | **MC** (`PA1.MediumD.D_iff_crashSubset`) |
| D_T | Outside FA-2 | Open / informal (P-A2 §3.3) |
| Crash during append: prefix-by-offset, no holes, no partial batch, acknowledged appends kept | One append is one commit, so SC-1 gives all-or-nothing and D3 gives acknowledged-implies-durable. With FA-5 (one commit in flight), the recovered log is a prefix of the appended batches | IA from MC-T26(a), (f) (existing, on L0E) and `Persistence.crash_event`. No A3-specific crash instance was written (Lean work stopped) |
| Crash during compaction or truncation: `keymap` unchanged; survivors unchanged; partial application allowed | Atomic (choice 7); recovery gives pre- or post-state, and both satisfy L2/L3 | IA |
| `next′ ≥` every offset returned; none reassigned | D2/D4: a response is released only after its state is durable | IA (MC-T26(f), FS-16.7(3) pattern) |
| `start′`, `cp′` ∈ {pre-crash, in-flight} | Whole-state recovery (D1) to pre or post | IA |
| `L′` is a subsequence of `L_app`, with `P` batch-closed and `acked ⊆ P ⊆ requested` | As above, with seriality | IA |
| G3 assumptions | FA-1..FA-7; FA-4's unbounded address space and FA-5 are extra beyond D (P-A2 §3.3) | Declared |

## 4. Costs (fragment; FS-12, χ = coop; L-96: nc unvalidated)

**`append*`, `commit_pos`.** O(batch), with ground keys throughout.

**`truncate_before`.** It scans `Rec` for `o < start′`: O(\|L\|) as written, for the same range-index reason. A segment chain makes it O(removed) [IA].

**`read(o, max)`.** As written, each candidate record evaluates a `Σ` over the range, so the cost is O(\|L\|²). A3 states no read bound. With next-pointers between surviving records and a ground TC start at `lo`, the first `max` records cost O(max) [IA, not encoded]. The `Σ`-equals-ground-term trick would then be unnecessary.

**`compact`.** Polynomial as written; the bounded design is in §3.2.

**Storage.** Θ(surviving records).

**Blocks.** As in P-A2 §5.

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | **Fails for the literal subject**: batches of arbitrary length cannot be passed. Complete for the fragment |
| 2 | Identity preservation | Record identity = offset, stable across compaction, truncation and crash (IA) |
| 3 | Relationship preservation | Offset order and key association are stored; `keymap` is derived |
| 4 | Operational completeness | All operations except unbounded `append` |
| 5 | Semantic correctness | Fragment: IA; run written, uncertified |
| 6 | Invariant preservation | L1–L4 IA, with choice 4 closing a gap in A3 |
| 7 | Composability | Sealed frozen heads; consumer positions are ordinary facts |
| 8 | Computational complexity | Appends O(batch); compaction, truncation and read are polynomial as encoded, with the challenge's compaction bound only by an unencoded design |
| 9 | Storage complexity | Θ(surviving records); blocks per append Θ(\|σ\|) with the proved backends |
| 10 | Failure semantics | Batch atomicity and durability from FS-16 for every admissible backend (IA from the existing MC); D_T open |

## 6. Machine-checked artefacts

- **Checked:** `PA1/MediumD.lean` (D = FA-2): peak 232 MB, 3 s, 0 errors.
- **Not certified:** `formal/lean/Quintessence/Validation/PA3/Log.lean`. Two watchdog runs were made (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor; run through a copy that prints more error lines, with the same limits):
  1. The first stopped on parenthesis errors (peak 322 MB).
  2. The second, after the fixes, was **killed for `lowfree` (free RAM 5 101 MB) at a peak of 14 588 MB after 254 s**. It had reported no error up to then.

  As the brief requires, all Lean work was then stopped and only the markdown was finished. The file holds:
  - `install_ok`, `appends_out`, `keymap5`;
  - `compact1` (L2, L3, read at a removed offset), `compact_tomb` (tombstone retention, `BadCleanerPoint`);
  - `tail_run` (consumer position, truncation, `OffsetOutOfRange`, the next offset is 6 and never reused);
  - `allOk`, `log_reachable`.

  None of these is certified; each must be treated as unverified. The header of `Log.lean` says so.
- **Kernel cost.** The kill is evidence that this run style is too heavy. Each `decide +kernel` re-evaluates the whole history from `σ₀`, and the delete query of `compact` and the `Σ` in `read` are polynomial in the log. A re-check should split the file per theorem or shorten the history.
- No `sorry`, `admit`, `axiom` or `native_decide`. Nothing is `#guard`-only.

**Open:**
- unbounded batches (inherent);
- every fragment theorem;
- a crash instance for `append2`;
- the bounded compaction, truncation and read designs;
- a proved incremental backend;
- D_T;
- χ = nc.

## 7. What this says about the foundation

- **Positive.**
  - A log with stable offset identity, key compaction that provably preserves the key map (IA), retention by time, and consumer positions fits L₀ and the single-invocation discipline.
  - Batch atomicity, for any batch the interface could carry, is free from FS-2.8 and FS-16.
  - L₀ can express "the first `max` records" despite having no `Num`/`Int` conversion, by comparing a `Σ` with a ground term.
- **Negative.**
  - Structured arguments (L-70) again decide the outcome: the defining operation, an atomic batch append, cannot be passed in. This is the same limit as P-A1 and as C4, BI-2, BI-5 and BI-6 in round 1.
  - FS-12.7 provides only hash indexes, so range predicates (`o < cp′`, `o ≥ lo`) cost a scan. Every range-shaped bound needs hand-built chains whose maintenance has to be argued separately.
  - As in P-A1 and P-A2, the device-level bounds are outside FS-12, and the only proved backends rewrite the whole state.
  - A3's text has a gap (truncation past the cleaner point) that the construction closes by a choice.

> **Orchestrator verification (2026-12-14).** Re-checked one file at a time with `scripts/leancheck.ps1` (20 GB cap; stops when free RAM < 5 GB):
> - `PA3/Log.lean`: **not certified**. Stopped at the free-RAM floor by the agent's run (peak 14.6 GB); not re-run. Its facts remain unverified.
