# Stage D result: P-B4, interrupted reclamation racing with snapshot creation and mutation, under space exhaustion

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §B4; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | P-A4's `K_cow` (A4, mandatory), N = 5 for the run; P-A2's `K_mv` (A2, mandatory), modelled |
| Lean | `Quintessence.Validation.PB4.Life` (checked: 0 errors, **peak 311 MB**, 3 s); `PB4.Vac` (checked: 0 errors, **peak 233 MB**, 2 s); `PB4.Run` (checked: 0 errors, **peak 336 MB**, 111 s; its scenario checks are **`#guard` only**) |
| **Outcome** | **Accommodated (informal).** B4's race is between `destroy(S_old)`, `snapshot → S_new` and mutations "at primitive-action granularity". In a serial implementation (FA-5; FS-16.4) it reduces to the **order of commits**: each operation is one commit, whose own device actions are covered by SC-1/SC-2. That is B4's permitted global serialisation, and it changes no per-operation cost. **Machine-checked for all histories**, on a lifespan model of the A4 representation (one dataset, snapshots): a surviving snapshot keeps exactly its blocks under every order of destroys, snapshots and writes (`chain_stable`), which covers `S_new` before or after `destroy` started; `destroy` frees exactly the blocks no other root references (`destroy_exact`); `NoSpace` changes nothing (`nospace`); `destroy` is admitted and allocates nothing at zero free space (`destroy_ok`, `destroy_sublist`); `used = \|⋃ reachable\|` with no reuse (`used_exact`, `ids_old_or_fresh`). Across crashes at every device action and interrupted recoveries, for **every** admissible backend and failure model: `b4_sys`, `b4_survive`, `b4_crash_snap`, `b4_crash_destroy`. A2's side (vacuum vs begin vs commit, any interleaving) is MC (`mv_stable`). On P-A4's **actual L₀ template**, all 12 commit orders were run from a zero-free state: C2/C3 and both snapshots' contents hold after every event, `NoSpace` fails atomically, and `destroy` succeeds at `used = N` freeing {32, 33} and never the shared 34 (**`#guard` only**). Informal: the template ↔ lifespan-model transport (P-A4's dead-list lemma), clones and rollback, and the device level. **The frozen spec does not guarantee B4's exhaustion clauses at the device level.** FA-4 assumes unbounded space, and D7/L-50 let an implementation fault any request, `destroy` included. Meeting them takes a backend with a reserved slot or log, plus an implementation policy of per-request (not store-wide) exhaustion faults |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control. The model's prior knowledge of ZFS dead lists, slop space and MVCC vacuum was not removed. The construction uses only FS¹¹, P-A4's and P-A2's templates and the candidate-neutral persistence model. No frozen file or existing file was changed. P-B4 was built on its own. `Run.lean` copies P-A4's template verbatim (Validation modules cannot import each other). It cites P-A2's construction, and P-B1's `cowT` and P-B3's footprint results, by name only.

## 1. Subject and the frozen failure model

**The subject.** It is A4's store (and A2's) in B4's initial configuration:
- a head `H₀`;
- `S_old`, sharing blocks with `H₀` and owning others alone;
- `f₀` free blocks.

Events: `destroy(S_old)`, `snapshot(H) → S_new`, and mutations that overwrite blocks shared by `S_old` and `S_new`, with free space driven to 0. All interleavings are taken at primitive-action granularity, with crashes (D, D_T) at every action, including during recovery.

**Each B4 element against the frozen spec:**

| B4 element | Expressible? | Frozen spec | Treatment |
|---|---|---|---|
| Interleaving of the three operations' primitive actions | **No** in a serial implementation: one commit in flight (FA-5), each operation one invocation, one commit (FS-2.8) | **Serialised** (FA-5; FS-16.4's serial implementation). Pipelining is MC-T27 (no system model) | The race becomes "every order of commits" plus "every crash point inside each commit". B4 accepts a global serialisation if A4's cost bounds still hold (§4) |
| Crash (D) at every action, interrupted recovery | Yes | Handled: SC-1/SC-2/SC-5/SC-6, D1–D6 | MC, generic (`b4_crash_snap`, `b4_crash_destroy`, `b4_sys`, `b4_survive`) |
| Crash (D_T) | Yes (`fmDT`, P-B1) | Handled by `cowT` (P-B1) | The B4 theorems are generic in `fm`. `cowT` on pool states needs `comap` (IA) |
| A4 pool exhaustion: `NoSpace` | Yes, at the **template level**: P-A4's pool counter `USED`, guard `NoSpace` | A failed commit changes nothing (FS-7; D5) | MC (`nospace`); `#guard` on the template |
| `destroy` completes at free = 0, within reserve `r` | Template level: yes (no space guard) | **Not guaranteed at the implementation level**: D7 allows a fault on any request; L-50 no availability | Template: MC (`destroy_ok`, `destroy_sublist`). Device: backend footprint (`cow_footprint`), IA |
| Device-level exhaustion (the medium's blocks) | **No** (FA-4: unbounded address space) | **Assumed away**; exhaustion is a D7 fault (per request or store-wide) | Backend + policy (§2.4) |
| A2 exhaustion | **No**: `K_mv` has no pool | Device level only (D7) | Argued (§2.3) |
| Space exactness `free = N − r − \|reachable\|` | Template level: yes (`USED`) | — | MC (`used_exact`); `#guard` (`noLeak` after every event) |

**Interpretation choices.**
1. **One dataset, no clones, no rollback.** B4's scenario names none of them. The lifespan model covers exactly that. Clones and rollback keep P-A4's informal dead-list argument.
2. **`destroy` is one commit.** This is P-A4 choice 9. There is no pending-free list, so "after completion of pending frees" is immediate. It narrows the outcome set: `S_old` is never half-destroyed (G5).
3. **Pool-level reserve `r = 0`.** `destroy` and `snapshot` allocate no pool block. Device-level reserve: §2.4.
4. **`NoSpace` is checked before freeing**, as in the template. A write that would fit only after freeing its own old path fails (P-A4 choice 4; narrowing).
5. **A2.** Snapshots are active transactions, the retention floor is `F`, and reclamation is `vacuum` at `h = min(starts ∪ {F})` (B4's own mapping). "Overwrites shared blocks" becomes a commit that closes the current version.

## 2. Construction

### 2.1 Lifespan model of `K_cow`'s representation (`PB4.Life`)

- **Blocks** are `⟨id, birth, death⟩`. Ids are minted Idents, `fresh` above `nxt`, never reused. `death = none` while the head references the block. A snapshot is its txg.
- **Trees:**
  - snapshot `t`'s tree is `{b | birth ≤ t < death}` (`live t`);
  - the head's tree is `{b | death = none}` (`inHead`).
- **Operations:**
  - **`write old k`:** `NoSpace` iff `used + k > N`, in which case nothing changes. Otherwise, at txg `g = now + 1`:
    - every head block in `old` dies at `g`;
    - one born after the latest snapshot (`boundary`) is freed instead (the template's `freeW`);
    - `k` fresh blocks are born at `g`.
  - **`snap`:** appends txg `now + 1`. No block is written.
  - **`destroy t`:** frees the blocks with `live t`, `birth > prev(t)` and not in `next(t)` (the next snapshot, else the head). This is the template's `freeSnap`, with `prev` = `maxBelow` and `next` = `minAbove`.
- **`Inv`:**
  - ids `< nxt` and distinct;
  - `1 ≤ birth ≤ now`;
  - `birth < death ≤ now`;
  - snapshots `≤ now` and distinct;
  - **no leak**: every block is in the head or in some snapshot.
- **Transport to the template (IA).** For a single dataset, the template's structural trees (root plus `KID` pointers) are exactly these lifespan sets. This is P-A4's dead-list lemma, restricted to one lineage. The `#guard` run (§2.2) checks the template against the same properties on B4's scenario.

### 2.2 The race on P-A4's L₀ template (`PB4.Run`, `#guard`)

**Initial state** (`N = 5`):
- `create` 30;
- `write(30,0,"a")` makes {31, 32};
- `write(30,1,"b")` makes {33, 34} and frees 31;
- `snapshot` creates `S_old` = 35;
- `write(30,0,"c")` makes {36, 37}.

`used = 5 = N`, so `f₀ = 0`. The head is {36, 37, 34}; `S_old` is {33, 32, 34}, sharing 34 and owning 32 and 33 alone (`uniqSem = 2`, and the template's `unique(35) = 2`).

**Events:**
- `D` = `destroy_snapshot(35)`;
- `S` = `snapshot(30,"new")`, creating 40;
- `W1` = `write(30,1,"d")`, which overwrites 34;
- `W2` = `write(30,0,"e")`.

**All 12 orders** of `D` and `S` in `W1 W2` were run. After every event the following hold:
- `noDangling` and `noLeak` (C2, C3, `USED = |⋃ reachable|`);
- `S_old`, while present, reads `a, b`;
- `S_new`, once present, reads the head's content at its creation;
- a failing event is a write failing `NoSpace`, with nothing changed.

At the end of every order:
- `S_old` is gone;
- the template's own `read` observer agrees on `S_new`;
- `NoSpace` failures per order: `[1,0,0,1,1,2,1,1,2,1,2,2]`;
- `D` at zero free space succeeds and frees exactly {32, 33}, whether `S_new` was taken before or after it. It never frees 34.

### 2.3 A2 (`PB4.Vac`)

- **The model:** one key's version chain in `K_mv` (`Old`/`Cur` facts).
- **Operations:**
  - `begin` (snapshot at `clock + 1`);
  - `write` (commit at `c = clock + 1`: close the current version, add `(x, c, ∞)`);
  - `vacuum` (drop `end ≤ h`, A2's rule);
  - `finish`;
  - `setFloor` (`F ≤ clock`, P-A2 choice 2).
- Keys are independent, so one key suffices (IA).
- **Results:**
  - `vacuum_asOf`: `as_of(t)` is preserved for `t ≥ h`;
  - `commit_asOf`: a commit does not change `as_of(t)` for `t < c`;
  - `mv_stable`: every active snapshot's reads are unchanged by **every** operation, in any order;
  - `fresh_snapshot_safe`: a snapshot begun after a vacuum is not affected by it (`h ≤ F ≤ clock < start`);
  - `vacuum_length`: vacuum never adds a version.
- P-A2's own `Vacuum.lean` was **not** checked in round 2. This model stands in for it and is not a check of that file.
- **A2 has no pool.** B4's "mutation that cannot allocate returns `NoSpace`" exists for A2 only at the device level, as a D7 fault. A per-request fault leaves the committed sequence unchanged (the commit is not run), which is the atomic-failure half. "The store remains usable" holds only if the implementation chooses per-request faults; D7 also permits a store-wide fault (IA, policy).

### 2.4 Device level (below the core)

- **The persistence model cannot express a full medium** (FA-4).
- **Shadow-root CoW.** `cow_footprint`: committing `n` pages writes only blocks `≤ 2n`. With capacity `C` pages, the format-time layout is `2C + 1` blocks, and the inactive slot (`C` blocks) is the declared device reserve. A reclamation commit (`destroy`, `vacuum`) has a post-state no larger than its pre-state, so it fits where the pre-state did. This needs an encoding whose size is monotone in the fact set (IA). Recovery writes nothing (P-B3 `cow_repair_nil`).
- **Incremental redo log** (P-B3's `predo`, admissible under FA-1/FA-2). The log area (`C` blocks) is the reserve. Recovery writes only blocks the recovered state owns (P-B3 `repair_bound`).
- **Refusing an oversized commit.** A commit whose encoded post-state exceeds `C` must be refused before any device write. FS-16.4 allows this ("writes nothing for failed commits"; a D7 per-request fault).
- **What the frozen spec guarantees here.** It does not *require* any of this: an FS-16-conforming implementation may fault `destroy` itself when space is short.

## 3. Obligations

### 3.1 B4's obligations

| Obligation | How | Status |
|---|---|---|
| Surviving snapshot content = content at creation (C1 / V2) | `chain_stable` (all histories); across crashes `b4_survive`; A2: `mv_stable` | **MC** (model); `#guard` (template, 12 orders) |
| Surviving head = head after a prefix of acked-or-in-flight mutations | D1–D3 for every admissible backend (`crash_event`, MC-T26); `sys_ack_durable` | **MC** (generic) |
| `S_new`: exists with the head's content if acked; if in flight, exists with that content or not at all | `b4_crash_snap` + `snap_content` | **MC** |
| `S_old`: exists with full content, or gone; never partial | `b4_crash_destroy` (one commit), `chain_stable` | **MC** |
| `destroy` never frees a block of `S_new`, created before **or** after `destroy` started | `not_freeD_of_live` / `snap_stable` (before); `snap_content` + `destroy` frees no head block (after); `chain_stable` (any order) | **MC** (model); `#guard` (template: freed = {32, 33} both ways) |
| A mutation that cannot allocate returns `NoSpace`, state unchanged; store usable | `nospace`; FS-7 failure, D5. A4 template guard. A2: device-level D7 per-request fault | **MC** (A4 model); `#guard` (template); IA (A2, policy) |
| `destroy` completes at free = 0, using only the reserve | Pool: `destroy_ok` (no space condition), `destroy_sublist` (allocates nothing), `r = 0`; device: `cow_footprint` + reserved slot | **MC** (pool); IA (device); **not guaranteed by FS-16** (D7, L-50) |
| Space exactness `free = N − r − \|reachable\|`; no leak, no double free, no reuse of a reachable block | `used_exact`, `Inv.noLeak`, `Inv.ids_nodup`, `ids_old_or_fresh`, `destroy_exact` | **MC** (model); `#guard` (template `noLeak` every state) |
| Free-space accounting across all interleavings and crash points | `inv_step` + `b4_sys` (every reached configuration, any crashes) | **MC** (model, generic backend) |
| Reserve sufficiency: declared `r`, every reclamation and recovery completes within it | Pool `r = 0` (MC). Device: `cow` slot / `predo` log area (P-B3 MC footprints) | MC (pool, footprints); IA (composition) |
| Global serialisation acceptable only if A4's cost bounds still hold | Serialisation adds no work to any operation (§4); A4's bounds keep P-A4's status | IA (inherits P-A4) |
| Crashes during recovery (depth 1; here any depth) | `Interrupted` in every crash theorem | **MC** |
| D_T | Theorems generic in `fm`; `cowT` (P-B1) | IA (`comap` not instantiated) |

### 3.2 FS-16 contract and failure assumptions

| Item | Finding | Status |
|---|---|---|
| D1–D6 for each B4 operation | One operation = one commit; `crash_event`, `sys_safe` | MC (generic) |
| FA-5 Seriality | Removes primitive-level interleaving of different operations. It is what makes the race a question about commit orders. A pipelined implementation (MC-T27) would have to meet D1–D7 directly; no model | Assumption (declared) |
| FA-4 | Unbounded address space. Device-level exhaustion is assumed away | Assumed away |
| D7 / L-50 | An exhausted implementation may fault `destroy` or go store-wide. **B4's "MUST complete" and "store remains usable" are availability claims, which FS-16 explicitly does not make** | Gap (frozen spec weaker than B4) |
| FA-1, FA-2 | Hypotheses of `cow`, `redo`, `predo` | Declared |
| FS-16.8 snapshots | Not used. A4's snapshots are ordinary facts (P-A4 §3.3) | — |

## 4. Costs

- **Serialisation.** Every operation keeps exactly its P-A4 cost. Serialisation adds no step to any of them, only waiting.
  - `snapshot`: O(1) E₀, no block.
  - `write`: `d + 1` blocks.
  - `destroy`: birth-pruned walk.

  **As encoded, the delete queries scan the pool** (P-A4 §3.2: O(P·(d + s²))). The birth-pruned bound needs P-A4's conjunct swap (IA, its kernel check ran out of memory). B4 inherits that status unchanged.
- **Device.** The proved backends `cow`/`redo` rewrite the whole state per commit (Θ(|σ|)), as in P-A2/P-A4. `predo` writes `2m + 7` actions for `m` changed pages. With a sorted fact encoding `m` can still be Θ(|σ|) (P-B3 §4).
- **Storage.**
  - Pool: `used = |⋃ reachable|` exactly.
  - Device: `2C + 1` blocks (`cow`) or `2C + 2` blocks (`predo`), for capacity `C`.
- **`#guard` run:** 48 invocations plus representation checks, in 111 s at 336 MB.

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Surviving snapshots keep every block (MC, all histories); A2 reads preserved (MC) |
| 2 | Identity preservation | Block ids minted, never reused (`ids_old_or_fresh`); snapshot txgs never reused |
| 3 | Relationship preservation | Sharing between `S_old`, `S_new` and the head respected by every free (`destroy_exact`, `write_frees_headonly`) |
| 4 | Operational completeness | `destroy`, `snapshot`, writes, `NoSpace`; A2's begin/commit/vacuum/finish/setFloor |
| 5 | Semantic correctness | C1, C4 exact (MC model); 12 orders on the template (`#guard`) |
| 6 | Invariant preservation | `Inv` (no leak, distinct ids, ordered lifespans) by every operation and in every reached crash configuration (MC) |
| 7 | Composability | Generic over every admissible backend and failure model (MC); A4 and A2 share the argument shape (horizon / boundary) |
| 8 | Computational complexity | Serialisation adds none; A4 delete queries pool-scan as encoded (inherited, IA fix) |
| 9 | Storage complexity | Pool exact (MC); device reserve = inactive slot (`cow`) or log area (`predo`) |
| 10 | Failure semantics | Crashes at every action plus interrupted recovery: MC (generic). Pool exhaustion: atomic `NoSpace`, `destroy` at zero free (MC). **Device exhaustion: assumed away by FA-4; `destroy`'s completion not guaranteed by FS-16 (D7, L-50)** |

## 6. Machine-checked artefacts

- **Checked** with the watchdog (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor), each file after its last edit:

  | File | Contents | Check |
  |---|---|---|
  | `PB4/Life.lean` | lifespan model, `Inv`, all-history theorems, crash theorems, `cow_footprint` | 0 errors, **peak 311 MB**, 3 s |
  | `PB4/Vac.lean` | A2 version-chain model; no imports | 0 errors, **peak 233 MB**, 2 s |
  | `PB4/Run.lean` | P-A4 template copy (`N = 5`) + the 12-order scenario, **`#guard` only** | 0 errors, **peak 336 MB**, 111 s |

- `#print axioms`:
  - `destroy_exact`, `used_exact`, `cow_footprint`, `vacuum_asOf`, `commit_asOf`, `mv_stable`, `fresh_snapshot_safe`: `propext`, `Quot.sound`;
  - `inv_step`, `snap_stable`, `chain_stable`, `snap_content`, `write_frees_headonly`, `nospace`, `destroy_ok`, `ids_old_or_fresh`, `b4_sys`, `b4_survive`, `b4_crash_snap`, `b4_crash_destroy`: also `Classical.choice`;
  - `vacuum_length`: `propext`.
- Imports: `Life` imports only `Quintessence.Persistence.ShadowRoot`. `Run` imports `Quintessence.C413.PersistE` (as P-A4's `Long.lean`). `Vac` imports nothing.
- No `sorry`, `admit`, `axiom` or `native_decide`.
- **`#guard`-only:** every scenario check in `Run.lean` (the template's transitions and observers on the 12 orders). These were not attempted in the kernel: P-A4 shows that kernel checks of `destroy_snapshot` steps on L0E exceed this machine's limits beyond `N = 4` (killed at 14.7 GB). The kernel-checked counterpart is the all-history model in `Life.lean`. No check was killed in this work.

**Open / informal:**
- template ↔ lifespan transport (dead-list lemma);
- clones and rollback;
- the `comap` transport (pool states to blocks, D_T via `cowT`);
- encoding-size monotonicity for reclamation commits;
- device-level exhaustion policy (per-request faults);
- A2 under exhaustion (no pool);
- A4's cost bounds (inherited).

## 7. What this says about the foundation

- **Positive.**
  - The reclamation/snapshot race, the core of B4, is solved by the foundation's structure. One operation is one commit (FS-2.8), there is one commit in flight (FA-5), and every commit is atomic and durable across crashes and nested recovery (FS-16). The race therefore reduces to commit orders. On those, P-A4's birth-time dead-list rules are safe for **all** histories (machine-checked on the lifespan model).
  - `NoSpace` is an ordinary FS-7 failure and changes nothing.
  - A2's horizon rule gives the same result for MVCC.
  - None of this needed a new primitive.
- **Negative (precise).**
  - B4's space-exhaustion clauses are **availability** requirements at the medium level: "`destroy` MUST complete at free = 0", "the store remains usable". The frozen spec disclaims them:
    - FA-4 assumes unbounded space;
    - D7 lets exhaustion fault any request or the whole store;
    - L-50 gives no availability.
  - They are met only by the template's logical pool (where `destroy` has no space guard), plus a backend with a format-time reserve (inactive slot or log area), plus an implementation that faults per request.
  - A2's template has no pool at all, so its "`NoSpace`" exists only as a device-level fault.
  - The primitive-level race is never exercised, because seriality excludes it. A pipelined implementation would need MC-T27, which has no model.
- **Suggested contract (for a future candidate, not applied).** Add to FS-16 a resource clause for backends:
  - a declared device reserve;
  - "a commit whose encoded post-state is no larger than its pre-state never faults for space";
  - "exhaustion faults are per request".

  Each is a property of `M` and the serial implementation that the persistence model could state once addresses are bounded.

> **Orchestrator-style note (per the P-B2 precedent).** What C-4.12 itself guarantees here is safety:
> - every surviving snapshot unchanged;
> - `S_new` and `S_old` all-or-nothing;
> - `NoSpace` atomic at the template level;
> - space accounting exact at the template level.
>
> These hold for every admissible backend and every crash schedule. The device-level exhaustion clauses depend on a **chosen backend** (`cow` with its reserved slot, or P-B3's new `predo` with its log area) and on an **implementation policy** (per-request faults, never refusing a shrinking commit). Neither is required by FS-16, which permits faulting `destroy` (D7, L-50).
