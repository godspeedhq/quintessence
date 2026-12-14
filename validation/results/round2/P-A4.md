# Stage D result: P-A4, copy-on-write block store with snapshots, writable clones, birth-time accounting and atomic transaction groups

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §A4; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | `K_cow` (τ = frozen, κ = opaque, ν = strict), one txg per mutating operation |
| Lean | `Quintessence.Validation.PA4.Tmpl`, `.Small1`, `.Small2`, `.Small3`, `.Long` (all checked, 0 errors; §6); `PA1.MediumD` (checked in P-A1) |
| **Outcome** | **Accommodated (informal).** Every operation, observer and invariant of A4 is constructed in L₀ with no new primitive: blocks are minted Idents with a birth txg, datasets and snapshots are root references to an immutable binary trie, `write` copies the root-to-leaf path, `snapshot`/`clone` write no block, and `destroy_snapshot`, `rollback`, `unique` and `diff` use birth-pruned transitive closure (the dead-list idea). Crash atomicity of a txg and of `destroy_snapshot` follows from FS-16 for every admissible backend. Machine-checked: each transition of a short history (kernel), the template's observers on it (kernel), C1–C5 and the freed sets on the representation (kernel) for a 13-step history whose transitions are `#guard`-checked, and the two crash obligations on instances. C1–C5 for all histories are IA. Caveats: the checked template's delete queries scan the pool (E₀), so the anti-serialization bound for `destroy_snapshot` holds only for a meaning-preserving conjunct swap that was run (`#guard`-equal states) but whose kernel check ran out of memory (IA). As in P-A2, the device-block bounds are not expressible in FS-12, and the only proved backends rewrite the whole state per commit; D_T is open; destroy is one commit (no pending-free list), which narrows the outcome set |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of ZFS (block pointers with birth txgs, dead lists, `zfs diff`) was not removed. The construction uses only FS¹¹. No frozen file or existing file was changed. P-A4 was built on its own; it cites `PA1/MediumD.lean`, which is challenge-independent.

## 1. Subject (FS-13) and interpretation choices

**The subject `S_cow`.** State: datasets (with names, head content, optional origin snapshot), snapshots `(id, dataset, txg)` with names and content, the pool (allocated blocks with birth and content), the current txg. Content of a dataset or snapshot: a total map `[0, M) → data` (unwritten = zero block, `""`). Operations, all with atom arguments (FS-13):
- `create(name) → ds`, `rename(x, name)` (added, choice 2);
- `write(ds, lbn, data)`; `read(x, lbn)` (observer);
- `snapshot(ds, name) → s`; `clone(s, name) → ds`;
- `destroy_snapshot(s)` (fails `HasDependents` if a clone has origin `s`); `destroy_dataset(ds)` (fails `HasDependents` if a snapshot of `ds` has a clone); `rollback(ds, s)` (fails `NotLatest` unless `s` is `ds`'s most recent snapshot);
- observers `diff(a, b)`, `referenced(x)`, `unique(x)`, `used()`.

**Interpretation choices.**
1. **One txg per mutating operation.** A4: "all mutations issued in a txg commit atomically". Which mutations share a txg is the system's choice in A4's witness designs, and A4 gives clients no operation to open or close a txg. A txg of several client operations would need a batch argument (L-70) or several invocations in one commit (M-op allows one), so the template's txg boundary is "after each operation". With it, every txg is one FS-2.8 commit, and "the current txg boundary" in `snapshot` is the state before the snapshot. Narrowing, allowed by G5.
2. **`create` and `rename` are added.** A4 has datasets and names but no creating or renaming operation; identity is an Ident, the name an `NM` fact, and `rename` changes only `NM`.
3. **Block identity** `(address, birth)`: each block is a freshly minted Ident with a `BIRTH` fact. Idents are never reused (FS-6), so "a reused address with a new birth is a different block" holds trivially.
4. **The pool counts every block of the trie** (internal nodes and leaves). `N` bounds `used`; `write` fails `NoSpace` if `used + d + 1 > N`, checked **before** the old path is freed (a write that would fit only after freeing fails; narrowing).
5. **Template constants** (FS-11.1): depth `d`, `M = 2^d`, pool size `N`. A4 makes them parameters of the structure; a template fixes them. The codes are written for any `d`; the runs use `d = 1`, `M = 2`, and `N = 4` (`Small*`) or `N = 10` (`Long`, `Tmpl`).
6. **The path is a verified witness** `WIT_0` (M-wit): the client supplies the dyadic ranges of the root-to-leaf path for `lbn`; the guard `pathOK` checks that they are exactly that path (`BadPath` otherwise, `Λ_w = {BadPath}`). Β₀ has no division, so the core cannot compute the ranges itself; it can check them with `+`, `−`, `<`.
7. **`unique(x)`.** For a snapshot: the blocks referenced by it and by nothing else (its tree, born after the previous snapshot's txg, not in the next snapshot's or the head's tree, and not shared with a clone of it). For a dataset head: its blocks born after its dead-list boundary (latest snapshot's txg, else its origin txg). C4 concerns `destroy_snapshot` "executed immediately", which is admitted only when `s` has no clones; then `unique(s)` and the freed set are given by the same predicate.
8. **`diff(a, b)`** is answered exactly for every pair of snapshots. When `a` is an ancestor of `b` (same dataset and not later, or `b`'s dataset descends by clones from a snapshot of `a`'s dataset taken at or after `a`), it walks only `b`'s blocks born after `txg(a)`; otherwise it compares the two trees fully. A4 defines `diff` only for the first case.
9. **Destroy and rollback are one commit each.** A4 allows `destroy_snapshot` to span txgs through a durable pending-free list. One commit makes the crash outcome "before or after", which is one of A4's allowed outcomes (narrowing; G5). No pending-free list exists, so C3 holds without draining.
10. **Counts through a counting table.** `USED := n + c − k` and the observers bind a count `k` only as a value of `CTR(0..N)` (installed once by `ctr_init`). R-DOM: a variable ranges over the local domain, and a number that occurs nowhere in the state is not in it.
11. **Failure labels** are FS-7 guard labels: `NoDataset`, `NoSnapshot`, `NoObject`, `Range`, `NoSpace`, `BadPath`, `HasDependents`, `NotLatest`. An unallocated Ident argument is the core's `forged`.

## 2. Template `K_cow`

**Heads** (one MO1, frozen; real Idents `7 + i` after installation, slot `5001 + i` in codes):
- `DS(ds)`, `NM(x, name)`, `ORG(ds, s)` (clone origin), `ROOT(x, r)` (root block of a head or snapshot), `SNAP(s, ds, txg)`;
- blocks: `BIRTH(b, g)`, `LO(b, lo)`, `HI(b, hi)` (range `[lo, hi)`), `KID(b, right, c)`, `DAT(b, data)`;
- counters (absent = 0): `TXG(g)`, `USED(n)`; `CTR(i)` for `i = 0..N`.

**Programs** (L₀; every mutating program also sets `TXG := g + 1`):
- `create`, `rename`, `snapshot` (mints `s`, `SNAP(s, ds, g+1)`, `ROOT(s, r)` = the head's root, shared), `clone` (mints `ds′`, `ORG(ds′, s)`, `ROOT(ds′, r)` = `s`'s root).
- `write(ds, lbn, data)`, witness = path ranges, `β = (1000, 0, 0)`: guards `NoDataset`, `Range`, `NoSpace`, `BadPath`; mints one block per range (`z_0(lo, hi)`), born `g + 1`; each new internal block points to the new child on the path and to the old block's other child (shared); replaces the head's `ROOT`; deletes the old path blocks born after the dead-list boundary (they are referenced by the head only) and sets `USED := n + (d+1) − k`.
- `destroy_snapshot(s)`: guards `NoSnapshot`, `HasDependents`; deletes `SNAP`, `NM`, `ROOT` of `s` and every fact of the blocks `freeSnap(s, ·)` selects: the birth-pruned walk of `s`'s tree above the previous snapshot's txg, minus the blocks of the next snapshot's (or the head's) tree.
- `destroy_dataset(ds)`: deletes the head, its snapshots, its names and origin, and its blocks born after its origin txg (blocks born before are its origin snapshot's).
- `rollback(ds, s)`: guards `NoDataset`, `NoSnapshot`, `NotLatest`; frees the head's blocks born after `txg(s)`, sets the head's root to `s`'s root.
- `ctr_init`: installs `CTR(0..N)` once.

**Observers** `read`, `diff`, `referenced`, `unique`, `used` (§1 choices 7, 8). Count-valued answers are bound through `CTR` (choice 10).

**Library** (L₀ formulas; one parameter selects slot or real heads): `walkAbove` (birth-pruned TC from a root: children are never born after their parents, so the walk stops at the first old block), `inTree` (TC directed by the block's range: O(d)), `leafAt`, `reachAll`, `originT`, `lastT` (dead-list boundary), `prevT`, `nextRoot`, `freeSnap`, and the counting forms `cntSnap`, `cntHead`, `cntW`, `cntD`, `cntR`, which bind the root, boundary and next root once, outside the `Σ`.

**Engineering note.** The counting forms bind the root, boundary and next root once, outside the `Σ` (the shape E₀ charges least). Two E₀-cheaper forms of the delete queries were written and run: binding the next root and boundary first, and listing the walk before the head atom. Each gave the same states (the `Long.lean` `#guard`s still passed), but each made the kernel check of `Small2.lean` run out of memory (killed at 14.6 GB), because the naive Lean evaluator tries every domain value for an outer variable before the walk. The checked template keeps the forms that the kernel can check; their E₀ cost is in §3.2 and §4.

## 3. Obligations

### 3.1 FS-14 clauses (τ = frozen, ν = strict, κ = opaque)

| Clause | Argument | Status |
|---|---|---|
| A0 | One meta-commit (register, `installOpS`, seals), then one `ctr_init`; `α` of the result is the empty pool | MC (`install_ok`, `rfl`; `ctr_ok`, `Small1.step0`) |
| A1 | `α` reads `V_K`; Idents (datasets, snapshots, blocks) are the S-entities; renaming them commutes with every formula (P-GEN) | IA |
| A2 | Each program is one S-outcome. The only witness is the path; `pathOK` admits exactly the one correct path, so every admitted witness gives S's outcome | IA; MC-inst (the transitions of `Small1`/`Small2`); `#guard` (`BadPath` on a wrong-lbn path and on an incomplete path, `Long`) |
| A3 | Every S-success is admitted with the honest witness; S-failures map to the labels of choice 11, checked in the order of the guards | IA; MC-inst (`Small2.step6_nospace`); `#guard` (`HasDependents` ×2, `NotLatest`, `Range`, `NoSpace`, `BadPath` ×2, `NoDataset`, `forged`, `Long`) |
| A4 | `read`, `diff`, `referenced`, `unique`, `used` equal S's observers | IA; MC-inst on the short history (`Small3`: 9 answers); `#guard` on the long one (22 answers) |
| A5 | Fresh Idents for datasets, snapshots and blocks; the allocator's choice is irrelevant up to renaming | IA |

### 3.2 A4's obligations

| Obligation | Argument | Status |
|---|---|---|
| C1 snapshot immutability | No program changes a block's facts; they are only created or deleted. A snapshot's `ROOT` is deleted only by its own destruction. A block is deleted only if `freeW`, `freeSnap`, `frD` or `frR` selects it, and the **dead-list lemma** (below) shows that none of these selects a block of a live snapshot's tree. Across crashes: §3.3 | IA. **MC on representation, long history**: snapshot 35 reads `a, b` in all 9 states of its life, through writes to its dataset, a clone and writes to the clone, another snapshot, a destroy, a rollback and the clone's destruction (`Long.c1_snapshot35`); short history across a crash (`Small2.write_crash_all`) |
| C2 no dangling | The same lemma: no deleted block is reachable from a surviving root | IA; MC on representation, every state of both histories (`Long.c2_c3`, `Small2.c1_c2_c3`) |
| C3 no leak, `used = \|⋃ reachable\|` | Each program's `USED` update counts exactly the set it deletes (same predicate), and the freed set is exactly the blocks that lose their last reference | IA; MC on representation, every state (`Long.c2_c3`, `Small2.c1_c2_c3`) |
| C4 accounting exactness | `unique(s)` and `destroy_snapshot(s)`'s deletion use the same `freeSnap` predicate (choice 7) | IA; **MC-inst on the template's observer**: `unique(33) = 2` (`Small3.uniq33`), `used` 4 → 2 (`Small3.used4`, `used5`), freed = {31, 32} (`Small2.c4_and_costs`); MC on representation for 41, 35 (`Long.c4_freed`) |
| C5 clone independence | `write` changes only its dataset's `ROOT` and adds new blocks; frees only head-only blocks | IA; MC on representation (`Long.c5_clone`) |
| Exact `diff`, `unique`, `referenced` | Choices 7, 8 | IA; MC-inst (`Small3`); `#guard` (`Long`) |
| `snapshot`, `clone` write O(1) blocks | They write `SNAP`/`DS`, `NM`, `ORG`, `ROOT`, `TXG`; no block | MC-inst (`Small1.snapshot_no_blocks`; `Long.write_snapshot_blocks`: allocated set unchanged by 2 snapshots and 1 clone) |
| One-lbn write: O(depth) new blocks | `d + 1` minted blocks, each 5 facts | MC-inst (`Small2.c4_and_costs`, `Long.write_snapshot_blocks`: exactly 2 new blocks per write for `d = 1`) |
| `destroy_snapshot`, `diff` work ∝ blocks born between the txgs (+ O(depth) each), not dataset size | E₀ (FS-12.7): the TC rule charges a walk from a ground start `Fwd_all` over the **filtered** edge relation, so `walkAbove` costs O(B) for B blocks born after the boundary; each candidate then costs an `inTree` check of O(d) (both ends ground: `min(Fwd_until, Bwd_until)`). Extra terms: `prevT`/`nextRoot` scan the dataset's snapshot facts, O(s²) for `s` snapshots of the dataset, once in the counting forms. `diff` and `unique` (observers) and the `USED` counts meet the bound as encoded. **The delete queries do not, as encoded**: each is `R(x, …) ∧ fr(x)`, which E₀ (FS-12.7 (C)) charges as a scan of the head (every allocated block) with `fr` per row, so `destroy_snapshot` costs O(P·(d + s²)) for P allocated blocks in the pool. Swapping the conjuncts (`fr(x) ∧ R(x, …)`, same meaning) gives O(B·(d + s²)); that form was written and its interpreted run was unchanged, but its kernel check of `Small2.lean` was killed (§6), so the checked template keeps the scan | **Fails as encoded (pool scan in deletes); met by a conjunct swap [IA]**. Cost arguments are not machine-checked: L0E is a naive evaluator and no E₀ cost was computed in Lean |
| C1–C5 over all operation sequences and crash points | | IA (above; §3.3); instances MC |

**Dead-list lemma** (IA). Let `s` be a snapshot of `ds` with txg `t`, and `p` the txg of the previous snapshot of `ds` (or `ds`'s origin txg, or −1). (a) Every block of `s`'s tree born at or before `p` is in the previous snapshot's tree (or in the origin snapshot's), because a head's tree loses a block only by `write`, `rollback` or destruction, and `rollback` only restores the latest snapshot's tree. (b) A block of `s`'s tree born after `p` that is not in the next snapshot's (or the head's) tree is in no other tree: not in an earlier snapshot (born too late), not in a later one or the head (trees after the next one descend from the next one's by the same operations), and not in a clone of another snapshot (a clone of an earlier snapshot shares only blocks born at or before its txg; a clone of a later one shares only that snapshot's blocks). The only remaining sharer is a clone of `s` itself, which blocks the destroy (`HasDependents`). So `freeSnap` selects exactly "referenced only by `s`". The `write` (`freeW`: old path blocks born after `lastT`), `rollback` (head blocks born after `txg(s)`) and `destroy_dataset` (own blocks born after the origin txg) cases are the same argument with the head in place of `s`.

### 3.3 Persistence obligations (§0 and A4's failure semantics) against FS-16

| Obligation | How | Status |
|---|---|---|
| Medium D | D = FA-2's crash relation, barrier = FA-1 | MC (`PA1.MediumD.D_iff_crashSubset`) |
| D_T | Outside FA-2 | Open / informal (P-A2 §3.3) |
| Crash during txg `g`: committed(g−1) or committed(g), the latter only if g's commit point became durable; nothing partial visible | One txg is one commit: SC-1 (all-or-nothing) and D2/D3 | **MC-inst** (`Small2.write_crash_all`: crash during `write(30, 0, "b")`, every backend with `Correct fm M`, every crash point, any interrupted recoveries: the pool is the txg-3 or txg-4 state; committed(4) if the crash came at or after the acknowledgement; snapshot 33 reads `"a"` in both). General: IA from MC-T26 and `Persistence.crash_event` |
| Crash during `destroy_snapshot`: the snapshot exists with full content, or it does not and its uniquely owned blocks are free (or on a drained pending-free list) | One commit (choice 9) | **MC-inst** (`Small2.destroy_crash_all`: `SNAP` present, reads `"a"`, C3 holds; or `SNAP` absent, blocks 31 and 32 free, C3 holds) |
| Post-recovery state satisfies C1–C5 | Recovery gives a committed state (D1), and committed states satisfy C1–C5 (§3.2) | IA; MC-inst on the instances above |
| G3 assumptions | FA-1..FA-7; FA-4's unbounded address space and FA-5 are extra beyond D (P-A2 §3.3) | Declared |

FS-16.8's "snapshots" are backend history reads, which are not claimed. A4's snapshots are ordinary facts in the logical state, so FS-16.8 does not apply to them.

## 4. Costs (FS-12, χ = coop; L-96: nc unvalidated)

- **`snapshot`, `clone`, `create`, `rename`.** O(1) E₀ (ground lookups on `ROOT`, `TXG`; ground inserts); no block written (MC-inst).
- **`write`.** `d + 1` new blocks, `5(d+1) + 3` facts inserted. E₀: `pathOK` enumerates the witness (O(d²) pairs; written as `¬∃(WIT ∧ ¬…)` so that it does not enumerate the domain), the old path is a TC from the ground root directed by the witness ranges (O(d)), and the dead-list boundary `lastT` is O(s²). Without the deletes: O(d² + d·s²); the deletes add the head scan above.
- **`destroy_snapshot`, `rollback`, and `write`'s frees.** As encoded, each delete query scans the head it deletes from: O(P·c) for P allocated blocks and per-row cost c (c = d + s² for `destroy_snapshot`, d for `rollback`, d + s² for `write`'s old path, where the scan is cut to the path by `oldPath` but each row is still visited). With the conjunct swap [IA]: O(B·(d + s²)) and O(B·d), B = blocks born between the relevant txgs (§3.2 row on work); with the next root also bound once, O(B·d + s²) [IA].
- **`diff(a, b)` on a lineage.** O(B·d) plus the lineage test. Off a lineage: full comparison, O(tree sizes · d) (A4 asks nothing there).
- **`unique`, `referenced`.** `unique` as `destroy`; `referenced(x)` is a full walk of `x`'s tree (it is the size of that tree).
- **`destroy_dataset`.** O(own blocks · d) (A4 states no bound).
- **Storage.** Θ(allocated blocks + objects) facts, plus `N + 1` counting facts.
- **Blocks (device).** **Not expressible in FS-12**: device blocks are below the core. With the only proved backends (`cowSt`, `redoSt`), each commit rewrites the whole state, Θ(|σ|) (as in P-A2 §5). A4's "write O(1) / O(depth) blocks" is therefore met at the level of the logical representation (facts and pool blocks of the template), not at the device.

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Complete: contents, births, sharing, origins, names, txg |
| 2 | Identity preservation | Datasets, snapshots and blocks are Idents; rename keeps identity; block identity includes birth |
| 3 | Relationship preservation | Sharing is literal (one block, several parents); origin and lineage stored |
| 4 | Operational completeness | All of A4's operations, plus `create`/`rename` |
| 5 | Semantic correctness | IA; MC-inst on a short history (transitions and observers kernel-checked); `#guard` on a 13-step history |
| 6 | Invariant preservation | C1–C5 IA; MC on the representation of every state of both histories |
| 7 | Composability | Sealed frozen heads; datasets share one pool and one txg counter |
| 8 | Computational complexity | O(1) snapshot/clone; birth-pruned lineage `diff` and `unique`. The delete queries scan the pool **as encoded**; a meaning-preserving conjunct swap gives the birth-pruned bound [IA]; an extra factor in the number `s` of the dataset's snapshots |
| 9 | Storage complexity | Θ(blocks + objects) facts; device blocks per commit Θ(\|σ\|) with the proved backends |
| 10 | Failure semantics | txg atomicity and destroy atomicity for every admissible backend (MC-inst; IA in general); D_T open |

## 6. Machine-checked artefacts

All files checked one at a time with `scripts/leancheck.ps1` (20 GB cap, stops when free RAM < 5 GB), each re-checked after its last edit. No `sorry`, `admit`, `axiom` or `native_decide`. The run files are self-contained copies of the template (Validation modules are not built, so they cannot import each other); a copy differs from `Tmpl.lean` only in `Npool`. The final versions were all re-checked after the template's last edit.

| File | Contents | Check |
|---|---|---|
| `PA4/Tmpl.lean` | The template; `install_ok` (`rfl`), `ctr_ok` (kernel) | 0 errors, peak 2 239 MB, 48 s |
| `PA4/Small1.lean` (N = 4) | `install_ok`; `step0` (`ctr_init`), `step1` (`create`), `step2` (`write`), `step3` (`snapshot`), each `invoke … = .ok (literal state) Z outs` by `decide +kernel`; `snapshot_no_blocks`; `reach3` (the literal state is reachable from genesis, `ReachableL L0E`) | 0 errors, peak 2 547 MB, 101 s |
| `PA4/Small2.lean` (N = 4) | `step4` (`write` under snapshot 33), `step5` (`destroy_snapshot(33)`), `step6_nospace` (kernel); `reach5`; `c1_c2_c3`, `c4_and_costs` (representation, kernel); **`write_crash_all`**, **`destroy_crash_all`** (every `Correct fm M` backend); 9 observer `#guard`s | 0 errors, peak 6 721 MB, 123 s |
| `PA4/Small3.lean` (N = 4) | The template's observers on `Small2`'s states, one per theorem, kernel: `read` ×3, `used` ×2, `referenced`, `unique` ×2, `diff` | 0 errors, peak 3 156 MB, 148 s |
| `PA4/Long.lean` (N = 10) | 14 transitions (`ctr_init` + 13 operations) and 9 failure cases, **`#guard` only**; 22 observer answers, **`#guard` only**; representation facts, kernel: `c1_snapshot35`, `c5_clone`, `c2_c3`, `c4_freed`, `write_snapshot_blocks` | 0 errors, peak 353 MB, 75 s |

**What is `#guard`-only, and why.** On the `N = 10` history, a kernel check of a single `destroy_snapshot` step (state after 9 operations) and of a single `unique` answer were each **killed at the free-RAM floor** (peaks 14 679 MB and 14 562 MB, about 130 s; scratch probes run with the same watchdog limits). The naive evaluator L0E enumerates every `∃` over the whole local domain, which grows with the history. So `Long.lean`'s transitions and observer answers are `#guard` (evaluated by the compiled interpreter, not by the kernel). Its kernel theorems are about the **literal states**; that those states are the template's run is `#guard`-only. On the `N = 4` history the same operations (write under a snapshot, `destroy_snapshot`, `NoSpace`, `unique`) are kernel-checked.

**Representation-level checks.** `readSem`, `noDangling`, `noLeak`, `uniqSem` and `freedBy` are plain Lean functions over the literal facts: A4's definitions (content of a tree, reachability, "referenced only by `x`", blocks freed by a step) written directly, independently of the template's L₀ observers. They give an independent check that the template's states mean what A4 says.

**Open:** C1–C5 and the dead-list lemma for all histories (IA); the E₀ cost bounds (IA, not computed); a proved incremental backend; D_T; χ = nc.

## 7. What this says about the foundation

- **Positive.**
  - A ZFS-style copy-on-write store with snapshots, writable clones, birth-time space accounting and exact `unique`/`diff` fits L₀ unchanged. Minted Idents give block identity, TC gives tree walks, and a birth condition inside the TC's edge relation gives the dead-list pruning that A4's anti-serialization clause asks for. FS-12.7's TC rule charges the pruned walk, not the tree.
  - Transaction-group atomicity and crash-atomic destroy come from FS-2.8 and FS-16 with no template work, for every admissible backend.
  - Verified witnesses (M-wit) replace the missing division: the client supplies the path, the guard checks it.
- **Negative.**
  - A txg of several client operations cannot be expressed (no batch arguments, L-70; one invocation per commit). One txg per operation is a legitimate policy here, but it is the same limit that decided P-A1 and P-A3.
  - Counts need a counting table (R-DOM): a count is usable only if the number already occurs in the state. Missing this produced wrong-but-plausible answers twice during the work (here and in P-A5's `append` index).
  - L0E, the only executable evaluator, enumerates the domain, so kernel checking of realistic runs is out of reach on this machine. The checked evidence is a short history plus `#guard` for a longer one.
  - As in P-A1 to P-A3, block-level bounds are outside FS-12, and the only proved backends rewrite the whole state.
