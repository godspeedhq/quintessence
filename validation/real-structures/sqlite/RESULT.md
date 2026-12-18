# Real-structure test R-1 (SQLite): result on frozen C-5.6 v1

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`. SHA-256 of the committed blob is `31b3bc1d…cad72a`, equal to `validation/commitments.md` (re-hashed for this result). FS-12, FS-13, FS-14 and FS-16 are taken from frozen C-4.12 FS¹¹, unchanged by C-5.6 |
| Specification graded against | `validation/real-structures/sqlite/SPEC.md`, committed in `2bf756c`, SHA-256 of the committed blob `d779028f…a6d1cbad`. Predictions: `PREDICTION.md`, same commit, SHA-256 `18a72f49…ef532`. Neither file was edited after the commit. The errors found in them are recorded in §10, not corrected in place |
| Template | `K_sqlite(U, jm, sy, A)`, one per parameter tuple (G-5). τ = frozen, κ = opaque, ν = strict, χ = coop. SQLite's files, pending device queues and volatile connection state are **S-level state**. `crash(app)` and `crash(power, sel)` are S-level environment operations. Commit, recovery and checkpoint are client-driven step sequences (G-4). The template is written at program level in §2. The table scan observer is also encoded and run on the C-5 machine |
| Lean | Four new files under `formal/lean/Quintessence/Validation/Real/SQLite/`, each checked alone with `scripts/leancheck.ps1` under the `.leanlock` lock. **`Journal.lean`**: errors 0, peak 436 MB, 7 s, axioms `[propext]` (and `Quot.sound` for `recovery_counts`). **`Wal.lean`**: errors 0, peak 345 MB, 5 s, axioms `[propext]`. **`Btree.lean`**: errors 0, peak 279 MB, 4 s, axioms at most `propext`, `Classical.choice`, `Quot.sound`. **`Run.lean`**: errors 0, peak 314 MB, 398 s (almost all of it `#eval`); kernel theorem `scan_get_outputs`, axioms `[propext]`. The other `Run.lean` facts are `#eval` only (§2.3). **Killed:** two versions of `Run.lean` that kernel-checked the witnessed scan, its guards and the E₅ costs were killed by the watchdog (`killed=lowfree`, peaks 12 450 MB and 12 396 MB). Those facts are recorded as **not machine-checked (resource)**. A third run, an `#eval` of a TC query on a domain of about 25 values, was stopped by me after 646 s (time, not memory) and replaced by a smaller instance. No `sorry`, `admit`, added axiom or `native_decide` |
| **Outcome** | **Accommodated (informal).** Every obligation is met or marked, and every cost bound of SPEC §7 is expressed and, at program level, met. The S-level crash obligations are **machine-checked on bounded instances**, exhaustively over every crash point and every fate (lost / landed / torn) of every pending device operation. That covers: rollback-journal atomicity with restartable recovery; application-crash semantics; EXTRA durability; WAL atomicity, prefix recovery and the `j ≥ b` / `j ≥ a` floors under NORMAL / FULL; checkpoint and reset; and torn pages. All five counterexample traces the SPEC asks for are machine-checked: FULL/DELETE not durable, NORMAL not durable, 9(a), 9(b) and 9(c). One further trace was added: without the directory-entry durability assumption A-create, atomicity fails. The overflow split is machine-checked **in general** for U ∈ {512, 1024, 4096, 65536}, and so are fragment reassembly and the witnessed-quotient guard. **The predicted cost failure did not occur.** `scan(root, lo, hi)` **as an observer, with no witness**, is written in L₅ as a key-constrained TC descent followed by a TC along a template-maintained leaf-adjacency head. Under FS-12.7 row (TC)(ii) it costs the root-to-leaf path plus the leaves that meet the range. On the C-5 machine its E₅ cost stays at **109, 109, 109** as 0, 2 and 4 rows are added to an out-of-range leaf, while the naive selection grows **46, 62, 78**. These values were computed by `#eval` and are not kernel-checked. **Why not machine-checked:** (i) A0–A6 of `K_sqlite` are informal, as in every C-5.6 case so far; (ii) the write programs (b-tree insert/delete with split and balance, freelist, schema) are written at program level only and are not encoded; (iii) the crash checks are bounded instances of standalone S-level models, not proofs about the template's heads; (iv) the E₅ cost figures are `#eval` results, because the kernel checks were killed for memory (the device-action counts are MC in general); (v) `index_scan`, `index_seek` and WAL recovery's O(F) form are at program level only |

**Isolation and status.** The sealed repository was not read, listed or hashed. The only files created are this file and the four Lean files; nothing was committed or pushed, and no existing file was changed. SQLite is public and in the model's prior knowledge, and the author read C-5.6, F-028 and the round-3 results before writing the SPEC (SPEC header). This result is therefore **regression-like evidence only**, not independent validation (F-028 §8 item 4; PROTOCOL Stage E).

**Labels.** [MC] kernel-checked Lean (`decide +kernel` or a proof); [MC-bounded] kernel-checked exhaustively on a stated finite instance; [Eval] computed by Lean's `#eval` of the stated definition, not a proof; [Prog] written at program level in this file, not encoded or run; [IA] informal argument; [Doc] SQLite documentation, re-checked live (§11); [Emp] observed in this run.

---

## 1. Subject and interpretation choices

The subject is SPEC.md as committed. It covers the state layers L/P/F/V, the identity (view, committed, durable, rootpage), the §4 operations and observers, the §5 failure model and protocols, the §6 invariants, the §7 costs, the §8 obligations and the §11 example run. The interpretation choices below are those PREDICTION §1 anticipated. Two exceptions are marked.

1. **SQLite's device and crashes are S-level.** FS-16 makes every acknowledged C-5.6 commit durable, so C-5.6's own crash cannot express "maybe not durable". It is not used (§9).
2. **Multi-step protocols are client-driven.** `commit()` is the invocation sequence J1, J2, J3, J4, D1, D2, C, X, or W0, W1, W2. Recovery is R1..R4, and checkpoint is K1..K4. Each device action is one invocation, so a crash can fall between any two. G-4 accepts this because SPEC's denotation is state-based (view/committed/durable after each step).
3. **Pages, rowids and keys are `Int`/`Str` values.** There is no Ident order (R-ORD not used).
4. **Cells are relations, not byte layouts.** The template stores `Cell`, `LeafOf`, `Child`, `LeafB`, overflow `Frag` and freelist facts. Byte offsets, cell pointer arrays and freeblocks are not stored (SPEC §9 abstracts them). The demonic layout of SPEC §4.5 is resolved by the witness of each write.
5. **(Not predicted) Ordered access by TC over template-maintained order links.** Prediction §1 item 7 used a key-constrained TC only for `get`. The template also keeps `LeafB(pg, lo, hi)` (each table leaf's key interval, read off the parent separators) and, for index trees, a successor head `ISucc`. `scan`, `index_scan` and `index_seek` are **observers** that traverse these links (§2.2). The witnessed read operation that PREDICTION §4 proposed was also built (`scanWit`), but the grade does not rest on it (§4).
6. **(Not predicted) The directory sync at journal creation is SQLite's documented behaviour.** SPEC §5.3 said that no page states it, and made it the assumption A-create. The live pages do state it (§10 item 1). The template issues `fsync_dir` together with J2's `fsync(jrnl)`. This is A-create made explicit, and it matches [AC] §9.5.

## 2. Template `K_sqlite` (program level) and Lean

### 2.1 Heads (frozen)

- **Logical/P layer.**
  - `Cell(root, rowid:Int, rec:Str)`: table rows, hash-indexed on `(root, rowid)`.
  - `IEnt(root, key…)`: index entries, fixed arity m+1 per template. Each key column carries a type tag (Null/Int/Text/Blob) for `<_rec`.
  - `LeafOf(pg, rowid)`: which leaf holds a row.
  - `Child(par, child, lo, hi)`: the local separator interval of each child pointer. MIN/MAX are used at the ends. For table trees the `(sep_prev, sep]` intervals of [FF] §1.6 are stored as `[sep_prev + 1, sep + 1)` with Β₅ `+`.
  - `LeafB(pg, lo, hi)`: the global interval of each table leaf.
  - `ISucc(root, key, key′)`: successor links among index entries, interior and leaf.
  - `Node(pg, kind, lvl)`.
  - `Frag(pg, i, bytes:Str)` and `Ovfl(root, rowid, first, nfrag)`: overflow chains, with `next` given as `Next(pg, pg′)`.
  - `FreeTrunk(pg, next)`, `FreeLeaf(trunk, pg)`.
  - `Hdr(U, dbSize, freeHead, freeCount, cookie, changeCtr, writeVer)`.
  - `Schema(type, name, tbl, rootpage, sql)`.
- **F layer.**
  - `DbPg(p, image)`, `Jrnl(slot, …)`, `JExists(b)`, `WalHdr(salt)`, `Frame(i, p, csz, salt, image)`.
  - Pending queue: `Pend(seq, op…)`, with `NextSeq(n)`.
  - The volatile layer V: `MxFrame(n)`, `NBackfill(n)`, `CacheDirty(p)`, `Proto(step)` (the next protocol step), `Ack(n)`.
  - Page images in F are abstract `Str` values: the P layer's encoding of a page is the abstraction function, not stored bytes (SPEC §9).

### 2.2 Programs and observers (L₅; guards in `¬∃` form)

- **`get(root, r)`**: `{rec : Cell($0, $1, rec)}`. A hash probe. [Eval] E₅ cost 6, the same with 0 or 8 further rows (`Run.lean`, `getQ`).
- **`scan(root, lo, hi)`**, an observer **encoded and run** (`Run.lean`, `scanTC`):
  `{(k, v) : ∃f. [TC_{x,y} ∃l h. Child(x, y, l, h) ∧ l ≤ $lo ∧ $lo < h]($root, f) ∧ ∃a b. LeafB(f, a, b) ∧ ∃p. (p = f ∨ [TC_{x,y} ∃l h h′. LeafB(x, l, h) ∧ LeafB(y, h, h′) ∧ h < $hi](f, p)) ∧ LeafOf(p, k) ∧ Cell($root, k, v) ∧ $lo ≤ k ∧ k < $hi}`.
  Both TC atoms have a ground start. Under FS-12.7 row (TC)(ii) the cost is `1 + Fwd_all(start)`, which sums `1 + E(edge, x := a)` over the nodes reachable from the start. For the descent, those nodes are the root-to-leaf path, O(d), each costing a `Child` probe with |M| ≤ fanout. For the leaf chain, they are the leaves that meet `[lo, hi)`, each costing two hash probes. The cells of each reached leaf are then read through `LeafOf(p, ·)`, O(c) per leaf. Total: **O(d·c + Σ_{leaves meeting the range} c)** E₅ steps, which is O(d + pages of output + 2) at fixed U [IA from the row; Eval below].
- **`index_seek(root, k)`** [Prog]: the descent TC as above, with `<_rec` on the key's columns, reaches the leaf `f` where `k` would sit. The answer is the `<_rec`-least `IEnt` key in `f` that is `≥_rec k`, a `¬∃`-minimum over ≤ c keys. If `f` holds no key `≥_rec k`, the answer is `ISucc(root, kmax_f, ·)`, where `kmax_f` is the `<_rec`-greatest key in `f` (O(c²)). Cost O(d·c + c²) = O(d) at fixed U.
- **`index_scan(root, lo, hi)`** [Prog]: `k₀ := index_seek(root, lo)`, written inline. The output is `{k : k = k₀ ∨ [TC_{x,y} ISucc($root, x, y) ∧ y <_rec $hi](k₀, k)}` restricted to `k <_rec $hi`. Row (TC)(ii) gives O(d·c + c² + output).
- **`count`, `schema`, `committed_db`, `durable_db`, `integrity_check`** [Prog]:
  - `count` is a `#`-count, O(n). SPEC §7 states no bound for it.
  - `schema` reads `Schema`.
  - `committed_db` and `durable_db` read the S-level image through the abstraction. They are model observers, with no SPEC cost bound.
  - `integrity_check` evaluates the D1 sentences of I1–I7.
- **Writes** [Prog].
  - The descent is the same TC.
  - The witness gives the new layout of the O(d) pages touched. A non-splitting insert needs no layout witness, because cells are relations. A split cascade gives, per level, the new page number and the split key.
  - Guards check, locally: key order against the neighbours (`Child`/`LeafB` intervals); capacity per page, with `len` and LET-Σ over the cells' local sizes; single use of every page the witness names (`¬∃` other use); and reuse before growth (`freeCount = 0` or no page above `dbSize`).
  - The overflow split uses X and M as template constants per U, and `K = M + ((P − M) mod (U − 4))` through a witnessed quotient `q` with the guard `q·(U−4) ≤ P−M < (q+1)·(U−4)` ([MC] `Btree.quotient_guard`). Fragments are checked by `local ++ frag₁ ++ … = rec` (LET-CAT over chain positions, C-5.6 Δ9).
  - New page numbers `dbSize + i` and the new rowid `max + 1` are computed values. They are written as terms of the new facts and never quantified over (Δ9: "computed values never enter D").
  - The max rowid is read from a maintained `MaxRow(root, r)` head. If `r = 2^63 − 1`, the witness names an unused positive rowid, or the step fails `Full` (SPEC §4.5).
- **Protocol steps** [Prog]. One invocation per device action, driven by `Proto(step)`:
  - `write` appends a `Pend` fact; `fsync(f)` moves every `Pend` fact of `f` into F.
  - `crash(power, sel)`: `sel` is a flat set argument of `(seq, fate)` pairs (R-ARG, Δ1). It moves the selected facts, as landed or garbage, into F, then deletes `Pend` and V.
  - Recovery (`open`) is R1..R4 or the WAL scan.
  - **WAL recovery in O(F)** [Prog]. The step's witness is `(mx, e)`. The guards are:
    - frame `e` is reachable from frame 1 along `[TC_{i,j} j = i + 1 ∧ Frame(j, …, salt_hdr, ·) ∧ valid(j)]` (row (TC)(ii), O(F)) or `e = 0`;
    - frame `e + 1` is absent or invalid;
    - `mx` is a commit frame with `mx ≤ e`;
    - `¬∃ j. mx < j ≤ e ∧ CommitFrame(j)`.
    PREDICTION §2 row 7's naive `¬∃` form would be O(F²).

### 2.3 Lean files

| File | What is checked | Status |
|---|---|---|
| `Journal.lean` (standalone S-level model of SPEC §5.1, §5.3, §5.4) | `atomic_full_1`, `atomic_extra_1`, `atomic_full_2`: for every crash point of the DELETE commit protocol (FULL, EXTRA) and every fate list, recovery gives `O` before the commit point and `O` or `N` after, and `restartOK`: a second crash at every point of recovery, then a complete recovery, gives the same result. `app_full_1`: application crash. `durable_extra_1/2`: EXTRA durable for every fate. `cex_full_not_durable`, `cex_db_before_journal` (9(a)), `cex_deleted_hot_journal` (9(b)), `cex_no_acreate` (A-create necessary). `checker_has_teeth`: the checker accepts the real protocol and rejects the bad one, over 47 and 101 cases. **General:** `commit_counts` (3 `fsync`; a directory sync iff EXTRA; one database write per changed page) and `recovery_counts` (≤ 1 `fsync`) | [MC-bounded], plus [MC] for the counts; errors 0, 436 MB, axioms `propext` (and `Quot.sound`) |
| `Wal.lean` (standalone S-level model of SPEC §5.5, §5.6) | One scenario (`scen`): T1, T2 (which appends a page), a checkpoint, then T3 after a **WAL reset**. `wal_full`, `wal_normal`: at every crash point and for every fate list, the recovered content is some `C_j`, with `j ≥ b` (frames made durable) and, under FULL, `j ≥ a` (acknowledged). 111 cases under FULL, 372 under NORMAL (`cases_examined`). `wal_app`: application crash, `j ≥ a` in both modes. `scenario_ok`. `cex_normal_not_durable`. `cex_no_salt` (9(c)): without the salt change, an acknowledged commit is lost. **General:** `commit_counts` (frames = changed pages; 1 / 0 `fsync`), `ckpt_counts` (2 `fsync`; one write per frame ≤ mx) | [MC-bounded], plus [MC] for the counts; errors 0, 345 MB, axioms `[propext]` |
| `Btree.lean` | `split_ok_512/1024/4096/65536`: for **every** payload size P and both cell kinds, local ≤ P, local ≤ X, and `nOvfl` pages of U−4 bytes hold exactly the rest (by `omega`). `quotient_guard`: `q·d ≤ x < (q+1)·d ↔ q = x / d` for every d > 0. `chunks_flatten`: cutting into fragments and concatenating is the identity, for every list. `ex_A3` (39 local bytes, 2 pages), `consts`. `example_A`: SPEC §11 part A's page images after steps 5, 6, 7 (one admissible layout): I1 single use, I5 freelist count, chain lengths, key order, next rowid 12. `wellFormed_teeth`: a leaked page and a doubly used page are rejected | [MC] (general) and [MC-bounded] (example); errors 0, 279 MB |
| `Run.lean` (C-5 machine: `Quintessence.C5.evalQ`, `costQU5`) | `scan_get_outputs`: the naive observer `scan(2, 2, 12)` and `get(2, 11)` on the final state of part A | [MC] (kernel); axioms `[propext]` |
| `Run.lean`, `#eval` part | `scanTC` output on the small instance: keys {1, 2, 3} for `scan(0, 1, 4)`, the same with two more leaves. E₅ costs, with 0, 2, 4 rows added to an out-of-range leaf: `scanTC` 109, 109, 109; naive `scanObs` 46, 62, 78. With 0, 1, 2 leaves added under the same root: `scanTC` 109, 115, 121, because the root's fanout grows and the descent reads every `Child` of the root (at fixed U the fanout is bounded); `scanObs` 46, 62, 78. On the part A instance, `scanObs` costs 35, 67, 99 for 0, 4, 8 out-of-range rows, `scanWit` costs 58, 58, 58, and `get` costs 6, 6. The `scanWit` guards accept the honest witness and reject a short one and one that skips a leaf | [Eval] only, **not machine-checked**. The kernel versions were killed (`lowfree`, about 12.4 GB) |

**Model scope (declared).**
- Both crash models apply the landed subset of the pending queue **in issue order**. In both protocols every location is written at most once between two syncs of its file, so the order of landed writes to distinct locations does not matter [IA].
- The WAL model replaces the cumulative checksum by a validity rule: a frame is valid iff it, and every earlier frame, is untorn and carries the header's salt. This keeps the prefix property of [FF] §4.1 and the salt rule of [FF] §4.4, and leaves out checksum chaining. It is SPEC §10.2's "perfect checksum" idealisation, and is an external, undischarged property (the G-3 analogue).
- Spill, `rollback()`, TRUNCATE checkpoints (K4) and auto-checkpoint are not in the Lean models.
- `costQU5` is the query-cost row F-31. That row is DEV in C-5.6 §1.0F only for queries with a let prefix, and none of the queries here has one, so on them it is the frozen Δ10 query cost.

## 3. Obligations (SPEC §8)

| # | Obligation | Status |
|---|---|---|
| 1 | Decoding refines the logical operations; I1–I7 preserved | **Informal** [IA] for the write programs (§2.2). I1, I4 and I5 and key order are **[MC-bounded]** on part A's three images (`example_A`), and the checker has teeth (`wellFormed_teeth`). I2 and I3 in general: informal |
| 2 | Logical semantics, rowid allocation, errors exact | **Informal.** Map and set semantics are hash-indexed heads. The error priorities are FS-13 guards in order. SQLITE_FULL uses SPEC §4.5's declared reading. Rowid allocation on the example is [MC] (`nextRowid … = 12`). `<_rec` over mixed sorts uses the type-tag column (not encoded) |
| 3 | Overflow round trip | **Machine-checked in general for U ∈ {512, 1024, 4096, 65536}** (`split_ok_*`) and for every list (`chunks_flatten`); the quotient guard for every divisor (`quotient_guard`); the example (`ex_A3`). Not checked: every other U in [512, 65536], and that the template's LET-CAT guard implements `chunks` (informal). Index keys: fragment **lengths** are in the template, and the bytes of `enc(key)` exist only in α (PREDICTION §1 item 6) |
| 4 | Freelist conservation; reuse before growth | **Informal** in general. **[MC-bounded]** on part A steps 5–7 (`example_A`: after the delete, both overflow pages are on the freelist with `freeCount = 2`; after the re-insert both are reused, so `N` stays 4) |
| 5 | Rollback-journal atomicity, every crash point and fate, restartable recovery | **[MC-bounded]** (`atomic_full_1`, `atomic_extra_1`, `atomic_full_2`, `checker_has_teeth`): two instances (an append plus a change; two changes), every commit crash point × every fate (torn included) × every second crash during recovery. **Not checked:** spill, `rollback()`, more than one transaction, and the general statement |
| 6 | Durability; counterexample FULL/DELETE | **[MC-bounded]** EXTRA (`durable_extra_1/2`); WAL FULL (`wal_full`, `j ≥ a`). Counterexample **[MC]** (`cex_full_not_durable`): `commit()` has returned, the pending `unlink(jrnl)` is lost, the journal is hot, recovery yields `O` |
| 7 | WAL atomicity, prefix recovery, `j ≥ b`; counterexample NORMAL | **[MC-bounded]** (`wal_normal`, `wal_full`; 372 and 111 cases; the recovered state is always a whole `C_j`, so committed states form a prefix). Counterexample **[MC]** (`cex_normal_not_durable`): T1 is acknowledged with its header and frame pending, both are lost, recovery yields `C₀` |
| 8 | Checkpoint and reset safety | **Partly [MC-bounded].** Crashes at every point of K1–K3 and of the reset (W0, W1) are inside `wal_full`/`wal_normal`, and recovery yields `C_j` with `j ≥ b`. **Not checked:** K4 (TRUNCATE), and "a later complete checkpoint gives the same database file content" |
| 9 | Necessity counterexamples | (a) **[MC]** `cex_db_before_journal`: the result `[11, 20]` is neither `O` nor `N`. (b) **[MC]** `cex_deleted_hot_journal`: deleting the hot journal gives `[11, 20]`. (c) **[MC]** `cex_no_salt`, **a trace exists under SPEC §10.2's abstraction**. Under FULL, T3 is acknowledged with its frame durable at position 0, T2's stale frames 1–2 still carry the unchanged salt, recovery replays them, and page 2 reverts: `[11, 21, 30] ≠ C₃`. With SQLite's real cumulative checksum this particular trace is rejected unless T3's frame 0 is byte-identical to T2's frame 0, because the chain seeds frame 1's check from frame 0 [IA]. So the salt change is needed for the identical-prefix case, and the abstraction over-approximates when it is needed |
| 10 | Torn pages never recovered | **[MC-bounded]**: the torn fate is in every crash enumeration of both models, and every recovered result equals some `C_j`, which contains no garbage |
| 11 | Costs expressed | **Met (all expressed; all argued met).** Details in §4. Device counts are G-1(b) counts of S-level invocations, **[MC] in general** for the commit, checkpoint and rollback-recovery step sequences of the models (`commit_counts`, `ckpt_counts`, `recovery_counts`). E₅ grades are FS-12.9 claims at χ = coop. Point and range observers are [Eval] on the C-5 machine. `index_scan`, `index_seek` and WAL recovery are [Prog]. No E₅ cost is kernel-checked |
| 12 | Assumption ledger | **Met** (§5) |

**Acceptance criteria** (challenges-v3, binding).
- 1 Identity: met. Identity is SPEC §3's (view, committed, durable, rootpage), all values.
- 2 Operations and failures: met, with choices 2 and 5 declared.
- 3 Invariants: stated in the construction's terms. Informal in general, MC on instances.
- 4 Obligations: met or marked (8 partial).
- 5 Costs expressed: met (§4).
- 6 Crash modelled: met. Both crash kinds and torn writes, S-level.
- 7 No mere serialisation: met. Pages, journal, WAL and pending queues are heads.
- 8 Example run: reproduced (§6), partly by mechanism-level checks rather than step by step.
- 9 Internal consistency: met, with the SPEC errors of §10 recorded.

## 4. Cost (FS-12 grades, χ = coop; G-1, G-5)

All bounds are per fixed U (SPEC §7, G-5).

| SPEC §7 bound | Expressed as | Met? |
|---|---|---|
| Point access O(d) (+ chain) | FS-12.9 claim: `get` is O(1) E₅ (hash probe). Writes are O(d·c) for the descent plus O(d) witness and guards, plus O(⌈P/U⌉) for fragments | **Yes** [IA]; `get` [Eval] 6 = 6 with 8 more rows |
| Range O(d + pages of output) | FS-12.9 claim on the observer `scanTC` (row (TC)(ii) twice, §2.2) | **Yes** [IA from the row]. [Eval]: `scanTC` costs 109, 109, 109 with 0, 2, 4 out-of-range rows added (fixed fanout), while the naive selection costs 46, 62, 78. Adding leaves under one root raises `scanTC` by 6 per leaf (109, 115, 121). That is the descent's O(c) fanout term, which is bounded at fixed U. In a real tree the extra leaves would add levels, contributing O(d·c) |
| `index_scan`, `index_seek` | the same construction over `ISucc` and the descent (§2.2) | **Yes** [IA, Prog] |
| Rollback commit: 3 fsync (+1 dir under EXTRA); writes = changed pages | G-1(b): count of S-level invocations of `fsync` steps in `Proto`'s sequence | **Yes, [MC] in general** (`Journal.commit_counts`: for every database and change set, exactly 3 `fsync`, one directory sync iff EXTRA, one database write per changed or new page) |
| WAL commit: frames = changed pages; 1 / 0 fsync | G-1(b) | **Yes, [MC] in general** (`Wal.commit_counts`: one frame per changed page; 1 `fsync` under FULL, 0 under NORMAL, with or without a reset) |
| Checkpoint: 2 fsync, writes ≤ frames | G-1(b) | **Yes, [MC] in general** (`Wal.ckpt_counts`: exactly 2 `fsync`; one database write per frame ≤ `mxFrame`) |
| Auto-checkpoint at A frames | guard in the commit's last step (`MxFrame ≥ A`), then the K-steps | **Yes** [Prog] |
| Recovery: rollback O(count) writes, 1 fsync; WAL one pass | G-1(b) for rollback (`Journal.recActs`); the O(F) witnessed scan for WAL (§2.2) | Rollback: **[MC] in general** (`Journal.recovery_counts`: at most 1 `fsync`); writes ≤ slots read (`recOps_counts`). WAL: [IA, Prog] |
| Space | `space_H` = heads, O(pages + cells) at fixed U | **Yes** [IA] |

- **A6-w.** Writes: the witness is O(d) (one page number and split key per level), and `wlive_R` of SQLite's insert is at least 1 + cells(rec). With U fixed, A6-w holds with a constant c [IA]. The observers have no witness.
- **Hyp-E (L-8)** and **χ = nc (L-96)** remain untested, as for every C-5.6 grade.
- **The witnessed read operation of PREDICTION §4** was built (`scanWit`, [Eval] cost 58 = 58 = 58), but the grade does not depend on it. Building it surfaced a doubt about it (§10 item 4).

## 5. Failure semantics and assumption ledger

- FS-13 failures: `NoTx`, `TxActive`, `NameExists`, `NoSuchTable`, `NoSuchTree`, `NotTable`, `NotIndex`, `BadArity`, `RowidRange`, `RowidExists`, `DuplicateKey`, `Full`, `Closed`. They are guards in SPEC §4.1's priority order, with no state change.
- `crash(app)` and `crash(power, sel)` are environment operations, with `sel` chosen demonically by the adversary. C-5.6's own crash (FS-16) is separate and never loses an acknowledged C-5.6 commit (choice 1).

| Assumption used by the proofs | Status |
|---|---|
| Honest `fsync` ([AC] §2; FS-16 FA-1) | used by both models; SQLite itself records failures ([AC] §9.2) |
| Pending operations land in issue order, possibly a subset, each possibly torn | model restriction (§2.3); `fsync` is a barrier for its file |
| A-create: `create(jrnl)` durable by J2 | **documented SQLite behaviour on Unix** ([LK] §6.0, [AC] §9.5; §10 item 1). Necessary: `cex_no_acreate` |
| Perfect validity of journal records and frames (SPEC §10.2) | external, undischarged (G-3 analogue); the WAL model drops checksum chaining (§3 row 9) |
| Sector = page; locks die with the process; one crash kind per event | as SPEC §10.2 |
| Spill, `rollback()`, TRUNCATE/PERSIST, K4 | not in the Lean models; informal |

## 6. Example run (SPEC §11)

- **Part A.**
  - Step 3's overflow split (39 local bytes, 2 pages) is [MC] (`ex_A3`).
  - Steps 3–4's crash before C, with D1's writes landed or torn, and the recovery to the pre-transaction state, follow the mechanism checked by `atomic_full_1`/`atomic_extra_1` on a smaller instance of the same shape (an append plus a change). That is [MC-bounded] for the mechanism, not the step itself.
  - Step 5's EXTRA durability: `durable_extra_1`.
  - Steps 5–7's page images (`N = 4`; after the delete `freeCount = 2`; after the re-insert both pages reused): [MC] `example_A`, for the admissible layout in which no b-tree page splits. SPEC states the counts conditionally, and this is the condition's base case.
  - Step 8's rowid 12: [MC]. Step 8's errors: informal.
  - Step 9's `scan(2, 2, 12) = [(2, x2), (11, B′)]`: [MC] (`scan_get_outputs`, naive observer) and [Eval] (`scanWit`).
- **Part B.**
  - Step 2 (an acknowledged NORMAL commit lost) is the mechanism of `cex_normal_not_durable`.
  - Steps 3–4 (a crash during K2 after K1) and steps 5–6 (a reset header landed with torn frames) are among the crash points of `wal_normal`.
  - Part B's literal pages and rowids were not re-run in Lean. This is reproduced by mechanism, not step by step.

## 7. Outcome justification

- Every operation and error is defined (criterion 2), and identity is SPEC's (criterion 1).
- The invariants are stated over the template's heads (criterion 3).
- Every obligation is discharged or marked (criterion 4); obligation 8 is partial.
- Every §7 bound is expressed under G-1, and each is argued met (criterion 5, §4).
- The crash is modelled with both kinds and torn writes (criterion 6).
- Pages, journal and WAL are carried as structures (criterion 7).
- The example reproduces (criterion 8).

The result is **Accommodated (informal)** and not machine-checked, for the five reasons in the header. It is not "at unacceptable cost", because no §7 bound is missed by the template as presented (G-2). The range bounds are met by observers written at program level. The table scan is also encoded and evaluated, with its index variants at program level.

**Strict-reading notes.**
- (a) The cost evidence for the scan is an `#eval` on a 7- to 11-value domain plus the row-(TC)(ii) argument. A grader who requires kernel-checked cost evidence for a cost-related grade change would leave the cost status at "argued". The category would still not change, because no bound is shown missed.
- (b) `index_scan` and `index_seek` are [Prog]. If G-2's "written at program level" is read as requiring an encoding, then they are "fix argued", and the outcome becomes **Accommodated at unacceptable cost** for those two bounds only. The table scan, which is encoded, would still meet its bound.

## 8. Predictions compared with the outcome

| PREDICTION item | Predicted | Actual | Hit / miss |
|---|---|---|---|
| §1 construction shape | one template per tuple; S-level device; client-driven steps; Int/Str identities; witnessed writes; observers by hash or TC descent | as predicted, plus the order-link heads `LeafB`/`ISucc` (choice 5) | **Hit**, with one addition |
| O1 | informal; MC on bounded instances; Δ9 bites mildly | informal; I1/I4/I5 MC on the example. Δ9's computed values are handled as predicted at program level, but no write program was run, so whether it "bites" was **not tested** | Hit (status); Δ9 claim untested |
| O2 | informal, with SPEC §4.5's reading | informal | Hit |
| O3 | informal for table rows; index keys through α only | informal overall, and **more is MC than predicted**: the split for four page sizes, reassembly and the quotient guard in general | Hit (status), better than predicted on MC |
| O4 | informal | informal; MC on the example | Hit |
| O5 | MC at S level, bounded, "plausibly in general" | MC-bounded only; not in general | Hit (bounded); "general" **miss** |
| O6 | MC; concrete counterexample | as predicted | Hit |
| O7 | MC bounded; prefix "in general" [Hyp, medium]; O(F²) naive recovery, O(F) witnessed | MC bounded; prefix only bounded; O(F) recovery at program level | Hit (bounded); "general" **miss** |
| O8 | MC at S level, bounded | partly: K4 and "same content after a later checkpoint" not checked | **Partial miss** |
| O9 | (a), (b) MC; (c) [Unres], "a trace may not exist" under perfect checksums | (a), (b) MC; **(c) a trace exists** under SPEC's abstraction (MC) | (a), (b) hit; (c) **miss** (the hedge leaned the wrong way) |
| O10 | MC bounded | MC bounded | Hit |
| O11 | **partly met: `scan`/`index_scan`/`index_seek` missed as observers (Θ(n))** | **met**: TC row (ii) over template-maintained order links gives O(d + output pages) observers ([Eval] for scan) | **Miss**, the central one |
| O12 | met | met | Hit |
| §3 limits expected not to bite | L-1/L-18, L-70, R-ORD, L-13, L-107, U-1/3/4, G6 (S-level counts), G-6 | none of them bit. L-12 bit as predicted and was worked around (quotient guard, fragments by `++`) | Hit |
| §4 expected cost failure | "As an observer `scan` is Θ(n) E₅ … unacceptable cost" | false for a template that maintains order links; true only for the naive selection (`scanObs`: 35, 67, 99 as out-of-range rows are added) | **Miss** |
| §4 fix and its risks | witnessed leaf-chain operation; risks: an operation presented as a read, and A6-w [Unres] | built (`scanWit`, constant cost), but not needed. The A6-w risk looks real (§10 item 4) | Fix built; risk confirmed as a doubt |
| §5 FS-16 comparison | FA-1 agreement; FA-2 stronger than needed; FA-4 one crash kind; D2/D3 volatile tier (G5); new gap: no create/unlink/dir sync | all confirmed, the last now with an MC trace (§9) | Hit |
| §6 overall | **Accommodated at unacceptable cost** (0.50); alternative informal (0.38), conditional on the witnessed scan | **Accommodated (informal)**, by a route the prediction did not consider (observer TC), not by the alternative's route | **Miss** on the primary prediction; the category matches the alternative, but for a different reason |

**Calibration note.** The author put 0.50 on the outcome that did not occur, and the alternative's stated condition (a witnessed scan with A6-w) is not what produced the actual grade. "What would count against" in PREDICTION §6 listed exactly this case: "`scan` meeting its bound **as an observer** with no witness: evidence that G1 is less binding than F-028 ranks it".

## 9. FS-16 comparison findings

| FS-16.5 item | SQLite (re-checked, §11) | Finding |
|---|---|---|
| FA-1 HonestFlush | "SQLite assumes that the flush or fsync will not return until all pending write operations for the file that is being flushed have completed" ([AC] §2); failures acknowledged: "we have received reports that neither of these interfaces works as advertised on many systems" ([AC] §9.2) | **Agreement.** Both models rest on the same assumption |
| FA-2 CrashSubset, no torn blocks | "SQLite has traditionally assumed that a sector write is not atomic"; "SQLite does always assume that a sector write is linear"; "the file size is updated before the file content", with the new space first containing garbage ([AC] §2) | **FA-2 is stronger than a real engine needs.** Both Lean models include torn writes and garbage extension, and atomicity still holds (`atomic_*`, `wal_*`). A C-6 backend class could assume torn blocks |
| FA-4 one fail-stop process, one crash kind | OFF: "If the application running SQLite crashes, the data will be safe, but the database might become corrupted if the operating system crashes or the computer loses power" ([PR]) | **Application crash vs power loss.** The two crash kinds give different guarantees, and both are checked. After an application crash every acknowledged commit survives under every mode modelled (`app_full_1`; `wal_app` under FULL **and** NORMAL), while a power loss loses acknowledged commits under DELETE/FULL and WAL/NORMAL. FS-16 has one crash kind and no notion of OS buffers that survive a process crash, so it cannot state "NORMAL is durable against application crashes only" |
| D2/D3 (every acknowledged commit durable) | matrix: rollback FULL "Maybe not durable"; WAL NORMAL "Maybe not durable" ([PR]); "transactions are no longer durable and might rollback following a power failure or hard reset" ([WAL] §2.3) | **Volatile commits: the G5 gap is confirmed with two MC traces** (`cex_full_not_durable`, `cex_normal_not_durable`). C-5.6 cannot give its own commits these semantics; they must be S-level |
| (none) file creation, unlink, directory sync | EXTRA: "the directory containing a rollback journal is synced after that journal is unlinked" ([PR]); creation: "When SQLite creates a journal file on Unix, it opens the directory that contains that file and calls fsync() on the directory" ([LK] §6.0); "opening and syncing the directory containing the rollback journal at the same time it syncs the journal file itself" ([AC] §9.5) | **New gap, now with an MC trace.** FS-16's device has blocks and flushes, but no file creation, unlinking or directory entries. The SQLite model needs all three. The commit point of DELETE mode *is* an unlink (`cex_full_not_durable` loses exactly that), and atomicity depends on the journal's directory entry being durable before the database is written (`cex_no_acreate`: without it a crash loses the journal's creation while a database write lands, and the result `[11, 20]` is no committed state). A C-5.6 backend built on a real file system would face the same question, and FS-16.5 has no hypothesis about it |
| FA-5 seriality; FA-6 corruption; FA-7 medium rollback | single writer; "nothing SQLite can do" ([AC] §9.4); deleting a hot journal ([AC] §9.5) | agreement / analogous. 9(b) (`cex_deleted_hot_journal`) is SQLite's instance of "loss of part of the durable image" |

## 10. Errors in SPEC and PREDICTION, and new limits found

**Errors in the committed files (recorded, not edited).**
1. **SPEC §5.3, A-create and [Unres U-S1].** SPEC says "No fetched page says whether SQLite syncs the directory after creating the journal". That is **wrong**: [LK] §6.0 and [AC] §9.5 say SQLite does, on Unix. The phase-1 extracts missed both sentences, because §6.0 and §9.5 are failure-mode sections. A-create is therefore documented behaviour, and U-S1 is resolved: the directory sync is necessary (`cex_no_acreate`), and SQLite performs it. SPEC §10.2's ledger entry should read [Doc] instead of [Assum].
2. **SPEC §8 obligation 9(c)** is worded as an open question. Under SPEC's own §10.2 abstraction, which makes stale frames valid and detects only torn or garbage frames, the trace exists (`cex_no_salt`). The wording is not an error, but PREDICTION's hedge leaned the wrong way.
3. **PREDICTION §4's central claim**, "As an observer `scan` is Θ(n) E₅", holds only for a template without order links. It overlooked FS-12.7 row (TC)(ii), which charges only the reachable set from a ground start.
4. **Minor.** SPEC §4.1's `insert` errors list `RowidRange (r ∉ Rowid)`. With Int rowids bounded to 64 bits this is a range guard of two `<` atoms; there is no issue. No other discrepancy was found in the re-checked quotes (§11).

**New limits and findings about C-5.6** [IA unless marked].
1. **G1 (no ordered-index row) is narrower than F-028 ranks it.** A template that maintains its own order links (leaf intervals, successor links) gets ordered range observers within O(d + output) through TC row (ii), with no witness. Two conditions apply. The template must pay to maintain the links in its writes; that cost is O(d·c) per write, inside SQLite's own O(d) at fixed U. And the order must be on values (Β₅'s `<`), not on Idents. G1 still bites where S's own state has no order structure and the template may not add one cheaply. That case was not tested here. [Eval] for the table scan; [IA] in general.
2. **A6-w and read-only witnessed operations** (PREDICTION §4's fix). FS-12.5's `wlive_R` counts changed or newly live words, and FS-12.9's note says observer steps have `wlive = 0`. For a read presented as an operation, the reference's `wlive_R` is O(1) unless its output buffer counts as a newly live block, and FS-12.5 does not say whether it does. If it does not, a witness of Θ(output/c) leaf numbers violates A6-w (`wit_H ≤ c·(cells(ā) + wlive_R + 1)`) for long ranges, and the witnessed scan is **not** admissible. This is an ambiguity in FS-12.5 [Unres]. It does not affect V3-C2, whose witness is O(1).
3. **Kernel evaluation of L₅ on the C-5 machine is not feasible for witnessed queries with nested existentials**, even on a structure of 4 rows and 3 leaves (two kills at about 12.4 GB). `evalD` enumerates the domain at every `∃` and runs TC by brute force over `tuples D`, so even `#eval` of a TC query became impractical at about 25 domain values. This is the tooling limit G9 of F-028, confirmed. The cost evidence for TC observers here is therefore `#eval` on 7–11 values.
4. **FS-16 has no file-system namespace** (creation, unlinking, directory sync). This is confirmed with an MC trace (§9). It is a candidate FS-16.5 hypothesis or C-6 backend obligation.
5. **FS-16 has one crash kind** and cannot state application-crash-only durability (§9, FA-4).
6. **FA-2 is stronger than needed** (§9).

## 11. Quotations re-checked against the live pages (2026-12-18)

Every quotation this file relies on was fetched again from sqlite.org on 2026-12-18. The tool returns an extract, so "verbatim" means the extract matched the quoted words. Link markup was removed. All matched SPEC's wording except the omission recorded in §10 item 1.

| Key | Re-checked |
|---|---|
| [AC] atomiccommit.html | §2: buffering, "the flush or fsync will not return until all pending write operations for the file that is being flushed have completed", "a sector write is not atomic", "a sector write is linear", "the file size is updated before the file content", "a file deletion is atomic from the point of view of a user process". §3.7: "The first flush writes out the base rollback journal content … Then the header is flushed to disk". §3.11: "This is the instant where the transaction commits". §9.2: "neither of these interfaces works as advertised on many systems". **§9.5: "opening and syncing the directory containing the rollback journal at the same time it syncs the journal file itself"** (missed by SPEC) |
| [PR] pragma.html | synchronous EXTRA paragraph (full); NORMAL in WAL: "WAL mode does lose durability. A transaction committed in WAL mode with synchronous=NORMAL might roll back following a power loss or system crash"; OFF and application crash; "FULL is … ACID … in WAL mode"; "EXTRA is no different from FULL in WAL mode"; the matrix (EXTRA ACID/ACID; FULL Maybe not durable/ACID; NORMAL Maybe not consistent/Maybe not durable; OFF Not consistent); wal_autocheckpoint "All automatic checkpoints are PASSIVE", default 1000; auto_vacuum NONE "Unused database file pages are added to a "freelist" and reused for subsequent inserts" |
| [LK] lockingv3.html | §4.0 hot conditions, including "Its size is greater than 512 bytes"; §4.1 steps 4–6; §5.0 step 3 "This is the instant when the changes are committed"; **§6.0: "When SQLite creates a journal file on Unix, it opens the directory that contains that file and calls fsync() on the directory"** (missed by SPEC) |
| [WF] walformat.html | §3 Recovery in full ("The scan stops at the end of the file or at the first invalid checksum. The mxFrame field is set to the index of the last valid commit frame … it initializes the nBackfill value to zero"); §1.3 "the shm file is never fsync()-ed", "not required to recover the database following a crash" |
| [FF] fileformat2.html | §1.6 X/M/K for table leaves and index cells (exact formulas as used in `Btree.lean`), "minimum fanout of 4 for index b-trees", "all children of an interior b-tree have the same depth", the left/right key rule; §1.5 freelist reuse; §1.2 single use; §1.7 next pointer, zero at the end; §4.1 frame validity (salt match and cumulative checksum); §4.3 checkpoint (xSync, transfer, xSync); §4.4 "salt-1 value is incremented and the salt-2 value is randomized" |
| [WAL] wal.html | §2 "A COMMIT occurs when a special record indicating a commit is appended to the WAL"; §2.1 automatic checkpoint at 1000 pages; §2.3 "Writers sync the WAL on every transaction commit if PRAGMA synchronous is set to FULL but omit this sync if … NORMAL", "transactions are no longer durable and might rollback following a power failure or hard reset"; §4 "The WAL file is part of the persistent state of the database" |
| [AI] autoinc.html | the ROWID-selection paragraph (max + 1; 1 if empty; random above 9223372036854775807; SQLITE_FULL after a reasonable number of attempts) and the reuse sentence |

## 12. What this result does not claim

- It does not show that A0–A6 hold for `K_sqlite`. No template program for writes was encoded or run.
- The crash results are exhaustive only on the stated small instances of standalone S-level models. They are not theorems about every instance, nor about the template's heads.
- The cost results are `#eval` values on tiny domains, plus FS-12.7 row arguments. They are grades at χ = coop only (L-96), and transfer to RAM time only under Hyp-E (L-8).
- It is not independent validation. SQLite and its documentation are public, and the author knew the foundation before writing the SPEC.
- It does not cover concurrency, multi-reader WAL, TRUNCATE/PERSIST modes, rollback-mode NORMAL, REAL values or the SQL layer (SPEC §9).
