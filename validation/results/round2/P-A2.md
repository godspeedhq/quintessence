# Stage D result: P-A2, multi-version store with snapshot isolation, time travel and horizon GC

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §A2; SHA-256 `f23f5fad…9569`, equal to the hash committed in `validation/commitments.md` |
| Template | `K_mv` (τ = frozen, κ = opaque, ν = strict) over any FS-16.4 admissible backend |
| Lean | `Quintessence.Validation.PA2.SI` (partly kernel-checked), `PA2.Crash` and `PA2.Vacuum` (written, **not checked**), `PA1.MediumD` (checked) |
| **Outcome** | **Accommodated (informal).** Every operation takes atoms only, so A2 is a well-formed FS-13 subject. Snapshot isolation is exact: the write-skew history commits both transactions and the lost-update history aborts the second; both are kernel-checked on L0E. The crash obligations follow from FS-16 (D1–D7) for every admissible backend. The challenge's medium model D is proved equal to FA-2's crash relation at block granularity. Three obligations rest only on informal arguments: (i) the `as_of` bound, logarithmic in the versions of `k`, needs a jump-pointer chain that is not encoded (the encoded template is linear); (ii) the bound "a commit writes O(\|W_T\|) + O(1) blocks" cannot be stated in FS-12 at all, and **the only backends proved admissible (`cowSt`, `redoSt`) rewrite the whole state on every commit**, so it holds only for an incremental backend that is argued but not proved; (iii) torn writes (D_T) are outside FA-2. With only the proved backends, the result would be "Accommodated at unacceptable cost" |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of MVCC (and of Berenson et al. 1995) was not removed. The construction uses only FS¹¹. No frozen file and no existing file was changed; all Lean is in new files. P-A2 was built on its own. It shares only `PA1/MediumD.lean`, a challenge-independent lemma about the medium model, with P-A1 and P-A3.

**Resource note.** Lean work was stopped early, as the brief requires, after the watchdog killed the check of `PA3/Log.lean` for low free RAM (§6). This file's status column reflects that: `Crash.lean` and `Vacuum.lean` exist but are **not** machine-checked.

## 1. Subject `S_MV` (FS-13) and interpretation choices

**Signature.** Keys `K = Str`, values `V = Str`, timestamps `Int` (always ≥ 0). Entities: transactions.
- `τ_MV = {Clock(n), Floor(f), Active(T, s), Buf(T, k, del:Bool, v), Cur(k, b, del, v, T), Old(k, b, e, del, v, T), Committed(T, c)}`.
- A version `(k, val, begin, end, txn)` is an `Old` fact with `end = e`, or a `Cur` fact with `end = ∞`. `del = true` is the tombstone ⊥.
- `init`: no facts (clock 0, floor 0).
- `Inv_MV` (L₀ sentences): V1 per key (`Cur` is functional in `k`; the `Old` intervals of `k` are disjoint and contiguous and end at `Cur`'s `b`); `Active` and `Committed` are disjoint; every `b`, `e`, `s` and `c` is ≤ `n`.

| Op | Arg | Ret | Fail (priority) | Outcome |
|---|---|---|---|---|
| `begin` | `()` | `T` | — | fresh `T`; `start_ts = n+1`; `n := n+1` |
| `write` / `delete` | `(T, k, v)` / `(T, k)` | `()` | `NotActive` | `W_T(k) := v` / `⊥` |
| `commit` | `(T)` | `{c}` or `∅` (= `WriteConflict`) | `NotActive` | first-committer-wins as in A2. On conflict `T` is aborted and nothing else changes. Otherwise `c = n+1`, every `k ∈ dom(W_T)` gets its current version closed at `c` and a new `(k, W_T(k), c, ∞, T)` |
| `abort` | `(T)` | `()` | `NotActive` | `T` and `W_T` are dropped |
| `set_floor` | `(f)` | `()` | `Decreasing` > `Ahead` | `F := f` |
| `vacuum` | `()` | `()` | — | A2's rule with `h = min({s : Active(·, s)} ∪ {F})` |

| Observer | Arg | Out |
|---|---|---|
| `read` | `(T, k)` | `{v}`, or `∅` for absent/⊥ (own buffer first, else the snapshot at `start_ts(T)`) |
| `as_of` | `(t, k)` | `{("tooold", "")}` if `t < h`; otherwise `{("val", v)}`, or `∅` if absent/⊥ |

**Interpretation choices.**
1. **WriteConflict is a success outcome that aborts `T`.** A2 says "abort with `WriteConflict`". An FS-13 failure must leave the state unchanged, and that would leave `T` active and holding the horizon. So the conflict is a return value, decoded from an empty output.
2. **`set_floor` may not run ahead of the clock (`Ahead`).** A2 says only that `F` is "administratively set, monotonically non-decreasing". If `F` may exceed the last assigned timestamp, the following happens: vacuum at `h = F` removes versions; a transaction that begins later has `start_ts < F`; that transaction's snapshot has lost versions, so V2 and "no version visible to an active snapshot is removed" cannot both hold. This is a **gap in A2's text**. The guard narrows the operation (allowed by G5) and does not widen any outcome set.
3. **"Previously assigned" and "present on the medium" are read through α.** A timestamp assigned in a state that a crash discarded was never released (D3, D4) and is not in the recovered state. FS-16 D1 says the committed sequence continues from the recovered state, so such a value may be assigned again. The literal byte-level reading ("any bytes still on the medium") fails for both proved backends: the inactive copy-on-write slot and the redo log keep discarded bytes. Meeting that reading would need an epoch-qualified design (FS-16.3 D7 sketches one). No allowed outcome depends on the difference, because no client ever saw the discarded value.
4. **Active transactions survive crashes.** Each `begin`/`write` is a durable commit, so a transaction that had not requested commit is still active after recovery, with its buffer. A2's allowed set constrains only the committed set `S`. A transaction whose `commit` was lost is active again, exactly as before the request: its commit leaves no trace. The client may retry or abort it. This is recorded as a reading of A2, which does not say whether a crash aborts open transactions.
5. **Time is the logical counter.** `ts ∈ ℕ` is the `Clock` fact; FS-13 has no ambient clock.

## 2. Template `K_mv`

### 2.1 Heads and script

There is one MO1 by `p_K`, frozen: `Clk(n:Int)` 7, `Flr(f:Int)` 8, `Act(T:Ident, s:Int)` 9, `Buf(T, k:Str, del:Bool, v:Str)` 10, `Cur(k, b:Int, del:Bool, v:Str, T)` 11, `Old(k, b:Int, e:Int, del:Bool, v:Str, T)` 12, `Done(T, c:Int)` 13. A missing `Clk` or `Flr` fact reads as 0. Seven programs are installed in the same meta-commit (`begin` 14, `write` 15, `delete` 16, `commit` 17, `abort` 18, `set_floor` 19, `vacuum` 20). Each is sealed exactly on its `W`. `α` reads `F|{7..13}` and renames nothing: `Committed = Done`; `Active = Act`; `Old` and `Cur` as stored.

### 2.2 Programs (all L₀; no witnesses, no client computation)

- **`begin`**: mints `z`. It deletes `Clk(n)` and inserts `Clk(n+1)` and `Act(z, n+1)`. Out `{z}`.
- **`write` / `delete`**: guard `NotActive` (`∃s Act($0, s)`). They replace `Buf($0, $1, ·, ·)` with the new entry.
- **`commit`**: guard `NotActive`. `conflict := ∃k (Buf(T, k, ·, ·) ∧ Cur(k, b, ·, ·, ·) ∧ start_ts(T) < b)`. This is exact first-committer-wins: a committed `T′` with `commit_ts(T′) > start_ts(T)` that wrote `k` makes `Cur(k).b ≥ commit_ts(T′)`, and vacuum never removes such a version (§3.2).
  - Always: delete `Act(T, ·)` and `Buf(T, ·, ·, ·)`.
  - When `¬conflict`: replace `Clk(n)` with `Clk(n+1)`. For each buffered `k`, move `Cur(k, b, d, v, t)` to `Old(k, b, n+1, d, v, t)` and insert `Cur(k, n+1, del, v, T)`. Insert `Done(T, n+1)`.
  - Out `{c : Done(T, c)}` on the post-state.
- **`abort`**: guard `NotActive`; it deletes `Act` and `Buf`.
- **`set_floor(f)`**: guards `Decreasing` (`¬∃g Flr(g) ∧ f < g`) and `Ahead` (`f ≤ Clk`). It replaces `Flr`.
- **`vacuum`**: it deletes `Old(…, e, …)` with `e ≤ h`, and `Cur(k, b, true, …)` with `b ≤ h`. Here `x ≤ h` is `x ≤ F ∧ ¬∃(T, s) (Act(T, s) ∧ s < x)`.

**Observers.**
- `Q_read`: `Buf(T, k, false, v)`, else, when there is no buffer entry, `vis(k, start_ts(T), v)`.
- `Q_as_of`: tagged `tooold` or `val`, using `vis` and `t < h`.

Here `vis(k, t, v) := Cur(k, b, false, v, ·) ∧ b ≤ t  ∨  Old(k, b, e, false, v, ·) ∧ b ≤ t < e`.

### 2.3 Invariants of `K`

V1 is kept by construction: a commit closes `k`'s current version exactly at the new version's `begin`. Vacuum removes only a prefix of a chain, or a whole chain ending in a tombstone at or below `h`. The `Inv_MV` sentences are not installed as constraints (κ = opaque, so no T2). They are kept by the programs [IA].

## 3. Obligations

### 3.1 FS-14 clauses (τ = frozen, ν = strict, κ = opaque, every allocator)

| Clause | Argument | Status |
|---|---|---|
| A0 | One meta-commit by `p_K`; `α(σ₀) = init`; frozen heads; seals name the script's programs | IA. `install_ok` was **not** kernel-checked (it failed as `decide` and was not re-run as `rfl`). Every kernel-checked `r*_out` evaluates `invoke` on `σ₀`, which implies that the install succeeded with these programs at 14–20 |
| A1 | `α` reads `V_K` only, has no Ident constants, and is equivariant | IA |
| A2 | Each program's effect is one S-outcome (§2.2). A non-honest invocation is an invocation of some `τ(o)` with some arguments, and the programs take no witnesses, so every admitted commit on `V_K` is an S-operation | IA; MC-inst (SI runs) |
| A3 | (a) every success condition of S is the program's guard set; (b) failure labels follow S's priority | IA; MC-inst (`never_twice`; `floor_rules` written, unchecked) |
| A4 | `Q_read` and `Q_as_of` equal S's observers on `α` | IA; MC-inst (`ws_reads`, `ws_final`, `lu_rejected`) |
| A5 | New entities are exactly `begin`'s minted `T` | IA |
| A6 | §4 | IA (coop only) |

### 3.2 A2's own obligations

| # | Obligation | Status |
|---|---|---|
| V1 | Interval discipline | IA (§2.3) |
| V2 | Snapshot consistency: `T` sees exactly the transactions with `commit_ts ≤ start_ts(T)`, in order | IA: a version is visible at `s` iff its `begin ≤ s < end`, and each commit writes one version per key at its own `c`. MC on the runs (`ws_reads`, `ws_final`) |
| V3 | Monotonic timestamps, also across crash and restart | IA from FS-16 D1 (whole-state recovery restores `Clk`) under choice 3. MC-inst: the next `begin` after either recovered state gets `Clk + 1` (`Crash.candidates`, **unchecked**) |
| V4 | Vacuum preserves `as_of(t, k)` for `t ≥ h` | IA: a removed `Old` has `e ≤ h ≤ t`, so it is not visible at `t`; a removed tombstone chain is ⊥ at every `t ≥ h`. `Vacuum.vacuum_safe` checks `t ∈ [6, 9]` for both keys (**written, unchecked**) |
| Vacuum safety | No version visible to an active snapshot or at any `t ≥ h` is removed | IA (`h ≤ start_ts(T)` for every active `T`). FCW stays exact: a version with `b > start_ts(T)` has `e > b > h`, so it is never vacuumed |
| SI exact | Write skew ALLOWED (both commit); lost update REJECTED | **MC** (`SI.ws_both_commit`, `SI.ws_final`: x = y = "0" after both commit from x = y = "1"; `SI.lu_rejected`, `SI.lu_no_trace`). The serial outcomes (one aborted or run alone) are reachable by `abort`/single-commit runs [IA]; so both outcomes of the write-skew test are reachable |
| `as_of` never wrong; `t < h` only `TooOld` | IA (the `tooold` branch is exactly `t < h`); `Vacuum.vacuum_safe` (**unchecked**) |
| Identity | Key = `k`; version = `(k, b)` (`Cur`/`Old` key); a transaction is committed at most once (`Act` is removed at commit) | IA; MC (`SI.never_twice`) |
| Cost: `read`/`as_of` | Independent of other keys; logarithmic in versions of `k` | **Partly.** Independence of other keys holds: each atom has `k` ground, so (A1) scans only `k`'s versions. The encoded template is **linear** in `k`'s versions. A log bound needs the jump-pointer chain of §4 [IA, not encoded] |
| Cost: commit blocks | O(\|W_T\|) + O(1) medium blocks | **Not expressible in FS-12; informal for an unproved backend; false for the proved ones** (§5) |

### 3.3 Persistence obligations (challenge §0.2, §0.3 and A2's failure semantics) against FS-16

| Obligation | How FS-16 meets it | Status |
|---|---|---|
| §0.2(2) `α` depends only on durable content | `α_S ∘ M.recover`; `recover` is a function of the image | Def |
| §0.2(3) recovery built from primitive actions | `M.repair : List (Act V)` (write/flush) | Def |
| Medium D | `DCrash d p img :≡ ∀a, img a = d a ∨ (a, img a) ∈ p` is **equal** to FA-2's crash relation, and barrier = FA-1 | **MC** (`PA1.MediumD.D_iff_crashSubset`, `D_is_fmReorder`) |
| D_T (tearing) with declared SA | Not covered: FA-2 has no torn blocks. It holds if every backend block is one sector (facts no larger than a sector), or with a backend whose commit record is a single sector written in its own epoch | **Informal / open** |
| §0.3 G4: all fault schedules | `crash_event` is quantified over every crash point `k`, every image the failure model allows, and every number of interrupted recoveries | **MC** for the generic lemma (`Persistence.crash_event`, existing). The A2 instance `Crash.commit_crash_all` is **written, unchecked** |
| (a) `S ⊇` acknowledged commits | D2/D3: `serial_D2_eqE`, `persist_ack_durableE` (MC-T26(f), (h′) on L0E) | MC (existing) + IA (instantiation) |
| (b) `S ⊆` requested; (c) downward closed | FA-5: at most one commit in flight, and every commit is atomic (SC-1) | IA from MC-T26(a) |
| Non-members leave no visible trace | D1 whole-state recovery; a conflict-aborted commit changes only `Act`/`Buf` | MC for the abort case (`SI.lu_no_trace`); IA for crashes |
| Commit acknowledged only after durable | D3 | Def + MC-T26 |
| Vacuum interrupted | Vacuum is one commit, so it is atomic (SC-1) | IA |
| Next ts > every ts on the medium | D1 restores `Clk`; reading of choice 3 | IA |
| §0.1 `NoSpace` | FA-4 assumes an unbounded address space. Exhaustion is a D7 fault on the request; the abstract state is unchanged | IA; **G3 note**: FA-4's unbounded address space is an assumption beyond D |
| §0.3 G3 assumptions | FA-1 (= D's barrier), FA-2 (= D, proved), FA-3, FA-4 (incl. unbounded address space), FA-5 (seriality), FA-6 (no corruption, which matches D), FA-7 (no rollback). The challenge permits only SA beyond D. FA-4's address space and FA-5 are extra; FA-6/FA-7 match D, which has no corruption or rollback | Declared here |
| §0.3 G1 | No core change; persistence is FS-16, which is generic | Met |
| §0.3 G2 | Not a blob: one fact per version. The commit writes O(\|W_T\|) facts, but blocks depend on the backend (§5) | Met for facts; blocks §5 |

## 4. Costs (FS-12, χ = coop; L-96: nc unvalidated)

**Reference.** An MVCC store with per-key version chains in a balanced index: `read`/`as_of` O(log V_k), commit O(\|W_T\|), begin/abort O(1) (abort O(\|W_T\|)).

**Host work (E₀, FS-12.7) [IA].**
- **`begin`, `write`, `delete`, `abort`, `set_floor`**: O(1), or O(\|W_T\|) for abort. Every atom has a ground key.
- **`commit`**: the encoded version re-evaluates the closed sentence `noC` (cost O(\|W_T\|)) inside each per-key delta row, so it costs **O(\|W_T\|²)**. FS-12.7 (C) charges `ψ` once per row of `φ`, and L₀ has no `let`. A linear version would need the conflict decided before the deltas, and the only per-invocation pre-pass is the guards, which would have to *fail*, against choice 1. So `commit` is at grade `|W_T|` against the reference. A2 bounds commit blocks, not commit work, so this is not an A2 failure.
- **`read`/`as_of`**: `tooOld` scans `Act`, which is O(#active) and independent of keys. `vis` scans `k`'s `Old` facts, which is **O(V_k)**. **Log design [IA, not encoded]**: add `Jmp(k, b, jb)` and `Dep(k, b, depth)` per version, filled at commit time by Myers' rule for random-access stacks. Each version then gets one jump pointer and O(1) E₀ work, computed with `+`/`−` and comparisons only. `as_of(t, k)` becomes a TC whose start is ground (`Cur(k)`'s `b`) and whose edge relation is deterministic: take the jump if its target's `begin > t`, otherwise take `prev`. FS-12.7 (TC)(ii) charges `Fwd_all`, which is the length of that path, O(log V_k). Vacuum deletes only a prefix of the chain. A jump into the deleted prefix is compared as an integer and never followed, because a search for `t ≥ h` ends before any version with `end ≤ h`. This removes the linear term.
- **`vacuum`**: O(\|Old\| · \|Act\|) as written. A2 states no bound for it.

**Storage.** Θ(total versions + \|Act\| + Σ\|W_T\| + committed transactions). `Done` grows by one per commit. It could be dropped after the return, if a side head records the result.

**A6-w.** There are no witnesses.

## 5. The block-write bound and the backend (the main caveat)

A2 requires that "a commit writes O(\|W_T\|) blocks plus O(1), independent of the store size".
- **FS-12 cannot state this.** It charges E₀ steps, cells of `Δ` and live facts. It never counts device writes, and FS-16 "names no physical mechanism".
- **The proved backends fail it.** `cowSt` writes the whole encoded state into the inactive slot and then switches the root; `redoSt` logs the whole state and checkpoints it. Both use one block per fact and per allocated Ident (`C44.Persist.enc`), so every commit writes Θ(\|σ\|) blocks. These are the only admissible backends with proofs (MC-T26(e) on L0E: `persist_cow_instanceE`, `persist_redo_instanceE`).
- **An incremental backend is permitted but unproved.** FS-16.4 admits every backend proved `CorrectEq`, and `prog d σ′` sees the image and the target state, so it can write `Δ = σ \ σ′, σ′ \ σ` only. **Design [IA]**:
  1. write `Δ`'s redo records and the new Idents into a log region; barrier;
  2. write a one-block commit record (epoch, sequence number); barrier; acknowledge;
  3. apply `Δ` in place at per-fact home addresses (a hash-addressed table on the medium); barrier;
  4. clear the commit record.

  Recovery replays a present commit record, which is idempotent. All of this is inside `prog`/`repair`, as FS-16.4's fifth bullet requires. That is O(\|Δ\|) + O(1) blocks, with expected O(1) per fact for the table, and `\|Δ\| = O(\|W_T\|)` for a commit. Under SA with a one-sector commit record, the same design also handles D_T. **No Lean proof of this backend exists**, so the cost obligation is informal. With only the proved backends, A2 would be **Accommodated at unacceptable cost**.

## 6. Machine-checked artefacts

**Checked, with peak memory.**
- `formal/lean/Quintessence/Validation/PA2/SI.lean`: one watchdog run (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor), **peak 8 915 MB, 421 s, not killed**, one error. The error was `install_ok`, stated with `decide`; `MRes` has no `Decidable` instance. Everything else passed by `decide +kernel`:
  - `r1_out`, `r4_out`, `r5_out`, `r6_out`;
  - `ws_reads`, `ws_both_commit`, `ws_final`;
  - `lu_rejected`, `lu_no_trace`, `never_twice`, `allOk`.

  `install_ok` was then changed to `rfl` (C9's form), and an unused definition was removed. **That edit was not re-checked.** `si_reachable` depends on `install_ok` and is therefore not certified.
- `PA1/MediumD.lean`: **peak 232 MB, 3 s, no errors** (`D_iff_crashSubset`, `D_is_fmReorder`). A `set_option linter…` line was added afterwards.

**Written, not checked** (Lean work was stopped after `PA3/Log.lean` was killed for `lowfree` at 14 588 MB):
- `PA2/Crash.lean`: the backend-generic `commit_crash_all` (every `Correct fm M`, every crash point, recovered state ∈ {before, after}, after if past `ackAt`) and the concrete `cowSt`/FM-R crash run `cow_commit_crash`;
- `PA2/Vacuum.lean`: time travel, `vacuum_safe` (V4 and `TooOld`), `floor_rules`, `reinsert`.

Nothing is `#guard`-only. There is no `sorry`, `admit`, `axiom` or `native_decide` in any of these files.

**Open:**
- A0–A5 over all reachable states;
- V2/V4 as theorems;
- the jump-pointer encoding;
- a proved incremental backend;
- D_T;
- every cost theorem;
- χ = nc.

## 7. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Full version history above `h`, buffers, floor and clock |
| 2 | Identity preservation | Key = `k`; version = `(k, begin)`; transaction = minted Ident, committed at most once (MC) |
| 3 | Relationship preservation | Version chains are implicit in `(k, b, e)`; snapshot visibility is the interval rule |
| 4 | Operational completeness | All A2 operations and observers are encoded |
| 5 | Semantic correctness | Exactly SI: write skew allowed, lost update rejected (MC). V2/V4 are IA |
| 6 | Invariant preservation | IA (§2.3); κ = opaque, so no T2 |
| 7 | Composability | Sealed frozen heads; another extension can read `as_of` |
| 8 | Computational complexity | Grade O(1) except commit (`\|W_T\|`, encoding artefact) and `as_of` (V_k → log V_k only with the unencoded jump pointers); coop only |
| 9 | Storage complexity | Θ(versions + active state); blocks per commit Θ(\|σ\|) with the proved backends, O(\|W_T\|) with the informal one (§5) |
| 10 | Failure semantics | Crash: FS-16 D1–D7 under FA-1..FA-7, D = FA-2 (MC); A2 instance written, unchecked; D_T open; logical failures deterministic (MC) |

## 8. What this says about the foundation

- **Positive.**
  - An interactive, multi-operation transaction protocol fits FS-13 when every operation takes atoms. The transaction is an entity, and its buffer is ordinary facts.
  - The exact isolation level is decided by the program text alone: first-committer-wins is one L₀ sentence.
  - The challenge's medium model D is *the same* crash relation as FA-2, so FS-16's backend-generic theorems carry over without a new assumption, at block granularity.
- **Negative.**
  - FS-12 has no notion of device I/O, so the block bounds every persistence challenge states are outside the cost model.
  - The only proved backends are whole-state, which is serialisation-like at the device level, so these bounds fail for them.
  - FA-2 excludes torn writes, so D_T needs a backend this repository does not have.
  - `Out` reads the post-state (round-1 limit 5), and L₀ has no `let`, which costs a factor of `|W_T|` on `commit`.
  - A2's text has a gap (an unrestricted floor) that the construction had to close by narrowing.

> **Orchestrator verification (2026-12-14).** Re-checked one file at a time with `scripts/leancheck.ps1` (20 GB cap; stops when free RAM < 5 GB):
> - `PA2/SI.lean`: 0 errors, peak 8.9 GB, 414 s. This certifies `install_ok` (now `rfl`) and the file's other theorems, including `si_reachable`, which the agent could not re-check.
> - `PA2/Vacuum.lean`: 0 errors, peak 12.4 GB, 431 s.
> - `PA2/Crash.lean`: 2 errors in `res1`/`res3` (the `rw` target was not syntactically `outR r1`/`outR r3`). Fixed by the orchestrator with `show (outR rN).isSome = true by rw [...]; rfl`, which changes no statement. Now 0 errors, 861 MB.
