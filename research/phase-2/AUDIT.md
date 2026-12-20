# Phase 2 audit: do the theorem statements match the claims?

*2026-12-20. Independent auditor. I wrote none of the files audited. Inputs: `DIRECTIVE.md`, `README.md`, `WP1-WP2.md`, `WP3-WP4.md`, `WP5-fdb-analysis.md` (Lean-target sections), `WP5-WP6-lean.md`, `formal/lean/Quintessence/Phase2/{Memory,MinInfo,Failure,Paging,OrderedKV,Essences}.lean`, and `formal/lean/Quintessence/Persistence/{Contract,Device,Abstract}.lean` (F-010 definitions used by WP3/WP4). Lean was not re-run. The orchestrator's check is taken as given: 0 errors; no `sorry`, `admit`, `axiom` or `native_decide`; axioms ⊆ {propext, Classical.choice, Quot.sound}.*

Labels:
- **[MC]**: what the Lean statement says, read from the source.
- **[IA]**: my judgement.
- **[Lit]**: background knowledge I did not check against a source here.

Verdicts:
- **OK**: the statement says what the report says.
- **OK-c**: correct and non-vacuous, but the report's wording needs the caveat given.
- **OVERCLAIMED**: the report's headline reading is stronger than the statement, or the statement cannot tell apart the cases the claim is meant to tell apart.
- **VACUOUS**: the hypotheses cannot be met, or the conclusion holds by definition alone.

---

## Cross-cutting findings (read these first)

1. **"Minimum information" depends on the chosen `obs`.** [MC] `ObsEq` is defined from one observation function `obs`. [IA] For memory whose observation shows every cell (`flatM` has `obs := id`, as do `storeM` and `kvM`), `ObsEq` is equality on states. Then the "minimum" is the whole reachable memory content. The gap between state and class in `parity_separation` comes entirely from a hidden counter field. So "the minimum is the observational class" is correct. But "the minimum is usually much smaller than memory" is not shown for memory-like observations.

2. **`MemM` is a generic deterministic Moore machine, not memory.** [IA] Every WP1/WP2 result holds equally if a derived structure (a queue, a B-tree, a KV store) is taken as the `MemM` directly. So the Lean cannot tell D1 ("memory is the right middle layer") apart from its alternative ("preserve derived structures directly"). The memory-specific results are `paging_correct`, `Client.client_same` and `paged_refines`. They show that memory is *sufficient* as a middle layer, not that it is the right one.

3. **The `HReach` crash rule contains its own conclusion.** [MC] The `crash` constructor takes `Mech.recover dev.dur = some (M.run h' s₀)` with `h' = h ∨ h' = h ++ [t]` as a *premise*. So, at crash nodes, the recovery equation and the prefix property in `hreach_safe` and `ack_prefix` hold by construction. A badly behaved crash outcome is not a counterexample. It is simply not an `HReach` node. [IA] The real content is in `sys_to_hist`, which shows every F-010 `SysReach` configuration has such an annotation, using `crash_event`. Together they say something. `ack_prefix` alone mostly does not.

4. **`cost_only` does not use commutativity, does not use validity, and removes all concurrency.** [MC] `cost_only σ init log` holds for *every* `log : List ETxn`, whether or not it validates. `act` is arbitrary: no `CommAct` hypothesis. `expandLog` rewrites each transaction's read version to `rv := i`, its own commit position, and expands each merge against the *commit-point* state. [IA] Consequences:
   - `SerialOK` is trivial: each expanded transaction validates against an empty suffix (`simp [valid, conflictFree]`).
   - The "plain" log is a serial replay that no concurrent plain-B client could have issued: a client reads at its own `rv`, not at its commit point.
   - The same theorem would "prove" that *any* deterministic server-side state transformer is a cost-only essence. That includes non-commutative merges and arbitrary stored procedures.

   So it cannot be what separates M and S from operational essences. `expanded_commit_transparent` (also free of `CommAct`) carries the actual one-way OCC content: if the plain transaction expanded at the snapshot validates, so does the essence transaction, with the same effect. That is "essences only remove aborts", per transaction.

5. **The failure models in the impossibilities are total adversaries.** [MC] FM-L is `⟨reorderCrash, reorderCrash⟩`: a flush may persist *no* pending write, forever. FM-C lets a crash leave any image. [MC] `lostFlush_no_durability` gives `s = s'` for *every* target code `s'`. So under FM-L, ack-durability plus one clean recoverable image forces the code type `D` to be a subsingleton. [IA] The "for every encoding / every faithful scheme" generality in `lostWrites_*` comes for free. The faithful-scheme hypothesis is not needed beyond turning "different codes" into "observable effect". The results do not reach bounded or probabilistic lost-write models.

6. **Single-instance cost evidence.** [MC] The only machine-checked cost facts are `decide` evaluations: LRU/MRU on one cyclic scan (k = 2 and k = 3), and one steal example (k = 1, two pages). Everything general about cost is cited [Lit].

7. **The KV model's reads carry no values.** [MC] `Txn` has a read *key list*, and `writes` are constants. Transactions do not compute writes from what they read. Isolation appears only as `commit_reads_current`. There are no range reads, no phantoms, no read-your-writes, no MVCC window and no byte limits. Value size is unbounded: a page is `Nat → Val` whatever `P` is, and `P = 0` puts all of memory under one key.

---

## WP1–WP2 (Memory.lean, MinInfo.lean)

### `faithful_iff_refines`: **OK**
- [MC] `(∃ recon : D → List Op → Obs, ∀ s, Reachable s → ∀ ops, recon (f s) ops = obs (run ops s)) ↔ Refines f`, where `Refines f := ∀ s t, Reachable s → Reachable t → f s = f t → ObsEq s t`.
- [IA] This is the factorization lemma, and it matches the report. Caveats the report already states:
  - reachable states only;
  - `recon` is noncomputable (`Classical.choose`);
  - relative to `obs` (finding 1).

  Not vacuous: `idScheme` and `parity` give models on both sides.

### `minimum_information`: **OK-c**
- [MC] `Refines behaviour ∧ ∀ {D} (f : State → D), Refines f ↔ ∃ g, ∀ s, Reachable s → g (f s) = behaviour s`.
- [IA] Correct. "Minimum" is meant only in the kernel order (the partition an encoding induces), and the report says so. It is close to a tautology, since `behaviour` is by definition the function that faithfulness asks to reconstruct. The bit-count reading (⌈log₂ k⌉) rests only on `card_classes_le`, a list-cardinality inequality, and the report labels it informal. Finding 1 applies: for flat memory, the minimum is the full contents.

### `coarser_not_faithful`: **OK**
- [MC] Given reachable `s, t` with `f s = f t` and `¬ ObsEq s t`, no faithful `recon` exists.
- [IA] A direct corollary. The hypotheses can be met (`parity`, constant `f`).

### `schemes_agree`: **OK-c**
- [MC] For a faithful `σ`, any `cut`, any `h`: the `behaviour` of the snapshot restore, the log restore and the checkpoint+suffix restore all equal `behaviour (run h init)`.
- [IA] Correct, and immediate from the definitions:
  - the log scheme is exact by `rfl`;
  - the snapshot case is `σ.Faithful` applied to `run h init`;
  - the checkpoint case is `obsEq_run`.

  "Equivalence of schemes" here means equality of *meaning* only. It says nothing about size, cost or incrementality. It assumes a faithful `σ` exists, which `idScheme` supplies.

### `parity_separation`: **OK**
- [MC] For every `n`, some `(b, n)` is reachable. `(false,0) ≠ (false,2)`, both are reachable, they are `ObsEq`, `Refines Prod.fst`, and a constant encoding does not refine.
- [IA] Exactly as claimed. It is a toy: the "infinite raw state" is a hidden counter.

### `faithful_not_preserves_inv`: **OK**
- [MC] There exist `σ` and `Inv` with `Inv init`, `Inductive Inv`, `σ.Faithful`, and `¬ Inv (decode (encode init))` (on `hiddenBit`).
- [IA] A genuine limit, correctly stated. The positive escape routes (`inv_of_reachableDecode`, `inv_of_observational`, `sufficiency_inv`) are real.

## WP3 (Failure.lean)

### `memCow_correct`, `memRedo_correct`: **OK-c**
- [MC] `HonestFlush fm → CrashSubset fm → Correct fm (memCow M)`, and the same for `memRedo`. Both are built from `cow` / `redo` via `Correct.comap (fun s => [s]) List.head?`.
- [IA] Correct. But "every memory machine has a correct mechanism" holds only because the *entire state is one block* of unbounded type `M.State`. Under HA-CRASH that block is written without tearing. This puts a whole-state atomic write into the block abstraction. Composition with bounded pages is not done (the report says so). `Correct.comap` itself is a useful, general transport lemma.

### `ack_prefix`: **OK-c**
- [MC] `Correct fm Mech → clean d₀ → recover d₀ = some s₀ → HReach … d₀ s₀ d h → HReach … d (run h s₀) d' h' → clean d' ∧ recover d' = some (run (h ++ h') s₀)`.
- [IA] By finding 3, for crash steps the recovery equation is a premise of `HReach`, and histories never shrink by construction. Only `clean` and the commit steps carry content, via `hC.complete`. "Acknowledged" here means only "a configuration reached after a *completed* commit". A crash after the acknowledgement point but before completion is covered by `mem_crash_event`, not by this theorem. The meaningful pair is `sys_to_hist` + `ack_prefix`. Cite them together.

### `recovered_inv`: **OK**
- [MC] `Correct fm Mech → Inductive Inv → clean d₀ → recover d₀ = some s₀ → Inv s₀ → SysReach (toTSys M Inv G) … d₀ s₀ d s → Inv s`.
- [IA] Stated over F-010's `SysReach` (no annotation), so finding 3 does not apply. It is a one-line application of F-010 `sys_valid`. The hypotheses can be met via `memCow_correct`.

### `recovered_faithful`: **OK**
- [MC] `σ.Faithful → Correct … → recover d₀ = some init → SysReach … d₀ init d s → ∃ h, recover d = some (run h init) ∧ ∀ ops, obs (run ops (decode (encode s))) = obs (run (h ++ ops) init)`.
- [IA] It chains `sys_to_hist` / `sys_safe` with WP2 faithfulness, as claimed. "Committed prefix" means a committed *history*. Because the system is serial, this is the full history of effective ops.

### `lostWrites_operational`: **OK-c**
- [MC] `σ.Faithful → Reachable s → ¬ ObsEq s (step t s) → clean d → recover d = some (encode s) → ¬ AckDurable (fmLostFlush V) Mech`.
- [IA] Correct. The "every encoding" phrasing is true but costs nothing (finding 5): any mechanism with one clean recoverable image and two distinct target codes fails under FM-L. FM-L lets every flush be a no-op forever. The classification "operational, not representational" is supported, together with `counter_separation`, but only for this total-loss adversary.

### `corrupt_operational`: **OK-c**
- [MC] `σ.Faithful`, reachable `s, s', r` with `¬ObsEq r s`, `¬ObsEq r s'`, a clean `d` recovering `encode s`, and *some* image `e` recovering `encode r`. Then `¬ Atomic (fmCorrupt V) Mech`.
- [IA] Correct, and close to trivial given FM-C (a crash may leave `e`). It needs the mechanism to be able to denote a third, distinguishable reachable state. A machine with two classes and a mechanism that decodes nothing else is not covered (F-010's code-level `corrupt_no_atomicity` may still apply).

## WP4 (Paging.lean)

### `paging_correct`: **OK-c**
- [MC] `∀ P k (pol : CSys V → Nat) m ops, cRun P k pol ops (initC P m) = fRun ops m`.
- [IA] Correct, with a sound invariant (`Rel` = overlay view + `Good`). The claim "*any* eviction policy" needs a caveat. The policies covered are:
  - deterministic;
  - functions of the current physical state (cache order, disk, io);
  - demand paging with one victim per miss, falling back to the head frame.

  Not literally covered: history-dependent policies whose metadata is not in `CSys` (ARC/LRU-K ghost lists), offline policies (Belady needs the future), prefetching, background cleaning or write-back without eviction, and pinning or no-steal (the model *forces* an eviction when full). [IA] The proof is pointwise in the victim choice, so it would extend to all of these. That is not what is stated. There are no crashes: this is crash-free semantics.

### `Client.client_same`: **OK-c**
- [MC] For a Mealy-style `Client` issuing one `MOp` per input: `(pagedM P k pol m0).behaviour init = (flatM m0).behaviour init`.
- [IA] Correct. The claim "any memory machine implemented over flat memory" needs the encoding of multi-access operations as several inputs (the report says so). It is crash-free.

### `steal_breaks_atomicity`: **OK-c**
- [MC] For every `pol`, with `k = 1`, `P = 1`, memory all 0, and ops `[write 0 1, write 1 1]`: the disk image is neither all-0 nor the post-state.
- [IA] A single instance.
  - "Breaks atomicity" means the *raw durable store* is mixed. No recovery function is quantified. A recovery function that knew this transaction could map the mixed disk back to the pre-state. The intended meaning is "with no log, there is not enough information in general", which is informal.
  - "For every policy" holds because with `k = 1` and two pages the model must evict. A real no-steal system would block or abort a transaction larger than the buffer, which the model does not allow.

  Read it as: "a transaction whose footprint exceeds RAM forces steal or abort."

### `wal_contract`: **OK-c**
- [MC] `AbsContract walRel`, where `walRel S0 S1 acked r := ∃ D L, WalReach S0 S1 D L acked ∧ r = recoverU D L acked`.
- [IA] Correct and not vacuous (`WalReach` is inhabited, and `nowal_not_atomic` shows the rule matters). The model is abstract:
  - one transaction;
  - a log append is atomic and immediately durable;
  - `commit` requires `D = S1` (force);
  - write-back values are arbitrary;
  - **no link** to `CSys`, to F-010's `Img` / `Exec` / `CrashAfter`, or to arbitrary crash points within a device program.

  "Paging with steal composes with F-010's contract" holds only at the level of `AbsContract`. The report admits that "a full paged store over `Img` with `Correct` is not done".

### `semantics_same_cost_differs`: **OK-c**
- [MC] `cRun 1 2 lru (scan 3 3) … = cRun 1 2 mru (scan 3 3) …`, with io 9 and io 6 respectively.
- [IA] One instance by `decide`. It shows that cost depends on the policy. It does not show that locality must be structure-specific (see D4).

## WP5 (OrderedKV.lean)

### `kv_serial`: **OK-c**
- [MC] `∃ r, (run ops db).log = db.log ++ r ∧ (run ops db).current = storeM.run (r.map writes) db.current`.
- [IA] True by construction: `commit` either leaves the log alone or appends, and `current` is the fold of the log. It says nothing about isolation. "Serial semantics" must not be read as serializability. That is `commit_reads_current`.

### `commit_reads_current`: **OK-c**
- [MC] `valid cap db t = true → ∀ k ∈ t.reads, db.stateAt t.rv k = db.current k`.
- [IA] This is the backward-validation lemma, and it carries the real isolation content. For *point reads*, it matches FoundationDB's read-conflict check: conflicts against writes committed after the read version [Lit]. It does not match FoundationDB on:
  - range reads and phantoms;
  - snapshot (non-conflicting) reads;
  - read-your-writes;
  - `transaction_too_old`;
  - write conflict ranges (atomic ops, versionstamps).

  Because read values are not in the model (finding 7), "commit order is a serialization order" holds in the sense that reads at `rv` equal reads at the commit point.

### `paged_refines`: **OK-c**
- [MC] `1 ≤ cap → readMem P d db.current = m → readMem P d ((pagedM P d cap).run ops db).current = (flatM Val d).run ops m`.
- [IA] Correct, but serial only: `pagedTxn` uses `rv := db.log.length`, and `paged_commits` shows it always commits. Values are unbounded functions (finding 7), so the refinement says nothing about meeting FoundationDB's 100 KB value or 10 MB transaction limits. "Representational: adequate" holds for an idealised KV with unbounded values. With byte limits it also needs a P-sized page encoding, which is easy but not stated.

### `publish_atomic`: **OK-c**
- [MC] Given `1 ≤ cap`, `cellPtr (db.current root) ≠ some v'` and fresh `v'` pages, the run of `stageTxns v' xs ++ [flipTxn v']` gives:
  - each transaction has 1 write;
  - the log grows by exactly these transactions;
  - every intermediate version resolves to `resolve db.current`;
  - the final version and `current` resolve to `xs[i]?`.
- [IA] Correct, and the hypotheses can be met (an empty db). Caveats:
  - **Back to back.** The transactions run with no foreign commits in between. "Old state at every intermediate version" uses that; `stage_invisible` covers interleaving only at the store level.
  - **Blind flip.** The root flip has `rv := 0` and no reads, so concurrent publishers or a read-modify-write of the state are not arbitrated. Last flip wins, and a lost update is possible.
  - **Unbounded snapshot reads.** The reader side assumes a whole-state read at one version with an unbounded MVCC history. In FoundationDB, a reader of a large state needs immutable versioned pages plus no garbage collection during the read (not modelled).
  - **Size limit is a write count.** `cap` counts writes, not bytes or seconds.

  Within those limits, "the size limit is an implementation limit" is supported.

### `publish_no_mix`: **OK-c**
- [MC] The same hypotheses. For every `k ≤ ts.length`, the reader sees the old or the new state.
- [IA] A corollary with the same caveats. "Never a mix" applies only to readers who go through `resolve`, and only to versions inside the publication window.

### `snapshot_is_prefix`: **OK-c**
- [MC] `db.stateAt v = storeM.run ((db.log.take v).map writes) empty`.
- [IA] Definitional: `stateAt` is defined as the fold of `take v`. With `readonly_commit` (also definitional: `commit`'s first branch) and `stateAt_stable`, it supports "read-only transactions never abort and see a committed prefix" *in a model with no MVCC window*. The 5 s window, where FoundationDB read-only transactions *do* fail, is not modelled.

### `abort_witness`: **OK-c**
- [MC] `(commit cap db t).2 = false → t.writes.length ≤ cap → t.rv ≤ db.log.length → ∃ c ∈ db.log.drop t.rv, ∃ k ∈ t.reads, writesKey c k = true`.
- [IA] Correct, and essentially the contrapositive of `valid`. Reading it as "lock-free" needs two things:
  - retries take a fresh `rv`, so that the witness commit falls inside the retry's window (not stated);
  - a liveness argument over infinite executions (absent; the report says so).

  [Lit, unverified recollection] Real FoundationDB with several resolvers can abort a transaction because of writes of another transaction that was itself aborted by a different resolver. If so, "every abort witnesses a commit" is a property of the model, not of FoundationDB, and it should not be transferred.

## WP6 (Essences.lean)

### `merges_perm`: **OK**
- [MC] `CommAct act → l1.Perm l2 → applyMerges act s l1 = applyMerges act s l2`.
- [IA] Standard and correct.

### `merge_txns_any_order`: **OK-c**
- [MC] `CommAct act → ts.Perm ts' → ts.foldl (applyMerges act) s = ts'.foldl (applyMerges act) s`.
- [IA] Pure algebra. No OCC model is involved, and "validation needs no conflict between them" (L-M2 as planned) is not stated. It follows easily in `Essences` (merges register no reads) but is not proved. One `act` serves all keys.

### `retry_idempotent`: **OK-c**
- [MC] `CommAct → IdemAct → applyMerges (applyMerges s T) T = applyMerges s T`.
- [IA] Covers only a retry *immediately after* the first application. "Harmless after an unknown commit outcome" in practice means intervening transactions. With intervening merges it follows from `CommAct` (not stated). With intervening `set`s on the same keys it is false. The report should say "adjacent retry".

### `faa_snapshot_not_serializable`: **OK-c**
- [MC] For `s0 = 0`, `faa 1` and `faa 2`: the snapshot outputs `(0,0)` differ from `(0,1)` and from `(2,0)`.
- [IA] One instance by `decide`. "A merge with output cannot be conflict-free unless the store evaluates it at the serialization point" is an informal generalisation. No notion of "conflict-free" is modelled in this theorem.

### `mv_snapshot`: **OK-c**
- [MC] `StrictMonoN σ → mvRead σ (σ j) 0 s log = (log.take (j+1)).foldl setAll s`.
- [IA] Correct. But "P reduces to S plus layered versioned keys", so "P is an implementation remedy", is **not** formalised. `mvRead` replays the log directly. There are no versioned keys stored in B, no garbage collection and no window.

### `rank_not_local`: **OK-c**
- [MC] `¬ ∃ f : ℕ → ℕ, ∀ σ, StrictMonoN σ → ∀ j, f (σ j) = j + 1`.
- [IA] Correct and nearly trivial (two `σ` that give stamp 5 different ranks). It separates S from D as *functions*. Classifying D as "computational" (achievable at a cost) is supported only by `rank_dense` (computable from the whole prefix) plus [IA].

### `cost_only`: **OVERCLAIMED**
- [MC] `∀ σ init log, let plain := expandLog act σ 0 init log; (∀ t ∈ plain, IsPlain t) ∧ SerialOK σ [] plain ∧ current … plain = current … log`.
- [IA] See finding 4. The report says: "for every committed log with essences … a valid serial execution of the base store … M and S are cost essences. They never change committed meaning, only the abort set." The statement:
  - quantifies over *all* logs, valid or not;
  - gets `SerialOK` for free by setting every `rv` to the commit position;
  - expands at the commit-point state, which a concurrent plain client cannot see, so the expansion *hides* exactly the conflict that `merge_vs_expanded_abort` exhibits;
  - never uses `CommAct`.

  It therefore holds for any deterministic server-side operation and cannot certify that M and S *specifically* are cost-only. The supportable claim is weaker: "every essence history's final state is reachable by B under serial execution (B can always fall back to serial execution with more aborts)". The per-transaction claim "essences only remove aborts" is `expanded_commit_transparent` + `essence_valid_of_expanded_valid`, and is OK. For stamps, the expansion writes at the commit counter `σ i`, which a plain client cannot know before it commits (the report admits this).

### `merge_vs_expanded_abort`: **OK**
- [MC] With `σ = id`: `t1` and `t2` (blind merges on one key, `rv = 0`) both validate, and `expandTxn … 1 s0 t2` fails validation against `[t1]`.
- [IA] Correct. It expands at the read snapshot `s0`, which is the faithful plain-client emulation, so the abort-set difference is real.

---

## Verdict counts (33 headline theorems)

| Verdict | Count | Theorems |
|---|---|---|
| OK | 8 | faithful_iff_refines, coarser_not_faithful, parity_separation, faithful_not_preserves_inv, recovered_inv, recovered_faithful, merges_perm, merge_vs_expanded_abort |
| OK-c | 24 | minimum_information, schemes_agree, memCow_correct, memRedo_correct, ack_prefix, lostWrites_operational, corrupt_operational, paging_correct, Client.client_same, steal_breaks_atomicity, wal_contract, semantics_same_cost_differs, kv_serial, commit_reads_current, paged_refines, publish_atomic, publish_no_mix, snapshot_is_prefix, abort_witness, merge_txns_any_order, retry_idempotent, faa_snapshot_not_serializable, mv_snapshot, rank_not_local |
| OVERCLAIMED | 1 | cost_only |
| VACUOUS | 0 | — (no theorem has hypotheses that cannot be met. `kv_serial`, `snapshot_is_prefix`, `readonly_commit`, and the crash case of `ack_prefix` are largely definitional, but they are not empty) |

---

## What the phase report may claim

### Safe to claim
1. A preserved encoding admits faithful reconstruction of all future observations (on reachable states) **iff** its kernel refines observational equivalence. The observational class is the least faithful encoding in the kernel order (Myhill–Nerode, restated).
2. Faithfulness does not preserve invariants on hidden state. It does preserve observational invariants, and every inductive invariant when decode lands in reachable states.
3. Snapshot, full log and checkpoint+suffix (any cut policy) reconstruct the same behaviour, given a faithful snapshot.
4. F-010's storage contract transports along any encoding with a left inverse (`Correct.comap`). For any `Correct` mechanism, recovered states are states after committed histories and satisfy every inductive invariant (`sys_to_hist`, `recovered_inv`, `recovered_faithful`).
5. Demand paging with write-back gives exactly flat-memory results, for every state-based victim choice, every `k` and every `P`. With `k ≥ 1`, at most `k` frames are resident. Deterministic clients behave identically over paged and flat memory.
6. In an abstract single-transaction model, the WAL rule makes steal + force undo recovery atomic and ack-durable. Without it, atomicity fails.
7. In the OCC/MVCC model: validated transactions' read keys hold the same values at `rv` and at commit. Read-only transactions never abort (no window modelled). Paged flat memory refines flat memory for a serial client. Indirection publishes a state of any size using one-write transactions, and readers through the root see old or new, never a mix (back-to-back run, single publisher).
8. Commutative merges are order-independent. Idempotent ones survive an adjacent retry, and `+` does not. A fetch-and-add evaluated at a shared snapshot gives non-serializable outputs (one instance). Stamped MVCC reads equal committed prefixes. Dense rank is not a function of the stamp alone.
9. If a plain transaction expanded at its snapshot validates, the essence transaction validates with the same effect. The converse fails (`merge_vs_expanded_abort`).

### Must qualify
1. **"Minimum information"**: in the kernel order, and relative to `obs`. For memory that exposes every cell, it is the whole reachable content. Bit counts are an informal reading of a cardinality inequality.
2. **"Every memory machine has a correct mechanism"**: the whole state is one unbounded, block-atomic block, under HA-FLUSH + HA-CRASH. It is not composed with pages.
3. **`ack_prefix`**: cite it together with `sys_to_hist`. Its crash-case recovery equation is a premise of `HReach`. "Acknowledged" means a completed commit; for crashes during a commit after its acknowledgement point, cite `mem_crash_event`.
4. **"For every encoding" (lost writes / corruption)**: true but free. The failure models are total adversaries (a flush may persist nothing, forever; a crash may leave any image).
5. **"Any eviction policy"**: deterministic, a function of the physical state, demand paging, one victim per miss, eviction forced when full. The proof would generalise, but the statement does not.
6. **Steal/WAL**: one concrete steal instance, and "atomicity broken" means a mixed raw store. WAL is proved in an abstract single-transaction model, connected to F-010 only through `AbsContract`, with force commit and log appends atomic and durable on append.
7. **Cost/locality**: machine-checked only as `decide` instances (k = 2, 3; one scan). General bounds are [Lit].
8. **KV ↔ FoundationDB**: no key order, range reads, phantoms, read-your-writes, MVCC window, byte or time limits, durability, or multi-resolver behaviour. Unbounded values. Every FoundationDB correspondence is [Lit]/[IA].
9. **Publication**: back to back, one publisher, blind root flip, fresh version assumed, unbounded snapshot reads, no garbage collection. "Implementation limit" holds for a cap on *write count*.
10. **"Lock-free"**: Lean shows only that "every in-limit abort has a conflicting later commit in the log", in the model. No liveness theorem. Transfer to real FoundationDB is doubtful (multi-resolver false conflicts, `transaction_too_old`) [Lit].
11. **`retry_idempotent`**: adjacent retry only. Not with intervening `set`s.
12. **"P reduces to S"**: `mv_snapshot` replays the log. Versioned keys in B and window/GC are not formalised.

### Must not claim
1. **That `cost_only` shows M and S are cost-only *because of their algebra*, or that the expanded log is what a plain-B client would run concurrently.** The theorem holds for arbitrary logs and an arbitrary `act`, and it removes concurrency by rewriting every `rv`. At most claim: "B can realise every essence history's final state serially". For the abort-only direction, claim `expanded_commit_transparent`.
2. That the Lean shows a memory abstraction is *the right* (or a necessary) middle layer. WP1/WP2 hold for any deterministic machine, including derived structures preserved directly.
3. That the Lean shows locality is *structure-specific*. It shows only that cost depends on the policy in one instance. The cited Sleator–Tarjan result (LRU is k-competitive for every access pattern) even points the other way.
4. That paging, durability and the KV are composed in one theorem. A "paged, durable, crash-safe store over F-010's device" theorem does not exist. Neither does a "paged memory on FoundationDB under concurrency" theorem.
5. That `kv_serial` (or `snapshot_is_prefix`, `readonly_commit`) establishes isolation or FoundationDB behaviour. They are definitional in the model.
6. That FM-L/FM-C impossibilities say anything about realistic (bounded or probabilistic) lost-write or corruption models.

---

## D1–D4, as the Lean supports them (not the prose)

- **D1 (memory abstraction is the right middle layer): not decided by the Lean.** [IA] The Lean shows memory is *sufficient*:
  - every deterministic client of memory is preserved through paging (`client_same`);
  - flat memory is implementable on the KV (`paged_refines`);
  - minimum information is definable for any `MemM`.

  But `MemM` is generic, so preserving derived structures directly, or preserving only op histories (`logScheme`, `schemes_agree`), is equally faithful. The Lean supports "memory is an adequate middle layer; the alternatives are equally faithful and differ only in size and cost". It gives no theorem for "right" or "necessary".
- **D2 (Preserve/Reconstruct suffice): refuted as stated, refined.** [IA] Supported by:
  - one encode/decode pair suffices for meaning (WP2, `recovered_faithful`);
  - with bounded RAM, a per-page fetch/write-back interface is used and is correct for every state-based policy (`paging_correct`);
  - steal is forced once a footprint exceeds RAM (`steal_forced`, one instance);
  - an ordering obligation (WAL) is necessary and sufficient for atomicity in the abstract model (`wal_contract` vs `nowal_not_atomic`).

  Caveat: the three pieces are not composed in one theorem.
- **D3 (derived structures depend only on the memory abstraction): supported for meaning, refuted for cost by one instance.** [IA] `client_same` (meaning, every policy and every `k`), and `semantics_same_cost_differs` (cost depends on policy: 9 vs 6 I/Os in one instance). "Leaks for cost, not meaning" is fair. Its generality for cost is [Lit].
- **D4 (durability, locality, recovery are one generic layer): half supported.** [IA] Durability and recovery are generic in the Lean:
  - `Correct.comap`, `recovered_inv` and `ack_prefix`/`sys_to_hist` hold for every machine and every correct mechanism;
  - WAL correctness does not depend on write-back values or order, hence not on the policy.

  That locality is structure-specific is **not** shown. The Lean has only one policy-dependence instance, and the cited competitive-analysis literature suggests a generic policy is within a factor `k`. The safe verdict: "durability and recovery are generic (MC); whether locality is generic is open in the Lean, and the cost depends on the policy–pattern pair (one MC instance)."
