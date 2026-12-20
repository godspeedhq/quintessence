# Phase 2, WP3–WP4: partial failure and bounded memory

*2026-12-20. Lean 4.36 core only. No Mathlib, `sorry`, `admit`, user `axiom` or `native_decide`.*

Files:
- `formal/lean/Quintessence/Phase2/Failure.lean` (WP3; imports `MinInfo`, `Persistence.ShadowRoot`, `Persistence.RedoLog`)
- `formal/lean/Quintessence/Phase2/Paging.lean` (WP4; imports `Memory`, `Persistence.Abstract`)
- `formal/lean/Quintessence/Phase2/AxiomsWP34.lean` (axiom audit)

No existing file was edited. `Quintessence.lean` is unchanged, so these files are not in the default build target, as with WP1–WP2. WP3 builds on F-010 and does not redo it: `SysReach`, `Correct`, `crash_event`, `sys_safe`, `sys_valid`, `cow_correct`, `redo_correct`, `lostFlush_no_durability` and `corrupt_no_atomicity` are used as they stand.

## WP3: partial failure

### Construction

- **Bridge.** `toTSys M Inv G` is an F-010 `TSys`:
  - transactions are the machine's ops;
  - `Valid = Inv`;
  - `Admissible = G`, a guard; use `fun _ _ => True` for total ops;
  - `apply = step`.

  An inductive invariant gives F-010's `Preserves` for any guard. Committed chains are exactly runs.
- **Mechanisms for every machine.** `Correct.comap` shows that F-010's storage contract is closed under any encoding that has a left inverse. So CoW and the redo log, put on `M.State` through `s ↦ [s]`, meet the contract for every memory machine (`memCow_correct`, `memRedo_correct`).
- **History-annotated system.** `HReach` is F-010's `SysReach` with the *effective op history* added. A crash during op `t` continues with `h` (rolled back) or `h ++ [t]` (rolled forward), whichever the recovered image denotes. It is exact: `sys_to_hist` and `hist_to_sys` give `SysReach d s ⇔ ∃ h, HReach d h ∧ s = run h s₀`.

### Theorem table (WP3)

| Name | Statement in words | Label |
|---|---|---|
| `toTSys_preserves` | an inductive invariant is F-010 `Preserves` for the bridged system, under any guard | MC |
| `chain_run`, `chain_of_run`, `committed_iff_run` | a committed chain is a run; with no guard, `Committed s₀ s ⇔ ∃ h, s = run h s₀` | MC |
| `Correct.comap` | if `Correct fm Mech` holds and `dec ∘ enc = some`, then the transported mechanism is `Correct fm` | MC |
| `memCow_correct`, `memRedo_correct` | every memory machine has a mechanism meeting F-010's full contract under HA-FLUSH + HA-CRASH | MC |
| `hreach_safe` | for any `Correct` mechanism, every annotated configuration is clean and recovers `run h s₀` | MC |
| `sys_to_hist`, `hist_to_sys` | the annotated model is exactly F-010's `SysReach`, with histories added | MC |
| `mem_crash_event` | a crash at any action of the commit of op `t`, then any number of interrupted recoveries, ends clean at `run h s₀` or `run (h++[t]) s₀`; at the latter once acknowledged | MC |
| `ack_prefix` | **main:** from any configuration with history `h` (e.g. just acknowledged), every later configuration is clean and recovers `run (h ++ h') s₀` | MC |
| `hreach_trans`, `ack_is_prefix` | histories compose; the acknowledged history is a prefix (`<+:`) of every later history, and the image recovers that history's state | MC |
| `recovered_inv` | every inductive invariant true at `s₀` holds in every state reachable through crashes and recoveries | MC |
| `recovered_reachable` | started from `init`, every recovered state is `run h init` and is reachable | MC |
| `recovered_faithful` | recovery followed by any WP2-faithful scheme reconstructs the behaviour of a committed prefix: `obs (run ops (decode (encode s))) = obs (run (h ++ ops) init)` | MC |
| `lostWrites_trivializes` | for any code type `D`, any faithful scheme and any mechanism over `D`: if it is ack-durable under FM-L, every op is an observational no-op on every recoverable reachable state | MC (impossibility) |
| `lostWrites_operational` | one reachable state with an observable op rules out every durable (code, faithful scheme, mechanism) triple that has a clean image denoting it | MC (impossibility) |
| `corrupt_operational` | under FM-C, a mechanism over a faithful encoding that can denote a reachable state observationally different from both the pre-state and the target is not atomic | MC (impossibility) |
| `counter_separation` | for the counter: a faithful scheme exists (identity); a `Correct` mechanism exists under every HA-FLUSH + HA-CRASH model; no ack-durable mechanism over any faithful encoding exists under FM-L | MC |

### Hypotheses inherited from F-010

- The abstract theorems (`hreach_safe`, `sys_to_hist`, `mem_crash_event`, `ack_prefix`, `recovered_*`) assume only `Correct fm Mech`, for an arbitrary failure model and mechanism.
- `memCow_correct` and `memRedo_correct` assume **HA-FLUSH** (`HonestFlush fm`) and **HA-CRASH** (`CrashSubset fm`), the hypotheses of `cow_correct` and `redo_correct`.
- F-010's model assumptions (P10) carry over unchanged:
  - block-atomic writes;
  - one fail-stop process;
  - exact reads;
  - unbounded address space;
  - a serial system (one commit in flight);
  - a deterministic recovery abstraction.

  In `memCow`/`memRedo` the whole state is **one block**, so the block type is unbounded. WP4 is where pages appear.

## WP4: bounded memory

### Model

- Logical memory is flat and unbounded: `Nat → V`.
- Physically:
  - pages hold `P` cells, and cell `a` lives at page `a / P`, offset `a % P`;
  - a cache holds frames `⟨pn, data, dirty⟩`;
  - a backing store `Nat → Nat → V` holds the pages;
  - an `io` counter counts loads and write-backs.
- Eviction policy `pol : CSys V → Nat` is **arbitrary**: any function of the whole state, so it may be adversarial. A non-resident choice falls back to the head frame.
- Dirty victims are written back.
- A hit moves the frame to the front, so recency order is kept.
- Refinement invariant `Rel`:
  - logical view = cache overlay store (`pageView`);
  - clean frames agree with the store (`Good`).

### Theorem table (WP4)

| Name | Statement in words | Label |
|---|---|---|
| `step_rel` | one paged step returns the flat step's value and preserves `Rel` | MC |
| `paging_correct` | **main:** for every policy, every `k` (even 0), every `P` and every initial memory, every read/write sequence returns exactly what flat unbounded memory returns | MC |
| `paging_bounded` | for `k ≥ 1`, at most `k` frames are resident after any op sequence, so at every point | MC |
| `fetch_resident` | after a fetch the page is resident: every access is served from RAM | MC |
| `Client.client_same` | any deterministic controller (Mealy machine) driving memory, seen as a WP1 `MemM`, has the same behaviour over paged memory as over flat memory, for every policy and `k` | MC |
| `steal_forced` | with `k = 1`, `P = 1` and memory initially 0, writing 1 to cells 0 and 1 makes **every** policy write back the uncommitted page 0 | MC |
| `steal_breaks_atomicity` | after that, a crash leaves a durable store that is neither the pre-state nor the post-state (no log) | MC (counterexample) |
| `wal_recover` | under the WAL rule (write-back only of pages with a durable before-image record), for any interleaving of log records and write-backs of arbitrary uncommitted values, undo recovery returns the pre-state if the commit record is not durable, and the post-state if it is (with force) | MC |
| `wal_contract` | the single-transaction recovery relation with WAL satisfies F-010's `AbsContract` (atomic and acknowledged-durable) | MC |
| `nowal_not_atomic` | without the WAL rule the same relation violates F-010's `AbsAtomic` | MC (counterexample) |
| `lru_scan_k2`, `lru_scan_k3` | LRU with `k = 2` (resp. 3), cyclically scanning `k+1` pages for 3 rounds: every access misses (9, resp. 12 I/Os) | MC (instance, by `decide`) |
| `mru_scan_k2` | MRU on the same scan as `lru_scan_k2`: 6 I/Os | MC (instance) |
| `semantics_same_cost_differs` | on that scan LRU and MRU return identical values (both equal flat memory) but cost 9 vs 6 I/Os | MC |

**Cited, not proved:**
- Aggarwal–Vitter (1988): external-memory model and the sorting/scanning bounds.
- Sleator–Tarjan (1985): LRU is `k`-competitive, and no deterministic online policy beats `k`.
- Belady (1966): the optimal offline policy.
- Haerder–Reuter (1983): steal/force taxonomy.
- ARIES (Mohan et al., 1992): the WAL rule.

These are background knowledge, not checked against primary sources here. The cyclic-scan result is machine-checked only for `k = 2` and `k = 3`. There is no general-`k` proof.

## Taxonomy classification of the negative results

| Result | Class | Why |
|---|---|---|
| `lostWrites_trivializes` / `lostWrites_operational` (FM-L) | **Operational** | Holds for *every* encoding `D` and faithful scheme, including the identity, which has maximal information. The same machine is preservable under honest failure models (`counter_separation`). So it is not representational: the failure model, not the encoding, is what defeats durability |
| `corrupt_operational` (FM-C) | **Operational** | Same argument. WP2 `necessity` makes inequivalent states have distinct codes under every faithful encoding, so a crash that may produce any image defeats atomicity whatever the representation |
| `steal_breaks_atomicity`, `nowal_not_atomic` | **Operational**, and removable by mechanism | Write-back of uncommitted data violates atomicity under crashes. It is fixed by the WAL ordering rule (`wal_contract`) without changing the memory abstraction or the encoding. It is not representational, and not an implementation limit of one system, because it holds for every policy at `k = 1` |
| `lru_scan_*`, `semantics_same_cost_differs` | **Computational** | Semantics are preserved for every policy (`paging_correct`). Only the I/O count depends on policy and access pattern |
| (none) | **Representational** | No representational limit arises in WP3–WP4. Every limit found leaves a faithful encoding in place |

## Relation to D2, D3, D4

- **D2 (Preserve / Reconstruct are the only interfaces).** *Challenged and refined.* For meaning, they suffice: recovery plus any faithful scheme reconstructs a committed prefix (`recovered_faithful`). But bounded RAM needs a third, partial interface: per-page fetch and write-back (on-demand reconstruction, incremental preservation). Correctness of this interface is policy-independent (`paging_correct`). Durability adds an *ordering* obligation between the two directions: a log record must be durable before a write-back (`wal_contract` vs `nowal_not_atomic`). So "Preserve" is not one atomic interface once pages can leave RAM early.
- **D3 (derived structures depend only on the memory abstraction).** *Supported for meaning, refuted for cost.* `client_same` shows any controller over memory has the same behaviour under every policy and frame count. `semantics_same_cost_differs` shows the I/O cost of the same access pattern depends on the policy. Placement and access pattern change cost, not meaning: the layering leaks for cost, not for semantics.
- **D4 (durability, locality and recovery are one generic layer).** *Split.* Durability and recovery are generic: `ack_prefix`, `recovered_inv` and `Correct.comap` hold for every machine and every correct mechanism, and WAL correctness is independent of the eviction policy. Locality is not settled generically: the cost depends on the policy–pattern pair. The machine-checked evidence here is limited to the instances above; the general claim rests on the cited literature.

## Limits

- **Serial, single process.** WP3 inherits F-010's serial system model. There is no concurrency and no durable-prefix recovery with several commits in flight.
- **One block per state in WP3's mechanisms.** `memCow`/`memRedo` write the whole state as one unbounded block. WP4's paging is **not** composed with F-010's device model in one theorem. The WAL composition is proved in an abstract single-transaction model (`WalReach`), connected to F-010 only at the level of `AbsContract`. A full "paged store over `Img` with `Correct`" theorem is not done.
- **WAL model.**
  - A log record is assumed durable when appended. That stands for "flushed before the write-back is issued"; F-010's barrier counterexamples show why the flush matters.
  - The before-image is the page's current durable value.
  - Commit is modelled as force: the store holds `S1` before the commit record.
  - No-force with redo, and the full ARIES combination, are not modelled.
- **Cost.** Only instances are machine-checked: `k = 2, 3`, one scan length. No general-`k` LRU theorem and no lower bound for arbitrary policies. Aggarwal–Vitter and Sleator–Tarjan are cited, not proved.
- **Clients.** `client_same` covers deterministic controllers issuing one memory op per input. A multi-op abstract operation must be split into several inputs. There is no free-monad program model.
- **Torn writes, bounded corruption, read errors.** These are not addressed beyond what F-010 states.

## Checking

Each file was checked alone with `scripts/leancheck.ps1 -CapMB 8000` under `formal/lean/.leanlock`. Earlier iterations used a scratchpad copy of the same watchdog script that only printed every error line instead of two. Before each importing check, `lake build Quintessence.Phase2.Failure` and `lake build Quintessence.Phase2.Paging` were run one module at a time under the lock. Both built cleanly. Final official runs:

| File | Errors | Peak MB | Time |
|---|---|---|---|
| `Phase2/Failure.lean` | 0 | 239 | 3 s |
| `Phase2/Paging.lean` | 0 | 232 | 3 s |
| `Phase2/AxiomsWP34.lean` | 0 | 234 | 3 s |

There were no warnings in the final versions. A grep for `sorry|admit|axiom|native_decide` in `Failure.lean` and `Paging.lean` finds nothing.

### Axioms (`#print axioms`)

| Axioms | Theorems |
|---|---|
| none | `toTSys_preserves`, `chain_run`, `committed_iff_run`, `hreach_safe`, `sys_to_hist`, `hist_to_sys`, `mem_crash_event`, `ack_prefix`, `recovered_inv`, `recovered_reachable`, `recovered_faithful`, `corrupt_operational`, `nowal_not_atomic`, `lru_scan_k2`, `lru_scan_k3`, `mru_scan_k2` |
| propext | `hreach_trans`, `ack_is_prefix`, `steal_forced`, `steal_breaks_atomicity` |
| propext, Quot.sound | `Correct.comap`, `memRedo_correct`, `lostWrites_trivializes`, `lostWrites_operational`, `step_rel`, `paging_correct`, `fetch_resident`, `paging_bounded`, `Client.client_same`, `wal_recover`, `wal_contract`, `semantics_same_cost_differs` |
| propext, Classical.choice, Quot.sound | `memCow_correct`, `counter_separation` (both inherited from F-010's `cow_correct`) |
