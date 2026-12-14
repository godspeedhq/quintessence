# Stage D result: P-B2, single-block corruption, stale (lost) writes and misdirected writes: detect, correct or report, never lie

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §B2; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | None of its own. B2 is a property of the backend below the core, so it is stated once for every state encoding (generic over A1–A5) |
| Lean | `Quintessence.Validation.PB2.Detect` (checked: 0 errors, **peak 336 MB**, 5 s) |
| **Outcome** | **Accommodated (informal).** **FS-16 itself does not deliver B2.** K1–K4 lie outside the failure model under which D1–D7 are proved. K2 violates FA-1 (and is a partial FA-7 rollback). K3 violates FA-1 and puts a value where it was never written. K1 and K4 are assumed away by FA-6 ("none, or detected by a layer below the core"). The spec's own admissible backend `cow` returns wrong or silently older states under K1, K2 and K3 (**MC**, `cow_admissible_but_lies`). FA-6, however, names the extension point: a layer below the core that detects and reports a fault (D7). FS-16.4 admits any backend proved admissible, whatever its mechanism. The construction supplies one: `vcow`, with three root replicas and parent-held tags `(address, generation, checksum)` carrying a high-water generation. It is proved **admissible** (`Correct` under FA-1/FA-2), and its B2 guarantees are **machine-checked** for every block address and every fault kind: root faults give the correct state; data faults give the correct state or a failure; a wrong state is possible only for a forged page with the right address, the active generation and a checksum collision (probabilistic for K1, excluded under declared CR); K2, K3 and K4 are detected deterministically through a system-level freshness invariant. Informal: the FS-level glue (transport to F₄.₉ states; per-read errors become a store-wide D7 fault, since FS has no read sets), the `2^-w` bound, and fixed block size (one root holds all tags; a tree is needed) |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of Merkle-style checksumming (for example ZFS) was not removed. The construction uses only FS¹¹ and the candidate-neutral persistence model. No frozen file or existing file was changed. P-B2 was built on its own.

## 1. Subject and the frozen failure model

B2 starts from a durable state `s`, injects exactly one fault on one block, then runs `recover` and reads. The faults are classified against FS-16.5 and the persistence model:

| Fault | Where it sits in the frozen failure model | Expressible in `Persistence.Device`? | FS-16 treatment |
|---|---|---|---|
| K1 bit corruption | Excluded by FA-2 ("no invented values") and assumed away by **FA-6** ("none, or detected below the core and reported as a fault") | Only as an unrestricted image change (`fmCorrupt`), under which no backend is atomic (`corrupt_no_atomicity`) | Assumed away; detection delegated |
| K2 lost (stale) write | Violates **FA-1** (a completed barrier did not make the write durable); a partial rollback (**FA-7**) | As FM-L (`fmLostFlush`), under which no backend is acknowledged-durable (`lostFlush_no_durability`) | Assumed away |
| K3 misdirected write | Violates FA-1 at `a` and FA-2/FA-6 at `a'` (a value not written to `a'`) | **Absent**: no failure model relocates a write | Assumed away |
| K4 zeroing | A case of K1 (FA-6) | As K1 | Assumed away |

`Correct fm M` (FS-16.4) demands that recovery **succeed** with `s` or `s′`. B2's allowed answer to an undetectable-to-repair fault is a *failure* (`IntegrityError`). So B2's faults cannot be added to `fm` as hypotheses of FS-16. B2 must be stated as an **additional theorem about a particular backend**, in the device model with faults injected on a clean image. The frozen spec explicitly leaves this to "a layer below the core" (FA-6; §1.6 rows N5 and "physical repair"), and its outcome vocabulary fits: a detected, unrepairable corruption is a D7 fault, per request or store-wide. B2's `RolledBack(t)` has no FS counterpart, because D2 forbids resuming at `j < a`. Not using it narrows the outcome set, which G5 allows.

**Interpretation choices.**
1. **Faults.** K1, K2 and K4 are single-block replacements `upd d a v` (K1: any `v`; K2: `v` = the block's previous content; K4: `v = zero`). K3 is `upd (upd d a o) a' (d a)`: `a` keeps its old content `o`, and `a'` receives the block meant for `a`.
2. **Starting state.** "Durable state" means a clean image (`vClean`: all barriers complete, replicas agree) reached by the system: `SysReach` over any page-list transition system.
3. **Declared redundancy:** the three root replicas (blocks 0, 1, 2). Correct answers are therefore *required* for faults on them, and are delivered.
4. **Declared assumptions:** a `w`-bit page checksum `ck`. K1 detection on data pages is probabilistic (`2^-w`, IA). For adversarial K1, CR is declared (`ck` injective on the occurring encodings), which makes it deterministic (`fault_cr`). No other assumption beyond D is used.

## 2. Construction: the backend `vcow` (below the core)

- **Blocks:** `zero | root b g hw tags | page a g x`.
  - Blocks 0, 1 and 2 are root replicas. Each holds the active slot `b`, the active generation `g`, the high-water generation `hw`, and the tags `ck x_j` of every page (parent-held checksums).
  - Page `j` of slot `b` lives at `pa b j ≥ 3` as `page (pa b j) g x_j`. It carries its own address and generation.
- **Recovery** (`vRecover`):
  - take the majority root key `(b, g, tags)` of the three replicas (`maj3`; the `hw` field is excluded from the vote);
  - accept page `j` only if its address field is `pa b j`, its generation is `g`, and `ck x_j` equals the tag;
  - otherwise return `none`, which is the fault.
- **Commit:** write the pages with generation `hwOf d + 1` into the inactive slot, barrier, write the three replicas, barrier, acknowledge.
- **Repair:** rewrite the replicas with the majority key and `hw + 1`. This is the D7 "epoch counter made durable inside `M.repair`" pattern (FS-16.3 D7, R10-E4), used here so that generations never repeat after a discarded commit.
- **Read** (`readPage`): the same check for one page.
- **Admissibility:** `vcow_correct : Correct fm (vcow ck)` for every `fm` with `HonestFlush` and `CrashSubset`. This covers model D (`PA1.MediumD`), so FS-16's D1–D7 apply via MC-T26 (fm-generic).
- **Generic over A1–A5.** `vcow` stores any page list. Every F₄.₉ state is one (`C44.Persist.enc`, one fact per page), so the theorems apply to every A-representation that exists. In round 2 that means A2 and A4 (accommodated, informal) and the fragments of A1, A3 and A5 (each not accommodated as a whole).

## 3. Obligations

### 3.1 B2's allowed outcomes

| Obligation | Theorem | Status |
|---|---|---|
| Root/superblock faults, every kind (K1–K4), redundancy declared: **correct answer required** | `fault_root`: `vRecover (upd d a v) = some s` for every `a < 3` and every `v`. K3 touching replicas: `fault_rootK3` (the majority key survives) | **MC** |
| Any single-block fault: never a wrong value, except for a forged page | `fault_one`: a recovered `s''` has the tags of `s`, and `s'' = s` unless `v = page a (gOf d) y` | **MC** |
| K1, non-adversarial, `w`-bit checksum | The only escape is the event above, which also needs `ck y = ck x_j` with `y ≠ x_j`. Probability `≤ 2^-w` per fault | Event **MC**; bound IA |
| K1, adversarial, CR declared | `fault_cr`: `s'' = s` | **MC** |
| K4 deterministic | `fault_k4` | **MC** |
| K2 deterministic (when the parent is intact) | `fault_k2` + `commit_fresh` + `sys_inv` ⇒ `k2_after_commit`: the previous content of a page address never carries the active generation | **MC** |
| K3 deterministic | `fault_k3` (the address field rejects the misdirected block at `a'`) + freshness at `a` ⇒ `k3_after_commit` | **MC** |
| Per read: correct or `IntegrityError` | `read_one`: a read returns the true value, or `none`, or (only for a forged active-generation page at that address) a value with the right tag | **MC** |
| `RolledBack` | Never produced (narrowing, G5). The A5 rule (no rollback below a published head) holds trivially | MC (by construction) |
| No silent older state | Root K2 hits one replica and the majority is current (`fault_root`). Data K2 is detected (`k2_after_commit`) | **MC** |
| Recovery never alters undamaged data to agree with damaged data | `repair_writes`: repair writes only blocks 0–2, with the root key `rootK e`. `fault_rootK`: under a single fault that key is the undamaged one | **MC** |
| Quantified over every address and every fault kind | All theorems take arbitrary `a`, `a'`, `v`, `o` | **MC** |
| `α` depends only on durable content | `α = vRecover`, a function of the image | **MC** |
| A checksum inside the block does not detect K2/K3 (B2's remark) | The tags are held in the parent. The address and generation are checked against the parent's position and key, not against the block itself | **MC** (the design used by `fault_k2`/`fault_k3`) |
| Satisfiable starting states exist | `published`: any commit leaves a clean image denoting its state | **MC** |

### 3.2 The spec's own backend does not meet B2

`cow_admissible_but_lies` (**MC**). `cow` is admissible (`cow_correct`). Yet from `c1` (which recovers `[1]`):
- K1 on the live page recovers `[5]`, a state never committed;
- K2 on the root (its last write lost, so it holds `d₀ 0`) recovers `[0]`, an older state, silently;
- K3 (the page write landed on the other slot) recovers the stale `[7]`.

So admissibility (FS-16.4) does not imply B2. FS-16's guarantees under these faults rest on FA-1, FA-6 and FA-7.

### 3.3 FS-16 contract

| Item | Finding | Status |
|---|---|---|
| D1–D7 for `vcow` (crashes) | MC-T26 on L0E is fm-generic; `vcow_correct` under FA-1/FA-2 | MC (composition IA: `comap` to F₄.₉ states not instantiated) |
| D7 on detected corruption | `vRecover = none` is a store-wide fault. FS has no core read set (§1.6, C-CONT "permitted, not guaranteed"), so per-read `IntegrityError` at the observer level cannot be guaranteed. Store-wide refusal is inside B2's allowed set (each read gets `IntegrityError`) | IA |
| FA-6 "a corrupt image is never resumed from" | Recovery accepts only images that pass the checks | MC |
| FS-16.6 non-observability | Tags and generations live only in blocks. No formula, response or fault carries them | IA (by construction) |
| FA-7 | Not needed for a single fault: the replicas and generations give the "trusted monotone anchor" FA-7 says F₄.₉ lacks, for this fault class. Rollback of the **whole** medium (all replicas) remains undetectable (FA-7 necessity, `rollback_loses_ack`) | IA |

## 4. Costs

- Per commit: Θ(|σ|) page writes + 3 replica writes + 2 barriers. Like `cow`, the state is rewritten. B2 has no bound of its own; the A-challenges' bounds are not met by these toy backends (P-A2 §5).
- Recovery: O(|σ|) block reads and checksum computations. A single read: O(1) blocks + one checksum.
- Storage: 2·|σ| pages + 3 replicas. The root holds |σ| tags, so **block size is not bounded**. A real design needs a tree of parent blocks with bounded fan-out. The detection argument repeats per level (IA, not modelled; the persistence model's blocks are unbounded values throughout).

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Exact when undamaged. Root faults are masked (MC) |
| 2 | Identity preservation | Page identity = (slot, index), bound into the block as its address (MC: `AddrInv` invariant) |
| 3 | Relationship preservation | Parent→child integrity: tag + generation + address (MC) |
| 4 | Operational completeness | recover, read, commit, repair (MC); FS-level observers IA |
| 5 | Semantic correctness | Never a wrong value outside the declared checksum escape (MC) |
| 6 | Invariant preservation | `sys_inv`: in every reachable configuration, pages sit at their address and generations ≤ high-water (MC) |
| 7 | Composability | Generic over every state encoding, hence every A-representation (MC for page lists; F₄.₉ transport IA) |
| 8 | Computational complexity | O(1) blocks per read; O(\|σ\|) per recovery |
| 9 | Storage complexity | 2·\|σ\| + 3 blocks; unbounded root (tree needed, IA) |
| 10 | Failure semantics | Correct for root faults; detected or correct for data faults; deterministic for K2, K3, K4; `2^-w` (or CR) for K1. **FS-16 alone: assumed away (FA-1/FA-6/FA-7)** |

## 6. Machine-checked artefacts

- **Checked:** `formal/lean/Quintessence/Validation/PB2/Detect.lean`, with the watchdog (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor), after its last edit: **0 errors, peak 336 MB, 5 s**. `#print axioms` for `vcow_correct`, `fault_root`, `fault_one`, `fault_k3`, `fault_cr`, `read_one`, `commit_fresh`, `sys_inv`, `k2_after_commit`, `k3_after_commit`: `propext`, `Quot.sound` only. `cow_admissible_but_lies` also uses `Classical.choice`. Imports only `Quintessence.Persistence.ShadowRoot`.
- Main declarations:
  - mechanism: `VB`, `vcow`, `maj3` (`maj3_two`, `maj3_some_two`, `maj3_mem`), `readP_diff`, `readP_tags`, `vcow_crash`, `vcow_correct`;
  - faults: `fault_rootK`, `fault_rootK3`, `fault_root`, `fault_one`, `fault_k4`, `fault_k2`, `fault_cr`, `fault_k3`, `readPage`, `read_one`, `repair_writes`;
  - freshness: `commit_fresh`, `genInv_commit`, `genInv_repair`, `genInv1_commitCrash`, `genInv1_repairCrash`, `crash_vals`, `sys_inv`, `k2_after_commit`, `k3_after_commit`;
  - counterexamples: `cow_lies_k1`, `cow_lies_k2`, `cow_lies_k3`, `cow_admissible_but_lies`.
- No `sorry`, `admit`, `axiom` or `native_decide`. Nothing is `#guard`-only.

**Open / informal:**
- the `2^-w` probability bound;
- the transport to F₄.₉ states and the per-read mapping (store-wide D7 fault);
- bounded block size (tree of parents);
- faults during recovery (B3's territory);
- more than one fault;
- whole-medium rollback (undetectable without an external anchor; FA-7).

## 7. What this says about the foundation

- **Negative (precise).**
  - FS-16's failure model cannot *express* B2's adversary as a hypothesis of its guarantees. `Correct` requires successful recovery, and B2's faults force failure or masking.
  - The spec therefore assumes the faults away: FA-1 for K2 and K3, FA-6 for K1 and K4, FA-7 for rollback.
  - The admissibility notion is blind to them: an admissible backend lies (`cow_admissible_but_lies`).
  - A reader of FS-16 alone gets no B2 guarantee.
- **Positive.**
  - The spec's layering is sound for this purpose. FA-6 names a below-core layer, D7 gives it an outcome (fault), FS-16.4 admits any backend proved admissible, and FS-16.6 keeps tags and generations out of every formula and response.
  - A backend that meets both FS-16 (crashes) and B2 (single faults) exists and is machine-checked.
  - The D7 design note (an epoch counter made durable inside `M.repair`) is exactly what makes K2 detection deterministic here.
- **Suggested contract (for a future candidate, not applied).**
  - Add to FS-16.4 an optional integrity clause: "for every single-block fault on a clean image, `recover` returns the same state or fails", stated in the persistence model with injected faults.
  - FA-6 would then become a provable property of a named backend rather than an assumption.

> **Orchestrator note (2026-12-14).** Re-checked with `scripts/leancheck.ps1`: `PB2/Detect.lean` 0 errors, 333 MB. `#print axioms` lists only propext, Quot.sound and Classical.choice, with no sorryAx. **Judgement call to review in the round-2 summary:** the positive outcome depends on a new backend below the core (`vcow`). Its admissibility is proved against the frozen FS-16 contract, which takes the backend as a parameter (as it does `cow`/`redo`), so it adds no core primitive. The frozen spec's own guarantees do not cover these faults: its own `cow` is admissible but returns wrong states (`cow_admissible_but_lies`). The result therefore means "the contract admits a backend that handles B2", not "C-4.12 guarantees B2".
