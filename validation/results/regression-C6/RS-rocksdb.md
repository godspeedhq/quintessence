# RS-rocksdb: real-structure test R-3 (RocksDB, single writer), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression-like re-run** (PROTOCOL Stage E). RocksDB is public and the test is disclosed: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1` (commit 66e544c); SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`, re-hashed (working copy and tag blob equal). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940), §4.9.1 rows **1, 1b, 2, 3, 4, 18**. Not modified |
| SPEC | `validation/real-structures/rocksdb/SPEC.md` (as committed; not edited) |
| Baseline | `validation/real-structures/rocksdb/RESULT.md` with `validation/real-structures/README.md`: **Accommodated at unacceptable cost** (strict). Semantic fit **Accommodated (informal)**. Deciding misses: W2 worst case (eager `delete_range`), W5 iterators, and T-IO not expressible (G-7) |
| Other inputs | `research/experiments/C6-A1/RESULT.md` (lazy template on C-6 drafts with `div`/`mod`; not a C-6 template, C-6 A8); `research/experiments/C6-A1p/RESULT.md` (C6-A1′: lazy template on **frozen C-5.6** with the carry walk); `research/experiments/C6-G1p/RESULT.md` §7 (RocksDB argued, not graded) |
| **C-6 verdict** | **Accommodated at unacceptable cost, unchanged.** Semantic fit: informal, unchanged |
| Prediction | rows 1, 1b, 3, 4, 18: **hit**. Row 2: **hit** (IO1 and IO2 not met under every declaration examined), with one branch the pre-registration did not list (§3.3) |
| Lean | none run (no affected part needs a new kernel check). The baseline's and C6-A1′'s Lean files were not re-run |

**Labels.** [Text] read from a cited file · [Src] read from source, nothing run · [Prog] program level, as written in the cited result · [IA] informal argument · [as reported] another result's claim, not re-run · [Graded] a pre-registered row that was already graded · [Unres] unresolved.

---

## 1. Which C-6 changes touch the test

C-6 changes only FS-0, FS-12.1, FS-12.5, FS-12.6, FS-12.9, FS-12.12, FS-16.x, §7 and §8 [Text, §0.0]. Β₆ = Β₅ and E₆ = E₅. `div`/`mod` (Δ-A1) is ledger, so C6-A1's template is **not** a C-6 template; C6-A1′'s template uses no C-6 symbol (C-6 A3, A8) [Text].

| C-6 change | Bears on |
|---|---|
| Δ-K8, `probe_𝔅` (FS-12.6/12.9) and PROTOCOL C6-G1 | **T-IO** (row 2), and the T-H separation (row 18) |
| Δ-K6, Fix 96 (FS-12.5 output blocks) | A6-w of witnessed read-only operations; `K_rocks` has none (its observers have no witness; its writes' witnesses are O(1) + O(log M) against `wlive_R ≥ 1 + cells(args)`, RK §4.1) [IA]. No effect |
| Δ-K3 (χ stated, run length, induced step) | RK's grades are stated at χ = coop against `R_rocks`, one step per operation [Text, RK §4.1]. No effect |
| FS-0 B3, K7 | re-label T-H (B3) and W5 (K7: "Merging R ordered runs under a visibility predicate (an LSM iterator) is presented as operations on iterator entities … a pattern above the core") as boundaries by design [Text, A10]. Neither builds anything, so neither changes a grade |
| FS-16 Δ-P1..P6 | the §9 FS-16 comparison findings (rows 3, 4). The template's own S-level crash models are not FS-16 |

## 2. Rows 1 and 1b: W2 and the case outcome

**Row 1 [Graded]** (no Δ). C6-A1′'s lazy template, on frozen C-5.6 with the carry walk, is graded **W1, W2, W4 (current and snapshot) met** [as reported, C6-A1p §0, [Prog/IA] with the encode step [Eval]].

**Re-run check on C-6** [IA]. No C-6 change touches those grades:
- the template uses only L₅ constructs, and E₆ = E₅;
- its writes carry O(1) and O(log M) witnesses with nonzero `wlive_R`, so Fix 96 does not bite;
- its grades are χ = coop against `R_rocks`, as Δ-K3 requires them to be stated;
- FS-12.1's length test holds for a one-step-per-operation reference.

So W1, W2, W4 stay **met**. **No discrepancy.** The row's cost note stands: the encode is O(1) but about 1.2·10⁵–2.2·10⁵ E₅ (L-132), and the current-state `get` rises from O(1) to the W4 bound (L-133).

**Row 1b [Hyp]: outcome unacceptable cost, unchanged. Hit.**
- **W5 is still missed by every built template**:
  - `K_rocks`'s naive `¬∃`-minimum is Θ(retained entries) [as reported, RK §2.2];
  - C6-A1′ does not build iterators. Its iterators would also need the encode, and its chain-shrinking/pinning tension (L-135) leaves W5, W6 and W10 ungraded.
- C-6 builds no iterator construct. K7 is a declared boundary (FS-0).
- T-IO is not met (§3).

So criterion 5 still fails. The semantic fit is informal, as before.

**Which template is the case graded on?** G-2 counts what is built. Two templates are now built: `K_rocks` (eager) and C6-A1′'s `K_lazy′`. The case grade is the best built construction's grade:
- with `K_lazy′`, W2 is met, but W5 is ungraded and unbuilt, and T-IO is not met;
- with `K_rocks`, W2 and W5 are missed.

Either way the category is **unacceptable cost**. W2 is a construction gain on C-5.6, not credited to C-6 (row 1's "construction gain (no Δ)").

## 3. Row 2: T-IO under `probe_𝔅`

SPEC T-IO [Text, SPEC lines 349–354]:
- **IO1**: `get` reads "at most one data block per probed file (§4.8), so ≤ (#L0 files + N − 1) blocks; index and filter blocks are assumed cached";
- **IO2**: `iter_seek` reads ≤ one data block per run; `scan` reads O(R + Σ_runs ⌈E_run,range / B⌉) blocks.

**C-6 meets C6-G1 condition (i)** [Text, A15]: `probe_𝔅` is defined in the frozen text, at every honest event (observers included), with FS-12.9's quantifiers listed explicitly. So a T-IO bound **can** now be expressed, if the case shows (a) unit, (b) coverage and (c) no bypass (PROTOCOL C6-G1). It is graded on the template as built (G-2), with a declaration `𝔅` that the re-run supplies. A bound on `probe_𝔅` has FS-12.9's form, `≤ c·(R-quantity + 1)` (frozen C-4.12 FS-12.9), and the R-quantity is the reference's block reads.

### 3.1 Branch (α): `𝔅 = {Blk}` (the block facts), as built

As C6-G1p §7 found for the lazy template, and equally for `K_rocks` [IA]:
- **(b) coverage fails**: `get` reads `SEnt` (with the materialised `mval`), the per-run trees and, at the current state, `Cur`. These hold SST-resident content that SPEC does not declare memory-resident.
- **(c) no bypass fails**: the answer comes from `mval` or `Cur`. The `Blk` reads only decide the `("corruption")` tag (RK §4.3).

**IO1, IO2: unexpressed (G-7), unchanged from C-5.6.**

### 3.2 Branch (β): every SST-content head in `𝔅`

Here `𝔅 = {SEnt, SFrag, Blk, LDel, Sst}` plus the per-run tree heads `TNode`, `TLeaf`, `TLeafSucc`, and the per-level file-range tree.
- Heads are registered once, so the tree heads' memtable-run tuples are counted too. That over-counts the memtable part, but the miss below does not depend on it.
- `Cur` is left out here (see §3.3).

**(a) unit.** One tuple is one internal entry, one fragment, one tree node record or one block fact. Each is at most one data block, with an entry larger than a block being its own block, as C6-G1p (a) assumes [IA; Assum stated there].

**(b) coverage**, for the snapshot `get` [IA, a program-level audit of RK §2.2, not exhaustive]. The other heads read are:
- `Run`/`RunSucc` (the run list, O(R)), and `Snap`;
- the memtable heads `Mem`, `MEnt`, `MRdel`, which are volatile by SPEC.

RocksDB holds the run list and memtables in process memory, and IO1 counts data blocks only, so these are not on IO1's device [IA]. **(c)**: the answer is `mval` of an `SEnt` tuple, which is counted.

**Count.** The snapshot `get` walks `RunSucc` from the newest run, testing each run for an entry of `k` with seq ≤ p by a key-constrained descent of that run's tree. It then descends the first run that has one. At the template's constant fanout, each probed SST run costs Θ(depth) = Θ(log n_run) device tuples [IA, row (TC)(ii); C6-G1p §7: "2–3 inner levels on 5–12 entries", as reported]. So `probe_𝔅 = Θ(Σ_probed log n_run)`, against `c·(#probed files + 1)` for any constant c. **IO1 (snapshot) is expressed and missed.**

**IO2**: the built `iter_seek`/`scan` is the naive `¬∃`-minimum over the family's entries, Θ(retained entries) device tuples. **IO2 is expressed and missed.**

For C6-A1′'s lazy `get`, the LET-Σ fold also reads every operand above the base, Θ(ops(k)). That is row 2's stated count, `Θ(Σ_probed log n_run + ops(k))`, again missed. When more than B needed entries of `k` sit in one file, **IO1 as written is unattainable** under (a) (L-137) [Text].

For `K_rocks`, `mval` is materialised, so a snapshot `get` needs **one** entry per probed run, and L-137's condition does not arise for it. Its miss comes from the descent, not from L-137 [IA].

### 3.3 Branches the pre-registration did not list

**(γ) `Cur ∈ 𝔅`**, which repairs (c) for the **current-state** `get`. That `get` is one ground probe of `Cur(c, k, ·, ·)`: `probe_𝔅 = 1`, within `c·(#probed files + 1)`. But L-136 applies: "A 'met' `probe_𝔅` grade must show that the challenge declares the corresponding index state memory-resident."
- `Cur`'s free hash index on `(c, k)` is a per-key index over every live key.
- SPEC declares only "index and filter blocks" cached, which is about n/B entries, not one per key.
- So the current-state "met" **does not stand** [Text, L-136; IA].

**(β′) tree nodes declared as cached index blocks**, with `𝔅 = {SEnt, SFrag, Blk, LDel}` plus `Cur` for the current state. The snapshot `get` would then read O(leaf capacity) device tuples per probed file, which is within `c·(#probed files + 1)`. Whether coverage (b) holds turns on its size clause: the memory-resident state needs "a size bound in the challenge's parameters that is consistent with that declaration".
- `K_rocks`'s trees have Θ(n_run / c) leaves for a template constant c.
- RocksDB's index blocks have Θ(n_run / B) entries.
- Uniformly in B, these are not consistent. **Strict reading: (b) fails, so unexpressed (G-7).**
- On a lenient reading (B fixed per template instance, G-5), the snapshot half of IO1 would be met [IA].
- A leaf capacity equal to B would make the sizes consistent, but the in-leaf `¬∃`-minimum then costs Θ(B²) E-work per probed run. That breaks W4 uniformly in B (L-134, narrowed). That template is not built in any case (G-2).

Even on the lenient reading, **IO1 as a whole is not met**: it covers the current-state `get` too, which needs (γ), and (γ) fails L-136.

### 3.4 Row 2 grade

| Declaration | IO1 | IO2 |
|---|---|---|
| (α) `{Blk}` | unexpressed | unexpressed |
| (β) every SST-content head, tree nodes included | expressed, **missed** (Θ(Σ_probed log n_run)) | expressed, **missed** (Θ(retained entries)) |
| (γ) adds `Cur` | current-state count 1, but **not standing** (L-136); snapshot as (β) | as (β) |
| (β′) tree nodes as cached index | strict: unexpressed ((b) size clause). Lenient: snapshot half met [IA], current half not standing (L-136), so **not met** | missed (naive iterator) |

**IO1 and IO2 are not met under any declaration. Row 2's miss condition ("a grader finds IO1 or IO2 met") does not occur: hit.**

Two notes for the record:
- (β′) on the lenient reading of the size clause gives a **met snapshot half of IO1**, a sub-branch row 2 did not name. Only L-136, through the current-state `get`, keeps IO1 unmet there.
- T-IO is therefore a **sub-item gain from Δ-K8**: under (β), "not expressible" becomes "expressed, missed". The outcome is unchanged (§4.9.4's net prediction for row 2).

## 4. Row 3: row G

C-6 A89 [Text, V19 N4 / V20 E4]: under TornDetect, RocksDB's default recovery cannot tell a garbled synced record from a torn unsynced one. To meet SC-INT for a CM containing synced-record garbling, it would have to fault after ordinary torn crashes. So the default backend **cannot declare** such a CM, and row G is "outside its declarable CMs". RK §9 records PIT resuming at `j < b` after synced-record corruption (`traces1`, row G) [as reported]. On C-6 that behaviour is outside every CM RocksDB can declare. It is neither a C-6 violation nor a gain. **Hit.**

## 5. Row 4: delayed durability

Statable on C-6 [IA, from A41–A58]:
- **Default writes** (`sync = false`, no `manual_wal_flush`): issued to the OS buffer. A `crash(proc)` keeps the device state (FA-4p), so writes are proc-durable once issued (SC-2p). Class `(durable, delayed(∞))`: there is no time bound, so δ = ∞ and SC-10 imposes nothing.
- **`manual_wal_flush`**: records stay in a process buffer until `FlushWAL`, so class `(delayed(∞), delayed(∞))`. The class order `c^proc ≤ c^power` holds (A42).
- **`sync = true`**: `(durable, durable)`.
- `traces1`'s rows A, B vs D (app crash → `C_a`; power crash → `C_j`, `j ≥ b`) [as reported] are then D2′ with `a*_proc` and `a*_power`.
- **`disableWAL`**: `rowC` gives a state that is no committed state [as reported]. That violates D1 (whole-state recovery to a lineage state). Head-level delayed durability is ledger (A5: "Breaks D1 (mixed states)"), so `disableWAL` is **outside FS-16**.
- **Single process**: RocksDB's `LOCK` ("A database may only be opened by one process at a time", RK §11 [Doc, as reported]) matches FA-EX and FA-4w's "one fail-stop process at a time" (A25, A26). Backup or checkpoint tools that open the files while it runs are excluded (L-130).

All three are stated as row 4 says. **Hit.**

## 6. Row 18: T-H

FS-0 B3 [Text, A10] and FS-12.9's new sentence [Text, A15]: the I/O of the construction's own FS-16 backend is not provided at template level. A case that uses `probe_𝔅` "reports that I/O separately, stating it as unexpressed". Here T-H is stated **unexpressed**, separately from every `probe_𝔅` bound in §3. On the proved backends (whole-state: `cowD6`, `redoD6`, `redoGroup6`, whose records carry the whole state [Src, `C6/PRedo6.lean`]), every S-level device action is a commit costing Θ(|σ|). That is recorded, not graded. **Hit.**

## 7. Other FS-16 comparison findings (RK §9) on C-6 (not pre-registered; recorded)

| RK §9 finding (C-5.6) | On C-6 |
|---|---|
| File namespace (CURRENT via temp file and `rename`; WAL create/unlink; directory sync) not in FS-16 | **statable**: FA-NS, with namespace actions `create`, `unlink`, `rename` (atomic), `dsync` (A35–A40) [Text]. No FA-NS backend instance exists (L-127), and F-77's namespace model is not composed with the trace model (L-139) |
| FA-2 (no torn blocks) stronger than RocksDB assumes | **statable** as FA-2T + TornDetect (A91–A94), with RocksDB's record CRC as the per-block check [IA]. **Consequence, not graded:** a torn landing that leaves a CRC-mismatched last record (rather than an incomplete one at EOF) is reported as corruption under `kTolerateCorruptedTailRecords` (RK §10 item 1 [Src, as reported]), so `open()` fails after an ordinary torn crash. By A89's reasoning (faulting after ordinary torn crashes is not allowed by D7's decision rule), **TolerateTail is not an admissible mode under FA-2T**, while PIT is [IA] |
| D2 under row G | §4 |
| D1 / F2′ | unchanged: `f2prime_needed` [as reported]. Without F2′, D1 fails. RocksDB syncs closed WALs before the MANIFEST commit when there is more than one family [Src, as reported] |

## 8. Regression?

**None.** The outcome category is unchanged. C-6 adds one sub-item gain at text level: T-IO is expressible under (β) and missed there. FS-16's comparison findings move from "cannot be stated" to stated. No grade gets worse.
