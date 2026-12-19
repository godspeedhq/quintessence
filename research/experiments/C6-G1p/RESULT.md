# C6-G1′: a `probe_𝔅` bound with PROTOCOL C6-G1's (a) unit, (b) coverage and (c) no bypass checked, graded on a regression case

- **Date:** 2026-12-19.
- **Defined by:** freeze item **C6-G1′** of `foundations/candidates/C-6.7.md` (§0 freeze table): "a validator shows, for at least one regression case, a `probe_𝔅` bound with (a) unit, (b) coverage and (c) no bypass checked, graded met or missed. If not met by freeze, Δ-K8 is withdrawn to the ledger, and §4.9 rows 2 and 16 take their 'Δ-K8 withdrawn' branch."
- **Texts graded against:** C-6.7 Δ-K8 / Fix 108 (`probe_𝔅`), L-134, U-34, §4.9 rows 2 and 16; PROTOCOL G-1 amendment **C6-G1** (`validation/PROTOCOL.md` lines 132–172); frozen C-5.6 v1 (Δ10, E₅ rows) read with frozen C-4.12 (FS-12.6, FS-12.7, R-DOM); C-6.3 §0.3 (F1–F3).
- **Case graded:** V3-C5 (LSM-tree). Challenge text `validation/disclosed/withheld/challenges-v3.md` §C5 (lines 309–391). C-5.6 result `validation/results/round3/V3-C5.md`; regrade `research/findings/F-028-stage-e-failure-analysis-C56.md` (D-1, D-2, line 105, line 176). RocksDB considered second (§7).
- **Who.** I am a validator. I read C-6.7's predictions (row 16) before grading. I did not adopt them: §5.4 records where I differ. This is **regression evidence**, not independent validation (PROTOCOL Stage E; C6-G1: "A case re-graded under it is regression evidence").
- **Isolation.** The sealed repository was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened. No existing file and nothing under `foundations/` or PROTOCOL was changed. New files only: this file, `probe_count.py`, `run_output.txt`. Nothing committed or pushed. **Lean was not used** (optional; §8 says why).

**Labels.** [Text] read from a cited file, quoted where it matters · [Def] definition made here · [Prog] program level (heads, queries, cost rows) · [Eval-Py] computed by `probe_count.py`, a Python transcription of the E₅ rows with Δ-K8's replacements; **not a proof, not Lean** · [IA] informal argument · [Assum] an assumption I state · [as reported] another file's claim, not re-run.

---

## 0. Answer

| Item | Finding |
|---|---|
| G-1 (i), (ii) for C-6.7's restated `probe_𝔅` | **Met** [Text/IA], with three textual notes that do not affect V3-C5 (§1): the per-event clause inherits FS-12.6 step 9's exclusion of grant members under `ν = up-to-veto` (a (ii) gap for such templates only); the quantifier list omits FS-12.9's "every fresh-numbering bijection" (harmless: the count has no `u` or Ident dependence); (TC)(i) is defined by citing Fix 81, text that Fix 108 says it "replaces" |
| Case chosen | **V3-C5**, with the presented template `K_lsm` and its L₅ queries (`Run.lean`, `RunGet.lean`), plus a device-head declaration `𝔅*` = every head the bounded observer reads |
| (a) unit | **Met**, under the reading that the challenge's I/O unit is one block, holding ≥ 1 entry (§4) |
| (b) coverage | **Met**: `𝔅*` contains every head that `get` and the iterator read, so no non-device head is read. The memtable entries, which share the `E` head, are over-counted. That is harmless for a miss, and the counterexample states have no memtable entries |
| (c) no bypass | **Met**: observers have no witness channel in C-5.6; the arguments `k`, `lo`, `hi`, `p` carry no stored content; no non-device head is read |
| Per-`get` I/O ("probes at most (#L0 files + L) runs") | **Expressed, missed** under reading R1 (O(1) block reads per probed run; the reading V3-C5 §4, F-028 and C-6.7 use). `probe_𝔅(get)` grows linearly in `|D_Int|`, the integers in the local domain, at fixed #L0 + L [Eval-Py, IA]. Under the literal reading R2 (a count of *runs*), a tuple count does not express the bound: **unexpressed, unchanged** |
| Range-scan I/O ("O(#runs + output/blocksize) I/Os") | **Expressed, missed**: with one output pair, the count grows linearly in `|D_Int|` [Eval-Py, IA]. No reading issue: the bound is stated in I/Os |
| Bloom expected I/O | **Unexpressed** for `K_lsm`, which has no filter. Even with a filter head, strict (b) makes it a device head (the challenge declares no filter cached), so the count would be ≥ #runs > #runs·p: **not met under any reading** (§5.3) |
| vs C-5.6 | **Sub-item level:** range-scan I/O changes from "not expressible" to "expressed, missed"; per-`get` I/O makes the same change under R1. **Outcome level:** unchanged, "Accommodated at unacceptable cost" (F-028 D-2 alone suffices, and Bloom stays not met) |
| F1(i) single cause | **Yes** for the sub-item change. Among foundation changes, only Δ-K8 is needed. The other ingredients are the adopted PROTOCOL rule and a case-level declaration (§6) |
| F1(iii) no weaker alternative | **Holds** [IA], with one qualification: Fix 108's `max(1, \|M\|)` (U-14) is **not needed** for this change. The draft-1 charge `\|M\|` also misses linearly [Eval-Py, family F3]. No route on frozen C-5.6 gives the change (§6) |
| **C6-G1′** | **Met.** (a)–(c) are shown for V3-C5's range-scan bound (and per-`get` bound under R1), and the bound is graded **missed**. **Consequence:** Δ-K8 is **not withdrawn**. §4.9 row 16 takes its "Branch K8 kept" branch, with the reason corrected (§5.4). Row 2 (RocksDB) is not decided here (§7) |

---

## 1. G-1 conditions (i) and (ii), checked against C-6.7 Δ-K8 and frozen C-5.6

**(i) "defined in the candidate's frozen text, as a function of the charges its cost model makes at every honest event, observer evaluations included, with the same quantification over presentations and demonic choices as its other charges"** [Text, PROTOCOL line 141].

| Part of (i) | C-6.7 text | Check |
|---|---|---|
| In the candidate's text, not a result | Δ-K8, FS-12.6 "new measure", Fix 108 | Met, conditional on C-6 freezing with Fix 108 [Text] |
| Function of the cost model's charges | "defined by the recursion of FS-12.7 **as in frozen C-5.6** (E₅…)" with zeroed constant, `tc`, `cmp`, `cells` and index charges, and a per-probe device charge | Met. The rows cited are frozen: C-4.12 FS-12.7 (A1)–(TC), C-5.6 Δ10 (LET-Σ, LET-CAT). The draft-1 citation of ledger items is gone [Text] |
| Every honest event, observers included | "Per event": invocation = Σ over "the formulas and queries that `work_H(t)` charges"; observer = `probe_𝔅(Q_q[θ])` | Met for every event. **Note 1 [Text, IA]:** frozen C-4.12 FS-12.6 step 9 charges "each member of `𝒢`, except members under grants when `ν = up-to-veto` (those are reported separately)" (C-4.12 line 1281). So `probe_𝔅(t)` omits device reads made by those members, which breaks (ii) for `ν = up-to-veto` templates. V3-C5 is `ν = strict` (V3-C5.md line 7), so this grade is unaffected. Suggested fix: count the separately reported members too |
| Same quantification | "Quantification": every allocator; every outcome the presentation allows, demonic choices and every admitted witness included; every host run; every honest event; same set and maximum where E's recursion takes them | Met. **Note 2 [IA]:** frozen C-5.6 Fix 58 adds "every FS-12.9 claim must hold for **every** such bijection" (fresh numbering). C-6.7's list does not name it, though its umbrella phrase "the same quantifiers as FS-12.9's work claims" covers it. It is harmless: `probe_𝔅` has no `cells_u`, so no `w_H` dependence, and it counts matched tuples, so it is invariant under Ident renaming |
| Self-contained text | Row (TC)(i) "charges `P_F + P_B` as in Fix 81 (C-6.3 Δ-K8)" | **Note 3 [Text]:** Fix 108 "replaces" C-6 Δ-K8 "as amended by … Fix 81", yet defines (TC)(i) by citing Fix 81. That is well defined (C-6.3 line 197 has the full text) but circular-looking. Restating the `P_F`/`P_B` sentence inside Fix 108 would close it. Not used by V3-C5: no TC in its queries |

**(ii) "Every device-head tuple that the evaluation reads must count: a probe that matches m tuples counts at least m."** Δ-K8 charges `max(1, |M|) ≥ |M|` per probe, on every row that probes a device head: (A1) under every enumeration `Enum(V₀)`, and probes reached through negation, TC, IFP, aggregates and lets [Text]. A tuple matched by several probes is counted several times, which is an over-count and fine. (TC)(i)'s `P_F + P_B` bounds the probes of any evaluator that realises the `2·m`-step plan (C-6.3 Fix 81 "Sound", [as reported, IA]). Reads through arguments and witnesses are not charged; PROTOCOL moves those to (c). `|Rd|` in steps 2–4 is a count of read-set **heads** (C-4.12 line 917–929), not of tuples, so dropping it loses no tuple reads [Text]. **Met**, apart from Note 1.

**Not a (i)/(ii) issue, but relevant to (b): evaluator indexes are free and are not heads [Text, IA].** C-4.12 FS-12.7: "Every registered head carries a hash index on every subset of its columns"; Δ-K8 sets the index charge to 0. So `probe_𝔅` models a perfect global hash index over device content as free, whatever the challenge says about its index and filter blocks. PROTOCOL (b) speaks of *heads*, so it does not reach this. For a **miss** this only lowers the count, so a miss stands. For a future **met** grade, the grader must ask whether the challenge declares its index state memory-resident (relevant to U-34; §9 item 1).

---

## 2. Choice of case

| Candidate | For | Against | Choice |
|---|---|---|---|
| **V3-C5** | The presented template's observers are written in L₅ and kernel-evaluated (`RunGet.lean`; `Run.lean` written, not checked). The template has only two content heads (`E`, `RT`), so a declaration covering every head read is easy to state and check. Observers have no witnesses, so (c) is structural | The challenge declares nothing memory-resident and never defines its I/O unit (§4). Its point-lookup bound counts *runs*, not I/Os (reading issue, §5.1) | **Primary** |
| RocksDB (`K_rocks`, C6-A1′) | SPEC T-IO has an explicit unit (data blocks of `B` entries) and an explicit declaration ("index and filter blocks are assumed cached") | The `get` answers from logical heads (`EOp`, `EPut`, `EVal`, per-run trees) that hold SST content, beside `Blk` facts. Any declaration that passes (b)/(c) must include those heads, and many more heads must be audited at program level (§7) | Secondary, argued only |

---

## 3. The template graded (G-2): `K_lsm` with a declared `𝔅*` [Prog]

**Heads and observers: as presented** [Text, `Run.lean` lines 13–17, 47–87]:
- `20 = E(k:Str, s:Int, kind:Str, v:Int)`: "one fact per entry, any run". The run or level is a further column of the full template, ignored by reads;
- `21 = RT(lo:Str, hi:Str, s:Int)`;
- `getQ` (point read at `p`), `iterQ` (iterator at pinned `p`). Both are quoted in `probe_count.py` and transcribed from `Run.lean` term by term.

The full template (V3-C5.md §1) also has `seqctr`, `pins`, `l0`, `mem`, `durable`, `devfail` and corruption marks. In the encoded queries, `p` (and `lo`, `hi`) are arguments `$1`/`$2`.

**Device heads [Def, this re-grade]:** `𝔅* := {E, RT}`, together with every other head the full template's `get` or `iter_read` reads (the sequence counter, the iterator's `pins` fact, the corruption mark if it is a separate head). Each of those adds at most a constant number of probes and cannot lower the count. **No head that `get` or the iterator reads is outside `𝔅*`.** This is the only change to the presented template. It is a declaration, which Δ-K8 makes "part of K and fixed for K's life".

**Cost model:** C-6.7 Δ-K8 over E₅ as frozen. All the queries' positions are bare variables, constants or arguments, so every (A1) occurrence has `V₀ = ∅` and is one probe per binding at which it is evaluated.

---

## 4. PROTOCOL (a), (b), (c), checked strictly

**The challenge's I/O unit and memory-resident declarations [Text, challenges-v3.md §C5]:**
- Carrier: "A write-ahead log (WAL). An active memtable and immutable memtables. Level L0, containing SSTables … Levels L1..Ln … Per-SSTable block checksums and Bloom filters. A manifest naming the live files. A monotone global sequence counter."
- Cost: "A point lookup probes at most (#L0 files + L) runs. With Bloom filters at false-positive rate p, the expected I/Os for a missing key are ≤ (#runs)·p. A range scan costs O(#runs + output/blocksize) I/Os."
- **No item is declared memory-resident.** No index or filter is "assumed cached", and no I/O unit is defined. The only size unit is "blocksize"; "block checksums" places blocks inside SSTables.

| Condition | Evidence | Verdict |
|---|---|---|
| **(a) unit**: each device-head tuple holds at most one I/O unit | Unit read as **one block** (from "output/blocksize", "I/Os" and "block checksums"), as in PROTOCOL's own example "at most `B` entries of one block". An `E` tuple is one entry, an `RT` tuple one range tombstone, and the counter or `pins` tuple one fact. An entry lies in one block; an entry larger than `blocksize` is its own block, read by one I/O, as in RocksDB [Assum, stated: the challenge defines neither]. The counterexample families (§5) use small integer values only, so (a) holds for them under any reading | **Met** (reading stated) |
| **(b) coverage**: all device state is in device heads, and every other head read holds only declared memory-resident state, with a size bound | Device state the template holds: SST entries and range tombstones (in `E`, `RT` ⊆ `𝔅*`), corruption marks (⊆ `𝔅*`). Device state it does not hold at all: WAL bytes (abstracted to `durable`), checksums, Bloom filters, manifest. They are redundant or derived, `get` does not read them, and they are held in no other head. I read "all state the challenge places on its device is held in device heads" as "whatever device state the template holds is in device heads" [IA; the strict alternative, that the template must hold filters, would be a completeness requirement that PROTOCOL does not state]. **Other heads read: none**, because `𝔅*` contains every head read. So (b)'s second half, including its size bound, is vacuous. Memtable entries in `E` are counted although memory-resident: an over-count, allowed, and the counterexample states contain none | **Met** |
| **(c) no bypass**: the answer is not taken from a non-device head, argument or witness carrying device content | `get` and `iter_read` are **observers**. C-5.6 observers have no witness channel (U-1 unresolved: F-028 line 327). Arguments: `k`, `lo`, `hi` are caller-supplied keys, and `p` is a sequence number. None is stored content. The answer is computed from `E` and `RT` only (`Run.lean` `valBody`) | **Met** |

**Strictness note.** (b) holds here because I declared every head the observer reads, which is the conservative extreme. That can only raise the count. So it supports a *missed* grade and could never manufacture a *met* one. A met grade would need non-device heads, and then V3-C5's lack of any memory-resident declaration other than the memtable (by name) would bite.

---

## 5. Grades

### 5.1 How the bounds are expressed [Def]

- **Range scan.** `∀` allocators, outcomes, host runs and honest `iter_read` events: `probe_𝔅(iter_read) ≤ c·(#runs + ⌈output/blocksize⌉)`, for a template constant `c`. FS-12.9 form, with μ worst case and the χ declared by `K_lsm`.
- **Point lookup.** The bound counts *runs probed*, not I/Os.
  - **R1** (one probed run costs O(1) block reads, as the Bloom sentence implies, and as V3-C5 §4, F-028 line 105 and C-6.7 row 16 read it): `probe_𝔅(get) ≤ c·(#L0 + L)`.
  - **R2** (literal): the number of distinct runs whose tuples `get` reads is ≤ #L0 + L. `probe_𝔅` counts tuples, so it bounds R2's quantity from above but does not define it. A miss of R1 is no miss of R2. Under R2, Δ-K8 leaves the bound **unexpressed**, as before.
- Per instance, `#L0 ≤ L0_stop`, and `L` and `blocksize` are fixed. So both right-hand sides are bounded by an instance constant when `output ≤ 1`.

### 5.2 The count on the presented queries

**Row reading [IA, from frozen texts].** `valBody` begins with `[m := Σ_{s,d}[d : E(k,s,"merge",d) ∧ sb < s ∧ s ≤ p]] …`. By C-5.6 Δ10's LET-Σ row, "Let `U` be the unbound free variables of `φ` and `u` other than `x̄`". Here `sb` (output variable 0) is free in `φ` and unbound at the top of the query, so `U = {sb}`. The row then sums over `a ∈ Enum({sb}) = D_Int`, the integers of the local domain (C-4.12 R-DOM: every value in the referenced heads, the query's constants and the mentioned arguments). For each `a`, the conjunct `E(k, s, "merge", d)` is one device probe. It charges `max(1, merges(k))` under Δ-K8, and `merges(k)` under a bare `|M|` charge. The second let does the same. So:
- `probe_𝔅(get(k)) ≥ 2·|D_Int|` under Δ-K8, for every key;
- `≥ 2·|D_Int|·merges(k)` even without the `max(1, ·)`.

`|D_Int|` contains every stored sequence number, so `|D_Int| ≥ |E| + |RT|`. The iterator evaluates `valBody` once per key in `[lo, hi)`, so it inherits the same term per output key.

**Computed [Eval-Py]** (`probe_count.py`, output in `run_output.txt`). The script's satisfaction evaluator first reproduces all nine answers that `RunGet.lean` kernel-checks (3, ⊥, 5, 3, 3, 5, 100, 100, 5), which is a sanity check of the transcription. Then:

| Family (all entries in one bottom run; no memtable entries; #L0 + L fixed) | n | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|
| F1: n keys, one `Put` each; `get(k000)`, Δ-K8 charge | | 28 | 44 | 74 | 138 | 266 |
| F1, bare `\|M\|` charge | | 5 | 5 | 5 | 5 | 5 |
| F3: F1 plus one `Merge` of `k000`; Δ-K8 charge | | 36 | 52 | 82 | 146 | 274 |
| F3, bare `\|M\|` charge | | 18 | 22 | 28 | 44 | 76 |
| F1: `iter_read` on `[k000, k001)` (output = 1 pair), Δ-K8 charge | | 29 | 45 | 75 | 139 | – |

- F1 under Δ-K8 is exactly `8·|D_Int| + 2`. F3 under the bare charge is `2·|D_Int| + 8`.
- On the example states, `get(a)` at step 7 (state `st6`) counts 104, against `|E| = 5`.

### 5.3 Verdicts per sub-item

| Sub-item | Grade | Why |
|---|---|---|
| **Range-scan I/O** | **Expressed, missed** | (a)–(c) met (§4). With output = 1 and `#runs` fixed, `probe_𝔅` ≥ `8·|D_Int|` is unbounded as `n` grows (F1) [Eval-Py on n ≤ 16; IA for all n by the row reading] |
| **Per-`get` I/O**, R1 | **Expressed, missed** | Same: unbounded against `c·(#L0 + L)` (F1, F3). Robust to U-14: F3 misses under the bare `\|M\|` charge too |
| **Per-`get` I/O**, R2 | **Unexpressed** (unchanged) | A tuple count does not express a run count (§5.1) |
| **Bloom expected I/O** | **Unexpressed** for `K_lsm` | `K_lsm` has no filter heads (V3-C5.md §4: "Bloom filters are a representation-layer device with no core counterpart"), so there is no deterministic core to state, and the claim is an expectation over an idealised hash. **Alternative reading** [IA]: a template with filter heads could state the deterministic core as a `probe_𝔅` claim, with the false-positive rate as an external accuracy analysis (G-1's exception). But V3-C5 declares no filter cached, so (b) forces the filter heads into `𝔅`. Each probed run then charges ≥ 1 for its filter, so a missing key costs ≥ #runs > #runs·p: **missed**. Not met under either reading |
| Write and space amplification | unchanged (construction gap, F-028 line 105) | Not I/O reads, so Δ-K8 does not touch them |

**Compared with the recorded C-5.6 grade.** V3-C5.md recorded "Accommodated (informal)", with obligation 7 "partial / meta-level". F-028 regraded it to **Accommodated at unacceptable cost**, by D-1 (I/O, Bloom and block bounds not expressible) and D-2 (presented `get` "unacceptable as encoded"), "each sufficient" (F-028 line 51). Under C-6 with Δ-K8 and C6-G1:
- **Sub-item changes (2, or 1 under R2):** range-scan I/O changes from "not expressible" to "expressed, missed"; per-`get` I/O makes the same change under R1.
- **Outcome: unchanged**, Accommodated at unacceptable cost. D-2 still applies; the two I/O bounds are now missed rather than unexpressed, which gives the same category; Bloom is still not met.
- The annotation "(bound not expressible)" narrows to Bloom (and to the per-`get` bound under R2).

### 5.4 Where this differs from C-6.7 §4.9 row 16 (pre-registered prediction)

- **Agrees:** "with `𝔅` = the `entries` and `rts` heads, (a)–(c) hold"; per-`get` "expressed, missed"; range scan "expressed, missed"; Bloom still unexpressed; outcome unchanged.
- **Differs in the reason** [IA, Eval-Py]. Row 16 says the count is "≥ versions(k), plus O(#RT) for the presented tombstone scan", and the range scan misses because "≥ output against output/blocksize; L-134". On the presented queries, the binding term is neither. It is LET-Σ's enumeration of the base sequence `sb` over the whole of `D_Int` (§5.2), which gives Θ(|D_Int|) device probes per `get`, and per output key of a scan. The RT probe inside `Base(t)` has `t` ground at that point, so it is not a scan of `RT` in E₅'s plan. L-134's tuple-granularity argument is correct but is not what makes these queries miss. A correctly planned `get` would expose it.
- **Differs on a claim of L-134 for this case** [Text, IA]. L-134 says block-wide tuples fail "a W-tier bound that must hold uniformly in B (G-5)". V3-C5 states **no** work bound for `get` or the scan, only I/O bounds. So L-134's escape argument does not apply to V3-C5 as written. A block-tuple template would still have to find the start block of a range or key with no ordered index, through device-resident index nodes, because V3-C5 declares no index cached. That costs ω(1) tuples per run as `n` grows [IA, not built]. I therefore expect a miss for any V3-C5 template, but for this reason, not L-134's.
- **Side finding** [IA, row reading]. The presented `get`'s E₅ **work** is also Ω(|D_Int|): LET-Σ charges `2 +` per enumerated `sb`. V3-C5.md §4's "O(versions of k) … O(#RT)" understates it. This strengthens F-028 D-2 and changes no grade.

---

## 6. Forcing (C-6.3 §0.3)

- **F1(i), single cause: yes** for the sub-item change(s). What is needed: Δ-K8 (a count in the FS text); PROTOCOL C6-G1 (already adopted, a protocol rule, not a foundation Δ); and the case-level declaration `𝔅*` (part of the template). No other C-6 Δ enters: the queries use no `div`/`mod`, no C-6 row and no FS-16 change.
- **F1(ii), shown:** now shown at the sub-item level, by a validator, on the presented template plus a declaration. The queries are written in L₅ (G-2).
  - Not shown at the outcome level: no outcome changes.
  - The count is [Eval-Py] plus [IA], not Lean.
- **F1(iii), no weaker alternative: holds** [IA], qualified:
  - **The `max(1, |M|)` part of Fix 108 is not needed.** The draft-1 charge `|M|` also gives "expressed, missed" (F3: `2·|D_Int| + 8`). That is the same addition with a smaller empty-probe charge, not a weaker kind of addition. So it does not refute (iii) for Δ-K8, but U-14's closure is not forced by this case.
  - **No route on frozen C-5.6.** (1) Amended G-1(i) requires a modelled-device read count to be defined in frozen text, and C-5.6 defines none. (2) An E₅ *work* grade bounds work, not reads; F-028 D-1 refused it for V3-C5. (3) V3-C7's "O(height) descents with O(c) work per page" route (F-028 line 106) relies on a descent structure that `K_lsm`'s hash-probe `get` does not have. (4) A step presentation of `get` (one operation per block read, G-4) would turn an observer the challenge lists as `get(k) → Ok(V⊥)` into a protocol of operations. That conflicts with criterion 2's signatures. It is argued only (RK RESULT §4.3), and I did not build it.

---

## 7. RocksDB (secondary; argued, not graded at program level)

[IA; heads read from `research/experiments/C6-A1/RESULT.md` §2.1 and RK RESULT §4.3, as reported.]
- **Unit and declaration [Text, SPEC §7].** IO1 is "at most one data block per probed file … index and filter blocks are assumed cached". `B` is "entries per SST data block". This is cleaner than V3-C5.
- **As built, `𝔅 = {Blk}`.** (b) fails: `get` reads `EOp`/`EPut`/`EVal` and the per-run tree heads, which hold SST content that is not declared memory-resident. (c) fails: the answer comes from those heads, while the `Blk` reads decide only the corruption tag (RK §4.3: "reads exactly the blocks … to decide the `("corruption")` tag"). I did not find a checksum check that ties the logical heads to `Blk`. **Unexpressed (G-7).** This agrees with C-6.7 row 2 (α).
- **With every SST-content head in `𝔅`** (entries, trees, `Blk`; memtable heads outside `𝔅`): (a) and (c) plausibly hold, and (b) needs an audit of every head the `get` reads. I did not do that audit, so I do not claim (a)–(c) for RocksDB. If they hold, IO1 is missed: the start descent reads O(log n_run) tree nodes per probed run (C6-A1 `RunFold` shows 2–3 inner levels on 5–12 entries [as reported]). IO2 is missed likewise.
- **A finding about IO1 itself [IA].** When the entries of `k` that a `get` needs in one file exceed `B` (snapshots that keep many versions, or more than `B` operands that cannot be collapsed across pinned stripes), RocksDB itself reads more than one data block for that file. Every template that meets (a) must then read more than one device tuple. Under FS-12.9's "every host run" quantifier, IO1 as written is **unattainable**, not just missed. SPEC would need "assuming the needed entries of `k` per file fit in one block" for IO1 to be meetable.

---

## 8. T-H (C-6.7 §4.9 row 18), and the absence of Lean

- **T-H.** The I/O of the construction's own storage (an FS-16 backend's blocks and bytes) is **unexpressed at template level** and is reported separately. Nothing in §5 is a bound on it. `probe_𝔅` bounds reads of `K_lsm`'s modelled device heads only, as an E₅ plan bound (L-123).
- **Lean.** Not used. Kernel evaluation of the presented `get` alone took 7.6 GB (V3-C5.md line 8), and E₅ costing of the same query would be heavier. No `probe_𝔅` is modelled in Lean (C-6.7 leaves F-74's names to C6-FT). The Python transcription is labelled [Eval-Py] and is checked only against the nine kernel-checked answers.

---

## 9. Findings for the designer and the coordinator

1. **Index escape (bears on U-34 and on any future met grade).** E₅'s free hash index on every column subset is not a head. PROTOCOL (b) does not reach it, so `probe_𝔅` treats all index state over device heads as free and perfect. A met grade should require the challenge to declare index state memory-resident, or should charge index probes on device heads.
2. **(ii) gap for `ν = up-to-veto`** (§1 Note 1): the per-event clause should also count the separately reported grant members.
3. **Quantifier list** (§1 Note 2): name Fix 58's "every bijection" explicitly, or say why the count does not depend on it.
4. **(TC)(i) by citation** (§1 Note 3): restate `P_F + P_B` inside Fix 108.
5. **Row 16's reason** should read "Θ(|D_Int|) device probes from LET-Σ's enumeration of `sb`", not "versions(k) + O(#RT)" (§5.4). L-134 is not the binding reason for V3-C5, which has no work bound for reads.
6. **U-14 is not forced by this case**: the miss survives a bare `|M|` charge.
7. **V3-C5 per-`get` reading**: the challenge counts *runs*. The pre-registration should say which reading (R1 or R2) it grades. Only the range-scan change is reading-independent.

## 10. Files

- `research/experiments/C6-G1p/RESULT.md`: this file.
- `research/experiments/C6-G1p/probe_count.py`: the E₅ / Δ-K8 transcription, the sanity check against `RunGet.lean`, and families F1–F3 (`python -I probe_count.py`).
- `research/experiments/C6-G1p/run_output.txt`: its output, as quoted in §5.2.
