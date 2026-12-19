# F-031: Stage E failure analysis of C-6 v1

- **Date:** 2026-12-19.
- **Subject:** frozen C-6 v1 (`foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`, committed-blob SHA-256 `4ab39b3e…5c278`). It incorporates frozen C-5.6 v1 and C-4.12 v1 by reference (C-6 §0.0, lines 105–139). Not modified.
- **Independent evidence:** Stage D round 4: `validation/results/round4/SUMMARY.md`, the 20 files `V4-C1..V4-C12`, `V4-I1..V4-I8`, the strictness audit (`research/reviews/round4-audit-part1.md`, `round4-audit-part2.md`), and the orchestrator's decisions `research/findings/F-030-round4-grading-decisions.md`. **F-030 governs every round-4 outcome used here.** Where a grader's original grade differs, it is cited only as history.
- **Regression evidence (not independent):** `validation/results/regression-C6/SUMMARY.md` and its 54 case files, against the pre-registration `validation/regression/C-6/PREDICTION.md` (commit `1369940`).
- **Other inputs:** `formal/lean/Quintessence/C6/FAITH6.md`; `validation/real-structures/README.md`; `validation/PROTOCOL.md` (G-1..G-8, C6-G1); the models F-027, F-028 and F-029.
- **Status:** analysis. No Lean was run. `[MC-rep]` items are as the cited file reports them; they were not re-checked. The sealed repository was not read. `research/agent-log.md` was not read. No file other than this one was changed.

**Labels.** [Def] Definition · [Assum] Assumption · [Hyp] Hypothesis · [MC-rep] Machine-checked, as reported by the cited file · [IA] Informal argument · [Emp] Empirical observation (read or grepped from the cited files) · [Eng] Engineering decision already taken by the orchestrator (cited) · [Eng-prop] Engineering decision proposed here · [Unres] Unresolved question.

**Cause classes** (F-028 §3, unchanged):
- **FL** (foundation limit): the cause is a clause, limitation or ledger item of C-6 or of the bases it incorporates;
- **CG** (construction gap): a construction that would meet the requirement is argued but not presented (PROTOCOL G-2);
- **GJ** (grading judgement): the outcome turns on a reading of the protocol, here as decided by F-030 Q-1..Q-9;
- **CD** (challenge defect): the challenge is ill-posed, or a required bound or guarantee is (believed) unattainable as written.

**Forcing standard** used in §6 and §9: C-6 §0.1, lines 263–273. **F1** forced = a recorded verdict changes, (i) single cause, (ii) shown at the level of the original verdict, (iii) no weaker alternative. **F2** provisional = (i) and (iii) hold, change predicted but not yet shown. **F3** otherwise: ledger.

---

## 1. The evidence and its limits

1. [Emp] **Only round 4 is independent evidence about C-6.** Its 20 items were sealed on 2026-12-19 before any C-6 text and disclosed after the freeze (`round4/SUMMARY.md` lines 4–6). The orchestrator knew the item names but not their contents (same file, line 7). The regression cases are disclosed, and C-6's design was written against them.
2. [Emp] **No case is Accommodated (machine-checked).** Every round-4 Lean file is a self-contained, challenge-level model with no import of the C-6 machine (audit part 1 §4, line 312; part 2 §4). The exception is `V4/I6/Queries.lean`, which evaluates three of I6's template queries on the C-6 evaluator. I6's main `read` query (an eight-row L₆ disjunction) was killed at the 3000 MB cap (V4-I6 line 77). V4-I7 did not attempt a C-6-machine model for that reason (V4-I7 line 8).
3. [Emp] **Every round-4 cost grade is χ = coop.** The results that state a regime state coop, and positive χ = nc claims are [IA] under C-6 R-6 (C-6 line 219). Examples: V4-C1 line 131, V4-C3 line 101, V4-I6 line 96.
4. [Emp] **The builder was the grader.** Four grading agents built and graded their own batches (`round4/SUMMARY.md` line 9). The audit was done by an agent that "did not build any of these cases" (audit part 1, header).
5. [Emp] **A Stage D precondition named in the freeze text was not met.** C-6 says the template-level A0–A6 checker "stays a Stage D precondition" (C-6 line 203; carried lists lines 1099, 1113). No such checker exists in `formal/lean/Quintessence/C6/` (directory listing; no file mentions A0–A6). Round 4 ran anyway. This is one reason no outcome could exceed "informal".
6. [Emp] **Isolation caveat** (as in every result): the grading model's prior knowledge of the real engines (C1–C12) was not removed.

## 2. Totals

### 2.1 Round 4

| Outcome | As graded | **Governing (F-030 §3)** |
|---|---|---|
| Accommodated (machine-checked) | 0 | **0** |
| Accommodated (informal) | 14 | **7** (C6, C9, C11, I1, I4, I6, I8) |
| Accommodated at unacceptable cost | 1 | **7** (C1, C2, C3, C4, C5, C10, C12) |
| Not accommodated (either kind) | 0 | **0** |
| Challenge ill-posed | 5 | **6** (C7, C8, I2, I3, I5, I7) |

[Emp] **11 of 20 grades changed** between grading and governing outcome (F-030 §2 table, lines 23–35): 9 became more severe (C1, C2, C3, C4, C5, C10 informal → cost; C8, I5, I7 informal → ill-posed), and 2 less severe (I1, I8 ill-posed → informal). *Record discrepancy:* F-030 line 5 says "7 grades too lenient and 2 too harsh". That matches audit part 1 alone (7 lenient, 1 harsh; line 36) plus part 2's harsh I8, and omits part 2's two lenient grades, I5 and I7 (part 2 line 27). F-030's own §2 table lists all 11.

### 2.2 Regression on C-6 (54 items, not independent)

[Emp, tallied from the 54 case files' "C-6 verdict" rows]

| Group | Informal | Unacceptable cost | Construction failure | Inherent | Ill-posed |
|---|---|---|---|---|---|
| Round 1 (15) | 9 | 3 (C6, C7, C8) | 2 (BI-3, C4) | 1 (BI-6) | 0 |
| Round 2 (15) | 9 | 4 (P-A2..P-A5) | 0 | 2 (PB2-3, PB2-5) | 0 |
| Round 3 (20) | 7 | 7 | 0 | 4 (V3-C1, C6, C8, C10) | 2 (V3-I3, I8) |
| Real structures (4) | 1 (SQ) | 3 (RZ, RK, TP) | 0 | 0 | 0 |
| **Total (54)** | **26** | **17** | **2** | **7** | **2** |

Every verdict equals its C-5.6 baseline (`regression-C6/SUMMARY.md` lines 13–20). The pre-registered net prediction, "case-outcome changes attributable to C-6's Δs: 0" (`PREDICTION.md` line 59), holds.

### 2.3 Across rounds 1–4 (independent evidence only; three different candidates)

| Outcome | R1+R2, C-4.12 (30; F-027 §1) | R3, C-5.6 (20; F-028 §2 after §4) | R4, C-6 (20; F-030) | All 70 |
|---|---|---|---|---|
| Machine-checked | 0 | 0 | 0 | **0** |
| Informal | 14 | 7 | 7 | **28** |
| Unacceptable cost | 3 | 7 | 7 | **17** |
| Construction failure | 1 | 0 | 0 | **1** |
| Inherent | 12 | 4 | 0 | **16** |
| Ill-posed | 0 | 2 | 6 | **8** |

Derived rates over well-posed items [Emp, arithmetic]:

| | R1+R2 (30 well-posed) | R3 (18) | R4 (14) |
|---|---|---|---|
| Semantically accommodated (informal + cost) | 17 (57%) | 14 (78%) | 14 (100%) |
| Cost-faithful (informal) | 14 (47%) | 7 (39%) | 7 (50%) |
| Not accommodated | 13 (43%) | 4 (22%) | 0 (0%) |

Caveats [IA]:
- the C-4.12 counts used the lenient D-2 rule (F-028 line 35), so its informal count is an upper bound;
- the challenge sets differ in authors and emphasis;
- 19 of 20 round-4 graders state that their case would grade the same on C-5.6 (§5.1). So round 4's 0 "not accommodated" says more about round 4's well-posed sample than about C-6. That sample has no concurrent-history specification, no real-valued observer and no function-valued argument (the round-3 FL failures, F-028 §6.1). C7 and C8, the two distribution-flavoured items, are ill-posed.

The comparison between rounds is indicative, not controlled.

## 3. Classification of round-4 outcomes

Every non-informal governing outcome is listed, plus the informal ones whose grade carries a recorded sensitivity.

| Id | Governing | Class | Specific cause (clause, limitation, ledger item) | Same on C-5.6? |
|---|---|---|---|---|
| C1 | Unacceptable cost | **GJ** (+CD?) | F-030 **Q-3**: G-5 applied as written (PROTOCOL lines 187–191). The vacuum cost is O(C·pages + entries), against a bound stated without page capacity C. The audit believes no worst-case implementation meets the bound uniformly in C [IA, audit part 1 §2 C1(a)]. If so, the bound itself presupposes a constant `cap`: CD, like C-6 L-137 (line 1406). Lookup row conditional on prefix pruning (Q-2; a challenge defect, not decisive) | yes (V4-C1 line 13) |
| C2 | Unacceptable cost (bound not expressible) | **FL + GJ** | C-6 **L-136** (line 1405): a "met" `probe_𝔅` grade needs index state declared memory-resident, and challenge 2 declares none (F-030 Q-5: not relaxed retroactively; U-35, line 1476). **Independently**, PROTOCOL C6-G1 condition (b) fails: the reader table and handles are not declared memory-resident (audit part 1 §2 C2). Either failure suffices | yes. Δ-K8 had made the bound expressible (V4-C2 line 13). C-6's own L-136 removes that again, so the outcome equals C-5.6's |
| C3 | Unacceptable cost | **CG + FL** (each sufficient) | (a) CG: the read_committed fetch walks markers; skip links over markers (O(1) per append) would meet the literal bound, but they are argued, not built (G-2; audit part 1 §2 C3(a)). (b) FL: the `sort` decoder charges Θ(r log r) (C-4.12 FS-11.2, line 1193), and no limitation row records it | yes (V4-C3 line 13) |
| C4 | Unacceptable cost | **FL + CG** (each sufficient) | (a) FL: the range read's `sort` decoder is Θ(m log m) against O(log n + m). (b) CG: pending `clear`s are walked but not returned; a per-transaction path-copied tree is argued, not built (audit part 1 §2 C4) | yes (V4-C4 line 13) |
| C5 | Unacceptable cost | **GJ** (+CD?) | Q-3: recovery is O(S) per slot and per page, with S sectors per page, against a bound without S. Uniform attainability is doubted [IA, audit part 1 §2 C5]. C-6's FA-2T and TornDetect are not used: the challenge's tears are S-level (**L-117**, line 1243) | yes (V4-C5 line 13) |
| C6 | Informal | — (L-117 note) | C-6's commit-class map, `delayed(δ)` and SC-1m prefix recovery are "the platform's own version" of asynchronous commit, but they "cannot be used here" (**L-117**, U-12, line 1434). Class map per program, not per transaction (V4-C6 line 118) | yes (V4-C6 line 13) |
| C7 | Ill-posed | **CD** | G2 false for the defined protocol (`cex_g2` [MC-rep]). Observation (FL, no limitation row): an integer token counter can regress under a `delayed` class. **D8′** (line 742) protects only Idents, and L-118 (line 1249) lets discarded states impose nothing (audit part 1 §6 item 3) | yes (V4-C7 line 13) |
| C8 | Ill-posed | **CD**; GJ (Q-1) decided the category | G1 false under the gid reuse the challenge allows (`cex_gid_reuse` [MC-rep]). The only repair adds an unlisted error, which fails Q-1(c) | yes |
| C10 | Unacceptable cost (bound not expressible) | **GJ + CG** | Q-4: G-1's exception covers accuracy bounds over an idealised hash, not expected-cost bounds. The presented template takes the level as an argument and states the expectation at meta level (V4-C10 line 98). CG: the F-028 D-1 route (an expected-cost reference R, with the host deterministic under an assumption on `H`, as in V3-C2) was available and declined (audit part 1 §2 C10). Foundation: no randomness source; not the deciding cause, because the D-1 route exists | similar (V4-C10 line 13: construction possible on C-5.6) |
| C12 | Unacceptable cost | **FL** (sole) | `seq(pos)` decoder: `‖R‖ + n·⌈log₂(n+1)⌉ + 1` makes the O(n) ordered scans Θ(n log n). A position-tagged set would move the cost to the consumer, which criterion 13 forbids (V4-C12 lines 77, 87). **No limitation row** in C-4.12, C-5.6 or C-6 (V4-C12 line 91; confirmed by audit part 1 §6 item 1). Other bounds argued met | yes (V4-C12 line 13) |
| I2 | Ill-posed | **CD** | Obligation 5 fails after a merge followed by re-registration. Conditional strict grade: unacceptable cost, because `fold` needs per-byte witnesses and A6-w fails (L-12/L-105 family; audit part 1 §2 I2) | yes |
| I3 | Ill-posed | **CD** | `exact_meaning_false`, `obl1_second_false` [MC-rep]. Conditional grade corrected to unacceptable cost: LET-Σ over `Log ∧ s_j < l` enumerates the log, because `<` has no index (**K4** in the ledger, line 310). A ground-started TC would meet the bound (fix argued: CG). `rebuild` reads other owners' heads, outside FS-14's single-owner relation (FL, no limitation row; audit part 1 §6 item 5) | yes; Δ-A1 (ledger) would change the strict reading (V4-I3 line 13) |
| I5 | Ill-posed | **CD**; GJ (Q-1) decided the category | A1's repair loses the honesty guarantee: garbage can be acknowledged (audit part 2 §2 I5; Q-1(c)). Sensitivities if gradable: Q-7 (a synchronous-write bound met by an S-level count while F₆ persists Θ(\|v\|)), Q-8 (`space_H` unbounded). Head-level delayed durability is in the ledger, "breaks D1" (line 314) | yes (V4-I5 line 13) |
| I6 | Informal | — (GJ-sensitive) | Q-6: ownership read as write authority. Strict reading: unacceptable cost. Two mutually reading frozen owners cannot both be installed (FS-6 **H2/MO3**, C-4.12 lines 956, 976), and FS-14 has no multi-owner relation. **No C-6 limitation row** (audit part 2 §6 item 1) | yes (V4-I6 line 13) |
| I7 | Ill-posed | **CD**; GJ (Q-9, Q-1) | `masking` [MC-rep], plus a hand-traced void extension: obligation 5 is unsatisfiable under the persistence reading. If gradable under Q-6 strict: Not accommodated (inherent), by H2/MO3 (audit part 2 §2 I7) | yes (V4-I7 line 13) |
| I1, I8 | Informal, defect recorded | CD (minor) | Q-1: scope or wording slips whose repairs pass (a)–(c) | yes |
| C9 | Informal | — | O(u) split tables stand in for `div`/`mod` (L-132, line 1369; Δ-A1 in the ledger), within the O(u) space bound (audit part 1 §2 C9) | yes |
| C11 | Informal | — (L-117 note) | The challenge's file system is the subject, so C-6's FA-NS is not used (FS-0 B3) | yes (V4-C11 line 13) |

[IA] **Counts by class (governing).**
- **Unacceptable cost (7):**
  - FL alone: **C12**;
  - FL + CG, each sufficient: **C3, C4** (the FL cause in both is the decoder);
  - FL + GJ, each sufficient: **C2** (the FL cause is C-6's own L-136);
  - GJ, possibly CD: **C1, C5** (G-5);
  - GJ + CG: **C10**.
- So FL is a deciding cause in 4 of 7 cost cases, and the **sole** cause in 1 (C12). The FL causes are FS-11.2's decoder charge (3 cases, inherited from C-4.12) and L-136 (1 case, a C-6 addition). No cost case is decided by anything C-6 added in its favour.
- **Ill-posed (6):** all CD. For 3 of them (C8, I5, I7), GJ under F-030 decided the category against the grader's "informal".
- **Sensitive informal grades:** I6 (Q-6). C6 and C11 carry L-117 notes but are not sensitive.
- No round-4 case is decided by B1 (concurrency), B2 (function arguments) or A4 (reals), which together decided 4 round-3 cases (F-028 §3).

## 4. Regression: sub-item misses and C-6-caused changes

| Item | What happened | Class | Specific cause | Verdict moved? |
|---|---|---|---|---|
| **P-B2**, PREDICTION row 11 (line 27), partial miss | Integrity becomes claimable through FA-6′/SC-INT, but only for corruption that a block's own content reveals. K2 (stale block) and K3's stale target are rollback-type corruption, "outside every admissible CM". `vcow`'s K2/K3 detection uses parent-held generations, so it stays a backend theorem outside FS-16 (R2-P-B2 lines 9–11, 28–36) | **FL** (C-6 design) + prediction error | C-6 **L-122 as restated by R-8** (C-6 lines 144–147): "Rollback-type corruption is outside every admissible CM"; FA-6′'s per-block detectability. FAITH6 **F-81**: FA-6′ and SC-INT NOT-MODELLED | no (informal, unchanged) |
| **P-A5**, unregistered, **worse** | Proof generation as a witnessed read-only operation fails A6-w. Under Fix 96, R's newly live output blocks no longer count in `wlive_R`, so `wlive_R = O(1)` against a Θ(log n) witness. There is no witness-free route (L-105) (R2-P-A5 lines 62, 86, 97) | **FL** (C-6-caused) | C-6 **FS-12.5 Fix 96**, Δ-K6 (lines 409–411), interacting with L-105 | no (already unacceptable cost by G-6) |
| **RocksDB T-IO**, row 2 (line 18), hit with an unlisted branch | Declaring the per-run tree nodes as cached index would meet the snapshot half of IO1 on a lenient reading of the size clause. L-136 blocks the current-state `get`, so IO1 stays unmet (RS-rocksdb lines 107–124) | **FL + GJ** | **L-136**; G-5 (B per template); **L-134** (line 1393) | no |
| P-A1 (not C-6-caused) | `update_ref`'s O(1)-block bound rests on an argued incremental backend; F-028 D-6 omitted P-A1 (`regression-C6/SUMMARY.md` line 35) | **GJ** (an earlier inconsistency) | G-6 | carried and flagged |
| SQLite page reads (not C-6-caused) | Expressed as work grades, while RocksDB ruled block reads by observers not expressible. C-6's Δ-K8 text sides with RocksDB (RS-sqlite lines 50–54) | **GJ** (an earlier inconsistency) | G-1(a); Δ-K8 (iii) (C-6 line 464ff) | carried and flagged |

[Emp] Other regression observations (`regression-C6/SUMMARY.md` lines 40–44):
- every backend proved on C-6 is still whole-state (`redoGroup6`), so **G-6 still decides P-A2..P-A5**;
- round 2's per-sector tearing fits "FA-2 or FA-2T" only informally;
- P-B3's bounded recovery depends on SC-DR without a full scan (L-125);
- V3-C5's obligations 4 and 5 could now be stated at FS-16 level, but the template was not rebuilt;
- the X-ORD constructions CG1 and CG3 exist but are ungraded.

## 5. C-6's own changes: did any of them decide anything?

### 5.1 Per change

| C-6 change | Round 4 use | Decided a governing grade? | Regression effect | Evidence status |
|---|---|---|---|---|
| **Δ-P1..Δ-P6** (FS-16: crash kinds, namespace, classes, D2′–D4′, D8′, FA-1′/SC-8/SC-DR/SC-RM, FA-6′/SC-INT, FA-2T/TornDetect) | **Never used in an accommodation.** 11 of 20 results cite L-117 (C1, C2, C5, C6, C7, C8, C11, I3, I5, I6, I7; grep). The 4 crash-specifying cases (C5, C6, C11, I5; F-030 §4 item 8) all simulate the crash at S level. C7, C8, I6 and I7 use FS-16 only in a "§5 durability discussion" of F₆'s own crashes below S | **No** | Statement-level gains: PREDICTION rows 4, 6, 8, 9, 10 hit (RocksDB delayed durability, SQLite findings 4–6, Redis fsync policies for a single-process idealisation, TPC-C obligation 8 now conditional on FA-1′(e), V3-C11's finding answered). Row 11 (P-B2) is a partial miss (§4) | FAITH6 (lines 85–95): F-81 (FA-6′/SC-INT) and F-82 (FA-2T) NOT-MODELLED; F-77 FA-NS on a namespace-only model; F-79 D8′ not linked to `Alloc`; F-88 PARTIAL. No backend relying on `rename` has model evidence (L-139, line 1408). FA-NS has no backend instance (L-127) |
| **Δ-K8** `probe_𝔅` | **Once**, in C2 (`round4/SUMMARY.md` line 60). It expressed the `get` page-read bound, and C-6's own **L-136** struck the "met" grade | **No** (net). C2's governing outcome equals its C-5.6 outcome | V3-C5: two sub-items "not expressible" → "expressed, **missed**" (row 16, graded before freeze). RocksDB T-IO: not met under any declaration (row 2) | F-74 MATCH/EXACT; `probe_𝔅 ≤ E` only for TC-free formulas (L-140); invariance through `invoke` not proved (R-7) |
| **Δ-K3** χ stated; nc validated | Every result states χ, and every grade is χ = coop (§1 item 3) | **No** | none | C6-K3 discharged for `K_map` and `K_slowfail` only (R-6, lines 215–219). Positive nc claims for any other template stay [IA] |
| **Δ-K6** (position-head guidance; L-114–L-116; Fix 96) | Position head used by C10, C12 and I8. Each says the same pattern follows from C-5.6 Δ9 (V4-C10 line 13, V4-C12 line 13) | **No** | **Fix 96 made P-A5's proof-generation sub-item worse** (§4). SQ `scanWit` resolved against the witnessed form, outcome unchanged (row 5) | F-84: Fix 96 constrains a reference-model input, not a model object |
| Δ-B (declared boundaries), Δ-E1 (indexed evaluator) | Boundaries cited (B3 in C11; B4 in I4). **The indexed evaluator `evalQIx6` was used by no round-4 file** [Emp: grep of `validation/results/round4/` and `formal/lean/Quintessence/Validation/V4/`]. I6 used `evalQ6`/`eval6` | No | none | `evalQIx6_eq_evalQ6` [MC-C6, as reported] (C-6 line 302) |

### 5.2 Verdict on C-6's aims

The aims are those of C-6's title ("frozen C-5.6 v1 with a repaired failure model") and Δ list (§0.2), and those of F-029: G5 as "C-6's **first** priority for the real-database goal" (F-029 line 129), and the expected movements in F-029 §6.1 (lines 221–230).

| Aim | Achieved? | Evidence |
|---|---|---|
| FS-16 can **state** the real engines' durability and the fsyncgate protocol | **Yes, at statement level**, with declared idealisations | rows 4, 6, 8, 9, 10 hit. Single-process only (L-130). FA-1′ assumes per-handle errseq (L-124) |
| Replace the S-level device models with **C-6's own commits** (F-029 §6.1, first bullet) | **No** | L-117 (line 1243). In round 4, every crash-specifying case simulates the crash at S level |
| V3-I8 `Volatile` becomes expressible (F-029 §6.1) | **No** | The volatile class is in the ledger, "unsound as drafted" (line 328) |
| R-INT: no admissible lying backend (F-029 P5) | **Partly** | Claimable only for block-local detectable corruption. Stale-block faults are outside (P-B2, §4). NOT-MODELLED (F-81) |
| Read I/O expressible as a construction quantity (F-029 K8) | **Expressible, never met** | 0 "met" `probe_𝔅` bounds across the 74 graded items. The two expressed sub-items (V3-C5) are misses. C2's would-be met grade is struck by L-136 |
| χ = nc validated (F-029 K3) | **Narrowly yes** | `K_map`/`K_slowfail` only. No round-4 grade at nc |
| No regression | **Yes at case level; no at sub-item level** | 54/54 verdicts unchanged. One sub-item is worse (P-A5, Fix 96) |
| Pre-registered net effect: 0 outcome changes | **Yes** (the prediction held) | `PREDICTION.md` line 59; `regression-C6/SUMMARY.md` line 22 |

[IA] **Plain statement.** C-6 achieved what it pre-registered: statement-level repairs to FS-16, and no case made worse. It did **not** achieve the substantive aim behind those repairs, that the failure model and the I/O measure should bear on accommodation outcomes.
- Across 74 graded items (20 independent, 54 regression), C-6 changed **0 verdicts**.
- In round 4, 19 of 20 graders say their case would grade the same on C-5.6 (§3, last column). The 20th, C2, returns to the C-5.6 outcome under C-6's own L-136.
- The negative evidence:
  - the probe count was used once and failed (L-136);
  - FS-16's crash kinds and commit classes were never exercised in an accommodation (L-117);
  - one sub-item got worse (P-A5, Fix 96);
  - P-B2's integrity claim fails for stale-block faults (L-122/R-8);
  - four FS-16 clauses lack model evidence (F-77, F-79, F-81, F-82).
- [IA] One structural reason: C-6's standard F1 (ii) lets an FS-16 addition be forced by an FS-text "cannot be stated" verdict (C-6 line 270). Such verdicts enter no accommodation grade while L-117 keeps FS-16 out of FS-14. Δ-P1..Δ-P6 were therefore forced without any route by which Stage D could test them.

## 6. Dominant gaps across rounds 1–4

### 6.1 Counts

"Decided" means a governing (or F-028-adjusted) outcome rests on the gap. "Sole" means no other cause suffices. Columns: R1–2 on C-4.12 (F-027), R3 on C-5.6 (F-028), R4 on C-6 (F-030), and the C-6 regression.

| # | Gap | R1–2 | R3 | R4 | Regression on C-6 | Total decided (independent) |
|---|---|---|---|---|---|---|
| G-a | **Challenge quality** (ill-posed items) | 0 / 30 | 2 / 20 (I3, I8) + 1 defect (C4) | **6 / 20** (C7, C8, I2, I3, I5, I7) + defects (I1, I8; C1, C2 minor) | SPEC errors in all 4 real-structure tests; one decided RZ (README line 12; F-029 D11) | **8 / 70** (11%); inventions 6/16 (38%) in R3–R4; withheld 2/24 |
| G-b | **Unbuilt constructions** (CG under G-2) | n/a (D-2 not yet a rule) | 6 (C3, C5, I1, I5, I6, I7: co-causes) | 3 (C3, C4, C10: co-causes); I3 conditional | CG1–CG4 unbuilt (`PREDICTION.md` §4.9.2) | 9 (all co-causes) |
| G-c | **Ordered output n log n** (FS-11.2 `seq`/`sort` decoders, LET-CAT; **no limitation row**) | 0 | 0 (V3-C1 `toList` has no stated bound, V3-C1 line 114) | **3** (C12 sole; C3, C4 co-sufficient) | 0 | **3** (1 sole) |
| G-d | **Whole-state backends** (G-6) | P-A2, P-A4 as gaps (F-027 §2) | — | 0 (Q-7 moot) | **4** decided (P-A2..P-A5), plus P-A1 flagged | 0 independent; 4 regression |
| G-e | **G-5 parameter uniformity** (device geometry) | (PB2-6 uniform cost unexpressed) | (V3-C2's 2^f, declared non-decisive) | **2** (C1, C5; each sole) | RK T-IO via L-134 (contributes) | **2** |
| G-f | **L-136 / C6-G1 (b) coverage** | — | — | **1** (C2, with (b)) | RK row 2, unlisted branch (sub-item) | **1** |
| G-g | **Randomness / expected cost** | 1 (PB2-3, with secret state) | 0 (V3-C2 used the R-coins route) | **1** (C10, with CG) | PB2-3 inherent, unchanged | **2** |
| G-h | **Multi-owner composition** (FS-6 H2/MO3; no FS-14 multi-owner relation; FS-9.6 [Conj]) | PB2-5 (consent, a related R-AUTH gap) | untested | **0 decided**; 3 sensitive (I6 → cost, I7 → inherent, I3 argument outside FS-14) | PB2-5 inherent | 1 related; 3 sensitive |
| G-i | **L-117: no crash events in FS-14** | — | 0 (V3-I8 `Volatile` conditional) | **0 decided**; cited by 11/20; 4 crash-specifying | all 4 real-structure tests model the device at S level (F-029 D5) | 0 decided; the largest *untested-mechanism* gap |
| G-j | **Integer counters under delayed classes** (D8′ covers Idents only) | — | — | 0 (C7 observation; C7, C8, I6 had to declare the durable class) | — | 0 |
| G-k | **Per-byte strings and L-12 family** (A3; no `div`/`mod`, Δ-A1 ledger) | 4 failures + 2 costs (F-027 rank 2) | V3-C6 (with A4), V3-I7 contributes | **0** (conditional only: I2 fold, I3 strict reading; C9 tables within bound) | C3, C4, V3-I5 unchanged (ledger) | 5, declining to 0 |
| G-l | **Read I/O met nowhere** (Δ-K8 + L-134/L-136/L-137) | — | V3-C5 (not expressible) | C2 (via G-f) | V3-C5 expressed and missed; RK not met | overlaps G-f |

Retired gaps, for context [Emp]: L-70 (structured arguments), F-027's rank 1 with 9 failures, decided no round-3 or round-4 case in its original form (F-028 §6.2). Concurrency (B1), function arguments (B2) and reals (A4) decided 4 round-3 cases and no round-4 case.

### 6.2 Per gap: where the fix belongs, and whether it is forced

| Gap | Fix belongs in | Forced under F1–F3? | Reason |
|---|---|---|---|
| G-a challenge quality | **challenge process** (Stage A) | n/a | Every one of the 8 is a CD. All 8 round-4 false-guarantee findings (6 ill-posed, plus the I1 and I8 defects) were found with small challenge-level Lean models by the graders: C7 `cex_g2`, C8 `cex_gid_reuse`, I1 `obl4_literal_false`, I2 `obl5_false`, I3 `exact_meaning_false`, I5 `a1_first_phrasing_false`, I7 `masking`, I8 `token_ambiguous` [MC-rep]. Every round-4 Lean file ran with a peak of 225–2,970 MB (`round4/SUMMARY.md` line 11); I2's took 235 MB and 3 s (V4-I2 line 8). The self-checks "each re-ran only the example" (audit part 2 line 306) |
| G-b unbuilt constructions | **construction** (graders build what they argue) | n/a | G-2 grades the presented template. These are not foundation failures |
| G-c decoders | **foundation** (FS-11.2) | **Provisional (F2)** [IA]. (i) holds for C12: "everything else is accommodated" (V4-C12 line 89). (iii) holds as far as I can see: a set output is refused by criterion 13, LET-CAT carries the same ordering charge (Fix 55), and a limitation row changes no verdict. (ii) is not yet shown: a validator must grade C12's program-level template under a revised charge. C3 and C4 fail (i): each also needs a construction | A `seq` decoder over a relation whose position column is checkably a permutation of `0..n−1` can be charged O(‖R‖): range and distinctness are checkable with hash probes [IA; not built]. The **missing limitation row** is a text defect that must be corrected in any case |
| G-d whole-state backends | **persistence-model construction** (prove an incremental backend under FS-16) | n/a (not a foundation addition) | G-6 is explicit: "until an incremental backend is proved". It has decided P-A2..P-A5 since F-028 D-6 |
| G-e G-5 geometry | **protocol and challenge process** | Not a foundation item (F3) | If no implementation meets the bound uniformly in the geometry (audit's [IA]), no foundation can. Challenges should name geometry parameters in their bounds, or declare them constant |
| G-f L-136 / (b) | **protocol first** (U-35: an index confined to one charged unit; what (b)'s "declared memory-resident" requires); foundation second (U-34 block-granular count) | **Ledger** for any foundation change: (i) fails for C2, because protocol (b) also fails independently | |
| G-g randomness | **protocol** (decide whether the hash-derived route is acceptable for expected-cost bounds; F-030 Q-4 kept G-1 as written) | **Ledger** for a randomness source: (iii) fails, because the D-1/V3-C2 route is a weaker alternative | |
| G-h multi-owner | **foundation** (an FS-14 relation for several owners; registration of mutually reading frozen extensions) **and challenge process** (composition items must say whether owners are separately registered) | **Ledger** (no governing verdict changes, because Q-6 was decided leniently). A **limitation row is required**: F-030 Q-6 "recorded as a C-6 limitation for the next candidate" (F-030 line 16) | It is also K4's open forcing case (1) (C-6 line 310), so the two should be tested together |
| G-i L-117 | **foundation** (U-12: crash events in FS-14) | **Ledger** by F1 (no verdict change is predicted: crash-specifying cases are already informal by S-level simulation). **But it is validation-enabling**: without it, FS-16 changes cannot be tested by Stage D at all | §5.2 last bullet |
| G-j integer counters | **foundation text** (a limitation row); mechanism (D8′ generalised to declared monotone counters) | Row: a text correction. Mechanism: **ledger** (0 verdicts) | |
| G-k strings | foundation (A3, U-11) | **Ledger** (0 round-4 verdicts) | Pressure is falling |

## 7. Methodology

### 7.1 What went wrong [Emp, with IA where marked]

1. **Lenient grading, two rounds running.** In round 3, F-028 moved 2 of 20 grades, both toward severity (F-028 §5). In round 4, the audit moved **11 of 20**, 9 toward severity (§2.1). Of the 14 grades the graders recorded as informal, 9 (64%) did not survive. The misreadings recur:
   - G-5 read as **permitting** parameter-dependent constants (C1, C5);
   - the FS-11.2 decoder charge left out (C3, C4);
   - L-136 / (b) read past (C2);
   - G-1's exception widened from accuracy to cost (C10);
   - false required guarantees graded informal (C8, I5, I7), and repairable slips graded ill-posed (I1, I8).
2. **Builder = grader** (§1 item 4). [IA] An agent that has built a template has a stake in its grade. The audit, by an agent that built nothing, reversed most of the leniency.
3. **Cross-batch inconsistency.** The same rule was applied differently by different graders: decoders (C12 vs C3, C4), G-5 (I3 vs C1, C5), false guarantees (C7 vs C8; I5 vs I8) (audit part 1 §5; part 2 §5).
4. **Lean at challenge level only.** No template-level check. The C-6 evaluator could not decide I6's eight-row `read` query within 3000 MB. The proved-equal indexed evaluator `evalQIx6` was not used. The A0–A6 checker, a stated Stage D precondition, did not exist (§1 items 2, 5).
5. **Grading rules not written into the protocol.** F-028 D-1..D-8 became PROTOCOL G-1..G-8 (PROTOCOL line 111). F-030's Q-1 (sharpened), Q-3, Q-4, Q-6..Q-9 are not in PROTOCOL [Emp: grep finds no F-030 or Q-1 there]. U-19 (writing F1–F3 into methodology or PROTOCOL; C-6 §8.1) is open.
6. **No Stage A self-check rule.** PROTOCOL Stage A (lines 9–28) has no consistency or attainability check [Emp: grep finds no "self-check"]. The v4 inventions had self-checks that re-ran only the examples (audit part 2 line 306).
7. **No pre-registration for the independent round.** C-6 pre-registered the regression, but no file predicts which round-4 items C-6's Δs would decide. [IA] Such a prediction would have exposed beforehand that the answer was "none", because L-117 keeps FS-16 out of FS-14.

### 7.2 Recommendations [Eng-prop]

1. **Mandatory independent audit** before any round summary, by an agent that built none of the cases, with a Q-list decided by the orchestrator (as F-030). Make it a PROTOCOL Stage D step, not an option.
2. **Separate builders from graders.** A builder presents the template and its own claimed grades. A different agent grades them under the checklist.
3. **Grading checklist**, filled in per case and per bound:
   - (a) list every challenge parameter and state, for each bound, whether its constant is independent of each one (G-5);
   - (b) for every sequence-valued output, the decoder and its charge (FS-11.2);
   - (c) for every "met" `probe_𝔅` bound, the memory-resident declaration of every index state and of every non-device head read (L-136; C6-G1 (b));
   - (d) G-1: is each bound over a quantity the construction defines? The exception covers accuracy over an idealised hash only;
   - (e) G-2: is the graded template the presented one, and is every "fix argued" listed?
   - (f) FS-12.9 grades: does `space_H` hold, or is a G-1(b) restatement used, with its space price stated (Q-8)?
   - (g) χ stated;
   - (h) false required items: the Q-1 (a)–(c) test;
   - (i) the strict reading is the headline;
   - (j) "same on the previous candidate?" with a reason (all 20 round-4 results did this: keep it).
4. **A consistency pass across batches**, by rule (one reviewer checks every case's decoder charges, every case's G-5, and so on), before the audit.
5. **Sealing-agent self-check**, required in Stage A:
   - (a) a bounded executable model of the challenge's own operations, run against every required guarantee, beyond the example (all 8 round-4 false-guarantee findings came from small bounded models, §6.2);
   - (b) for every cost bound, a sketched reference implementation that meets it **uniformly in every named parameter**; otherwise the bound must name the parameter or declare it constant (C1, C5; RocksDB IO1 / L-137);
   - (c) composition items state whether owners are separately registered (Q-6).
6. **Evaluator performance as an engineering requirement**, with a pass/fail benchmark before the next Stage D:
   - template-level evaluation of I6's `readQ` and of one round-4 storage template's main query, on states of at least 20 facts, within the 3 GB cap, through `evalQIx6` or a compiled evaluator cross-checked by `decide +kernel` on tiny states;
   - the A0–A6 checker treated as a hard precondition for Stage D, as C-6 R-3 already says.
7. **Write F-030's decisions into PROTOCOL** (as G-9.. or amendments to G-1, G-5, G-6), and answer U-19, before the next candidate is frozen.
8. **Pre-register the independent round as well**: the candidate's authors state, before disclosure, which kinds of sealed case each Δ should decide, and what would count against it.

## 8. Readiness for the directive's goal

The goal: "a minimal foundation that can accommodate existing and future data structures without itself changing".

1. **Semantics** [Emp, §2.3]. In round 4, 14 of 14 well-posed items are semantically accommodated: identity, operations, observations, invariants and failure semantics are given, and cost is set aside. The rates in the three independent rounds are 57%, 78% and 100%. With the caveats of §2.3 (sample composition; same grades on C-5.6), the trend supports F-028's H-F1″. That hypothesis covers state-based, single-writer structures with flat atomic arguments and polynomially bounded L-definable observers; it is not universality.
2. **Cost** [Emp]. 7 of 14 well-posed round-4 items (50%) are cost-faithful, against 39% in round 3. Of the 7 cost failures:
   - 3 rest on a foundation clause (the decoder), all inherited from C-4.12;
   - 1 rests on a C-6 limitation (L-136) and a protocol condition;
   - 3 rest on protocol readings (G-5 twice, G-1 once), two of which may be challenge defects;
   - 3 also have unbuilt fixes.
   
   [Hyp] If the decoder charge is revised, the C3/C4 fixes are built, and the protocol questions are settled leniently, every round-4 well-posed item could be informal. That is a hypothesis about future work, not evidence.
3. **Without itself changing** [Emp]. The foundation changed after every independent round (C-4.12 → C-5.6 → C-6). C-6's changes moved no verdict (§5). Round 4 provisionally forces one more foundation change (the decoder, §6.2) and several text corrections (§9). Measured by "verdicts that would need a foundation change to improve": 1 of 20 in round 4 needs a foundation change alone (C12); 3 of 20 need one at all (C3, C4, C12). That is the lowest share so far. In round 3, FL decided 11 of 20, alone or with CG (F-028 §3); on C-4.12, 16 of 30 failed for foundation causes (F-027 §1).
4. **Minimality** [IA]. C-6 adds no logic construct (L₆ = L₅, Β₆ = Β₅, E₆ = E₅; C-6 line 52 note). Every cost and algebra item went to the ledger under F1–F3. The FS-16 additions are large (Δ-P1..Δ-P6) and untested by Stage D (§5.2). U-2 (are `ser`, CAT and `H` justified beyond the regression set?) stays open.
5. **Evidence quality** [Emp]. 0 of 70 independent items, and 0 of 54 regression items, are machine-checked at template level. The evaluator cannot handle realistic template queries (§7.1 item 4). Every positive claim is therefore informal, and 64% of informal grades did not survive one audit in round 4.
6. **Challenge quality** [Emp]. 30% of round-4 items were ill-posed, and 38% of inventions in rounds 3–4. Until G-a is fixed, a quarter or more of each round's information is lost.

**Overall** [IA]. C-6, read as C-5.6 with a repaired failure-model text, is a credible **semantic** foundation for single-writer, state-based structures, including the real engines sampled in round 4. It is **cost-faithful in about half** of the sampled cases. Its **evidence is capped at informal**, and its **failure model is untested** by any accommodation. It is not ready to be claimed as meeting the goal. The next step is mostly *not* a foundation change: it is the decoder charge, the text corrections, the protocol and process repairs of §7.2, and a working template-level checker. Concurrency, function arguments and reals remain declared boundaries (FS-0 B1, B2, A4), which round 4 did not test.

## 9. Requirements for a possible C-7

Status vocabulary: **forced** (F1), **provisional** (F2), **ledger** (F3), and **text** (a correction or limitation row; adds no mechanism and needs no forcing). Items that belong outside the foundation are marked **protocol**, **process** or **construction**. This list does not draft C-7.

| Id | Requirement | Forced by / evidence | Status | Alternatives considered | Risks |
|---|---|---|---|---|---|
| **R7-1** | An FS-11.2 decoder (or a charge rule for `seq(pos)`) that charges O(‖R‖) when the position column is checkably a permutation of `0..n−1` | V4-C12 (sole); V4-C3, V4-C4 (co-causes) | **provisional** (F2: (i), (iii) [IA]; (ii) needs a validator's grade of C12's template under the new charge) | (1) limitation row only (changes no verdict); (2) set output plus consumer sort (criterion 13 forbids it); (3) cheaper LET-CAT ordering (same problem, in a different place) | Hyp-E gains a row with no experimental support (L-8). `costE5_up`-style conservativity must be re-checked, since decoders enter observer cost. Not a fuel question (observers) [IA] |
| **R7-2** | Limitation row: every sequence-valued output of n items costs Ω(n log n) under FS-11.2 (if R7-1 is not adopted, or until it is) | V4-C12 line 91; audit part 1 §6 item 1 | **text** (required) | — | none |
| **R7-3** | Limitation row: two frozen extensions whose programs read each other's heads cannot be installed by separate owners (FS-6 H2/MO3), and FS-14 has no multi-owner relation (FS-9.6 [Conj]) | F-030 Q-6 (line 16); audit part 2 §6 item 1; V4-I6 §6, V4-I7 §6, V4-I3 §2.3 | **text** (required) | — | none |
| **R7-4** | A multi-owner accommodation relation, or joint registration of mutually reading frozen extensions | I6/I7 under Q-6 strict; K4 forcing case (1) | **ledger** (no governing verdict changes) | composition at client level (C7, C8); one template with principal guards (I6, I7 as graded) | Reopens FS-6 sealing (MO3) and Inv-SEAL. **Forcing test:** a v5 composition item that requires separately registered owners |
| **R7-5** | Limitation row: integer counters (not Idents) may regress under `delayed` classes; D8′ covers Idents only | V4-C7 §5; audit part 1 §6 item 3 | **text** (required) | generalise D8′ to declared monotone counters: **ledger** (0 verdicts) | none for the row |
| **R7-6** | Crash events in FS-14 (U-12), so that C-6's own classes can accommodate crash-specifying S | 11/20 cite L-117; C6, C5, C11, I5; V3-I8; all 4 real-structure tests | **ledger** by F1 (no verdict change predicted). **Recommended as validation-enabling**: without it no Stage D round can test FS-16 | keep simulating crashes at S level (status quo; FS-16 stays untested) | A2/A3 determinism (U-12's own question); the volatile class's reinstatement conditions (line 328) |
| **R7-7** | Re-examine **Fix 96**. Either keep it and add a limitation row naming witnessed read-only operations with Θ(log n) witnesses (P-A5), or revert to the literal FS-12.5 reading, or adopt F-029 K9 (output words count in `wlive_R`) | P-A5 made worse (§4). Fix 96 is an [Eng] resolution (line 409), not forced. *Text inconsistency:* the ledger says K9 was "replaced by a clarifying sentence … that reads frozen A6-w literally" (line 338), while the governing Fix 96 says "It is **not** the literal reading" (line 411) | **text** (limitation row and inconsistency, required); the reversal itself: **ledger** (P-A5 also fails G-6, so (i) fails) | as listed | Reverting reopens SQ §10 item 2's ambiguity |
| **R7-8** | An integrity clause whose detectability may use lineage-held generations (parent-held tags), so that stale-block faults can be claimed | P-B2 row 11 partial miss; L-122/R-8 | **ledger** (P-B2 is informal either way) | the status quo (`vcow`'s theorems outside FS-16) | Rollback detection needs state outside the block. FS-16.6 non-observability must hold |
| **R7-9** | Wording: "FA-2 or FA-2T" admits per-sector tearing (round 2) explicitly | `regression-C6/SUMMARY.md` line 41 | **text** | — | none |
| **R7-10** | U-35: an index confined to one charged device unit, reached only after that unit is charged, counts as part of reading the unit; and what C6-G1 (b) requires of "declared memory-resident" | V4-C2; RK row 2 branch | **protocol** (F-030 Q-5: not retroactive) | U-34 block-granular count: **ledger** ((i) fails for C2) | A protocol rule that is too loose would hand device reads to free indexes (the reason for L-136) |
| **R7-11** | G-5 for device geometry: challenges must name geometry parameters in bounds or declare them constant; graders record "presupposes constant geometry" (as L-137) | V4-C1, V4-C5 | **protocol + process** | treat geometry as a non-G-5 parameter (F-030 Q-3 rejected this) | none to the foundation |
| **R7-12** | Expected-cost bounds of randomised structures: state in PROTOCOL whether the hash-derived (V3-C2 / D-1) route is the required presentation | V4-C10; F-030 Q-4 | **protocol**; a foundation randomness source: **ledger** ((iii) fails) | widen G-1's exception (rejected by Q-4) | — |
| **R7-13** | An incremental backend proved admissible under FS-16, as a C-7 model obligation | P-A2..P-A5 (G-6); P-A1 flagged | **construction** (not a foundation addition) | — | re-proof burden on FA-1′, SC-DR (L-125) |
| **R7-14** | Template-level evaluation within budget (§7.2 item 6) and the A0–A6 checker, as **freeze preconditions** of C-7, not Stage D preconditions | §1 items 2 and 5; F-030 §4 item 1 | **process** (engineering requirement) | keep both as Stage D preconditions (C-6 R-3: not met in round 4) | memory rule: one Lean job at a time, at most two agents |
| **R7-15** | Ledger items carried unchanged, with round-4 evidence noted: K4 (I3's conditional has a TC alternative; composition untested), Δ-A1 `div`/`mod` (C9 within bound via tables; I3 strict reading only), K1, K2 (Q-8 and I8's sparse-reference remark not decisive), K5, A2, the volatile class, head-level delay (I5 ill-posed) | §3 | **ledger** | — | U-2 |
| **R7-16** | Class map per transaction, not only per program (PostgreSQL `synchronous_commit`) | V4-C6 line 118 (observation; workaround: one program per class) | **ledger** | one registered program per class | none |

[IA] **Net.** By C-6's own standard, round 4 forces **no** foundation mechanism outright. It makes **one** item provisional (R7-1, the decoder) and requires **five** text corrections (R7-2, R7-3, R7-5, R7-7's row and inconsistency, R7-9). The remaining weight falls on protocol (R7-10..R7-12), process (R7-14, §7.2) and construction (R7-13). That is itself a finding: on the round-4 sample, the binding constraints on outcomes are now mostly outside the foundation.

## 10. What this finding does not claim

- It changes no result file and no governing grade. F-030 governs. §2.3 and §8 are readings, not re-grades.
- It ran no Lean. Every [MC-rep] item is as the cited file reports it. The claims that `evalQIx6` was unused and that no A0–A6 checker exists rest on `grep` and a directory listing, not on running anything.
- The O(‖R‖) decoder argument (R7-1), the attainability doubts for C1 and C5, and the "same on C-5.6" statements are [IA], as their sources label them.
- It did not re-read the v4 challenge texts. Statements about them rest on the results and the audit.
- It does not claim that C-6 is minimal, universal, or validated as a cost model or as a failure model.
