# Quintessence: final report

- **Status:** final, 2026-12-19. **Addendum B (2026-12-20)**, at the end, records the follow-up experiment H-020 and closes this phase. Nothing above it was changed. This file replaces the placeholders of `research/FINAL-REPORT-draft.md`, which is kept unchanged as history. All inputs are as committed at `0038700`.
- **Subject:** the programme's question; the frozen candidates C-4.12, C-5.6, C-6 and C-7; the evidence of validation rounds 1–5; and the Stage E failure analysis of round 5 (§7). No separate F-033 will be written.
- **How this report was made:** by reading the cited files. No Lean was run, nothing was re-graded, and no sealed file was read. Every number cites a file and a line or section. "[arith]" marks a number computed here from cited counts.
- **Labels** (`research/methodology.md` §1): [Def] Definition · [Assum] Assumption · [Hyp] Hypothesis · [Conj] Conjecture · [MC] Machine-checked theorem (as reported by the cited file; not re-run here) · [IA] Informal argument · [Emp] Empirical observation · [Exp] Experimental result · [Eng] Engineering decision · [Disproven] Disproven claim · [Unres] Unresolved question.

**P3 (repeated as required by `validation/amendments/P3.md` P3-3 item 1).** No case of round 5 is graded "Accommodated (machine-checked)". The shortfall is named in P3-2 (items 1–9): the bounded A0–A6 checker does not check A1(i), A1(iii), A1(iv), A3(c), T1 or T2. It checks A0 only for the canonical allocator, and A2, A3 and A5 only for the template's own programs, by one principal, with one witness and one mint choice. It checks no unbounded run. It wires A6 only to a toy reference, with μ = am and χ = nc unwired. It covers a fragment of V4-C11 and enumerates argument domains. A5 is vacuous on both templates, and the encodings were written by the checker's author. Nothing in this report describes any case of any round as machine-checked at case level (P3-3 item 2). No `Checker/` run was made in round 5, so the "bounded-checked (P3)" label was never used (`research/reviews/round5-audit.md` §6).

**Isolation limits** (`validation/PROTOCOL.md` lines 76–85; they must be repeated wherever results are reported):

| Measure | Real effect | Limitation |
|---|---|---|
| Sealed files live outside the repository | Discovery agents are never pointed at them, and they cannot reach them through repository paths. | It is the same file system. An agent that disobeyed its brief could read them. This is **not** an enforced access control. |
| Selection agents report only a hash | The orchestrator, which writes later prompts, does not learn the challenges and so cannot tailor discovery prompts towards them. | The orchestrator chose the visible set and knows the kinds of structures a reasonable selector would likely pick. |
| Hash commitment in Git | The challenge sets cannot be quietly edited after the freeze without detection. | It does not prove the sealed content was never read. |
| Withholding from discovery briefs | Withheld structures are not explicit design targets. | It does **not** remove the model's prior knowledge of them. |

Additional limits for rounds 4 and 5 [Emp]:
- The sealing agents reported the 20 item **names** of each of v4 and v5 to the orchestrator (`validation/commitments.md` lines 44, 46). Drafting agents were not to be given them.
- The v5 sets were re-hashed, unread, before the C-7 freeze. After the freeze, both self-check models were re-run: "ALL PASS" (agent-log row 196).

---

## 1. The question and the answer

**The question** [Def] (`README.md` lines 7–9): *Does there exist a minimal foundational structure, or collection of structures, from which existing and future data structures can be constructed without requiring changes to the foundation itself?* "Constructed" means accommodated: operations, observations, identity, invariants, transitions, composition, failure and cost are all preserved. Serialisation alone does not count (`README.md` lines 90–95, 124–125).

**The answer, in five points.**

1. **Accommodation must be relative to restricted mechanisms.** If the host's operations are arbitrary functions, every specification is accommodated, so an unrestricted claim says nothing [MC: `blob_accommodates`, `formal/lean/Quintessence/Vacuity.lean`; F-001]. Everything below concerns one explicit, restricted foundation.
2. **The goal was not met on the evidence.** In round 5, the last round, the frozen foundation C-7 v1 accommodated 2 of 20 sealed items cost-faithfully (informal) and 5 more at unacceptable cost. It failed 13: 4 inherently and 9 on construction failures (`validation/results/round5/SUMMARY.md` lines 55–61) [Emp]. Across rounds 1–5, 0 of 90 independent items were machine-checked at template level (§3.1) [Emp].
3. **The foundation did not change in round 5, and the round's prediction held.** C-7 adds no mechanism (`foundations/frozen/C-7-v1/FREEZE.md` line 13). Every round-5 case grades the same on C-6 v1 as on C-7 (SUMMARY line 65) [Emp]. But "not changing" was bought by withdrawing the one proposed mechanism (Δ7-1) after three failed attempts to show it (C-7 §0.4) [Emp]. Its round-5 sample was not accommodated (point 2). Before round 5, the foundation changed after every independent round (C-4.12 → C-5.6 → C-6 → C-7) [Emp; F-031 line 271].
4. **The dominant foundation limit in round 5 was composition across separately registered owners.** It decided all 4 inherent failures (C11, C12, I5, I6; SUMMARY lines 44–51). The other foundation limits were cost limits:
   - ordered output costs n log n (L-141);
   - no bitwise operations;
   - space is charged in whole cells;
   - no counting decoder;
   - delete-query probes (Δ-K8);
   - undeclared memory-resident state (SUMMARY lines 77–83) [Emp].
5. **Semantics holds up better than cost, for a narrow class.** Single-writer, state-based structures with flat atomic arguments and polynomially bounded, L-definable observers were accommodated in meaning in most well-posed cases of rounds 3 and 4: 78% and 100% (F-031 lines 72–76). Round 5 fell to 35% [arith from SUMMARY line 59: (2 + 5)/20]. Nine of round 5's thirteen failures are construction gaps whose fixes were argued but not graded (G-2) [Emp; F-032 Q-10].

**Headline verdict** [IA]. C-7 v1 is a precisely specified, partly machine-checked foundation for single-writer, state-based structures. It is not a demonstrated answer to the question. On strict, independently graded evidence it is cost-faithful in a minority of cases (2/20 in round 5; 7/14 well-posed in round 4). It has no multi-owner composition. Its failure model has never been exercised inside an accommodation (L-117). No accommodation in five rounds is machine-checked at template level. The programme does **not** claim universality, proved minimality, or validation as a cost model or failure model.

---

## 2. What the foundation is

### 2.1 C-7 v1 (the last frozen candidate)

[Def] C-7 v1 is **frozen C-6 v1, amended only by text deltas Δ7-2 to Δ7-6 and the limitation row L-148** (`foundations/frozen/C-7-v1/C-7.md` §0.0).
- Freeze: commit `f7a7078`, tag `freeze/C-7-v1`, committed-blob SHA-256 `4b2d3185f5412592fdea41970371e97a36960a4f695860345d6b89773953853c` (`FREEZE.md` lines 11–12; agent-log row 196). It was made under P2 and P3 (FREEZE.md lines 16–18).
- C-6 v1 incorporates C-5.6 v1, which incorporates C-4.12 v1, each pinned by tag and hash (C-7 §0.0).
- The logic, value algebra, query cost and decoder charges are C-6's: Β₇ = Β₆ = Β₅, E₇ = E₆ = E₅, and FS-11.2 is unchanged (C-7 §0.0).

In plain terms, the object is as follows (C-4.12 FS-0, lines 658–671, with later deltas):
- **State.** Facts over atoms (`Int`, `Str`, `Bool`) and opaque identities (Idents) that have equality only. Meta-facts record heads, owners, seals, grants and constraints.
- **Logic.** A query and constraint logic (L₀, extended to L₅ by C-5.6) with transitive closure, inflationary fixpoint, aggregates and an aggregate let. A step-count cost function E goes with it.
- **Discipline.**
  - Invocations of sealed programs are the only writes to user facts, and meta-operations the only writes to meta heads (FS-5 to FS-7).
  - The core guarantees invariants: identity freshness, no resurrection, sealing, frozen non-interference, consent, and no store-wide brick (C-4.12 §0.1 item 3).
- **Mechanisms (FS-11):** templates and a decoder library.
- **Cost model (FS-12):** host charges against a reference implementation, with grades in modes μ and regimes χ.
- **Specification format and accommodation relation (FS-13, FS-14):** clauses A0–A6 relate a template K, with one owner, to a specification S.
- **Durability and visibility (FS-16):** a safety contract over admissible backends. From C-6 it adds crash kinds, a namespace model, commit classes and integrity clauses.

What C-7 adds to C-6 (C-7 §0.2). Every item is text; none is forced or provisional:

| Item | Content |
|---|---|
| L-141 | An observer's ordered output costs Ω(n log n), unconditionally |
| L-146 | Operation-return decoders are not charged |
| L-142 | No multi-owner relation |
| L-143 | D8′ covers Idents only |
| L-144 | Fix 96 kept: witnessed read-only operations with Θ(log n) witnesses fail A6-w |
| K9, RC-37 cells | Corrected text (C-6 lines 338, 1136) |
| (Gran) | Assumption: write granularity, sector ≤ g ≤ one block |
| L-148 | A `Str` argument whose characters must be inspected fails A6-w by Θ(w_H) |

**The withdrawn mechanism, Δ7-1** [Emp] (C-7 §0.4). Δ7-1 proposed a linear charge for `seq(pos)` on dense positions. It was F2 provisional, with freeze condition C7-Show. It had three attempts:
1. **C7-Show-1** graded "informal", but builder and grader were the same agent, and the grade used a different position convention.
2. The **independent re-grade (IG)** found "Not accommodated (construction failure)": T7's `Pos`/limb-column defect (`validation/results/C7-show/V4-C12-independent.md` line 19).
3. The **grade of the re-presented T7b** found "Not accommodated (construction failure)" on the strict headline. Two readings were unsupported: I-1, texts as character codes, and I-7, a narrow literal grammar. Under the strict `Str` reading, every construction fails A6-w at `insert` by Θ(w_H), which is a foundation limit, now L-148 (`V4-C12-T7b-grade.md`; agent-log row 192).

Δ7-1 was therefore withdrawn and returned to the ledger as R7-1 [Eng; agent-log row 193]. "Nothing found counts against the charge itself" (C-7 §0.4).

**Round 4's C12, re-classified** [Text; C-7 §0.5]. F-031 had classified V4-C12 as FL (sole), caused by the decoder. The C7-Show grades qualify this:
- construction gaps in the round-4 template: the Θ(n·L) `orderByRate` walk, the `Pos` enumeration, and F-1, F-2, F-4 and F-5 (witnessed product, LET-CAT lexing, invalid text);
- two independent foundation limits: L-141 and L-148.

So the decoder is not C12's sole cause. This resolves the draft's open C7-Show placeholder.

**Freeze conditions** (C-7 §3):
- forcing: met (all text);
- review: met (R17-C7 and the C-7.1 final check);
- faithfulness table: `C7/FAITH7-final.md`, 7 rows, `check_table.py --strict` exit 0. C-7 claims no Lean result of its own (FREEZE.md line 15);
- pre-registration: `validation/regression/C-7/PREDICTION.md`, committed at `d2ee098`. Its SHA placeholder was deliberately left unfilled (FREEZE.md line 14);
- evaluator benchmark: met (P3-4). Note: that the benchmark templates were "fixed before the run" is not evidenced (P3-4, line 96);
- A0–A6 checker: met under P3 only.

### 2.2 Lineage and why each revision was made

Before the first freeze [Emp; README, "Established findings"]: C-D1 and C-D2, C-3, and C-4 to C-4.11. Each failed review or formalisation. For example, C-3's soundness theorem was false (F-004), and C-4.3 could not accommodate the key-value map in frozen mode (`not_acc_kv_lit`, F-011).

| Frozen candidate | Date, tag | What it added | Why | Forcing status |
|---|---|---|---|---|
| **C-4.12 v1** | 2026-12-11, `freeze/C-4.12-v1` | The base object FS-0 to FS-16 (C-4.12 §0.1 item 1) | Design from the four visible structures (commitments line 26) and 11 review rounds | pre-dates F1–F3 |
| **C-5.6 v1** | 2026-12-18, `freeze/C-5.6-v1` | R-ARG: relation-valued arguments, flat `Set`/`Seq`/`Map`. R-ALG: `·`, `++`, `ser`, `H`, aggregate let. An input allowance in FS-12.9 (C-5.6 §0.2 items 1–5) | F-027 rank 1 (L-70 arguments, 9 failures) and rank 2 (L-12 algebra, 4 failures + 2 costs) (F-027 §3) | minimality ledger naming forcing cases (C-5.6 §0.3) |
| **C-6 v1** | 2026-12-19, `freeze/C-6-v1` | FS-16 crash kinds, namespace, commit classes, D8′, FA-1′, FA-6′/SC-INT, FA-2T (Δ-P1..P6). χ stated (Δ-K3). Fix 96 (Δ-K6). `probe_𝔅` (Δ-K8). Declared boundaries (Δ-B). Indexed evaluator (Δ-E1). No logic change (C-6 §0.2) | F-028/F-029: FS-16 could not state real engines' durability (V3-C11 fsyncgate); read I/O was not expressible | Δ-P1..P6 forced by "cannot be stated" verdicts; Δ-K8 forced at sub-item level; Δ-A1, K1, K4, K5, A2 and the volatile class ledger (C-6 §0.2–§0.3) |
| **C-7 v1** | 2026-12-19, `freeze/C-7-v1` | Text only (§2.1) | F-031: the decoder charge was provisional (R7-1); five text corrections were required (F-031 line 301). Δ7-1 was withdrawn (§2.1) | all text; R7-1, R7-4, R7-6, R7-8 ledger (C-7 §0.3) |

[IA] What C-6 achieved, in F-031's assessment (lines 166–175):
- 0 of 74 verdicts changed;
- the probe count was used once and struck by C-6's own L-136;
- FS-16's crash semantics were never exercised (L-117);
- one sub-item got worse (P-A5, Fix 96).

C-7 then added no mechanism at all. In net terms, the two final candidates changed no verdict of the 74 earlier items they were checked against (F-031 §2.2) or of the 20 round-5 items (SUMMARY line 65).

---

## 3. Evidence

### 3.1 Independent rounds (governing outcomes)

"Well-posed" = items minus ill-posed. "Semantic accommodation" = informal + unacceptable cost. "Cost-faithful" = informal.

| Round | Candidate | Items (withheld + inventions) | Ill-posed | Well-posed | Informal | Unacc. cost | Constr. failure | Inherent | Semantic acc. | Cost-faithful | Template-level machine check | Source |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | C-4.12 | 15 (9 + 6) | 0 | 15 | 7 | 3 | 1 | 4 | 10 (67%) [arith] | 7 (47%) [arith] | 0 | round1/SUMMARY line 28 |
| 2 | C-4.12 | 15 (9 + 6) | 0 | 15 | 7 | 0 | 0 | 8 | 7 (47%) [arith] | 7 (47%) [arith] | 0 | round2/SUMMARY lines 37–42 |
| 3 | C-5.6 | 20 (12 + 8) | 2 | 18 | 7 | 7 | 0 | 4 | 14 (78%) | 7 (39%) | 0 | F-028 lines 24–33; F-031 lines 72–76 |
| 4 | C-6 | 20 (12 + 8) | 6 | 14 | 7 | 7 | 0 | 0 | 14 (100%) | 7 (50%) | 0 | F-030 §3; F-031 lines 72–76 |
| **5** | **C-7** | 20 (12 + 8) | **0** | **20** | **2** | **5** | **9** | **4** | **7 (35%)** [arith] | **2 (10%)** [arith] | **0 (P3)** | round5/SUMMARY lines 55–61; F-032 lines 24–37 |
| 1–5 | four candidates | 90 [arith] | 8 | 82 [arith] | 30 [arith] | 22 [arith] | 10 [arith] | 20 [arith] | 52 (63%) [arith] | 30 (37%) [arith] | 0 | F-031 lines 61–68 plus round 5 |

Round-5 lists (F-032 lines 32–37):
- Informal: I7, I8.
- Unacceptable cost: C2, C3, C7, C8, I4.
- Inherent: C11, C12, I5, I6.
- Construction failure: C1, C4, C5, C6, C9, C10, I1, I2, I3.

Split by set: withheld 0/0/4/2/6/0; inventions 0/2/1/2/3/0 (SUMMARY lines 60–61).

**Round-5 sensitivities** (audit §0, lines 46–52):
- Q-2 read literally: I7 becomes unacceptable cost, giving 0/1/6/4/9/0.
- Q-9 "client level accommodates": C11 becomes informal, giving 0/3/5/3/9/0.
- Q-1 "fails (c)": C1, C5 and C8 become ill-posed, giving 0/2/4/4/7/3.

F-032 adopted the audit's recommended answer to every question (F-032 line 5) [Eng].

**Grades moved by the grading process** [Emp]:
- Round 3: 2 of 20 moved by Stage E decisions (F-028 line 33).
- Round 4: 11 of 20 moved by the audit, 9 toward severity (F-031 line 43).
- Round 5: the graders changed 11 of the 20 builder claims, all toward severity (SUMMARY line 21). Builders had claimed 7 informal, 11 unacceptable cost and 2 inherent [arith from agent-log row 197]; 2 informal claims survived.
- Round 5, after grading: the consistency pass found 14 inconsistencies and returned one case (C5) to its grader (SUMMARY line 22; CONSISTENCY §11). The audit changed 2 headers (C5, and C7's qualifier) and 1 sensitivity (C12), and found no grade too harsh (audit line 40).
- 7 of round 5's 9 construction failures rest on executable counterexamples (SUMMARY line 72). Every counterexample reproduced on the auditor's re-run (audit §5).

**Pre-registration.** The round-5 headline prediction, "every round-5 case grades the same on C-6 v1 and on C-7-final" (PREDICTION.md line 18), **held** [Emp]. All 20 results answer "same on C-6 v1: yes", and the audit confirmed it (SUMMARY line 65). No case was decided by a C-7 text delta or limitation row (same line).

**Existing versus future structures** [Emp]:
- round 3: withheld 6/12 informal; inventions 1/6 well-posed informal (F-028 §6.1);
- round 4: withheld 3/12, inventions 4/8 (F-030 §3);
- round 5: withheld 0/12, inventions 2/8 (SUMMARY lines 60–61).

The v5 withheld set targeted "real engine/storage mechanisms, algorithmic cost, composition, failure/durability" (commitments line 21). Not one of its 12 items was accommodated cost-faithfully.

**Caveats on comparing rounds** [IA] (F-031 lines 78–83):
- the C-4.12 counts used the lenient D-2 rule;
- the sets differ in authors and emphasis;
- round 5 used a stricter process (builders ≠ graders, checklist, consistency pass);
- round 5's sample contained four composition items requiring separately registered owners (C11 line 836, C12 line 922, I5 line 477, I6 line 584; audit §2).

So the fall in round 5 partly reflects process and sample. The comparison is indicative, not controlled.

### 3.2 Regression (disclosed cases; not independent)

| Candidate | Items | Informal | Unacc. cost | Constr. failure | Inherent | Ill-posed | Change vs previous | Source |
|---|---|---|---|---|---|---|---|---|
| C-5.6 (after F-028 §4) | 30 | 18 | 7 | 2 | 3 | 0 | 6 of C-4.12's 16 failures became informal; none worse | F-028 lines 24–34, §6.3 |
| C-6 | 54 | 26 | 17 | 2 | 7 | 2 | 0 of 54 changed; the pre-registered 0 held | F-031 lines 47–57; regression-C6/SUMMARY lines 13–22 |
| C-7 | 74 (pre-registered) | — | — | — | — | — | Prediction: all 74 keep their baselines (PREDICTION.md line 41). **No regression run on C-7 exists**: `validation/results/` has no `regression-C7` directory [Emp]. By C-7's basis (no mechanism added; PREDICTION.md line 12), an unchanged result is expected [IA], but it is untested | — |

### 3.3 Real-structure tests (public structures; regression-like)

| Test | Candidate graded | Actual | On C-6 | Source |
|---|---|---|---|---|
| SQLite (b-tree, journal, WAL) | C-5.6 | informal (primary prediction, unacceptable cost, missed) | unchanged | real-structures/README line 13 |
| TPC-C (serial) | C-5.6 | unacceptable cost; core informal (as predicted) | unchanged | line 14 |
| Redis sorted sets, RDB/AOF | C-5.6 | unacceptable cost on the committed SPEC | unchanged | line 15 |
| RocksDB | C-5.6 | unacceptable cost; semantic fit informal (as predicted) | unchanged | line 16 |

All 4 SPECs contained errors, and one decided the Redis grade (F-031 line 185) [Emp]. Every device was modelled at S level (F-031 line 193). Round 5 added independent real-engine items: ext4 JBD2, md RAID-1, ClickHouse MergeTree, ZooKeeper and a page-mapped FTL (C1–C4, C6). Three were construction failures (C1, C4, C6) and two were at unacceptable cost (C2, C3) (SUMMARY lines 34–39).

### 3.4 Evidence-quality caveats

1. **Isolation** is instruction, not access control (table at top) [Def].
2. **One model family.** "Independent" agents share training data and probably biases (methodology §4) [Emp].
3. **Builder optimism.** Graders overturned 11 of 20 round-5 builder claims (SUMMARY line 21). In round 4, before separation, 9 of 14 informal grades failed audit (F-031 line 220) [Emp]. Separation works as a filter. It also means that every positive round-1 to round-4 grade, made without separation, was probably lenient [IA].
4. **No template-level machine check** in any round: 0/90 [Emp; §3.1].
5. **Cost claims are χ = coop.** nc is machine-checked only for K_map (FAITH6 F-73.p). μ = am is not encoded (FAITH6 F-54) [Emp].
6. **Hyp-E untested.** No evaluator implements the cost function (C-4.12 L-8) [Hyp].
7. **Challenge quality improved.** 0 of 20 were ill-posed in round 5, against 6 of 20 in round 4. Four challenge defects were repaired under G-9 (SUMMARY line 69; F-032 Q-1). Attributing this to P2's bounded sealing self-checks is [IA] (SUMMARY line 69).
8. **Process slips in round 5** [Emp]:
   - commit `93d7e56` swept in a grader's in-progress V5-C11.md and V5-C12 script (agent-log row 198);
   - commit `7c00e9b` swept in a draft V5-C1.md, with the final at `6c22761` (row 199);
   - in both cases the final versions were committed later;
   - graders labelled the same kind of run `[Emp]` or `[Exp]` inconsistently (audit §6).

   None changed a grade, as far as the audit records.
9. **Unverified checker figures.** Checker peak memory differs between CHECKER §3 (7023–7559 and 3791–4318 MB, two runs each) and P3-2 (7581 and 4317 MB, the orchestrator's re-check). The sources have not been reconciled; these are different runs.

---

## 4. What is machine-checked, and what is not

All items are [MC] **as the cited file reports them**; none was re-run here. A Lean proof shows a property of the formal model, never of an implementation (methodology §1).

### 4.1 Theorem families

| Family | Main names | What it establishes | Source |
|---|---|---|---|
| Vacuity | `blob_accommodates` | Over a host with arbitrary operations, every specification is accommodated | F-001 |
| Baseline relation | `observe_after_run`, `comp` | `Accommodation₀` preserves observations and composes | F-001 |
| Candidate-neutral persistence | `sys_safe`, `sys_ack_durable`, `cow_correct`; negative `atomic_not_durable`, `corrupt_no_atomicity`, `cow_torn_not_atomic` | CoW and redo log meet the contract under honest flush and no torn writes. Atomicity does not give durability | F-010 lines 34–67 |
| C-4.12 core, faithful L0E machine | `C413.inv_stateE`, `C413.EquivE.invoke_renE`, `C413.DepE.outcome_dependenceE`, `C412.Cex.uncorrected_cost_vetoes` | Invariants, equivariance, outcome dependence. 204 of 270 part-A table rows signable | C-4.12 §0.1 item 3; lines 55, 263 |
| Visible structures | `acc_*EE`, `C413.HistE.accHRE_iff_accRCW` | Map, table, graph and tree accommodated in strict frozen mode, for state-based allocators (tree conditional on `STR_prio`, L-100) | C-4.12 §0.1 item 4 |
| Persistence on L0E | `C413.PersistE.tsysE`, `C413.RespE` | MC-T26 (a)–(h′); released-response guarantees | C-4.12 §0.1 item 3 |
| Cost teeth | `kmap_grade_coop`; slow-failure family | K_map meets its grade (coop); slow failure violates it | C-4.12 §0.1 item 5 |
| C-5 model | `Emb.invoke_up`, `costE5_up` | Conservativity over C-4.12. 400 names audited | C-5.6 §0.2; FREEZE.md |
| C-6 model | `C6.invoke_up_C56`, `C6.Ix.evalQIx6_eq_evalQ6`, `kmap_grade_nc6L`, `slowfail_grade_false_nc6L`, `C6.P.trace_inv6`, `durable_survives6`, `release_delayed6`, `redoGroup6_correct`, `persist_safe6` | Conservativity; indexed evaluator equality; nc for K_map; FS-16 D1, κ-durability, delayed D2′ (timed model only; link PARTIAL, F-88), SC-1m | FAITH6 (36 rows: 29 MATCH, 1 PARTIAL, 6 NOT-MODELLED) |
| Withdrawn Δ7-1 (unclaimed) | `C71.decCharge7_le`, `C71.gradeCoop7_of_gradeCoop6` and others in `C7/Charge71.lean` | Evidence about R7-1 only. C-7 claims none of it (FREEZE.md line 15; C-7 §0.3) | FAITH71 |
| Evaluator benchmark | `evalQE6_eq_evalQ6`; `readQ_S20*`; `durQ_*`; `a4_*_ref` | The equality-guarded evaluator equals the reference. I6 `readQ` at 21–22 facts (1216 MB); C11 `durQ` at 21 facts (445 MB); bounded A4 (1522 MB) | BENCH §0–§1 |
| A0–A6 checker (bounded) | `checker_sound`, `table_sound`, `invariant_sound`, `closed_sound`, `a0_I6`, `a0_C11`, `a6check_sound`, `i6_K1_d2`, `i6_K2_d1`, `c11_N2_d2`, `bad1_not_clauses`, `bad2_not_clauses` | If the checker accepts at bound d, the restricted clauses hold on runs of ≤ d checked invocations. Small instances; two broken templates rejected | CHECKER §0–§3; P3-2 |
| Challenge-level counterexamples | round 4: `cex_g2`, `cex_gid_reuse`, `exact_meaning_false`, `masking` and others | False required guarantees, found with small bounded models | F-031 line 204 |

Round 5 used no Lean. Its counterexamples are Python runs [Exp] (audit §5), not machine-checked theorems.

### 4.2 What is not machine-checked [Emp]

- **Any independent accommodation at template level**: 0/90.
- **A0–A6 in full.** No general decision procedure exists [IA; BENCH §3]. The gaps are P3-2 items 1–9.
- **χ = nc** beyond K_map; **μ = am** at all.
- **FS-16 inside FS-14** (L-117). Also FA-6′/SC-INT (F-81) and FA-2T (F-82) are NOT-MODELLED; FA-NS is proved on a namespace-only model (F-77); D8′ is not linked to `Alloc` (F-79).
- **Fix 96** (F-84); MC-T10c on L0E (L-94); MC-T16 (C-4.12 §0.1).
- **Any implementation property, wall-clock time or hardware behaviour** (C-4.12 §0.1, "would not claim" item 6).

---

## 5. Declared boundaries and limitations

### 5.1 Declared boundaries [Def; Eng] (C-6 FS-0 Δ-B, lines 375–385; carried by C-7)

| Id | Not provided | Where it decided outcomes |
|---|---|---|
| B1 | Concurrent commit streams, concurrent histories, progress | V3-C8, V3-C10 (round3/SUMMARY lines 22, 24). None in rounds 4–5 |
| B2 | Function-valued arguments | V3-C1 (round3/SUMMARY line 15) |
| B3 | Template-level device I/O of a backend | Read I/O met nowhere (F-031 line 161) |
| B4 | Clock | Time is environment data (V3-C12) |
| B5 | Failures carrying data | V3-I6 (F-028 line 64) |
| A3 | Substring, `Str → Int`, `Int → Str` | Now also L-148 (C-7 §7) |
| A4 | Reals, transcendental functions, lcm, super-polynomial output | V3-C6, V3-I2 (round3/SUMMARY lines 20, 28) |
| K7, P7 | Observer state across calls; erasure | V3-I1 PO6 |

No round-5 governing cause is a declared boundary (SUMMARY lines 34–53) [Emp].

### 5.2 Limitation rows that matter most

| Row | Content | Why it matters |
|---|---|---|
| **L-142** + FS-14 A0(iii), FS-6 MO3/H2 | No multi-owner relation | Decided all 4 round-5 inherent failures (SUMMARY lines 44–51). **Text defect confirmed**: the words "or at client level" name a route FS-14 does not define, and the row omits the write shape (V5-I5) (audit §4 item 2; F-032 Q-9) |
| **L-117** | No crash events in FS-14 | FS-16's crash kinds and classes are untested by any accommodation in all five rounds. R7-6 was not adopted (C-7 §0.3). Three round-5 results cite it (V5-C1, C11, I2) [Emp: grep] |
| L-136 / G-15 | Indexes free; a "met" probe grade needs declared memory-resident state | Co-decided V5-C2 and V5-C7 (SUMMARY lines 35, 40) and V4-C2 |
| L-141 | Ordered observer output Ω(n log n) | Decided V5-I4 (SUMMARY line 49), a secondary miss in V5-I1, and V4-C3, C4, C12 |
| L-148 | `Str` characters vs A6-w | Decided C7-Show T7b (§2.1). Cited but non-biting in V5-C4 (constant length) [Emp: V5-C4 line 55] |
| L-144 | Witnessed Θ(log n) read-only operations fail A6-w | P-A5 sub-item |
| L-143 | Integer counters under delayed classes | V4-C7 observation |
| L-12 (amended) | No division, remainder, bitwise operations or conversions | V5-C5 sensitivity, V5-C7's `Hx` (V5-C5 line 99; V5-C7 line 80) |
| L-105 | Observers have no witness | Part of L-148 |
| L-114 + C-6 line 521 | Position-head guidance | **Text defect confirmed**: the guidance omits "in formulas that reference it", and V5-C5's builder relied on it (audit §4 item 1) |
| L-1 / L-18 | Serial accommodation | B1 |
| L-8 | Hyp-E untested | Every cost grade rests on unmeasured charges |
| L-122, L-124, L-130 | Rollback corruption excluded; errseq assumption; one process | Implementation assumptions (§8.2) |

**Six missing limitation rows** confirmed by the audit (§4 item 3). These are consequences of frozen clauses, and no grade rests on them:
1. Δ-K8 delete queries make a blind overwrite cost modelled reads (V5-C1, C2, C6, I2);
2. there is no word-parallel operation, so bounds in reference words are missed by Θ(w) (V5-C5);
3. whole-cell space cannot meet succinct space bounds (V5-C8);
4. a multiset output pays ≥ 1 probe per distinct key (V5-C3);
5. L-134's wording omits L-26's charge for block-wide tuples (V5-C3);
6. an atomic S-level crash-and-recover pays Θ(volatile state) (V5-I2).

---

## 6. Minimality and "without itself changing"

**Minimality** [IA]:
- No proof of minimality exists in any sense listed in the README (README lines 97–99).
- What exists is a discipline. Every addition has carried a forcing status since C-5.6's minimality ledger, and since P2 the status is F1/F2/F3, a freeze condition (PROTOCOL lines 274–306).
- The discipline had effect. Many proposals went to the ledger: K1, K4, K5, A2, Δ-A1 and the volatile class (C-6 §0.3); R7-4, R7-6 and R7-8 (C-7 §0.3). The one provisional mechanism after C-6, Δ7-1, was withdrawn when it could not be shown (C-7 §0.4).
- C-6 and C-7 add no logic construct.
- U-2 ("are `ser`, CAT and `H` justified beyond the regression set?") stays open [Unres].

**Without itself changing** [Emp]. The share of verdicts that needed a foundation change to improve:

| Round | Candidate | With a foundation cause (alone or with others) | With foundation causes only | Source |
|---|---|---|---|---|
| 1+2 | C-4.12 | 16 / 30 | not separated | F-027 §1–§2 |
| 3 | C-5.6 | 11 / 20 | 4 | F-028 §3, line 69 |
| 4 | C-6 | 3 / 20 | 1 (C12; later qualified, §2.1) | F-031 line 271 |
| 5 | C-7 | **9 / 20** as headline cause (C2, C3, C7, C8, I4, C11, C12, I5, I6) | **6** (C8, I4, C11, C12, I5, I6) [IA, from the cause column] | SUMMARY lines 35–51; CONSISTENCY §10.1 |

Several round-5 construction failures also carry secondary foundation causes: C1 (Δ-K8), C5 (bitwise, as a sensitivity), C6 and I2 (CONSISTENCY §10.1).

[IA] The downward trend through round 4 reversed in round 5. The foundation was held fixed for round 5 (no mechanism added, prediction held), and on that fixed foundation 9 of 20 verdicts rest on foundation limits. "Without itself changing" is therefore **not demonstrated**. The foundation stayed unchanged only in the trivial sense that nothing was added. It did not accommodate the sample.

---

## 7. Stage E failure analysis of round 5 (replaces a separate F-033)

Cause classes (F-028 §3; CONSISTENCY §10; F-032 Q-11):
- **FL**, foundation limit;
- **CG**, construction gap;
- **PR**, protocol rule (for example G-11/G-6);
- **CH**, challenge's own state;
- **CD**, challenge defect.

### 7.1 Round-5 classification [Emp; SUMMARY lines 32–53; CONSISTENCY §10.1; audit §2]

| Group | Cases | Specific causes |
|---|---|---|
| CG (headline), 9 | C1, C4, C5, C6, C9, C10, I1, I2, I3 | **R-DOM** (computed values not in the local domain): C5, I1. **Witness cap**: C9 (`new(n)` refused from n = 17 at c = 64), C10. **Witness relations named in constraints**: I2 (and C6). **Guard admits a forged/revoked witness**: C1. **Incomplete program** (`multi` without session): C4. **Semantics slip** (clock): I3. **Victim rule and S_pre reads**: C6. All fixes argued, not graded (G-2; F-032 Q-10) |
| FL, composition, 4 | C11, C12, I5, I6 | FS-14 A0(iii) single owner; L-142; R7-4 not adopted. I5 also needs one program to write two owners' frozen heads (MO3, H2). C11 also lacks read confidentiality (C-4.12 L-2) |
| FL (+PR) cost, 5 | C2, C3, C7, C8, I4 | C2: Δ-K8 delete probes and L-136, with G-11. C3: no counting decoder, with G-11 and G-15; merge read missed (CG sub-row, IC-1). C7: undeclared directory and index (L-136, G-15), G-11 → G-6; a `W`-dependent delete row (CG). C8: whole-cell space against a succinct bound. I4: L-141 |
| Informal, 2 | I7, I8 | — (I7 conditional on Q-2) |
| CD | 0 ill-posed; 4 defects repaired (C1, C5, C8 under Q-1; I3 under G-9 R-A) | F-032 Q-1; audit §2 I3 |

[IA] **Readings:**
- Construction gaps dominate round 5's failures. Two recurring traps (R-DOM and witness caps) account for 4 of the 9. The C-6 position-head guidance that misled V5-C5's builder is a confirmed text defect (audit §4 item 1).
- Every FL failure is either composition (4) or a cost limit (5). No semantic FL failure arose outside composition.
- G-11/G-6 (only whole-state backends are proved) is a co-cause in C1, C2, C3 and C7, and in C12's sensitivity (CONSISTENCY §10.1; F-032 Q-4). The missing incremental backend (R7-13) keeps biting.

### 7.2 Dominant causes across rounds 1–5

| Cause family | R1+2 (C-4.12) | R3 (C-5.6) | R4 (C-6) | R5 (C-7) | Status |
|---|---|---|---|---|---|
| Structured arguments (L-70) | 9 failures (F-027 §3) | 0 in original form (F-028 §6.2) | 0 | 0 | retired by C-5.6 |
| Value algebra (L-12: multiplication, hash, strings → division, bitwise, conversions) | 4 + 2 costs | V3-C6, V3-I7 contribute | 0 decided | sensitivity/sub-row only (C5, C7, C3); L-148 for C7-Show | narrowed; still present |
| Concurrency, function arguments, reals (B1, B2, A4) | — | 4 decided | 0 | 0 | declared boundaries |
| Unbuilt or defective constructions (CG) | n/a (D-2 not yet a rule) | 6 co-causes | 3 co-causes | **9 headline** | outside the foundation (construction, process) |
| Multi-owner composition (L-142, R7-4) | PB2-5 related | untested | 0 decided, 3 sensitive | **4 decided** | ledger; now forced-test case present (§7.3) |
| Ordered output n log n (L-141) | 0 | 0 | 3 (C12 qualified) | 1 (I4) + I1 secondary | R7-1 ledger |
| Memory-resident coverage (L-136, G-15) | — | — | 1 (C2) | 2 (C2, C7) | protocol + foundation |
| Whole-state backends (G-6 / G-11) | as gaps | — | 0 (Q-7 moot) | co-cause in 4 + C12 sensitivity | construction (R7-13) |
| G-5 geometry | — | — | 2 (C1, C5) | secondary (I2) | protocol |
| Space and word-level costs (whole cells, bitwise, counting) | — | — | — | 3 (C8; C5 sensitivity; C3) | new in R5 |
| Challenge quality (ill-posed) | 0/30 | 2/20 | 6/20 | **0/20** | improved after P2 |
| L-117 (no crash events in FS-14) | — | 0 decided | 0 decided (11/20 cite) | 0 decided (3/20 cite) | the largest untested mechanism |

Sources: F-027 §3; F-028 §3, §6; F-031 §6.1 lines 183–198; round-5 rows from §7.1.

[IA] The binding constraint moved with each revision:
- In rounds 1–2, missing expressiveness (arguments, algebra).
- In round 3, access paths and declared boundaries.
- In round 4, challenge quality and the decoder.
- In round 5, construction correctness and multi-owner composition.

Foundation revisions removed each earlier dominant cause (L-70, much of L-12), and each round's new sample found a different one. That is the pattern a non-universal foundation would show. It does not support the claim that the foundation is complete for "future" structures.

### 7.3 Requirements for a possible C-8

The plan says there is no C-8 [Eng]. This list states what a C-8 would need, under the forcing standard of PROTOCOL lines 274–306:
- **F1 forced**: single cause, shown at the level of the verdict, no weaker alternative;
- **F2 provisional**: (i) and (iii) hold, but not yet shown;
- **F3**: ledger;
- **text**: corrections and limitation rows, which need no forcing.

| Id | Requirement | Evidence | Status under F1–F3 | Notes |
|---|---|---|---|---|
| **R8-1 (= R7-4)** | Multi-owner accommodation relation, or joint registration of mutually reading or co-writing frozen extensions | V5-C12 (FL sole, V5-C12 line 69); V5-I6 (line 82); V5-I5 (needs one program sealed into two owners' heads, line 66); V5-C11 (also L-2, so not single-cause) | **F2 candidate** [IA]. (i) holds for C12 and I6. (iii): the weaker "client level" route is rejected (F-032 Q-9), and no other is known. (ii) not shown: needs a construction under the new relation, graded independently. F-031's forcing test ("a v5 composition item that requires separately registered owners") **has now occurred** (V5-C12 line 69) | Reopens FS-6 sealing (MO3) and Inv-SEAL (F-031 R7-4 risks). The largest single gap of round 5 |
| R8-2 | Bitwise operations or word-parallel primitives in Β | V5-C5 sensitivity (Θ(w) miss; V5-C5 lines 93–99); V5-C7 `Hx` for general h (line 80) | **F3** (ledger): no headline verdict rests on it alone (C5's headline is CG) | Limitation row required first (audit §4 item 3.2): text |
| R8-3 | Succinct or bit-level space accounting | V5-C8 (whole-cell space, FL) | **F3** [IA]: (i) is not established, because C8's headline also records a rebuild miss (audit §2 C8, IC-12) whose cause is not shown to be foundational | Limitation row required (audit §4 item 3.3): text |
| R8-4 | A counting decoder (multiset output charged by output, not per distinct key) | V5-C3 | **F3**: (i) fails. C3 also misses through G-11/G-15 and a CG merge row (audit §2 C3) | Limitation row required (audit §4 item 3.4); C-6 L-115 covers part of it (V5-C3 line 105) |
| R8-5 (= R7-1) | Dense-position `seq` charge, possibly widened (contiguous ranges, radix `sort`) | V4-C12 (now several causes, C-7 §0.5); V5-I4 (L-141 sole, but `−id` is not dense, so R7-1 would not apply to the presented template; V5-I4 line 82); V5-I1 uses `sort` (V5-I1 line 86) | **F3** (ledger). Withdrawn after three attempts; no case has it as sole cause on a presented template | Return condition in C-7 §0.3: a sole-miss case on an independently graded template |
| R8-6 (L-148) | A way to read `Str` characters within A6-w (substring or `Str → Seq(Int)` primitive, or a witness rule not charged per piece) | C7-Show T7b (V4-C12 strict reading); V5-C4 notes it does not bite at constant length | **F3**: no round-5 verdict rests on it | Reverses C-5.6's "recommended not to meet" for substring (C-5.6 §0.2 item 7) |
| R8-7 (= R7-6) | Crash events in FS-14 (U-12), so that FS-16 can enter accommodation | L-117 in all rounds; 0 decided | **F3** by F1, but **validation-enabling**: without it no round can test FS-16 (F-031 line 212) | Pre-registration must state "route: none" until it is adopted |
| R8-8 | Incremental backend proved under FS-16 | G-6/G-11 co-cause in V5-C1, C2, C3, C7, C12 sensitivity; P-A2..P-A5 | **construction** (not a foundation addition) | F-031 R7-13 |
| R8-9 | Text corrections: L-142's "client level" and write shape; C-6 line 521 / L-114 "in formulas that reference it"; six missing limitation rows | audit §4 items 1–3 | **text** (required) | No grade changes (audit §4) |
| R8-10 | Protocol: witness caps (Q-3), vanishing O-terms (Q-2), G-11 and durable log writes (Q-4) written into PROTOCOL as G-rules | F-032 Q-2, Q-3, Q-4 | **protocol** | PROTOCOL step 5 requires general rules to be written in before the next freeze |
| R8-11 | Process: an R-DOM and witness-cap check in the builder checklist | 4 of 9 CG failures (§7.1) | **process** | The consistency pass found R-DOM checked by one grader only (CONSISTENCY IC-6) |
| R8-12 | Expected-cost bounds, randomness source | V4-C10; G-10 | protocol / ledger | unchanged from F-031 |

[IA] **Net.** By the programme's own standard, round 5 forces no foundation mechanism outright. One item, multi-owner composition, is a credible F2 candidate. Its forcing case has now appeared, but it still needs a construction under a new relation, graded independently. The rest is ledger, text, protocol, process and construction. This repeats round 4's finding that the binding constraints are mostly outside the foundation (F-031 line 301), except for composition, which is a foundation gap.

### 7.4 Readiness verdict on the directive's goal

The goal: "a minimal foundation that can accommodate existing and future data structures without itself changing" (F-031 §8).

| Aspect | Verdict | Evidence |
|---|---|---|
| Semantics | **Partial**: holds for single-writer, state-based structures with flat atomic arguments (H-F1″) where constructions are correct; fails for multi-owner composition and the declared boundaries | §3.1; F-028 §6.4; round-5 inherent failures |
| Cost | **Weak**: 2/20 cost-faithful in round 5; 7/14 well-posed in round 4. Several cost limits are structural (n log n output, whole cells, no bitwise, per-key probes) | §3.1, §7.1 |
| Failure semantics | **Untested** inside accommodation in all five rounds (L-117) | §5.2 |
| Composition | **Not provided** across owners (L-142); 4/20 inherent in round 5 | §7.1 |
| Without changing | **Not demonstrated**: changed after rounds 1–4; held fixed for round 5 at the price of a withdrawal, then failed 13/20, 9 with foundation headline causes | §6 |
| Minimality | **Unproved**; a forcing discipline exists | §6 |
| Evidence quality | **Capped at informal**: 0/90 template-level machine checks; builder claims overturned 11/20 | §3.4 |

**Overall** [IA]. The goal is **not met**, and the evidence does not suggest it is close. What the programme has produced:
- a carefully specified and partly machine-checked foundation for single-writer, state-based structures;
- a precise map of where it fails: composition, cost at the word and space level, ordered output, and an untested failure model;
- a validation method whose strictness grew over the rounds, and whose stricter rounds produced worse grades.

A positive answer would need, at least: a multi-owner relation (R8-1); crash events in the accommodation relation (R8-7); an incremental backend (R8-8); template-level machine checking strong enough to lift the P3 ban; and a further independent round on a frozen candidate that then passes without revision. None of these exists now.

---

## 8. Methodology lessons

1. **Independent grading changes outcomes** [Emp]. The round-4 audit moved 11/20 grades (F-031 line 43). In round 5, graders who were not builders overturned 11/20 builder claims (SUMMARY line 21). The audit then found no grade too harsh (audit line 40).
2. **Builder = grader hides defects** [Emp]. C7-Show-1, where builder and grader were the same agent, graded "informal". Two independent grades found construction failures (§2.1). The T7b builder found five more faults inherited from round 4 (agent-log row 191).
3. **Executable models find false claims** [Emp]. Round 4's 8 false-guarantee findings came from small bounded models (F-031 line 204). Round 5's sealing self-checks were bounded Python models, and the round had 0 ill-posed items (SUMMARY line 69); the causal link is [IA]. Seven of 9 round-5 construction failures were exposed by executable counterexamples (SUMMARY line 72).
4. **Consistency passes catch rule drift** [Emp]. 14 inconsistencies were found. One changed a grade: C5, where R-DOM had been checked by only one grader (CONSISTENCY §11, IC-6).
5. **Pre-register the independent round** [Emp]. C-7's prediction held, and it would have shown a miss had a text delta decided a case (PREDICTION.md lines 31–33). C-6's lack of one hid that its changes could not be tested (F-031 line 231).
6. **Provisional additions must really be shown** [Eng]. The F2 rule withdrew Δ7-1 after three attempts rather than freezing an unshown mechanism (C-7 §0.4).
7. **Mechanical gates check existence, not meaning** [Emp]. The 44 non-existent lemma citations led to `check_table.py --strict` (PROTOCOL lines 106–111). It checks names only.
8. **Formalisation finds vacuity** [Emp]. The hash mechanism was found vacuous three times (C-5.6 §0.2 item 0), and a fuel theorem was vacuous as stated (README, F-008).
9. **Resource limits shape evidence** [Emp]. Kernel memory bounded the checker: a two-step A6 run was killed at 8015 MB (P3-2). Python counterexamples were used in round 5 instead of Lean.
10. **Commit hygiene matters** [Emp]. Twice, an orchestrator commit swept in other agents' in-progress files (agent-log rows 198, 199). Lock-file and staging discipline needs to be enforced, not instructed.

---

## 9. Open questions, and what an implementation and real-database testing should take from this

### 9.1 Open questions [Unres]

- R8-1 / R7-4: can a multi-owner relation be added without breaking sealing (MO3, Inv-SEAL)?
- U-12 / R8-7: crash events in FS-14.
- H-F1″ (F-028 §6.4) [Hyp]. Round 5's two informal cases (I7, I8) are consistent with it. Its construction failures are not evidence against it, because they are construction gaps (G-2). It remains a Stage F target, not proved.
- U-2: minimality of R-ALG.
- U-35: index within one charged unit.
- χ = nc and μ = am beyond K_map.
- Whether the construction gaps of round 5 are fixable as argued: no fix was graded (F-032 Q-10).

### 9.2 For the Rust "Quint" implementation [IA unless marked]

Quint would be "a small core verified in Lean 4, with higher-level structural services that can be restarted independently" (README lines 268–277).
1. **Nothing here proves an implementation correct** (methodology §1). An implementation needs its own refinement argument.
2. **Measure cost before trusting it.** Hyp-E and every decoder charge are unmeasured (L-8). The only experiment used hand-written plans (README, F-005) [Exp].
3. **The Lean evaluators are checking devices.** `evalQE6` took 41 s for 2000 facts in the interpreter (BENCH lines 47–57) [Exp]. The cost model assumes free hash indexes on every column subset (L-136).
4. **Storage:**
   - build an incremental backend (R8-8);
   - state the failure assumptions: FA-1′ errseq (L-124), one process (L-130), (Gran), no rollback corruption (L-122);
   - note that block-granular proofs do not cover sector-granular deployments (C-7 Δ7-6).
5. **Concurrency and multi-owner composition are outside the core** (B1, L-142). Quint's restartable, isolated services would need exactly the multi-owner relation that round 5 found missing.
6. **Avoid the round-5 traps.** Computed values outside the local domain (R-DOM), witness caps, and witness relations inside constraints account for most round-5 construction failures (§7.1).
7. **Word-level operations.** Bitmaps, succinct structures and string lexing are costly or impossible within A6-w on the current algebra (R8-2, R8-3, R8-6).

### 9.3 For real-database testing

- Five real engine mechanisms were graded independently in round 5 (§3.3), and four public engines in regression. None of the round-5 five was accommodated cost-faithfully [Emp].
- Specification quality improved with bounded self-checks (0 ill-posed in round 5). Real-structure SPECs should use them.
- Testing should target what remains untested: crash behaviour through FS-16 (blocked by L-117), multi-owner composition (no relation), and word-level cost.
- Public structures remain regression-like (real-structures/README line 5).

---

## 10. Claim ledger

| # | Claim | Label | Source |
|---|---|---|---|
| 1 | Behavioural accommodation over an unrestricted host is vacuous | Machine-checked theorem | F-001 `blob_accommodates` |
| 2 | Universality claims must be relative to restricted mechanisms | Informal argument | F-001 corollary |
| 3 | C-7 v1 = frozen C-6 v1 + text deltas + L-148; no mechanism | Definition | C-7 §0.0, §0.2; FREEZE.md line 13 |
| 4 | Δ7-1 not shown in three attempts; withdrawn | Experimental result (independent grades) + Engineering decision | C-7 §0.4; agent-log rows 192–193 |
| 5 | V4-C12's cause is several CGs plus L-141 and L-148, not the decoder alone | Informal argument (from independent grades) | C-7 §0.5 |
| 6 | (Gran): sector ≤ g ≤ one block | Assumption | C-7 Δ7-6 |
| 7 | Four visible structures accommodated on the faithful C-4.12 machine | Machine-checked theorem | C-4.12 §0.1 item 4 |
| 8 | No acknowledged commit lost, for any backend meeting the contract (model) | Machine-checked theorem | C-4.12 §0.1 item 3 |
| 9 | `evalQE6 = evalQ6` | Machine-checked theorem | BENCH §0 |
| 10 | Bounded checker soundness | Machine-checked theorem | CHECKER §2 |
| 11 | No decision procedure for A0–A6 in general | Informal argument | BENCH §3 |
| 12 | Round-5 governing totals 0/2/5/4/9/0 | Experimental result | SUMMARY line 59; F-032 line 26 |
| 13 | No round-5 case may be graded machine-checked | Engineering decision | P3-3 |
| 14 | 0 of 90 independent items machine-checked at template level | Empirical observation | §3.1 |
| 15 | Semantic accommodation 57% → 78% → 100% → 35% (R1–2, R3, R4, R5) | Empirical observation (uncontrolled) | F-031 lines 72–76; §3.1 [arith] |
| 16 | Cost-faithful 47%, 39%, 50%, 10% | Empirical observation | same |
| 17 | The C-7 round-5 prediction held | Empirical observation | SUMMARY line 65 |
| 18 | C-7 regression over 74 items unchanged | Hypothesis (pre-registered, not run) | PREDICTION.md line 41 |
| 19 | Graders overturned 11/20 builder claims | Empirical observation | SUMMARY line 21 |
| 20 | 0/20 ill-posed in round 5 because of P2 self-checks | Informal argument | SUMMARY line 69 |
| 21 | Multi-owner composition decided all 4 round-5 inherent failures | Empirical observation | SUMMARY lines 44–51 |
| 22 | L-142's "or at client level" names no FS-14 route | Engineering decision (text defect confirmed) | F-032 Q-9; audit §4 |
| 23 | Six limitation rows are missing from C-7 | Empirical observation (audit) | audit §4 item 3 |
| 24 | Multi-owner relation (R8-1) is an F2 candidate for a C-8 | Informal argument | §7.3 |
| 25 | Round 5 forces no foundation mechanism outright | Informal argument | §7.3 |
| 26 | C-6 changed 0 of 74 verdicts | Empirical observation | F-031 line 167 |
| 27 | FS-16 crash semantics bear on accommodation outcomes | Unresolved question (untested, L-117) | §5.2 |
| 28 | H-F1″ (stated class is semantically accommodated) | Hypothesis | F-028 §6.4 |
| 29 | Round-5 construction gaps are fixable as argued | Unresolved question (fixes ungraded) | F-032 Q-10 |
| 30 | C-4.12 is universal for the structures tested | Disproven claim | F-027 §1 |
| 31 | C-3's main soundness theorem | Disproven claim | README, F-004 |
| 32 | Crash atomicity gives durability | Disproven claim | F-010 `atomic_not_durable` |
| 33 | Δ7-1 freezes as part of C-7 | Disproven claim (withdrawn, not shown) | C-7 §0.4 |
| 34 | Concurrency, function arguments, reals are outside the foundation | Definition / Engineering decision | C-6 FS-0 Δ-B |
| 35 | The foundation is minimal | Unresolved question (no proof) | §6 |
| 36 | The foundation accommodates existing and future structures without changing | Not supported by the evidence (Informal argument over Experimental results) | §6, §7.4 |
| 37 | Hyp-E | Hypothesis (untested) | C-4.12 L-8 |
| 38 | Cost references: maps, tables, graphs within ~1–7× in probes | Experimental result (hand plans) | README, F-005 |
| 39 | No C-8; round 5 is the last round | Engineering decision | commitments line 46; FREEZE.md lines 22–24 |
| 40 | Overall: goal not met | Informal argument over Experimental results | §7.4 |

---

## Appendix A. Draft inconsistencies, resolved or still open

| Draft finding | Now |
|---|---|
| C-7.1 draft 2 out of date on P3, FAITH71 and C7-Show | **Resolved**: frozen C-7 records P3 adoption, FAITH7-final and the three C7-Show results (C-7 §0.4, §3) |
| README status dated 2026-12-10 | **Resolved**: updated to 2026-12-19 (this change) |
| round3/SUMMARY as-graded vs F-028 governing | Stands. F-028 governs, and round3/SUMMARY line 57 says so |
| Checker peak memory figures differ | **Open**: different runs (§3.4 item 9) |
| C-5.6 line 1673 `inclusion_proof` observer vs operation | **Open**: recorded, not corrected (C-7 Δ7-5 note) |
| F-030 "7 too lenient" | Resolved earlier (F-030 line 5 corrected) |
| **New:** round5/SUMMARY line 74 said "11 of 20 cases are accommodated in meaning"; its own totals give informal + cost = 2 + 5 = 7 | **Resolved**: corrected in the source by the orchestrator with a dated note (2026-12-19). This report uses 7/20 |
| **New:** C-7 PREDICTION.md line 3 leaves the blob SHA as a placeholder | By design (FREEZE.md line 14); the value is in FREEZE.md and commitments |

---

## Addendum B (2026-12-20): follow-up experiment H-020 and the conclusion of this phase

After this report, the user asked whether a small set of primitives, rather than one structure, could serve as the foundation. The test was **H-020**: whether three storage primitives cover the 90 sealed items cost-faithfully. The primitives were an ordered key-value space with cross-key transactions, append-only logs, and word arrays. Sources: `research/hypotheses/H-020-three-primitives.md`, and `validation/results/H020/` (four mapper batches, the independent `AUDIT.md`, and `SUMMARY.md`). It was a desk exercise [IA], and not independent, since all 90 items had been disclosed. At the user's direction, durability requirements were set aside (amendment A1).

**Result** [Emp, from AUDIT.md]:

| Reading | E / N |
|---|---|
| Registered (R1) | 65 / 69 (94%): formally Supported, but **vacuous** |
| Post-hoc strict (R2) | 35–42 / 69 (51–61%): **Inconclusive** |

- **Why R1 is vacuous.** Word arrays plus arbitrary layer code form a word RAM, so no in-memory structure can fail.
- **Under R2, every miss lacked the same thing:** O(1) addressable memory.
- **No new primitive was accepted.** The candidates were an unordered map, a coin source and a clock. The per-round count of unserved items did not fall.

**Conclusion of this phase** [IA]:
1. **For holding and operating on data, the quintessential structure is addressable memory, the word RAM.** That is already known, so it is not a new foundation. Any store with unit-cost random access imitates it. Foundations should therefore not be judged on asymptotic step counts against RAM bounds.
2. **What a foundation must add to memory is where this programme kept failing:**
   - durability across failures;
   - transactions spanning several structures;
   - safe composition between owners;
   - correct behaviour under concurrent use.

   C-7's round-5 inherent failures were all composition failures (§3.1). H-020 set these properties aside and found nothing else missing.
3. **The single-foundation approach (C-4.12 → C-7) is closed.** The work continues as a new phase with a different question: take an ordered key-value core, as in FoundationDB, and identify the small family of **essences** that the structures it fails at actually need. See `research/phase-2/README.md` and H-021.

