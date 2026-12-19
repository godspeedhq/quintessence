# Quintessence: final report (DRAFT)

- **Status:** draft, 2026-12-19. Written before round 5 is run. Every part that depends on round 5 is a marked placeholder of the form `[[R5: …]]`. **No placeholder may be filled with a prediction.** Each is filled only from the round-5 results, the round-5 audit and the orchestrator's decisions on it.
- **Subject:** the programme's question, the candidate C-7.1 (to be frozen) and its lineage, and the evidence of rounds 1–5.
- **How this draft was made:** by reading the cited files. No Lean was run, nothing was re-graded, and the sealed round-5 sets were not read, listed or hashed. Every number cites a file and a line or section. "[arith]" marks a number computed here from cited counts.
- **Labels** (`research/methodology.md` §1): [Def] Definition · [Assum] Assumption · [Hyp] Hypothesis · [Conj] Conjecture · [MC] Machine-checked theorem (as reported by the cited file; not re-run for this draft) · [IA] Informal argument · [Emp] Empirical observation · [Exp] Experimental result · [Eng] Engineering decision · [Disproven] Disproven claim · [Unres] Unresolved question.

**Required notice for round-5 reporting (PROTOCOL status line; `validation/amendments/P3.md` P3-3 item 1).** No case of round 5 may be graded "Accommodated (machine-checked)". The A0–A6 checker precondition, read strictly, falls short: the checker is bounded, it leaves A1(i), A1(iii), A1(iv), A3(c), T1 and T2 unchecked, it checks A0 for one canonical allocator only, it covers only the template's own invocations by one principal, it runs to small depths only, it wires A6 to a toy reference only, and it encodes only a fragment of V4-C11 (full list: P3-2 items 1–9). No round-5 outcome, headline, count or abstract in this report describes a case as machine-checked at case level (P3-3 item 2).

**Isolation limits** (`validation/PROTOCOL.md` lines 76–85; they must be repeated wherever results are reported):

| Measure | Real effect | Limitation |
|---|---|---|
| Sealed files live outside the repository | Discovery agents are never pointed at them, and they cannot reach them through repository paths. | It is the same file system. An agent that disobeyed its brief could read them. This is **not** an enforced access control. |
| Selection agents report only a hash | The orchestrator, which writes later prompts, does not learn the challenges and so cannot tailor discovery prompts towards them. | The orchestrator chose the visible set and knows the kinds of structures a reasonable selector would likely pick. |
| Hash commitment in Git | The challenge sets cannot be quietly edited after the freeze without detection. | It does not prove the sealed content was never read. |
| Withholding from discovery briefs | Withheld structures are not explicit design targets. | It does **not** remove the model's prior knowledge of them. |

Added for rounds 4 and 5 [Emp]: the sealing agents reported the 20 item **names** of each of the v4 and v5 sets to the orchestrator, and drafting agents were not to be given them (`validation/commitments.md` lines 44, 46). The v5 self-checks "passed" by the sealing agents' report only. The orchestrator did not verify this, because it did not read the files (line 46).

---

## 1. The question and the answer, in one page

**The question** [Def] (`README.md` lines 7–9): *Does there exist a minimal foundational structure, or collection of structures, from which existing and future data structures can be constructed without requiring changes to the foundation itself?* "Constructed" means accommodated: operations, observations, identity, invariants, transitions, composition, failure and cost are all preserved. Serialisation alone does not count (`README.md` lines 90–95, 124–125).

**The short answer.**

1. **Accommodation has to be relative to restricted mechanisms.** If the host's operations are arbitrary functions, every specification is accommodated, so the unrestricted claim is empty [MC: `blob_accommodates`, `formal/lean/Quintessence/Vacuity.lean`; F-001 lines 1–30]. Every claim below is about one explicit, restricted foundation, not about "any" foundation.
2. **Semantics: largely yes, for a stated class.** The class is single-writer, state-based structures with flat atomic arguments and polynomially bounded, L-definable observers. Across rounds 1–4 the share of well-posed independent items accommodated semantically rose from 57% (C-4.12) to 78% (C-5.6) to 100% (C-6) [Emp; F-031 lines 72–76]. The comparison between rounds is indicative, not controlled (F-031 line 83). `[[R5: semantic-accommodation share of well-posed round-5 items on C-7.1, from the governing totals]]`
3. **Cost: about half.** The cost-faithful share of well-posed items was 47%, 39% and 50% in the same rounds (F-031 lines 72–76). `[[R5: cost-faithful share on C-7.1]]`
4. **Evidence quality is capped at "informal".** 0 of 70 independent items and 0 of 54 regression items were machine-checked at template level (F-031 line 273). Round 5 cannot change this, because P3 forbids that grade (notice above).
5. **"Without itself changing": not achieved so far.** The foundation changed after every independent round: C-4.12 → C-5.6 → C-6 → C-7.1 [Emp; F-031 line 271]. The share of verdicts that needed a foundation change fell: 16 of 30 on C-4.12, 11 of 20 in round 3, and 3 of 20 in round 4, of which 1 needed a foundation change alone (F-031 line 271). Round 5 is the programme's last round, and there is no C-8 [Eng, orchestrator's plan]. So round 5 measures how far a frozen C-7.1 needs changing; it is not followed by a repair. `[[R5: number of round-5 governing outcomes whose cause class is FL (foundation limit), alone and with other causes; and whether any round-5 result would force a foundation change under F1]]`
6. **Declared boundaries.** Concurrency, function-valued arguments, reals, clocks and failures that carry data lie outside the foundation by design (C-6 FS-0 Δ-B, lines 375–385). The foundation's own crash model has never been exercised inside an accommodation (L-117; F-031 lines 145, 193).

**Overall verdict** `[[R5: one paragraph. Keep or revise F-031 §8's "credible semantic foundation for single-writer, state-based structures, cost-faithful in about half the sampled cases, evidence capped at informal, failure model untested by any accommodation, not ready to be claimed as meeting the goal" (F-031 line 276), in the light of round 5's governing totals, its audit and its pre-registration scorecard]]`. [IA] Whatever round 5 shows, the programme does **not** claim universality, minimality in a proved sense, or validation as a cost model or failure model (F-031 §10, line 309).

---

## 2. What the foundation is

### 2.1 C-7.1 in summary

[Def] C-7.1 is **frozen C-6 v1, amended only by six deltas, Δ7-1 to Δ7-6** (`foundations/candidates/C-7.1.md` §0.0). C-6 v1 incorporates frozen C-5.6 v1, which incorporates frozen C-4.12 v1. All three are pinned by tag and hash (C-7.1 §0.0 table; C-6 §0.0, lines 105–139). The logic, value algebra and query cost are C-6's: Β₇ = Β₆ = Β₅, E₇ = E₆ = E₅, L₇ = L₆ (C-7.1 §0.0).

In plain terms, the object (C-4.12 FS-0, lines 658–671, with later deltas):
- **State:** a store of facts over atoms (`Int`, `Str`, `Bool`) and opaque identities (Idents), which have equality only (C-4.12 FS-0, FS-1). Meta-facts record registered heads, owners, seals, grants and constraints.
- **Logic:** a query and constraint logic (L₀, extended to L₅) with transitive closure, inflationary fixpoint, aggregates and an aggregate let. It comes with a step-count cost function E (C-4.12 FS-4, FS-12.7; C-5.6 Δ9, Δ10).
- **Discipline:** guarded commits. Invocations of sealed programs are the only writes to user facts, and meta-operations are the only writes to meta heads (C-4.12 FS-5 to FS-7). The core guarantees a list of invariants: identity freshness, no resurrection, sealing, frozen non-interference, consent, no store-wide brick (C-4.12 §0.1 item 3).
- **Mechanisms (FS-11):** templates, a decoder library for outputs, and a fixed list of permitted mechanisms.
- **Cost model (FS-12):** host charges against a reference implementation R, with grades in modes μ (worst case, amortised) and regimes χ (cooperative, non-cooperative).
- **Specification format and accommodation relation (FS-13, FS-14):** clauses A0–A6 relate a template K to a specification S.
- **Durability and visibility (FS-16):** a safety contract over admissible storage backends, failure-model assumptions, and (from C-6) crash kinds, a namespace model, commit classes and integrity clauses.

What C-7.1 adds to C-6 (C-7.1 §0.2):

| Δ | What | Forcing status |
|---|---|---|
| Δ7-1 | Dense-position charge for the `seq(pos)` decoder. If the position column is a permutation of 1..n, the charge falls from `‖R‖ + n·⌈log₂(n+1)⌉ + 1` to `‖R‖ + n + 1` | **F2 provisional.** It is withdrawn unless C7-Show shows it before the freeze (§3, row C7-Show) |
| Δ7-2 | L-141 (ordered observer output costs Ω(n log n), except dense `seq`); L-146 (operation-return decoders are not charged) | text |
| Δ7-3 | L-142: no multi-owner relation | text |
| Δ7-4 | L-143: D8′ covers Idents only, not integer counters | text |
| Δ7-5 | L-144 (Fix 96 kept: witnessed read-only operations with Θ(log n) witnesses fail A6-w); two text corrections (K9 and RC-37 cells) | text |
| Δ7-6 | Added assumption (Gran): write granularity g, with sector ≤ g ≤ one block; "FA-2 or FA-2T" read at granularity g | text and assumption; no verdict rests on it |

"No delta is forced (F1)" (C-7.1 §0.2, last line).

Status of C-7.1's freeze conditions (C-7.1 §3, updated from later files):
- **C7-Show:** the first independent re-grade found "**Δ7-1 not shown**" on template T7 as presented. The cause is a construction defect in `scale`'s witness check, unrelated to Δ7-1 (`validation/results/C7-show/V4-C12-independent.md` lines 19–27). The builder has re-presented the case as T7b, the only re-presentation allowed (`V4-C12-T7b.md`, header). `[[R5-pre: outcome of the independent grade of T7b: Δ7-1 shown, or withdrawn (then C-7.1 = C-6 v1 + Δ7-2..Δ7-6, with L-141's "except dense seq" struck, C-7.1 §3)]]`
- **C7-Bench:** met by the candidate's-evaluator route. The benchmark templates and states being "fixed before the run" is **not evidenced**, so this is an orchestrator decision, not a met evidential condition (P3-4, lines 85–96).
- **C7-A06:** the freeze proceeds only under P3, which is adopted (P3 line 3).
- **C7-FT:** FAITH71 passes `check_table.py --strict` on the tracked tree (`formal/lean/Quintessence/C7/FAITH71.md` §Check).
- **C7-Pre:** draft only (`validation/regression/C-7/PREDICTION-draft2.md`).
- `[[R5-pre: freeze commit, tag freeze/C-7.1-v1, committed-blob SHA-256, PREDICTION.md commit; v5 re-hash before freeze]]`

### 2.2 Lineage and why each revision was made

Before the first freeze [Emp; README lines 335–620]: two competing candidates (C-D1, C-D2), then C-3 and C-4 to C-4.11. Each failed review or formalisation and was not frozen. Examples: C-3's main soundness theorem was false (F-004); C-4.3 could not accommodate even the key-value map in frozen mode (`not_acc_kv_lit`, F-011); and the C-4.6 table cited 44 lemmas that did not exist (PROTOCOL Stage C, line 112).

| Frozen candidate | Date, tag | What it added | Why (evidence that forced it) | Forcing standard |
|---|---|---|---|---|
| **C-4.12 v1** | 2026-12-11, `freeze/C-4.12-v1` (commitments "Freezes" table) | The base object (FS-0 to FS-16): facts and Idents, L₀ with step-count cost E₀, guarded commits, invariants, composition rules, extension contract, mechanisms, cost model, accommodation relation with grades, durability contract (C-4.12 §0.1 item 1) | Design from the four visible structures (key-value map, table, tree, graph; commitments line 26) and 11 review rounds | pre-dates F1–F3 |
| **C-5.6 v1** | 2026-12-18, `freeze/C-5.6-v1` | **R-ARG:** relation-valued arguments (`Rel(s̄)` read via `ARG_i`) with flat `Set`/`Seq`/`Map` types. **R-ALG:** `·`, `++`, `ser`, `H` (a parameter) and an aggregate let (Σ, CAT). An additive input allowance in FS-12.9 (C-5.6 §0.2 items 1–5) | F-027: rank 1, tuple-of-atoms arguments (L-70), explained 9 failures; rank 2, no multiplication, hash or strings (L-12), 4 failures and 2 costs (F-027 §3). Each addition in the minimality ledger names its forcing regression cases (C-5.6 §0.3) | minimality ledger (the precursor of F1–F3) |
| **C-6 v1** | 2026-12-19, `freeze/C-6-v1` | Δ-P1..Δ-P6: FS-16 crash kinds, namespace (FA-NS), commit classes with `delayed(δ)`, D8′, FA-1′/SC-8/SC-DR/SC-RM, FA-6′/SC-INT, FA-2T + TornDetect. Δ-K3: χ stated, nc validated for K_map. Δ-K6: limits and Fix 96. Δ-K8: device-probe count `probe_𝔅`. Δ-B: declared boundaries. Δ-E1: indexed evaluator. No logic change (C-6 §0.2, lines 275–302) | F-028/F-029: FS-16 could not state real engines' durability (fsyncgate, V3-C11: "FA-1 is exactly the assumption fsyncgate violates", round3/SUMMARY line 25); read I/O was not expressible | Δ-P1..P6 **forced** by "cannot be stated" verdicts; Δ-K8 forced at sub-item level (C-6 §0.2). Δ-A1 (`div`/`mod`), K1, K4, K5, A2 and the volatile class went to the ledger (C-6 §0.3) |
| **C-7.1** (to be frozen) | `[[R5-pre: date, tag]]` | Δ7-1..Δ7-6 (§2.1) | F-031: ordered output costing n log n decided V4-C12 alone and V4-C3/C4 with other causes (F-031 line 100, lines 111–117). Five text corrections required (F-031 line 301) | Δ7-1 F2; the rest text; R7-4, R7-6, R7-8 ledger (C-7.1 §0.3) |

[IA] What the C-6 revision achieved, in F-031's assessment (F-031 lines 166–175): it did what it pre-registered (statement-level FS-16 repairs, no case made worse), but **0 of 74 verdicts changed**. The probe count was used once and was struck by C-6's own L-136. FS-16's crash kinds and classes were never exercised (L-117). One sub-item got worse (P-A5, Fix 96). A structural reason: forcing by "cannot be stated" verdicts admitted FS-16 additions that Stage D had no route to test (F-031 line 175). P2 now requires such additions to be marked with their test route, or "no route" (PROTOCOL lines 300–306).

---

## 3. Evidence

### 3.1 Independent rounds (governing outcomes)

"Well-posed" = items minus ill-posed. "Semantic accommodation" = informal + unacceptable cost. "Cost-faithful" = informal.

| Round | Candidate | Items (withheld + inventions) | Ill-posed | Well-posed | Informal | Unacc. cost | Constr. failure | Inherent | Semantic acc. | Cost-faithful | Machine-checked (case level) | Source |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | C-4.12 | 15 (9 + 6) | 0 | 15 | 7 | 3 | 1 | 4 | 10 (67%) [arith] | 7 (47%) [arith] | 0 | round1/SUMMARY line 28 |
| 2 | C-4.12 | 15 (9 + 6) | 0 | 15 | 7 | 0 | 0 | 8 | 7 (47%) [arith] | 7 (47%) [arith] | 0 | round2/SUMMARY lines 37–42 |
| 1+2 | C-4.12 | 30 | 0 | 30 | 14 | 3 | 1 | 12 | 17 (57%) | 14 (47%) | 0 | F-027 §1; F-031 lines 61–76 |
| 3 | C-5.6 | 20 (12 + 8) | 2 | 18 | 7 | 7 | 0 | 4 | 14 (78%) | 7 (39%) | 0 | F-028 lines 24–33 (after §4); F-031 lines 72–76 |
| 4 | C-6 | 20 (12 + 8) | 6 | 14 | 7 | 7 | 0 | 0 | 14 (100%) | 7 (50%) | 0 | F-030 §3 lines 41–47; F-031 lines 72–76 |
| 1–4 | three candidates | 70 | 8 | 62 [arith] | 28 | 17 | 1 | 16 | 45 [arith] | 28 [arith] | 0 | F-031 lines 61–68 |
| **5** | **C-7.1** | 20 (12 + 8) (commitments lines 21, 23) | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | **0 by rule (P3-3)** | `[[R5: round5/SUMMARY.md and the orchestrator's decision finding]]` |
| 1–5 | | 90 [arith] | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | 0 | |

Grades moved by audit or Stage E decisions [Emp]:
- round 3: 2 of 20 moved, both toward severity (F-028 line 33);
- round 4: 11 of 20 moved, 9 toward severity (F-031 line 43);
- round 5: `[[R5: grades changed between as-graded and governing, with direction]]`.

Caveats on comparing rounds [IA] (F-031 lines 78–83):
- the C-4.12 counts used the lenient D-2 rule, so its informal count is an upper bound;
- the challenge sets differ in authors and emphasis;
- 19 of 20 round-4 graders state that their case would grade the same on C-5.6, so round 4's 0 "not accommodated" says more about its sample than about C-6. That sample had no concurrent-history specification, no real-valued observer and no function-valued argument.

Existing versus future structures [Emp]:
- round 3 (after F-028 §4): withheld 6/12 informal and inventions 1/6 well-posed informal (F-028 §6.1);
- round 4: withheld 3/12 informal, 7 cost, 2 ill-posed; inventions 4/8 informal, 4 ill-posed (F-030 §3);
- round 5: `[[R5: withheld vs inventions split]]`.

Round-5 cases decided by Δ7-1, against the pre-registration ("at most the cases of Δ7-1's kind move, each from unacceptable cost to informal, and only where an ordered observer bound is the sole miss", PREDICTION-draft2 Part A, net prediction): `[[R5: scorecard of PREDICTION.md Part A, hit/miss per row]]`.

Round-5 "bounded-checked (P3)" runs, if any, with depth, argument domains, principals, allocator, A6 reference, μ/χ, clauses covered and not covered, and who wrote the encoding (P3-3 item 3): `[[R5: list every run, including rejections (P3-3 item 4); or "none"]]`.

### 3.2 Regression (disclosed cases; not independent)

| Candidate | Items | Informal | Unacc. cost | Constr. failure | Inherent | Ill-posed | Change vs previous candidate | Source |
|---|---|---|---|---|---|---|---|---|
| C-5.6 (after F-028 §4) | 30 (rounds 1–2) | 18 | 7 | 2 | 3 | 0 | 6 of C-4.12's 16 failures became informal after §4; none worse | F-028 lines 24–34, §6.3 |
| C-6 | 54 (rounds 1–3 + 4 real structures) | 26 | 17 | 2 | 7 | 2 | 0 of 54 changed; pre-registered net 0 held | F-031 lines 47–57; regression-C6/SUMMARY lines 13–22 |
| C-7.1 | 74 (rounds 1–4 + 4 real structures) | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | `[[R5]]` | Pre-registered: "at most 1" change (V4-C12), 0 if Δ7-1 is withdrawn (PREDICTION-draft2 §B.3). `[[R5: actual, and scorecard]]` | `[[R5]]` |

Sub-item effects on C-6 [Emp] (regression-C6/SUMMARY lines 28–31):
- P-B2 was a partial miss: stale-block faults are rollback-type corruption, which is outside every admissible corruption model;
- P-A5's proof-generation sub-item got worse under Fix 96;
- RocksDB T-IO was not met under any branch.

### 3.3 Real-structure tests (public structures; regression-like)

| Test | Candidate | Predicted | Actual | On C-6 | Source |
|---|---|---|---|---|---|
| SQLite (b-tree format, rollback journal, WAL) | C-5.6 | unacceptable cost (p = 0.50) | **informal** (primary prediction missed) | unchanged | real-structures/README line 13; F-031 line 54 |
| TPC-C (schema, constraints, five transactions, serial) | C-5.6 | unacceptable cost; core informal | **unacceptable cost**; core informal | unchanged | line 14 |
| Redis sorted sets, expiry, RDB/AOF | C-5.6 | informal (p = 0.45) | **unacceptable cost** on the committed SPEC (one over-specified row); informal without it | unchanged | line 15 |
| RocksDB (column families, merge, DeleteRange, WAL, compaction, snapshots) | C-5.6 | unacceptable cost (p = 0.60) | **unacceptable cost**; semantic fit informal | unchanged | line 16 |

[Emp] The scope was semantic, single-writer; concurrency is out of scope (README line 9). All 4 SPECs contained errors, and one decided the Redis grade (F-031 line 185). Every device was modelled at S level (F-031 line 193). Redis persistence is covered only for a single-process idealisation (L-130). `[[R5: real-structure tests re-run on C-7.1, if part of the C-7.1 regression]]`

### 3.4 What each round's failures pointed to

Cause classes from F-028 §3 and F-031 lines 12–16:
- **FL**, foundation limit;
- **CG**, construction gap (argued, not built);
- **GJ**, grading judgement;
- **CD**, challenge defect.

**Round 1+2 on C-4.12** [Emp; F-027 §3]. The root causes, ranked by the failures they explain:
1. Arguments were tuples of atoms only (L-70): 9 failures.
2. No multiplication, hash or byte strings (L-12): 4 failures and 2 costs.
3. No order on Idents for canonical choice: C6 and C8 at cost.
4. The cost model re-charged fixpoint stages and could not state amortised or probabilistic bounds.
5. One principal per commit, all facts public, no randomness: PB2-3, PB2-5.
6. FS-16 admissibility was too weak for integrity: `cow_admissible_but_lies` (round2/SUMMARY line 23).

What worked: atom-only operations, with identity made canonical by storage (F-027 §4). These causes became C-5.6's R-ARG and R-ALG.

**Round 3 on C-5.6** [Emp; F-028 §3, §6].
- FL decided 4 cases outright: V3-C1 (function argument), V3-C6 (reals), and V3-C8 and V3-C10 (concurrency).
- FL together with CG decided all 7 cost cases. Six of the seven trace to missing ordered, range, spatial or rank access paths, or to witness-maintained structures that were not built (F-028 §6.1).
- CD decided 2 (V3-I3, V3-I8).
- [IA] R-ARG and R-ALG had turned "cannot be stated" into "can be stated, too slow" (F-028 §6.2).
- Partial FS-16 gaps inside accepted cases: no volatile tier, no erasure, FA-1 false under buffered fsync (F-028 §6.1). These motivated C-6.

**Round 4 on C-6** [Emp; F-031 §3].
- Of the 7 cost cases:
  - FL alone: C12;
  - FL + CG: C3, C4 (the decoder in both);
  - FL + GJ: C2 (C-6's own L-136);
  - GJ (G-5): C1, C5;
  - GJ + CG: C10.
- All 6 ill-posed cases were CD.
- No case was decided by B1, B2 or A4 (F-031 lines 111–120).
- 30% of items were ill-posed, so a quarter or more of the round's information was lost (F-031 line 274).
- These findings became C-7.1's Δ7-1 to Δ7-6 and amendment P2.

**Round 5 on C-7.1.** `[[R5: per-class counts (FL, CG, GJ, CD) of round-5 non-informal governing outcomes; the dominant cause; whether any FL cause is a C-7.1 clause (Δ7-x) or an inherited one; and whether the protocol rules G-9..G-15 decided any outcome]]`

### 3.5 Evidence-quality caveats

1. **Isolation** is instruction, not access control (table at the top) [Def].
2. **Same model family.** "Independent" agents share training data and probably biases (methodology §4, "Honest limits") [Emp]. The graders' prior knowledge of real engines was not removed (F-031 line 29).
3. **Grading leniency.** Of the 14 round-4 grades recorded as informal, 9 (64%) did not survive one audit (F-031 lines 220, 273) [Emp]. The misreadings recurred (G-5, decoder charges, L-136, G-1, false guarantees; F-031 lines 221–225). P2 responded with builder/grader separation, a checklist, a consistency pass and a mandatory audit, applied from round 5 (PROTOCOL lines 182–262). `[[R5: how many round-5 grades the audit changed, and whether the checklist and consistency pass reduced the rate]]`
4. **No template-level machine check** in rounds 1–4: 0/70 independent, 0/54 regression (F-031 line 273). Round-4 Lean files were challenge-level models. One eight-row read query exceeded 3 GB on the C-6 evaluator (F-031 line 25).
5. **P3.** Round 5 is barred from "Accommodated (machine-checked)" (notice at the top). The benchmark's "fixed before the run" condition is not evidenced (P3-4, line 96).
6. **Cost claims are χ = coop.** Positive nc grades are machine-checked only for K_map (FAITH6 F-73.p); every round-4 cost grade was coop (F-031 line 26). Amortised (μ = am) checks are not encoded (FAITH6 F-54; C-7.1 L-147).
7. **Challenge quality.** 8 of 70 items were ill-posed (11%). Among inventions in rounds 3–4 the rate was 6/16 (38%) (F-031 line 185). The v4 self-checks re-ran only the examples (F-031 line 230). P2 Stage A now requires a bounded executable self-check model (commitments line 46). `[[R5: ill-posed count, and whether the v5 self-check models caught or missed the defects]]`
8. **Hyp-E untested.** No evaluator implements the cost function, and the charges are not measured (C-4.12 L-8; C-7.1 L-145) [Hyp].

---

## 4. What is machine-checked, and what is not

All items are [MC] **as the cited file reports them**. None was re-run for this draft. A Lean proof shows a property of the formal model only, never of an implementation (methodology §1).

### 4.1 Theorem families

| Family | Main names | What it establishes | Source |
|---|---|---|---|
| Vacuity | `blob_accommodates` | Over a host with arbitrary operations, every specification is accommodated, so restriction is necessary | F-001; `Vacuity.lean` |
| Baseline relation | `observe_after_run`, `comp` | `Accommodation₀` preserves observations and composes | F-001 line 17 |
| Candidate-neutral persistence | `sys_safe`, `sys_ack_durable`, `cow_correct`; negative: `atomic_not_durable`, `corrupt_no_atomicity`, `cow_torn_not_atomic` | CoW and redo log meet the storage contract under honest flush and no torn writes. Atomicity alone does not give durability. Unbounded corruption defeats every mechanism | F-010 lines 34–67 |
| C-4.12 core, faithful L0E machine | `C413.inv_stateE`, `C413.EquivE.invoke_renE`, `C413.DepE.outcome_dependenceE`, `C412.Cex.uncorrected_cost_vetoes` | Core invariants, equivariance, outcome dependence with corrected cost. A counterexample shows the earlier machine had a different run class. 204 of 270 part-A rows signable on L0E | C-4.12 §0.1 item 3; header lines 18–55, 263 |
| C-4.12 accommodation of visible structures | `acc_*EE`, `C413.HistE.accHRE_iff_accRCW` | Key-value map, table, graph and tree accommodated in strict frozen mode, for every state-based allocator of FS-0's class (tree conditional on `STR_prio`, L-100) | C-4.12 §0.1 item 4 |
| C-4.12 persistence on L0E | `C413.PersistE.tsysE`, `C413.RespE` | MC-T26 (a)–(h′) and the released-response guarantees | C-4.12 §0.1 item 3 |
| C-4.12 cost teeth | `kmap_grade_coop`; slow-failure family | The K_map template meets its worst-case grade (coop); the slow-failure template violates it | C-4.12 §0.1 item 5; README (F-020) |
| C-5 model | `Emb.invoke_up`, `costE5_up`, `metaCommitR_up_L0E5` | Conservativity of C-5 over C-4.12 at invocation, formula-cost and meta-commit level. 400 theorem names in the axiom audit. RECHECK: 31 done, 3 partial, 2 paper-only, 1 open | C-5.6 §0.2 item 000; FREEZE.md |
| C-6 conservativity and evaluator | `C6.invoke_up_C56`, `C6.reachable_up_C56`, `C6.Ix.evalQIx6_eq_evalQ6` | Every C-5 step is the same in C-6. The indexed evaluator equals the reference | FAITH6 F-C61, F-E1 |
| C-6 grades | `C6.Coop.gradeCoop6L`, `kmap_grade_nc6L`, `slowfail_grade_false_nc6L`, `runLenOK_iff` | Faithful coop check. nc validated for K_map only. Run-length test | FAITH6 F-54, F-73.p, F-73.n, F-85 |
| C-6 FS-16 | `C6.P.trace_inv6`, `durable_survives6`, `release_delayed6`, `closed_binding_fails6`, `redoGroup6_correct`, `persist_safe6` | D1 on TraceC6. κ-durability survives recovery. D2′ for delayed classes (on the timed model only; the link is PARTIAL, F-88). SF-1. SC-1m for a delayed backend. MC-T26(a) on Core6 | FAITH6 F-78.x, F-83, F-T26 |
| C-7.1 charge | `C71.decCharge7_le`, `C71.gradeCoop7_of_gradeCoop6`, `C71.gradeNc7_of_gradeNc6`, `C71.denseB_iff`, `C71.seq_run_dense`, `C71.decCharge7_seq_linear`, `C71.decCharge7_seq_setext`, `C71.decCharge7_seq_anti` | The new charge never exceeds the frozen one. Every μ = wc grade check that passes on C-6 passes on C-7.1. The test decides `Dense`. The charge on dense input is ≤ 2‖R‖ + 1. Set-extensional and antitone. 28 theorems audited | C-7.1 Δ7-1(d); FAITH71 |
| Evaluator benchmark | `evalQE6_eq_evalQ6`; `readQ_S20`, `readQ_S20b`, `readQ_S20o`; `durQ_A/B/C`; `a4_*_ref` | The equality-guarded evaluator equals the reference, with no hypothesis. I6 `readQ` at 21–22 facts (1216 MB) and C11 `durQ` at 21 facts (445 MB) are decided as statements about `evalQ6`. Bounded A4 for I6 `read` (1522 MB) | BENCH §0, §1 (lines 13–45) |
| A0–A6 checker (bounded) | `checker_sound`, `table_sound`, `invariant_sound`, `closed_sound`, `a0_I6`, `a0_C11`, `a6check_sound`, `i6_K1_d2`, `i6_K2_d1`, `c11_N2_d2`, `bad1_not_clauses`, `bad2_not_clauses` | If the checker accepts at bound d, restricted A1(ii)/A2/A3(a)(b)/A4/A5 hold on runs of ≤ d checked invocations. Instances: I6 (38 + 11 states) and a C11 fragment (13 states). A0 for one allocator. Two broken templates rejected | CHECKER §0, §2, §3 |
| Challenge-level findings | `cex_g2`, `cex_gid_reuse`, `obl4_literal_false`, `obl5_false`, `exact_meaning_false`, `a1_first_phrasing_false`, `masking`, `token_ambiguous` | All 8 round-4 false-guarantee findings, from small bounded models | F-031 line 204 |

### 4.2 What is not machine-checked [Emp]

- **Accommodation of any independent item at template level** (0/70; F-031 line 273). The template ≡ S link is informal everywhere (F-028 line 17).
- **A0–A6 in full.** No decision procedure exists in general [IA; BENCH §3]. The checker's coverage gaps are P3-2 items 1–9. `invariant_sound` and `closed_sound` are instantiated for neither template (P3-2 item 4).
- **χ = nc** beyond K_map, and **μ = am** at all (FAITH6 F-54, F-73; C-7.1 L-147).
- **FS-16 inside FS-14.** There are no crash events in the accommodation relation (L-117), so FS-16's classes have never entered a grade.
- **NOT-MODELLED FS-16 clauses:** FA-6′/SC-INT (F-81) and FA-2T/TornDetect (F-82). FA-NS is proved on a namespace-only model (F-77). D8′ is not linked to `Alloc` (F-79). The `PTime6` → `TraceC6` link is PARTIAL (F-88) (FAITH6).
- **Fix 96** (F-84), the RAM cost of Δ7-1's pass (OBL-7.6, F7-1e), and invariance of the new row under Ident renaming (F7-1g) (FAITH71).
- **MC-T10c** on the faithful machine (C-4.12 L-94); **MC-T16** (cost non-vacuity against `K_blob`) for both regimes (C-4.12 §0.1 "would not claim" item 2).
- **Any implementation property**, any wall-clock time and any real-hardware behaviour (C-4.12 §0.1 "would not claim" item 6).

---

## 5. Declared boundaries and limitations

### 5.1 Declared boundaries [Def; Eng] (C-6 FS-0 Δ-B, lines 375–385; carried by C-7.1)

| Id | Not provided | Evidence that it bites |
|---|---|---|
| B1 | Concurrent commit streams, concurrent-history specifications, progress vocabulary (L-1, L-18, L-50) | Decided V3-C8 (ABD register) and V3-C10 (Michael–Scott queue) as inherent (round3/SUMMARY lines 22, 24) |
| B2 | Function-valued arguments | Decided V3-C1 (finger tree monoid) (round3/SUMMARY line 15) |
| B3 | Template-level device I/O or layout of an FS-16 backend | Read I/O expressible but met nowhere (F-031 line 161) |
| B4 | A clock (L-13) | Time handled as environment data (V3-C12) |
| B5 | Failures that carry data (G-8) | V3-I6's `Breach(ids)` returned as a success (F-028 line 64) |
| A3 | Substring, `Str → Int`, `Int → Str`, decimal formatting | V4-I2 conditional (F-031 line 101) |
| A4 | Reals, transcendental functions, lcm/Π, super-polynomial outputs | Decided V3-C6 (BM25) and V3-I2 (lcm) (round3/SUMMARY lines 20, 28) |
| K7, P7 | Observer state across calls; erasure and no-residue | V3-I1 PO6 not statable (round3/SUMMARY line 27) |

B1, B2 and A4 together decided 4 round-3 cases and no round-4 case (F-031 line 120). `[[R5: round-5 cases decided by a declared boundary]]`

### 5.2 The limitation rows that matter most

| Row | Content | Why it matters |
|---|---|---|
| **L-117** | FS-14 has no crash events. A crash-specifying S simulates the crash at S level (C-6 line 1243) | FS-16's crash kinds, classes, `delayed(δ)` and SC-1m are **untested by any accommodation**. 11/20 round-4 results cite it (F-031 line 145). R7-6 was not adopted, so round 5 cannot test them either (C-7.1 §0.3). This is the largest untested-mechanism gap (F-031 line 193) |
| L-136 | Indexes are free and are not heads. A "met" `probe_𝔅` grade needs declared memory-resident index state (C-6 line 1405) | It struck the only use of the probe count (V4-C2). 0 met `probe_𝔅` bounds across 74 graded items (F-031 line 161) |
| L-141 / Δ7-1 | Ordered observer output costs Ω(n log n) except dense `seq` | The largest single cost cause of round 4 (F-030 §4 item 2). C-4.12 to C-6 had no limitation row for it |
| L-142 | No multi-owner relation (FS-6 H2/MO3) | Composition is accommodated only as one template with principal guards. The strict reading of V4-I6/I7 would fail (F-031 line 192) |
| L-143 | D8′ covers Idents only; integer counters can regress under delayed classes | V4-C7 observation (F-031 line 194) |
| L-144 | Witnessed read-only operations with Θ(log n) witnesses fail A6-w under Fix 96 | The one sub-item C-6 made worse (P-A5) |
| L-145, L-147 | Δ7-1 has no experimental support; am conservativity not machine-checked | C-7.1 §7 |
| L-1 / L-18 | Serial accommodation; no concurrent histories (C-4.12 lines 2609, 2626) | B1 |
| L-12 (amended) | No division, remainder, floats, substring, conversions or randomness (C-5.6 line 1733) | Workarounds: split tables (V4-C9), the carry walk (C-6 Δ-A1 ledger) |
| L-105 | Observers have no witness (C-5.6 line 1736) | V3-I2, V4-I2 |
| L-96 (narrowed by C-6 Δ-K3) | nc unvalidated except K_map | §3.5 item 6 |
| L-122 (revised) | Rollback-type corruption is outside every admissible corruption model (C-6 line 1275) | P-B2's integrity claim fails for stale blocks |
| L-124 | FA-1′ assumes per-handle errseq reporting; it can fail on Linux after inode reclaim (C-6 line 1295) | An implementation assumption |
| L-130 | One fail-stop process; excludes forked writers (Redis BGSAVE) (C-6 line 1357) | Real-engine fit |
| L-8 | Hyp-E untested: no evaluator implements FS-12.7 (C-4.12 line 2616) | Every cost grade rests on unmeasured charges |

`[[R5: limitation rows that decided or co-decided round-5 outcomes, with counts; any new limitation found by round 5]]`

---

## 6. Minimality and "without itself changing": an honest assessment

**Minimality** [IA].
- No proof of minimality exists in any sense listed in the README (fewest primitives, weakest assumptions, smallest trusted core, lowest cost; README lines 97–99).
- What exists is a **discipline**: every addition carries a forcing status. Since C-5.6 this has been a minimality ledger naming forcing cases and the strongest weaker alternative (C-5.6 §0.3). Since P2 it is F1/F2/F3, a freeze condition (PROTOCOL lines 274–306). Many proposed items went to the ledger under it: K1, K4, K5, A2, Δ-A1 and the volatile class (C-6 §0.3), and R7-4, R7-6 and R7-8 (C-7.1 §0.3).
- C-6 and C-7.1 add no logic construct (L₆ = L₅; F-031 line 272; C-7.1 §0.0). C-7.1 adds one cost row (provisional) and one assumption (Gran).
- C-5.6's algebra (`·`, `++`, `ser`, `H`, aggregate let) was used in round 3 outside the cases that forced it. That is positive evidence for U-2, not proof (F-028 §6.1, "Minimality").
- The FS-16 additions of C-6 are large and untested by Stage D (F-031 line 272).
- U-2 ("are `ser`, CAT and `H` justified beyond the regression set?") stays open [Unres].
- `[[R5: whether round 5 used any C-5.6/C-6 addition outside its forcing cases; whether any ledger item would have been forced by a round-5 verdict]]`

**Without itself changing** [Emp]. Measured as the share of verdicts in a round that needed a foundation change to improve (F-031 line 271):

| Round | Candidate | Verdicts needing a foundation change (alone or with other causes) | Needing a foundation change alone |
|---|---|---|---|
| 1+2 | C-4.12 | 16 / 30 | not separated (F-027 §2) |
| 3 | C-5.6 | 11 / 20 (FL alone or with CG) | 4 (F-028 line 69) |
| 4 | C-6 | 3 / 20 (C3, C4, C12) | 1 (C12) |
| 5 | C-7.1 | `[[R5]]` | `[[R5]]` |

[IA] The trend is downward, but each round used a different candidate and a differently composed sample (§3.1 caveats). Round 4's binding constraints were "mostly outside the foundation": protocol, process and unbuilt constructions (F-031 line 301). The foundation was nevertheless revised after every round, so the stated goal has **not** been demonstrated on the evidence to date. Round 5 is the first test whose outcome cannot be followed by a revision within the programme [Eng]. `[[R5: final statement: did any round-5 verdict need a foundation change? If so, which clause, and would it have been forced under F1]]`

---

## 7. Methodology lessons

1. **Independent audits change outcomes** [Emp]. In round 4 the audit moved 11 of 20 grades (F-031 line 43). An agent that built nothing reversed most of the leniency (F-031 line 226). Audits are now mandatory before any round summary (PROTOCOL lines 248–254).
2. **Separate builders from graders** [Emp]. In round 4 the builders graded their own batches (F-031 line 27). In the C7-Show work the first grade was by the builder of part of T7. The independent re-grade then found a correctness defect that the builder had missed: a false product witness was accepted, which broke I1 (`V4-C12-independent.md` line 19; agent-log row 190). The builder's re-presentation (T7b) found five further faults inherited from the round-4 template (agent-log row 191).
3. **Ill-posed challenges cost information** [Emp]. 8/70 were ill-posed. Every one of the 8 round-4 false-guarantee findings came from a small bounded model, at 225–2,970 MB (F-031 line 204). P2 now requires such models from the sealing agents. G-9 decides "defect" versus "ill-posed" (PROTOCOL Stage D, after the outcome categories).
4. **Self-checks must test claims, not examples** [Emp] (F-031 line 230).
5. **Mechanical gates catch some false citations** [Emp]. R7 found 44 table rows citing lemmas that did not exist, which led to `check_table.py --strict`. That script checks existence, not meaning (PROTOCOL lines 106–111).
6. **Formalisation finds vacuity** [Emp]. The hash-assumption mechanism was vacuous three times in a row (`Hin`, `[cf]`, CX) and was removed (C-5.6 §0.2 item 0). A fuel theorem reported as proved was vacuous as stated (README, F-008 entry).
7. **Pre-register the independent round, not only the regression** [Emp]. C-6 predicted no round-4 effect because it had none: L-117 kept FS-16 out of FS-14 (F-031 line 231). P2 made pre-registration a freeze condition (PROTOCOL Stage C).
8. **Write grading decisions into the protocol** [Eng]. F-028's D-1..D-8 became G-1..G-8, and F-030's decisions became G-9..G-15 (P2-8).
9. **Resource limits shape evidence** [Emp]. Kernel memory bounded the evaluator and the checker: I6Check peaked at 7581 MB, and a two-step A6 run was killed at 8015 MB (P3-2). The programme ran one Lean job at a time with at most two agents (F-031 line 297) [Eng].
10. **Labels, never prose upgrades** [Eng]. Every finding states what it does not claim (for example F-031 §10). P3 bans case-level "machine-checked" wording in round 5.

`[[R5: lessons from round 5's grading process (checklist completeness, consistency pass findings, audit Q-list)]]`

---

## 8. Open questions, and what implementation and real-database testing should take from this

### 8.1 Open questions [Unres]

- **U-12 / R7-6:** crash events in FS-14, so that FS-16 can be validated at all (F-031 line 212).
- **H-F1″** (F-028 §6.4): is every state-based, single-writer structure with flat atomic arguments and polynomially bounded L-definable observers semantically accommodated? This is a Stage F target, not proved [Hyp]. `[[R5: consistent or inconsistent with round 5's well-posed items]]`
- **U-2:** the minimality of R-ALG.
- **U-35:** an index confined to one charged device unit (F-030 Q-5).
- **U-36:** widen `Dense` to contiguous ranges. **U-37:** a radix charge for `sort` (C-7.1 §8).
- **R7-4:** a multi-owner accommodation relation (ledger; forcing test: a sealed composition item requiring separately registered owners, C-7.1 §0.3). `[[R5: did round 5 contain such an item?]]`
- **R7-13:** an incremental backend proved under FS-16. Every proved backend is whole-state, so G-6 decides P-A2..P-A5 (regression-C6/SUMMARY line 40).
- Expected-cost bounds for randomised structures (G-10; no randomness source).
- χ = nc and μ = am beyond K_map.

### 8.2 For the Rust "Quint" implementation [IA unless marked]

Quint is a possible later phase, "a small core verified in Lean 4, with higher-level structural services that can be restarted independently" (README lines 268–277).
1. **Nothing here is evidence that an implementation is correct** (methodology §1). An implementation needs its own refinement argument to the model.
2. **Cost is the least-validated part.** Hyp-E and every FS-11.2 charge are unmeasured (L-8, L-145). The only experiment is F-005's prototype with hand-written plans: within about 1–7× of references in probes for maps, tables and graphs, and highly reference-dependent for trees (README, F-005 entry) [Exp]. An implementation should measure E against wall-clock work before relying on any grade.
3. **The Lean evaluators are checking devices, not engines.** `evalQE6` grows roughly quadratically: I6 `readQ` took 41 s on 2000 facts in the interpreter (BENCH lines 47–57) [Exp]. Real query evaluation needs index plans. The cost model assumes free, perfect hash indexes on every column subset (L-136), which an implementation must either provide or account for.
4. **Storage:** build an incremental backend (R7-13). State the failure assumptions explicitly: honest flush or FA-1′ with errseq (L-124), one process (L-130), (Gran) with g ≤ one block, and no rollback corruption (L-122). Proofs at block granularity do not cover sector-granular deployments (C-7.1 Δ7-6).
5. **Concurrency is outside the core (B1).** A real engine needs a refinement layer above it, which is "future work above the core" (C-6 line 377). No result here covers it.
6. **Ordered outputs:** maintain dense positions or accept n log n (L-141).
7. **Composition across owners** has no relation (L-142). Service isolation in Quint would need one.

### 8.3 For real-database testing

The memory note records the goal: test the foundation against real database structures once confident.
- Four public engines have been specified and graded (§3.3). All were at most informal, three at unacceptable cost, and every SPEC contained errors [Emp]. Specification quality is a first-order risk: write SPECs with bounded executable self-checks (P2 Stage A).
- Tests should target what is untested: crash-specifying behaviour through FS-16 (blocked by L-117), multi-owner composition (L-142), and ordered scans under Δ7-1.
- Results remain regression-like for public structures (real-structures/README line 5) and cannot count as independent validation.
- `[[R5: real-engine items in v5 (commitments line 21: "real engine/storage mechanisms") and how they graded]]`

---

## 9. Claim ledger

| # | Claim | Label | Source |
|---|---|---|---|
| 1 | Behavioural accommodation over an unrestricted host is vacuous | Machine-checked theorem | F-001 (`blob_accommodates`) |
| 2 | Universality claims must be relative to restricted mechanisms | Informal argument | F-001 corollary |
| 3 | Restricting mechanisms alone does not exclude the blob; the primitives must be restricted | Machine-checked theorem (in the Stage-1 model) | README F-002 entry |
| 4 | C-7.1 = frozen C-6 v1 + Δ7-1..Δ7-6 | Definition | C-7.1 §0.0 |
| 5 | Δ7-1 is provisional and is withdrawn unless shown | Engineering decision (forcing standard) | C-7.1 §3; PROTOCOL lines 292–297 |
| 6 | Δ7-1 not shown on T7 as presented | Experimental result (independent grade) | V4-C12-independent lines 19–27 |
| 7 | `[[R5-pre: Δ7-1 shown / withdrawn on T7b]]` | `[[R5-pre]]` | `[[R5-pre]]` |
| 8 | The C-7.1 charge is ≤ the frozen charge, and wc grades are preserved | Machine-checked theorem | `C71.decCharge7_le`, `C71.gradeCoop7_of_gradeCoop6`, `C71.gradeNc7_of_gradeNc6` |
| 9 | am conservativity of Δ7-1 | Informal argument | C-7.1 Δ7-1(d); L-147 |
| 10 | Dense-position pass costs O(‖R‖) on a RAM | Informal argument | C-7.1 Δ7-1(c); FAITH71 F7-1e |
| 11 | (Gran): sector ≤ g ≤ one block | Assumption | C-7.1 Δ7-6 |
| 12 | Four visible structures accommodated on the faithful C-4.12 machine (state-based allocators) | Machine-checked theorem | C-4.12 §0.1 item 4 |
| 13 | Any backend meeting the storage contract loses no acknowledged commit (C-4.12 machine) | Machine-checked theorem | C-4.12 §0.1 item 3 (MC-T26) |
| 14 | Semantic accommodation of well-posed items: 57% → 78% → 100% over rounds 1–4 | Empirical observation (uncontrolled) | F-031 lines 72–76 |
| 15 | Cost-faithful share: 47%, 39%, 50% | Empirical observation | F-031 lines 72–76 |
| 16 | Round-5 governing totals `[[R5]]` | Experimental result | `[[R5]]` |
| 17 | 0 of 70 independent and 0 of 54 regression items machine-checked at template level | Empirical observation | F-031 line 273 |
| 18 | No round-5 case may be graded machine-checked | Engineering decision | P3-3 |
| 19 | No decision procedure for A0–A6 in general | Informal argument | BENCH §3; P3-2 (a) |
| 20 | Bounded checker soundness (accept ⇒ restricted clauses at depth ≤ d) | Machine-checked theorem | `checker_sound`, `table_sound` |
| 21 | Evaluator benchmark met | Engineering decision (benchmark theorems [MC]; "fixed before run" not evidenced) | P3-4; BENCH §1 |
| 22 | `evalQE6 = evalQ6` | Machine-checked theorem | `evalQE6_eq_evalQ6` |
| 23 | C-6 changed 0 of 74 verdicts | Empirical observation | F-031 line 167 |
| 24 | C-6's FS-16 additions were forced without a Stage D test route | Informal argument | F-031 line 175 |
| 25 | Fix 96 made the P-A5 sub-item worse | Empirical observation (regression grade) | regression-C6/SUMMARY line 30 |
| 26 | H-F1″: the stated class is semantically accommodated | Hypothesis | F-028 §6.4 |
| 27 | C-4.12 is a universal foundation for the structures tested | Disproven claim (16/30 fail) | F-027 §1 |
| 28 | C-3's main soundness theorem | Disproven claim | README F-004 entry |
| 29 | Atomic multi-fact commit is irreducible | Disproven claim (unconditionally; holds only under an extra assumption) | README F-003 entry |
| 30 | Crash atomicity gives durability | Disproven claim | F-010 (`atomic_not_durable`) |
| 31 | FS-16 crash semantics bear on accommodation outcomes | Unresolved question (untested, L-117) | F-031 lines 158, 193 |
| 32 | Concurrency, function arguments, reals are outside the foundation | Definition / Engineering decision (declared boundary) | C-6 FS-0 Δ-B |
| 33 | The foundation is minimal | Unresolved question (U-2; no proof) | §6 |
| 34 | The foundation accommodated round 5 without itself changing | `[[R5]]` | `[[R5]]` |
| 35 | Hyp-E (E₀ charges are implementable within constants) | Hypothesis (untested, L-8) | C-4.12 FS-12.8, L-8 |
| 36 | Cost references: maps/tables/graphs within ~1–7× in probes | Experimental result (hand plans) | README F-005 entry |
| 37 | No case is graded on an unread template; grades rest on presented templates (G-2) | Engineering decision | F-028 D-2; PROTOCOL G-2 |
| 38 | Round-4 grading was lenient (9 of 14 informal grades did not survive audit) | Empirical observation | F-031 line 220 |
| 39 | Ill-posed rate 11% overall, 38% of inventions in rounds 3–4 | Empirical observation | F-031 line 185 |
| 40 | Builder ≠ grader, checklist, audit from round 5 | Engineering decision | PROTOCOL lines 182–262 (P2) |
| 41 | No C-8; round 5 is the last round | Engineering decision (orchestrator's plan) | commitments line 46 |
| 42 | Final verdict on the question | `[[R5]]` (expected label: Informal argument over Experimental results) | `[[R5]]` |

---

## Appendix: placeholders to fill

- `[[R5-pre: …]]` must be filled at freeze time, before round 5 is disclosed: C7-Show outcome, freeze commit and hash, PREDICTION.md.
- `[[R5: …]]` must be filled after the round-5 summary, audit and decision finding exist.
- When filling, repeat the P3 notice and the isolation table unchanged. Do not describe any round-5 case as machine-checked (P3-3 item 2).
