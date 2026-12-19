# C-7-final: frozen C-6 v1 with text corrections and limitation rows (freeze text)

**Version:** C-7-final (2026-12-19). **Not frozen** until the freeze commit and tag. This text is `foundations/candidates/C-7.1.md` at commit `9d67c3b` with **Δ7-1 withdrawn** [Eng, orch., 2026-12-19; `research/agent-log.md` row 193]. C-7.md (draft 1) and C-7.1.md (draft 2) stay in the repository as history.

**Sources.** Adversarial review **R17-C7** (`research/counterexamples/R17-adversarial-review-C7.md`, `94dd8bd`). C-7.1 final check (`research/reviews/C7.1-final-check.md`). The three C7-Show grades: **C7-Show-1** (`validation/results/C7-show/V4-C12.md`, `94dd8bd`), **C7-Show-IG** (`…/V4-C12-independent.md`, `b642713`) and **C7-Show-T7b** (`…/V4-C12-T7b-grade.md`, `8f2f5e9`), plus the builder's re-presentation **T7b** (`…/V4-C12-T7b.md`, `370412c`). Amendment **P3** (`validation/amendments/P3.md`, `8e2990c`), adopted.

**Drafter's isolation.** The round-5 sealed sets were not read, listed or hashed. No file under `foundations/frozen/` and no Lean file was changed.

**Labels.** As frozen C-6 §0.R and §0.L ([Def], [Fix], [Assum], [Hyp], [IA], [Eng], [Text], [Src], [Unres], [MC-C6, as reported]), plus [Eng, orch., 2026-12-19] for an orchestrator decision of that date. **C-7-final claims no machine-checked result of its own.** `formal/lean/Quintessence/C7/Charge7.lean` and `Charge71.lean` stay in the tree as evidence about the withdrawn Δ7-1 only (FAITH7-final).

---

## 0. Status and basis

### 0.0 Frozen base, incorporated by reference [Def]

F₇ (C-7-final) is **frozen C-6 v1, amended only by the text deltas Δ7-2 to Δ7-6 and the limitation row L-148 of §1 and §7.** C-6 v1 incorporates frozen C-5.6 v1 and frozen C-4.12 v1 by reference (C-6 §0.0, lines 105–139), and those references are kept.

| Base | Tag | File |
|---|---|---|
| C-6 v1 | `freeze/C-6-v1` | `foundations/frozen/C-6-v1/C-6.md` (committed-blob SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`, per `validation/regression/C-6/PREDICTION.md` line 4) |
| through C-6 | `freeze/C-5.6-v1`, `freeze/C-4.12-v1` | as in C-6 §0.0's table |

**Incorporated unchanged:** every clause of C-6 v1, and through it of C-5.6 v1 and C-4.12 v1, **except** the following. **FS-11.2 is unchanged**: the decoder library and its charges are C-4.12's.

| Clause | Where it lives | What C-7-final does |
|---|---|---|
| §7 Limitations | C-6 §7 | adds L-141 to L-144, L-146 and L-148 |
| §0.3 ledger, row K9, last cell | C-6 line 338 | Δ7-5(b): replaces the cell (text) |
| §3.3, block A157, row RC-37, column "Change" | C-6 line 1136 | Δ7-5(c): replaces the cell (text) |
| "FA-2 or FA-2T" | C-6 lines 529, 607, 609, 656, 1363 | Δ7-6: reading at a declared granularity g, with the added assumption (Gran) |
| Deployment declaration, crash-model item | C-6 line 656 | Δ7-6: replaces the item |
| FA-2T's TornDetect | C-6 line 972 (block A94) | Δ7-6: adds a per-unit form at granularity g |
| §0.3 ledger | C-6 §0.3 | adds §0.3 of this file (carried items, including R7-1) |

C-6's reading rule (§0.R) applies to carried text: read **F₆** as **F₇**. Β₇ = Β₆ = Β₅, E₇ = E₆ = E₅, L₇ = L₆ as a logic, and the decoder charges are FS-11.2's [Def]. **Fix 96 is kept** [Eng, orch., 2026-12-19].

**Numbering.** The Δ and L ids of C-7.1 are kept. Nothing is renumbered.

| C-7.1 id | C-7-final |
|---|---|
| Δ7-1 (dense `seq` charge) | **withdrawn** (§0.4); its Lean files are not claimed |
| Δ7-2 (L-141, L-146) | kept. L-141 is reworded as unconditional (§1) |
| Δ7-3 (L-142), Δ7-4 (L-143), Δ7-5 (L-144, K9 cell, RC-37 cell), Δ7-6 ((Gran), reading, TornDetect per unit, line 656) | kept verbatim |
| L-145 (Δ7-1 unmeasured), L-147 (Δ7-1 amortised conservativity) | **withdrawn** with Δ7-1 |
| — | **L-148 (new)**: `Str` arguments read by character fail A6-w by Θ(w_H) (§7) |
| U-36, U-37 (both about Δ7-1 or decoder charges) | withdrawn; U-37's radix question is folded into the R7-1 ledger row (§0.3) |

### 0.1 Forcing standard

PROTOCOL Stage E, "Forcing standard for revised candidates" (P2), applies. Text corrections and limitation rows need no forcing.

### 0.2 Change list with forcing status

| Δ | Kind | F-031 item | Forcing | Evidence |
|---|---|---|---|---|
| Δ7-2 L-141 (observer ordered output, unconditional), L-146 (operation returns not charged) | limitation rows | R7-2; R17-C7 S1 | text | V4-C12 line 91; C-4.12 lines 1276–1286 |
| Δ7-3 L-142 multi-owner | limitation row | R7-3 | text | F-030 Q-6 |
| Δ7-4 L-143 counters | limitation row | R7-5 | text | V4-C7 §5 |
| Δ7-5 L-144, K9 cell, RC-37 cell | limitation row + 2 text corrections | R7-7; R17-C7 B1, N1 | text (reverting Fix 96: ledger, not adopted) | `regression-C6/R2-P-A5.md` lines 9, 33, 44; C-6 lines 338, 411, 1136 |
| Δ7-6 (Gran), granularity reading, per-unit TornDetect | added assumption + reading | R7-9; R17-C7 S4 | text and assumption; no verdict rests on it (L-117) | `regression-C6/SUMMARY.md` line 41; `regression-C6/R2-P-B1.md` line 42 |
| L-148 `Str` by character vs A6-w | limitation row | (Stage E recommendation of C7-Show-T7b §7) | text | C7-Show-T7b §1 (I-1) |

**Every addition is text** (a correction, a limitation row, or the deployment-declared assumption (Gran)). **No addition is forced, and none is provisional.** C-7-final adds no mechanism.

### 0.3 Carried items (not adopted)

C-6's ledger (§0.3, A5–A9) is carried, with the corrected K9 cell (Δ7-5).

| Item | What | Disposition |
|---|---|---|
| **R7-1** | Dense-position charge for `seq(pos)` (C-7.1 Δ7-1) | **ledger** (withdrawn F2; §0.4). Evidence kept for reuse: C-7.1 Δ7-1's text, `C7/Charge71.lean` (conservativity for μ = wc, OBL-7.5), and the three C7-Show grades. What would bring it back: a case whose ordered-observer bound is its **sole** miss under the strict readings, shown on a template graded independently (F2 (i), (ii)). V4-C12 cannot be that case under the strict `Str` reading (L-148). A radix charge for `sort(col)` (C-7.1 U-37) is ledger too, with no forcing case |
| R7-4 | Multi-owner relation | ledger (F3). Limitation L-142 |
| **R7-6** | Crash events in FS-14 (U-12) | **Not adopted** (ledger). **L-117 stands. Round 5 cannot test FS-16's crash kinds, commit classes, `delayed(δ)` or SC-1m inside an accommodation** |
| R7-8 | Lineage-held generations for integrity | ledger; L-122 (C-6 R-8) stands |
| R7-10, R7-11, R7-12 | U-35 / C6-G1 (b); G-5 for geometry; expected-cost bounds | protocol (P2) |
| R7-13 | Incremental FS-16 backend | construction, not done; G-6 still decides P-A2..P-A5 |
| R7-14 | Evaluator benchmark; A0–A6 checker | **met** as freeze preconditions under P3 (§3) |
| R7-15, R7-16 | K4, Δ-A1, K1, K2, K5, A2, volatile class, head-level delay; per-transaction class map | ledger, unchanged |

### 0.4 Record of the withdrawn Δ7-1 [Text]

- **Proposed.** C-7 draft 1 and C-7.1 proposed Δ7-1: `seq(pos)` would charge `‖R‖_u + |R| + 1` when the position column is a permutation of `1..n` (draft 1: `0..n−1`). It was classified **F2 provisional**, with freeze condition C7-Show.
- **Attempt 1, C7-Show-1** (`V4-C12.md`). Template T7, built and graded by the same agent, under draft 1's `0..n−1` convention. Graded "Accommodated (informal)", but the grade is not independent (its §7 caveat 1), and it rests on a write-side change, Δc, outside an output-only reading (its §6(A)). It did not show Δ7-1 as defined in C-7.1.
- **Attempt 2, C7-Show-IG** (`V4-C12-independent.md`). Independent re-grade of T7 under C-7.1: **Not accommodated (construction failure)**. T7's `Inv-Pos` conflicts with R4's `¬∃ j` limb-column check in `scale`, so columns outside `Pos` go unchecked (its §2.1). That is a construction defect, not a cost defect. **Δ7-1 not shown.**
- **Attempt 3 (final), C7-Show-T7b** (`V4-C12-T7b-grade.md`), on the builder's re-presentation T7b. Strict headline (G-2, G-13): **Not accommodated (construction failure)**, for two reasons:
  - reading I-7 (a narrow literal grammar) is not supported. T7b rejects literals that PostgreSQL accepts, which is a construction gap;
  - reading I-1 (texts as `Seq(Int)` character codes) is not supported. Under the strict `Str` reading, **A6-w fails at `insert` for every construction on C-6 or C-7.1**, by Θ(w_H). That is a foundation limit (L-148).
  
  On the lenient readings Δ7-1 would be shown (its §0), but the strict headline governs. **"Δ7-1 not shown"** (its §7).
- **Outcome.** This was the final attempt. Under PROTOCOL Stage C ("Every provisional addition has been shown, as F2 requires, or withdrawn") and Stage E (F2), **Δ7-1 is withdrawn** [Eng, orch., 2026-12-19; agent-log row 193]. Status: **withdrawn; returns to the ledger as R7-1** (§0.3). Nothing found counts against the charge itself (C7-Show-T7b §7).

### 0.5 The cause of round 4's C12, qualified [Text]

F-031 (line 100) classified V4-C12 as **FL (sole)**: the FS-11.2 `seq(pos)` decoder. The C7-Show grades qualify that.

- **Construction gaps in round 4's template:**
  - the `orderByRate` walk is Θ(n·c²·L), which is Θ(n·L) for fixed fanout c, against O(n) uniform in digits (C7-Show-1 §3.2);
  - the witnessed product breaks A6-w, the `¬∃ j` over `Pos` enumerates `Pos`, LET-CAT lexing costs Θ(ℓ log ℓ), and invalid text has no outcome (C7-Show-T7b §3, F-1, F-2, F-4, F-5, confirmed).
- **Construction gaps in T7 and T7b:** T7's `Pos`/limb-column defect (C7-Show-IG §2.1); T7b's narrow literal grammar (C7-Show-T7b §2).
- **Foundation limits:**
  - the decoder's ordering charge (L-141);
  - **independently, L-148**: under `Str` text arguments, `insert` cannot lex its literals within A6-w (C7-Show-T7b §1).
  
  So V4-C12's verdict has at least two foundation causes and several construction causes. The decoder is not its sole cause.

### 0.6 R17-C7 dispositions

Every R17-C7 finding was applied in C-7.1 (C-7.1 §0.5; confirmed by `research/reviews/C7.1-final-check.md` §2). Of those, S2, S3, S6, N4, N5 and the Δ7-1 half of N6 concerned Δ7-1, and they are **moot** with its withdrawal. B1, B2, S1, S4, S5, N1, N2 and N3 remain applied in the text kept here. The final check's nits A-1 to A-3 were applied in C-7.1 at `9d67c3b`. A-4 (L-145, L-147) is moot, because both rows are withdrawn. A-5 is applied in FAITH7-final.

---

## 1. Deltas (text)

### Δ7-2. L-141 (new) and L-146 (new) [Text; R7-2, R17-C7 S1; L-141 unconditional after the withdrawal of Δ7-1]

> | L-141 (new) | **An observer's ordered output costs Ω(n log n) in its charge.** For an S-observer, a sequence-valued return of n items decoded by `dec_q` is charged at least `‖R‖_u + n·⌈log₂(n + 1)⌉ + 1` by its decoder: FS-11.2's `seq(pos)` and `sort(col)` rows both charge that, whatever order or positions the query produced, dense or not. A sequence encoded in the query by LET-CAT pays the same order in E₅ (C-5.6 Fix 55). `nest_map` and `nest_set` carry the same charge for grouping. So an O(n) "scan in order" observer bound is graded at least log n under FS-11.2. Operation returns are not charged at all (L-146). Frozen C-4.12, C-5.6 and C-6 had no such row (V4-C12 line 91). A cheaper charge for dense positions was proposed and withdrawn (§0.4; ledger R7-1) | Def ||

> | L-146 (new) | **Operation-return decoders are not charged.** FS-12.6's `work_H` has no term for `dec_o` (C-4.12 lines 1276–1282); only `obs_H` charges a decoder (`dec_q`). An operation's ordered or grouped return is therefore charged only through its output queries. Pre-existing since C-4.12; recorded here, not changed | Def |

### Δ7-3. L-142 (new): multi-owner mutual reading [Text; R7-3]

> | L-142 (new) | **No multi-owner relation.** Two frozen extensions whose programs read each other's heads cannot be installed by separate owners (FS-6 H2/MO3, C-4.12 lines 956, 976), and FS-14 relates one template with one owner to S. Composition is accommodated only as one template with principal guards (write authority, F-030 Q-6; PROTOCOL G-14), or at client level. The strict reading of a composition item (separately registered owners that read each other) is not accommodated (F-030 Q-6; audit part 2 §6 item 1; V4-I6 §6, V4-I7 §6). FS-9.6's multi-owner statements stay [Conj]. Ledger: R7-4 | Def |

### Δ7-4. L-143 (new): integer counters under delayed classes [Text; R7-5]

> | L-143 (new) | **D8′ covers Idents only.** Under a `delayed` class, an `Int`-valued counter (a token, sequence number or version) that a client has observed can regress after a failure that discards live states. L-118 lets discarded states impose nothing, and D8′ applies only to minted Idents. A template that needs a monotone counter across failures declares that counter's component `durable`, or mints Idents instead (V4-C7 §5; audit part 1 §6 item 3). Generalising D8′ to declared monotone counters is ledger (0 verdicts) | Def |

### Δ7-5. Fix 96 kept: L-144 (new), the K9 cell and the RC-37 cell [Text; R7-7, R17-C7 B1, N1]

**(a) Added row:**

> | L-144 (new) | **Witnessed read-only operations with Θ(log n) witnesses fail A6-w.** Under Fix 96 (FS-12.5, kept), blocks that become live only to hold R's canonical output do not count in `wlive_R`. Take a state-preserving **operation** whose reference does O(log n) work but which needs Θ(log n) witness words in F₇, for example Merkle inclusion-proof generation read as an operation, as A5 lists it (`regression-C5/R2-P-A5.md` line 47). It has `wlive_R = O(1)` against `wit_H = Θ(log n)`, so its A6-w check fails. It has no witness-free route as an observer when the Θ(log n) words are not stored and need iteration within one evaluation (C-5.6 L-105). This is the P-A5 sub-item that C-6 made worse (`validation/results/regression-C6/R2-P-A5.md` lines 9, 33, 44; F-031 §4). The case outcome is unchanged, because G-6 decides P-A5 | Def |

*(Frozen C-5.6 line 1673 calls `inclusion_proof` an observer, a pre-existing inconsistency with A5's operation reading. L-144 uses the operation reading. It is not corrected here.)*

**(b) Replaced cell.** C-6 §0.3, block A7, row **K9**, column "Kept for reuse" (C-6 line 338).

Old:

> draft 2's definition and Fix 70 (withdrawn). **Replaced by a clarifying sentence** (Δ-K6) that reads frozen A6-w literally

New:

> draft 2's definition and Fix 70 (withdrawn). Replaced by the FS-12.5 resolution of Δ-K6 (**Fix 96**, C-6 §1, line 409). That resolution settles an ambiguity in frozen FS-12.5 (SQ §10 item 2), and it is **not** the literal reading (C-6 line 411). *The earlier words "a clarifying sentence … that reads frozen A6-w literally" described C-6.3's Δ-K6 clarification (`foundations/candidates/C-6.3.md` lines 107, 191), which C-6.4's Fix 96 replaced (C-6 block A14, "replaces C-6.3 Δ-K6 clarification").*

**(c) Replaced cell** (text correction; R17-C7 B1). C-6 §3.3, block A157, row RC-37, column "Change" (C-6 line 1136).

Old:

> **Not reopened**: A6-w is unchanged, and the Δ-K6 clarification is the literal reading

New:

> **Not reopened**: A6-w is unchanged. FS-12.5 is read under Fix 96 (C-6 line 409), which resolves an ambiguity and is not the literal reading (C-6 line 411); the earlier words described C-6.3's Δ-K6 clarification, replaced by C-6.4's Fix 96

[Text] The line numbers were checked against `foundations/frozen/C-6-v1/C-6.md` for this draft: line 338 is K9 (block A7), line 411 is the "**Label.**" paragraph after Fix 96, and line 1136 is RC-37 (block A157). RC-37's cell (C-6 line 1136) carried the same words; Δ7-5(c) corrects it. `grep -n literal` over frozen C-6 finds no other occurrence of the claim (it occurs at lines 338, 411 and 1136; line 1177's 'literal run count' is unrelated).

### Δ7-6. FA-2 / FA-2T at a declared granularity [Def; Assum; R7-9, R17-C7 S4, N2]

**Added after block A94** (FA-2T and TornDetect, C-6 lines 968–973):

> **(Gran) Write granularity [Assum; C-7.1 Δ7-6; added assumption].** Each deployment declares a **write granularity g** for its crash model, with **sector ≤ g ≤ one block**: g is a whole number of the device's sectors and divides the block size. The default is g = one block. A deployment may not declare atomic units larger than one block. This is a new assumption that the deployment states and is responsible for. It is not a consequence of FA-2 or FA-2T.
>
> **Reading of "FA-2 or FA-2T" [Def; C-7.1 Δ7-6].** Wherever C-6 says "FA-2 or FA-2T" (lines 529, 607, 609, 656, 1363), the declared crash model is one of them **at the declared granularity g**. At granularity g, a pending block write is the list of its g-unit writes, each an FA-2 (or FA-2T) pending write.
> - **TornDetect at granularity g** [Assum; a per-unit form of Fix 95]: every torn landing of a g-unit leaves content that the backend's per-unit check rejects. For g = one block this is C-6's TornDetect (line 972).
> - **Proof scope.** A backend proved at granularity g covers a deployment declared at granularity g′ only if g divides g′. In particular, a block-granular proof (the Lean crash models `CrashSubset` and `fmTorn` are per block) does **not** cover a deployment declared at sector granularity.
> - Round 2's per-sector tearing (`regression-C6/SUMMARY.md` line 41) is FA-2 at sector granularity.

**Replaced item**, deployment declaration (C-6 line 656). Old: "its crash model (FA-2 or FA-2T) and its corruption model, if any (Δ-P5);". New: "its crash model (FA-2 or FA-2T) at a granularity g satisfying (Gran), and its corruption model, if any (Δ-P5);".

No verdict rests on Δ7-6. L-117 stands, so no accommodation grade can use FS-16's crash models.

---


---

## 3. Freeze conditions

| Id | Condition | State |
|---|---|---|
| Forcing | A forcing status for every addition; every provisional addition shown or withdrawn | **met**: every addition is text (§0.2). Δ7-1, the only provisional addition, is **withdrawn** (§0.4). Nothing provisional remains |
| C7-Rev | Adversarial review, findings recorded | **met**: R17-C7 (all findings applied, C-7.1 §0.5) and the C-7.1 final check (`research/reviews/C7.1-final-check.md`; nits A-1 to A-3 applied, A-4 moot, A-5 applied in FAITH7-final) |
| C7-FT | Faithfulness table, `check_table.py --strict` exit 0 | `formal/lean/Quintessence/C7/FAITH7-final.md`: inherited C-6 rows and NOT-MODELLED text rows only; exit 0 (FAITH7-final §Check). C-7-final cites no Lean name |
| C7-Lean | Lean formalisation of the core definitions | inherited: the C6 model and FAITH6, since C-7-final adds no mechanism |
| C7-Pre | Pre-registration committed no later than the freeze commit | `validation/regression/C-7/PREDICTION.md` (final text; the blob SHA-256 line is filled at freeze) |
| C7-Bench | Evaluator benchmark | **met** (P3-4): the candidate's-evaluator route, with `evalQE6_eq_evalQ6` and `Bench/BENCH.md` at `60f9753`. The 3026 MB direct-reference run is a supplementary cross-check, not the benchmark |
| C7-A06 | A0–A6 checker, output recorded | **met under P3** (`validation/amendments/P3.md`, `8e2990c`). The checker (`Checker/CHECKER.md`, `94dd8bd`) falls short of P2-2 read strictly. The shortfall is named in P3-2 (items 1–9). **Under P3-3 item 1, no round-5 case may be graded "Accommodated (machine-checked)"**, and that sentence and the shortfall must be repeated wherever round-5 results are reported |

---

## 7. Limitations (additions)

The additions are L-141 to L-144 and L-146 (§1), and the following row:

> | L-148 (new) | **A `Str` argument whose characters a template must inspect fails A6-w by Θ(w_H).** Β₅ has no substring, `Str → Int` or `Int → Str` (C-5.6 L-12), and an observer has no witness (C-5.6 L-105). So an operation that must read the characters of a `Str` argument (to lex a literal, for example) can do it only through a witness that splits the text into pieces, each interpreted through a static table. A static table has constant size, so the pieces have bounded length, and the witness is Ω(ℓ) cells for a text of ℓ characters. A6-w's budget is linear in the packed argument size (C-4.12 L-27), here `1 + ⌊8ℓ/w_H⌋` cells, plus `wlive_R`, which is Θ(ℓ/w_H) for a reference that stores the text. So the witness exceeds the budget by Θ(w_H). Because `w_H` grows with the run (`w_ρ ≥ log₂ T_R`; C-4.12 L-14), no fixed A6-w constant suffices, and G-5 forbids one template per word size. Passing the text as `Seq(Int)` character codes avoids the bound only by inflating the argument Θ(w_H)-fold, and the case text must support that reading (G-13). Evidence: V4-C12, C7-Show-T7b §1 (reading I-1), confirming T7b's F-3 | Def (consequence of C-5.6 L-12, L-105 and C-4.12 L-14, L-27) [IA] |

[Text] Citations checked for this text: C-5.6 L-12 (amended) is frozen C-5.6 line 1733, and L-105 is line 1736. C-4.12 L-14 ("`w_ρ` grows with `T_R`") is frozen C-4.12 line 2622, and L-27 ("The witness cap is linear in argument size") is line 2635. A6-w's budget `c·(cells(ā) + wlive_R + 1)` is C-4.12 line 1349, as cited by C7-Show-T7b.

**Withdrawn:** L-145 and L-147 of C-7.1 (both about Δ7-1).

Every limitation of C-6, and through it of C-5.6 and C-4.12, applies unchanged. In particular, **L-117 stands** (R7-6 not adopted), and so do L-136, L-137 and L-140.

---

## 8. Unresolved questions

C-6's U-1 to U-35 stay as C-6 records them. C-7.1's U-36 and U-37 are withdrawn with Δ7-1 (§0.0, numbering table).
