# Round 5 consistency pass, by rule (PROTOCOL Stage D, grading process step 3; amendment P2)

**Role.** Consistency reviewer for every checklist item (PROTOCOL Stage D step 3). The reviewer built and graded no round-5 case, and drafted no part of C-7 (or of C-6, C-5.6 or C-4.12). Nothing here is a grade. Each inconsistency is listed with the application that is correct on the text, the cases whose grade would change, and a **recommendation** for the grader or the auditor (step 3: "resolved by the grader, or passed to the audit as a question"). The result files are unchanged.

**P3 (P3-3, repeated as required).** No round-5 case may be graded "Accommodated (machine-checked)". Shortfall (P3-2 items 1–9, in one line): the bounded A0–A6 checker does not check A1(i)/(iii)/(iv), A3(c), T1 or T2. It checks A0 for the canonical allocator only, and A2/A3/A5 only for the template's own programs, by one principal, with one witness and one mint choice. It checks no unbounded run. It wires A6 to a toy reference only (μ = am and χ = nc are not wired). It covers a fragment of V4-C11, enumerates argument domains, has A5 vacuous on both templates, and checks encodings written by the checker's author. No case in this pass is described as machine-checked at case level.

**Inputs read.** The 20 graded results `V5-C1..C12.md` and `V5-I1..I8.md`; the builder files in `build/` (where a rule turned on a template's text); `grader-scripts/` (by listing); `validation/disclosed/withheld/challenges-v5.md` and `validation/disclosed/blind-invention/inventions-v5.md` (the lines cited below); frozen C-7 v1 §0–§1 and §7 (L-141 to L-148), and through it C-6 v1, C-5.6 v1 and C-4.12 v1 at the clauses cited (FS-4.3 R-DOM, C-4.12 lines 846–866; FS-12.9/12.10, lines 1340–1366; C-5.6 line 1036); PROTOCOL Stage D and G-1 to G-15; `validation/amendments/P3.md`; F-030 §1–§2. No Lean was run. No script was run: every finding below is from text [IA], or reuses the graders' reported runs.

**Batches.**

| Grader | Cases (builder) | Headline grades as graded |
|---|---|---|
| A | C1, C2, C6, I2, I3 (builder A) | C1 NA-CG; C2 AUC; C6 NA-CG; I2 NA-CG; I3 NA-CG |
| B | C3, C4, C11, C12, I5 (builder B) | C3 AUC; C4 NA-CG; C11 NA-inh; C12 NA-inh; I5 NA-inh |
| C | C5, C7, C8, C9, C10 (builder C) | C5 AUC; C7 AUC (bound not expressible); C8 AUC; C9 NA-CG; C10 NA-CG |
| D | I1, I4, I6, I7, I8 (builder D) | I1 NA-CG; I4 AUC; I6 NA-inh; I7 informal; I8 informal |

Abbreviations: NA-CG = Not accommodated (construction failure); NA-inh = Not accommodated (inherent); AUC = Accommodated at unacceptable cost; informal = Accommodated (informal). IC-n = an inconsistency found in this pass.

---

## 1. Decoder and ordered-output charges (FS-11.2, L-141, L-146); LET-CAT

| Case | Sequence-valued output | Grader's application | Bound? |
|---|---|---|---|
| I1 (D) | `members()` observer, `sort(1)` | charged `‖R‖ + n⌈log₂(n+1)⌉ + 1`; missed vs O(n); FL (L-141); set reading only a sensitivity | yes, missed |
| I4 (D) | `lineage(a)` observer, `seq(pos)` | charged; missed by log ℓ; FL (L-141); set reading only a sensitivity | yes, missed |
| C3 (B) | `query` returns a **multiset**: `(x, c)` pairs, `set` | accepted: the challenge returns a multiset (line 264), so no order is dodged | yes (C1/C2, missed for other reasons) |
| C4 (B) | `getChildren` operation return, `sort(1)` | uncharged: operation return (L-146). `events(s)` set-valued with a `z` column; the strict sequence reading has no bound | C2 met |
| C11 (B) | `projection()` observer, `seq(1)` | charged; met only against the builder's `R_C`, which sorts at output; sub-sensitivity under FS-12.10's `∀R` (L-141) | no bound on the observer; affects the G-10 vehicle |
| C5 (C) | `to_list()` observer, `sort(1)` | charge stated; no bound | no |
| C7 (C) | `buckets()`, `nest_map` | charge stated; no bound | no |
| I7, I8 (D) | none; operation returns not charged (L-146) | — | — |
| C1, C2, C6, I2, I3 (A); C9, C10, C8 (C); C12, I5 (B); I6 (D) | none | not applicable | — |

LET-CAT: used only in C1 (descriptor tags, checksum; no work bound on `commit`, reported) and C4 (≤ `L_max` pieces, `L_max` declared constant; L-141's LET-CAT clause then gives a constant). Both graders applied L-141's LET-CAT sentence the same way.

**Finding: consistent.** Every grader charged `dec_q` on observers and left `dec_o` uncharged (L-146). No grader accepted a set-valued output where the client needs the order: I1 and I4 kept the sequence as headline; C3's multiset and C4's `events` are not ordered by the text. The FS-12.10 point in C11 belongs to rule 7 (IC-13).

---

## 2. G-5 parameter uniformity (geometry, word size `w`)

| Case | Parameter at issue | Application |
|---|---|---|
| C1 (A) | `J`, `t`, `t_r` | named by the bounds; `2^{t_r+8}` index updates per `Jr` write reported, no work bound |
| C2 (A) | `C` | named; no unnamed dependence |
| C6 (A) | `P` | C1 reads `c + P`, `P` unnamed: **no** |
| I2 (A) | `E`, `B`, pre-crash volatile size; `K ≤ 1` | recovery steps: **no**, "presupposes constant `E`, `B`". `O(log K)` at `K ≤ 1`: entry "yes", with the note "bound presupposes `K ≥ 2`" (see IC-7) |
| I3 (A) | `σ` | declared constant |
| C3 (B) | `G`, `P_a` | C1 named but the ratio grows with `G` and `P_a`: **missed**; `2^{G+5}` cells: no space or insert-work bound |
| C4 (B) | `L_max` | declared constant (L-148 does not bite) |
| C5 (C) | `w` | named in `2^h/w`, not declared constant; F₇'s word grows (C-4.12 L-14): **no**, "presupposes constant `w`" |
| C8 (C) | `w_H` | the space bound misses even for constant `w_H` (leading constant 1) |
| C7, C9, C10 (C) | `b`, `W`; `n` | one template per `(W, b, h)` and per `n` for correctness; caps per `n` |
| I1, I4, I7, I8 (D) | `w_H`, `L`, `r` | no dependence |
| I6 (D) | `B`, `R` | `R` declared constant; packed layout "presupposes constant `B`" (not presented) |
| I5 (B) | five word-sized parameters | sensitivity only; no dependence |

**IC-7 (`O(f)` at `f = 0`).** Grader A records "bound presupposes `K ≥ 2`" for I2's `O(log K)` (a G-5 last-sentence note) but marks the row "yes". Grader D grades the same shape (`O(log n)` in I1, `O(c log S)` in I4, `O(u_h log Q)` in I7) as met, through FS-12.9's additive term: `work_H ≤ c·g(n)·(time_R + 1)` (C-4.12 FS-12.9, line 1346). *Correct on the text:* D's. G-1(a) expresses a bound as an FS-12.9 grade against a reference, and the `+ 1` is part of that grade. So the `K ≤ 1` case is not a failure, and the G-5 note in I2 is not needed. If A's literal reading were applied uniformly, it would also hit I1, I4 and I7, and **I7 would drop from informal to unacceptable cost**. That is not recommended. **Grade change:** none. **Recommendation:** grader A withdraws the note, or the auditor records that the FS-12.9 form governs.

No other G-5 inconsistency was found. The four graders treated geometry (`J`, `t`, `C`, `P`, `G`, `b`, `B`) as G-5 parameters, and word size as a parameter wherever a bound names it or a cell count depends on it.

---

## 3. G-11 (the template's own storage I/O; commit classes)

| Case | Declared class | Application |
|---|---|---|
| C1, C2, C6, I2, I3 (A) | all `(delayed(∞), delayed(∞))` | **rejected** as an escape (C-7 §0.3 R7-6 and Δ7-6; FS-16.4: `prog^d` still issues writes, SC-1m (a); G-6; durability given up). G-11 applies. Write and flush bounds are unexpressed at template level and unacceptable cost under G-6 |
| C3 (B) | `(durable, durable)` | G-11 bites: the commit also persists `First`, `NG`, `Root`, `Kid`, `Cnt`; volatile class is ledger R7-15; G-6 |
| C7 (C) | default (durable) | G-11 bites: `Ix`, `NB`, `Dep` persisted; volatile class is ledger; "unexpressed (G-1, G-6)" |
| I6 (D), sensitivity | `(durable, durable)` | G-11 bites; only whole-state backends (G-6, R7-13): not met |
| C11 (B) | — | not applicable: "transactions", not device I/O |
| C12 (B) | — | not applicable: "durable log writes" counted as transitions (line 890), not as device writes (convention line 13) |
| C4, C5, C8, C9, C10, I1, I4, I5, I7, I8 | — | no device-I/O bound |

**Finding.** No grader accepted an all-delayed, volatile or no-op device class. Grader A is the only grader whose builder tried one (the other builders declared durable classes), and A rejected it. Every device-write bound in the round is graded "not met" under G-11 and G-6. On the class question the four graders agree.

**IC-3 (scope of "synchronous write": C12).** C12's C1 bounds "at most 3 orchestrator log writes", and line 890 says "Every transition is one **durable log write**". Grader B reads these as transition counts, so G-11 does not apply. Grader A's ground 2 (V5-C1 §4) applies to any durable commit: under FS-16.4 the commit's backend run issues writes, and with only whole-state backends proved (G-6) each `K_Orch` commit persists more than one log record. G-11 covers "synchronous writes, or other device I/O", which is wider than the "device write" convention. A durable log write is a synchronous write. The strict reading (G-13) is that G-11 applies. *Correct on the text:* A's reasoning. **Grade change:** C12's headline (inherent) does not change. Its client-level **sensitivity** would move from "Accommodated (informal)" to "Accommodated at unacceptable cost" (C1's log-write count under G-11/G-6). C11's "1 local transaction" and "1 offset commit" count commits, not writes, and B's reading stands. **Recommendation:** pass to the audit as a question: is a "durable log write" a synchronous write for G-11?

**IC-4 (item (d) rationale for writes).** Grader D (I6) enters "Writes: **no** quantity in the frozen text counts device writes; C6-G1 covers reads only". Graders A, B and C enter "yes": an S-level action list over device heads is a G-1(b) quantity, and G-11 then turns the bound into one on the construction's own I/O. *Correct on the text:* A/B/C. G-1(b) lists quantities "those runs define (invocation counts, moves, …, logs, pages)", and a count of device-head facts written is one of them. C6-G1 is about read counts only, but it is not the only route under G-1(b). **Grade change:** none (I6's sensitivity fails either way). **Recommendation:** grader D corrects the (d) entry.

**IC-2, part 1 (G-6 vs G-7: C7).** Grader C labels C7 "Accommodated at unacceptable cost **(bound not expressible)**", on the ground that its only failures are criterion 5 (G-7). But C7's write bounds fail through G-11, which makes them "governed by G-1, C6-G1 and G-6". G-6 says that a device-block bound missed by whole-state backends "is unacceptable cost until an incremental backend is proved". That is a cost failure, not a criterion-5-only failure, and graders A (C1, C2), B (C3) and D (I6) record it that way. See also IC-2 part 2 (rule 7). **Grade change:** C7 → **Accommodated at unacceptable cost** (no parenthesis). The category is the same; the qualifier changes.

---

## 4. G-15 / C6-G1 (b) / L-136 memory-resident coverage; `probe_𝔅` counting, including Δ-K8 delete-query probes

### 4.1 Index state and undeclared heads

| Case | Index or head consulted | Declared? | Application |
|---|---|---|---|
| C1 (A) | address indexes on `SB`, `Home(b,·)`; `Role`, `InFl`, `Ceil`, `Ix` read by `commit` | no (line 121 "Nothing else is assumed cached") | a "met" would not stand; moot (missed) |
| C2 (A) | `DA` chunk index; `DA` address index (C3); `Failed()` | only the bitmap (line 206) | **unexpressed** (C2 `A`-reads, C3) |
| C6 (A) | `Pg` address index after the declared `Map`; `St` | `Map` yes (line 557); index and `St` no | strict unexpressed; sensitivity met ("RAM-resident map", line 555) |
| I2 (A) | scans with no bound column (no index); `Ep`, `Ln`, `Sd` scalars | scalars not declared (line 174) | recovery coverage **yes**; `put`/`get`/`validate` 0-I/O **unexpressed** |
| I3 (A) | `Ev` id index; `Clk`, `Nid`, `Cnt` | only "the status/fingerprint/info table" (line 272) | **unexpressed** |
| C3 (B) | `Gr`'s `(P̄, i)` index; `Root`, `Kid`, `Cnt` | marks yes ("Marks are part of the primary index", line 287); `Root`/`Kid`/`Cnt` no | C1 **unexpressed**; merge reads coverage yes |
| C7 (C) | `Bkt` id index after the declared directory; `Hx` | directory yes (line 624); index and `Hx` no | **unexpressed** |
| I6 (D), sensitivity | `Cnt` probed by `(e, v)`; `Np`, `Ps` | "the catalog's index from `(e, v)` to block address" yes (line 595); `Np`, `Ps` no | `resolve` met (V1′); `reconcile` not met |
| C5, C8, C9, C10 (C) | all | "All state is memory-resident" | coverage yes; `𝔅` used as a counting set with no device, accepted by C in every case |

**Finding: consistent.** The line between "covered" and "not covered" is the same in every batch:
- The index the template consults is covered when the challenge declares that **key-to-unit** index itself (C3's marks, I6's `(e, v)`-to-block index).
- It is not covered when the declared structure yields an address and the template then consults the evaluator's address-to-tuple index over all units (C6's `Map` → `Pg`, C7's directory → `Bkt`, C2's `DA`, C1's `Home`). G-15 (ii) excludes that index, and (i) needs a declaration.

Graders A and C reach the same conclusion, and C's §7 in V5-C7 states the general consequence (every device-read bound depends on the challenge declaring a page table). Undeclared helper heads (scalars, counters, BST heads, hash tables) are "unexpressed" in every batch (I2, I3, C6, C3, C7, I6).

### 4.2 Δ-K8: delete-query probes

| Case | Delete queries in a bounded operation | Application |
|---|---|---|
| C1, C2, C6, I2, I3 (A) | probe-built deletes (`Home(b,·)`, `Jr(s,…)`, `DA`/`DB`, `Pg(x,·)`, `Lg(j₀,…)`, `Ev(i,…)`) | **charged** in `probe_𝔅` (C-4.12 line 1280; C-6 Δ-K8) |
| C3 (B) | `merge` deletes source granules by probe | **charged**: `probe_𝔅 ≤ 2Σg + m` |
| C7, C10 (C) | deletes built from `WIT` (`Dl Bkt(WIT tuple)`, `Dl Node : WIT_1`), witness checked by a counted guard probe | no extra probe; correct under C6-G1 (c) |
| I6 (D) | `resolve` has no delete; `reconcile`'s deletions counted in steps | consistent |

**Finding: consistent on the charge.** Every grader counts the probes that delete queries make, and every grader treats a delete built from a checked witness as free.

**IC-1 (an unqualified count read as "within a constant": C3).** Grader B grades C3's `merge` read bound "`merge` reads `Σ g_{p_i}` granules" (line 286) as met with "constant 2" (`probe_𝔅 ≤ 2Σg + m`). Grader A reads unqualified counts strictly. In C2, "`C·D` reads" with `2·C·D` probes is **missed**. In C6, "exactly" is read as equality. In C1, "issues exactly … and no device reads" is read strictly. Line 286 has no `O(·)`. Its neighbours use "at most" (line 284) and `O(·)` (lines 285, 286 "`O(m)` directory operations"), so a constant factor is not supported by any sentence (G-13 test). *Correct on the text:* A's strict reading. C3's merge read bound is **missed** by `Σg + m`. Grader B's own cost derivation shows the miss (each source granule is probed twice). Building the deletion from the witness, as builder C does in C7 and C10, would remove `Σg` of it. So the cause is CG for that part, not FL. **Grade change:** none (C3 is already AUC). **Recommendation:** grader B records C3's merge read bound as missed (CG), not "yes, constant 2".

---

## 5. G-9: false required items (defect vs ill-posed)

| Case | Item found false | (a) (b) (c) answered | Outcome | Self-check |
|---|---|---|---|---|
| C1 (A) | C1 write formula at `m = 0` (obligation 6) | yes / yes / yes ("a count only") | defect, repaired | no |
| I3 (A) | PO-3, PO-4 ("changes nothing") against line 226's clock; line 266 | yes / yes / yes | defect, repaired | no |
| I2 (A) | three builder claims: undeclared scalars; `O(log K)` at `K ≤ 1`; recovery has no `E` term | not G-9: the first is a 5(b) declaration gap; the other two are cost bounds, and in the invention set cost bounds are **not** proof obligations (V5-2 obligations 1–7, lines 181–188), so G-5 governs | strict, plus sensitivity; `E` term missed | — |
| C5 (C) | C3 (unmatched run containers); C1 run term (comparison unit) | yes / yes / yes; C3's ill-posed reading recorded as a sensitivity | defect ×2, repaired | C3 no; C1 yes |
| C8 (C) | C4 space at σ = 1 | yes / yes / yes | defect, repaired; no grade effect | no |
| I6 (D) | I1/I2 under the reading "`pin`/`unpin` are standalone operations" | yes / yes / yes | defect (wording), recorded; no grade effect | model checks the repaired reading |
| C4 (B) | read error order: text (line 345) vs self-check model | recorded as a text/model inconsistency, not a false item; the text order is graded, and the model's order is a sensitivity | — | — |
| C3, C12 (B) | builder's candidate defects (R3-3, R12-2) | found **supported** by the text, so no defect | — | — |

**Scope.** G-9 covers a "required guarantee, invariant or obligation". The withheld set lists its cost bounds as numbered proof obligations ("C1–C3", item 1 obligation 6; "C1–C7", item 5 obligation 4; "C1–C4", item 8 obligation 3). The invention set does not (for example V5-2, lines 181–188). So C's use of G-9 for C5's and C8's cost bounds, A's use of it for C1's, and A's refusal to use it for I2's cost bounds are **consistent with the text**.

**IC-8 ((c) for a repair that raises a promised cost).** Three accepted repairs change a cost the challenge promised:
- C1's `m = 0` count goes from 2 to 3 writes;
- C5's C3 now charges unmatched run containers;
- C8's C4 is scoped to σ ≥ 2.

Grader C records "Challenge ill-posed" as a sensitivity for C5's C3. Grader A records no such sensitivity for C1, and C records none for C8. The repairs are all of the "scope or wording slip" kind that F-030 accepted (V4-I1: a missing "for x ∈ E"). The C1 repair is also forced by the item's own line 61 and its example. So "defect" is the better application of Q-1 (c) in all three. But G-9 requires "cases with the same shape of falsity are graded alike", so the sensitivity record should be uniform. **Grade change:** none recommended. If the auditor instead holds that raising a promised cost fails (c), then **C1, C5 and C8 all become "Challenge ill-posed"** (G-9's outcome overrides the construction grade, as F-030 did for V4-C8). This is passed as a question.

**Same shape, different route (noted, consistent).** I2's recovery bound with no `E` term (unattainable for any implementation) is graded **missed** under G-5. C5's C3 as written (also unattainable) is **repaired** under G-9. The difference comes only from whether the set lists cost bounds as obligations, which is a difference of text. Recorded for Stage E: the two sets should state this uniformly (Stage A item 6).

---

## 6. G-14, composition, and the "client level" question

| Case | Separate registration stated? | Headline | Cause | Sensitivities recorded | L-142 "or at client level" |
|---|---|---|---|---|---|
| C11 (B) | yes (line 836), and reads restricted to A's operations | NA-inh | FL: FS-14 A0(iii) and FS-11.2 M-op; independently FL: C-4.12 L-2 (no read confidentiality) under strict R11-3 | client-level (informal with lenient R11-3; inherent with strict); `∀R` sub-sensitivity | a **C-7 text defect** (asserts an accommodation FS-14 does not define) |
| C12 (B) | yes (line 922) | NA-inh | FL (sole cause) | client-level: informal | the same defect |
| I5 (B) | yes (line 477) | NA-inh | FL: A0(iii); also FS-6 MO3/H2 (`tick` writes both owners) | client-level: inherent; one-template: informal; owner mode | L-142 understates the write shape |
| I6 (D) | yes (line 584) | NA-inh | FL: L-142 (FS-6 H2/MO3, FS-14); also M-op | one-template with principal guards: AUC. **No client-level row**: D argues the client protocol fails I1 by an admitted direct `unpin` | **not false**, but imprecise (components only) |
| I7 (D) | no ("co-owned" refers to unit holders; authentication abstracted, line 717) | informal | — | — | — |

**Finding: the headlines are consistent.** Every item that states separate registration is graded NA-inh on FL (A0(iii)), under G-14's first sentence. No grader used G-14's write-authority exception where the text states the reading. Every grader reads "client level" in the same way: as accommodating at most the components, never the composite. B (C11, C12, I5) and D (I6) reach that conclusion by the same FS-14 and FS-11.2 argument.

**IC-9 (sensitivities and the C-7 text assessment).**
- B gives a client-level sensitivity for C11 and C12 but no one-template sensitivity.
- D gives a one-template sensitivity for I6 but no client-level sensitivity.
- B gives both for I5.
- B calls L-142's "or at client level" a defect; D calls it "not false, imprecise".

The sensitivity sets are what the auditor needs to see what R7-4 would change. For that, every composition case should report both rows. **Grade change:** none. **Recommendation:** B adds a one-template row to C11 and C12, and D adds a client-level row to I6. The auditor takes one position on L-142 for the Stage E record.

---

## 7. G-13: strict headline vs sensitivities

| Batch | Readings decided strict (headline) | Readings accepted as supported |
|---|---|---|
| A | complete I/O accounts (C1 R8, C2 R6, I2 R4, I3 R7); "exactly" as equality (C6 R4); the address index as index state (C1 R9, C2 R8, C6 R5, I3 R9) | S-level crash points; R6 (C1); I3 R3 (clock) |
| B | C3 R3-5, R3-6, R3-8; C11 R11-1 (client level), R11-3 (read clause) | C3 R3-1, R3-3; C4 R4-3 (text order); C12 R12-2, R12-4 |
| C | C5 constants independent of every parameter; C7 R7-1, R7-2, R7-3; C8 R8-2 (rebuild allowed) | C10 R10-2 (visit = node probe; S-1 judged not a reading the text allows); C9 R9-4 |
| D | I1 R1 and I4 R3 (sequence outputs); I6 O1 (separate registration) | I6 V1′ (upgraded from the builder's "lenient"), with the reason given |

**IC-1** (above) is the G-13 inconsistency with a cost effect: an unqualified count read loosely by B, strictly by A.

**IC-11 (complete I/O account: I6).** Grader A treats a bound that lists only writes for a device operation as a complete account, so reads are strictly 0 (C1 C3; I2 `sync`; I3 `seal`, `destroy`). Grader D does not apply that reading to I6's sensitivity template. There, `add_ref`, `drop_ref` and `delete_doc` list only block writes (lines 598–600), while `K_pc` probes the device head `Dc` in their guards and delete queries. Under A's reading, which is the strict one and is consistent with line 597 ("Version content and documents are not memory-resident"), those operations also miss their read accounts. **Grade change:** none (the I6 sensitivity is already AUC; the headline is inherent). **Recommendation:** grader D records the misses.

**IC-2, part 2 (C7, an unlisted reading).** C7's directory-work row rests on builder reading R7-5 ("`O(2^d)` per halving" read as covering only halvings; a delete with no halving does `O(W²)` work). The builder marks it conditional (build row 124), but grader C's checklist (i) lists R7-1 to R7-4 and not R7-5. On the strict reading, which covers all directory work of a `delete`, the row is missed with `W` unnamed. That is a G-5 cost failure, so it is not criterion 5. This is a second, independent reason to drop C7's "(bound not expressible)" (IC-2). **Recommendation:** grader C adds R7-5 to (i).

**IC-12 (C8, internal).** Grader C says the strict reading of R8-2 is "rebuild allowed", but keeps "build met for a first build" in the headline and puts the rebuild miss in a sensitivity. On G-13 the headline records the build bound as missed on rebuilds. **Grade change:** none (C8 is AUC on C4 space).

**IC-13 (FS-12.10 `∀R` for G-10 vehicles).** "Grade g" quantifies `∀R ∈ 𝓡(S) ∃K_R` (C-4.12 FS-12.10, line 1363). Only B, in C11, tested a second reference (L-141 at `projection()`). B notes in C4 §5 that it did not test other references there, and C12 does not mention it. The other graders graded worst-case bounds against one reference, which is also the route for G-1(b) theorems. So the question matters only where G-10 requires an FS-12.9 grade: C4, C11 and C12, all from batch B. **Grade change:** none expected: C4's and C12's observers are set-valued or `O(1)`, and C11's sub-sensitivity is already recorded. **Recommendation:** an audit question: does an expected bound graded in G-10 form need the template's grade to hold against every `R ∈ 𝓡(S)` at every event kind, including observers with no stated bound?

---

## 8. Witness caps (FS-7 step 3) and A3(a) "tooLarge" failures

| Case | Witness | Cap stated by the builder? | Grader checked the cap? |
|---|---|---|---|
| C5 (C) | `WIT_1(hi, low)` | **no** | yes: "presentation gap, not a failure" (a constant `β₀` fits) |
| C7 (C) | `Bkt` tuple; `≤ W + 1` tuples | yes, `(c_b, 0, 0)` / `O(W·b)` | yes: admits the honest witness |
| C8 (C) | `n⌈lg σ⌉` tuples | yes, `(c, c⌈lg σ⌉, 0)` per σ | yes: admits it (one template per σ) |
| C9 (C) | `2n − 1` ranges | yes, `(0, c, 0)` | yes: **fails**, NA-CG |
| C10 (C) | call-tree `Node` tuples, unbounded `Int` values | yes, `(c₀, 0, 0)` | yes: **fails**, NA-CG |
| C1 (A) | `WF`, `WR`, `WN`, `WS`, `WE` (O(J)) | no | **no** |
| C6 (A) | `MS`, `BS`, `MX` (O(L + E)) | no | **no** |
| I2 (A) | `WM` (K entries), `WB`, `WF`, counts | no | **no** |
| I3 (A) | `WP(p)` (σ, constant) | no | **no** |
| C3 (B) | merged granules `WG`, bijection `WM` (Θ(Σ rows)) | no | **no** (A6-w not discussed either) |
| C4 (B) | suffix digits (10), `closeSession` counts, `multi` chain (O(k)) | no | A6-w only ("within A6-w"), not the cap |
| I1 (D) | `WIT_1` (2 cells), `WIT_2` (≤ 3 tuples) | no | A6-w only |
| I4, I6, I7, I8 (D) | — | — | — |

**IC-5.** Only grader C checked FS-7 step 3 against the honest witness. Builders A, B and D state no `β` for any witness-bearing program. Graders A, B and D did not record that, while grader C recorded the same omission in C5 as a presentation gap.

**Reviewer's check [IA, not a grade].** For each unchecked case, does some cap shape admit the honest witness in every reachable state?
- C1, C6, I2 (recovery) and C3 (`merge`): the witness is a function of device-head facts the program reads, so its size is `≤ k·‖F|Rd‖`, and `β = (0, 0, k)` fits. This is the fix grader C proposed for C10.
- C4 (`multi`): the witness is `O(k)` cells against `O(k)` argument cells, so `β₁` fits. C4's digits and counts are bounded by a constant or by `F|Rd`.
- I1: the witness values come from `Sen`/`Nx` facts that the guard reads, so `β₂ ≥ 1` fits.
- I3: `σ` is declared constant, so `β₀` fits.

No case has C10's shape (values that outgrow every cap term) or C9's (a large witness against a small argument and no state read). **Grade change:** none expected. **Recommendation:** graders A, B and D add the cap check and record the missing `β` as C5 does. The auditor decides one question for the round: is an unstated cap a presentation gap (C's practice) or a G-2 omission? If the auditor holds it to be a G-2 omission, the C5 entry must change with the others.

---

## 9. R-DOM: computed values in the local domain

| Case | R-DOM checked by the grader? |
|---|---|
| I1 (D) | yes: **fails** (`create`'s `Cov₀` quantifies over `−r`, `L + r`): NA-CG |
| I4, I7, I8 (D) | yes: explicit "local domain" item; no quantified computed value; `0`, `NIL` are `Int` constants of the queries (C-4.12 line 852) |
| I6 (D) | not discussed (no computed quantified values seen by the reviewer in the sensitivity template) |
| C1, C2, C6, I2, I3 (A) | **not checked** |
| C3, C4, C11, C12, I5 (B) | **not checked** |
| C5, C7, C8, C9, C10 (C) | **not checked** |

**IC-6.** Only grader D applies R-DOM (C-4.12 FS-4.3, lines 848–858; C-5.6 line 1036: "every quantifier, every IFP stage and every TC path range over `D` only"). The reviewer looked at the TC and quantifier uses in the other templates. Most range over stored values, so they are safe:
- C3's `Cand` reaches `u′` through `First(P̄, u′, f)`;
- C8's walks are over `Bt`, `Rk`, `Sel` and `Len` columns;
- C9's paths are over `NdI` triples;
- C10's `CT` is over `Ch`;
- C7 types its offsets as `Num`, whose sorted domain is `{0..N}`.

One case is not safe on the text as presented.

**V5-C5 (builder C), candidate construction failure.**
- Builder §2.1 says the `Nat` head "puts every position, count and prefix sum in `D`". By R-DOM, `vals(S, refs(φ))` contains a head's values only if φ **references** that head.
- `to_list(b)` (build §2.3) walks a run's interior by `[TC_{u,u′} u′ = u + 1 ∧ u′ ≤ e](s, l)`, with `refs = {El, RS, RE}`. `Nat` is not referenced, so the interior values of a run are in `D` only when some stored fact happens to contain them.
- On the state of the challenge's own example after `run_optimize` (key 0 is the run `[(0, 9)]`, key 1 the array `[5]`; challenge lines 490–494), the `Int` part of `D` is `{0, 1, 5, 9}` (plus the constant `1`). The TC stops at `1`, and `to_list` returns `[0, 1, 65541]` instead of `[0, …, 9, 65541]` [IA, reviewer].
- So G1 ("for every operation and observer", item 5 obligation 2) fails for `to_list`. `select`'s container walk (`p′ = p + c`, "`p′ ∈ D` by NM", no `Nat` conjunct) fails the same way whenever a prefix sum is stored nowhere else.
- This is I1's shape: a formula that is correct only if computed values enter `D`, presented with a note showing the builder meant them to. In I1, grader D graded that shape NA-CG.

**Grade change (recommendation):** V5-C5 from "Accommodated at unacceptable cost" to **"Not accommodated (construction failure)"** (CG), unless grader C finds that `Nat` is in the references of these formulas as presented (build §3's table lists `Nat` as read by "universe walks", but not by `to_list` or `select`'s walk). **Return to grader C** (step 3). Fix argued, not graded: conjoin `∃q p. Nat(u′, q, p)` (and `Nat(p′, ·, ·)`) to the TC edges.

**Related (Β₅ expressibility of computed terms, unchecked by A).** I2's `sync` uses `j₀ := ⌊sd/B⌋` and `o := sd − j₀B` (build §2.3, line 70). Β₅ has no division (C-5.6 L-12), and the builder does not say how these are obtained: a table, a witness, or counters maintained incrementally. Grader C checked this kind of point in C7, C8 and C9. Grader A did not. **Grade change:** none (I2 is already NA-CG). **Recommendation:** grader A records it as a presentation gap.

---

## 10. Cause attribution (FL / CG / CH / PR), "same on C-6 v1", and P3 compliance

### 10.1 Causes

| Case | Headline cause | Secondary causes |
|---|---|---|
| C1 | CG (`Φ_scan` admits a revoked copy) | FL "not sole" (Δ-K8; a construction alternative is not excluded); PR + FL (G-11, G-6) |
| C2 | — (AUC) | FL (Δ-K8, L-136); PR (G-11, G-13) |
| C6 | CG ×2 | FL (Δ-K8, G-6); PR (G-11); **CH-adjacent** (`St` undeclared) |
| I2 | CG (constraints name `WIT`) | CH/G-5 and FL (recovery steps); FL (`sync`); PR + FL (writes); **CH** (scalars) |
| I3 | CG (clock) | PR + FL (writes); **CG** (`destroy` read: the fingerprint-checked witness refutes FL); **CH** (scalars, including `Cnt`); FL (L-136) |
| C3 | — (AUC) | FL (no counting decoder; L-114, L-115, L-132) + PR; PR + FL (G-11) |
| C4 | CG (guard order; `multi` session) | — |
| C11 | FL (A0(iii)); FL (L-2) | PR (L-142 reading) |
| C12 | FL (sole) | PR |
| I5 | FL (A0(iii); MO3/H2) | — |
| C5 | — (AUC) | FL (Β₅ has no word-parallel operation; L-12, L-14) |
| C7 | — (AUC) | FL (L-136, G-11 with ledgered class); FL/CG (`Hx`); PR |
| C8 | — (AUC) | FL (whole-cell space; L-25, L-26, L-12) |
| C9, C10 | CG (witness cap) | — |
| I1 | CG (R-DOM) | FL (L-141) |
| I4 | — (AUC) | FL (L-141) |
| I6 | FL (L-142) | sensitivity: PR/FL (G-6, G-11); CG (per-pin `reconcile`) |
| I7, I8 | — (informal) | — |

**IC-10 (undeclared helper state: CH vs FL vs CG).** The same failure, "a head the bounded operation reads is not declared memory-resident", is attributed four ways:
- **CH** by A (I2's `e`, `|H|`, `sd`; I3's `Clk`, `Nid`, `Cnt`; C6 "CH-adjacent" for `St`);
- **FL** by B (C3's `Cnt` from L-114, `Root`/`Kid` from L-132);
- **FL or CG** by C (C7's `Hx`: FL for general `h`, CG for a Β₅-expressible `h`);
- **CG** by D (I6's `Np`, `Ps` in the per-pin layout).

*Correct on the text:* the attribution depends on whose state it is.
- CH (a Stage A item 5(b) omission) fits only state that the **challenge's own** operations consult: I2's `e`, `|H|`, `sd` (PO-7 names them); I3's clock `t` and `next_id`; C6's per-block state.
- Construction-introduced helpers are FL where the foundation forces them (C3's `Cnt`, `Root`, `Kid`; C7's `Hx` for general `h`), and CG otherwise (I6's `Np`, `Ps`; C7's `Hx` for Β₅-expressible `h`).

Under that rule, **I3's `Cnt`** (a construction-maintained count for `count_by_status`) is not CH. Since `count_by_status` is a challenge observer, the question is whether a count of the status table, which line 272 declares, is covered. **Grade change:** none. **Recommendation:** grader A splits the I3 attribution; the auditor adopts the rule for the summary.

**IC-15 (FL claimed where a witness-built delete exists).** Grader A refutes FL for I3's `destroy` read, because a witness checked against the RAM fingerprint removes the probe. Grader B leaves C3's `merge` double probe unattributed (IC-1). Builder C's witness-built deletes (C7, C10) show the same route. The I3 route also rests on G-3 (the collision outcome is external), and on reading C6-G1 (c), which constrains the operation's "answer", as not constraining a write effect taken from a witness. Grader A uses that reading without stating it. **Recommendation:** audit question: does C6-G1 (c) constrain write effects built from a witness that is checked only by a RAM fingerprint? If yes, I3's `destroy`-read cause reverts to FL. No grade changes either way (I3 is NA-CG on the clock).

### 10.2 "Same on C-6 v1" (checklist (j))

All 20 cases answer **yes**, with a reason. Every reason names clauses unchanged by C-7, which adds text only (C-7 §0.2). C11 and C12 add that C-6 lacks L-142's words, so the lenient sensitivity would rest on round-4 precedent alone. C4 and I1 add that L-148 and L-141 record consequences and cause nothing. **Consistent.**

### 10.3 P3 compliance

| Check | Result |
|---|---|
| P3 sentence ("No round-5 case may be graded 'Accommodated (machine-checked)'") present | all 20 |
| P3-2 shortfall (one-line summary referring to items 1–9) present | all 20 |
| Any case described as machine-checked, kernel-checked or MC at case level | none (every occurrence is the P3 sentence or a denial: "Nothing … is machine-checked at case level") |
| Python runs labelled as not "bounded-checked (P3)" | all 20 (no `Checker/` run in the round) |
| Runs reported (P3-3 item 4), counterexamples included | all 20. Counterexamples reported against the builder's grade: C1, C6, I2, I3, I1, C9, C10. I4 reports a run it stopped with no output. I6 states that no run was made |
| Evidence label | B uses `[Emp]` for the same kind of run that A, C and D label `[Exp]`. Cosmetic; **recommendation:** one label in the summary |

---

## 11. Summary for the auditor

### Inconsistencies (one line each)

| Id | Rule | Inconsistency | Correct application | Grade effect |
|---|---|---|---|---|
| IC-1 | 4, 7 | B reads C3's unqualified "`merge` reads `Σg`" as met within factor 2; A reads unqualified counts strictly (C2, C6, C1) | strict (G-13): C3 merge reads missed (CG) | none (C3 stays AUC) |
| IC-2 | 3, 7 | C labels C7 "(bound not expressible)" although its write bounds fail under G-6 (a cost failure) and an unlisted reading (R7-5) hides a `W`-dependent miss | G-6 as A, B, D apply it | **C7 → Accommodated at unacceptable cost** (qualifier dropped) |
| IC-3 | 3 | B excludes C12's "durable log writes" from G-11; A's FS-16.4 / G-6 reasoning applies to them | G-11 applies (strict) | C12 headline unchanged; **sensitivity informal → AUC**. Audit question |
| IC-4 | 3 | D says device writes are no defined quantity; A, B, C count them under G-1(b) | A/B/C | none |
| IC-5 | 8 | only C checked witness caps; builders A, B, D state no `β`; graders A, B, D are silent | check in every case; reviewer finds a fitting cap shape in each [IA] | none expected; audit question (gap vs G-2) |
| IC-6 | 9 | only D checked R-DOM; C5's `to_list` and `select` walks rely on `Nat` values that the formulas do not reference | R-DOM as written (C-5.6 line 1036), as in I1 | **C5 → Not accommodated (construction failure)**, pending grader C's check |
| IC-7 | 2 | A notes "presupposes `K ≥ 2`" for `O(log K)`; D uses FS-12.9's `+ 1` | FS-12.9 form (D) | none (A's literal reading, applied uniformly, would wrongly drop I7 to AUC) |
| IC-8 | 5 | C records an ill-posed sensitivity for a cost-raising repair (C5); A (C1) and C (C8) do not | "defect" for all three (F-030 V4-I1); uniform sensitivities | none recommended; if (c) is held to fail, **C1, C5, C8 → Challenge ill-posed**. Audit question |
| IC-9 | 6 | composition sensitivity sets differ (B: client level; D: one template); L-142 called a defect (B) or imprecise (D) | both rows in every composition case; one L-142 position | none |
| IC-10 | 10 | undeclared helper state attributed CH (A), FL (B), FL/CG (C), CG (D) | CH only for the challenge's own state; FL if forced; else CG | none |
| IC-11 | 7 | A applies the complete-I/O-account reading; D does not in I6's sensitivity | strict (A) | none |
| IC-12 | 7 | C8 takes R8-2 strict but keeps "first build met" in the headline | headline records the rebuild miss | none |
| IC-13 | 7 | FS-12.10 `∀R` tested only in C11 | audit question, for G-10 vehicles (C4, C11, C12) | none expected |
| IC-15 | 10 | the I3 witness-built-delete route (refuting FL) rests on an unstated reading of C6-G1 (c) | audit question | none (cause label only) |

### Proposed grade changes (recommendations only; the reviewer does not regrade)

1. **V5-C7:** "Accommodated at unacceptable cost (bound not expressible)" → **"Accommodated at unacceptable cost"** (IC-2).
2. **V5-C5:** "Accommodated at unacceptable cost" → **"Not accommodated (construction failure)"**, cause CG (R-DOM in `to_list` and `select`), unless grader C shows that `Nat` is referenced as presented (IC-6).
3. **V5-C12:** headline unchanged; client-level sensitivity "informal" → "Accommodated at unacceptable cost" if the audit holds that G-11 covers durable log writes (IC-3).
4. **Conditional, not recommended:** V5-C1, V5-C5, V5-C8 → "Challenge ill-posed" only if the audit holds that a repair raising a promised cost fails G-9 (c) (IC-8).

All other headline grades are applied consistently across the four batches.
