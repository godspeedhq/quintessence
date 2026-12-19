# C-6: frozen C-5.6 v1 with a repaired failure model. Consolidated freeze text

**Version:** 6.0, consolidated (assembled 2026-12-19) from drafts 1 to 8 at commit `79823a9`. **Not frozen.**

**Freeze placeholders:** freeze commit `<FREEZE-COMMIT>`; tag `<TAG: freeze/C-6-v1>`; SHA-256 of this file as committed `<SHA-256>`; recorded in `validation/commitments.md` at `<COMMITMENTS-COMMIT>`.

## How this file is assembled

- **Copy, not rewrite.** Every clause below is a verbatim copy of lines from `foundations/candidates/C-6.md` (draft 1) to `C-6.8.md` (draft 8). Each copied block is preceded by a tag `[An] [src: file section, lines a–b]`. The Appendix (Assembly map) lists every block, so a checker can compare each one word for word with its source. The only text that is not copied is: this header, the Assembly issues list, section headings, the notes in *italics*, and table header rows marked *(scaffolding)*. None of it adds or changes a clause.
- **Governing order.** For each clause, the latest draft that states it governs. Where that draft says "as in draft N" or "as in C-6.k", the referenced text is copied as well, in its own tagged block, **before** the block that incorporates it. Inside a copied block, "as in C-6.k", "as above", "Δ-P4", "§0.7" and similar cross-references keep their meaning in the source draft; the tag says which draft that is.
- **Partial amendments.** Where a later draft amends only part of a line (a sentence, or a phrase in a table row), the earlier line is copied whole, and the amending block follows immediately. **The amending block governs.** These cases are listed in Assembly issues, group B, so that no superseded sentence is read as live.
- **Left out:** superseded text, review dispositions, change lists, Fix tables, the reasoning paragraphs ("Why …"), and trace re-runs. They remain in the drafts, which stay in the repository as history. Two disposition rows of C-6.5 are copied because they are the only place where a fix's content is stated (issue B6).
- **Frozen bases: by reference** (see §0.0).

---

## Assembly issues

*Resolved at freeze time by §0.F: A1 by R-1, A2 by R-2, A3 by R-3, A4 by R-4, A5 by R-5 (checked; none answered), A6 by R-6. After the independent check (`research/reviews/C6-final-check.md`): B-1 by R-7, B-2 by R-8, B-5 by R-9, N-7 by R-11, and the orchestrator's Fix 109 interpretation point by R-10; the full disposition list is group E below. A7 and groups B and C need no resolution.*

*(Assembler's list. Group A: contradictions or stale statements that "later governs" does not resolve. None is resolved here; each needs a decision before freeze, or an explicit acceptance as is. Group B: partial amendments, copied as described above. Group C: other notes.)*

**A. Not resolved by "later governs"**

- **A1. L-108 is stale.** C-6.2 §7 (and draft 1) say "Nothing in C-6 is machine-checked on a C-6 machine". No later draft withdraws or amends L-108, but the C-6 model exists and §3 below records C6-1, C6-E1, C6-K3, C6-P and C6-FT as done [MC-C6]. Copied as is (§7, block A104). Proposed decision: withdraw L-108, or restate it as "machine-checked results are those listed in FAITH6".
- **A2. L-121 and L-128 concern `div`/`mod`, which are not in F₆.** L-121 (Hyp-E's division row) and L-128 (division by zero yields `⊥`) were written for Δ-A1. Δ-A1 moved to the ledger (C-6.6, final in C-6.7), and C-6.6 reverted L-12, but no draft withdraws L-121 or L-128. Copied as is. Proposed decision: mark both withdrawn with Δ-A1 (reinstated with it).
- **A3. Δ-E1 text mentions `div` and `mod`.** C-6.2 Δ-E1 ("must cover `div` and `mod`") is not copied; only C-6.3's "Δ-E1 is done" line is (row for Δ-E1). Also the model's L6 still contains `div`/`mod` (L-139, DEV). Not a contradiction in the copied text, but the Δ-E1 coverage statement in C-6.2 is stale and has no later restatement.
- **A4. Failure events: "dsync" or "namespace operation".** C-6.2 (Fix 75) says a failure event is "a flush or `dsync` that completes with `err`". C-6.3 says "unchanged from C-6.2 (Fix 75)" but writes "an `err` from a flush or namespace operation". C-6.4 FA-EX then defines an `err` failure event as an `err` reported to any of the implementation's handles, and FA-NS(e) makes namespace actions report `err`. The later texts read consistently as the broader form, but C-6.3 calls it "unchanged". Both are copied. Proposed reading: the C-6.3/C-6.4 form (any flush, `dsync` or namespace action that returns `err`) governs.
- **A5. U-1 to U-13 and U-15: carried silently.** C-6.3 says "U-1 to U-17: as in C-6.2". From C-6.6 on, the "Unchanged" lists name only U-18 onwards, and never close U-1 to U-13 or U-15. They are copied below as still open (from C-6.2, with draft-1 text where C-6.2 says "carried"). Proposed reading: the later lists name only the questions C-6 itself opened, and U-1 to U-13 and U-15 stay open.
- **A6. The Δ-K3 sentence "Until C6-K3 (§3.7) is discharged, a positive claim at χ = nc is labelled [IA]".** C6-K3 is done (§3 below, C-6.5 note). The sentence is copied verbatim, so it is now vacuous for `K_map` and remains a rule for every other template (C-6.5: "Positive grade claims for other templates at χ = nc remain claims to be proved per template"). Proposed decision: keep, or reword at freeze as a standing rule; this file does not reword it.
- **A7. Δ-K6 pattern caveat and K4.** The position-head pattern (draft 1) cites X-ORD §3.4, and its alternative "`D_Int ⊇ 0..|F|`" is "rejected in §0.3" of draft 1. That ledger row is copied (from C-6.md §0.3). No conflict; noted because the pattern is draft-1 text that C-6.2 incorporates only by name.

**B. Partial amendments (copied in full, the amending block follows and governs)**

- **B1. FA-4w:** C-6.2's "One fail-stop process." is amended by C-6.4 to "One fail-stop process **at a time**; FA-EX holds."; C-6.5 L-130 adds the exclusion of forked writer children.
- **B2. FA-2T:** draft 1's sentence "A backend proved under FA-2T must also meet SC-INT for a CM that includes torn blocks" (also in C-6.2's summary) is **withdrawn** by C-6.3, which is copied after it. C-6.4 adds TornDetect; C-6.5 (disposition row E3) defines "torn landing".
- **B3. Identity table:** in C-6.2's row "No-ABA, `Alloc` form", the sentence "Not externally observable: a client can name only Idents it received in responses [IA]" is **withdrawn** by C-6.5 (copied after the table). C-6.2's row "External no-ABA, contained form" is narrowed by C-6.3 (request-named Idents) and widened by C-6.5 Fix 103 (responses that answer a request naming `z`). D8′ as copied from C-6.5 governs.
- **B4. FA-1′:** (a) from C-6.5 Fix 104; (b) from C-6.4 Fix 92; (c), (d) from C-6.3; (e) from C-6.3, with C-6.5's label "an explicit assumption" (C-6.5 restates (e) in full; both copied, C-6.5 governs).
- **B5. SC-8, SC-DR, SC-INT, SC-10, SC-1m(b), FA-6′:** each is copied as the C-6.3 base followed by the later "As in C-6.3/C-6.4, plus …" blocks. For SC-DR, C-6.4 restates the clause and C-6.5 redefines "written extent" (C-6.5 governs). For SC-INT, C-6.4 widens "every block it reads from the durable image" to "every block it reads".
- **B6. Fix content stated only in a disposition row.** C-6.5's V20-E3 ("torn landing") and V20-E4 (RocksDB row G reason) fixes appear only in C-6.5 §0.6. The two rows are copied whole, in FA-2T and row G respectively.
- **B7. Limitations amended in part:** L-118 (C-6.3 base; C-6.5 replaces the no-ABA sentence; C-6.4's amendment is superseded by C-6.5 and not copied), L-123 (C-6.3 + C-6.7 note), L-126 (C-6.4 + C-6.5), L-130 (C-6.4 + C-6.5), L-132 (C-6.6 + C-6.7), L-134 (C-6.7 + C-6.8 narrowing). For each, the later row governs where they differ.
- **B8. Failure events and κ-durability:** C-6.2's third bullet (κ-durability over indices) is superseded by C-6.3's epoch definition and is **not** copied; C-6.3's note "Durability is now defined in Δ-P3(ii)" is.
- **B9. κ-binding:** C-6.3's κ-binding line (`≤`) is replaced by C-6.6 Fix 106 (strict `<`). The C-6.3 line is **not** copied; C-6.6's line is placed where it stood.
- **B11. SC-2p "landed" (A30 → A31):** C-6.3's SC-2p refers to SC-9(i); C-6.4's "landed" (A31) refers to SC-9(ii), requires the intact value, and says a torn write has not landed. A31 governs. [N-3]
- **B12. C6-P record (A96 → A97):** A96 (C-6.6) says D2′ for delayed components is open and gives F-87's gap as "not lifted to `DMech`"; A97 (C-6.7) records both as discharged (gap "none"). A97 governs. [N-3]
- **B13. FS-16.1 bridging sentence (A145):** C-6.2's third failure-event bullet is copied in a block of its own (A145) only for its last two sentences ("'Durable' in C-4.12's text means power-durable. Power-durable implies proc-durable"), which no later draft restates. Its first sentence (κ-durability over indices) is superseded by A46 and is not live. [N-2]
- **B14. FA-NS(b) (A146 → A39):** C-6.2's FA-NS(b) (Fix 77) is copied before A39, which incorporates it ("as in C-6.2 Fix 77"). Where they differ, A39 governs; A146 supplies the trigger "(or after an `err` on a `dsync`)" and the meaning of `rename` atomicity. [B-3]
- **B15. L-126 and L-127 (A154, A155):** the C-6.3 rows are now copied before the C-6.4 rows, per the §7 rule. Their sentences that the C-6.4 rows do not restate ("File systems without that behaviour need another realisation of SC-DR for names, which C-6 does not provide"; "The delayed classes rest on SC-1m, with one required backend") stay live; the C-6.4 rows govern where they differ. [N-4]
- **B10. Maintenance:** C-6.4's "Maintenance files" bullet is replaced by C-6.5 Fix 102 and is not copied. C-6.4's amended serial bullet is copied.

**C. Other notes**

- **C1. Ledger entries keep their draft-1 definitions in `C-6.md`.** The ledger table (C-6.2) says so. Those definitions are not part of F₆ and are not copied; they are incorporated by that reference only.
- **C2. The F-74 model has landed** (commit `cad4ded`: `C6/Probe6.lean`, `ProbeEv6.lean`, `ProbeVec6.lean`). This note was edited in place (it is assembly text); the copied texts it affects (A99, A100, L-139) are superseded by R-7. *(Earlier wording: "untracked files … may be the pending F-74 model".)*
- **C4. The C-5 RECHECK rows (RC6, §3.3) are copied only where live** (A156, A157). Rows reopened only by Δ-A1 (`div`/`mod`) or Δ-K9 are moot, since both are in the ledger, and are not copied; they remain in C-6.2 §3.3 and C-6.3 §3.3 as history. [N-1]
- **C3. No Fix index is included** (the drafts' §6 tables are change history). Fix numbers survive inside the copied tags of each clause.


**D. Open readings found by the independent check (assembler's proposals; not orchestrator decisions)**

- **D1 (N-8). FA-1 as a special case (A77).** A77's [IA] "by (a) no `err` is ever reported" was written before Fix 104, under which a flush may also report `err` after a namespace I/O failure with no failed writeback (A73). Proposed reading: FA-1 is FA-1′ with no failed writeback **and no namespace I/O failure**; A77's [IA] holds under that reading. Not applied.
- **D2 (N-10). Maintenance and "disjoint files".** The serial bullet (A60, C-6.4) allows maintenance flushes "of disjoint files"; the maintenance rule (A61, C-6.5 Fix 102) replaced C-6.4's disjoint-files bullet and says the serial bullet "allows only these maintenance flushes". Proposed reading: A61 governs what maintenance may write (only data `M.recover` does not read); "of disjoint files" in A60 is read as describing where that data lives, not as a separate requirement. Not applied.
- **D3 (N-12). L₆ = L₅.** C-6 adds no formula construct (Δ-K8 is a measure; Δ-A1 is in the ledger). So, read as F₆'s logic, L₆ = L₅ [IA]; A8's "Results stated over L₆ ⊋ L₅" refers to the **model's** `L6`, which still contains `div`/`mod` (L-139, F-L6 DEV). §0.0 now states this as an [IA] note. Not an amendment of any clause.
- **D4 (E-1). L-117's "volatile class"** refers to a ledger item (C-6.2 ledger, volatile head class). Read as "the volatile class, if reinstated". Not applied.
- **D5 (E-2). A12's [Src] note** ("makes no claim that it is done") is stale: A21 records the length-checked grades as done. A21 governs.
- **D6 (E-3). `TraceC6` "(proposed)"** in A61 and A72: the model `C6/PTr6.lean` (`TStep`) exists and A96/A97 cite it. Read "(proposed)" as historical; FAITH6 rows F-78.1 and F-83 give the model status.
- **D7 (E-6). L-125 against SC-DR.** L-125's "every block of the store" is looser than SC-DR's "written extent" (A81, A82). SC-DR governs; L-125's cost statement is an upper bound.
- **D8 (E-8). FAITH6 citation slips in copied text.** In A100's C6-K3 row, "F-73.n, F-73.p" are listed in the opposite order to the theorems (positive first); F-73.p is `kmap_grade_nc6L` and F-73.n is `slowfail_grade_false_nc6L` (FAITH6). A21 cites "F-54, F-73.n" for grades that include `kmap_grade_nc6L`, which is F-73.p. FAITH6 governs the row identities.

**E. Dispositions of the independent check (`research/reviews/C6-final-check.md`, against `87b6466`)**

| Item | Disposition |
|---|---|
| B-1 | R-7 (orchestrator); pointers on A99, A100, L-139 block; issue C2 edited in place |
| B-2 | R-8 (orchestrator); pointer on L-122. C-6.3 has no replacement wording for L-122 (no draft after C-6.2 restates L-122), so R-8 states it |
| B-3 | copied: A146 (C-6.2 FA-NS(b), Fix 77) before A39; group B14 |
| B-4 | copied: A147 (C-6.2 reading rule), A148 (draft-1 labels), A149 (C-6.2 labels), A150 (C-6.3 evidence labels); remaining labels listed in §0.L |
| B-5 | copied: A151, A152 (C-6.2 §3.7 A/B), A153 (C-6.3 §3.7 row and carried list); R-9 (orchestrator) fixes the order; pointers on A100 and A101 |
| B-6 | §0.0 table edited in place (FS-16.3 row: D1 restated) |
| N-1 | copied: A156, A157 (live RC6 rows); issue C4 |
| N-2 | §0.0 table edited in place (FS-16.1, FS-16.3, FS-16.4, FS-16.5 rows; base §0.3, §1.0F, §3, §4 rows); bridging sentence copied as A145 (group B13) |
| N-3 | group B11, B12 |
| N-4 | copied: A154, A155; group B15 |
| N-5 | R-3 extended (orchestrator: the A0–A6 checker stays a Stage D precondition); NO-15 and E1's limits are covered by the carried lists A152, A153 |
| N-6 | R-6 extended (orchestrator) |
| N-7 | R-11 (orchestrator); pointer on A8 |
| N-8 | group D1 (open reading) |
| N-9 | R-9 (orchestrator) names C-6-final as the subject; pointers on A99 and A101 |
| N-10 | group D2 (open reading) |
| N-11 | copied: A158 (draft-1 U-1 text); §0.0 row §8 edited in place (carried U-items keep their base C-5.6 §8 text) |
| N-12 | group D3; §0.0 [IA] note |
| E-1 | group D4 |
| E-2 | group D5 |
| E-3 | group D6 |
| F-74 re-check (orchestrator, `dc494df`) | R-7 final; R-10 (plan clarification, L-140); pointers on the Δ-K8 block and the L-136 to L-139 block |
| E-4 | R-7 (orchestrator text extends R-1's list) |
| E-5 | §0.0 table edited in place (C-4.12 blob) |
| E-6 | group D7 |
| E-7 | R-7 (L-139 read with F-78.4 and F-B) |
| E-8 | group D8 |
| E-9 | §0.0 table edited in place (serial bullets, plural) |

---

## 0. Status and basis

### 0.0 Frozen bases, incorporated by reference [Def]

*(Scaffolding. Choice: **by reference**, not self-contained. Frozen C-5.6 v1 is 1,766 lines and frozen C-4.12 v1 is 2,828 lines; copying the unchanged clauses would make this file mostly a duplicate of frozen text, with a second place for errors. The reference is exact and mechanical.)*

F₆ (C-6) is **frozen C-5.6 v1, read with frozen C-4.12 v1 for the clauses C-5.6 keeps, amended only as written in §1 of this file.** The bases are:

| Base | Tag | Tag commit | File | Git blob | SHA-256 of the committed blob |
|---|---|---|---|---|---|
| C-5.6 v1 | `freeze/C-5.6-v1` | `045c877d23ce82efc9d4bcc182ae54b81bbb2d07` | `foundations/frozen/C-5.6-v1/C-5.6.md` | `6ee861e1a4f60a7990d1fca9552de5f5645492c5` | `31b3bc1dbf31c5469e6988971f206816d9eb39201569376019a20e3351cad72a` |
| C-4.12 v1 (through C-5.6) | `freeze/C-4.12-v1` | `3b97afc17ca7284ece465a72b5623ca7936be6f0` | `foundations/frozen/C-4.12-v1/C-4.12.md` | `b410d7bcf59c1b15dd5058b99a32857bd61ff908` | `509d7ed8cbb4366ceaff7524aebebf6e2614e77292200987a531663b90ed8003` |

*The SHA-256 values are of the committed blobs (`git show <tag>:<path> | sha256sum`). A Windows working copy with CRLF line endings hashes differently.*

**Incorporated unchanged:** every clause of the two bases, **except** the following, which §1 adds to, replaces or amends. Nothing else in either base changes.

| Base clause | What §1 does |
|---|---|
| FS-0 | adds the paragraph "Declared boundaries of F₆" |
| FS-12.1 | adds the run-length sentence (Fix 99) |
| FS-12.5 | adds the resolution for blocks that become live (Fix 96) |
| FS-12.6 | adds the measure `probe_𝔅` and device heads (Fix 109) |
| FS-12.9 | adds the χ sentence (Δ-K3), the `probe_𝔅` sentences (Fix 109), and the induced-step reading (Fix 98) |
| FS-12.12 | clarifies the induced step of an honest invocation (Fix 98); its observer bullet is unchanged |
| FS-16.1 | adds failure events, recoveries, kinds, epochs, lineage, liveness, grace, κ-binding, floor; **replaces** the base's index-based "durable at t" by κ-durability (A46); keeps "durable" in base text as power-durable (A145) *(edited after check, N-2)* |
| FS-16.3 | **D1 restated** (failure events, current lineage: A52); D2, D3, D4 replaced by D2′, D3′, D4′; the base remark "D3 and D4 are consequences of D2" is not carried to D2′–D4′; D8′ added; D5, D6, D7 unchanged *(edited after check, B-6, N-2)* |
| FS-16.4 | adds the deployment declaration, ackAt pair (SC-2p, SC-2w), namespace actions, SC-1m, SC-8, SC-9, SC-10, SC-DR, SC-RM, SC-INT, delayed programs, logical image, mixed sequences, maintenance; amends the **serial bullets** (third: A58; fifth: A60, A72) *(edited after check, N-2, E-9)* |
| FS-16.5 | FA-1 → FA-1′; FA-4 → FA-4w, FA-4p; FA-6 → FA-6′; adds FA-EX, FA-NS, FA-8, FA-2T (FA-2 unchanged), TornDetect; the preamble "the environment satisfies FA-4 to FA-7" is read as covering the added assumptions a deployment declares *(edited after check, N-2)* |
| FS-16.6 | adds class, binding floor, grace, reservations and epoch names to what no formula reads |
| FS-16.7 | targets restated |
| §7 Limitations | L-12 reverts to C-5.6; L-108 and L-114 to L-139 as in §7 here, as amended by R-1, R-2, R-7 and R-8; L-140 added by R-10 |
| §0.3, §1.0F, §3, §4 | replaced by this file's §0.3 (ledger), §1.0F (FAITH6), §3 (freeze conditions) and §4.9 *(added after check, N-2)* |
| §8 Unresolved questions | as in §8 here; questions marked "carried" keep their text from base C-5.6 §8, which is incorporated by reference *(edited after check, N-11)* |

Β₆ = Β₅ and E₆ = E₅ (Δ-A1 is in the ledger). *Assembler's note [IA]:* C-6 adds no formula construct, so L₆ = L₅ as a logic (issue D3).

### 0.R Reading rule and labels

`[A147] [src: C-6.2 header, lines 31–33; incorporated by C-6.3 status block; its cost half is vacuous since E₆ = E₅]`

**Reading rule for carried text [C-6.2: R16 E7] [Def].** In text carried from frozen C-5.6 (and through it from C-4.12):
- read **F₅.₆** as **F₆**, **L₅** as **L₆** and **Β₅** as **Β₆**;
- read **E₅** and **E₀** as **E₆** everywhere. That includes FS-7 step 9, FS-9.2's step-9 cost, FS-10, MC-T8′(b), (g)(ii) and (g)(iii), MC-T14′, FS-12.6, FS-12.8, FS-12.9 and FS-12.10.

`[A148] [src: C-6 §0.1, lines 53–60; incorporated by C-6.2 §0.1]`

C-5.6 §0.1's labels apply: [Def], [Fix], [Assum], [Hyp], [Conj], [MC] (C-4.12's machine, as history), [MC-C5] (the C-5 Lean model, cited by Lean name), [Conj, unchanged] (rule R-CU, C-5.6 §3.7), [Src] (a reading of Lean source; nothing run), [Text], [CEx-hand], [IA], [Eng], [Known, UNVERIFIED (confidence)], [Disproven], [Unres]. C-6 adds:

| Tag | Label |
|---|---|
| **(proposed)** | [C-6] Attached to a Lean name or model clause that **does not exist yet**. Such a name is a plan, never evidence |
| [MC, as reported] | [C-6] A machine-checked result reported by a cited result file (real-structure tests, V3-C11, X-ORD, E1). It was not re-checked for this draft |
| [Eval, as reported] | [C-6] A `#eval` figure reported by a cited file. Not a proof |
| **RC6** | [C-6] A machine-checked result of the C-5 model (or of the generic persistence model) that a C-6 Δ **reopens**: it must be re-proved or shown unaffected on a C-6 model before C-6 may cite it (§3.3) |

`[A149] [src: C-6.2 §0.1, lines 62–66; incorporated by C-6.3 status block]`

Frozen C-5.6 §0.1's labels apply, plus draft 1's additions: **(proposed)**, [MC, as reported], [Eval, as reported] and **RC6**. Draft 2 adds one tag:

| Tag | Meaning |
|---|---|
| **[C-6.2: R16 <id>]** | A change made for R16's finding `<id>`. On a ledger entry it means the item moved there for that finding |

`[A150] [src: C-6.3 status block, lines 27–29]`

> - **[MC-C6, as reported]** cites a theorem of the C-6 Lean model (`formal/lean/Quintessence/C6/`, commit `db29501`). Its declaration was checked by `grep` for this draft. Its check is reported by `C6/RECHECK6.md` and was not re-run here.
> - [MC-C5] cites the C-5 model, as in draft 2.
> - Names marked **(proposed)** do not exist.

`[S: assembler]` **§0.L Labels used in this file that no draft status block defines** *(assembler's list; each gives where the label is defined or how it is read):*

- **[MC-C6]** (bare, in §3): as [MC-C6, as reported] (A150).
- **[as reported]**: a result reported by the cited file, not re-checked for the draft (as in A148's [MC, as reported]).
- **[Eval-Py]**: defined in `research/experiments/C6-G1p/RESULT.md` line 10 ("computed by `probe_count.py`, a Python transcription of the E₅ rows with Δ-K8's re…"), the result that Δ-K8's status cites.
- **[CEx-MC5]**: read as a counterexample checked by the Lean kernel in a C-5-style model (here R16's `Review/R16/ResetStable.lean`); "read, not re-run" as stated with it. No draft defines it; this is the assembler's reading.
- **[Graded]**: defined in §4.9's instructions (A101, items 1 and 4).
- **[Eng, orchestrator, date]**: an orchestrator decision (§0.F).
- Every other label used ([Def], [Fix], [Assum], [Hyp], [Conj], [MC], [MC-C5], [Src], [Text], [IA], [Eng], [Known, UNVERIFIED (confidence)], [Unres], **(proposed)**) is defined in base C-5.6 §0.1 or in A148–A150.


### 0.F Freeze-time resolutions (orchestrator)

*(Scaffolding. These blocks are not copied from any draft: each is a decision of the orchestrator on an Assembly issue, recorded on 2026-12-19. **Each governs the copied text it names.** Copied text is not edited in place; each affected clause carries a pointer `[amended by R-n]` directly after its copied block. Verification notes inside the blocks are labelled.)*

`[R-1: orchestrator]` **L-108 withdrawn and replaced (issue A1)** [Eng, orchestrator, 2026-12-19]

- L-108's sentence "Nothing in C-6 is machine-checked on a C-6 machine" (§7, block A104) is **withdrawn as stale**.
- **L-108 (replacement) [Def]:** "The C6 Lean model (`formal/lean/Quintessence/C6/`) machine-checks the clauses marked MATCH in `FAITH6.md`. The fidelity of each row is as that table states (EXACT, DEV, NOT-MODELLED); `check_table.py --strict` passes."
- *Assembler's check [Src]:* `formal/lean/Quintessence/C6/`, `formal/lean/Quintessence/C6/FAITH6.md` and `scripts/check_table.py` exist at assembly time. The `--strict` result is [as reported] (C-6.8 Δ-FT, commit `9b1d251`); it was not re-run here.

`[R-2: orchestrator]` **L-121 and L-128 withdrawn (issue A2)** [Eng, orchestrator, 2026-12-19]

- L-121 and L-128 are **withdrawn**. They concern `div`/`mod`, which are in the ledger (Δ-A1, considered, not forced). They return only if Δ-A1 is reinstated.

`[R-3: orchestrator]` **Δ-E1 as assembled (issue A3)** [Eng, orchestrator, 2026-12-19]

- Accepted as assembled: Δ-E1 is represented only by C-6.3's line "Δ-E1 is done" (§0.2). C-6.2's coverage sentence naming `div` and `mod` is not part of F₆. No copied clause is amended, so no pointer is placed.
- *Extended after the independent check (N-5):* **the A0–A6 checker stays a Stage D precondition**, not a freeze item. NO-15 (recommended) and E1's limits are carried, as the carried lists in §3 (A152, A153) state.

`[R-4: orchestrator]` **Failure events: the later text governs (issue A4)** [Eng, orchestrator, 2026-12-19]

- In FS-16.1, C-6.3's form governs: a failure event of kind power is **an `err` from a flush or namespace operation**. A `dsync` is a namespace operation under FA-NS. C-6.2's wording "a flush or `dsync` that completes with `err`" is read as included in it.
- *Assembler's check, done before applying R-4 [Src]:* FS-16.4 as copied defines "Namespace actions are `create(f)`, `unlink(f)`, `rename(f, g)` and `dsync(dir)`" (C-6.2 Δ-P2 line 309, repeated by C-6.3 line 232: "`create`, `unlink`, `rename`, `dsync`"). So the drafts do classify directory sync as a namespace action, and R-4 is applied. Two wording points, not contradictions: (1) FA-NS(a) and (e) say "a `dsync` or a namespace action", which is redundant under that definition but consistent with it; (2) C-6.3 says "namespace operation" where FS-16.4 says "namespace action"; they are read as the same thing. The governing form also covers an `err` from `create`, `unlink` or `rename`, which FA-NS(e) requires and FA-EX (C-6.4) already counts as an `err` failure event.

`[R-5: orchestrator]` **U-1 to U-13 and U-15: checked, none answered (issue A5)** [Eng, orchestrator, 2026-12-19]

- *Assembler's check [Src]:* frozen C-5.6 §8 and every draft C-6.md to C-6.8.md were searched for U-1 to U-5, U-7, U-8, U-10 to U-13 and U-15. C-5.6 closes only U-6 and U-9, which are not in C-6's list. No C-6 draft answers any of them: the mentions are carry-overs ("carried", "unresolved", "U-12 adopted **and** …" as a reinstatement condition in the ledger), and U-13 is conditional on K1, which stays in the ledger.
- **Decision:** U-1 to U-5, U-7, U-8, U-10 to U-13 and U-15 **stay open, as copied** in §8.1. U-2's governing text is C-6.2's (amended), not C-5.6's. No copied clause is amended, so no pointer is placed.

`[R-6: orchestrator]` **Δ-K3: the C6-K3 condition is satisfied (issue A6)** [Eng, orchestrator, 2026-12-19]

- Annotation to the FS-12.9 sentence "Until C6-K3 (§3.7) is discharged, a positive claim at χ = nc is labelled [IA]": **C6-K3 is discharged** (`kmap_grade_nc6`, `slowfail_grade_false_nc6`; the length-checked forms `kmap_grade_nc6L`, `slowfail_grade_false_nc6L`). The condition it states is therefore satisfied.
- *Assembler's check [Src]:* the four names are declared as theorems in `C6/NcKMapGrade6.lean`, `C6/NcRun6.lean` and `C6/RunLen6.lean` (two), by `grep`. Their proofs were not re-run here.
- *Extended after the independent check (N-6):* **positive χ = nc grade claims for templates other than `K_map` remain [IA] until proved** for that template. The sentence's rule therefore still applies to them.

`[R-7: orchestrator]` **F-74 modelled; stale FAITH6 statements superseded (check B-1)** [Eng, orchestrator, 2026-12-19]

- **Orchestrator text:** "FAITH6 row F-74 models `probe_𝔅` (commit `cad4ded`; `probeH6` with `grantAll = true` corresponds to Fix 109's grant-member clause). Its fidelity against Fix 109 is as FAITH6 states after re-check."
- **Re-check result (final; orchestrator, commit `dc494df`):** F-74 is re-targeted to Fix 109 and stays **MATCH / EXACT**. It cites `probeH6F109` (with `grantAll = true`) and `grantAll_filter_all`. **Stated gap:** invariance at the event level, through `invoke`, is not proved. The counts are unchanged by the re-check.
- **A99, counts:** superseded by FAITH6 §Counts at `cad4ded`: 36 rows; **29 MATCH, 1 PARTIAL (F-88), 6 NOT-MODELLED**; fidelity **21 EXACT, 8 DEV, 1 inherited, 4 NOT-MODELLED (F-B, F-84, F-81, F-82), 2 NotInScope (F-72, F-75)** [as reported, FAITH6 lines 91–95]. F-74 is no longer NOT-MODELLED. The re-check (`dc494df`) left these counts unchanged.
- **A99, the claim "No MATCH row cites a clause that C-6.7 or C-6.8 changed":** withdrawn as written: at `cad4ded` F-74 (MATCH) targeted Fix 108 (C-6.7), which Fix 109 replaced. After the re-check (`dc494df`) F-74 targets Fix 109, so no MATCH row now cites a superseded clause [as reported, FAITH6 row F-74].
- **L-139, F-74 bullet** ("NOT-MODELLED; a model is pending … until it lands"): withdrawn. L-139's list is read as also naming F-78.4 (DEV) and F-B (NOT-MODELLED), as FAITH6 does (check E-7).
- **§3 (A100), F-74 paragraph and proviso:** the model landed before freeze (`cad4ded`). The sentence "Otherwise F-74 freezes as 'NOT-MODELLED, model pending' (L-139), and the model, once committed, becomes post-freeze evidence" is withdrawn. The proviso is discharged: the re-check against Fix 109 found no defect in the definition; it found one interpretation point, resolved by R-10, and the limitation that `probe_𝔅 ≤ E` is proved only for TC-free formulas (R-10, L-140).
- **R-1's fidelity list** "(EXACT, DEV, NOT-MODELLED)" is read as including "inherited" and "NotInScope" (check E-4).
- *Assembler's check [Grep]:* `probeH6` (`C6/ProbeEv6.lean` line 83), `probeH6F109` (line 164) and `grantAll_filter_all` (line 170) are declared; FAITH6 §Counts reads 29 / 1 / 6 and 21 / 8 / 1 / 4 / 2 at `dc494df`.

`[R-8: orchestrator]` **L-122 restated (check B-2)** [Eng, orchestrator, 2026-12-19]

- L-122's sentence "FA-2T durability and SC-INT rest on PerfectDetection over a **detectable** CM" is **withdrawn** in favour of A93 and A94: torn pending writes are crash outcomes, handled by the backend's FA-2T crash correctness and not by a CM (A93), and FA-2T rests on **TornDetect** (Fix 95, A94).
- **L-122 (replacement) [Assum]:** FA-2T durability rests on TornDetect (Fix 95) and the backend's FA-2T crash correctness. SC-INT rests on PerfectDetection over a declared, detectable, block-local CM (FA-6′). Rollback-type corruption is outside every admissible CM (kept from C-6.2's row).
- *Assembler's check [Grep]:* no draft after C-6.2 restates L-122, so there is no later wording to copy.

`[R-9: orchestrator]` **Freeze order: C6-Pre before the tag (check B-5, N-9)** [Eng, orchestrator, 2026-12-19]

- C6-Pre is done **before** the freeze tag, as C-6.2 §3.7(A) requires (A151). The order is:
  1. finalise C-6-final;
  2. commit `validation/regression/C-6/PREDICTION.md`, which names C-6-final's committed-blob SHA-256;
  3. tag `freeze/C-6-v1` on a commit whose C-6-final blob has that same hash.
- **C-6.8 §9.2's ordering** (freeze first, C6-Pre after) **is struck.** It is not copied into this file; this pointer records that it does not govern.
- Consequently (N-9): §4.9's instruction 1 subject ("C-6 as frozen at `<tag>`", or before freeze "C-6.8 at commit `<id>`") reads **"C-6-final, committed-blob SHA-256 `<SHA-256>`"**, and FAITH6's target line (A99, "should name C-6.8") names **C-6-final**, as C-6.8 §9.2(4) proposed.

`[R-10: orchestrator]` **Fix 109: "E₅'s plan" for (TC)(i); L-140 (orchestrator, from the F-74 re-check)** [Eng, orchestrator, 2026-12-19]

- **The point (modeller, [as reported]):** Fix 109's FS-12.9 sentence "It is an upper bound for any evaluator that realises E₅'s plan" holds for row (TC)(i) only if "the plan" is the alternating search or the m-step search. A forward-only evaluator can make more device probes than `P_F + P_B`. Example: forward `fx = 1` and probe 1 per node with `Fwd_until = 15`; backward probe 0 with `Bwd_until = 10`. Then `m = 10` and `P_F + P_B ≈ 10`, but a forward-only evaluator makes about 15 probes.
- *Assembler's check [Text]:* C-6.3 Fix 81 does define the plan that way. Its remark "Sound" (C-6.3 line 200) reads: "An evaluator that realises (TC)(i) within `2·m` steps by alternating, each side in level order, performs at most the probes of the first `m` steps of each side, which is at most `P_F + P_B`. A one-sided evaluator that stops after `m` steps is bounded too." So the clarification is applied.
- **Clarification of the FS-12.9 sentence (Fix 109):** "an upper bound for any evaluator that realises E₅'s plan" reads **"an upper bound for any evaluator that realises E₅'s plan (the alternating or m-step search of C-6.3 Fix 81)"**. An evaluator that runs (TC)(i) one-sided past `m` steps is not covered.
- **L-140 (new) [Def; MC-C6, as reported]:** `probe_𝔅 ≤ E` (the probe count is at most the E₅ charge) is proved only for **TC-free** formulas (`probe6_le_costE6`, `C6/Probe6.lean`). For formulas with a TC row, no such bound is claimed. *Assembler's check [Grep]:* `probe6_le_costE6` is declared at `C6/Probe6.lean` line 534.

`[R-11: orchestrator]` **The `div`/`mod` lemmas stay in `C6/` (check N-7)** [Eng, orchestrator, 2026-12-19]

- A8's "Its `div`/`mod` lemmas (`Values6`, `tcost6_div`, `tcost6_mod`, `Vec6`) move to `NotInScope` at C6-FT" is **superseded**: the lemmas stay in `C6/`, marked as ledger (Δ-A1) in `Axioms.lean` and `FAITH6.md`. The resulting deviation is FAITH6's F-L6 (DEV), recorded in L-139.

`[R-12: orchestrator]` **Proposed readings D1–D8 accepted** [Eng, orchestrator, 2026-12-19]

- The assembler's proposed readings D1–D8 under "Assembly issues" are **accepted as written** and govern the copied text they name: D1 (FA-1 is FA-1′ with no failed writeback and no namespace I/O failure), D2 (Fix 102 governs what maintenance may write; "of disjoint files" describes where that data lives), D3 (as F₆'s logic, L₆ = L₅ [IA]; the model's `L6` keeps `div`/`mod`, F-L6 DEV), D4 (L-117's "volatile class" means "if reinstated"), D5 (A21 governs A12's stale note), D6 ("(proposed)" on `TraceC6` is historical; FAITH6 gives model status), D7 (SC-DR governs; L-125 is an upper bound), D8 (FAITH6 governs the F-73.n / F-73.p row identities).
- None of these changes a requirement; each resolves wording left stale by a later draft.

### 0.1 Forcing standard

`[A1] [src: C-6.3 §0.3, lines 80–86]`

**Threshold [Eng].**
- **(F1)** An addition is **forced** iff a recorded verdict in a cited result changes, and the change has these properties:
  - (i) it is single-cause: no other missing item must also change for the verdict to change;
  - (ii) it is shown at the level of the original verdict. A cost verdict on a built construction needs a construction at least at program level, graded under PROTOCOL G-2 by a validator, not by the designer. An expressibility or FS-16 "cannot be stated" verdict is shown by the FS text that states it;
  - (iii) no weaker alternative gives the same change.
- **(F2)** An addition whose change satisfies (i) and (iii) and is **predicted but not yet shown** is **provisional**: it stays in the draft, with a freeze condition that it be shown, and it is withdrawn otherwise.
- **(F3)** Everything else is not forced, and goes to the ledger.

### 0.2 Δ list: final status

*(Scaffolding: the rows for Δ-A1 and Δ-K8 of the copied table are omitted because their status changed later; their final status follows the table.)*

`[A2] [src: C-6.4 §0.3, lines 85–86, 88–89, 91–97]`

| Δ | Status |
|---|---|
| Δ-K3 χ stated; nc validated | kept. Gains the two FS-12 grade notes and the C6-K3 status |
| Δ-K6 limits; FS-12.5 resolution | kept (text). The resolution is reworded |
| Δ-P1 crash kinds; **FA-EX** | forced |
| Δ-P2 namespace | forced |
| Δ-P3 classes, epochs, D-clauses, D8′, SC-10, SC-1m | forced |
| Δ-P4 FA-1′, SC-8, SC-DR, **SC-RM** | forced (correction) |
| Δ-P5 FA-6′, SC-INT | forced |
| Δ-P6 FA-2T + **TornDetect** | forced |
| Δ-B, Δ-E1 | kept; Δ-E1 done |

`[A3] [src: C-6.7 §1 Δ-A1, lines 110–111]`

- **C6-A1′ is met** [as reported]: W1, W2 and W4 (current and snapshot) are met on frozen C-5.6, with the carry walk in place of `div`/`mod`. The walk causes no miss, so C-6.6's re-entry condition is **not triggered**.
- **The F1 to F3 outcome is final:** (iii) fails, because a weaker alternative exists. Δ-A1, Fixes 63 and 65 stay in the ledger. Β₆ = Β₅ and E₆ = E₅.

*Δ-K8: forced at sub-item level; see the status paragraph inside the Δ-K8 clause (§1, FS-12.6).*

`[A4] [src: C-6.3 §1 Δ-K3, Δ-B, Δ-E1, lines 183]`

Δ-E1 is done: [MC-C6, as reported] `evalQIx6_eq_evalQ6`, no hypotheses, every L₆ constructor (RECHECK6).

### 0.3 Ledger: considered, not forced

`[A5] [src: C-6 §0.3, lines 102–109; incorporated by C-6.2 ledger rows K4 and "Range-sum row; …"]`

| Item | Why not added | What would force it |
|---|---|---|
| **K4** ordered/range index row in FS-12.7 and Hyp-E | X-ORD: V3-I1 `sum_bounds`, V3-I6 (mutations, `admissible_insert`, `admissible_remove`), V3-C5 `get` (per run), TP B9 `range` with `LIMIT`, TP B10 (a) to (c) are all met on frozen C-5.6 by template-maintained order structures whose maintenance fits each operation's grade, A6-w and `wbits_H` [IA; program level, with `#eval` cost shapes] (X-ORD §0). The residuals are not K4-shaped: I1 `append` is O(log n) worst case under any balanced index; V3-C5's memtable residual is a stabbing query, not a one-column range (X-ORD §3.3) | (1) **Composition across owners**: under shared or open heads, foreign programs do not maintain another template's order links, and enforcing them by MO5 constraints costs a full constraint evaluation [Hyp]. (2) **History-independence with ordered bounds** (X-ORD §3.2: V3-I1 PO6's fact level fails for a history-dependent B+-tree) [Hyp]. Δ-A2 gives route (ii) of X-ORD §3.2 under G-3 |
| A range-**sum** row (augmented per-node sums) | No case forces it; X-ORD's `sum_bounds` uses template-maintained `Off`/sums | A case with a range-sum bound and a non-template-maintainable aggregate |
| `ser` extended to `Int` | Changes every existing `ser`-based content address (C-5.6 §2.3) | — |
| `D_Int` containing `0..\|F\|` | Breaks locality (Δ-K6) | — |
| Head-level delayed durability | Breaks D1 (mixed states) | — |
| A core cursor construct for observers (K7) | State in observers breaks FS-14 A4's observer semantics | — |

`[A6] [src: C-6.2 §0.3, lines 113–124]`

**Considered; not forced (ledger entries with no FS change) [C-6.2].** Each entry keeps its draft-1 definition (in `foundations/candidates/C-6.md`), together with R16's checks of it, so that it can be reinstated without redesign if a verdict appears.

| Item (draft 1) | Why it fails the standard | R16's checks (kept with the entry) | What would force it |
|---|---|---|---|
| **K1** semi-naive IFP row [C-6.2: R16 N9, N7] | No recorded verdict changes. C6, C8, C4 `betti`, V3-C3 and V3-I7 keep their verdicts (draft 1 §4). R-COST(1) is a requirements item, not a verdict | Δ-safety is **sufficient** for exact delta evaluation (R16 §3.1, no counterexample). Draft 1's row is **not** textbook semi-naive and can exceed the naive row (R16-N7: Θ(L³) where semi-naive is Θ(L²)). **Repair recorded for reuse:** E_grade's IFP charge := `min((IFP), (IFP-Δ′))`, where (IFP-Δ′) charges the X-free part of φ once at stage 0 and, per stage and occurrence j, only the least subformula under `∨` that contains j. A `min` of two functions that are antitone in `u`, set-extensional and renaming-invariant has all three properties [IA], and it gives **E_grade ≤ E_fuel pointwise** [IA, by `min`]. Draft 1's `costGrade6_le` (κ = k + 1) is then not needed | a case whose **bound** is missed only because of naive IFP stage recharging, with a template built (G-2) |
| **K0** fuel/grade split [C-6.2: R16 N9] | Forced only by K1 (draft 1 §0.3). With K1 gone, E_grade = E_fuel = E₆, and there is nothing to split | `costFuel6_up` true by construction (R16 §3.2) | **K1 reinstated in any form, the `min` form included.** Even with `E_grade ≤ E_fuel` pointwise, fuel must stay E₅ on L₅ formulas, or veto outcomes change and `hcost` fails. So K0 returns with K1 |
| **K2** absolute and family-uniform forms [C-6.2: R16 N9] | No verdict changes. An absolute bound B is already expressible as "grade O(1) against a reference whose own cost is B" (F-028 line 84). Family uniformity is already a grading rule ("a bound stated uniformly must hold with a constant independent of the parameter", F-028 lines 150–152; PROTOCOL G-5) | not gameable (R16 §3.1: `n^H` is an S-state size) | a case whose bound is stated absolutely and **cannot** be matched by any reference implementation (that is, the ∀R∃K quantification itself fails); or a PROTOCOL decision to require absolute claims |
| **K5** MIN/MAX let [C-6.2: R16 N9] | No verdict changes. RK W5 stays missed, because it also needs K7. X-ORD met V3-I6 and V3-C5 without K5 | correct (R16 §3.1) | a missed bound whose only cause is the Θ(g²) `¬∃`-minimum over an argument-dependent set |
| **A2** `iser` [C-6.2: R16 N9] | No verdict changes as built. V3-I7 is design-only; X-ORD's route (ii) for V3-I1's PO6 is a hypothesis | prefix code with `ser`, byte for byte (R16 §3.1). Its Hyp-E row hides a `w_H/7` factor (R16-E4), to be recorded if it is reinstated | a built construction whose obligation fails only for lack of an injective `Int → Str` (for example a history-independent treap keyed by `H(iser(k))`) |
| **Volatile head class**, `VOL`, the `reset` step, MO5 reset-stability (draft 1 Δ-P3(ii)) [C-6.2: R16 C1, C2, N3, N9] | No verdict changes: V3-I8 stays ill-posed, and through FS-14 a crash-specifying S cannot use F₆'s own crash semantics (U-12) | **Unsound as drafted.** (1) R16-C1: the MO5 test is not domain-independent, because R-DOM shrinks at `reset`; kernel-checked counterexamples `c1_not_reset_stable` and `c2_not_reset_stable` (`Review/R16/ResetStable.lean`) [CEx-MC5, read, not re-run]. I checked the argument against FS-4.3's domain `vals(S, refs(φ)) ∪ …`, and it is right; draft 1's antitonicity argument assumed a fixed domain. (2) R16-C2: `reset` as a `Step` breaks Inv-SEAL, MC-T3 and MC-T7 ([MC-C5] `frozen_writer_set_fixed` concludes that an invocation exists). (3) R16-N3: D1's wording forced volatile facts to be persisted. **Requirements for reinstatement:** a domain-independent test (safe-range over durable heads, R16's option); `reset` exceptions in Inv-SEAL, MC-T3, MC-T7 and MC-T8′(f), or `volatile` forbidden on `frozen` heads; D1 resuming directly at `reset(σ_j)`; `reset` steps given class `durable` for γ; RC-16, RC-17, RC-29 reopened | U-12 adopted **and** a case whose S has a volatile tier that FS-14 must relate to F₆'s own crashes |
| **K4** ordered/range index | as in draft 1: not forced (X-ORD) | — | composition across owners; history-independence with ordered bounds (X-ORD §3.2). **v4 is sealed** (commit `29cb3d6`, message), so this can inform only a later set [C-6.2: R16 E5] |
| Range-sum row; `ser` on `Int`; `D_Int ⊇ 0..\|F\|`; head-level delay; observer cursors | as in draft 1 | — | as in draft 1 |

`[A7] [src: C-6.3 §0.3, lines 103–108]`

**Ledger changes in draft 3** (in addition to C-6.2 §0.3, which is incorporated):

| Item | Why | Kept for reuse |
|---|---|---|
| **K9** (`wout_R` in A6-w) [C-6.3: R17 N9] | It fails (i)/(ii). SQ §10 item 2 records an ambiguity, not a missed bound, and SQ's grade rests on the witness-free observer (`scanWit` was "built but not needed") | draft 2's definition and Fix 70 (withdrawn). **Replaced by a clarifying sentence** (Δ-K6) that reads frozen A6-w literally |
| **K1, K5, A2** (re-checked under F1–F3) | No single-cause flip is predicted. K1: no case misses a bound **only** through IFP recharging (R17 checked R1-C4, R1-C6, R1-C8). K5: W5 also needs K7. A2: V3-I7's verdict does not rest on `Int → Str` alone, and X-ORD's PO6 route has weaker alternatives (K4, or weakening PO6) | unchanged from C-6.2. The C-6 model keeps unscoped proofs in `C6/NotInScope/` (`serIser_prefix`, `extAgg_setEq`) [MC-C6, as reported] |

`[A8] [src: C-6.6 §1 Δ-A1, lines 119–128]`

**Decision [Eng].** Under F1, (iii) is required for "forced"; under F2, it is required for "provisional". With a concrete weaker alternative on the table, neither holds, so by F3 **Δ-A1 goes to the ledger: "considered, not forced"**.
- C6-A1's own wording is met, but it tested (ii) only; it was a necessary condition, not a sufficient one.
- Δ-A1 returns, **forced**, if C6-A1′ shows that the carry walk misses a graded bound (§0.7).

**Consequences [Def].**
- **Logic.** Β₆ = Β₅ and E₆ = E₅. Fixes 63 and 65 go to the ledger. L-12 reverts to C-5.6's text.
- **The C-6 model.** Its `div`/`mod` lemmas (`Values6`, `tcost6_div`, `tcost6_mod`, `Vec6`) move to `NotInScope` at C6-FT, per C-6.3 Δ-A1's withdrawal clause.
- **Results stated over L₆ ⊋ L₅.** C6-1, C6-E1 and the coop grades transfer exactly (`gradeCoop6_up`). The nc grades transfer by embedding C-5 host runs as Core6 host runs via `mor56` (`reachable_up_C56`, `evCharges6_up`) [IA]. That is an M6 note for C6-FT, not a new theorem.
- **§4 rows that depended on A1** (RK W2; RZ `ttl`; C3; C4; V3-I5) revert to their C-5.6 verdicts, except RK W2, which becomes a **conditional construction gain** (§4.9).
- **C6-A1's template is not a C-6 template:** it uses `div`/`mod`. It remains evidence about what `div`/`mod` would buy.

`[amended by R-11]`

`[A9] [src: C-6.7 §1 Δ-A1, lines 112–118]`

- **Corrections to my C-6.6 sketch** [accepted]:
  - (1) the carry let needs the disjunct `q = z`, since TC paths have length ≥ 1 (FS-4.3);
  - (2) the walk starts at `∃z. CZero(z)`, since a constant is not a safe TC start (issue 34);
  - (3) the chain upkeep is graded against **W7 (flush) and W8 (compaction)**, not "W6/W7".
- **RocksDB W2:** missed → met, as a **construction gain on frozen C-5.6** (regression-like evidence, designer-sourced), credited to no Δ (§4.9 row 1).
- **Cost recorded:** the encode is O(1) but large, about 1.2·10⁵ to 2.2·10⁵ E₅. The carry part adds about 41 E₅ per unit of carry. The current-state `get` rises from O(1) to the W4 bound (L-133, unchanged).
- **Side effect not graded** (L-135, U-33): iterators fold operands of pinned versions. Shrinking the chain at compaction can make a pinned iterator's carry exceed the chain, which gives a wrong value. Shrinking only at `release_iterator` costs O(freed entries) against W6's O(R). A never-shrinking chain costs O(peak entries) space against W10's O(n). This must be settled before any W5/W6/W10 claim for this template.

---

## 1. Clauses of F₆ that differ from the frozen bases

### FS-0. Declared boundaries [Δ-B]

`[A10] [src: C-6 §1 Δ-B, lines 570–581; incorporated by C-6.2 Δ-B "as in draft 1"]`

**FS-0, new paragraph (added):**

> **Declared boundaries of F₆ [Def; Eng].** F₆ does not provide, by design:
> - **B1** concurrent commit streams, concurrent-history specifications (L-1, L-18), or progress vocabulary (L-50). A refinement layer (an implementation subject refining an atomic specification subject) is future work above the core;
> - **B2** function-valued arguments (C-5.6 Δ6). An observer witness channel (U-1) is unresolved;
> - **B3** template-level quantities about the device I/O or layout of an FS-16 backend (FS-16.6). I/O of an engine modelled at S level is expressed by S-level counts (G-1(b)) or by `probe_𝔅` (Δ-K8). A physical-design layer pairing templates with backends is above the core;
> - **B4** a clock (L-13). FS-16 may quantify over meta-level time (Δ-P3's `δ`), which no formula reads. Upper bounds on environment step rates are schedule assumptions, not template properties;
> - **B5** failures that carry data (PROTOCOL G-8);
> - **A3** substring, containment, `Str → Int` and decimal formatting;
> - **A4** reals, transcendental functions, lcm/Π aggregates, and super-polynomial outputs;
> - **K7** observer state across calls. Merging R ordered runs under a visibility predicate (an LSM iterator) is presented as operations on iterator entities with per-run cursor heads (G-4 step presentation), a pattern above the core;
> - **P7** erasure and no-residue guarantees, which belong to an optional backend class above FS-16.

`[A11] [src: C-6.2 §1 Δ-B, lines 447]`

As in draft 1 (B1 to B5, A3, A4, K7, P7), with one change: **A3** now also lists `Int → Str` conversion, since `iser` is not adopted [C-6.2: R16 N9].

### FS-12.1. Run length [Δ-K3, Fix 99]

`[A12] [src: C-6.4 §1 Δ-K3, lines 124–126, 128]`

**FS-12.1, run length** [Def; Fix 99; C-6.4: M6 2]:

> "R implements S" is applied to whole induced runs. For a host run with induced S-run ρ̂, R's execution `exec_R(ρ̂)` has **exactly one step, with its reference charges (FS-12.5), per induced step**: `|exec_R(ρ̂)| = |ρ̂|`. A grade check that pairs host events with reference steps is defined only when the lengths agree. A reference that produces fewer step charges has **failed** to implement S on ρ̂; it does not satisfy the check vacuously.

[Src] The C-5 and C-6 grade checks pair records by `zip` (`C5/Coop5.lean`, `coopRecords5`: `R.exec w ρh`). `gradeCoop6` checks the host-side length (`(induced6 …).length == ρ.length`), but not the reference side. So a model `RefModel` must also satisfy `(R.exec w ρh).length = ρh.length`. That requirement belongs to M6-5's next step and is recorded as such; this draft makes no claim that it is done.

`[A13] [src: C-6.5 §1 Δ-K3, lines 97]`

- **Fix 99 (model obligation restated)** [C-6.5: V20 E6]. A reference execution with fewer step charges than `|ρ̂|` **fails** the grade check. The present checks either truncate by `zip` (`C5/Coop5.lean` `coopRecords5`; `C6/Coop6.lean` `Z6`), or substitute zero charges by `getD` (`C6/NcRun6.lean` `ncRecords6`) [Src, as reported by V20]. Neither is faithful. F-85 requires an explicit length test.

### FS-12.5. Resolution for newly live blocks [Δ-K6, Fix 96]

`[A14] [src: C-6.4 §1 Δ-K6, lines 134, 136; replaces C-6.3 Δ-K6 clarification]`

> **Resolution [Eng; Fix 96].** A block that becomes live at `t̂` only to hold R's canonical output is not counted in `wlive_R`.

**Label.** This **resolves** an ambiguity in frozen FS-12.5 (SQ §10 item 2): the literal "every word of a newly live block" could count an output block. It is **not** the literal reading. Every other part of FS-12.5's definition stands: differing words in blocks live at both boundaries, newly live non-output blocks, and 1 per freed block.

### FS-12.6 and FS-12.9. `probe_𝔅` [Δ-K8, Fix 109]

`[A15] [src: C-6.8 §1 Δ-K8, lines 118–175; replaces every earlier Δ-K8 text]`

**Fix 109 replaces Fix 108, and with it every earlier text of Δ-K8** (C-6 Fix 69, C-6.2 Fix 73, C-6.3 Fix 81, C-6.7 Fix 108). This is the complete clause.

**FS-12.6, new measure:**

> **Device heads [Def].** A template K may declare a set `𝔅_K` of its own registered heads as **device heads**: heads that model the challenge's device. `𝔅_K` is part of K and fixed for K's life. `WIT_j`, `ARG_i`, relation variables and `ΔX` are never device heads.
>
> **`probe_𝔅(φ, b)` [Def].** It is defined by the recursion of FS-12.7 as in frozen C-5.6 (E₅), with these replacements:
> - **(R1)** every constant summand, term cost `tc`, comparison `cmp`, `cells_u` charge and index charge is 0;
> - **(R2)** every row that probes a head `R ∈ 𝔅` (rows (A1) to (A3), whichever applies, including probes reached through negation, TC edges, IFP stages, aggregate bodies and let bodies) charges, **for each probe, `max(1, |M|)`**, where `M` is the set of `R`-tuples the probe matches;
> - **(R3)** every row that probes any other relation charges 0;
> - **(R4) row (TC)(i)** (both ends ground):
>   - let `m := min(Fwd_until(s̄, t̄), Bwd_until(t̄, s̄))`, the step sums of FS-12.7;
>   - for the forward direction, consider the nodes of `Exp(s̄)` with `lev < d⁺(s̄, t̄)`, listed in an order of non-decreasing `lev`;
>   - let `P_F` be the **maximum, over all such orders**, of the sum of the nodes' expansion charges under (R1)–(R3) (the **probe sum**) of the shortest prefix whose `fx`-sum is at least `m` (or of the whole set, if its `fx`-sum is below `m`);
>   - `P_B` is the same for the backward direction, with `bx`;
>   - the row charges **`P_F + P_B`**;
> - **(R5)** every other row keeps its enumeration structure (`Enum`, `gen`, IFP stages, TC reachable sets) and charges the `probe_𝔅` values of its subformulas.
>
> For a query, `probe_𝔅({ū : φ}) := probe_𝔅(φ, ∅)`.
>
> **Per event [Def].**
> - For an honest invocation `t`, `probe_𝔅(t)` is the sum of the `probe_𝔅` values of the formulas and queries that `work_H(t)` charges. **It also includes those of the members of `𝒢` that FS-12.6 step 9 excludes from `work_H` under `ν = up-to-veto`** (those reported separately there). The non-formula charges (`‖args‖`, `|Z|`, cells of `Δ`, index updates) are dropped.
> - For an honest observer evaluation of `Q_q[θ]`, `probe_𝔅(t) := probe_𝔅(Q_q[θ])`.
>
> **Quantification [Def].** `probe_𝔅(t)` is defined at every honest event of every host run under the declared χ: every invocation and every observer evaluation. A bound on it is a claim of FS-12.9's form, with exactly FS-12.9's quantifiers, which are:
> - for every allocator of FS-0's class;
> - for every **presentation** of each step's `Set` and `Map` arguments (Fix 57);
> - for every **fresh-numbering bijection** (Fix 58);
> - for every outcome that the operation's presentation allows, **demonic choices included** (FS-13 outcomes and failure labels, and every witness the guards admit);
> - for every host run;
> - at every honest event.
>
> Where E's recursion is defined over a set or takes a maximum, `probe_𝔅` uses the same set and the same maximum.

[IA] `probe_𝔅` contains no `cells_u` and counts matched tuples, so it is invariant under Ident renaming and independent of `w_H`. The bijection quantifier is therefore harmless, but it is stated so that G-1 (i) holds verbatim.

**FS-12.9, new sentences:**

> A bound on `probe_𝔅(t)` is a claim about a quantity the construction defines: reads of tuples of K's device heads, as E₅'s recursion charges them. It is an upper bound for any evaluator that realises E₅'s plan, and it does not total any particular evaluator's reads (L-123). It is **not** a bound on the I/O of the construction's own storage (an FS-16 backend, whose layout no template can read, FS-16.6), or on bytes or blocks on a medium. A case that uses it **reports that I/O separately**, stating it as unexpressed at template level. E₅'s hash indexes on registered heads are free and are not heads (L-136).

**Why `max(1, |M|)` is kept, though no verdict forces it [Eng; C-6.8: G1p 3].**
- A bound on `probe_𝔅` is used as an **upper bound** on device reads. Under a bare `|M|`, a probe that finds nothing is free, so an absence test on a device head costs 0 although the device must be read to establish absence. A template could then convey device-resident information (absence) at no count.
- `max(1, |M|)` closes that for "met" grades. It can never turn a miss into a met grade.
- It is not a separate addition under F1. It is the choice of charge inside the forced addition, and the validator classifies it so ("the same addition with a smaller empty-probe charge, not a weaker kind of addition").
- A template that needs absent keys to be cheap guards the probe with a filter head that the challenge allows as memory-resident (PROTOCOL (b)).
- **U-14 stays closed** (charge 1).

**Status under F1 to F3: forced at sub-item level** [Eng; C-6.8: G1p 1].
- **(i) Single cause.** Among foundation changes, only Δ-K8 is needed. PROTOCOL C6-G1 is a grading rule, and `𝔅*` is a case-level declaration (C6-G1′ §6).
- **(ii) Shown at the level of the original verdict.**
  - V3-C5's sub-item verdicts are "not expressible" (F-028 D-1). C6-G1′ shows, by a validator on the presented L₅ template plus a declaration, that they become "expressed, missed": range-scan I/O, and per-`get` I/O under R1.
  - The figures are [Eval-Py], and the general claim is [IA] by the LET-Σ row reading. That is the level at which F-028 graded the original.
- **(iii) No weaker alternative** (C6-G1′ §6):
  - frozen C-5.6 defines no such count;
  - an E₅ work grade is not a read count;
  - the V3-C7 descent route does not fit `K_lsm`;
  - a step presentation of `get` changes its signature.
- **No case outcome changes.** The forced change is at sub-item level, and the "(bound not expressible)" annotation narrows to Bloom (and to per-`get` under R2).

`[amended by R-10]`

### FS-12.9. χ stated [Δ-K3]

`[A16] [src: C-6.2 §1 Δ-K3, lines 236; draft 1 sentence restated by C-6.2; see issue A6]`

> Every grade claim made in or about F₆ **states its χ**. An unqualified claim is read with χ = nc, as in C-4.12. Until C6-K3 (§3.7) is discharged, a positive claim at χ = nc is labelled [IA] [Def].

`[amended by R-6]`

`[A17] [src: C-6.2 §1 Δ-K3, lines 238]`

Note on X-ORD [IA]. Order links written only by τ = frozen template programs cannot be written by foreign principals (FS-3 permanence). No `reset` step exists in C-6.2, so the system cannot remove them either. [C-6.2: R16 C2]

`[A18] [src: C-6.5 §1 Δ-K3, lines 95]`

- **C6-K3 complete.** See §0.7. U-17 is answered positively for `K_map`: χ = nc does not refute its positive grade [MC-C6, as reported]. Positive grade claims for **other** templates at χ = nc remain claims to be proved per template [Def].

### FS-12.9 and FS-12.12. Induced step of an honest event [Δ-K3, Fix 98]

`[A19] [src: C-6.4 §1 Δ-K3, lines 113–120, 122]`

**FS-12.9 / FS-12.12, induced step of an honest event** [Def; Fix 98; C-6.4: M6 1]:

> An honest invocation event `κ` at state `σ` **contributes the step that FS-12.12's induced-run list assigns to it**:
> - `rz(σ, κ)` if `κ` is admitted and `rz(σ, κ) ≠ stutter`;
> - `(o, ā)` if it failed with a label in `⋃_ℓ λ_o(ℓ) ∪ Λ_w`;
> - otherwise nothing.
>
> FS-12.9's "every honest event `t` at induced step `t̂`" refers to that step, and an honest event that contributes none is excluded (FS-12.9, "Events with no induced step").

[IA] For a template satisfying A2's τ-clause (frozen C-4.12 line 1472: if κ is an invocation of `τ(o)[θ]` on `in(arg)`, then `rz(σ, κ) = (o, arg)`), the contributed step is `(o, ā)`. A2 is part of every accommodation, so for every template about which a grade is claimed, the two readings agree. For a template that violates the τ-clause no grade is claimed, but the definition above still makes FS-12.9 well defined.

`[A20] [src: C-6.5 §1 Δ-K3, lines 96]`

- **Fix 98 (amended).** The three-case list covers honest **invocations**. FS-12.12's third bullet, `(q, ā)` for each honest observer call, is unchanged [C-6.5: V20 E5].

`[A21] [src: C-6.8 §1 Δ-K3 note, lines 179]`

F-85's length test is now in the model (`RunLenOK`, `gradeCoop6L`, `gradeNc6L`, `C6/RunLen6.lean`) [MC-C6, as reported]. For F₆, the positive grades are `kmap_grade_coop6L` and `kmap_grade_nc6L`, and the negative ones `slowfail_grade_false6L` and `slowfail_grade_false_nc6L` (FAITH6 F-54, F-73.n). The unsuffixed forms (`gradeCoop6`, `gradeNc6`, `kmap_grade_nc6`, `kmap_grade_nc6_tau`) are about the weaker check without the length test. They are faithful only for references with `RunLenOK` (for example `RHash7`, by `runLen_rhash7`). `nilRef` shows the gap.

### Guidance. Position head [Δ-K6]

`[A22] [src: C-6 §1 Δ-K6, lines 342; incorporated by C-6.2 Δ-K6]`

> **Pattern: a position head.** A TC or IFP ranges over `D`, so a TC whose tuples carry a computed rank, offset or counter reaches only values already in `D` (C-5.6 Δ9, "Computed values never enter the local domain"). A template that needs walk counters or ranks keeps a **position head** `Pos(i)`, `0 ≤ i < N`, maintained at O(1) per insert or delete, which puts `0..N−1` into `D`. Its space is O(N). **Caveat (X-ORD §3.4):** if `N` counts multiplicities and the reference's space is O(distinct values), `Pos` breaks `space_H`; ranks of arbitrary values can instead be computed by LET-Σ over stored per-node offsets, which needs no `Pos` (X-ORD §2.2) [IA].

### FS-16.5. Crash kinds and exclusive access [Δ-P1]

`[A23] [src: C-6.2 §1 Δ-P1, lines 272–277; incorporated by C-6.3 "unchanged from C-6.2"]`

**FS-16.5, FA-4 (replaced):**

> - **FA-4w Power crash** [Assum]. One fail-stop process. At a `crash(power)`, all volatile state (process memory, OS buffers, device caches) is lost, and the medium becomes an outcome of the declared crash model (FA-2 or FA-2T) over the durable image and the pending writes.
> - **FA-4p Process crash** [Assum]. At a `crash(proc)`, the process's volatile state (its handles included) is lost. The device state (durable image, pending writes, namespace, and the OS's record of unreported writeback errors) is unchanged.
>
> Both: reads are exact; the address space is unbounded; resource exhaustion is a fault (D7).

`[A24] [src: C-6.3 §1 Δ-P1, lines 209]`

**FS-16.5 FA-4w and FA-4p:** unchanged from C-6.2. Their content: a power crash loses all volatile state and puts the medium into a crash-model outcome; a process crash loses process state and handles but leaves the device state unchanged, including the OS's record of writeback errors and the page cache.

`[A25] [src: C-6.4 §1 Δ-P1, lines 144–147; Fix 91]`

**FS-16.5, new FA-EX (referenced from FA-4w and FA-4p)** [Assum; Fix 91; C-6.4: V19 C2]:

> - **FA-EX Exclusive access.** No process other than the **implementation's processes** (the current one and every earlier, dead one) opens, writes, flushes or syncs the backend's files or directories.
> - An **`err` failure event** is an `err` reported to any of the implementation's processes. With FA-EX, every reported writeback or namespace failure is reported to the implementation: to a handle open at the failure (FA-1′(e), first sentence), or, if every such handle died unreported, to the next flush through any later handle of the implementation (FA-1′(e), second sentence).

`[A26] [src: C-6.4 §1 Δ-P1, lines 149; issue B1]`

**FA-4w** (amended): "… One fail-stop process **at a time**; FA-EX holds." The rest is as in C-6.3.

### FS-16.1. Failure events and recoveries [Δ-P1]

`[A27] [src: C-6.2 §1 Δ-P1, lines 279, 281–282; third bullet not copied (issue B8)]`

**FS-16.1, failure events and durability (new) [Def]:**

> - A **failure event** is a `crash(proc)` (kind proc), a `crash(power)` (kind power), or a flush or `dsync` that completes with `err` (kind **power**) [Fix 75]. The kinds are ordered proc < power.
> - A **recovery** begins after a failure event and ends when the implementation resumes or faults for good. Its **kind** is the greatest kind among the failure events since the previous completed recovery (or since the start), and its **failure time** `t_c` is the time of the first of them.

`[amended by R-4]`

`[A145] [src: C-6.2 §1 Δ-P1, lines 283; only its last two sentences are live (group B13)]`

> - A state `σ_j` is **κ-durable at time t** iff every recovery whose first failure event occurs at or after `t` and whose kind is ≤ κ either resumes at some `σ_k` with `k ≥ j` or does not complete. "Durable" in C-4.12's text means power-durable. Power-durable implies proc-durable [Def].

`[A28] [src: C-6.3 §1 Δ-P1, lines 211–214, 216; issue A4]`

**FS-16.1, failure events and recoveries:** unchanged from C-6.2 (Fix 75):
- failure events are `crash(proc)` (kind proc), `crash(power)` (kind power), and an `err` from a flush or namespace operation (kind power);
- a recovery's kind is the greatest kind among the failure events since the previous completed recovery;
- its failure time `t_c` is the time of the first of those events.

Durability is now defined in Δ-P3(ii).

`[amended by R-4]`

`[A29] [src: C-6.4 §1 Δ-P1, lines 151]`

**Failure events and recoveries:** as in C-6.3 (Fix 75), with `err` read as above.

### FS-16.4. Acknowledgement points and recovery [Δ-P1]

`[A30] [src: C-6.3 §1 Δ-P1, lines 218–220]`

**FS-16.4, acknowledgement points.** `ackAt^proc ≤ ackAt^power`. A write of `M.prog` has **landed** iff it is part of the durable image once SC-9(i)'s store-wide flush has completed with `ok` [Def; C-6.3: R17 E5].
- **SC-2p:** if every write that `M.prog` issues up to `ackAt^proc` has landed, recovery yields σ′ or a later state.
- **SC-2w:** C-4.12's SC-2 at `ackAt^power`.

`[A31] [src: C-6.4 §1 Δ-P1, lines 153]`

**SC-2p, "landed"** [C-6.4: V19 E1]: a write has **landed** iff the durable image holds its intact value once **SC-9(ii)**'s store-wide flush has completed with `ok`. A torn write has not landed [C-6.4: V19 E2].

`[A32] [src: C-6.3 §1 Δ-P1, lines 222–226]`

**SC-9 Recovery** (every recovery) [Def; C-6.3: R17 C3, E7]:
- (i) list every directory the backend uses, and so find every file in them, including files that a dead process created;
- (ii) issue a store-wide flush: every such file, then a `dsync` of every such directory. If any reports `err`, SC-8 applies;
- (iii) establish SC-DR's convergence (Δ-P4);
- (iv) read the durable image (by DurableRead, or by ordinary reads once converged), recover from it, and resume.

`[A33] [src: C-6.4 §1 Δ-P1, lines 155]`

**SC-9 Recovery:** as in C-6.3, steps (i) to (iv), with (iii) as amended in Δ-P4.

`[A34] [src: C-6.5 §1 Δ-P1, lines 103–109; Fix 105; replaces C-6.4 paragraph]`

> [IA] After SC-9(ii)'s `ok`:
> - every pending write whose writeback did not fail has landed (FA-1′(b));
> - every write whose writeback failed is in an FA-2 or FA-2T fate (FA-1′(c)).
>
> So the durable image is an **FA-2 (CrashSubset) or FA-2T outcome** over the durable image and the pending list. Under FA-2T this assumes TornDetect. After SC-DR, reads return that image, and by SC-RM no program or observer computed on stale content beforehand. A backend correct under FA-2 or FA-2T (and SC-1m for delayed classes) therefore recovers as after a power crash at `t_c`.
>
> **A backend proved only under an ordered crash model (`fmOrdered`, or a prefix model such as RZ's AOF model) does not carry over under FA-1′**: a failed writeback can drop a middle write while later writes land. FA-1′(c) is meaningful only for per-write crash models (FA-2, FA-2T). A deployment that declares an ordered model must also declare FA-1 (no failed writebacks), or prove its backend under FA-2 [Def; Fix 105].

### FS-16.4 and FS-16.5. The namespace [Δ-P2]

`[A35] [src: C-6.2 §1 Δ-P2, lines 309; incorporated by C-6.3 "unchanged from C-6.2"]`

**FS-16.4 (as draft 1).** A backend's device actions are per file (`write(f, a, v)`, `flush(f)`). Namespace actions are `create(f)`, `unlink(f)`, `rename(f, g)` and `dsync(dir)`. FS-16.6 is unchanged.

`[A36] [src: C-6.3 §1 Δ-P2, lines 232]`

**FS-16.4:** unchanged from C-6.2 (`create`, `unlink`, `rename`, `dsync`; FS-16.6 unchanged).

`[A37] [src: C-6.3 §1 Δ-P2, lines 234]`

**FS-16.5, FA-NS** [Assum]:

`[A38] [src: C-6.5 §1 Δ-P2, lines 113–115; Fix 104]`

**FA-NS(a)** (Fix 83, Fix 78, amended by Fix 104):

> A namespace action is power-durable once it and every earlier action it depends on have had every changed directory synced by a `dsync` that completed with `ok`. FA-1′ applies to `dsync` as to `flush`. A `dsync(dir)` reports `err` **if** an I/O failure affected a namespace action in `dir`, and **only if** an I/O failure affected a namespace action **on `dir`'s file system** since that file system's last remount (FA-NS(e)).

`[A146] [src: C-6.2 §1 Δ-P2, lines 315; incorporated by C-6.3 FA-NS(b) "as in C-6.2 Fix 77" (group B14)]`

>   - (b) Two namespace actions are **dependent** if both name a common path, or one names a file the other creates. At a `crash(power)` (or after an `err` on a `dsync`), the namespace is the durable namespace updated by a subset `A` of the non-durable namespace actions, applied in issue order, where `A` is **closed under earlier dependent actions**: if an action is in `A`, every earlier action it depends on is in `A` [Fix 77]. Each `rename(f, g)` in `A` is atomic: `g` denotes its old file or `f`'s file, never neither (when `g` existed).

`[A39] [src: C-6.3 §1 Δ-P2, lines 236–237]`

- **(b)** Dependency (a common path, or one action names a file the other creates) and crash outcomes are as in C-6.2 Fix 77: dependency-closed subsets of the non-durable actions, applied in issue order, with `rename` atomic. Under (a), the durable set is itself dependency-closed, so the outcome is well-defined [IA].
- **(c)** Content and names are independent. **(d)** At `crash(proc)` the namespace is unchanged.

`[A40] [src: C-6.4 §1 Δ-P2, lines 176–179; Fix 97]`

- **(e)** (Fix 84, amended by Fix 97) [C-6.4: V19 N6]:
  - after a `dsync` or a namespace action on a file system reports an **I/O failure** (`EIO` or an equivalent, **not** `EEXIST`, `ENOENT` or other ordinary outcomes; exhaustion such as `ENOSPC` is a D7 fault), every later `dsync` and namespace action on that file system reports `err` until a remount;
  - after a remount **that does not alter the namespace**, the visible namespace equals the durable namespace;
  - a namespace repair that alters names (for example `fsck` moving or truncating files) is **corruption outside every declared CM**, about which the backend claims nothing. A backend should verify at recovery that the files its own records name are present, and fault otherwise [Eng].

### FS-16.4 and FS-16.5. Deployment declaration, latency, timeliness [Δ-P3(i)]

`[A41] [src: C-6.2 §1 Δ-P3(i), lines 323–330; incorporated by C-6.3 Δ-P3(i)]`

**(i) Deployment declaration (FS-16.4, new paragraph):**

> An implementation of F₆ declares, with its backend:
> - its crash model (FA-2 or FA-2T) and its corruption model, if any (Δ-P5);
> - FA-1 or FA-1′;
> - a **commit-class map** `cls` that assigns each registered program a class pair `(c^proc, c^power)`. Each component is `durable`, `delayed(δ)` (with `δ > 0` a meta-level duration) or `delayed(∞)`. The default is `(durable, durable)`.
>
> **Every meta-commit has class `(durable, durable)`** [Fix 72]. `cls` is not part of any state.

`[A42] [src: C-6.3 §1 Δ-P3(i), lines 248–250; Fix 88]`

As in C-6.2 Δ-P3(i): crash model, CM, FA-1 or FA-1′, and a class map `cls`, with meta-commits `(durable, durable)` (Fix 72). Added [Fix 88; C-6.3: R17 C1, E2]:
- **Class order.** Order the classes `durable < delayed(δ) < delayed(δ′) < delayed(∞)` for `δ < δ′`. Every declared pair must satisfy `c^proc ≤ c^power`.
- **Minimum delay.** Every declared `delayed(δ)` has `δ ≥ λ`, the latency of FA-8.

`[A43] [src: C-6.2 §1 Δ-P3(i), lines 334–336; incorporated by C-6.3 "unchanged from C-6.2"]`

**FS-16.5, FA-8 (revised; latency only) [C-6.2: R16 N2]:**

> - **FA-8 Latency** [Assum]. A flush or `dsync` completes (with `ok` or `err`) within a declared latency `λ`.

`[A44] [src: C-6.3 §1 Δ-P3(i), lines 254–256]`

**SC-10 Timeliness** [Def; C-6.3: R17 E2]. For each released response `r` and each kind κ with `γ_κ(r) = δ < ∞`:
- **for κ = power:** the implementation issues, no later than `t_r + δ − λ`, flushes and `dsync`s that, if they complete with `ok`, make `s_r` power-durable;
- **for κ = proc:** it **issues** every write that `s_r`'s commits buffered in process memory no later than `t_r + δ`. For κ = proc a flush is not required; issuing is what makes a state proc-durable (SC-2p).

`[A45] [src: C-6.4 §1 Δ-P3(i), lines 183; Fix 100]`

**(i) SC-10 (amended)** [Fix 100; C-6.4: V19 E8]. As in C-6.3, plus: `sync` events run between commits (FS-16.4's serial bullet). The implementation therefore **does not start** a commit that could run past an SC-10 deadline; it **delays** that commit until the required `sync` has completed. Each declared δ must leave room for this: `δ ≥ λ + ` the longest commit program's duration [Eng].

### FS-16.1. Epochs, lineage, liveness, durability, binding [Δ-P3(ii)]

`[A46] [src: C-6.3 §1 Δ-P3(ii), lines 260–272; Fix 80]`

> **Epochs [Def].**
> - An execution starts in epoch 0, with states `(0, 0), (0, 1), …` produced by its commits.
> - When a recovery completes by resuming at state `(e′, j)`, a **new epoch** `e` begins, with **resumption point** `ρ_e := (e′, j)`. The state it resumes at is named `(e, j)`, and the commits of epoch `e` produce `(e, j+1), (e, j+2), …`.
> - Names of the form `(e, i)` with `i ≤ j` are **identified** with the parent's: `(e, i) ≡ (e′, i)`.
> - The **lineage order** `⊑` is the least preorder with `(e, i) ⊑ (e, i′)` for `i ≤ i′`, closed under `≡`.
>
> The ancestors of any one name are totally ordered by `⊑` [IA: each epoch has one parent and one resumption point].
>
> **Head and liveness [Def].** For a recovery `R`, the **head** `h(R)` is the newest state of the epoch current at `R`'s failure time. A state `s` is **live at `R`** iff `s ⊑ h(R)`. Liveness at `R` depends only on what happened before `R`, so the definitions below are not circular.
>
> **κ-durability [Def].** A state `s` is **κ-durable at time `t`** iff every recovery `R` whose first failure event occurs at or after `t`, whose kind is at most κ, and at which `s` is live, either resumes at a state `s′` with `s ⊑ s′` or does not complete. Power-durable implies proc-durable.
>
> **Grace [Def]:** as in C-6.2, now over named states: `γ_κ(r) := max{δ : s_i ⊑ s_r, s_i not κ-durable at t_r, c_i^κ = delayed(δ)}`, with `max ∅ = 0`. Here `s_r` is the newest state `r` reveals, and `s_i` ranges over the states on its lineage produced by commits κ_i. Grace refers to durability later in the same execution. Like every D-clause, it is a predicate on whole executions (R17 §3.1) [Def].

`[A47] [src: C-6.6 §1 Δ-P3(ii), lines 134; Fix 106; replaces C-6.3 line 274 (issue B9)]`

> **κ-binding [Def].** A response `r` is **κ-binding at a recovery `R`** iff **`t_r + γ_κ(r) < t_c(R)`** and `s_r` is live at `R`.

`[A48] [src: C-6.3 §1 Δ-P3(ii), lines 276]`

> **Floor [Def].** The states of the κ-binding responses at `R` are all `⊑ h(R)`, so they lie on one chain. `a*_κ(R)` is the `⊑`-greatest of them, or `(0, 0)` if there are none.

`[A49] [src: C-6.3 §1 Δ-P3(ii), lines 278]`

**Lemma [IA].** By the class order, `γ_proc(r) ≤ γ_power(r)`: every state that is not proc-durable is not power-durable either, and `δ^proc_i ≤ δ^power_i`. Hence a response that is power-binding at `R` is also proc-binding at `R`.

`[A50] [src: C-6.6 §1 Δ-P3(ii), lines 136]`

Everything else in C-6.3 Δ-P3(ii) (epochs, liveness, κ-durability, grace, the floor) is unchanged. The lemma "power-binding implies proc-binding" still holds, since it compares graces only.

`[A51] [src: C-6.4 §1 Δ-P3(ii), lines 187–195; replaces C-6.3 consistency paragraph]`

> **Consistency [IA].**
> - (1) **The invariant holds by definition.** κ-binding requires liveness, so every binding state is `⊑ h(R)`, and `a*_κ(R) ⊑ h(R)`. D2′ never demands a state outside the current lineage. No induction is needed.
> - (2) **Satisfiability** is the substantive part. An admissible implementation meets D2′ because each κ-binding `s_r` is in the durable image (for κ = power) or is recovered by SC-9 (for κ = proc) whenever a recovery of kind ≤ κ begins while it is live. That rests on:
>   - D3′, D4′ and SC-10 under FA-8;
>   - **exact reads within an epoch** (SC-RM), so the pending writes are those of the commits on the lineage;
>   - **implementation-owned errors** (FA-EX), so every loss of a pending write raises the recovery to power kind;
>   - the backend's crash correctness (C-4.12 `Correct`, and SC-1m for delayed classes).
>
>   R17-C1's and V19-C2's traces are re-run in C-6.3 Δ-P3(ii) and in Δ-P1 above.

### FS-16.3. The contract [Δ-P3(iii)]

`[A52] [src: C-6.3 §1 Δ-P3(iii), lines 305–309]`

> - **D1:** C-4.12's D1. After any failure events and interrupted recoveries, resume at a state of the current lineage (`⊑ h(R)`), restored as a whole, or do not resume (D7).
> - **D2′:** a recovery `R` of kind κ resumes at some `s′` with `a*_κ(R) ⊑ s′ ⊑ h(R)`.
> - **D3′:** `ok(κ_i)` is released only once `s_i` is κ-durable for every κ with `c_i^κ = durable`.
> - **D4′:** every other response `r` is released only if, for each κ, every state `s_i ⊑ s_r` that is not κ-durable at `t_r` has `c_i^κ ≠ durable`. C-4.12's D4 consequences are kept.
> - **D5, D6, D7:** unchanged.

`[A53] [src: C-6.5 §1 Δ-P3(iii), lines 123–128; Fix 86, amended by Fixes 94 and 103]`

> - **D8′ Mint reservation.** Let `σ_d` be the newest power-durable state on the current lineage at time `t`, and let `σ` be the newest state that a response `r` released at `t` reveals.
>   - If `r` **contains** an Ident `z`, **or `r`'s request names `z`**, and `z ∈ Alloc(σ) \ Alloc(σ_d)`, then `z` is durably reserved before `r` is released.
>   - A request-named `z ∉ Alloc(σ)` needs nothing. That is the frozen R1 exemption.
>   - A reservation is recorded outside every state, and the record is power-durable and recoverable under the declared crash model and CM.
>   - After any recovery the allocator never chooses a reserved Ident.
>   - Reservations are written only by commit programs or by maintenance (Fix 102), never during an observer evaluation.

`[A54] [src: C-6.5 §1 Δ-P3(iii), lines 130]`

**Consequence [IA].** Any observer released after a delayed-class mint may name the minted Ident, and observers cannot write. So an implementation meets D8′ only if **every Ident minted by a delayed-class commit was reserved before that commit's response, or any later response, is released**. In practice the mint must come from a range reserved ahead (reserve-ahead, C-6.2's two-slot design). With every class durable, D8′ stays vacuous: every `z ∈ Alloc(σ)` of a revealed state is in `Alloc(σ_d)`.

`[A55] [src: C-6.2 §1 Δ-P3(iii), lines 366; kept by C-6.3 ("two-slot design stands")]`

- **A sufficient design for D8′** [Eng; C-6.2: R16 N4]: an increasing allocator whose power-durable high-water mark `m` is kept in a **two-slot record with a checksum and a sequence number**. Each raise writes the inactive slot, then flushes. Recovery takes the valid slot with the larger sequence number and faults if neither is valid. A raise by `B` costs one durable write per `B` reservations. A single in-place mark is **not** sufficient under FA-2T: a torn overwrite can lower it (R16-N4).

`[A56] [src: C-6.3 §1 Δ-P3(iii), lines 318]`

- D8′'s two-slot design (C-6.2) stands; R17 §3.1 checked it as sufficient.

### FS-16.6 and FS-16.4 serial bullet; maintenance [Δ-P3]

`[A57] [src: C-6.2 §1 Δ-P3, lines 368; incorporated by C-6.3]`

**FS-16.6 (amended):** a commit's class, the binding floor, any grace and any reservation are added to the things that no formula, decoder, guard or core admission rule reads. [C-6.2: R16 E3]

`[A58] [src: C-6.2 §1 Δ-P3, lines 370; incorporated by C-6.3]`

**FS-16.4, serial implementations (amended):** "at or after `ackAt^κ` for each κ with `c^κ = durable`. For a delayed component, release may come once the program has issued its writes, and SC-10's flushes are maintenance."

`[A59] [src: C-6.3 §1 Δ-P3(iii), lines 320]`

**FS-16.6, FS-16.4 serial bullet:** as in C-6.2. Epoch names, the binding floor, graces, classes and reservations are unreadable by formulas.

`[A60] [src: C-6.4 §1 Δ-P3(v), lines 217]`

> - **FS-16.4 serial bullet (amended):** `sync` events and maintenance flushes of disjoint files **between** commits keep an implementation serial.

`[A61] [src: C-6.5 §1 Δ-P3(v), lines 140; Fix 102; replaces C-6.4 "Maintenance files" (issue B10)]`

> **Maintenance outside `M.prog`, `M.prog^d` and `M.repair`** (writes and flushes between commits) may write **only implementation data that `M.recover` does not read**, for example D8′'s reservation record, which only the allocator reads. Any other maintenance, such as an in-place snapshot or checkpoint that recovery reads, is `M.prog` of an empty commit (C-4.12's route), subject to Fix 93. FS-16.4's serial bullet as amended in C-6.4 allows only these maintenance flushes. `TraceC6` (proposed) must distinguish the two.

### FS-16.7. Identity and targets [Δ-P3(iv)]

`[A62] [src: C-6.2 §1 Δ-P3(iv), lines 374–383; incorporated by C-6.3; issue B3]`

| Guarantee | C-6.2 status |
|---|---|
| **External no-ABA, contained form** (FS-16.7(3)): no Ident **contained in a released response** is minted again | **kept for every class** (D8′) [IA; C6-P(iii)] |
| **No-ABA, `Alloc` form** (Lean form of MC-T26(c): `persist_no_reABA5`, every `x ∈ σ.alloc` stays allocated in later system-reachable states) | **kept when every class is durable** [IA]; **lost** for delayed classes (an Ident minted by a lost commit that no response contained can be re-minted). Not externally observable: a client can name only Idents it received in responses [IA] |
| **External no-resurrection** | **binding responses only** [Def]: an Ident that a κ-binding response showed allocated and dead is never live again after a recovery of kind ≤ κ |
| **D1 whole-state recovery** | kept |
| **FS-16.7(2)** | per class, through binding (below) |
| **Authority** (revocations, seals) | kept (meta-commits durable) |
| **MC-T26(a), (d)** | unchanged in statement (no new step kind); re-proved on the extended trace model (RC-24) |
| **Allocator class (RC-36)** | reservation-reading allocators depend on history; RC-36's open half |

`[A63] [src: C-6.3 §1 Δ-P3(iv), lines 324–327]`

As in C-6.2 Δ-P3(iv), with three changes:
- "binding" means binding with liveness;
- external no-ABA concerns Idents contained in released responses **other than request-named Idents**;
- the Lean `Alloc`-form loss for delayed classes also covers `persist_no_reABA_eq5` [C-6.3: R17 E1].

`[A64] [src: C-6.5 §1 Δ-P3(iv), lines 133; issue B3]`

- The C-6.4 paragraph claiming that the `Alloc`-form loss "is not externally observable" is **withdrawn**, together with its U-24 caveat.

`[A65] [src: C-6.5 §1 Δ-P3(iv), lines 135–136]`

- The guarantee now stated is the narrower one [IA]: **no client can observe an Ident `z` denoting two entities, through any response that contains `z` or answers a request naming `z`.** A client cannot refer to a specific Ident in any other way, because a request refers to an Ident only by naming it.
- The Lean `Alloc` form (`persist_no_reABA5`, `persist_no_reABA_eq5`) remains lost for delayed classes (L-118).

`[A66] [src: C-6.3 §1 Δ-P3(iv), lines 329–333]`

**FS-16.7 targets:**
1. Every resumed state is reachable.
2. A state revealed by `r` is not discarded by any recovery of kind ≤ κ at which it is live, once `r` is κ-binding.
3. External no-ABA (contained, non-exempt) for every class, and no-resurrection for binding responses.
4. Completeness and backend independence.

`[A67] [src: C-6.2 §1 Δ-P3(iv), lines 391; not restated by C-6.3; not withdrawn]`

Items 2 and 3 assume FA-7. For `delayed(δ)` classes they also assume FA-8 and SC-10.

### FS-16.4. Multi-commit storage contract [Δ-P3(v)]

`[A68] [src: C-6.3 §1 Δ-P3(v), lines 337]`

> **Delayed programs [Def].** For a registered program whose class has a delayed component, the backend supplies a **delayed program** `M.prog^d(d, s)`, which issues the commit's writes with no flush. Durable components use `M.prog` as in C-4.12.

`[A69] [src: C-6.6 §1 Δ-P3(v), lines 159–164, 166; Fix 107; restates SC-1m in full]`

**(v) SC-1m (strengthened)** [Fix 107, amending Fix 89; C-6.6: P SF-2]:

> **SC-1m Prefix atomicity** [Def]. Let the durable image be clean, with recovery yielding `σ_i`. Let the implementation issue, with no flush in between and in order (FA-5 serial), the writes of `M.prog^d` for commits `i+1, …, m`, **followed by any strict prefix `q` of the writes of commit `m+1`** (`q` empty if no commit follows). Each `M.prog^d` receives the logical image (Fix 90). Then:
> - (a) **Power.** For every outcome of the declared crash model over this pending list, recovery yields some `σ_j` with `i ≤ j ≤ m`. If every write of commits `i+1..j′` has landed (Δ-P1; a torn write has not landed), then `j ≥ j′`.
> - (b) **Flush.** As in C-6.4: a store-wide flush that completes with `ok` after commit `m`'s writes were issued and before commit `m+1`'s first write yields a clean image from which recovery yields `σ_m`.
> - (c) **Process.** After a `crash(proc)` and SC-9, recovery yields `σ_m`: the last commit whose writes were **all** issued. Recovery never yields the partially issued commit `m+1`.

[IA] `j ≤ m` is required because a partially issued commit is not on the committed lineage. Recovering `σ_{m+1}` would put a state that no commit completed into D1's sequence. Model: `PrefixAtomic6` (`C6/PSC1m6.lean`) with `Issued` is exactly this clause [MC-C6, as reported, read]. `redoGroup6_correct` proves it for `redoGroup6`, and `prefixAtomic_durable6` for every backend when there are no delayed commits.

`[A70] [src: C-6.4 §1 Δ-P3(v), lines 213]`

> - **Logical image** [C-6.4: V19 C1]. `M.prog^d` for commit `j` receives the **logical image** `applyW(d, writes of commits i+1..j−1)`, not the visible image.

`[A71] [src: C-6.4 §1 Δ-P3(v), lines 215; Fix 93]`

> - **Mixed sequences** [C-6.4: V19 N2; Fix 93]. While writes of `prog^d` commits are pending, the implementation runs **no** commit with `M.prog` (durable-class user commits and every meta-commit) until a `sync` issued after those writes has completed with `ok`. Each `M.prog` therefore starts from a clean image, as C-4.12's `Correct` assumes.

`[A72] [src: C-6.3 §1 Δ-P3(v), lines 344]`

> **Trace model `TraceC6` (proposed) [Def].** Events: `commit` (running `prog` or `prog^d`), `sync` (a maintenance store-wide flush, SC-10), `crash(κ)`, `err`, `recover`, and `release(r, t)`. FS-16.4's fifth bullet is amended so that `sync` events **between** commits keep an implementation serial.

### FS-16.5 and FS-16.4. FA-1′, SC-8, SC-DR, SC-RM [Δ-P4]

**FA-1′ ReportedFlush** *(scaffolding heading; issue B4)*

`[A73] [src: C-6.5 §1 Δ-P4, lines 145; Fix 104]`

- **(a)** (Fix 104) A `flush(f)` or `dsync(dir)` completes with `ok` or `err`. A `flush(f)` reports `err` only if a writeback of `f` failed, or a namespace I/O failure occurred on `f`'s file system since its last remount. For `dsync`, see FA-NS(a).

`[A74] [src: C-6.4 §1 Δ-P4, lines 223; Fix 92]`

- **(b) `ok` through handle `h`:** every write to `f` issued before the flush is power-durable, **except writes whose writeback failed** [C-6.4: V19 N1].

`[A75] [src: C-6.3 §1 Δ-P4, lines 353–355]`

- **(c)** Failed writes are in crash-model fates. Their visible content may differ from their durable content until they are rewritten and covered by an `ok`.
- **(d)** DurableRead: the backend can read the durable image of file data directly.
- **(e)** **Per-handle reporting** [C-6.3: R17 N1]. A writeback failure on `f` is reported (`err`) by the next flush of `f` **through every handle that was open on `f` when the failure occurred**. If no handle has reported it yet, it is also reported by the next flush of `f` through any handle.

`[A76] [src: C-6.5 §1 Δ-P4, lines 146–147, 149; (e) restated; governs]`

- (b), (c), (d): as in C-6.4. (b) excepts every write whose writeback failed.
- **(e) Per-handle reporting: an explicit assumption** [C-6.5: V20 N1]. A writeback failure on `f` is reported by the next flush of `f` through every handle open on `f` when it occurred. If no handle has reported it, it is also reported by the next flush of `f` through any handle. **This is an assumption about the environment, encoded in M6-6 as a parameter, not derived.** It is V3-C11's P2 model. Its second sentence can fail on Linux (L-124).

[IA] Under FA-EX and (e), any write to `f` that fails while one of the implementation's handles **open on `f`** is live is reported to that handle before that handle can return `ok` [C-6.5: V20 E7].

`[A77] [src: C-6.3 §1 Δ-P4, lines 357]`

**FA-1 is FA-1′ in which no writeback fails**: by (a) no `err` is ever reported, and (b) is then HonestFlush [IA].

`[A78] [src: C-6.3 §1 Δ-P4, lines 365]`

**SC-8 ErrFault** [Def]. From an `err` on, the implementation releases no response and issues no write other than its recovery's, and recovers by SC-9. The recovery has kind power, and D2′ binds it with `a*_power`. **If the `err` came from a `dsync` or a namespace action, recovery cannot complete until a remount** (FA-NS(e); SC-9(ii) keeps reporting `err` until then) [C-6.3: R17 C2].

`[A79] [src: C-6.4 §1 Δ-P4, lines 232–234]`

**SC-8 ErrFault** (amended) [C-6.4: V19 E6, N6]. As in C-6.3, plus two additions after a namespace `err`:
- the implementation **closes every handle on that file system, or exits**, so that a remount can proceed;
- **after the remount, recovery restarts at SC-9(i)**, because a directory listing taken before the remount is stale.

`[A80] [src: C-6.5 §1 Δ-P4, lines 151]`

**SC-8** (amended) [C-6.5: V20 E8]. As in C-6.4. "Closes every handle on that file system, or exits" now includes **memory mappings** (for example SQLite's `-shm`) and **working directories** in that file system.

`[A81] [src: C-6.4 §1 Δ-P4, lines 236; Fix 85 amended]`

**SC-DR Convergence before resumption** (amended) [Fix 85; C-6.4: V19 E3]. Before any recovery resumes, the implementation either establishes that visible content equals durable content for every block **in the written extent** of every file found by SC-9(i), or it reads only by DurableRead **until a later recovery establishes convergence**. The written extent means the blocks below each file's size, and any block the backend's own durable records name. In-memory divergence records do not satisfy SC-DR. Designs (a) to (c) are as in C-6.3, and design (b) scans the written extent.

`[A82] [src: C-6.5 §1 Δ-P4, lines 153]`

**SC-DR** (amended) [C-6.5: V20 E8]. As in C-6.4, with the **written extent** of a file defined as the blocks below the **larger of its visible and durable sizes**, plus any block the backend's own durable records name.

`[A83] [src: C-6.3 §1 Δ-P4, lines 369–372; incorporated by C-6.4 "Designs (a) to (c) are as in C-6.3"]`

Sufficient designs [Eng]:
- **(a) Direct I/O throughout.** Every read is a DurableRead, so visible content is never consulted.
- **(b) Full convergence scan at every recovery.** Read every block both ways. Rewrite each block whose two contents differ with its durable content. Then run a store-wide flush; an `err` restarts SC-8.
- **(c) Cache invalidation** [Assum, deployment-specific]. If the OS can reliably drop clean cached pages, dropping every page of every file after SC-9(ii)'s `ok` achieves convergence [Known, UNVERIFIED (low): `posix_fadvise(DONTNEED)` is advisory]. A deployment that uses (c) must declare that assumption.

`[A84] [src: C-6.5 §1 Δ-P4, lines 155–159; Fix 90, amended by Fix 101]`

**SC-RM Reads of own unflushed writes** [Fix 90, amended by Fix 101; C-6.5: V20 C1, E1, E2]:

> - Every backend program (`M.prog`, `M.prog^d`, recovery, maintenance) **and every observer evaluation** takes the content of each block that the implementation wrote in the current epoch since the last **covering `ok`** for that write **from process memory**, not from the visible image. Equivalently, programs and observers compute on the **logical image** `applyW(d, writes since their covering ok)`.
> - **Covering `ok`** [Def; C-6.5: V20 E1]: for a write `w` to a block of file `f`, an `ok` flush of `f` issued after `w`.
> - Reads of other blocks may use the visible image. Those blocks were covered by an `ok` **within the current epoch** (a failure since would have been reported to a live implementation handle open on that file: FA-EX, (e)), or they were converged by SC-DR at the start of the epoch [C-6.5: V20 E2].

### FS-16.5 and FS-16.4. FA-6′ and SC-INT [Δ-P5]

`[A85] [src: C-6.3 §1 Δ-P5, lines 385–388; Fix 87]`

**FS-16.5, FA-6′ DeclaredCorruption** [Assum; Fix 87, replaces Fix 79]:
- **Block-local CM.** Corruption replaces the durable content of some non-pending blocks by other contents, at any time.
- **Per-block detectability.** No corrupted content of a block `b` is a content that `b` can hold without corruption, in any execution under the declared crash model (FA-2T torn outcomes included, if FA-2T is declared).
- **PerfectDetection.** The backend's per-block check rejects every corrupted content and accepts every valid one. This is an external assumption about the check (the G-3 analogue).

`[A86] [src: C-6.4 §1 Δ-P5, lines 258]`

FA-6′: as in C-6.3 (Fix 87), with "valid content" read under TornDetect (Δ-P6): a torn content is **not** valid.

`[A87] [src: C-6.3 §1 Δ-P5, lines 390]`

**SC-INT Integrity** [Def]. The backend verifies **every block it reads from the durable image**, at recovery and afterwards. A rejected block leads to a repair from redundancy or to a fault (D7). Under these conditions, D1 and D2′ hold for every execution with CM corruption, and no recovery resumes outside the current lineage.

`[A88] [src: C-6.4 §1 Δ-P5, lines 260]`

**SC-INT (amended)** [C-6.4: V19 E4]. The backend verifies **every block it reads**, whether by DurableRead or through the cache after convergence. A rejected block leads to a repair from redundancy or to a fault (D7). The rest is as in C-6.3.

`[A89] [src: C-6.4 §1 Δ-P5, lines 262]`

**RocksDB row G, restated [IA; C-6.4: V19 N4].** Under TornDetect, a garbled synced record and a torn unsynced record are both rejected by the check. Without a durable record of sync points, RocksDB's default recovery cannot tell them apart. To meet SC-INT for a CM that contains synced-record garbling, it would have to fault on every rejected tail record, and that would make it fault after ordinary torn crashes, which D7's decision rule does not allow. So RocksDB's default backend **cannot declare** such a CM. Row G stays outside its claims, and the §4 verdict is unchanged ("outside its declarable CMs"). A backend that records sync points durably (for example MANIFEST WAL tracking) could declare it [Known, UNVERIFIED (medium)].

`[A90] [src: C-6.5 §0.6, lines 47–48, 60; disposition row; only statement of the fix (issue B6)]`

| Id | Verified? | Disposition | Where |
|---|---|---|---|
| **V20-E4** row G reason | Yes | **Fixed**: D7 allows faults on detected corruption; faulting is loss of availability, not a safety violation. The default backend does not fault, so it cannot claim SC-INT for that corruption model. The verdict stands | Δ-P5 |

### FS-16.5. FA-2T [Δ-P6]

`[A91] [src: C-6 §1 Δ-P6, lines 559–561; last sentence withdrawn by C-6.3 (issue B2)]`

**FS-16.5, new assumption (FA-2 unchanged):**

> - **FA-2T TornCrash** [Assum]. As FA-2, except that each pending write may also land **torn**: its block holds an arbitrary value. A write that extends a file may expose arbitrary values in the new region. Each backend declares whether it is proved under FA-2 or under FA-2T (Δ-P3(i)). A backend proved under FA-2T must also meet SC-INT for a CM that includes torn blocks.

`[A92] [src: C-6.2 §1 Δ-P6, lines 443; SC-INT sentence withdrawn by C-6.3]`

As in draft 1: FA-2T (each pending write may land torn, and file extension may expose arbitrary values), declared per backend, matching the existing `fmTorn` (`Persistence/Device.lean`). A backend proved under FA-2T must also meet SC-INT for a CM that includes torn blocks; a torn block is detectable if every block is checksummed. FA-2 is not weakened.

`[A93] [src: C-6.3 §1 Δ-P6, lines 400]`

As in C-6.2 Δ-P6, with one sentence corrected. **Torn pending writes are crash outcomes, so they are handled by the backend's FA-2T crash correctness** (for example, checksummed records recovered as a valid prefix), **not by a CM**. Draft 2's sentence "must also meet SC-INT for a CM that includes torn blocks" is withdrawn, because torn pending blocks are valid contents and no CM may contain them.

`[A94] [src: C-6.4 §1 Δ-P6, lines 266–269; Fix 95]`

**FA-2T TornCrash** [Assum]: as in C-6.2 and C-6.3 (`fmTorn`: a pending block may land with any value), plus:

> - **TornDetect** [Assum; Fix 95; declared per backend; the G-3 analogue]. Every torn landing leaves a block content that the backend's per-block check **rejects**. Torn contents are therefore not valid contents (FA-6′).
> - A backend proved under FA-2T without TornDetect must tolerate arbitrary values at pending blocks. V19-N4 shows that a checksummed redo log does not.

`[A95] [src: C-6.5 §0.6, lines 47–48, 59; disposition row; only statement of the fix (issue B6)]`

| Id | Verified? | Disposition | Where |
|---|---|---|---|
| **V20-E3** "torn landing" undefined | Yes | **Fixed**: a torn landing is a value other than the durable value and every pending value for that address | Δ-P6 |

---

## 1.0F Faithfulness record

`[A96] [src: C-6.6 §1 Δ-P7, lines 170–179]`

[MC-C6, as reported; every name found by `grep` in `formal/lean/Quintessence/C6/`]

| C6-P item (C-6.5 §0.7) | Discharged by | Gap |
|---|---|---|
| (i) recovery lemmas: FA-EX, FA-1′ ((e) a parameter), SC-8, SC-9, SC-DR, SC-RM for programs and observers | `PFs6` (`Fate`, `fate_iff`, `RPH6`); `PRed6`: `errFault_reduces6`, `procSync_reduces6`, `fa1_b6`, `err_only_if6`, `fail_reported6`, `rph_needed6` (necessity of (e)), `stale_vis6`, `wlog_eq_wlogH` (SC-RM), `converge6` (SC-DR); `PNs6`: `ns_closed6`, `ns_sticky6`, `ns_remount6`, `dsync_err_if6`, `dsync_err_only_if6` (Fix 104) | `RPH6` encodes (e)'s second sentence as "no `forget` event", which is a faithful reading of L-124 |
| (ii) D1, D2′–D4′ on `TraceC6`; logical image; Fix 93; Fix 102; implementation-owned `err` | `PTr6` (`TStep`); `PTr6Inv`: `trace_inv6` (D1); `PTrD6`: `rec_index`, `durable_survives6` (D3′/D4′), `release_durable6` (D2′, durable components) | **D2′ for delayed components: open** (Fix 106 makes it provable). Fix 102 is modelled by omission: maintenance data is outside `TraceC6`'s image |
| (iii) D8′ (Fix 103) | `PD8_6`: `persist_no_reABA_res6`; necessity `reABA_without_res6` | Ident-set allocator model, not linked to `tsys5`'s `Alloc` (F-79: DEV until linked) |
| (iv) MC-T26(a) | `PInst6`: `persist_safe6`, `trace_reachable6` | — |
| (v) `cow`, `redo` instances (durable classes) | `persist_cow_instance6`, `persist_redo_instance6` | C-4.12 `SysReach` instances, not lifted to `DMech`'s indexed states (F-87, new row, proposed) |
| (vi) one delayed backend SC-1m-correct | `PRedo6`: `redoGroup6_correct`, `redoGroup6_contract`; `PSC1m6`: `PrefixAtomic6`, `prefixAtomic_durable6` | meets Fix 107's strengthened form |

`[A97] [src: C-6.7 §1 Δ-P7, lines 169–178]`

Added to C-6.6 Δ-P7 [MC-C6, as reported; names found by `grep`]:

| Item | Discharged by | Gap |
|---|---|---|
| (ii) D2′, delayed components (Fix 106) | `PTime6Inv.lean`: `release_delayed6`, for κ = power and κ = proc, strict binding, both delayed and durable components, over the timed refinement `PTime6.lean` (`TInvT`, `tinvT_step`, `tinvT_run`, `TLive`). SF-1 as a theorem: `closed_binding_fails6` | **The link `TraceC6` → `PTime6` is stated, not proved.** The `PTime6.lean` header says it refines `TraceC6` "at the level of indices", and its recoveries follow `rec_index` |
| (v) instances on `DMech` (F-87) | `PInstD6.lean`: `cowD6`, `redoD6`, `prefixAtomic_none6`, `cowD6_correct`, `redoD6_correct`, `trace_reachable_cow6`, `trace_reachable_redo6` | none |
| (iii) D8′ (F-79) | as C-6.6 | **not linked to `tsys5`'s `Alloc`**: this needs an implementation allocator inside `TraceC6` (RECHECK6) |
| (ii) Fix 102 | as C-6.6 | **modelled by omission** |

**C6-P: complete apart from these three stated gaps** [Eng]. Each gap is a faithfulness-table row (DEV or PARTIAL), not a missing proof of an FS clause's satisfiability.

`[A98] [src: C-6.7 §1 Δ-K3 note, lines 165]`

[MC-C6, as reported] `RzTau6` (`C6/NcTau6.lean`) states A2's τ-clause as a hypothesis on nc templates. `rz_tau6` proves it for `KMapNc6` on every `S_KV` step (`o₁ ≠ o₂`), and `kmap_grade_nc6_tau` carries it in the conclusion of `K_map`'s nc grade. **F-86 is EXACT for `K_map`.** For other templates, a positive nc grade must establish `RzTau6`.

`[A99] [src: C-6.8 §1 Δ-FT, lines 183–199]`

[as reported, FAITH6 §Counts]
- **Rows:** 36.
- **Status:** 28 MATCH, 1 PARTIAL (F-88), 7 NOT-MODELLED.
- **Fidelity:**
  - 20 EXACT;
  - 8 DEV: F-L6, F-54, F-73, F-77, F-78.4, F-79, F-83.m, F-88;
  - 1 inherited (F-INH);
  - 5 NOT-MODELLED: F-B, F-84, F-74, F-81, F-82;
  - 2 NotInScope (ledger): F-72, F-75.
- **Checks:** `python scripts/check_table.py formal/lean/Quintessence/C6/FAITH6.md --strict` exits 0 on 28 claiming rows, 0 failures. `C6/Axioms.lean` prints every cited theorem within `[propext, Classical.choice, Quot.sound]`.

**This table is C-6's faithfulness table for freeze** (PROTOCOL Stage C). Its target text is C-6.6. The changes in C-6.7 and C-6.8 touch it as follows:
- F-74 (Δ-K8 restated; still NOT-MODELLED);
- F-78 (adopted split);
- F-85/F-73 (unchanged).

**No MATCH row cites a clause that C-6.7 or C-6.8 changed** [IA, by reading the rows against the two drafts' §1]. For the freeze copy, the target line should name C-6.8. That is a one-line edit in the table, to be made by whoever freezes it (§9).

`[amended by R-7]`

`[amended by R-9]`

---

## 3. Freeze table: final

`[A100] [src: C-6.8 §0.7, lines 88–110]`

| # | Condition | Final status |
|---|---|---|
| C6-1 | conservativity | **done** [MC-C6] |
| C6-E1 | indexed evaluator | **done** [MC-C6] |
| C6-K3 | χ = nc, one positive and one negative grade | **done** [MC-C6]. With the length test: `kmap_grade_nc6L`, `slowfail_grade_false_nc6L` (FAITH6 F-73.n, F-73.p) |
| C6-S | v4 sealed before C-6 text | **met** |
| C6-R | adversarial round on FS-16, answered and verified | **met** (R17; V19; V20) |
| C6-V16, C6-V19 | verifications | **met** |
| C6-A1 | lazy construction on C-6 | **met** (moot) |
| C6-A1′ | carry walk on frozen C-5.6 | **met**. Δ-A1 final ledger |
| C6-G1 | PROTOCOL G-1 amendment | **resolved: adopted** (`5435105`) |
| C6-G1′ | one case shows (a)–(c) for a `probe_𝔅` bound | **met** (`51f9fde`). Δ-K8 final |
| C6-P | persistence model | **done**, with three stated gaps **carried** as limitations: F-79 (L-139), F-88 (L-138), F-83.m (L-139) |
| C6-FT | faithfulness table, checker, Axioms audit | **done** (`9b1d251`) |
| C6-2T | FA-2T backend under TornDetect | **carried**: needed only if an FA-2T claim is made (L-127, F-82) |
| **C6-Pre** | §4 predictions pre-registered | **open: the copy step** (§4.9) |

**The F-74 model (`probe6`) is not a freeze condition** [Eng]. Reasons:
- (1) PROTOCOL Stage C requires a Lean formalisation of the **core definitions** and an honest faithfulness table. `probe_𝔅` is a derived measure on top of E₅. FAITH6's own criterion accepts a NOT-MODELLED row with a stated reason, and F-81 (SC-INT) and F-82 (FA-2T) freeze on the same footing.
- (2) G-1 (i) requires the count to be defined in the **frozen text**, not in Lean.
- (3) The only verdict that rests on it (V3-C5, row 16) is a **miss**. A modelling error that lowered the count could not turn a miss into a met grade without a new grade.

**Proviso.** If the pending model, before freeze, finds a defect in Fix 109's definition (for example a row whose device probes it fails to charge), freeze waits for a text fix. Otherwise F-74 freezes as "NOT-MODELLED, model pending" (L-139), and the model, once committed, becomes post-freeze evidence.

`[amended by R-7]`

`[amended by R-9]`

### 3.1 Classes of freeze conditions

`[A151] [src: C-6.2 §3.7, lines 587–599; C6-Pre is in class A]`

**A. Must be done before the freeze tag.**

| # | Condition |
|---|---|
| **C6-1** | `costE6_up`, `invoke_up_C56`, `metaCommit_up_C56`, `reachable_up_C56`; composed `invoke_up_L0E6` and `metaCommitR_up_L0E6`, with no hypothesis on the cost |
| **C6-K3** | the nc run class encoded; `kmap_grade_nc6` and `slowfail_grade_false_nc6` proved, or the positive one refuted (a finding) |
| **C6-E1** | `evalQIx6_eq_evalQ6`, with no hypothesis |
| **C6-P** | (i) `procSync_reduces6` and `errFault_reduces6`: under FA-1′ (P2 semantics), SC-8, SC-9 and SC-DR, the image recovery reads is an FA-2 outcome and later reads are consistent with it; (ii) D1, D2′ (binding with windows), D3′, D4′ for serial implementations over `CorrectEq`-style backends on `TraceC6` (`serial_D2c_eq6`); (iii) contained-form no-ABA under D8′ (`persist_no_reABA_res6`); (iv) MC-T26(a); (v) the cow and redo instances |
| **C6-G1** | PROTOCOL G-1(b) amended to list `probe_𝔅`, **or** Δ-K8 withdrawn |
| **C6-FT** | §1.0F6 filled; `check_table.py --strict` exits 0; the `Axioms.lean` audit re-run |
| **C6-R** | a narrow adversarial round on Δ-P1 to Δ-P6 (R16 §5), its findings answered and the answers verified, **before** M6-6 starts; plus a verification check of the Δ-K8, Δ-K9 and editorial edits |
| **C6-Pre** | §4's predictions committed with probabilities before any C-6 regression construction |
| **C6-S** | **Met.** The v4 hashes were committed before any C-6 text (commit `29cb3d6`, message) [C-6.2: R16 E5]. No v4 content or name was read |

`[A152] [src: C-6.2 §3.7, lines 601–607]`

**B. May be carried as labelled open obligations:**
- an FA-2T backend with SC-INT, including `lies_not_int6` [IA; recommended];
- no-resurrection for binding responses [IA];
- RC-36's history half [IA];
- RC-37 [Conj, unchanged];
- NO-15, NO-7 to NO-10, RC-1's linear-time bound, and RC-23's open forms, as in frozen C-5.6;
- the A0–A6 checker, which is a Stage D precondition, not a freeze item.

`[A153] [src: C-6.3 §3.7, lines 437–438, 446, 449–456; later governs for the carried list]`

| # | Condition | Status |
|---|---|---|
| **C6-FT, C6-R, C6-Pre** | as in C-6.2. C6-R's narrow round is R17; its answers are verified by C6-V16 | open |
**Carried, with labels:**
- an FA-2T backend with SC-INT [IA];
- **an FA-NS-using backend: FA-NS has no instance** [IA; L-127] [C-6.3: R17 N3];
- no-resurrection for binding responses [IA];
- RC-36's history half [IA];
- RC-37 [Conj, unchanged];
- the C-5.6 carried items;
- the A0–A6 checker, a Stage D precondition.

### 3.3 Live RC6 rows (C-5 RECHECK rows reopened by C-6)

*(Scaffolding: only rows reopened by a Δ that is not in the ledger are copied; issue C4.)*

`[A156] [src: C-6.2 §3.3, lines 542–543, 555, 565, 567, 573, 579–580]`

| RC | C-5 evidence (from `C5/RECHECK.md`) | Reopened by | Disposition |
|---|---|---|---|
| RC-12 | `Resp.resp_idents_alloc_inv_L5E` | A1; P3 (D4′) | mech. The statement is about revealed states and unchanged; release timing is FS-16's |
| RC-22 | `kmap_grade_coop5`, `slowfail_grade_false5`, `gradeCoop5`, `workH5_up` | K9, K3 | coop: mech. (A6-w gains a term); **nc: new (C6-K3)** |
| RC-24 | `persist_safe5`, `persist_ack_durable5`, `persist_no_reABA5`, `persist_minted_fresh5`, `persist_no_resurrection5`, `persist_reachable_iff5`, `persist_backend_independent5`, `persist_crash_event5`, `serial_D25`, `serial_D2_eq5`, `serial_D2_eq5_L5E`, `trace_sysReach5`, `rollback_loses_ack5`, `background_loses_ack5`, `persist_cow_instance5`, `persist_redo_instance5`; generic `serial_D2_eq`, `backend_independent`, `cowSt_correct_of`, `redoSt_correct_of`, `lostFlush_no_durability`, `corrupt_no_atomicity` | P1–P6 | **largest item** (C6-P). The generic impossibility results stay true. `persist_no_reABA5`'s form holds only for durable-only deployments. `persist_no_resurrection5` is restated for binding responses |
| RC-30 | `Resp.install_label_indices5`, `Resp.s1_no_remint5` | P3 | statement unchanged; D4′ release |
| RC-36 | `adm5_iff`, `adm5_cost_indep`; history half open | P3 (D8′) | class form: mech.; history half open, and now relevant |
| RC-37 | MC-T16 / G1c | K9 | **[Conj, unchanged]** (R-CU); reading narrowed |

`[A157] [src: C-6.3 §3.3, lines 427–428, 431–433]`

| RC | Change |
|---|---|
| RC-22 | K9 is no longer a source. Coop: A6-w unchanged. nc: C6-K3 |
| RC-24 | Evidence list completed [C-6.3: R17 E1]: plus `persist_safe_eq5`, `persist_no_reABA_eq5`, `persist_crash_event_eq5`, `setext5_L5E`, `meta_setext5`, `rollback_loses_ack5_instance`. The `Alloc`-form loss covers `persist_no_reABA5` and `persist_no_reABA_eq5`. Additional reopeners: epochs, lineage, SC-1m, SC-DR, FA-NS(e) |
| RC-37 | **Not reopened**: A6-w is unchanged, and the Δ-K6 clarification is the literal reading |

---

## 4. Regression expectations: final [Hyp]

`[A101] [src: C-6.8 §4.9, lines 205–269]`

### 4.9 C6-Pre: the pre-registration, final [C-6.8: G1p 2, G1p 8, G1p 9]

**Instructions [Eng].**
1. Create `validation/regression/C-6/PREDICTION.md` (proposed path). Header fields:
   - date;
   - subject: "C-6 as frozen at `<tag>`", or before freeze "C-6.8 at commit `<id>`";
   - "Not independent validation: every case is disclosed (PROTOCOL Stage E)";
   - isolation;
   - labels: [Hyp] for predictions, [Graded] for rows already graded.
2. Copy §4.9.1 to §4.9.4 verbatim. Fill in only the commit id or tag.
3. Commit it **before any regression re-run against C-6 starts**. No row is edited afterwards; misses go in the RESULT file.
4. **Rows marked [Graded]** (1, 16) record results already obtained. They are **not predictions** and are excluded from the prediction counts in §4.9.4. A re-run that differs from them counts as a discrepancy, to be explained in the RESULT file.

#### 4.9.1 Rows

| # | Case / sub-item | C-5.6 (file) | C-6 | Attr. | Conf. | Miss if |
|---|---|---|---|---|---|---|
| 1 | RK W2 `delete_range` | missed (`real-structures/rocksdb/RESULT.md` §4.1) | **[Graded] met** with the C6-A1′ template (`research/experiments/C6-A1p/RESULT.md`); equally on C-5.6 | construction gain (no Δ) | — | a re-run grades that template's W1, W2 or W4 missed (discrepancy) |
| 1b | RK case outcome | unacceptable cost (same file) | **[Hyp]** unacceptable cost, unchanged: W5 not met; W5, W6, W10 of the lazy template ungraded (L-135) | none | high | outcome changes |
| 2 | RK T-IO: IO1 `get`, IO2 `iter_seek`/`scan` | not expressible (same file §4.3) | **[Hyp]** (α) template as built (`𝔅` = block facts, or the entry heads without the tree nodes): **unexpressed (G-7)**, because (c) or (b) fails. (β) If every SST-content head, including the tree nodes, is in `𝔅`: **expressed, missed**. The count is Θ(Σ_probed log n_run + ops(k)), against one block per probed file. **IO1 as written is unattainable under (a)** whenever a key's needed entries in one file exceed B (L-137). IO2 is missed by tuple granularity (L-134). Either branch: **not met**. The pre-registration keeps both branches; which applies depends on the re-run's declaration | Δ-K8 | medium | a grader finds IO1 or IO2 **met** |
| 3 | RK row G | as recorded (same file) | **[Hyp]** outside every declarable CM for the default encoding; unchanged (C-6.4 Δ-P5) | none | high | graded as a C-6 violation or gain |
| 4 | RK delayed durability | cannot be stated (same file §9) | **[Hyp]** `manual_wal_flush` and `traces1` stated; `disableWAL` outside FS-16 (violates D1); single process (`LOCK`) | Δ-P1, Δ-P3 | high | any of the three stated differently |
| 5 | SQ `scanWit` A6-w | ambiguous (`real-structures/sqlite/RESULT.md`) | **[Hyp]** resolved against `scanWit`; outcome unchanged | Δ-K6 | high | outcome changes |
| 6 | SQ FS-16 findings 4–6 | cannot be stated (same file) | **[Hyp]** stated: single connection; multi-process outside FA-EX; `-shm` per L-129 | Δ-P1, Δ-P2, Δ-P6 | high | not statable |
| 7 | RZ `ttl` | met with split-time heads (`real-structures/redis-zset/RESULT.md`) | **[Hyp]** unchanged | none | high | changes |
| 8 | RZ fsync policies | FS-16 not statable (same file) | **[Hyp]** stated for a single-process idealisation; the AOF prefix model needs FA-1 or a re-proof under FA-2 | Δ-P1, Δ-P3 | high | stated for forked writers, or carried over under FA-1′ without a re-proof |
| 9 | TP obligation 8 | conditional on FA-1 (`real-structures/relational-tpcc/RESULT.md`) | **[Hyp]** conditional on FA-1′(e), DurableRead and SC-DR's cost | Δ-P4 | medium | unconditional, or still FA-1 |
| 10 | V3-C11 §6 FS-16 finding | no reported-error flush (`results/round3/V3-C11.md`) | **[Hyp]** FA-1′, consistent with `naive_retry_loses`, `p2_reopen_sees`, `p2_consumed_misses` | Δ-P4 | high | inconsistent with any of the three |
| 11 | P-B2 R-INT gap | lying backend admissible (`results/regression-C5/R2-P-B2.md`) | **[Hyp]** integrity becomes claimable; `cow` claims nothing; `vcow` can claim it | Δ-P5 | medium | otherwise |
| 12 | P-B1 durability | `regression-C5/R2-P-B1.md` | **[Hyp]** unchanged | none | high | changes |
| 13 | C3 arithmetic hash family | `regression-C5/R1-C3.md` | **[Hyp]** unchanged (Δ-A1 in the ledger) | none | high | changes |
| 14 | C4 GF(p) terms | `regression-C5/R1-C4.md` | **[Hyp]** unchanged | none | medium | changes |
| 15 | V3-I5 bucket floor | `results/round3/V3-I5.md` | **[Hyp]** unchanged (Δ-A1 in the ledger) | none | medium | changes |
| 16 | V3-C5 range-scan I/O; per-`get` I/O; Bloom | not expressible; case unacceptable cost (`results/round3/V3-C5.md`; F-028 D-1, D-2) | **[Graded]** (`research/experiments/C6-G1p/RESULT.md`), with `𝔅*` = every head the observers read, (a)–(c) met:<br>- **range scan: expressed, missed**;<br>- **per-`get`, reading R1** (O(1) block reads per probed run): **expressed, missed**;<br>- **per-`get`, reading R2** (literal run count): **unexpressed, unchanged**;<br>- **Bloom: unexpressed** (and not met under the alternative reading).<br>Cause of the misses: the presented `valBody`'s LET-Σ enumerates the base sequence `sb` over all of `D_Int`, giving Θ(\|D_Int\|) device probes per `get`, and per output key of a scan. This is **not** L-134. **Outcome: unacceptable cost, unchanged** | Δ-K8 | — | a re-run grades either I/O bound met, or Bloom expressed (discrepancy) |
| 17 | V3-C7 page accesses | already expressed under F-028 D-1; case informal (`results/round3/V3-C7.md`; F-028 line 106) | **[Hyp]** unchanged | none | high | the page-access sub-item or the outcome changes |
| 18 | T-H report (RK, V3-C5, any case using Δ-K8) | stated unexpressed (RK SPEC §7 T-H) | **[Hyp]** stated unexpressed, reported separately from any `probe_𝔅` bound | none (PROTOCOL G-1) | high | a `probe_𝔅` bound presented as physical I/O |

#### 4.9.2 Construction gains (any candidate; not C-6 credit)

| # | Case | Construction | Predicted verdict if built and accepted under G-2 | Conf. |
|---|---|---|---|---|
| CG1 | V3-I6 | per-contract rank lets; `admissible_insert` by a chain walk | informal | medium |
| CG2 | TP | B9 `range` with `LIMIT` (position head and counter walk); B10 (a)–(c) | informal | medium |
| CG3 | V3-I1 | witness-free right-end tree; `append` at μ = am | unacceptable cost on PO6 unless PO6's fact level is discharged | low |
| CG4 | V3-C5 | `get` per run (fragment walk) | unacceptable cost (memtable; the iterator needs K7) | medium |

#### 4.9.3 Blanket row

**Every other case: the C-5.6 verdict, unchanged** [Hyp]. The 42 ids:
- C1, C2, C5, C6, C7, C8, C9;
- BI-1 to BI-6;
- P-A1 to P-A5, P-B3, P-B4;
- PB2-1 to PB2-6;
- V3-C1, V3-C2, V3-C3, V3-C4, V3-C6, V3-C8, V3-C9, V3-C10, V3-C12;
- V3-I1, V3-I2, V3-I3, V3-I4, V3-I6, V3-I7, V3-I8. For V3-I1 and V3-I6, as recorded, unless CG1/CG3 are built.

With the 8 regression ids of §4.9.1 (C3, C4, P-B1, P-B2, V3-C5, V3-C7, V3-C11, V3-I5), this covers all 50 cases of `validation/regression/README.md`. RK, SQ, RZ and TP are real-structure tests outside the 50. **Miss if** any of the 42 changes verdict.

#### 4.9.4 Net predictions (rows marked [Graded] excluded)

- **Case-outcome changes attributable to C-6's Δs: 0** (the 50 cases and the four real structures).
- **Sub-item changes shown by text: 8**: rows 3, 4, 5, 6, 8, 9, 10, 11.
- **Sub-item changes from Δ-K8 still predicted: row 2.** Every branch either keeps "not expressible" or gives "expressed, missed"; none is predicted met.
- **Already graded, recorded:** row 1 (a construction gain) and row 16 (two sub-items, expressed but missed).
- **Regression criterion:** no case gets worse.

`[amended by R-9]`

---

## 7. Limitations

*(Scaffolding: one entry per id, in id order. Where an id has rows in several drafts, every live row is copied in draft order and the later row governs where they differ (issue B7). Header rows are scaffolding.)*

`[A102] [src: C-6 §7, lines 915]`

C-5.6's other limitations (§7 there) and C-4.12's apply unchanged.

`[A103] [src: C-6.6 §7, lines 279]`

| Id | Limitation |
|---|---|
| L-12 | **reverted to C-5.6** (Β unchanged) |

`[A104] [src: C-6.2 §7, lines 698; stale: issue A1]`

| Id | Limitation | Label |
|---|---|---|
| L-108 (amended) | Nothing in C-6 is machine-checked on a C-6 machine | Def |

`[amended by R-1]`

`[A105] [src: C-6 §7, lines 904–907; incorporated by C-6.2 "as in draft 1"]`

| Id | Limitation | Label |
|---|---|---|
| L-114 (new) | Ranks, offsets and counters computed in a query are not in `D`: a TC or IFP over them reaches only values already in `D`, unless a head enumerates them (RZ N-R3-1). Pattern: a position head (Δ-K6) | Def (consequence of C-5.6 Δ9) |
| L-115 (new) | A let at the top of a query whose summand mentions an **output** variable is charged over `Enum(U)` per output tuple (RZ N-R3-2, TP §3.3). Per-output aggregates cost `\|D\|` each unless the template maintains them | Def |
| L-116 (new) | Observers keep no state across calls. An LSM-style merge of R ordered runs under a visibility predicate cannot meet `(1 + skip)·log R` per step as an observer; it is presented as operations on iterator entities (K7, a layer above). A position head over a size that counts multiplicities can break `space_H` (X-ORD §3.4) | IA |
| L-117 (new) | FS-14 has no crash events. A specification whose semantics includes crashes is accommodated only with the crash as an S-level environment operation; C-6's durability classes and volatile class do not enter FS-14 (U-12) | Def |

`[A106] [src: C-6.3 §7, lines 516]`

| Id | Limitation |
|---|---|
| L-118 (revised) | Under delayed classes, a client can observe a state that a later failure discards. Obligations attach to states only while they are live: a state discarded by a legitimate recovery of greater kind imposes nothing further. External no-ABA covers contained, non-request-named Idents; no-resurrection covers binding responses only |

`[A107] [src: C-6.5 §7, lines 204; governs the no-ABA sentence]`

| Id | Limitation |
|---|---|
| L-118 (amended) | External no-ABA holds through every response that contains `z` or answers a request naming `z` (Fix 103). The Lean `Alloc` form is lost for delayed classes. Delayed-class mints must come from reserved ranges |

`[A108] [src: C-6.3 §7, lines 523]`

| Id | Limitation |
|---|---|
| L-119, L-120, K9's L-entries | withdrawn |

`[A109] [src: C-6.2 §7, lines 702; stale: issue A2]`

| Id | Limitation | Label |
|---|---|---|
| L-121 | Hyp-E's division row has an `O(log w_H)` term that the E-row does not charge | IA |

`[amended by R-2]`

`[A110] [src: C-6.2 §7, lines 703]`

| Id | Limitation | Label |
|---|---|---|
| L-122 (revised) | FA-2T durability and SC-INT rest on PerfectDetection over a **detectable** CM; rollback-type corruption is outside every admissible CM | Assum |

`[amended by R-8]`

`[A111] [src: C-6.3 §7, lines 517]`

| Id | Limitation |
|---|---|
| L-123 (revised) | `probe_𝔅` over-counts by at most the crossing level's probes per direction in (TC)(i). It is not FS-16 backend I/O |

`[A112] [src: C-6.7 §7, lines 288]`

| Id | Limitation |
|---|---|
| L-123 | (unchanged) `probe_𝔅` is a plan bound; it does not count any particular evaluator's reads |

`[A113] [src: C-6.5 §7, lines 205]`

| Id | Limitation |
|---|---|
| **L-124 (amended)** [V20 N1] | FA-1′ assumes per-handle, errseq-style reporting (V3-C11's P2 model) as an explicit assumption. **(e)'s second sentence fails on Linux if the file's inode, with its error sequence, is reclaimed while no handle is open**, for example after a `crash(proc)` under memory pressure. The recovering process then gets `ok` for a lost write, no `err` event exists, and a proc-binding response can be lost [Known, UNVERIFIED (medium)]. A deployment must either (i) keep a handle open on every backend file across process crashes, through a supervisor that is one of the implementation's processes (and so subject to FA-EX), or (ii) **not claim proc-durability** for writes that no covering `ok` has covered (declare `c^proc = c^power`). P1 kernels additionally need one long-lived handle per file, or direct I/O |

`[A114] [src: C-6.3 §7, lines 519]`

| Id | Limitation |
|---|---|
| L-125 (revised) | SC-DR costs direct I/O throughout, or a scan of every block of the store at every recovery (O(store size) recovery time), or a declared cache-invalidation assumption |

`[A154] [src: C-6.3 §7, lines 520; group B15]`

| Id | Limitation |
|---|---|
| **L-126 (new)** | FA-NS(e) assumes namespace errors are sticky until a remount. File systems without that behaviour need another realisation of SC-DR for names, which C-6 does not provide |

`[A115] [src: C-6.4 §7, lines 338]`

| Id | Limitation |
|---|---|
| L-126 (amended) [V19 N6] | FA-NS(e) assumes: namespace I/O errors are sticky until a remount; the implementation releases the file system (closes its handles or exits) so a remount can proceed; the remount does not alter the namespace. On ext4, a read-write remount after a journal abort is refused, so an unmount (and usually `e2fsck`) is needed. An `fsck` that alters names counts as undeclared corruption [Known, UNVERIFIED (medium)] |

`[A116] [src: C-6.5 §7, lines 206]`

| Id | Limitation |
|---|---|
| L-126 (amended) [V20 E8] | Releasing the file system for a remount includes closing memory mappings (for example `-shm`) and leaving working directories on it |

`[A155] [src: C-6.3 §7, lines 521; group B15]`

| Id | Limitation |
|---|---|
| **L-127 (new)** | FA-NS has no backend instance in the freeze conditions. The delayed classes rest on SC-1m, with one required backend |

`[A117] [src: C-6.4 §7, lines 339]`

| Id | Limitation |
|---|---|
| L-127 (amended) | FA-NS has no backend instance. FA-2T has one only under TornDetect, and none is required unless an FA-2T claim is made |

`[A118] [src: C-6.3 §7, lines 522; stale: issue A2]`

| Id | Limitation |
|---|---|
| **L-128 (new)** [coordinator note 2] | Division or remainder by zero yields `⊥`. Answer rows with a `⊥` output are dropped silently (`noBot`), and comparisons with `⊥` are false. Templates must guard divisors wherever that would change meaning. This is a modelling note, not a defect: totality and determinism hold |

`[amended by R-2]`

`[A119] [src: C-6.4 §7, lines 340]`

| Id | Limitation |
|---|---|
| **L-129 (new)** | SC-RM requires programs to keep their own unflushed state in process memory. Designs that share an unflushed index through the OS (for example SQLite's `-shm` wal-index read by a recovering or second process) do not meet SC-RM as written, and must be declared as a gap or redesigned |

`[A120] [src: C-6.4 §7, lines 341]`

| Id | Limitation |
|---|---|
| **L-130 (new)** | FA-EX excludes backup and sync tools that open the backend's files while it runs. Such tools must run while the implementation is stopped, or through the implementation |

`[A121] [src: C-6.5 §7, lines 207]`

| Id | Limitation |
|---|---|
| **L-130 (amended)** [V20 N2] | FA-EX and FA-4w ("one fail-stop process at a time") exclude **forked writer children**: Redis BGSAVE (`temp-<pid>.rdb`, `fsync`, `rename`) and AOF rewrite, as well as backup or sync tools and multi-process SQLite. **RZ's FS-16 statement covers a single-process idealisation** of Redis [Known, UNVERIFIED (medium)] |

`[A122] [src: C-6.5 §7, lines 208]`

| Id | Limitation |
|---|---|
| **L-131 (new)** | Ordered crash models (`fmOrdered`, AOF prefix models) do not combine with FA-1′. A backend proved only under such a model needs FA-1, or a proof under FA-2 or FA-2T (Fix 105) |

`[A123] [src: C-6.6 §7, lines 280]`

| Id | Limitation |
|---|---|
| **L-132 (new)** | No `div`/`mod`. Observer arithmetic that needs an unbounded quotient must use template-maintained chains (Δ-A1's carry walk), at a cost linear in the quotient. That is within RK W4 (`ops(k)`); elsewhere it is not shown |

`[A124] [src: C-6.7 §7, lines 285]`

| Id | Limitation |
|---|---|
| L-132 (amended) | Without `div`/`mod`, an unbounded quotient needs a chain walk, linear in the quotient. RocksDB's byte encode on C-5.6 is O(1) but about 1.2·10⁵ to 2.2·10⁵ E₅ [as reported] |

`[A125] [src: C-6.6 §7, lines 281]`

| Id | Limitation |
|---|---|
| **L-133 (new)** | C6-A1's lazy template raises the current-state `get` from O(1) to the full W4 bound, and its whole-`get` cost is composed [IA]. The same holds for any carry-walk variant (C6-A1′) |

`[A126] [src: C-6.7 §7, lines 286]`

| Id | Limitation |
|---|---|
| **L-134 (new)** | `probe_𝔅` is **tuple-granular**. Under PROTOCOL's unit condition, a tuple holds at most one I/O unit, so a count is ≥ the number of entries read. A bound stated per block (output/B, "one block per file") can be met only by templates whose device tuples hold whole blocks. Reading such a tuple costs Θ(B) E-work, so a W-tier bound that must hold uniformly in B (G-5) then fails [IA]. This is why every branch of §4.9 rows 2 and 16 predicts a miss |

`[A127] [src: C-6.8 §7, lines 284]`

| Id | Limitation |
|---|---|
| L-134 (narrowed) | `probe_𝔅` is tuple-granular, so per-block bounds need block-wide device tuples, at Θ(B) E-work per read. **This bites only where the challenge also states a work bound uniform in B** (as RocksDB W4 does). It is not the cause of V3-C5's misses (row 16) [C-6.8: G1p 2] |

`[A128] [src: C-6.7 §7, lines 287]`

| Id | Limitation |
|---|---|
| **L-135 (new)** | The carry-walk RocksDB template (C6-A1′) has an ungraded tension between iterator pinning and chain shrinking (W5, W6, W10). See Δ-A1 |

`[A129] [src: C-6.8 §7, lines 285–288]`

| Id | Limitation |
|---|---|
| **L-136 (new)** | **Indexes are free and are not heads.** FS-12.7 gives every registered head a hash index on every column subset, and `probe_𝔅` charges index probes 0, so index state over device heads is free and perfect. PROTOCOL (b) speaks of heads and does not reach it. **A "met" `probe_𝔅` grade must show that the challenge declares the corresponding index state memory-resident** (for example RocksDB SPEC's "index and filter blocks are assumed cached"); otherwise the grade does not stand. Misses are unaffected [C-6.8: G1p 7] |
| **L-137 (new)** | **RocksDB IO1 is unattainable as written.** When a key's needed entries in one file exceed B (retained snapshot versions, or operands that cannot be collapsed across pinned stripes), RocksDB itself reads more than one data block, and any template meeting PROTOCOL (a) reads more than one device tuple. Under FS-12.9's "every host run", IO1 can be met only if SPEC adds "assuming the needed entries of `k` per file fit in one block" [IA; C-6.8: G1p 8] |
| **L-138 (new)** | **F-88 carried.** D2′ for delayed components (`release_delayed6`) is proved on the timed refinement `PTime6.lean`. The map from `TraceC6` executions to `PTime6` runs is stated, not proved, so for `TraceC6` the clause rests on that map [IA] |
| **L-139 (new)** | **Stated faithfulness limitations** (FAITH6, as of `9b1d251`):<br>- **F-74**: `probe_𝔅` NOT-MODELLED; a model is pending (another agent). Every `probe_𝔅` bound is paper or [Eval-Py] until it lands.<br>- **F-79**: D8′ proved on an Ident-set allocator model, not linked to the C-5 machine's `Alloc` or to `TraceC6`.<br>- **F-77**: FA-NS proved on a namespace-only model, not composed with `PFs6` or `TraceC6`. No backend that relies on `rename` has model evidence.<br>- **F-81**: FA-6′ and SC-INT NOT-MODELLED; [IA].<br>- **F-82**: FA-2T with TornDetect NOT-MODELLED (C6-2T carried).<br>- **F-84**: Fix 96 constrains `wlive_R`, which is a reference-model input, not a model object.<br>- **F-83.m**: Fix 102 holds by omission (`TraceC6` has no maintenance event).<br>- Also DEV: F-L6, F-54, F-73. The model's L6 still contains `div`/`mod`, so it is a superset of F₆'s logic and run class; μ = wc only.<br>- F-85 residue: the unsuffixed grade checks have no length test (Δ-K3 note) |

`[amended by R-7]`

`[amended by R-10]`

---

## 8. Unresolved questions

### 8.1 Open

*(Scaffolding: see issue A5 for U-1 to U-13 and U-15.)*

`[A158] [src: C-6 §8, lines 921; incorporated by C-6.2 "carried"; U-3–U-5, U-7, U-8, U-10 keep their text in base C-5.6 §8]`

- **U-1 (carried).** Should observers get a witness channel? Still unforced.

`[A130] [src: C-6.2 §8, lines 710–711]`

- **U-1, U-3 to U-5, U-7, U-8, U-10:** carried.
- **U-2 (amended):** are `ser`, CAT and `H` justified beyond the regression set? `iser` and MIN/MAX have left the text.

`[A131] [src: C-6 §8, lines 924–925; incorporated by C-6.2 "carried"]`

- **U-11 (new; F-029).** Would a containment **predicate** `contains(s, p)` (no extraction) avoid the string-genericity problem that decoding raises? A sealed case with unbounded text and a negative containment predicate would decide.
- **U-12 (new).** Crash-aware accommodation: should FS-14 host runs include crash and `reset` events, with an induced S-step (an S environment operation `crash` with a nondeterministic outcome set), so that templates can use F₆'s own durability classes and volatile heads to accommodate crash-specifying S (SQLite modes, Redis fsync policies, V3-I8)? What is the smallest such clause, and does it keep A2 and A3's determinism?

`[A132] [src: C-6.2 §8, lines 712–714]`

- **U-11:** the containment predicate (carried from draft 1).
- **U-12:** crash-aware accommodation in FS-14. It is now also the precondition for reinstating the volatile class.
- **U-13 (replaced):** if K1 is reinstated, is the `min` form of §0.3 enough? Does any case need draft 1's Δ-safety extended to stratified negation?

`[A133] [src: C-6 §8, lines 928; incorporated by C-6.2 "carried"]`

- **U-15 (new).** Is real time the right unit for `delayed(δ)`, or is a count of later commits ("durable within k commits") needed too? SQLite's WAL NORMAL and Redis's `no` have neither bound and are `delayed(∞)`.

`[A134] [src: C-6.3 §8, lines 528–529, 531, 533]`

- **U-18 (premise corrected):** FA-1′ now is V3-C11's P2 model (per handle). Should FS-16 also offer FA-1″, for P1 kernels: `ok` covers only writes through a handle open throughout, with an SC requiring one long-lived handle per file?
- **U-19 (sharpened):** should F1 to F3 (§0.3) be written into `research/methodology.md` or PROTOCOL, so that later candidates are held to the same thresholds? Who grades a provisional item's construction, and when?

- **U-21 (new):** is design (b)'s O(store size) recovery acceptable as the default, or should FS-16 require a durable divergence log, so that convergence is proportional to the pending set? R17 §3.3 notes that such a log must also record unrepaired divergence.

- **U-23 (new):** FA-NS(e) ties namespace correctness to a file-system behaviour (remount on metadata error). Is there a portable alternative, for example rename-free designs that never depend on directory durability?

`[A135] [src: C-6.4 §8, lines 348–349]`

- **U-25 (new):** is FA-EX too strong for deployments with online backup? A weaker form, "foreign processes may read but never flush", fails V19-C2 only if a foreign read can consume an error. Under V3-C11's P2 model only `fsync` consumes, so the weaker form may suffice [IA, not checked].
- **U-26 (new):** should SC-RM be relaxed to "reads of the visible image are allowed for blocks whose writeback has not failed", with failure detection by the next flush? This would admit shared-memory indices (L-129), but it reintroduces V19-C1 for the window between a failed writeback and its report.

`[A136] [src: C-6.5 §8, lines 215–216]`

- **U-27 (new):** should FA-EX be extended to processes the implementation spawns, counting their `err` events as the implementation's and relaxing "one at a time" to "one primary at a time", so that fork-based snapshotting (Redis) is inside FS-16? What does D1 then require of a child's partially renamed snapshot?
- **U-28 (new):** is the supervisor option of L-124(i) realistic for embedded engines (SQLite, RocksDB as a library)? If not, do proc-durable classes effectively require direct I/O, or a kernel that pins error state?

`[A137] [src: C-6.6 §8, lines 289]`

- **U-31 (new):** χ = nc for the lazy RocksDB template (either variant) is untested. Does a foreign `delete_range` or `merge` at nc change W4's grade?

`[A138] [src: C-6.7 §8, lines 299–300]`

- **U-33 (new):** for the carry-walk RocksDB template, which chain-shrink policy meets W5, W6 and W10 together? The options are: shrink at compaction (wrong values for pinned iterators), at `release_iterator` (O(freed) against W6's O(R)), or never (O(peak) space against W10). Or is a pinned-carry bound per iterator (the chain covering each pinned version's own entries) enough?
- **U-34 (new):** should C-6 offer a block-granular count (one charge per distinct device-head tuple group, keyed by a declared unit column), so that per-block bounds can be met without Θ(B)-wide tuples? Any such count would itself have to meet G-1 (i)–(ii) and PROTOCOL's unit condition.

`[A139] [src: C-6.8 §8, lines 294]`

- **U-35 (new):** should PROTOCOL's (b) also cover evaluator indexes over device heads (L-136), so that the "met" condition is a rule rather than a C-6 limitation? This is for the coordinator. C-6 does not edit PROTOCOL.

### 8.2 Closed (for the record)

`[A140] [src: C-6.2 §8, lines 717]`

- **U-16:** closed. The volatile class is deferred to the ledger.

`[A141] [src: C-6.3 §8, lines 530]`

- **U-20: retired** (SC-DR covers every block at every recovery).

`[A142] [src: C-6.5 §8, lines 212–213]`

- **U-17: answered positively for `K_map`** (`kmap_grade_nc6`). Other templates at χ = nc are per-template obligations.
- **U-24: answered (yes) and closed** (Fix 103).

`[A143] [src: C-6.7 §8, lines 292–297]`

- **Closed:**
  - **U-14** (empty probes charge 1, Fix 108);
  - **U-22** (C-6 freezes without Δ-A1);
  - **U-29** (moot for W2);
  - **U-30** (yes, C6-A1′ §1);
  - **U-32** (answered: the amendment was adopted with an independent reviewer's changes, written before that reviewer read C-6).

`[A144] [src: C-6.8 §8, lines 293]`

- **Closed:** U-14 (re-confirmed: charge 1, kept for soundness).


---

## Appendix. Assembly map

One row per copied block, in document order. Blocks A1 to A144 are those of the first assembly (`87b6466`); blocks from A145 on were added after the independent check `research/reviews/C6-final-check.md`, and are numbered so that earlier numbers stay stable. Every block in this file is a verbatim copy of the lines named, from `foundations/candidates/` at commit `79823a9`; the tag `[An]` before each block gives its row. Text not inside a tagged block (headings, the header, Assembly issues, the scaffolding notes in *italics*, and table header rows marked as scaffolding) is the assembler's and adds no clause.

| Row | Clause | Section here | Source file | Source section | Lines | Note |
|---|---|---|---|---|---|---|
| A147 | Reading rule for carried text | §0.R | `foundations/candidates/C-6.2.md` | header | 31–33 | incorporated by C-6.3 status block; its cost half is vacuous since E₆ = E₅ |
| A148 | Labels (draft 1) | §0.R | `foundations/candidates/C-6.md` | §0.1 | 53–60 | incorporated by C-6.2 §0.1 |
| A149 | Labels (C-6.2) | §0.R | `foundations/candidates/C-6.2.md` | §0.1 | 62–66 | incorporated by C-6.3 status block |
| A150 | Evidence labels (C-6.3) | §0.R | `foundations/candidates/C-6.3.md` | status block | 27–29 |  |
| A1 | Forcing standard F1–F3 | §0.1 | `foundations/candidates/C-6.3.md` | §0.3 | 80–86 |  |
| A2 | Δ list (rows except Δ-A1, Δ-K8) | §0.2 | `foundations/candidates/C-6.4.md` | §0.3 | 85–86, 88–89, 91–97 |  |
| A3 | Δ-A1 final status | §0.2 | `foundations/candidates/C-6.7.md` | §1 Δ-A1 | 110–111 |  |
| A4 | Δ-E1 done | §0.2 | `foundations/candidates/C-6.3.md` | §1 Δ-K3, Δ-B, Δ-E1 | 183 |  |
| A5 | Ledger (draft 1 rows referenced by C-6.2) | §0.3 | `foundations/candidates/C-6.md` | §0.3 | 102–109 | incorporated by C-6.2 ledger rows K4 and "Range-sum row; …" |
| A6 | Ledger (C-6.2) | §0.3 | `foundations/candidates/C-6.2.md` | §0.3 | 113–124 |  |
| A7 | Ledger changes (C-6.3: K9; K1, K5, A2) | §0.3 | `foundations/candidates/C-6.3.md` | §0.3 | 103–108 |  |
| A8 | Ledger: Δ-A1 decision and consequences | §0.3 | `foundations/candidates/C-6.6.md` | §1 Δ-A1 | 119–128 |  |
| A9 | Ledger: Δ-A1 final | §0.3 | `foundations/candidates/C-6.7.md` | §1 Δ-A1 | 112–118 |  |
| A10 | FS-0 boundary paragraph | §1 FS-0 | `foundations/candidates/C-6.md` | §1 Δ-B | 570–581 | incorporated by C-6.2 Δ-B "as in draft 1" |
| A11 | FS-0 A3 change | §1 FS-0 | `foundations/candidates/C-6.2.md` | §1 Δ-B | 447 |  |
| A12 | FS-12.1 run length | §1 FS-12.1 | `foundations/candidates/C-6.4.md` | §1 Δ-K3 | 124–126, 128 |  |
| A13 | FS-12.1 model obligation | §1 FS-12.1 | `foundations/candidates/C-6.5.md` | §1 Δ-K3 | 97 |  |
| A14 | FS-12.5 resolution | §1 FS-12.5 | `foundations/candidates/C-6.4.md` | §1 Δ-K6 | 134, 136 | replaces C-6.3 Δ-K6 clarification |
| A15 | Δ-K8 `probe_𝔅` (Fix 109) with FS-12.9 sentences and F1 status | §1 FS-12.6 | `foundations/candidates/C-6.8.md` | §1 Δ-K8 | 118–175 | replaces every earlier Δ-K8 text |
| A16 | FS-12.9 χ sentence | §1 FS-12.9 | `foundations/candidates/C-6.2.md` | §1 Δ-K3 | 236 | draft 1 sentence restated by C-6.2; see issue A6 |
| A17 | X-ORD note | §1 FS-12.9 | `foundations/candidates/C-6.2.md` | §1 Δ-K3 | 238 |  |
| A18 | C6-K3 complete | §1 FS-12.9 | `foundations/candidates/C-6.5.md` | §1 Δ-K3 | 95 |  |
| A19 | Induced step (Fix 98) | §1 FS-12.9/12.12 | `foundations/candidates/C-6.4.md` | §1 Δ-K3 | 113–120, 122 |  |
| A20 | Fix 98 amended (observer calls) | §1 FS-12.9/12.12 | `foundations/candidates/C-6.5.md` | §1 Δ-K3 | 96 |  |
| A21 | Grades to cite for F₆ | §1 FS-12.9/12.12 | `foundations/candidates/C-6.8.md` | §1 Δ-K3 note | 179 |  |
| A22 | Position-head pattern | §1 guidance | `foundations/candidates/C-6.md` | §1 Δ-K6 | 342 | incorporated by C-6.2 Δ-K6 |
| A23 | FA-4w, FA-4p | §1 FS-16.5 | `foundations/candidates/C-6.2.md` | §1 Δ-P1 | 272–277 | incorporated by C-6.3 "unchanged from C-6.2" |
| A24 | FA-4w/FA-4p content (C-6.3) | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P1 | 209 |  |
| A25 | FA-EX; `err` failure event | §1 FS-16.5 | `foundations/candidates/C-6.4.md` | §1 Δ-P1 | 144–147 | Fix 91 |
| A26 | FA-4w amended | §1 FS-16.5 | `foundations/candidates/C-6.4.md` | §1 Δ-P1 | 149 | issue B1 |
| A27 | Failure events, recoveries (Fix 75) | §1 FS-16.1 | `foundations/candidates/C-6.2.md` | §1 Δ-P1 | 279, 281–282 | third bullet not copied (issue B8) |
| A145 | FS-16.1: durable in base text means power-durable | §1 FS-16.1 | `foundations/candidates/C-6.2.md` | §1 Δ-P1 | 283 | only its last two sentences are live (group B13) |
| A28 | Failure events (C-6.3 restatement) | §1 FS-16.1 | `foundations/candidates/C-6.3.md` | §1 Δ-P1 | 211–214, 216 | issue A4 |
| A29 | `err` read via FA-EX | §1 FS-16.1 | `foundations/candidates/C-6.4.md` | §1 Δ-P1 | 151 |  |
| A30 | ackAt pair; SC-2p; SC-2w | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P1 | 218–220 |  |
| A31 | SC-2p "landed" | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P1 | 153 |  |
| A32 | SC-9 Recovery | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P1 | 222–226 |  |
| A33 | SC-9 (iii) pointer | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P1 | 155 |  |
| A34 | Carry-over of FA-2 proofs; ordered models | §1 FS-16.4 | `foundations/candidates/C-6.5.md` | §1 Δ-P1 | 103–109 | Fix 105; replaces C-6.4 paragraph |
| A35 | Namespace actions | §1 FS-16.4 | `foundations/candidates/C-6.2.md` | §1 Δ-P2 | 309 | incorporated by C-6.3 "unchanged from C-6.2" |
| A36 | Namespace actions (C-6.3) | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P2 | 232 |  |
| A37 | FA-NS heading | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P2 | 234 |  |
| A38 | FA-NS(a) | §1 FS-16.5 | `foundations/candidates/C-6.5.md` | §1 Δ-P2 | 113–115 | Fix 104 |
| A146 | FA-NS(b), Fix 77 (C-6.2) | §1 FS-16.5 | `foundations/candidates/C-6.2.md` | §1 Δ-P2 | 315 | incorporated by C-6.3 FA-NS(b) "as in C-6.2 Fix 77" (group B14) |
| A39 | FA-NS(b)–(d) | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P2 | 236–237 |  |
| A40 | FA-NS(e) | §1 FS-16.5 | `foundations/candidates/C-6.4.md` | §1 Δ-P2 | 176–179 | Fix 97 |
| A41 | Deployment declaration | §1 FS-16.4 | `foundations/candidates/C-6.2.md` | §1 Δ-P3(i) | 323–330 | incorporated by C-6.3 Δ-P3(i) |
| A42 | Class order; minimum delay | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(i) | 248–250 | Fix 88 |
| A43 | FA-8 Latency | §1 FS-16.5 | `foundations/candidates/C-6.2.md` | §1 Δ-P3(i) | 334–336 | incorporated by C-6.3 "unchanged from C-6.2" |
| A44 | SC-10 Timeliness | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(i) | 254–256 |  |
| A45 | SC-10 amended | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P3(i) | 183 | Fix 100 |
| A46 | Epochs; head and liveness; κ-durability; grace | §1 FS-16.1 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(ii) | 260–272 | Fix 80 |
| A47 | κ-binding (strict) | §1 FS-16.1 | `foundations/candidates/C-6.6.md` | §1 Δ-P3(ii) | 134 | Fix 106; replaces C-6.3 line 274 (issue B9) |
| A48 | Floor | §1 FS-16.1 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(ii) | 276 |  |
| A49 | Lemma: power-binding implies proc-binding | §1 FS-16.1 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(ii) | 278 |  |
| A50 | Rest of C-6.3 (ii) unchanged; lemma holds | §1 FS-16.1 | `foundations/candidates/C-6.6.md` | §1 Δ-P3(ii) | 136 |  |
| A51 | Consistency | §1 FS-16.1 | `foundations/candidates/C-6.4.md` | §1 Δ-P3(ii) | 187–195 | replaces C-6.3 consistency paragraph |
| A52 | D1, D2′, D3′, D4′, D5–D7 | §1 FS-16.3 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(iii) | 305–309 |  |
| A53 | D8′ Mint reservation | §1 FS-16.3 | `foundations/candidates/C-6.5.md` | §1 Δ-P3(iii) | 123–128 | Fix 86, amended by Fixes 94 and 103 |
| A54 | D8′ consequence | §1 FS-16.3 | `foundations/candidates/C-6.5.md` | §1 Δ-P3(iii) | 130 |  |
| A55 | D8′ sufficient design | §1 FS-16.3 | `foundations/candidates/C-6.2.md` | §1 Δ-P3(iii) | 366 | kept by C-6.3 ("two-slot design stands") |
| A56 | D8′ two-slot design stands | §1 FS-16.3 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(iii) | 318 |  |
| A57 | FS-16.6 amended | §1 FS-16.6 | `foundations/candidates/C-6.2.md` | §1 Δ-P3 | 368 | incorporated by C-6.3 |
| A58 | Serial bullet | §1 FS-16.4 | `foundations/candidates/C-6.2.md` | §1 Δ-P3 | 370 | incorporated by C-6.3 |
| A59 | FS-16.6, serial bullet (C-6.3) | §1 FS-16.6 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(iii) | 320 |  |
| A60 | Serial bullet amended | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P3(v) | 217 |  |
| A61 | Maintenance | §1 FS-16.4 | `foundations/candidates/C-6.5.md` | §1 Δ-P3(v) | 140 | Fix 102; replaces C-6.4 "Maintenance files" (issue B10) |
| A62 | Identity table | §1 FS-16.7 | `foundations/candidates/C-6.2.md` | §1 Δ-P3(iv) | 374–383 | incorporated by C-6.3; issue B3 |
| A63 | Identity: C-6.3 changes | §1 FS-16.7 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(iv) | 324–327 |  |
| A64 | Identity: withdrawal | §1 FS-16.7 | `foundations/candidates/C-6.5.md` | §1 Δ-P3(iv) | 133 | issue B3 |
| A65 | Identity: guarantee stated; Alloc form | §1 FS-16.7 | `foundations/candidates/C-6.5.md` | §1 Δ-P3(iv) | 135–136 |  |
| A66 | FS-16.7 targets | §1 FS-16.7 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(iv) | 329–333 |  |
| A67 | Targets: assumptions | §1 FS-16.7 | `foundations/candidates/C-6.2.md` | §1 Δ-P3(iv) | 391 | not restated by C-6.3; not withdrawn |
| A68 | Delayed programs | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(v) | 337 |  |
| A69 | SC-1m Prefix atomicity | §1 FS-16.4 | `foundations/candidates/C-6.6.md` | §1 Δ-P3(v) | 159–164, 166 | Fix 107; restates SC-1m in full |
| A70 | Logical image | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P3(v) | 213 |  |
| A71 | Mixed sequences | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P3(v) | 215 | Fix 93 |
| A72 | Trace model TraceC6 | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P3(v) | 344 |  |
| A73 | FA-1′(a) | §1 FS-16.5 | `foundations/candidates/C-6.5.md` | §1 Δ-P4 | 145 | Fix 104 |
| A74 | FA-1′(b) | §1 FS-16.5 | `foundations/candidates/C-6.4.md` | §1 Δ-P4 | 223 | Fix 92 |
| A75 | FA-1′(c), (d), (e) | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P4 | 353–355 |  |
| A76 | FA-1′(b)–(d) pointer; (e) explicit assumption | §1 FS-16.5 | `foundations/candidates/C-6.5.md` | §1 Δ-P4 | 146–147, 149 | (e) restated; governs |
| A77 | FA-1 as a special case | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P4 | 357 |  |
| A78 | SC-8 ErrFault | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P4 | 365 |  |
| A79 | SC-8 amended | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P4 | 232–234 |  |
| A80 | SC-8 amended (mappings, directories) | §1 FS-16.4 | `foundations/candidates/C-6.5.md` | §1 Δ-P4 | 151 |  |
| A81 | SC-DR | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P4 | 236 | Fix 85 amended |
| A82 | SC-DR written extent | §1 FS-16.4 | `foundations/candidates/C-6.5.md` | §1 Δ-P4 | 153 |  |
| A83 | SC-DR sufficient designs | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P4 | 369–372 | incorporated by C-6.4 "Designs (a) to (c) are as in C-6.3" |
| A84 | SC-RM | §1 FS-16.4 | `foundations/candidates/C-6.5.md` | §1 Δ-P4 | 155–159 | Fix 90, amended by Fix 101 |
| A85 | FA-6′ DeclaredCorruption | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P5 | 385–388 | Fix 87 |
| A86 | FA-6′ under TornDetect | §1 FS-16.5 | `foundations/candidates/C-6.4.md` | §1 Δ-P5 | 258 |  |
| A87 | SC-INT | §1 FS-16.4 | `foundations/candidates/C-6.3.md` | §1 Δ-P5 | 390 |  |
| A88 | SC-INT amended | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P5 | 260 |  |
| A89 | RocksDB row G | §1 FS-16.4 | `foundations/candidates/C-6.4.md` | §1 Δ-P5 | 262 |  |
| A90 | RocksDB row G reason (V20-E4 fix) | §1 FS-16.4 | `foundations/candidates/C-6.5.md` | §0.6 | 47–48, 60 | disposition row; only statement of the fix (issue B6) |
| A91 | FA-2T (draft 1) | §1 FS-16.5 | `foundations/candidates/C-6.md` | §1 Δ-P6 | 559–561 | last sentence withdrawn by C-6.3 (issue B2) |
| A92 | FA-2T (C-6.2 restatement) | §1 FS-16.5 | `foundations/candidates/C-6.2.md` | §1 Δ-P6 | 443 | SC-INT sentence withdrawn by C-6.3 |
| A93 | FA-2T corrected sentence | §1 FS-16.5 | `foundations/candidates/C-6.3.md` | §1 Δ-P6 | 400 |  |
| A94 | FA-2T with TornDetect | §1 FS-16.5 | `foundations/candidates/C-6.4.md` | §1 Δ-P6 | 266–269 | Fix 95 |
| A95 | "Torn landing" (V20-E3 fix) | §1 FS-16.5 | `foundations/candidates/C-6.5.md` | §0.6 | 47–48, 59 | disposition row; only statement of the fix (issue B6) |
| A96 | C6-P record (C-6.6) | §1.0F | `foundations/candidates/C-6.6.md` | §1 Δ-P7 | 170–179 |  |
| A97 | C6-P record (C-6.7 additions) | §1.0F | `foundations/candidates/C-6.7.md` | §1 Δ-P7 | 169–178 |  |
| A98 | F-86 discharged | §1.0F | `foundations/candidates/C-6.7.md` | §1 Δ-K3 note | 165 |  |
| A99 | Faithfulness record (FAITH6) | §1.0F | `foundations/candidates/C-6.8.md` | §1 Δ-FT | 183–199 |  |
| A100 | Freeze-condition status; F-74; proviso | §3 | `foundations/candidates/C-6.8.md` | §0.7 | 88–110 |  |
| A151 | Must be done before the freeze tag (C-6.2 §3.7 A) | §3.1 | `foundations/candidates/C-6.2.md` | §3.7 | 587–599 | C6-Pre is in class A |
| A152 | May be carried (C-6.2 §3.7 B) | §3.1 | `foundations/candidates/C-6.2.md` | §3.7 | 601–607 |  |
| A153 | C6-Pre as in C-6.2; carried list (C-6.3) | §3.1 | `foundations/candidates/C-6.3.md` | §3.7 | 437–438, 446, 449–456 | later governs for the carried list |
| A156 | RC6 live rows (C-6.2) | §3.3 | `foundations/candidates/C-6.2.md` | §3.3 | 542–543, 555, 565, 567, 573, 579–580 |  |
| A157 | RC6 changes (C-6.3) | §3.3 | `foundations/candidates/C-6.3.md` | §3.3 | 427–428, 431–433 |  |
| A101 | §4.9 C6-Pre (final) | §4.9 | `foundations/candidates/C-6.8.md` | §4.9 | 205–269 |  |
| A102 | Frozen limitations apply | §7 | `foundations/candidates/C-6.md` | §7 | 915 |  |
| A103 | L-12 reverted | §7 | `foundations/candidates/C-6.6.md` | §7 | 279 |  |
| A104 | L-108 | §7 | `foundations/candidates/C-6.2.md` | §7 | 698 | stale: issue A1 |
| A105 | L-114, L-115, L-116, L-117 | §7 | `foundations/candidates/C-6.md` | §7 | 904–907 | incorporated by C-6.2 "as in draft 1" |
| A106 | L-118 (base) | §7 | `foundations/candidates/C-6.3.md` | §7 | 516 |  |
| A107 | L-118 (amended) | §7 | `foundations/candidates/C-6.5.md` | §7 | 204 | governs the no-ABA sentence |
| A108 | L-119, L-120 withdrawn | §7 | `foundations/candidates/C-6.3.md` | §7 | 523 |  |
| A109 | L-121 | §7 | `foundations/candidates/C-6.2.md` | §7 | 702 | stale: issue A2 |
| A110 | L-122 | §7 | `foundations/candidates/C-6.2.md` | §7 | 703 |  |
| A111 | L-123 | §7 | `foundations/candidates/C-6.3.md` | §7 | 517 |  |
| A112 | L-123 note | §7 | `foundations/candidates/C-6.7.md` | §7 | 288 |  |
| A113 | L-124 | §7 | `foundations/candidates/C-6.5.md` | §7 | 205 |  |
| A114 | L-125 | §7 | `foundations/candidates/C-6.3.md` | §7 | 519 |  |
| A154 | L-126 (C-6.3) | §7 | `foundations/candidates/C-6.3.md` | §7 | 520 | group B15 |
| A115 | L-126 | §7 | `foundations/candidates/C-6.4.md` | §7 | 338 |  |
| A116 | L-126 amended | §7 | `foundations/candidates/C-6.5.md` | §7 | 206 |  |
| A155 | L-127 (C-6.3) | §7 | `foundations/candidates/C-6.3.md` | §7 | 521 | group B15 |
| A117 | L-127 | §7 | `foundations/candidates/C-6.4.md` | §7 | 339 |  |
| A118 | L-128 | §7 | `foundations/candidates/C-6.3.md` | §7 | 522 | stale: issue A2 |
| A119 | L-129 | §7 | `foundations/candidates/C-6.4.md` | §7 | 340 |  |
| A120 | L-130 | §7 | `foundations/candidates/C-6.4.md` | §7 | 341 |  |
| A121 | L-130 amended | §7 | `foundations/candidates/C-6.5.md` | §7 | 207 |  |
| A122 | L-131 | §7 | `foundations/candidates/C-6.5.md` | §7 | 208 |  |
| A123 | L-132 | §7 | `foundations/candidates/C-6.6.md` | §7 | 280 |  |
| A124 | L-132 amended | §7 | `foundations/candidates/C-6.7.md` | §7 | 285 |  |
| A125 | L-133 | §7 | `foundations/candidates/C-6.6.md` | §7 | 281 |  |
| A126 | L-134 | §7 | `foundations/candidates/C-6.7.md` | §7 | 286 |  |
| A127 | L-134 narrowed | §7 | `foundations/candidates/C-6.8.md` | §7 | 284 |  |
| A128 | L-135 | §7 | `foundations/candidates/C-6.7.md` | §7 | 287 |  |
| A129 | L-136 to L-139 | §7 | `foundations/candidates/C-6.8.md` | §7 | 285–288 |  |
| A158 | U-1 (text) | §8.1 | `foundations/candidates/C-6.md` | §8 | 921 | incorporated by C-6.2 "carried"; U-3–U-5, U-7, U-8, U-10 keep their text in base C-5.6 §8 |
| A130 | U-1, U-3–U-5, U-7, U-8, U-10; U-2 | §8.1 | `foundations/candidates/C-6.2.md` | §8 | 710–711 |  |
| A131 | U-11, U-12 (text) | §8.1 | `foundations/candidates/C-6.md` | §8 | 924–925 | incorporated by C-6.2 "carried" |
| A132 | U-11, U-12 (C-6.2), U-13 | §8.1 | `foundations/candidates/C-6.2.md` | §8 | 712–714 |  |
| A133 | U-15 (text) | §8.1 | `foundations/candidates/C-6.md` | §8 | 928 | incorporated by C-6.2 "carried" |
| A134 | U-18, U-19, U-21, U-23 | §8.1 | `foundations/candidates/C-6.3.md` | §8 | 528–529, 531, 533 |  |
| A135 | U-25, U-26 | §8.1 | `foundations/candidates/C-6.4.md` | §8 | 348–349 |  |
| A136 | U-27, U-28 | §8.1 | `foundations/candidates/C-6.5.md` | §8 | 215–216 |  |
| A137 | U-31 | §8.1 | `foundations/candidates/C-6.6.md` | §8 | 289 |  |
| A138 | U-33, U-34 | §8.1 | `foundations/candidates/C-6.7.md` | §8 | 299–300 |  |
| A139 | U-35 | §8.1 | `foundations/candidates/C-6.8.md` | §8 | 294 |  |
| A140 | U-16 closed | §8.2 | `foundations/candidates/C-6.2.md` | §8 | 717 |  |
| A141 | U-20 retired | §8.2 | `foundations/candidates/C-6.3.md` | §8 | 530 |  |
| A142 | U-17 answered; U-24 closed | §8.2 | `foundations/candidates/C-6.5.md` | §8 | 212–213 |  |
| A143 | U-14, U-22, U-29, U-30, U-32 closed | §8.2 | `foundations/candidates/C-6.7.md` | §8 | 292–297 |  |
| A144 | U-14 re-confirmed | §8.2 | `foundations/candidates/C-6.8.md` | §8 | 293 |  |

**Orchestrator resolutions (no source file; text of §0.F is the orchestrator's decision as recorded by the assembler):**

| Resolution | Subject | Clauses carrying the pointer |
|---|---|---|
| R-1 | L-108 withdrawn and replaced (issue A1) | L-108 (§7) |
| R-2 | L-121 and L-128 withdrawn (issue A2) | L-121, L-128 (§7) |
| R-3 | Δ-E1 as assembled (issue A3) | none |
| R-4 | Failure events: the later text governs (issue A4) | Failure events (C-6.2 block; C-6.3 block), §1 FS-16.1 |
| R-5 | U-1 to U-13 and U-15: checked, none answered (issue A5) | none |
| R-6 | Δ-K3: the C6-K3 condition is satisfied (issue A6) | FS-12.9 χ sentence (§1) |
| R-7 | F-74 modelled; stale FAITH6 statements superseded (check B-1) | A99, A100, L-136 to L-139 block; issue C2 edited in place |
| R-8 | L-122 restated (check B-2) | L-122 (§7) |
| R-9 | Freeze order: C6-Pre before the tag (check B-5, N-9) | A100 (C6-Pre row), A101 (§4.9 instruction 1), A99 (FAITH6 target) |
| R-10 | Fix 109: "E₅'s plan" for (TC)(i); L-140 (orchestrator, from the F-74 re-check) | Δ-K8 block (§1 FS-12.6); L-136 to L-139 block (L-140 added) |
| R-11 | The `div`/`mod` lemmas stay in `C6/` (check N-7) | A8 |
