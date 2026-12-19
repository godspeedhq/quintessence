# C6-final-check: independent check of `foundations/candidates/C-6-final.md`

**Subject.** `foundations/candidates/C-6-final.md` as committed at `87b6466` (assembled from drafts 1–8 at `79823a9`). Read against `C-6.md` … `C-6.8.md`, frozen C-5.6 v1 and C-4.12 v1 (by `git show <tag>:<path>`), `formal/lean/Quintessence/C6/` and `FAITH6.md` at HEAD `cad4ded`.

**Scope.** What `scripts/verify_c6_assembly.py` cannot check: governance, completeness, base references, §0.F, internal consistency. I re-ran the script once only to confirm its baseline ("A-blocks 144 mismatches 0 … dangling []") [Text, script output]. Line-for-line copy fidelity is not re-checked here.

**Isolation.** I did not read, list or hash the sealed repository. I did not open `validation/commitments.md` or `research/agent-log.md`. I ran no Lean, modified no other file, and committed nothing.

**Labels.** [Text]: read from the cited file and line. [Git]: output of the stated git command. [Grep]: found or not found by `grep`. [IA]: my inference.

---

## 1. What was verified and found correct

- **Frozen bases (§0.0)** [Git]:
  - `git rev-parse freeze/C-5.6-v1^{commit}` = `045c877d…2d07` and `freeze/C-4.12-v1^{commit}` = `3b97afc1…6be6f0`. Both tags are annotated; the "Tag commit" column correctly gives the peeled commit.
  - The C-5.6 blob is `6ee861e1…c492c5`, as stated.
  - `git show <tag>:<path> | sha256sum` gives `31b3bc1d…cad72a` (C-5.6) and `509d7ed8…ed8003` (C-4.12). Both match.
  - The files have 1,766 and 2,828 lines, as stated.
  - `79823a9` and `87b6466` resolve.
- **Lean names** [Grep]:
  - Every backticked identifier in C-6-final that names a Lean declaration is declared somewhere in `formal/lean` (11,063 declarations indexed).
  - Every C6-specific name (suffix `6`, `…L`, `RunLenOK`, `nilRef`, `TStep`, `Fate`, `RPH6`, `RzTau6`, `TInvT`, `TLive`, `rec_index`, `wlog_eq_wlogH`) is declared under `C6/`.
  - The only names left unresolved are module or file names (all present), paper names (`TraceC6`, marked proposed), and ledger names stated as not built (`costFuel6_up`, `costGrade6_le`).
  - R-6's four theorems are at `NcKMapGrade6.lean:356`, `NcRun6.lean:216` and `RunLen6.lean:120, 150`.
- **Governance (sampled)**:
  - Every Δ-P / FS-16 block, every Δ-K item, the ledger, the freeze table, §4.9 and every limitation and U-row: the cited source is the latest text that states the clause. Exceptions are listed below.
  - Δ-K8 = C-6.8 Fix 109 in full.
  - κ-binding = C-6.6 Fix 106.
  - SC-1m = C-6.6 Fix 107 in full.
  - D8′ = C-6.5.
  - SC-RM = C-6.5.
  - FA-NS(a) = C-6.5; FA-NS(e) = C-6.4.
  - FA-1′(a) = C-6.5; FA-1′(b) = C-6.4; FA-1′(e) = C-6.5.
  - Carry-over paragraph = C-6.5.
  - L-134 = C-6.7 narrowed by C-6.8.
  - §4.9 and the freeze table = C-6.8.
- **Coverage**:
  - U-1…U-35 are each present with their final status. U-6 and U-9 are closed in base C-5.6 §8 (lines 1755ff), as R-5 says.
  - L-12, L-108, L-114…L-139 are all present.
  - Every live Fix 72–109 has its content in some block, except Fix 77 (B-3).
- **§0.F pointers** sit on the clauses each resolution names: R-1 on A104, R-2 on A109 and A118, R-4 on A27 and A28, R-6 on A16. R-4's premise holds: `dsync(dir)` is a namespace action (C-6-final line 469).

---

## 2. Findings

### BLOCKING

**B-1. F-74 / FAITH6 drift after `cad4ded`: the freeze text contradicts the table it freezes with.**
- **What changed.** Commit `cad4ded` ("C6 Lean model: probe count (F-74) modelled") landed after `87b6466` [Git]. It made FAITH6 row F-74 **MATCH / EXACT** and the counts "29 MATCH, 1 PARTIAL, 6 NOT-MODELLED; 21 EXACT … 4 NOT-MODELLED" (`FAITH6.md` lines 68, 91–95).
- **Stale text in C-6-final:**
  - A99 (lines 866–872): 28 MATCH, 7 NOT-MODELLED, F-74 NOT-MODELLED;
  - L-139, first bullet (line 1167): "F-74 … NOT-MODELLED; a model is pending";
  - the §3 F-74 paragraph and proviso (lines 906–911);
  - issue C2 (line 49).
- **Contradiction.** The new MATCH row targets "Δ-K8 / Fix 108 (C-6.7)" (FAITH6 line 68; RECHECK6 diff in `cad4ded`: "done against C-6.7 Fix 108"). Fix 109 replaced Fix 108 (C-6-final line 275). A99 (line 881) asserts "No MATCH row cites a clause that C-6.7 or C-6.8 changed", which is now false. Through R-1's replacement L-108 (line 97), MATCH rows are F₆'s machine-checked claims, so F₆ would claim a check against a superseded clause.
- **Proviso.** §3's proviso is triggered in form: the model landed before freeze. It reports no defect in Fix 109. It does record a spec observation: `probe_𝔅 ≤ E` holds only for TC-free formulas. That observation agrees with L-123 (line 1054).
- **Fix needed.** Either re-target F-74 to Fix 109 and confirm that the grant-member and quantifier additions are modelled (the `grantAll` flag is described as "C-6.8's possible clause"), or mark F-74 DEV against Fix 109. Then add an R-7 that updates A99, L-139, §3 and C2.

**B-2. L-122 contradicts the FA-2T correction (A93) and TornDetect (A94). The contradiction is not in the Assembly issues.**
- L-122 (C-6.2, line 1048): "FA-2T durability and SC-INT rest on PerfectDetection over a **detectable** CM".
- A93 (C-6.3, line 814): "Torn pending writes are crash outcomes, so they are handled by the backend's FA-2T crash correctness … **not by a CM**." The draft-2 SC-INT/CM sentence is withdrawn.
- A94 (C-6.4, line 820): FA-2T rests on **TornDetect**, a separate assumption.
- No later draft restates L-122 [Grep: `L-122` occurs only in `C-6.md:912` and `C-6.2.md:703`]. So the limitation asserts what the governing FA-2T text denies.
- **Fix needed.** Add an R-n that restates L-122. For example: "FA-2T durability rests on TornDetect (Fix 95) and the backend's FA-2T crash correctness; SC-INT rests on PerfectDetection over a detectable, block-local CM; rollback-type corruption is outside every admissible CM."

**B-3. FA-NS(b): the referenced text of Fix 77 is missing, contrary to the file's own governing rule.**
- A39 (C-6.3, line 487) says crash outcomes "are as in C-6.2 Fix 77".
- The file's rule (line 10) is that referenced text "is copied as well, in its own tagged block, **before** the block that incorporates it". C-6.2 FA-NS(b) (`C-6.2.md` line 315) is not copied.
- Content lost:
  - the trigger "(or after an `err` on a `dsync`)";
  - the meaning of rename atomicity: "`g` denotes its old file or `f`'s file, never neither (when `g` existed)".
- **Fix needed.** Copy `C-6.2.md` line 315, or the (b) bullet of lines 313–317, before A39.

**B-4. Missing incorporated clauses: the reading rule and the labels.**
- C-6.3's status block (lines 6–8) incorporates "draft 2's reading rule" and "draft 2's labels" by reference. C-6.8's manifest (§9.1 row 4, line 311) lists both as C-6.2's contribution to F₆. Neither is in C-6-final, and neither is in the "Left out" list (line 12).
- **Reading rule** (`C-6.2.md` lines 31–33, [Def]): read F₅.₆ as F₆, L₅ as L₆, Β₅ as Β₆, and E₅/E₀ as E₆ in carried text. With Β₆ = Β₅ and E₆ = E₅ (line 88), its cost half is vacuous, but the F/L renaming is still live.
- **Labels** (`C-6.2.md` line 62; `C-6.md` lines 51–61):
  - These define (proposed), [MC, as reported], [Eval, as reported] and RC6.
  - C-6-final also uses labels that are defined only in the later drafts' status blocks: [MC-C6, as reported], [Eval-Py], [CEx-MC5], [Graded].
  - None of these is defined anywhere in C-6-final.
- **Fix needed.** Copy C-6.2 lines 31–33 and the label tables, and add the later drafts' label definitions, or add an R-n that records them.

**B-5. Freeze-condition classification is missing. Whether C6-Pre must be done before the tag is unresolved.**
- C-6.2 §3.7 (lines 587–607) splits conditions into **"A. Must be done before the freeze tag"**, which includes **C6-Pre**, and **"B. May be carried"**:
  - the FA-2T backend;
  - no-resurrection [IA];
  - RC-36's history half;
  - RC-37 [Conj];
  - NO-15, NO-7 to NO-10;
  - the A0–A6 checker as a Stage D precondition.
- C-6.3 §3.7 incorporates this ("C6-FT, C6-R, C6-Pre: as in C-6.2", line 446) and keeps a "Carried, with labels" list (lines 449–456). No later draft reclassifies C6-Pre.
- The final freeze table (line 904) lists C6-Pre as "open", with no A/B classification and no carried list.
- C-6.8 §9.2 (`C-6.8.md` line 354) proposes freezing **before** C6-Pre's commit. Taken with C-6.2 §3.7(A), the freeze order is contradictory.
- **Fix needed.** Copy the A/B rule and the carried list. Then add an R-n that decides whether C6-Pre precedes the tag. If C-6.2 §3.7(A) stands, freeze waits for C6-Pre.

**B-6. §0.0 says D1 is unchanged, but §1 restates D1.**
- Table row FS-16.3 (line 80): "D1, D5, D6, D7 unchanged".
- A52 (line 582) gives a new D1: "After any failure events …, resume at a state of the current lineage (`⊑ h(R)`) …". Base D1 (C-4.12 FS-16.3) says "after a crash … some state `σ_j` of the committed sequence".
- §0.0 says "Nothing else in either base changes" (line 69), so the table and §1 contradict each other.
- **Fix needed.** Change the cell to "D1 restated (lineage, failure events); D5, D6, D7 unchanged".

### NON-BLOCKING

**N-1. The RC6 list (§3.3) is omitted without being declared as left out.**
- C-6.2 §3.3 (lines 538–581) and C-6.3 §3.3 (lines 425–433) are incorporated (C-6.3 line 6) and named in the C-6.8 manifest (line 311).
- Most rows were reopened only by Δ-A1, now in the ledger. These rows remain live:
  - RC-12, RC-30 (P3);
  - RC-22 (nc);
  - RC-24 (P1–P6, with C-6.3's added reopeners);
  - RC-36 (D8′);
  - RC-37 (not reopened).
- The identity table (A62, lines 643–644) cites RC-24 and RC-36.
- **Fix needed.** Copy those rows, or add §3.3 to "Left out" with a reason.

**N-2. The §0.0 list of base clauses that C-6 changes is incomplete.**
- **FS-16.1.** C-4.12's index-based "durable at t" (C-4.12 FS-16.1, last paragraph) is superseded by κ-durability (A46), but the table says FS-16.1 only "adds".
- **Bridging sentence dropped.** The sentence "'Durable' in C-4.12's text means power-durable" (`C-6.2.md` line 283) is lost with the third bullet that B8 drops, and no later draft restates it.
- **FS-16.3.** The base bullet "D3 and D4 are consequences of D2 [IA]" is still incorporated, but does not hold as stated for D2′–D4′ under delayed classes [IA].
- **FS-16.5.** The base preamble "environment satisfies FA-4 to FA-7" is not amended for FA-8, FA-EX or FA-NS.
- **Serial implementations.** Two bullets are amended, not one: the third (A58) and the fifth (A60, A72).
- **Other base sections.** The table does not say that base §0.3, §1.0F, §3 and §4 are replaced by C-6's ledger, FAITH6, freeze table and §4.9.

**N-3. Two partial amendments are not listed in group B.**
- **A30 → A31: SC-2p "landed".** C-6.3 uses SC-9(i); C-6.4 uses SC-9(ii), with intact value and "a torn write has not landed".
- **A96 → A97: C6-P record.** A96 says "D2′ for delayed components: **open**" and gives the F-87 gap "not lifted to `DMech`". A97 says it is discharged and gives the gap as "none".
- In both cases the later block governs, but a reader is not told so.

**N-4. L-126 and L-127: sentences of the C-6.3 rows are dropped without decision.**
- C-6.3 L-126 (line 520): "File systems without that behaviour need another realisation of SC-DR for names, which C-6 does not provide."
- C-6.3 L-127 (line 521): "The delayed classes rest on SC-1m, with one required backend."
- The C-6.4 rows do not restate these sentences, yet the C-6.3 rows are not copied. L-118, by contrast, is treated as a partial amendment.
- This is inconsistent with the §7 rule "every live row is copied in draft order" (line 989). Decide and record the decision.

**N-5. R-3 drops more than the `div`/`mod` sentence.**
- C-6.2 Δ-E1 (line 451) and draft 1 (`C-6.md` line 595) also say three other things:
  - the A0–A6 checker is a Stage D precondition;
  - NO-15 is recommended;
  - E1's limits carry.
- None of these survives in C-6-final (see also B-5).

**N-6. R-6 does not settle the open half of issue A6.**
- R-6 says the C6-K3 condition is satisfied, which makes the [IA] labelling rule lapse for **every** template.
- Issue A6 (line 30) proposed that the rule stays for other templates, and A18 (line 348) says other templates' positive nc claims "remain claims to be proved".
- State explicitly whether those claims carry [IA].

**N-7. A8's model consequence was not carried out.**
- A8 (line 209) says the `div`/`mod` lemmas (`Values6`, `tcost6_div`, `tcost6_mod`, `Vec6`) move to `NotInScope` at C6-FT.
- C6-FT is "done" (line 902), but `Values6.lean`, `Vec6.lean` and `Cost6.lean:243` (`tcost6_div`) are still in `C6/`. `C6/NotInScope/` holds only `Ext6.lean` and `Iser6.lean` [Git ls].
- L-139 (line 1167) records the resulting DEV instead.
- Annotate A8.

**N-8. A77's [IA] is no longer exact under Fix 104.**
- A77 (line 730): "by (a) no `err` is ever reported" under FA-1.
- FA-1′(a) (A73, line 709) also lets a flush report `err` after a namespace I/O failure, with no failed writeback.
- FA-1 therefore needs "and no namespace I/O failure" for that [IA] to hold.

**N-9. Freeze-step instructions still name C-6.8.**
- A99 (line 881): the FAITH6 target "should name C-6.8".
- §4.9 instruction 1 (line 924): the subject is "C-6.8 at commit `<id>`".
- With a consolidated freeze, both should name C-6-final or the frozen tag, as C-6.8 §9.2(4) itself proposes.

**N-10. Serial bullet versus maintenance rule.**
- A60 (C-6.4) keeps "maintenance flushes **of disjoint files**".
- A61 (C-6.5 Fix 102) replaced the "disjoint files" bullet, but says the serial bullet "allows only these maintenance flushes".
- Whether maintenance data must be in disjoint files is now ambiguous.

**N-11. §8's base reference is circular.**
- §0.0 (line 86) replaces base §8 with "as in §8 here".
- A130 gives U-1, U-3–U-5, U-7, U-8 and U-10 only as "carried", and their text exists only in base §8.
- Issue A5 says draft-1 text was copied where C-6.2 says "carried", but draft 1's U-1 text (`C-6.md` §8) was not copied.

**N-12. "L₆ ⊋ L₅" in A8 (line 210) is ambiguous.**
- In C-6.6 the phrase meant the model's L6. Read in F₆, it suggests that the logic is larger than L₅.
- No clause states that L₆ = L₅ now that Δ-A1 is in the ledger.

### EDITORIAL

- **E-1.** L-117 (line 1016) still mentions the "volatile class", which is now in the ledger.
- **E-2.** A12's [Src] note (line 257), "makes no claim that it is done", is stale given A21 (line 371).
- **E-3.** `TraceC6` is still called "(proposed)" (A61 line 629, A72 line 701), although A96 cites `PTr6` (`TStep`) as its model.
- **E-4.** R-1's fidelity list "(EXACT, DEV, NOT-MODELLED)" (line 97) omits "inherited" and "NotInScope".
- **E-5.** §0.0 gives the C-4.12 blob as "(as tagged)". The value is `b410d7bcf59c1b15dd5058b99a32857bd61ff908` [Git].
- **E-6.** L-125 (line 1072), "every block of the store", is looser than SC-DR's "written extent" (A81, A82).
- **E-7.** L-139 omits F-78.4 (DEV) and F-B (NOT-MODELLED), both listed in A99.
- **E-8.** Two FAITH6 citation slips:
  - The freeze-table C6-K3 row (line 893) lists the positive theorem first but cites "F-73.n, F-73.p" in reverse order.
  - A21 (line 371) cites "F-54, F-73.n" for grades that include `kmap_grade_nc6L`, which is FAITH6 F-73.p (line 64).
- **E-9.** §0.0 says "amends the serial bullet" in the singular (line 81). See N-2.

---

## 3. Checks on §0.F

- **R-1.** Consistent with the drafts. It is affected by B-1: its "MATCH rows" now include F-74, which targets Fix 108. See also E-4.
- **R-2.** Consistent. L-121 and L-128 occur only in drafts 1–3 [Grep]. The pointers are correct.
- **R-3.** Consistent as a decision, but its scope is wider than it states (N-5).
- **R-4.** Consistent with FS-16.4 (A35, A36), FA-EX (A25) and FA-NS(e) (A40). The C-6.4 reading in A29 needs no pointer. No conflict with the other resolutions.
- **R-5.** Verified against base §8 and the drafts. U-6 and U-9 are the only base closures. Correct.
- **R-6.** The cited names are verified. It leaves the per-template question open (N-6).
- **Mutual consistency.** No R-block contradicts another.

---

## 4. Counts and verdict

- **BLOCKING: 6** (B-1 to B-6).
- **NON-BLOCKING: 12** (N-1 to N-12).
- **EDITORIAL: 9** (E-1 to E-9).

**Verdict: FIT AFTER LISTED FIXES.**
- Every BLOCKING item can be fixed by a copy from a named draft line (B-3, B-4, B-5), a one-cell edit (B-6), or an orchestrator resolution (B-2, B-5's sequencing decision, B-1).
- None requires redesigning a clause.
- B-1 also needs a decision on F-74's target (Fix 108 versus Fix 109) before FAITH6 and C-6-final are frozen together.
