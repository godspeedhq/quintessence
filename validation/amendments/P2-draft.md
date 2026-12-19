# Amendment P2 to `validation/PROTOCOL.md` (draft)

- **Status:** draft for the orchestrator. Nothing here is adopted. `validation/PROTOCOL.md` is unchanged. No frozen file was read for editing or changed.
- **Base:** `validation/PROTOCOL.md` as of commit `c104d33` (217 lines). Every PROTOCOL line number below was checked with `grep -n` / `sed -n` against that commit.
- **Implements:**
  - F-031 §7.2 items 1–8 (`research/findings/F-031-stage-e-failure-analysis-C6.md` lines 233–257);
  - F-031 §9 protocol and process items R7-10, R7-11, R7-12, R7-14 (lines 293–297);
  - the grading decisions of F-030 (`research/findings/F-030-round4-grading-decisions.md` lines 11–19): Q-1 (sharpened test), Q-3, Q-4, Q-5, Q-6, Q-7, Q-8, Q-9, and its dated correction (line 5);
  - U-19 (frozen C-6 §8.1, `foundations/frozen/C-6-v1/C-6.md` line 1449): the forcing standard F1–F3 (same file, §0.1, lines 263–273).
- **Inputs read:** PROTOCOL in full; F-030 in full; F-031 §§1, 3, 5–10; `research/reviews/round4-audit-part1.md` §§1–7; `round4-audit-part2.md` §§1, 5–7; `research/reviews/G1-amendment-review.md` §0; `git show 5435105` (the C6-G1 precedent); F-028 (grep for D-1, V3-C2); frozen C-6 §0.1, R-3, L-136, L-137, U-19, U-34, U-35 (read only); `validation/disclosed/withheld/challenges-v4.md` lines 1105–1130 and `validation/disclosed/blind-invention/inventions-v4.md` line 667ff (acceptance criteria and self-check format). The sealed repository was not read.
- **Labels** (as in F-031): [Def] definition · [Emp] read or grepped from the cited file · [IA] informal argument · [Eng] engineering decision already taken by the orchestrator (cited) · [Eng-prop] engineering decision proposed here · [Unres] left open. The text inside each "Insert" or "Replace with" block is the proposed rule text itself; it is [Eng-prop] as a whole until adopted.

## How to read the items

Each item gives: **where** (stage, section, and the PROTOCOL line it follows or replaces, at `c104d33`), **what** (verbatim text, ready to paste), and **source**. Items are listed in file order, so line numbers of later items refer to the *unamended* file. Apply from the bottom up, or re-locate each anchor by its quoted text.

Text marked `‹…›` is a placeholder for the orchestrator (a date or a commit id). Text marked `[OPEN-n: …]` depends on an item in the final section and must be resolved before pasting.

## Summary of items

| Item | Where | What | Source |
|---|---|---|---|
| P2-0 | line 3 | Status line records the amendment | precedent (G-rules, C6-G1) |
| P2-1 | Stage A, after line 27 | Challenge-text requirements and sealing-agent self-check (items 5–6) | F-031 §7.2 item 5; R7-11; F-030 Q-6 |
| P2-2 | Stage C, after line 63 | Freeze preconditions: forcing statuses, pre-registration of the independent round, evaluator benchmark, A0–A6 checker | F-031 §7.2 items 6–8; R7-14; U-19 |
| P2-3 | Stage D, after line 90 | Pointer from "ill-posed" to G-9 | F-030 Q-1 |
| P2-4 | Stage D, after line 99 | New subsection: grading process (builders ≠ graders, checklist, consistency pass, independent audit, orchestrator's Q-list, summary) | F-031 §7.2 items 1–4 |
| P2-5 | Stage E, after line 109 | New subsection: forcing standard F1–F3 for revised candidates | U-19; C-6 §0.1 |
| P2-6 | G-1, lines 127–130 (replace) | G-1's exception covers accuracy bounds only | F-030 Q-4 |
| P2-7 | G-5, lines 187–191 (replace) | G-5 applied as written; geometry is a G-5 parameter; "presupposes constant …" note | F-030 Q-3; R7-11 |
| P2-8 | after line 200 (end of G-8) | New subsection: G-9 to G-15 | F-030 Q-1, Q-4..Q-9; R7-10, R7-12; F-031 §7.2 item 3(i) |

Non-retroactivity is stated in P2-0's status line, in the scope paragraph of P2-8, and in the opening sentence of P2-4. [Eng, F-030 Q-5: "Not retroactively … G-rules non-retroactive".]

---

## P2-0. Status line

- **Where:** line 3.
- **Source:** precedent. PROTOCOL records the F-028 rules (line 113) and C6-G1 (line 132) with a date; the status line was not updated for either [Emp]. [Eng-prop] Record all three now.
- **Replace** (exact old text, line 3):

```
**Status:** Definition (protocol v1, 2026-12-10).
```

- **with:**

```
**Status:** Definition (protocol v1, 2026-12-10). Amended by the F-028
grading rules (2026-12-18), by C6-G1 (2026-12-19) and by amendment P2
(‹date›, `validation/amendments/P2.md`). P2 applies from round 5 onward and
does not regrade rounds 1–4.
```

---

## P2-1. Stage A: challenge-text requirements and sealing-agent self-check

- **Where:** Stage A (line 9), after item 4, i.e. after line 27 ("fixed before the freeze, and the hash shows they were not altered afterwards."), before the blank line and `### Isolation` (line 29).
- **Source:** F-031 §7.2 item 5 (a)–(c) (lines 249–252); R7-11 (line 294); F-030 Q-6 (line 16); F-031 §6.2 row G-a (line 204).
- **Evidence it answers** [Emp]: 6 of 20 round-4 items were ill-posed and 2 more carried defects (F-030 §4 item 9, line 61). All 8 false-guarantee findings came from small bounded Lean models built by graders (F-031 line 204). The v4 self-checks "each re-ran only the example" (audit part 2 line 306; e.g. `challenges-v4.md` line 1127: "Each example was re-run by hand against its own definition and invariants before sealing"). C1's and C5's bounds omitted page capacity and sectors per page (audit part 1 lines 79–90, 177).
- **Insert:**

```
5. **Challenge-text requirements.** Every sealed item states:
   - (a) for every cost bound, each parameter of the challenge that the
     bound depends on, or a declaration that the parameter is constant. Device
     geometry (page capacity, sectors per page, block size, fan-out) counts as
     a parameter (G-5);
   - (b) for every bound on device reads, which state is memory-resident (for
     example "index and filter blocks are assumed cached"), with a size bound
     in the challenge's parameters. State not declared memory-resident is not
     treated as memory-resident (C6-G1 (b), G-15);
   - (c) for every composition item, whether its owners must be separately
     registered (installed as separate frozen extensions by different
     owners), or whether one construction that meets the item's written
     ownership properties is enough (G-14).
6. **Sealing-agent self-check.** Before sealing, each selection or invention
   agent does the following for each item and writes the results into the
   sealed file, in a section headed "Self-check":
   - (a) **Bounded model.** It builds a bounded executable model of the
     item's own operations (any language that runs without the repository,
     for example a small Lean or Python file) and checks every required
     guarantee, invariant and numbered obligation on all runs within stated
     bounds (number of operations, key and value domains, parameter values),
     not only on the example. It records, for each guarantee, the bounds used
     and the verdict. A guarantee the model refutes is repaired or removed
     before sealing; it is not sealed as written. The model file is sealed
     with the item and its SHA-256 is reported and committed with the item's
     hash (item 4). Lean runs obey the repository's memory rule (one Lean job
     at a time).
   - (b) **Reference sketch per cost bound.** For every cost bound, it sketches
     an implementation that meets the bound with constants independent of
     every parameter the bound does not name. If it cannot, the bound must
     name that parameter or declare it constant (item 5(a)).
   - (c) **Re-run of the example.** It re-runs the example against the
     item's definitions, as before.
   A self-check that covers only (c) does not meet this item. The self-check is
   not evidence that the item is well-posed; graders still apply G-9.
```

- **Notes** [Eng-prop]:
  - Item 5(b) is an addition of this draft, not a named F-031 recommendation. It follows from F-030 §4 item 4 (line 56: "real challenges rarely say so") and from audit part 1 line 120 (the "not on the device ⇒ memory" reading is not what (b) asks). See OPEN-5.
  - 6(a)'s "sealed with the item, hash committed" keeps the model out of the orchestrator's reach, consistent with item 3. It extends what is hashed; it does not change who may read it.
  - 6(a) cannot be checked by the orchestrator before disclosure (item 3). It is checked at Stage D: checklist item (h) in P2-4 records whether the self-check covered the guarantee found false.

---

## P2-2. Stage C: freeze preconditions

- **Where:** Stage C (line 47), in the bullet list of freeze conditions, after the faithfulness-table bullet, i.e. after line 63 ("statements are right; that remains the reviewer's job.)"), before the blank line and "The freeze consists of:" (line 65).
- **Source:** F-031 §7.2 items 6, 7, 8 (lines 253–257); R7-14 (line 297); U-19 (C-6 line 1449).
- **Evidence it answers** [Emp]: no round-4 case was machine-checked at template level; an eight-row read query on the C-6 evaluator exceeded 3 GB (F-030 §4 item 1, line 53); `evalQIx6` was used by no round-4 file (F-031 line 149); the A0–A6 checker did not exist although frozen C-6 R-3 calls it "a Stage D precondition" (C-6 line 203). No file predicted which round-4 items C-6's Δs would decide (F-031 §7.1 item 7, line 231).
- **Change of status** [Eng-prop]: frozen C-6 R-3 makes the A0–A6 checker a Stage D precondition, "not a freeze item" (line 203). R7-14 moves it, and the evaluator benchmark, to freeze. C-6 itself is not affected (its freeze is done).
- **Insert:**

```
- a forcing status for every addition in its change list, under the forcing
  standard in Stage E (F1 forced, F2 provisional, F3 ledger). Every
  provisional addition has been shown, as F2 requires, or withdrawn;
- a **pre-registration of the independent round**, committed before the
  sealed sets are disclosed: for each addition, the kinds of sealed case it
  is expected to decide (which outcome it should move, and why), and what
  result would count against it. "None expected" is a valid entry and must
  be stated as such. The pre-registration is not edited after its commit;
  misses are recorded in the round's results;
- an **evaluator benchmark**, passed and recorded: template-level evaluation
  of (i) the read query of a composition template with at least two owners'
  heads and (ii) the main query of one storage template, each on states of
  at least 20 facts, within a 3 GB memory cap, by the candidate's evaluator
  or by a compiled evaluator that is cross-checked against the kernel-checked
  evaluator (`decide +kernel`) on tiny states. The benchmark templates and
  states are fixed before the run and recorded with the result. For a
  candidate built on C-6, (i) and (ii) are V4-I6's `readQ` and the main
  query of one round-4 storage template;
- an **A0–A6 checker** that runs on the benchmark templates, with its output
  recorded.
```

- **Notes:** whether a failed benchmark blocks the freeze or only caps the round's evidence at "informal" is OPEN-3. Whether the pre-registration sits in Stage C (as here) or as the first step of Stage D is OPEN-7.

---

## P2-3. Stage D: pointer from "ill-posed" to G-9

- **Where:** Stage D, immediately after the outcome-category paragraph, i.e. after line 90 ("ill-posed** (the specification turns out to be contradictory or unsatisfiable).").
- **Source:** F-030 Q-1 (line 11).
- **Insert** (as a new paragraph, preceded by a blank line):

```
A required item that is false as written does not by itself make a
challenge ill-posed: G-9 decides between "challenge defect" (grade the
repaired challenge and record the defect) and "Challenge ill-posed".
```

---

## P2-4. Stage D: grading process

- **Where:** Stage D, after the subsection "Frozen-core rules during validation", i.e. after line 99 ("these is recorded as a **limitation of the candidate**."), before the blank line and `## Stage E` (line 101).
- **Source:** F-031 §7.2 items 1, 2, 3 (a)–(j), 4 (lines 235–248); F-031 §7.1 items 1–3 (lines 220–227); F-030 Q-2 (line 12) for the "conditional" mark in checklist item (e).
- **Evidence it answers** [Emp]: the round-4 graders built their own templates (F-031 §7.1 item 2, line 226); the audit moved 11 of 20 grades, 9 toward severity (F-030 line 5, as corrected); the recurring misreadings were G-5 read as permitting parameter-dependent constants (audit part 1 line 79: "met for fixed `C` (G-5 …)"; line 177: "met for fixed `S` (G-5)"), the decoder charge left out (lines 142, 158), L-136 / (b) read past (lines 112–120), G-1's exception widened (line 231), and false guarantees graded inconsistently (part 1 line 323ff; part 2 §5). Cross-batch inconsistencies: audit part 1 lines 323–325.
- **Insert:**

```
### Grading process (from round 5)

[Engineering decision, ‹date›. Amendment P2, from
`research/findings/F-031-stage-e-failure-analysis-C6.md` §7.2 items 1–4.]
These steps apply to every Stage D round from round 5 onward. Rounds 1–4
are not regraded by them.

1. **Builders and graders are different agents.** A *builder* presents the
   construction for a case: the template at program level (heads, guards,
   witness shape, cost rows), the proof obligations and their status, and
   its own claimed grade for each criterion and each bound. A *grader*, who
   built no case in the round, grades it. The grader does not change the
   template. A better design the grader sees is recorded as "fix argued"
   (G-2).
2. **Grading checklist.** The grader fills in the checklist below for every
   case, with one row per stated bound for items (a)–(f). Every entry is
   "yes", "no" or "not applicable", with a line reference into the challenge
   or the result. A case whose checklist is missing or has an unanswered
   entry is not graded.
   - (a) **Parameters (G-5).** Every parameter of the challenge is listed
     (geometry included). For each bound: is its constant independent of
     every parameter the bound does not name? If no, the bound is at
     unacceptable cost, and the result records "presupposes constant ‹p›".
   - (b) **Ordered outputs.** For every sequence-valued output: are the
     decoder used and its charge under the candidate's cost model stated, and
     is that charge included in the bound's check? An output made set-valued
     to avoid an ordering charge, where the client needs the order, is "no"
     (acceptance criterion on abstractions).
   - (c) **Memory-resident state (C6-G1 (b), G-15, and any candidate rule
     such as C-6 L-136).** For every bound graded "met" on a modelled-device
     read count: is every index over device heads, and every non-device head
     the operation reads, either declared memory-resident by the challenge
     text (cite the line) or covered by G-15? If no, the bound is unexpressed
     (G-7).
   - (d) **Expressible (G-1, G-10).** Is each bound a claim over a quantity
     the construction defines? Is G-1's exception used only for an accuracy
     bound over an idealised hash? Is every expected-cost bound presented as
     G-10 requires?
   - (e) **Presented template (G-2).** Is the graded template the one
     presented? Is every "fix argued" listed? Is every cost row that rests on
     a disputed reading of the challenge marked "conditional on ‹reading›"?
   - (f) **Space (G-12).** For each FS-12.9-style grade: does the space
     inequality hold? If a G-1(b) restatement is used instead, does the
     challenge state no space bound, and is the space price stated?
   - (g) **Cooperation regime.** Is the regime under which each grade is
     claimed stated (for C-6: χ)?
   - (h) **False required items (G-9).** For every required item found false:
     are (a), (b), (c) of G-9 each answered, with the outcome that follows?
     Did the item's self-check (Stage A item 6) cover it?
   - (i) **Strict headline (G-13).** For every interpretation choice: is it
     supported by the challenge text (cite the line)? If not, is the strict
     reading the headline and the lenient one recorded as a sensitivity?
   - (j) **Previous candidate.** Would the case grade the same on the
     previous frozen candidate? Yes or no, with a reason.
3. **Consistency pass by rule.** After all cases are graded and before the
   audit, one reviewer per checklist item (one reviewer may take several
   items) reads that item across every case of the round, in all batches, and
   lists every case where the same rule was applied differently. Each
   inconsistency is resolved by the grader, or passed to the audit as a
   question. The pass is recorded in the round's results directory.
4. **Independent audit (mandatory).** Before any round summary, an auditor
   who built and graded none of the round's cases audits every grade against
   PROTOCOL and the checklist [OPEN-6: and who drafted no part of the frozen
   candidate]. The auditor proposes a grade for each case and lists the
   questions whose answer would change a grade (a Q-list). The audit is
   recorded in `research/reviews/`.
5. **Orchestrator's decisions.** The orchestrator decides each question of the
   Q-list in a finding (as F-030 did for round 4), stating the decision and
   its basis. A decision that states a general rule is written into this
   protocol (as a G-rule or an amendment) before the next candidate is
   frozen. Such rules are not retroactive.
6. **Summary.** The round summary is written only after steps 1–5. It gives,
   for every case, the grade as graded and the governing grade, and names
   the item that decided any difference. Result files stay as their graders
   wrote them.
```

- **Notes** [IA]: every checklist item is a yes/no question with a cited line, so a second grader can check it. Item (b)'s wording ("decoder used and its charge under the candidate's cost model") is candidate-neutral; under C-4.12 FS-11.2 it is the `seq`/`sort` charge `|R|·⌈log₂(|R|+1)⌉` (audit part 1 line 60) [Emp]. Item (b)'s last sentence restates the challenge set's criterion 13 ("Abstractions honoured, not exploited", `challenges-v4.md` line 1121) as V4-C12 applied it (V4-C12 line 87); later challenge sets may number it differently, so the item names it by content.

---

## P2-5. Stage E: forcing standard

- **Where:** Stage E, after line 109 ("count as independent validation of the revised candidate."), before the blank line and `### Grading rules added after round 3 (F-028)` (line 111).
- **Source:** U-19 (C-6 line 1449: "should F1 to F3 (§0.3) be written into `research/methodology.md` or PROTOCOL, so that later candidates are held to the same thresholds? Who grades a provisional item's construction, and when?"). The text of F1–F3 is copied from frozen C-6 §0.1 lines 268–273, with candidate-specific wording made general. [Eng-prop] Answer U-19 by writing F1–F3 into PROTOCOL (this item); the second question is OPEN-4.
- **Insert:**

```
### Forcing standard for revised candidates

[Engineering decision, ‹date›. Amendment P2, answering U-19 of frozen C-6
§8.1. Text from frozen C-6 §0.1 (lines 268–273), made candidate-neutral.]
Every addition a revised candidate makes, relative to the candidate it
revises, is classified as follows, and the classification is a freeze
condition (Stage C).

- **(F1)** An addition is **forced** iff a recorded verdict in a cited result
  changes, and the change has these properties:
  - (i) it is single-cause: no other missing item must also change for the
    verdict to change;
  - (ii) it is shown at the level of the original verdict. A cost verdict on
    a built construction needs a construction at least at program level,
    graded under G-2 by a validator, not by the designer. An expressibility
    verdict ("cannot be stated") is shown by the specification text that
    states it;
  - (iii) no weaker alternative gives the same change.
- **(F2)** An addition whose change satisfies (i) and (iii) and is
  **predicted but not yet shown** is **provisional**: it stays in the draft,
  with a freeze condition that it be shown, and it is withdrawn otherwise.
  [OPEN-4: who grades the construction that shows it, and when.]
- **(F3)** Everything else is not forced, and goes to the candidate's ledger.

A text correction or a limitation row adds no mechanism and needs no
forcing. An addition forced only by an expressibility verdict that no
accommodation grade can use (for example, because the candidate keeps the
stated mechanism out of its accommodation relation) is marked as such in the
pre-registration (Stage C), with the route by which Stage D could test it,
or "no route".
```

- **Notes:**
  - The last paragraph is [Eng-prop], from F-031 §5.2 (line 175): "C-6's standard F1 (ii) lets an FS-16 addition be forced by an FS-text 'cannot be stated' verdict … Δ-P1..Δ-P6 were therefore forced without any route by which Stage D could test them." It does not change F1; it makes the gap visible before the round.
  - C-6's F1 (ii) says "An expressibility or FS-16 'cannot be stated' verdict is shown by the FS text that states it" (line 270). "FS-16" and "FS text" are C-6 names; the draft says "specification text". [IA] This changes no meaning.

---

## P2-6. G-1: the exception covers accuracy bounds only

- **Where:** G-1 (line 119), lines 127–130.
- **Source:** F-030 Q-4 (line 14): "**No.** The exception covers accuracy bounds over an idealised hash, not cost bounds". Misreading caught: V4-C10 (audit part 1 line 231).
- **Replace** (exact old text, lines 127–130):

```
  is not expressed. Exception: a probabilistic accuracy bound over an
  idealised hash may be an external, declared analysis if its deterministic
  core is stated (as G-3). [Wording of the first parenthesised item amended
  by C6-G1, below.]
```

- **with:**

```
  is not expressed. Exception: a probabilistic accuracy bound over an
  idealised hash may be an external, declared analysis if its deterministic
  core is stated (as G-3). The exception covers accuracy bounds only. It
  does not cover cost bounds, including expected-cost bounds of randomised
  structures; those are governed by G-10 (F-030 Q-4). [Wording of the first
  parenthesised item amended by C6-G1, below; last two sentences of the
  exception added by P2.]
```

---

## P2-7. G-5: applied as written; device geometry

- **Where:** G-5, lines 187–191.
- **Source:** F-030 Q-3 (line 13): "**Yes. G-5 is applied as written**: a bound stated without the parameter must hold with a constant independent of it"; R7-11 (line 294): "graders record 'presupposes constant geometry' (as L-137)". Misreadings caught: V4-C1 and V4-C5 (audit part 1 lines 79, 81–90, 177; consistency table line 324).
- **Replace** (exact old text, lines 187–191):

```
- **G-5 (one template per fixed parameter).** Accepted for correctness when
  the parameter is fixed for an instance's life and all templates come from
  one uniform construction. A bound the challenge states uniformly in the
  parameter must hold with a constant independent of it, or the case is at
  unacceptable cost for that bound.
```

- **with:**

```
- **G-5 (one template per fixed parameter).** Accepted for correctness when
  the parameter is fixed for an instance's life and all templates come from
  one uniform construction. A bound the challenge states uniformly in the
  parameter must hold with a constant independent of it, or the case is at
  unacceptable cost for that bound. [Added by P2, from F-030 Q-3 and F-031
  R7-11:] A bound is stated uniformly in a parameter when its formula does
  not name the parameter and the challenge does not declare the parameter
  constant. Device geometry (page capacity, sectors per page, block size,
  fan-out) is such a parameter. G-5 permits one template per parameter
  value; it does not permit a constant that depends on the parameter, so
  "met for fixed ‹p› (G-5)" is not a grade. If the grader believes no
  implementation meets the bound uniformly, the grade is still unacceptable
  cost for that bound, and the result records "bound presupposes constant
  ‹p›" for Stage E.
```

---

## P2-8. New G-rules G-9 to G-15

- **Where:** after G-8, i.e. after line 200 ("(no change) and the tag is distinct from every success outcome."), before the blank line and `## Stage F` (line 202).
- **Source:** per rule, below.
- **Insert:**

```
### Grading rules added after round 4 (F-030, F-031)

[Engineering decision, ‹date›. Amendment P2. G-9 and G-11 to G-14 write
into the protocol the orchestrator's round-4 decisions in
`research/findings/F-030-round4-grading-decisions.md` §1 (Q-1, Q-6, Q-7,
Q-8, Q-9); G-10 and G-15 answer F-031 §9 R7-12 and R7-10.] These rules apply
to every Stage D round from round 5 onward, and to regression re-runs
against any candidate after C-6. They do not regrade rounds 1–4: round 4 is
governed by F-030, which applied Q-1 to Q-9 to it directly. A case
re-graded under them is regression evidence, not independent validation
(Stage E).

- **G-9 (false required items: defect or ill-posed).** If a required
  guarantee, invariant or obligation of a challenge is false as written, the
  falsity is a **challenge defect** if there is a repair that meets all
  three conditions: (a) it is evident from the challenge's own text; (b) it
  agrees with every example row and with the challenge's self-check; (c) it
  keeps every guarantee the challenge promises a client, in its stated
  sense, correcting only a scope, wording or representation slip. The case
  is then graded against the repaired challenge, and the defect and the
  repair are recorded. Otherwise the case is **Challenge ill-posed**. A
  repair that needs a design change, or works only through an error outcome
  the challenge does not list, fails (c). Cases with the same shape of
  falsity are graded alike. [F-030 Q-1, adopting the test of
  `research/reviews/round4-audit-part2.md` §1.]
- **G-10 (expected-cost bounds).** An expected-cost bound over a structure's
  own randomness is expressed only if it is [OPEN-1: stated as] an
  FS-12.9-style grade against a reference whose charges are expectations
  over the reference's own coins, with the template deterministic (for
  example, random choices derived from the real hash of a key, as G-3) and
  any assumption about the hash or random source that the template's cost
  rests on declared as an external, undischarged obligation. The kind of
  bound (expected, with its randomness model) is preserved. A template that
  takes the random choices as invocation arguments, with the expectation
  stated only at meta level, does not express the bound (G-1, G-7). [F-030
  Q-4; F-031 R7-12; the route is F-028 D-1's for V3-C2.]
- **G-11 (the template's own storage I/O).** A count over S-level actions
  (G-1(b)) does not meet a bound on synchronous writes, or other device I/O,
  when the template's own commit persists more under its declared commit
  class. The construction's own storage I/O is reported separately, and the
  bound is graded against it (G-6). [F-030 Q-7.]
- **G-12 (space when the challenge states no space bound).** A time or work
  bound may be expressed as a G-1(b) theorem in place of an FS-12.9-style
  grade whose space inequality fails, only if the challenge states no space
  bound. [OPEN-2: The result then states the space the template uses.] If the
  challenge states a space bound, that bound must be met. [F-030 Q-8.]
- **G-13 (strict reading is the headline).** Where a result's reading of the
  challenge text is not supported by that text, the headline grade uses the
  strict reading (the one under which the case is harder to accommodate),
  and the lenient grade is recorded as a sensitivity. A reading is supported
  if a sentence of the challenge states it, or if every reading the text
  allows implies it. Example: a clause that a condition "is cleared once the
  restore …" does not support reading detection as required "only at the
  moment of loss" (F-030 Q-9). [The rule used by the round-4 audit
  (`round4-audit-part1.md` §1 rule 1) and by F-030 Q-6 and Q-9.]
- **G-14 (ownership in composition items).** If a composition challenge
  states that its owners must be separately registered (Stage A item 5(c)),
  the construction installs them as separately registered owners, each used
  only through its interface; a construction that cannot is graded on that
  failure. If the challenge's only formal ownership requirements concern
  write authority, one construction that meets them is accepted [OPEN-8:
  and this is also the reading where the challenge states neither].
  [F-030 Q-6.]
- **G-15 (indexes and memory-resident state under C6-G1).** [OPEN-5: text
  below is option A, recommended.] For C6-G1 (b) and for any rule of the
  frozen candidate that requires index state to be declared memory-resident
  (for C-6: L-136): (i) state counts as declared memory-resident only if the
  challenge text says so, or Stage A item 5(b)'s declaration covers it;
  "not placed on the device" is not a declaration; (ii) an index whose
  entries all point into one device-head tuple's unit, and which the
  evaluation consults only after it has charged that tuple, counts as part
  of reading that unit and needs no declaration. An index that spans more
  than one unit, or is consulted before the unit is charged, is not covered
  by (ii). [F-031 R7-10; frozen C-6 U-35.]
```

- **Notes:**
  - G-10's references "FS-12.9-style" and "expectations over the reference's own coins" follow the vocabulary of G-1(a) and of F-028's V3-C2 row ("FS-12.5's reference charges are 'expected over R's coins'", F-028 line 104) [Emp]. A later candidate with other names uses its equivalent.
  - G-11 adopts F-030's decision ("No"), not the audit's recommendation ("Yes", audit part 2 line 319ff). F-030 governs [Eng].
  - G-12's first sentence is F-030 Q-8 verbatim in substance. The bracketed sentence is F-031 §7.2 item 3(f) ("with its space price stated (Q-8)") and the audit's (part 2 Q-8); F-030 did not adopt it explicitly [Emp]. Hence OPEN-2.
  - G-13: F-030 calls it the "strict-headline rule" (lines 16, 19) but PROTOCOL does not contain it [Emp: grep of PROTOCOL for "strict" finds only the `--strict` flag of `check_table.py`, line 60]. The definition of "supported" is [Eng-prop].
  - G-15 (ii) is the clarification F-030 Q-5 recorded "for the next candidate" (line 15), in the words of audit part 1 Q-5 (line 367ff) and R7-10. It **cannot** relax a frozen candidate's own limitation row: if the next candidate copies C-6 L-136 unchanged ("otherwise the grade does not stand", C-6 line 1405), L-136 still governs that candidate's grades. See OPEN-5.

---

## Open for the orchestrator

Each item is something F-030 or F-031 leaves open. The draft does not decide it; it gives options and a recommendation [Eng-prop].

- **OPEN-1. G-10: is the hash-derived route the *required* presentation, or one accepted presentation?** (R7-12 asks exactly this, line 295.)
  - (A) required: the only way to express an expected-cost bound;
  - (B) accepted, with any other presentation that meets G-1(a) or (b) also accepted;
  - (C) widen G-1's exception (rejected by Q-4; listed only for completeness).
  - **Recommendation: (A)**, keeping the words "stated as". [IA] Under Q-4 and D-1, meta-level expectations are already excluded, and I know of no third presentation that meets G-1; (B) would invite graders to find one case by case. Revisit if a candidate adds a randomness source (a ledger item, R7-12).
- **OPEN-2. G-12: must the result state the space price?** F-031 §7.2 item 3(f) and the audit say yes; F-030 Q-8 is silent.
  - **Recommendation: yes** (keep the bracketed sentence). It costs nothing and makes the trade visible; it changes no grade.
- **OPEN-3. P2-2: does a failed evaluator benchmark, or a missing A0–A6 checker, block the freeze?**
  - (A) hard block (R7-14 as written: "freeze preconditions");
  - (B) freeze allowed, but the round's evidence is declared capped at "informal" in advance, with a recorded waiver.
  - **Recommendation: (A) for the A0–A6 checker; (A) for the benchmark, with the cap figures (20 facts, 3 GB) fixed now and changed only by a later amendment.** [Emp] 0 of 124 graded items are machine-checked at template level (F-031 line 273). Without both, a further round adds informal evidence only.
- **OPEN-4. U-19, second question: who grades a provisional (F2) item's construction, and when?**
  - (A) before the freeze, by an agent that drafted no part of the candidate, using P2-4's checklist, recorded as regression evidence;
  - (B) in the next Stage D, by that round's graders.
  - **Recommendation: (A).** F2 already makes showing it a freeze condition, and F1 (ii) already says "by a validator, not by the designer" (C-6 line 270); (B) contradicts the freeze condition.
- **OPEN-5. G-15 and Stage A item 5(b): settle U-35 now, and how?**
  - (A) as drafted: explicit declaration required (i); within-unit indexes covered (ii);
  - (B) (i) only, drop (ii): every index needs a declaration;
  - (C) neither: leave L-136 and C6-G1 (b) as written and keep U-35 open.
  - **Recommendation: (A), with Stage A item 5(b)** so challenges say what is memory-resident. [IA] Audit part 1 (line 122) judges that a within-page index "avoids no device I/O, because the whole page is the unit that is read"; (ii)'s conditions (one unit, consulted after its charge) keep the risk R7-10 names ("hand device reads to free indexes") bounded. Note: if C-7 keeps L-136 unchanged, (ii) has no effect on C-7; the candidate's authors would need to align L-136 with G-15.
- **OPEN-6. P2-4 step 4: must the auditor also have drafted no part of the candidate?** F-031 asks only that the auditor "built none of the cases".
  - **Recommendation: yes.** It follows the C6-G1 precedent (the reviewer wrote before reading any C-6 text; PROTOCOL lines 134–137) and removes the designer's stake in the grades.
- **OPEN-7. Pre-registration of the independent round: Stage C (freeze condition, as drafted) or first step of Stage D (before disclosure)?**
  - **Recommendation: Stage C.** Disclosure follows freeze closely, and a freeze condition cannot be skipped; the substance is the same either way.
- **OPEN-8. G-14: when a composition challenge states neither reading** (possible only if Stage A item 5(c) is missed), which reading applies? F-030 decided Q-6 "for round 4" only.
  - (A) write authority (Q-6's round-4 reading), with the separately-registered reading as a sensitivity;
  - (B) separately registered as the headline, by G-13.
  - **Recommendation: (A)**, plus a challenge defect recorded against the item for missing 5(c). [IA] Q-6's basis was that the textual reading is "supported", so G-13 does not force (B).

## What this draft does not do

- It does not edit `validation/PROTOCOL.md`, any frozen file, or any result. It regrades nothing; F-030 governs round 4.
- It does not decide the OPEN items.
- It ran no Lean and did not read the sealed repository.
- It does not address F-031's foundation, text or construction items (R7-1..R7-9, R7-13, R7-15, R7-16); they belong to a candidate, not to the protocol.
