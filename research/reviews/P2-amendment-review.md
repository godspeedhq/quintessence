# Review of amendment P2 to `validation/PROTOCOL.md`

- **Status:** independent review, written before the orchestrator adopts P2. It changes no file except this one. The reviewer drafted no part of P2, of its decisions file or of any candidate.
- **Object:** `validation/amendments/P2-draft.md` (485 lines) and `validation/amendments/P2-decisions.md` (14 lines), against `validation/PROTOCOL.md` at `c104d33` (217 lines; the working copy is identical to `c104d33`, checked with `git show c104d33:validation/PROTOCOL.md | diff`).
- **Read for this review:** PROTOCOL (whole); F-030 (whole); F-031 §§5–10 (lines 140–309); `research/reviews/round4-audit-part1.md` §§1, 2 (C1, C2, C5, C10), 5, 7; `round4-audit-part2.md` §§1, 7; F-028 D-1 and its effect table (lines 79–106); frozen `foundations/frozen/C-6-v1/C-6.md` R-3 (lines 200–204), §0.1 (lines 263–273), L-136/L-137 (lines 1405–1406), U-19 (line 1449), U-34/U-35 (lines 1472, 1476); `validation/commitments.md`; `validation/disclosed/withheld/challenges-v4.md` lines 1121, 1127; `research/reviews/G1-amendment-review.md` (format). The sealed repository was not read. No Lean was run.
- **Severity:** **blocking** (must be fixed before adoption) · **should-fix** (adopt only with a recorded reason if not fixed) · **nit**.

## 0. Verdict

**ACCEPT WITH FIXES.** The draft is faithful and exact. Every old-text block matches PROTOCOL byte for byte, and every line number I checked is correct (§2). F-030's decisions, Q-7 = "No" included, are implemented in substance. F-031 §7.2 items 1–8 and R7-10, R7-11, R7-12 and R7-14 are all covered. Non-retroactivity is stated three times. Two problems block adoption:

1. **Three of the orchestrator's decisions are not yet in the rule text** (OPEN-3, OPEN-4, OPEN-8). The OPEN-3 decision, a hard block with one amendment exit, has no marker in the P2-2 text at all. If the draft were pasted with the markers simply deleted, the freeze conditions would have no stated force, and the exit would have no conditions (fix 1).
2. **G-15 leaves a free-index loophole open for any candidate that drops L-136.** C6-G1 (b) and (c) speak of *heads*, and L-136 itself says "PROTOCOL (b) speaks of heads and does not reach" index state (C-6 line 1405). G-15 only defines what "declared" means for C6-G1 (b) and for a candidate rule *if one exists*. Checklist item (c) asks for every index to be declared, but G-15 does not require it. A C-7 without an L-136 row could therefore use free, perfect indexes over device heads in a "met" bound. R7-10 names exactly this risk ("hand device reads to free indexes"), and U-35's own question asks whether (b) should cover indexes (fix 2).

The remaining findings are should-fix or nit (§§1–6, fixes 3–10).

## 1. Fidelity

| Source | Draft item | Finding |
|---|---|---|
| F-030 Q-1 | G-9, P2-3, checklist (h) | Faithful. G-9 is audit part 2 §1's sharpened test almost verbatim (part 2 lines 78–83). "Cases with the same shape of falsity are graded alike" is not in Q-1's decision wording; it comes from the C8 row ("Graded like C7", F-030 line 30). Unlabelled, but harmless. **Nit** (fix 10) |
| Q-2 | checklist (e) "conditional on ‹reading›" | Faithful |
| Q-3 | P2-7 (G-5), Stage A 5(a), checklist (a) | Faithful: "applied as written"; geometry is a parameter; "met for fixed ‹p› (G-5)" is not a grade |
| Q-4 | P2-6 (G-1), G-10 | Faithful. The G-10 route matches F-028 line 104 (the charges are "expected over R's coins", and the host-side assumption on `H` is marked external) |
| Q-5 | G-15, scope paragraphs | Faithful: non-retroactive; the clarification is for the next candidate. The G-15 note correctly says that a copied L-136 still governs |
| Q-6 | G-14, Stage A 5(c) | Faithful for the case where the challenge states write authority. The OPEN-8 case is incomplete in the rule text (fix 1c) |
| **Q-7 = "No"** | G-11 | **Implemented as "No"**, and the draft notes that it overrides the audit's "Yes" (part 2 line 320). Two departures. (i) "the bound is graded against it (G-6)" is not F-030's wording. It also conflicts with C6-G1, which says the construction's own storage I/O stays *unexpressed* at template level (PROTOCOL lines 148–151). A grader could read it as permission to grade the bound "met" from backend prose. (ii) Q-7 cites criterion 13, and G-11 drops it. **Should-fix** (fix 3) |
| Q-8 | G-12 | Faithful. The space-price sentence is F-031 §7.2 item 3(f) and audit part 2 line 323; it was adopted as OPEN-2 |
| Q-9 | G-13 example | Faithful |
| F-030 line 5 correction | P2-4 evidence | Correctly used (11 of 20 grades moved, 9 toward severity) |
| F-031 §7.2 items 1, 2, 4 | P2-4 steps 4, 1, 3 | Faithful. Step 4 adds "and graded"; that follows from item 2 and is harmless |
| F-031 §7.2 item 3 (a)–(j) | P2-4 checklist | All ten present. Additions: (c) "every non-device head"; (d) G-10; (h) the self-check question. All follow from other items. No checklist item covers G-11 (fix 6) |
| F-031 §7.2 item 5 (a)–(c) | Stage A 6(a), 6(b), 5(c) | Present. 5(b) (the memory-resident declaration) is labelled as an addition and was adopted as OPEN-5. 6(a) asks for something a bounded model cannot do for some items (§4) |
| F-031 §7.2 item 6 / R7-14 | P2-2 benchmark and A0–A6 | Faithful. The draft correctly records the change of status from C-6 R-3 ("Stage D precondition, not a freeze item", C-6 line 203) |
| F-031 §7.2 items 7, 8 | P2-8; P2-5; P2-2 pre-registration | Faithful. U-19's first question is answered by P2-5, its second by OPEN-4 (text missing, fix 1b) |
| R7-10 | G-15 | Partly. U-35's question (does (b) cover evaluator indexes?) is answered only through the checklist, not by a rule (blocking; fix 2) |
| R7-11, R7-12 | G-5, G-10 | Faithful |
| Omissions | — | None of substance. F-031 §§6.2, 9 items marked *protocol* or *process* (G-a, G-e, G-f, G-g, G-h challenge side, R7-10..R7-12, R7-14) are all covered. The draft correctly excludes foundation and text items (R7-1..R7-9, R7-13, R7-15, R7-16). P2-5's sentence "A text correction or a limitation row adds no mechanism and needs no forcing" comes from F-031 §9's status vocabulary (line 279), which the notes do not cite. **Nit** |

## 2. Exactness

- **Old texts:** P2-0 (line 3), P2-6 (lines 127–130) and P2-7 (lines 187–191) each occur verbatim in PROTOCOL, with matching line breaks and indentation. Checked by script, LF line endings in both files.
- **PROTOCOL anchors, all correct:** 3, 9, 27, 29, 47, 60, 63, 65, 90, 99, 101, 109, 111, 113, 119, 127–130, 132, 134–137, 187–191, 200, 202.
- **Source anchors, all correct:** F-030 lines 5, 11–19, 53, 56, 61. F-031 lines 149, 175, 204, 220–227, 226, 231, 233–257, 273, 293–297. C-6 lines 203, 263–273, 268–273, 270, 1405, 1449. Audit part 1 lines 60, 79, 112–122, 142, 158, 177, 231, 323–325, 367. Audit part 2 lines 306, 319. F-028 line 104. `challenges-v4.md` lines 1121, 1127.
- **One stale reference:** P2-0 names `validation/amendments/P2.md`, which does not exist. Adoption has to create it, or the line must name the draft (fix 9).

## 3. Consistency

- **With G-1..G-8 and C6-G1:** consistent, with two exceptions. G-11's "graded against it" (§1; fix 3), and G-15 against C6-G1 (b) (fix 2).
- **G-13 against G-14 (OPEN-8).** When a composition challenge states neither reading, no sentence supports the write-authority reading, so G-13's definition of "supported" makes the strict reading the headline. The OPEN-8 decision makes write authority the headline. The rule text must say that this is an exception to G-13, or the two rules contradict each other (fix 1c).
- **Checklist (c) against G-15.** (c) requires every index over device heads to be declared or covered. G-15 imposes that only where a candidate rule does. Fix 2 aligns them.
- **Decisions file against OPEN markers.** All eight markers are answered. In-text markers exist for OPEN-1, 2, 4, 5, 6 and 8. **OPEN-3 and OPEN-7 have no in-text marker.** OPEN-7 needs none, because the text is already in Stage C. OPEN-3 needs text (fix 1a). The decisions file says the drafter's recommendation is "adopted in every case". The OPEN-3 recommendation included "cap figures (20 facts, 3 GB) fixed now and changed only by a later amendment", and fix 1a writes that in. OPEN-4's decision omits option (A)'s "recorded as regression evidence". I read "adopted in every case" as including it, and fix 1b says so.
- **P2-2 pre-registration** says "committed before the sealed sets are disclosed" inside a list of freeze conditions. Under OPEN-7 it must exist at the freeze, which is earlier (fix 8).

## 4. Testability

- **Checklist entries.** Several items hold more than one question: (d) has three, (e) three, (f) two, (h) two. "Every entry is yes, no or not applicable" leaves open whether an entry is an item or a question. That is how a grader answers "yes" for (d) while skipping G-10, the C10 pattern. One entry per question is needed (fix 5).
- **"Not graded".** A case with an incomplete checklist "is not graded", and nothing says what happens next. An ungraded case is a way out of a bad grade (fix 5).
- **Round-4 misreadings, rule by rule:**
  - G-5 read as permitting: closed by P2-7 ("met for fixed ‹p› (G-5)" is not a grade).
  - Decoder charge left out: closed by (b).
  - L-136 read past: closed for C-6-like candidates by G-15 (i) and (c), and generally once fix 2 is applied.
  - G-1 exception widened: closed by P2-6.
  - False guarantees graded informal: closed by G-9.
  - G-11 has no checklist question. Q-7 was moot in round 4, so this is not yet a misreading, but I5's pattern would recur unchecked (fix 6).
- **Stage A 6(a)** requires a bounded model to check "every required guarantee, invariant and numbered obligation". Cost bounds, and progress over infinite schedules, cannot be checked that way (G-1 itself calls the latter unexpressible). Read literally, no sealing agent can meet 6(a) for a challenge that states a liveness or asymptotic property (fix 4). 6(a) also tells agents who "do not read the repository" (Stage A item 2) to obey "the repository's memory rule". The rule is already stated inline, so the reference should go (fix 4).
- **G-13:** "harder to accommodate" may not order two readings. That is rare, so I list it as a nit with no fix.

## 5. Non-retroactivity

Stated in P2-0, in P2-4's opening, and in P2-8's scope paragraph, which also says round 4 is governed by F-030 and that a re-graded case is regression evidence. This meets F-030 Q-5. Nothing in P2 regrades rounds 1–4.

One gap: P2-0 says P2 "applies from round 5 onward". P2-1 governs *sealing*, and P2-2 and P2-5 govern *freezing*. Both happen before round 5's Stage D. `validation/commitments.md` shows no v5 set sealed yet, so P2-1 can still apply to round 5. The scope should name those stages explicitly, so that a set sealed before adoption is not later found non-compliant (fix 9). **Nit.**

## 6. Risks

- **Stage A:** satisfiable once fix 4 is applied. Without it, 6(a) is unsatisfiable for challenges with liveness or cost obligations.
- **Stage C:** the benchmark is intentionally hard. The C-6 evaluator failed an eight-row query at 3 GB (F-031 line 228). A hard block with no exit could stall the programme, and the OPEN-3 exit addresses that. **Loophole in the exit as decided:** the cap "evidence at informal" costs nothing, because round evidence is already informal (0 of 124 machine-checked at template level, F-031 line 273). The exit therefore needs (i) infeasibility shown by a recorded attempt, not asserted; (ii) review of the amendment by an agent with no stake in the candidate; (iii) the shortfall repeated wherever results are reported, as PROTOCOL line 38 requires for the isolation limits. Fix 1a includes all three. The choice of "one round-4 storage template" for the benchmark is left to the freezer, who could pick the easiest. The draft's "fixed before the run and recorded" limits this. **Nit**, no fix.
- **Stage D:** no new loophole except the G-15 free index (fix 2) and G-11's "graded against it" (fix 3).
- **G-10:** allows an undischarged external assumption on the hash for a *cost* bound. This is F-028 D-1's V3-C2 route ("criterion 5 allows if it is marked"). It does not reopen Q-4, because G-1's exception is not used. Acceptable.

## 7. Required fixes (exact replacement text)

**1. [blocking] Write the orchestrator's decisions into the rule text.**

(a) OPEN-3. In P2-2's insert, after the A0–A6 bullet ("recorded."), add:

```
- the evaluator benchmark and the A0–A6 checker are **hard
  preconditions**: the freeze does not proceed without both. The figures
  above (20 facts, 3 GB) are changed only by a later amendment. If either
  precondition is shown infeasible by a recorded attempt (templates,
  states, evaluator and peak memory), the freeze may proceed only under a
  new amendment, reviewed by an agent who drafted no part of the
  candidate, that names the shortfall and states that no case of the
  following round may be graded "Accommodated (machine-checked)". The
  shortfall is repeated wherever that round's results are reported. There
  is no other waiver.
```

Replace P2-2's note "whether a failed benchmark blocks … is OPEN-3. Whether … is OPEN-7." with "OPEN-3 and OPEN-7 are decided in `P2-decisions.md` (hard block with one amendment exit; Stage C)."

(b) OPEN-4. In P2-5's insert, replace `[OPEN-4: who grades the construction that shows it, and when.]` with:

```
  The construction that shows it is graded before the freeze, by an agent
  who drafted no part of the candidate, using the grading checklist of
  Stage D; the grade is recorded as regression evidence.
```

(c) OPEN-8. In G-14, replace

```
  write authority, one construction that meets them is accepted [OPEN-8:
  and this is also the reading where the challenge states neither].
```

with

```
  write authority, one construction that meets them is accepted. Where the
  challenge states neither reading, write authority is the headline
  reading; this is an exception to G-13. The separately-registered reading
  is then recorded as a sensitivity, and the omission is recorded as a
  challenge defect (Stage A item 5(c)).
```

(d) Remove the remaining markers. `[OPEN-1: stated as]` → `stated as`. `[OPEN-2: The result then states the space the template uses.]` → `The result then states the space the template uses.` Delete `[OPEN-5: text below is option A, recommended.] `. In P2-4 step 4, replace

```
4. **Independent audit (mandatory).** Before any round summary, an auditor
   who built and graded none of the round's cases audits every grade against
   PROTOCOL and the checklist [OPEN-6: and who drafted no part of the frozen
   candidate]. The auditor proposes
```

with

```
4. **Independent audit (mandatory).** Before any round summary, an auditor
   who built and graded none of the round's cases, and who drafted no part
   of the frozen candidate, audits every grade against PROTOCOL and the
   checklist. The auditor proposes
```

**2. [blocking] G-15: indexes count as state read.** Replace

```
  below is option A, recommended.] For C6-G1 (b) and for any rule of the
  frozen candidate that requires index state to be declared memory-resident
  (for C-6: L-136): (i) state counts
```

(after fix 1d, the opening reads `- **G-15 (indexes and memory-resident state under C6-G1).** For C6-G1 (b) and …`) with

```
  Under C6-G1 (b) and (c), index state over device heads that the bounded
  operation consults (for example an evaluator's index on a device head's
  columns) is state the operation reads, whether or not the candidate has
  a rule such as C-6 L-136; it must be covered by (i) or (ii). For C6-G1
  (b), and for any rule of the frozen candidate that requires index state
  to be declared memory-resident (for C-6: L-136): (i) state counts
```

Add to the G-15 notes: "[Eng-prop, reviewer] The first sentence answers U-35's question (C-6 line 1476) as a rule, so that the condition does not depend on a candidate copying L-136."

**3. [should-fix] G-11: F-030's wording, not "graded against it".** Replace

```
  class. The construction's own storage I/O is reported separately, and the
  bound is graded against it (G-6). [F-030 Q-7.]
```

with

```
  class. The construction's own storage I/O is reported separately and
  cannot be hidden behind an S-level count (G-6; the acceptance criterion
  "abstractions honoured, not exploited"). The bound is then a bound on
  that I/O, governed by G-1, C6-G1 and G-6. [F-030 Q-7.]
```

**4. [should-fix] Stage A 6(a): what a bounded model can check.** Replace

```
     item's own operations (any language that runs without the repository,
     for example a small Lean or Python file) and checks every required
     guarantee, invariant and numbered obligation on all runs within stated
     bounds (number of operations, key and value domains, parameter values),
     not only on the example.
```

with

```
     item's own operations (any language that runs without the repository,
     for example a small Lean or Python file) and checks every required
     guarantee, invariant and numbered obligation that is a property of
     finite runs, on all runs within stated bounds (number of operations,
     key and value domains, parameter values), not only on the example. A
     required item that no bounded model can check (a cost bound, or a
     property of infinite schedules) is listed with the reason; cost bounds
     are covered by (b).
```

Replace `Lean runs obey the repository's memory rule (one Lean job
     at a time).` with `Lean runs are one job at a time.`

**5. [should-fix] Checklist entries and incomplete checklists.** In P2-4 step 2, replace

```
   case, with one row per stated bound for items (a)–(f). Every entry is
   "yes", "no" or "not applicable", with a line reference into the challenge
   or the result. A case whose checklist is missing or has an unanswered
   entry is not graded.
```

with

```
   case, with one row per stated bound for items (a) and (c)–(f) and one
   row per sequence-valued output for item (b). Each question in an item is
   a separate entry, answered "yes", "no" or "not applicable", with a line
   reference into the challenge or the result; (a)'s parameter list and
   (j)'s reason are recorded with the entries. A case whose checklist is
   missing or has an unanswered entry is returned to its grader, and the
   round summary (step 6) is not written until every case has a complete
   checklist.
```

**6. [should-fix] Checklist question for G-11.** In item (d), after "Is every expected-cost bound presented as G-10 requires?" add:

```
     Is any bound on device writes or other device I/O met only by an
     S-level count while the template's own commit persists more (G-11)?
```

**7. [should-fix] Label.** Add to the P2-4 notes: "[Eng-prop] Checklist item (d)'s G-11 question and the step 2 rule 'returned to its grader' are reviewer additions (P2 review fixes 5, 6), not F-031 items."

**8. [nit] Pre-registration timing.** In P2-2, replace `committed before the
  sealed sets are disclosed:` with `committed no later than the freeze
  commit (and so before the sealed sets are disclosed):`.

**9. [nit] P2-0 scope and path.** Replace

```
(‹date›, `validation/amendments/P2.md`). P2 applies from round 5 onward and
does not regrade rounds 1–4.
```

with

```
(‹date›, `validation/amendments/P2.md`, created at adoption). P2's Stage A
items apply to challenge sets sealed after its adoption, its Stage C items
to freezes after its adoption, and its Stage D rules from round 5 onward.
It does not regrade rounds 1–4.
```

**10. [nit] Unlabelled sentences.** Add to the P2-8 notes: "G-9's last sentence ('Cases with the same shape of falsity are graded alike') generalises F-030's C8 row ('Graded like C7', line 30) [Eng-prop]." Add to the P2-5 notes: "The sentence 'A text correction or a limitation row adds no mechanism and needs no forcing' is F-031 §9's status vocabulary (line 279)."

## 8. What this review does not claim

- It checked the draft against its cited sources. It did not re-audit any round-4 grade.
- It did not read the v4 challenge texts beyond the two cited lines, or any sealed file.
- It did not check that the benchmark figures (20 facts, 3 GB) can be met by any evaluator.
