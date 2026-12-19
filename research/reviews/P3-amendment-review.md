# Review of amendment P3 (draft): checker shortfall and benchmark ruling

Reviewer: required by PROTOCOL Stage C's last freeze bullet. I drafted no part of C-7, C-7.1 or P3.

Object: `validation/amendments/P3-draft.md`, tracked at HEAD `aebca2b`.

Checked against:
- `formal/lean/Quintessence/Checker/CHECKER.md` (§0, §3, §4, §6);
- `formal/lean/Quintessence/Bench/BENCH.md` (§0, §1, §3);
- `research/agent-log.md` rows 179 and 183;
- PROTOCOL Stage C (as amended by P2).

`quintessence-sealed` was not touched. Nothing was committed or pushed.

## 1. Verdict

**Adopt after fixes. P3 is not adoptable as drafted.** The parts are graded as follows:
- **P3-1 is right.**
- **P3-3 has the ban, but it omits half of the required consequence.** It does not require the shortfall itself to be repeated with round-5 results.
- **P3-2 understates the shortfall** in several places.
- **P3-2 rests the trigger partly on scheduling.** PROTOCOL forbids that ("There is no other waiver").
- **P3-4's conclusion holds, but its wording stretches the Stage C text.** It is also silent on two benchmark clauses.
- **The "bounded-checked (P3)" label has loopholes.**

The fixes below are all text changes. None needs new Lean work.

## 2. Findings

### P3-R1 (blocking). P3-3 omits the required repetition of the shortfall

PROTOCOL: "…states that no case of the following round may be graded 'Accommodated (machine-checked)'. **The shortfall is repeated wherever that round's results are reported.**"

P3-3 repeats only the ban sentence, and P3-5 has `commitments.md` repeat only P3-3. Neither requires the shortfall itself to be repeated.

**Fix.** Replace P3-3's second sentence with: "This sentence, and the shortfall named in P3-2 (items 1–9, in full or as a one-line summary with a reference to P3-2), must be repeated wherever round-5 results are reported." In P3-5, change "repeats P3-3" to "repeats P3-3 and the P3-2 shortfall".

### P3-R2 (blocking). The shortfall is incomplete

CHECKER.md §3–§4 records limits that P3-2's list leaves out or blurs.

**Fix.** Make the "shortfall, named" list read as follows. Items 1, 2 and 4 are unchanged.
- **3.** A2, A3 and A5 are checked only for invocations of the template's own programs, by the one principal `K.p`, with witness `W_K` and the one allocator choice `K.zf`. The following are not covered:
  - other principals;
  - non-template programs;
  - meta-commits after installation;
  - A3(b)'s "every witness w";
  - A3's "every admissible mint choice".

  The lemma that would reduce "all commits" to "template invocations" under τ = frozen is not proved.
- **5.** A6:
  - it is wired to a toy unit-cost reference only, with no challenge `RefModel`;
  - kernel-checked only on two one-step runs (`a6_I6_demo`). The two-step run passed only in `#eval`; the kernel was killed at 8015 MB;
  - χ = nc and μ = am are not wired.
- **6.** V4-C11 is covered only as a fragment:
  - no data, `write`, `fsync`, file descriptors or crash rules (a), (c);
  - the crash query is in per-name form.
- **7 (new).** Arguments are restricted to enumerated domains (V4-I6: `B.put` values {1, 2}, `override` 7, `expect ∈ {bv−1, bv, bv+1}`; V4-C11: names < N).
- **8 (new).** A5 is vacuous on both templates, which have no entities: keys, names and inodes are encoded as integers and strings. A3(a) is checked in a strengthened form ("returns ok"), so the checker can reject a template that satisfies A3.
- **9 (new).** Faithfulness of the encodings:
  - the Core6 programs, heads, α and decoders were written by the checker's author from V4-I6 §2 and V4-C11 §2, not by the round's builders;
  - V4-I6's S-state drops the orphan index;
  - the check is about these encodings, not about the presented templates.

In the "what is machine-checked" list, add that A1(ii) is checked only at checked states.

Change "[Emp]" to the repository's label "[Exp]".

### P3-R3 (blocking). The trigger must rest on infeasibility, not on scheduling

PROTOCOL allows the amendment only if the precondition "is shown infeasible by a recorded attempt". The draft's third "why" bullet says that closing items 1–6 "is not scheduled … not a proof of impossibility for each item". Read as the ground for the trigger, that is a waiver, and PROTOCOL says "There is no other waiver."

The trigger can be grounded properly. Under P3-1's strict reading, the precondition is a checker of clauses that quantify over every allocator and every reachable state of infinite-state systems. A decision procedure for that does not exist in general [IA; BENCH §3 "Decidability"; agent-log row 179; Th-NV]. The recorded attempt (CHECKER.md, row 183) shows how far the feasible substitute, a bounded checker, gets within the kernel's memory.

**Fix.** Rewrite "Why the attempt stops here" as follows:
- (a) "The precondition as read in P3-1 is infeasible: no decision procedure for A0–A6 exists in general [IA, BENCH §3; Th-NV]. This is the ground for invoking the Stage C amendment route."
- (b) "The recorded attempt shows what the feasible substitute reaches: a bounded checker, limited by kernel memory (I6Check 7581 MB, above the 3000 MB benchmark figure, which does not apply to the checker)."
- (c) "Some items (for example 2 and 5) are closable in principle. Closing them would narrow the shortfall but not remove it, and not closing them for C-7.1 is [Eng]."

### P3-R4 (should-fix). The "bounded-checked (P3)" label has loopholes

1. **Synonyms and composite wording.** Nothing bars "Accommodated (kernel-checked)", "machine-checked except …" or "MC (bounded)" as an outcome or headline. **Fix:** "No round-5 outcome, headline, summary count or abstract may describe a case as machine-checked, kernel-checked or MC at case level, under any wording. [MC] labels stay allowed on individual lemmas."
2. **Disclosure is too thin.** Depth, argument domain and "clauses covered" let a report omit what matters. **Fix:** the label must state:
   - depth;
   - argument domains;
   - principals;
   - allocator(s);
   - the A6 reference (toy or challenge) and the μ/χ covered;
   - clauses covered **and not covered**;
   - who wrote the Core6 encoding (builder, grader or third party).
3. **Selective reporting.** **Fix:** "Every bounded run made for a round-5 case is reported. A checker rejection, or a reached state where the clauses fail, is a counterexample and is reported as evidence against the grade, never omitted."
4. **"Or a Bench-style kernel evaluation."** This extends the label to evaluations that check no A-clause. **Fix:** the label applies only to runs that check at least one named A-clause. A plain query evaluation is reported as "kernel-evaluated", without the P3 label.
5. **Isolation.** **Fix:** a bounded check run by the case's builder is the builder's evidence. It does not count toward any grader-independence requirement of Stage D.

### P3-R5 (should-fix). P3-4's wording stretches Stage C; two clauses are not addressed

**The conclusion holds.** Stage C allows evaluation "by the candidate's evaluator or by a compiled evaluator that is cross-checked … on tiny states".

The kernel evaluated `evalQE6`. That is not literally the candidate's evaluator. It is a second evaluator, proved equal to the candidate's (`evalQ6`) on all inputs, with no hypothesis (`evalQE6_eq_evalQ6`, BENCH §0). That is stronger than the cross-check route. So the theorems obtained are about `evalQ6`, with B1 at 1216/1218 MB and B2 at 445/441 MB, both under 3 GB. E₇ = E₆, so `evalQ6` is the candidate's evaluator.

The 3 GB cap attaches, grammatically, to the ≥ 20-fact evaluations. The 3026 MB tiny-state direct run is therefore not a condition of the benchmark. BENCH §1, however, lists it in the benchmark table's "Cross-check" column, so P3 is reclassifying it. P3 should say so openly, not call it something it "was".

**Fix (wording).** Replace bullets 1–3 with:

> "The benchmark theorems are kernel-checked statements about `evalQ6`, the evaluator of C-6 and hence of C-7.1 (E₇ = E₆). The kernel reduced `evalQE6`, which is proved equal to `evalQ6` on every input, with no hypothesis (`evalQE6_eq_evalQ6`). A proved equality is stronger than the tiny-state cross-check that Stage C requires of a compiled evaluator, so the condition is met. The 3 GB cap applies to the ≥ 20-fact evaluations."

Replace bullet 4 with:

> "BENCH §1 lists the direct reference run `I6RefTiny` (3026 MB, empty state) as cross-check (a). P3 rules it supplementary and outside the cap. It is reported, not hidden."

**Fix (clauses not addressed).** Stage C also requires:
- (ii) "the **main query** of one round-4 storage template";
- "templates and states **fixed before the run** and recorded".

B2 is the namespace part of V4-C11's `crash(choice)`, re-encoded (BENCH §2: `J` as a head instead of an argument relation, `PO.new` as an Ident column). Nothing in BENCH or in commit `60f9753` shows that the states were fixed before the run.

P3-4 must rule on both:
- that `durQ` is accepted as the main query, with BENCH §2's reasons, and that the encoding deviations are accepted;
- either cite evidence of prior fixing, or record [Eng] that it is not evidenced. The second still lets the ruling stand only as an explicit orchestrator decision.

### P3-R6 (nit). Wrong candidate name

The status line says "reviewed by an agent who drafted no part of C-7" and "applies to the freeze of C-7". The candidate is **C-7.1**, and PROTOCOL says "drafted no part of the candidate". **Fix:** "C-7.1 (and its draft 1, C-7)" in both places.

## 3. Answers to the questions put

- **Shortfall named completely and accurately?** No. Item 3 is too narrow (witnesses, mint choices, meta-commits). Item 5 omits μ = am and the kernel limit on A6. Item 6 omits crash rules (a), (c). Enumerated argument domains, vacuous A5, strengthened A3(a) and encoding provenance are missing (P3-R2). The memory figures match row 183 (7581 MB, 4317 MB) and row 179 (1218 MB, 441 MB).
- **Does P3-3 state the required consequence?** The ban: yes, verbatim in substance. The repetition of the shortfall: no (P3-R1).
- **Is the strict reading (P3-1) right?** Yes. It matches CHECKER.md §6, R17-C7 B2 and the Stage C wording "an A0–A6 checker". The lenient reading would be met by any bounded check. A consequence P3 should state: under the strict reading, the precondition cannot be met by any candidate (no decision procedure exists), so every freeze needs a shortfall amendment until PROTOCOL is amended to set an attainable checker standard. Recommended addition to P3-1 (not blocking).
- **Is the benchmark ruling consistent?** In substance, yes. In wording, it stretches: `evalQE6` is not "the candidate's evaluator", and the 3026 MB run is reclassified. It is silent on "main query" and "fixed before the run" (P3-R5).
- **Loopholes in the label?** Yes: synonyms, thin disclosure, selective reporting, scope creep to plain evaluations, and isolation (P3-R4).
