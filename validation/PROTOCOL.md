# Withheld-structure validation protocol

**Status:** Definition (protocol v1, 2026-12-10). Amended by the F-028
grading rules (2026-12-18), by C6-G1 (2026-12-19) and by amendment P2
(2026-12-19, `validation/amendments/P2.md`, created at adoption). P2's Stage A
items apply to challenge sets sealed after its adoption, its Stage C items
to freezes after its adoption, and its Stage D rules from round 5 onward.
It does not regrade rounds 1–4.
Amended by P3 (2026-12-19, `validation/amendments/P3.md`): the A0–A6 checker
precondition is read strictly and falls short; under the Stage C amendment route
the C-7.1 freeze proceeds, and no round-5 case may be graded "Accommodated
(machine-checked)" (P3-3, with the P3-2 shortfall repeated wherever round-5
results are reported).

The aim is **out-of-sample** evidence. A candidate foundation should be tested
against structures that took no part in its design. This protocol lays out how
that is arranged and what may honestly be concluded from the results.

## Stage A — Independent challenge selection

1. Before any discovery agent starts, the orchestrator fixes the **visible
   structure set** that discovery agents may use as design input. For
   validation round 1 it is:
   - finite key-value map;
   - finite relation / table with schema;
   - rooted ordered labelled tree (document);
   - directed labelled graph.
2. A separate **challenge-selection agent** picks established structures
   outside the visible set. A separate **blind-invention agent** invents new
   structures. Neither agent reads the repository.
3. Both write their specifications to a sealed location **outside the
   repository**. They report back to the orchestrator only the file path, the
   number of items and a SHA-256 hash. The orchestrator does not read the
   sealed files until the foundation has been frozen.
4. The hashes are committed to `validation/commitments.md` **before** any
   foundation is frozen. Git history then shows that the challenge sets were
   fixed before the freeze, and the hash shows they were not altered afterwards.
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
     guarantee, invariant and numbered obligation that is a property of
     finite runs, on all runs within stated bounds (number of operations,
     key and value domains, parameter values), not only on the example. A
     required item that no bounded model can check (a cost bound, or a
     property of infinite schedules) is listed with the reason; cost bounds
     are covered by (b). It records, for each guarantee, the bounds used
     and the verdict. A guarantee the model refutes is repaired or removed
     before sealing; it is not sealed as written. The model file is sealed
     with the item and its SHA-256 is reported and committed with the item's
     hash (item 4). Lean runs are one job at a time.
   - (b) **Reference sketch per cost bound.** For every cost bound, it sketches
     an implementation that meets the bound with constants independent of
     every parameter the bound does not name. If it cannot, the bound must
     name that parameter or declare it constant (item 5(a)).
   - (c) **Re-run of the example.** It re-runs the example against the
     item's definitions, as before.
   A self-check that covers only (c) does not meet this item. The self-check is
   not evidence that the item is well-posed; graders still apply G-9.

### Isolation: what is real and what is not

| Measure | Real effect | Limitation |
|---|---|---|
| Sealed files live outside the repository | Discovery agents are never pointed at them, and they cannot reach them through repository paths. | It is the same file system. An agent that disobeyed its brief could read them. This is **not** an enforced access control. |
| Selection agents report only a hash | The orchestrator, which writes later prompts, does not learn the challenges and so cannot tailor discovery prompts towards them. | The orchestrator chose the visible set and knows the kinds of structures a reasonable selector would likely pick. |
| Hash commitment in Git | The challenge sets cannot be quietly edited after the freeze without detection. | It does not prove the sealed content was never read. |
| Withholding from discovery briefs | Withheld structures are not explicit design targets. | It does **not** remove the model's prior knowledge of them. |

These limits must be repeated wherever validation results are reported.

## Stage B — Controlled foundational discovery

Discovery agents receive the visible set, the fundamental research questions and
a framing. Competing framings are run in parallel and must not coordinate. They
produce definitions, primitives, operations, invariants and an accommodation
relation in `foundations/candidates/`.

## Stage C — Foundation freeze

A candidate is frozen when it has:

- a complete specification of structures, primitive operations, transition
  semantics, invariants, composition rules, extension contract, authority
  boundaries and **permitted computational mechanisms**;
- a formal accommodation relation that is non-vacuous, meaning it rules out the
  unrestricted host of finding F-001;
- a Lean formalisation of the core definitions;
- survived at least one round of adversarial review, with its findings recorded;
- a faithfulness table in which every row that claims a Lean artefact names
  only declarations that exist in the tracked Lean tree. This is checked
  mechanically by `python scripts/check_table.py <candidate.md> --strict`, which must
  exit 0. (Engineering decision after R7 found that 44 rows cited lemmas that
  did not exist. The script checks that the names exist, not that the
  statements are right; that remains the reviewer's job.)
- a forcing status for every addition in its change list, under the forcing
  standard in Stage E (F1 forced, F2 provisional, F3 ledger). Every
  provisional addition has been shown, as F2 requires, or withdrawn;
- a **pre-registration of the independent round**, committed no later than the freeze
  commit (and so before the sealed sets are disclosed): for each addition, the kinds of sealed case it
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

The freeze consists of: copying the specification to
`foundations/frozen/<candidate>-vN/`, committing it, and creating the Git tag
`freeze/<candidate>-vN`. The commit id is recorded in `validation/commitments.md`.
After that, no change to the frozen files is permitted. A revision is a new
candidate with a new version.

## Stage D — Challenge introduction

The sealed files are disclosed, and their hashes are checked against
`commitments.md`. Each challenge is introduced on its own. For each, the
construction may use **only** the frozen specification and its permitted
mechanisms. The evaluation covers:

1. information preservation; 2. identity preservation; 3. relationship
preservation; 4. operational completeness; 5. semantic correctness;
6. invariant preservation; 7. composability; 8. computational complexity;
9. storage complexity; 10. failure semantics.

Each result is recorded in `validation/results/` with: the frozen version used,
the construction, the proof obligations and their status (machine-checked /
informal / open), costs and the outcome.

Outcome categories: **Accommodated (machine-checked)**, **Accommodated
(informal)**, **Accommodated at unacceptable cost**, **Not accommodated
(inherent)**, **Not accommodated (construction failure)**, **Challenge
ill-posed** (the specification turns out to be contradictory or unsatisfiable).

A required item that is false as written does not by itself make a
challenge ill-posed: G-9 decides between "challenge defect" (grade the
repaired challenge and record the defect) and "Challenge ill-posed".

### Frozen-core rules during validation

A construction **must not**: add primitives; change primitive semantics; weaken
invariants; use hidden capabilities; put structure-specific logic in the core;
bypass extension contracts; hand essential correctness to unspecified external
systems; hide functionality in opaque encodings; bring in an unrestricted
interpreter (see F-001); or ignore cost. A construction that needs any of
these is recorded as a **limitation of the candidate**.

### Grading process (from round 5)

[Engineering decision, 2026-12-19. Amendment P2, from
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
   case, with one row per stated bound for items (a) and (c)–(f) and one
   row per sequence-valued output for item (b). Each question in an item is
   a separate entry, answered "yes", "no" or "not applicable", with a line
   reference into the challenge or the result; (a)'s parameter list and
   (j)'s reason are recorded with the entries. A case whose checklist is
   missing or has an unanswered entry is returned to its grader, and the
   round summary (step 6) is not written until every case has a complete
   checklist.
   - (a) **Parameters (G-5).** Every parameter of the challenge is listed
     (geometry included). For each bound: is its constant independent of
     every parameter the bound does not name? If no, the bound is at
     unacceptable cost, and the result records "presupposes constant *p*".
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
     Is any bound on device writes or other device I/O met only by an
     S-level count while the template's own commit persists more (G-11)?
   - (e) **Presented template (G-2).** Is the graded template the one
     presented? Is every "fix argued" listed? Is every cost row that rests on
     a disputed reading of the challenge marked "conditional on *reading*"?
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
   who built and graded none of the round's cases, and who drafted no part
   of the frozen candidate, audits every grade against PROTOCOL and the
   checklist. The auditor proposes a grade for each case and lists the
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

## Stage E — Failure analysis

For each failure, decide whether it comes from insufficient expressiveness,
missing primitives, incompatible invariants, limits of composition, cost,
incorrect construction, or incomplete understanding. The foundation is not
modified straight away. If modification turns out to be necessary, the result is
a **new candidate**. Structures that have already been revealed become
**regression cases** (`validation/regression/`). Only fresh sealed challenges
count as independent validation of the revised candidate.

### Forcing standard for revised candidates

[Engineering decision, 2026-12-19. Amendment P2, answering U-19 of frozen C-6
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
  The construction that shows it is graded before the freeze, by an agent
  who drafted no part of the candidate, using the grading checklist of
  Stage D; the grade is recorded as regression evidence.
- **(F3)** Everything else is not forced, and goes to the candidate's ledger.

A text correction or a limitation row adds no mechanism and needs no
forcing. An addition forced only by an expressibility verdict that no
accommodation grade can use (for example, because the candidate keeps the
stated mechanism out of its accommodation relation) is marked as such in the
pre-registration (Stage C), with the route by which Stage D could test it,
or "no route".

### Grading rules added after round 3 (F-028)

[Engineering decision, 2026-12-18.] These rules come from
`research/findings/F-028-stage-e-failure-analysis-C56.md` §4, which gives the
rationale for each. They apply to every Stage D round from round 4 onward, and
to regression re-runs of earlier cases against any candidate after C-5.6.
Rounds 1–3 stay as graded; F-028 §2 records how they read under these rules.

- **G-1 (criterion 5, bounds must be expressible).** A stated cost, progress or
  space bound is expressed if it can be written as (a) an FS-12.9-style claim
  naming mode, regime, grade and reference, or (b) a theorem about the
  construction's own runs over quantities those runs define (invocation
  counts, moves, witness size, modelled time, logs, pages). It may be proved,
  argued or marked unproved. A bound over a quantity the construction does
  not define (the I/O of the construction's own storage at template level,
  bytes on a medium, unmodelled messages, progress over infinite schedules)
  is not expressed. Exception: a probabilistic accuracy bound over an
  idealised hash may be an external, declared analysis if its deterministic
  core is stated (as G-3). The exception covers accuracy bounds only. It
  does not cover cost bounds, including expected-cost bounds of randomised
  structures; those are governed by G-10 (F-030 Q-4). [Wording of the first
  parenthesised item amended by C6-G1, below; last two sentences of the
  exception added by P2.]

  **G-1 amendment C6-G1: modelled-device reads.** [Engineering decision,
  2026-12-19. Proposed in `foundations/candidates/C-6.6.md` §3.8; adopted with
  the changes recommended by the independent review
  `research/reviews/G1-amendment-review.md` §6, which was written before its
  author read any C-6 text. The proposer had an interest in this rule; the
  coverage, unit and no-bypass conditions are the reviewer's.] Under (b), the
  quantities a run defines include a **modelled-device read count**: the
  number of reads of tuples of the heads that the template declares as
  modelling the challenge's device (its *device heads*). Two conditions
  apply. (i) The count must be defined in the candidate's **frozen text**, as
  a function of the charges its cost model makes at every honest event,
  observer evaluations included, with the same quantification over
  presentations and demonic choices as its other charges. A count defined
  only in a result or by a grader does not qualify. (ii) Every device-head
  tuple that the evaluation reads must count: a probe that matches *m*
  tuples counts at least *m*. A bound on such a count is expressed. It bounds
  reads of the template's modelled device only. It is not a bound on the I/O
  of the construction's own storage (for example an FS-16 backend), or on
  bytes or blocks on a medium. Those stay unexpressed at template level, and
  a case that uses this clause reports them separately.

  A case that uses this clause must show the following, and the grader
  checks it: (a) **unit**: each device-head tuple holds at most one of the
  challenge's I/O units (for example at most `B` entries of one block);
  (b) **coverage**: all state that the challenge places on its device is held
  in device heads, and every other head that the bounded operation reads
  holds only state the challenge declares memory-resident (for example
  memtables, or index and filter blocks "assumed cached"), with a size bound
  in the challenge's parameters that is consistent with that declaration;
  (c) **no bypass**: the bounded operation's answer is not taken from a
  non-device head, an argument or a witness that carries device-resident
  content, unless that content is checked by reads of device heads that the
  count includes. If (a), (b) or (c) is not shown, the bound is graded as
  unexpressed (G-7).

  C6-G1 applies from the commit that adds it, with the same scope as G-1 to
  G-8. Grades already recorded stand. A case re-graded under it is regression
  evidence, not independent validation (Stage E). *Note (not part of the
  rule):* in C-6 drafts the count is `probe_𝔅` (FS-12.6, Δ-K8); whether C-6's
  text meets condition (i), including the explicit quantification over
  presentations, is for C-6 to state.
- **G-2 (graded on what is built).** A case is graded on the template it
  presents, encoded or written at program level (heads, guards, witness shape,
  cost rows). A better design described only in prose does not change the
  grade; it is recorded as "fix argued".
- **G-3 (collision-explicit hashing).** A specification that applies the real
  hash and gives an explicit `collision` outcome is accepted. Idealised-hash
  claims are discharged inside it where possible, or else marked as external,
  undischarged obligations.
- **G-4 (labelled and term-graph presentations).** Accepted for a recursive
  argument or nested value if outcomes are invariant under relabelling, the
  domain is a guarded D1 sentence or witness-certified, and operations act on
  the structure, not a serialisation. A step-by-step presentation of a
  protocol is accepted only when the challenge's denotation is state-based,
  not a property of concurrent histories.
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
  "met for fixed *p* (G-5)" is not a grade. If the grader believes no
  implementation meets the bound uniformly, the grade is still unacceptable
  cost for that bound, and the result records "bound presupposes constant
  *p*" for Stage E.
- **G-6 (backends).** G-2 applies to storage backends. If only whole-state
  backends are proved admissible, a device-block bound they miss is
  unacceptable cost until an incremental backend is proved.
- **G-7 (category).** A case whose only failure is criterion 5 is graded
  "Accommodated at unacceptable cost (bound not expressible)", not "Not
  accommodated (inherent)".
- **G-8 (data-carrying failures).** A tagged, success-shaped return may stand
  in for an error that carries data if its state effect equals the failure's
  (no change) and the tag is distinct from every success outcome.

### Grading rules added after round 4 (F-030, F-031)

[Engineering decision, 2026-12-19. Amendment P2. G-9 and G-11 to G-14 write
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
  own randomness is expressed only if it is stated as an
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
  class. The construction's own storage I/O is reported separately and
  cannot be hidden behind an S-level count (G-6; the acceptance criterion
  "abstractions honoured, not exploited"). The bound is then a bound on
  that I/O, governed by G-1, C6-G1 and G-6. [F-030 Q-7.]
- **G-12 (space when the challenge states no space bound).** A time or work
  bound may be expressed as a G-1(b) theorem in place of an FS-12.9-style
  grade whose space inequality fails, only if the challenge states no space
  bound. The result then states the space the template uses. If the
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
  write authority, one construction that meets them is accepted. Where the
  challenge states neither reading, write authority is the headline
  reading; this is an exception to G-13. The separately-registered reading
  is then recorded as a sensitivity, and the omission is recorded as a
  challenge defect (Stage A item 5(c)).
  [F-030 Q-6.]
- **G-15 (indexes and memory-resident state under C6-G1).**
  Under C6-G1 (b) and (c), index state over device heads that the bounded
  operation consults (for example an evaluator's index on a device head's
  columns) is state the operation reads, whether or not the candidate has
  a rule such as C-6 L-136; it must be covered by (i) or (ii). For C6-G1
  (b), and for any rule of the frozen candidate that requires index state
  to be declared memory-resident (for C-6: L-136): (i) state counts as declared memory-resident only if the
  challenge text says so, or Stage A item 5(b)'s declaration covers it;
  "not placed on the device" is not a declaration; (ii) an index whose
  entries all point into one device-head tuple's unit, and which the
  evaluation consults only after it has charged that tuple, counts as part
  of reading that unit and needs no declaration. An index that spans more
  than one unit, or is consulted before the unit is charged, is not covered
  by (ii). [F-031 R7-10; frozen C-6 U-35.]

## Stage F — Generalisation

For each successful accommodation, identify why it worked. Look for a property P
shared by the accommodated structures and attempt theorems of the form
"∀ S, P(S) → A(F, S)". Successful validation is **evidence** of generality. It
is never proof of unrestricted universality.

## Blind, adversarial and recursive invention

- **Blind invention** — sealed together with Stage A, as described above.
- **Adversarial invention** — only after a freeze. These agents get the full
  frozen specification and are told to break it. A successful counterexample
  counts as a contribution.
- **Recursive invention** — compositions and transformations of structures
  already accommodated. Support for each part does not imply support for the
  composite.
