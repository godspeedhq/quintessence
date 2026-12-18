# Withheld-structure validation protocol

**Status:** Definition (protocol v1, 2026-12-10).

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

### Frozen-core rules during validation

A construction **must not**: add primitives; change primitive semantics; weaken
invariants; use hidden capabilities; put structure-specific logic in the core;
bypass extension contracts; hand essential correctness to unspecified external
systems; hide functionality in opaque encodings; bring in an unrestricted
interpreter (see F-001); or ignore cost. A construction that needs any of
these is recorded as a **limitation of the candidate**.

## Stage E — Failure analysis

For each failure, decide whether it comes from insufficient expressiveness,
missing primitives, incompatible invariants, limits of composition, cost,
incorrect construction, or incomplete understanding. The foundation is not
modified straight away. If modification turns out to be necessary, the result is
a **new candidate**. Structures that have already been revealed become
**regression cases** (`validation/regression/`). Only fresh sealed challenges
count as independent validation of the revised candidate.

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
  not define (device I/O at template level, bytes on a medium, unmodelled
  messages, progress over infinite schedules) is not expressed. Exception:
  a probabilistic accuracy bound over an idealised hash may be an external,
  declared analysis if its deterministic core is stated (as G-3).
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
  unacceptable cost for that bound.
- **G-6 (backends).** G-2 applies to storage backends. If only whole-state
  backends are proved admissible, a device-block bound they miss is
  unacceptable cost until an incremental backend is proved.
- **G-7 (category).** A case whose only failure is criterion 5 is graded
  "Accommodated at unacceptable cost (bound not expressible)", not "Not
  accommodated (inherent)".
- **G-8 (data-carrying failures).** A tagged, success-shaped return may stand
  in for an error that carries data if its state effect equals the failure's
  (no change) and the tag is distinct from every success outcome.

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
