# Quintessence

*An investigation into the fundamental foundations of structured information.*

Quintessence begins with a question rather than an architecture.

> Does there exist a minimal foundational structure, or collection of
> structures, from which existing and future data structures can be constructed
> without requiring changes to the foundation itself?

Modern database systems offer many structural models: relational, graph,
document, key-value, vector, temporal, spatial and others. Quintessence
investigates whether these apparently distinct models emerge from a deeper
collection of mathematical and computational primitives.

FoundationDB, whose core is written in C++, is an important example of this
architectural direction. Its ordered transactional key-value foundation shows
how higher-level database semantics can be built up in layers. Quintessence is
inspired by what FoundationDB demonstrated. It does not assume that
FoundationDB's abstraction is the most fundamental, minimal or universally
sufficient construction.

ZFS offers a complementary perspective. Its transactional object abstraction
(the Data Management Unit), copy-on-write architecture, hierarchical integrity
verification, snapshots and recovery mechanisms show how persistent state can be
kept trustworthy and recoverable. FoundationDB shows how *structure* can emerge
from a small transactional core. ZFS shows how *persistence, integrity and
recoverability* can be engineered beneath one. Quintessence studies the
mathematical principles underlying both. It assumes neither is the ultimate
foundational construction, and neither is an implementation dependency.

Quintessence therefore investigates two things. The first is how structured
information is fundamentally represented and manipulated. The second is what it
takes to make that information **persistent, trustworthy, recoverable and
composable**. The aim is to find out whether structural expressiveness,
persistence, integrity and recoverability can all emerge from a small,
rigorously understood collection of foundational primitives.

The investigation goes a step further. Can a foundation accommodate structures
that were never considered during its design, including structures that have
not been invented yet?

Quintessence approaches this through first-principles reasoning, mathematical
formalisation, machine-checked proofs in Lean, independent research agents,
adversarial investigation and experimental invention of new structures.
Candidate foundations will be frozen and then challenged with established
structures that were deliberately withheld, with structures invented
independently, and with structures built specifically to expose weaknesses.

The goal is not to prove that a preconceived architecture works. It is to
discover what the foundation ought to be, understand its properties and
establish its limits.

This repository holds the research and proofs only. It contains no
production implementation and never will: implementations live in separate
repositories (see [Implementations live elsewhere](#implementations-live-elsewhere)).
Implementation follows from the research, not the other way round. Distribution
and consensus are separate concerns and are not prerequisites for this
investigation.

**Discover the foundation. Prove its properties. Allow structures to emerge.
Make failure recoverable without compromising correctness.**

---

> **Status: research phase complete (2026-12-19).**
> Four candidate foundations were frozen and tested in five validation rounds.
> The central question was **not** answered positively: the last frozen
> candidate, C-7 v1, did not accommodate the sampled structures without change.
> Nothing here should be read as a claim that Quintessence supports any
> particular data model. See [Current research status](#current-research-status)
> and [`research/FINAL-REPORT.md`](research/FINAL-REPORT.md).

## Motivation

Databases keep reinventing storage, transactions, indexing and recovery for
each new data model. Some systems, FoundationDB the best known among them, have
shown that a single small core can host several models as layers. That raises a
deeper question, which is the one this project cares about:

- Are tables, trees, graphs, documents and the rest **really different
  things**, or different views of something smaller?
- If something smaller exists, is it **one** thing or a **few** complementary
  things?
- Can it be built so that a **structure nobody has thought of yet** can be
  added without changing the core?

These questions are interesting whether or not the answer is "yes". A precise
explanation of *why* no such foundation can exist, under clearly stated
assumptions, would be a worthwhile result too.

## Central research questions

1. **Foundation.** Is there a minimal structure, or a small set of
   complementary structures, from which known data structures can be built?
2. **Accommodation.** What does it *mean* for a structure to be "built on" a
   foundation? Being able to serialise it is not enough. The notion has to
   cover operations, observations, identity, invariants, state transitions,
   composition and failure.
3. **Future structures.** Can we state mathematical conditions *P* such that
   every structure satisfying *P* can be built on the foundation, including
   structures nobody has designed yet?
4. **Minimality.** In what precise sense, if any, is a candidate minimal: fewest
   primitives, weakest assumptions, smallest trusted core, lowest cost? These
   can pull against each other.
5. **Separation.** Which responsibilities belong to the foundation (identity,
   state, atomicity, persistence, authority, valid transitions) and which to
   extensions (domain meaning)? Can the core enforce an extension's invariants
   without understanding them?
6. **Composition.** When do individually valid structures combine into a valid
   whole, and when do they not?
7. **Persistence and recovery.** Which guarantees, such as atomic publication
   of committed state, durability of acknowledged commits, recovery after
   interruption, snapshots and branching, belong to the foundation? Which belong
   to the storage mechanism beneath it, and which emerge from structures above
   it? What minimal contract must any storage backend satisfy?
8. **Integrity.** How do structural validity, semantic validity, physical
   integrity, error detection and correction, and cryptographic authenticity
   relate? They are *not* equivalent. Can integrity verification emerge from the
   foundation rather than being built separately for each structure?
9. **Restartability.** Can higher-level structural services be terminated and
   rebuilt from committed state, without violating committed invariants or
   disturbing unrelated services? *Failure is normal; corruption is not.*
10. **Limits.** What cannot be accommodated, and why?

## Research philosophy

- **Questions before architecture.** No storage engine, data model or language
  abstraction is chosen first and justified afterwards.
- **Representation is not enough.** Anything can be encoded as bytes. The real
  question is whether the *operations, observations and invariants* survive,
  and at what cost.
- **Familiarity is not necessity.** Widely used abstractions get no special
  standing.
- **Negative results count.** A counterexample, a failed construction or a
  refuted hypothesis is kept and published, never erased.
- **Claims are labelled.** Every substantive statement is marked as a
  definition, assumption, hypothesis, conjecture, machine-checked theorem,
  informal argument, experimental result, engineering decision, disproven
  claim or open question. See [`research/methodology.md`](research/methodology.md).
- **No advocacy.** The research does not assume Quintessence must succeed.

## FoundationDB, ZFS and other prior art

FoundationDB stores an ordered map from byte strings to byte strings and offers
strictly serializable transactions over it. Higher-level models such as
documents, records and indexes are built as client-side *layers*. It is the
clearest working demonstration that a small transactional core can carry
several data models.

Quintessence studies FoundationDB closely: what makes it expressive (ordered
keys, range reads, order-preserving tuple encoding, multi-key transactions) and
what it leaves to layers (invariants, identity, schema, and the trust placed in
every client). FoundationDB shows that the approach is *practical*. On its own,
it does not show that an ordered key-value map is *minimal* or *universally
sufficient*. Those are separate questions.

**ZFS** is studied as a complementary reference. Its Data Management Unit offers
transactional *objects*, independent of filesystem semantics. Committed state is
an immutable tree of block pointers. A new tree is written copy-on-write and
then published atomically by writing an uberblock. Each block pointer carries
the checksum of the block it references, so integrity is verified
hierarchically, much like a Merkle tree. Snapshots and clones come almost for
free from structural sharing. Quintessence asks which of these properties are
fundamental and which are mechanisms. For example, *immutable committed state
with atomic publication* is an abstract guarantee. Copy-on-write is one way to
achieve it; logging, append-only storage and persistent data structures are
others. See [`research/prior-art/zfs.md`](research/prior-art/zfs.md) and the
FoundationDB/ZFS comparison in
[`research/prior-art/comparative-fdb-zfs.md`](research/prior-art/comparative-fdb-zfs.md).

Neither FoundationDB nor ZFS is a mandatory dependency, and Quintessence is not
intended to become a clone of either.

The prior-art work also covers relational theory, nested and complex-object
models, categorical approaches to databases, algebraic specification and
abstract data types, coalgebra and behavioural equivalence, data refinement,
persistent data structures, lenses and the view-update problem, CRDTs, and
transaction and recovery theory. References are checked against primary
sources. See [`research/prior-art/`](research/prior-art/).

## Mathematical verification

Lean 4 is the main tool for machine-checked proofs
([`formal/lean/`](formal/lean/)). Some ground rules:

- No axioms are added just to make a desired theorem provable. Every theorem's
  axiom dependencies are audited with `#print axioms`.
- `sorry` or `admit` never counts as a result.
- Theorem statements are reviewed to check that they say what is intended, not
  a weaker statement that happens to be easier to prove.
- Definitions are checked for **vacuity**, meaning definitions that admit
  trivial constructions. The first finding (below) is exactly such a check.
- A Lean proof establishes a property of the *formal model*. It does not show
  that any implementation has that property.

## Withheld-structure validation

To test whether a foundation can handle structures it was not designed around,
Quintessence uses an out-of-sample protocol
([`validation/PROTOCOL.md`](validation/PROTOCOL.md)):

1. Discovery agents are given only a small **visible set** of structures.
2. Separate agents, which never see the research, **choose established
   structures to withhold** and **invent new ones**. Their output is stored
   outside the repository. Only SHA-256 hashes are committed
   ([`validation/commitments.md`](validation/commitments.md)), so it can later
   be shown that the challenges were fixed in advance.
3. A candidate foundation is **frozen** with a Git tag.
4. The withheld structures are revealed one at a time and built strictly on the
   frozen foundation. Every construction is checked for preservation of
   information, identity, operations, observations, invariants, failure
   behaviour and cost.
5. Failures are analysed rather than patched. A changed foundation is a new
   candidate and must be validated against **fresh** withheld structures.

These measures have limits, and the protocol states them. Agents share a file
system, so "sealed" is an instruction, not an enforced barrier. Withholding a
structure from an AI's task does not erase what the AI already knows about it.
The aim is to prevent *deliberate tailoring*, not to manufacture ignorance.

## Autonomous multi-agent research

The research is split across independently scoped agents: foundational
discovery (with competing framings), reduction, challenge selection, blind and
adversarial invention, formal verification, prior art, computational
evaluation, independent review and synthesis. Disagreements are recorded rather
than smoothed over. [`research/agent-log.md`](research/agent-log.md) records
which agents were actually run. It never describes agents that were not run.
All agents come from the same model family, so their independence is a matter
of scope and briefing, not of genuinely different minds.

## Structural invention

Inventing new structures is a central part of the project, not a side activity.
Agents are encouraged to invent structures with unusual identity, ordering,
observation, mutation, composition or invariants. Some are invented **blind**,
with no knowledge of the foundation. Others are invented **adversarially**,
with full knowledge of a frozen foundation and the goal of breaking it. Others
are built **recursively** from earlier inventions. Every invention must have a
coherent mathematical definition and satisfiable invariants, so that "failure
to accommodate" is never just a contradictory specification.

## Research methodology

The work proceeds in stages that grow out of discoveries, not out of a fixed
plan. Each stage records its question, definitions, assumptions, constructions,
proofs, counterexamples, findings and open problems. Rejected hypotheses and
failed constructions are kept permanently. The current roadmap is in
[`RESEARCH.md`](RESEARCH.md).

## Scope and non-goals

**In scope:** the mathematical nature of structured persistent information;
candidate foundations; accommodation, minimality and composition; persistence
and failure semantics *as concepts*; machine-checked proofs; exploratory
prototypes that help answer questions (such as the Python cost model in
`experiments/`). Production code in any language is out of scope for this
repository.

**Not goals (at least for now):**

- building a production database or competing with existing products;
- counting how many data models are "supported";
- distribution, replication or consensus. These belong behind a separate,
  explicit boundary. In particular, Quintessence does not depend on the
  separate *Agree* research project;
- becoming a ZFS replacement, a FoundationDB clone, a conventional filesystem,
  a predetermined copy-on-write database or a wrapper around an existing
  storage engine;
- choosing a storage layout, log format, page format or index structure before
  the requirements are understood;
- claiming unrestricted universality.

## Implementations live elsewhere

This repository is deliberately **proofs only**: specifications, Lean 4
proofs, validation records and findings. It is public so that anyone can read
the specifications and proofs, check them, and build their own implementation
in any language (Rust, C, C++ or anything else). The frozen specifications
under `foundations/frozen/`, together with the limitations and evidence labels
they carry, are the reference an implementation should follow.

The authors' own implementation, **Quint**, will be written in Rust in a
separate repository named `quint`. It will depend on this repository's
specifications, not the other way round, and nothing here depends on it.

## Longer-term context: Quint

Quint is intended to follow the architectural philosophy of GodspeedOS: a small
core verified in Lean 4, with higher-level structural services that can be
restarted independently. A graph service that fails should neither corrupt a
relational structure nor force unrelated services to restart. The core should
not need to know what a graph or a relation is.

In the long term, Quint might serve as the persistent-state substrate of a
distributed GodspeedOS deployment. In that picture, MISCIS governs computation,
local authority and isolation; Agree governs distributed agreement; and Quint
governs structured persistent information. This is a **possible future
application, not a requirement**. Quintessence stays independent of GodspeedOS
and Agree. Distribution, consensus, scheduling and network topology are kept out
of the foundational research. Any integration should come from well-defined
contracts, not tight coupling.

## Repository organisation

```
README.md                 This file
RESEARCH.md               Roadmap, current direction, reasons for changes
research/
  methodology.md          Evidence classes, stages, agent roles
  agent-log.md            Record of agents actually executed
  stages/                 One document per research stage
  prior-art/              Literature and systems studies
  hypotheses/             Active and rejected hypotheses
  findings/               Established findings (F-NNN), positive and negative
  counterexamples/        Counterexamples to candidates or claims
foundations/
  candidates/             Candidate foundations under investigation
  frozen/                 Frozen, tagged specifications (immutable)
formal/lean/              Lean 4 project: definitions, theorems, audits
validation/
  PROTOCOL.md             Withheld-structure validation protocol
  commitments.md          Hash commitments to sealed challenge material
  withheld/               Withheld challenges (archived only after disclosure)
  blind-invention/        Blind inventions (archived only after disclosure)
  adversarial-invention/  Adversarial inventions (post-freeze)
  regression/             Previously revealed structures
  results/                Validation outcomes
experiments/              Exploratory prototypes and measurements
```

Sealed challenge material is **not** in this repository until it is disclosed.

## Current research status

*Last updated: 2026-12-19.* The validation programme is complete. The full
account is [`research/FINAL-REPORT.md`](research/FINAL-REPORT.md).

| Area | Status |
|---|---|
| Frozen candidates | C-4.12 v1, C-5.6 v1, C-6 v1 and C-7 v1, each under `foundations/frozen/` and tagged `freeze/<candidate>-v1`. C-7 v1 is C-6 v1 plus text corrections and limitation rows only; its one proposed mechanism (Δ7-1) was withdrawn |
| Validation rounds | Five independent rounds (90 sealed items). Round 5, the last, tested C-7 v1 ([summary](validation/results/round5/SUMMARY.md)) with governing totals 0 / 2 / 5 / 4 / 9 / 0 (machine-checked / informal / unacceptable cost / inherent / construction failure / ill-posed) |
| Machine checking | No validation case in any round is machine-checked at template level. Round 5 was barred from that grade by amendment P3 (`validation/amendments/P3.md`) |
| Answer to the central question | Not demonstrated. The frozen foundation does not accommodate the sampled structures without change. See the final report's readiness verdict |
| Implementation | None in this repository, by design: it is proofs only. The Rust implementation, Quint, will live in a separate `quint` repository and has not started. Anyone may implement the specifications in any language. The final report's implementation and real-database-testing guidance is advisory only |
| Phase 2 (2026-12-20) | **Done.** How memory-based structures are preserved through I/O ([report](research/phase-2/PHASE-2-REPORT.md)). About 100 Lean theorems (0 errors). Minimum information = the observational class; meaning survives crashes (to a committed prefix) and bounded memory (any demand-paging policy, plus the WAL rule); an ordered transactional KV suffices for meaning; commutative merge and commit stamp help only cost; dense numbering is a proved cost gap. Cost guarantees and a composed end-to-end theorem are not shown |

## Established findings and limitations

Only results that meet the stated evidence class are listed here.

- **F-001 — Machine-checked.** Preserving behaviour is not enough to make
  "accommodation" meaningful. A host whose operations are *arbitrary functions*
  provably accommodates every structure under a standard simulation definition.
  Any universality claim must therefore be stated relative to an explicit,
  restricted set of permitted mechanisms. See
  [`research/findings/F-001-unrestricted-host-vacuity.md`](research/findings/F-001-unrestricted-host-vacuity.md).
- **Machine-checked (baseline framework).** The baseline accommodation relation
  `Accommodation₀` preserves failure behaviour and every reachable observation,
  is reflexive, and composes transitively. This is a property of the baseline
  definition, not of any candidate foundation.

- **Round-2 review (informal arguments and small explicit counterexamples, not
  machine-checked).** Both first candidates have defects. In C-D2, letting
  clients compute state changes brings back F-001 vacuity. C-D1 reuses
  identities in a way that lets a stale reference silently refer to a new
  entity. In both, invariants from independent extensions can combine to block
  all further changes. Whether a structure counts as accommodated also depends
  on which other extensions are installed. See
  [`research/counterexamples/R1-adversarial-review.md`](research/counterexamples/R1-adversarial-review.md).

- **F-002 — Machine-checked (Stage 1 accommodation).** In the refined relation
  `Acc F M Γ S`, structures are realised by finite programs over a foundation's
  primitive operations, under a mechanism class `M` and an installed context
  `Γ`. It is sound (it implies observational preservation) and composes under
  stated side conditions. The exact condition under which installing a guard
  preserves accommodation is now proved. **Important negative part:**
  restricting mechanisms *alone* does not exclude the F-001 blob, because the
  blob's primitives are already arbitrary. Exclusion holds only when the
  foundation's *primitives* are restricted. For example, with constant-write
  primitives and no client-side reads, a counter cannot be accommodated by any
  translation. Allowing client reads brings back "accommodate any `f`". Cost and
  general class theorems are not yet modelled. See
  [`research/findings/F-002-stage1-accommodation.md`](research/findings/F-002-stage1-accommodation.md).
- **F-003 — Machine-checked counterexamples.** Three defects are now proved in
  simplified models of the candidates, built in Lean. These models are not the
  full candidates. In C-D2, two individually satisfiable guards can freeze the
  store permanently. C-D2's operation clause accepts *any* function, so the
  F-001 vacuity returns. C-D1's reuse of identities breaks identity preservation
  for clients that keep handles. One informal claim from the reduction pass was
  **refuted** by formalisation: identity-preserving moves *are* possible with
  single-fact commits if parents are stored as versioned facts. Atomic
  multi-fact commit is therefore irreducible only under an extra assumption. See
  [`research/findings/F-003-machine-checked-counterexamples.md`](research/findings/F-003-machine-checked-counterexamples.md).

- **F-004 and R2 — candidate C-3 (machine-checked in a faithful core model,
  plus an informal review).** C-3 fixes several earlier defects, and Lean
  confirms the fixes. Identities are never reused. Sealed storage accepts
  changes only from its owner's programs. No constraint can block its own
  removal. The store as a whole can never be frozen. However, formalisation and
  review also **refuted** several C-3 claims as stated:
  - unallocated identities can be forged and later resolve to new entities;
  - constraints that quantify over the whole store let third parties break an
    owner's invariants;
  - revoking a veto grant can strand a constraint;
  - its main soundness theorem is false;
  - excluding arbitrary functions depends entirely on the unproven choice of
    query logic.
  C-3 is therefore **not ready to freeze**. See
  [`research/findings/F-004-c3-formalisation.md`](research/findings/F-004-c3-formalisation.md)
  and
  [`research/counterexamples/R2-adversarial-review-C3.md`](research/counterexamples/R2-adversarial-review-C3.md).

- **F-005 — Experimental (cost).** A reproducible prototype
  (`experiments/cost-model/`) measures C-3-style constructions of the four
  visible structures against a thin core and specialised references.
  - Maps, tables and graphs stay within a constant factor of the references,
    roughly 1–7× in probes.
  - Trees depend strongly on which reference is chosen. For example, `move` is
    about 3× slower than a linked tree but about 130× slower than an Euler-tour
    tree at n = 10⁵.
  - There is provably no single "best reference" (by a known lower bound), so
    cost claims need an explicit reference rule.
  - The figures come from hand-written evaluation plans, not from an evaluator
    for the query logic, so whether C-3 is implementable is still untested.

  See [`research/findings/F-005-cost-evaluation.md`](research/findings/F-005-cost-evaluation.md).

- **C-4, R3 and F-006 — freeze attempt (machine-checked in a faithful model,
  plus an informal review).** C-4 was written to be freezable. Lean proves many
  of its required properties:
  - sealing and frozen-mode invariants;
  - locality of the query logic;
  - owner sovereignty, with no orphaned vetoes;
  - the store can never be frozen as a whole;
  - fuel bounds.

  However, five required theorems are **false** for the specification as
  literally written:
  - identifiers can re-enter through a meta-operation;
  - a parameter domain lets constraints depend on invocation data;
  - a "dead identifier" check reads global state, so third parties can change
    the outcome of an operation.

  An independent review found nine further blocking gaps. C-4 is therefore
  **not frozen**. Most failures have repairs, and some of those repairs are
  already proved. See
  [`research/findings/F-006-c4-freeze-theorems.md`](research/findings/F-006-c4-freeze-theorems.md)
  and
  [`research/counterexamples/R3-adversarial-review-C4.md`](research/counterexamples/R3-adversarial-review-C4.md).

- **C-4.1, R4 and F-007 — second freeze attempt.**
  - **Machine-checked in a faithful model:** the C-4 identity and constraint
    failures are fixed. Identity freshness, no resurrection (including through
    meta-operations), and the state-constraint and frame properties now hold.
    Every F-006 attack run is rejected.
  - **Still blocking (informal review plus Lean counterexamples):**
    - a freshly frozen head can be vetoed into uselessness through an empty
      co-scope grant, which makes frozen mode vacuous;
    - the query-cost function is still not total;
    - failed operations are never charged for cost;
    - a blob-cost theorem is false as stated;
    - the dependence theorem fails when guard sequence numbers tie (proved
      only under extra hypotheses that reachable states satisfy).
  - Twelve blocking theorems, including accommodation of the four visible
    structures, have **not yet been attempted** in Lean.

  C-4.1 is **not frozen**. See
  [`research/findings/F-007-c41-freeze-theorems.md`](research/findings/F-007-c41-freeze-theorems.md)
  and
  [`research/counterexamples/R4-adversarial-review-C41.md`](research/counterexamples/R4-adversarial-review-C41.md).

- **C-4.2, R5 and F-008 — third freeze attempt.**
  - **Machine-checked core, in a faithful model:** identity, sealing, frozen
    non-interference, locality and frame, owner sovereignty, consent,
    brick-freedom and fuel. The dependence theorem is now proved for *every*
    state, so the earlier tie and duplicate counterexamples agree.
  - **Removing two mechanisms helped:** dropping grant co-scopes and guard
    sequence numbers eliminated a family of defects.
  - **Still blocking:**
    - the review found 9 small, local edits, mostly in the cost theorems and
      the template definitions;
    - the review could not sign off the clause-to-Lean faithfulness table;
    - Lean refuted one freshness theorem in unreachable states;
    - the visible-structure accommodation and cost theorems are not yet done.
    - one fuel theorem reported as proved turned out to be **vacuous as stated**
      (found later; see the F-008 correction).

  C-4.2 is **not frozen**. See
  [`research/findings/F-008-c42-core.md`](research/findings/F-008-c42-core.md)
  and
  [`research/counterexamples/R5-adversarial-review-C42.md`](research/counterexamples/R5-adversarial-review-C42.md).

- **F-010 — Machine-checked persistence model (candidate-neutral).** Two
  mechanisms satisfy an abstract storage contract (atomic publication,
  durability of acknowledged commits, safe interrupted recovery): shadow-root
  copy-on-write and a redo log. The proofs assume exactly two explicit hardware
  conditions, honest flushes and no torn or invented writes after a crash.
  - Copy-on-write that acknowledges before its final flush is atomic but loses
    acknowledged commits. **Crash atomicity alone does not give durability.**
  - Removing the write barrier breaks atomicity in both mechanisms.
  - In-place update fails even with barriers.
  - If flushes can lose writes, *no* mechanism can keep acknowledged commits.
  - Any correct backend exposes exactly the committed states.

  Concurrency, checksums, cost and physical durability are not established. See
  [`research/findings/F-010-persistence-model.md`](research/findings/F-010-persistence-model.md).

- **F-009 addendum and F-011 — C-4.3 (machine-checked).** All core
  equivariance theorems are proved exactly as stated. Phase 2 found a decisive
  **negative** result: as written, C-4.3 cannot accommodate even the key-value
  map in frozen mode. Lean proves `not_acc_kv_lit`. The cause is that code cannot
  name a head created in the same batch, so no frozen head can ever be sealed.
  A one-clause repair (placeholders allowed inside code) is modelled as a
  conservative extension. A key-value run on the repaired model behaves exactly
  as specified, but full accommodation on it is not yet proved. See
  [`research/findings/F-011-c43-phase2.md`](research/findings/F-011-c43-phase2.md).

- **C-4.4, F-012 and R6 — persistence joins the candidate.** C-4.4 adds a
  durability and visibility contract on top of the F-010 storage model. No
  storage mechanism is in the core.
  - **Machine-checked on Model-C4.4:**
    - the repaired commit rules;
    - every core theorem re-established;
    - the persistence connection MC-T26 (a)–(e). For *any* backend satisfying
      the F-010 contract, recovery yields only reachable states and identities
      are never reused across crashes. Copy-on-write and redo log both
      qualify, assuming only honest flushes and no torn writes.
  - **Review findings (R6):**
    - MC-T26 as stated is checked at the level of *values*. A crash trace that
      loses an acknowledged commit, but happens to land on an equal value,
      satisfies it. A stronger event-level statement is required.
    - Five small blocking edits, including identities released by a failed
      meta-commit and an allocation record leaked in responses.
    - A new no-rollback assumption is needed, because restoring a backup
      breaks durability.
    - The faithfulness table is still not signed.

  C-4.4 is **not frozen**. See
  [`research/findings/F-012-c44-model.md`](research/findings/F-012-c44-model.md)
  and
  [`research/counterexamples/R6-adversarial-review-C44.md`](research/counterexamples/R6-adversarial-review-C44.md).

- **F-013 — first positive accommodation (machine-checked).** On Model-C4.4,
  the key-value map is accommodated by its template in strict frozen mode, for
  *every* admissible allocator, and also for the history-based allocators of
  the written specification (`acc_kv_kmap`, `acc_kv_kmap_hist`). This is the
  first full positive accommodation result. It covers one visible structure;
  the table, graph and tree are not yet proved. Formalisation also refuted the
  closure definition used so far, which ignored argument sorts, and a repair is
  proved. See
  [`research/findings/F-013-c44-accommodation.md`](research/findings/F-013-c44-accommodation.md).

- **F-014, F-015, F-016 — C-4.5 model, more accommodation, cost.**
  - **Durability (machine-checked):** C-4.5's event-level durability theorem
    holds for every backend meeting the storage contract, and excludes the
    trace that R6 found.
  - **Accommodation (machine-checked on Model-C4.4 only):** the table and the
    directed graph are accommodated, in addition to the key-value map. These
    proofs are not yet on Model-C4.5, and the per-template side conditions are
    missing, so the corresponding C-4.6 rows still read NO.
  - **Genericity (machine-checked, narrowed):** the observer half of the
    genericity theorem is proved. It needs three added hypotheses, plus the
    installed context being fixed by the renaming, and frozen mode only. The
    ordered tree is not finished.
  - **Defects found:**
    - the cost apparatus's word-size definition can be undefined (blocking;
      repair proved well-defined);
    - one response clause of C-4.5 is false for queries (repair given).

  See F-014, F-015 and F-016 in [`research/findings/`](research/findings/).

- **C-4.6 and R7.** C-4.6 repairs the cost word size and narrows four claims
  to what is proved. The independent review R7 found:
  - no core defect;
  - a new blocking cost defect: the key-value overhead bound (MC-T22(a)) is
    false, because an honest overwrite pays for the old value while the
    reference does not;
  - persistence and fault-clause gaps;
  - that 44 faithfulness-table rows cite Lean lemmas that do not exist.

  The table is **not signed**, and C-4.6 is **not frozen**. See
  [`research/counterexamples/R7-adversarial-review-C46.md`](research/counterexamples/R7-adversarial-review-C46.md).

- **F-017 — accommodation on Model-C4.5 (machine-checked).** The key-value
  map, the table and the directed graph are now accommodated on Model-C4.5 in
  frozen mode. Their per-template side conditions are proved. Accommodation
  under the specification's history-based allocators follows from the Lean
  form in every mode. The meta-commit halves of the renaming theorems are
  proved, and so is the repaired observer clause.

  **Still open:**
  - the ordered tree;
  - the converse allocator direction;
  - owner-mode genericity;
  - the false key-value overhead bound found by R7.

- **F-019 and MC-T24 — all four visible structures accommodated
  (machine-checked).**
  - The ordered tree is accommodated by its template, in strict frozen mode,
    for every admissible allocator (`acc_tr`, `acc_tr_hist`). This is proved on
    Model-C4.4; the port to Model-C4.5 is pending.
  - The history-based and state-based allocator relations are proved equal
    (`accH_acc`).
  - Index-level durability now holds for every set-level backend
    (`serial_D2_eq`).
  - MC-T13 and MC-T15′ remain open.

  Accommodating the four *visible* structures is design input, not
  validation. The withheld sets are still sealed.

- **F-018 and F-020 — faithfulness lemmas and cost theorems.**
  - **Faithfulness lemmas (F-018):** of the 80 pending lemmas, 69 are proved.
    Three are false, and each shows a place where the Lean model differs from
    the text:
    - the transitive-closure start check;
    - the ordering of two output decoders;
    - templates can see the allocation record.
  - **Cost theorems (F-020):** with the corrected reference, the key-value
    cost bound is proved over *all* cooperative runs (`kmap_grade_coop`), and
    the slow-failure family is proved for every size. The adversarial
    (non-cooperative) halves and MC-T16 remain informal arguments.

- **C-4.7 to C-4.9, R8, R9 and F-022/F-023 — converging on a freeze.**
  - **Reviews:** two further adversarial reviews (R8, R9) found no defect in
    the core. Both say the candidate is freezable after small text edits. Both
    signed the faithfulness table with listed exceptions.
  - **Table checker:** each review found ways to game
    `scripts/check_table.py`, and it was hardened after each.
  - **Corrected logic (machine-checked):** formalisation showed that the Lean
    model's transitive closure differed from the text. On the corrected
    machine, all four visible structures are still accommodated (`acc_kv_kmapC`,
    `acc_tbC`, `acc_grC`, `acc_trC`). One core invariant (Inv-STATE) is false
    on the corrected machine as stated; it is proved for guards whose verdict
    is unaffected. Persistence and allocator-equivalence results are not yet
    re-checked there.
  - **Cost:** the key-value cost bound is proved for every allocator.

  See F-022, F-023, R8 and R9.

- **First freeze: C-4.12 v1** (`foundations/frozen/C-4.12-v1/`, recorded in
  `validation/commitments.md`).
  - **Gate:** the freeze review R11 and the verification V-12, with every edit
    either of them required applied. The table passes the strict checker, and
    the Lean build is clean.
  - **On the faithful Lean model (machine-checked):**
    - all four visible structures are accommodated;
    - persistence: no acknowledged commit is lost across crashes, for any
      backend meeting the storage contract.
  - **Carried as limitations L-94 and L-96 to L-103:**
    - cost under non-cooperative clients is unvalidated;
    - two theorems are open (MC-T13, MC-T15′);
    - one genericity case is open;
    - the history-allocator forms do not yet use the corrected evaluator.

  §0.1 of the frozen specification states plainly what the freeze does and
  does not claim.

**Stage D, round 1 (2026-12-11).** Frozen C-4.12 v1 was tested against 9 withheld structures and 6 blind inventions ([summary](validation/results/round1/SUMMARY.md)). Accommodated (informal): 7. Accommodated at unacceptable cost: 3. Not accommodated (construction failure): 1. Not accommodated (inherent): 4. Accommodated (machine-checked): 0. C-4.12 v1 therefore does **not** accommodate every withheld structure. The main recurring limits are: no structured (set/list) arguments, no multiplication, no Ident order for canonical choice, and a cost model too weak for amortised or probabilistic bounds. **Stage D, round 2 (2026-12-14)**: 15 persistence challenges ([summary](validation/results/round2/SUMMARY.md)). Accommodated (informal): 7. Not accommodated (inherent): 8. Crash safety and recovery follow from the frozen contract. Bounded resources and corruption detection need backends it does not specify, and its own admissible backend can return wrong states under corruption. **Stage E**: [F-027](research/findings/F-027-stage-e-failure-analysis.md) classifies all 16 failures over the 30 challenges. The top root cause is the lack of structured arguments (9 failures), followed by the missing multiplication/hash primitives. F-027 states the requirements for a new candidate. All 30 challenges are now regression cases; validating a revised candidate needs fresh sealed sets.

**Rounds 3 to 5 (2026-12-18 to 2026-12-19).** Round 3 tested C-5.6 v1 ([summary](validation/results/round3/SUMMARY.md)), round 4 tested C-6 v1 ([summary](validation/results/round4/SUMMARY.md)), and round 5 tested C-7 v1 ([summary](validation/results/round5/SUMMARY.md)), each on 12 withheld structures and 8 blind inventions. Round 5 ran under the process repairs of amendments P2 and P3: builders separate from graders, a consistency pass, and an independent audit. Its governing totals are 0 machine-checked, 2 informal, 5 at unacceptable cost, 4 inherent, 9 construction failures and 0 ill-posed ([F-032](research/findings/F-032-round5-grading-decisions.md)). All 4 inherent failures come from the lack of composition across owners. C-7's advance prediction held: all 20 round-5 cases grade the same on C-6 v1. The programme's conclusions, its evidence labels and the requirements for any successor are in [`research/FINAL-REPORT.md`](research/FINAL-REPORT.md).
