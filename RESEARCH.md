# Research roadmap

This roadmap is **provisional**. Stages open when earlier ones raise questions
worth their own investigation. Substantial changes of direction are recorded in
the *Direction log* together with the reason for each one.

No final architecture or foundation has been chosen.

## Stage 0 — Orientation (active)

**Question.** What do the basic notions (information, structure, identity,
state, observation, operation, invariant, persistence, composition) mean
precisely enough to reason about? And what can "a structure is accommodated by
a foundation" mean without becoming trivial?

Work items:

- [x] README, repository organisation, methodology, validation protocol
- [x] Lean 4 environment; candidate-neutral `Spec` and `Accommodation₀`
- [x] F-001: behavioural accommodation is vacuous over an unrestricted host
- [x] Withheld challenge set v1 sealed and committed
- [x] Blind invention set v1 sealed and committed
- [x] FoundationDB study (`research/prior-art/foundationdb.md`)
- [x] Mathematical prior-art survey (`research/prior-art/mathematical-foundations.md`)
- [x] Competing first-principles candidates: C-D1 (observational framing), C-D2
      (constructive framing)
- [x] Synthesis of the working definitions into `research/stages/stage-00-orientation.md`

**Criteria for proceeding.** At least two candidates written down with explicit
primitives, permitted mechanisms and an accommodation relation, plus prior art
detailed enough to place them.

## Stage 1 — Non-trivial accommodation (next)

**Question.** Which restrictions on permitted mechanisms make accommodation
meaningful (non-vacuous by F-001) without becoming so narrow that it reflects
one particular foundation's quirks?

Expected directions (hypotheses, not commitments):

- translations of operations as *finite programs over primitive operations*,
  executed atomically, with explicit overhead bounds;
- observations restricted to compositions of primitive observations;
- extension-defined invariants checked by the core as *opaque predicates* with
  a cost bound, compared with invariants the core must understand;
- an explicit cost component (time, space, amplification) in the relation.

The result should be a Lean definition `Accommodation F M S` (foundation,
mechanisms, structure), together with a proof that it excludes the F-001 host.

## Stage 2 — Adversarial review and reduction of candidates

- Adversarial agents attack C-D1, C-D2 and any newer candidates.
- Reduction agents try to remove each primitive in turn and record what is lost.
- Formalise the surviving candidates in Lean, including invariant preservation
  and atomic multi-part transitions.

## Stage 3 — First freeze and validation round 1

- Freeze one or more candidates per `validation/PROTOCOL.md`.
- Disclose the withheld set v1 and the blind set v1. Evaluate each structure.
- Commission adversarial inventions against the frozen specification.

## Persistence, integrity and restartability track (opened 2026-12-10)

Opened by the ZFS research directive. ZFS joins FoundationDB as a major reference
system. The central question is unchanged. This track asks which of the
following are foundational, which are derived, and which belong to replaceable
services or storage:

- **Stage P0 — prior art.** OpenZFS architecture: DMU, DSL, SPA, ZIO, VDEVs, ZPL,
  ZVOL, dnodes, block pointers, uberblocks, TXGs and the ZIL
  (`research/prior-art/zfs.md`). A comparison of FDB key-value and DMU objects
  at the level of mathematical abstraction, including whether both derive from
  a more fundamental construction (`research/prior-art/comparative-fdb-zfs.md`).
- **Stage P1 — persistence** (`research/stages/stage-02-persistence.md`).
  Committed-state sequences, atomic publication, durability of acknowledged
  commits, recovery (including interrupted recovery), an explicit parameterised
  failure model, and a minimal storage contract that several backends can
  satisfy. Copy-on-write is treated as one candidate mechanism among several.
  Lean: `formal/lean/Quintessence/Persistence/` (F-010).
- **Stage P2 — integrity** (`research/stages/stage-03-integrity.md`).
  Structural vs semantic vs physical integrity, detection vs correction vs
  authenticity, hierarchical checksums and Merkle structures. Can integrity
  verification emerge without the core understanding structures?
- **Stage P3 — restartability** (`research/stages/stage-04-restartability.md`).
  Authoritative vs derived state, retryable multi-step operations, isolation
  between services, supervision. Which parts are mathematical, and which depend
  on process isolation and implementation correctness?
- **Stage P4 — snapshots, clones and branching.** Are these emergent for
  *arbitrary* structures built on the foundation, and under which conditions are
  they valid? *(not started)*
- **Stage P5 — experimental fault injection.** Crash points, torn and reordered
  writes, corruption, interrupted reclamation, service restarts, deterministic
  simulation. This starts only once a candidate with a persistence contract
  exists. *(not started)*

**Validation.** Round-2 sealed sets (persistence-oriented withheld challenges
including failure scenarios, and blind persistence inventions) are being
produced now. Their hashes are committed before any freeze, as in round 1.

**Relationship to the C-4.x candidate line.** C-4.3 has serial semantics and no
persistence contract. Persistence results will either extend the line as a new
candidate version, which needs fresh validation, or show that persistence
belongs below the foundation, as a storage contract, rather than in it. A frozen
candidate is never modified.

## Later stages (sketch only)

- Generalisation theorems: ∀ S, P(S) → A(F, M, S).
- Composition of structures and cross-structure atomicity.
- Persistence, crash consistency and recovery as properties *added to* the
  abstract model, not built into it.
- Computational evaluation against specialised baselines.
- Only then: whether an implementation is justified. Any implementation lives
  in a separate repository (the Rust one is `quint`); this repository stays
  proofs only.

### Stage 1 status (2026-12-10)

F-002 delivers a machine-checked `Acc F M Γ S` and shows that non-vacuity must
come from the foundation's *primitives* (plus forbidding client-side reads), not
from mechanism restrictions alone. Still open: bit-level cost (R1-X3), a
syntactic test for `NoVeto`, composition alongside other structures on a shared
foundation, a class-level completeness theorem, and formalising candidate C-3.

## Out of scope for now

Distribution, replication, consensus (see README: independence from *Agree*),
production implementation, and storage layout decisions.

## Direction log

- **2026-12-10 — Accommodation must be parameterised by permitted mechanisms.**
  F-001 shows that a two-argument accommodation relation A(F, S) is vacuous
  when F's operations are unrestricted. The research question is therefore
  restated in terms of A(F, M, S), where M is the class of permitted
  mechanisms. This is a sharpening of the original question, not a change of
  goal.
- **2026-12-10 — Round 2 changes what Stage 1 must deliver.** The adversarial
  review (R1) and the reduction pass (stage-01) show that the accommodation
  relation must be indexed by the *installed context* (R1-X7) as well as by the
  permitted mechanisms. It must also restrict *who computes transitions*
  (R1-X2), or bound cost at the level of bits (R1-X3). Stage 1 now targets
  A(F, M, Ctx, S) with a two-sided theorem schema (no hidden power, plus
  completeness for a class stated independently of F). Repairs to C-D1 and
  C-D2 will be new candidate versions; the originals are kept unchanged.
- **2026-12-10 — ZFS directive: persistence, integrity and restartability
  become explicit research questions.** ZFS is added as a major reference
  alongside FoundationDB, and a persistence track (P0–P5) is opened. This
  *extends* the research question and does not replace it: a foundation must
  now be judged on whether persistence, integrity and recoverability can emerge
  from it, or can sit cleanly beneath it, without structure-specific changes.
  Round-2 sealed challenge sets are commissioned. The C-4.x freeze work
  continues in parallel, but freezing now also requires a decision on where
  persistence guarantees live.
