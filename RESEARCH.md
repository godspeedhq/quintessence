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

## Later stages (sketch only)

- Generalisation theorems: ∀ S, P(S) → A(F, M, S).
- Composition of structures and cross-structure atomicity.
- Persistence, crash consistency and recovery as properties *added to* the
  abstract model, not built into it.
- Computational evaluation against specialised baselines.
- Only then: whether a small Rust core is justified.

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
