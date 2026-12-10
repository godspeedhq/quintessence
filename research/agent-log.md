# Agent log

A record of the research agents that were **actually executed**. Each entry
gives: role, date, brief (summarised), information access, output and status.
Agents run as separate subagent contexts of a single orchestrating Claude Code
session. All of them are instances of the same model family. See
`methodology.md` §4 for what "independent" does and does not mean here.

## Round 1 — 2026-12-10

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 1 | Challenge selection | Pick 7–9 established structures outside the visible set, chosen for diversity of hard properties; full specs and proof obligations | Must not read the repository; report only path, count and hash | Sealed: `quintessence-sealed/withheld/challenges-v1.md` (9 items) | Done; hash committed |
| 2 | Blind invention | Invent 5–7 coherent new structures (at least one family, at least one with non-atomic identity, at least one with non-trivial observations, at least one with a global invariant); prove satisfiability | Must not read the repository; report only path, count and hash | Sealed: `quintessence-sealed/blind-invention/inventions-v1.md` (6 items) | Done; hash committed |
| 3 | Prior art (systems) | FoundationDB from primary sources; essential vs incidental properties; limits | Must not read sealed material | `research/prior-art/foundationdb.md` | Done |
| 4 | Prior art (mathematics) | Survey of database theory, categorical databases, ADTs/algebraic specification, coalgebra, refinement, lenses, persistence, CRDTs, transactions, impossibility results; verify citations | Must not read sealed material | `research/prior-art/mathematical-foundations.md` | Done (~45 works; unverified items marked) |
| 5 | Foundational discovery D1 | First-principles definitions and candidate; *observational / behavioural* framing; visible set only | Must not read sealed material; no coordination with D2 | `foundations/candidates/C-D1-observational.md` | Done |
| 6 | Foundational discovery D2 | First-principles definitions and candidate; *constructive / representational* framing; compare at least three substrates; visible set only | Must not read sealed material; no coordination with D1 | `foundations/candidates/C-D2-constructive.md` | Done |

The orchestrator wrote the Stage 0 framework (`formal/lean/`), finding F-001,
the methodology, the protocol and the README. The orchestrator has **not** read
either sealed file. It has seen only the hashes and item counts returned by
agents 1 and 2.

The orchestrator *did* choose the visible set and wrote all the briefs.
Agents 1 and 2 were briefed before the discovery agents began.

## Round 2 — 2026-12-10

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 7 | Adversarial review | Invalidate C-D1 and C-D2: accommodation loopholes, tautological theorems, hidden assumptions, composition failures, whether the convergence means anything, cost blow-ups | Must not read sealed material | `research/counterexamples/R1-adversarial-review.md` | Done (18 attacks) |
| 8 | Reduction | Unified primitive inventory; try to eliminate or derive each primitive; minimality notions and conflicts; a proposed minimal kernel K0; one foundation or several? | Must not read sealed material | `research/stages/stage-01-reduction.md` | Done |
