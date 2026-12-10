# Research methodology

This document describes how Quintessence research is carried out, recorded and
judged. It is a working method, not a fixed procedure, and it will be revised as
the research teaches us what works. Revisions are recorded at the end.

## 1. Evidence classes

Every substantive claim in this repository carries one of these labels. Mixing
them up is treated as a defect.

| Label | Meaning |
|---|---|
| **Definition** | A stipulated meaning. Can be well or poorly chosen, but is not true or false. |
| **Assumption** | Taken as given for the purposes of an argument; must be listed where used. |
| **Hypothesis** | A claim we intend to test. |
| **Conjecture** | A precise mathematical statement believed true but unproven. |
| **Machine-checked theorem** | Proven in Lean 4. Comes with file, theorem name and an axiom audit (`#print axioms`). Holds *of the formal model* under its stated definitions. |
| **Informal argument** | A mathematical argument not yet machine-checked. |
| **Empirical observation** | Something seen to happen, not yet controlled. |
| **Experimental result** | Output of a described, reproducible experiment. |
| **Engineering decision** | A choice made for practical reasons; may be revisited. |
| **Disproven claim** | Shown false; kept, with the refutation. |
| **Unresolved question** | Open. |

A Lean proof never counts as evidence that an implementation is correct. It
shows only that the formal model has the property. Any connection to an
implementation must be stated and justified separately.

## 2. Research stages

The research is split into stages. Each stage answers one research question and
lives in `research/stages/`. A stage document records, where they apply:

research question · motivation · definitions · assumptions · candidate
constructions · prior art · mathematical reasoning · Lean specifications ·
machine-checked proofs · counterexamples · alternatives considered · experiments ·
findings · limitations · unresolved questions · criteria for proceeding.

The stages are not planned in advance. A new stage opens when an earlier one
produces a question that deserves its own investigation. `RESEARCH.md` holds the
current roadmap and the reasons for any change of direction.

## 3. Permanent record

- Rejected hypotheses go to `research/hypotheses/` with status **Rejected** and
  the reason. They are never deleted.
- Counterexamples go to `research/counterexamples/`.
- Findings, positive or negative, go to `research/findings/` with a stable
  identifier (`F-NNN`).
- A superseded foundational candidate keeps its file. Its status line says what
  superseded it and why.

## 4. Agent roles

The research is split across independent agents. Where the execution
environment allows, each agent runs in a separate context with its own scoped
brief. The orchestrating agent sees only what each agent reports back.

| Role | Responsibility | Information access |
|---|---|---|
| Foundational discovery | Propose candidate foundations from first principles. Competing framings are run deliberately. | Visible structure set only; **no** access to sealed material. |
| Reduction | Try to remove, derive or merge primitives; seek minimality relative to explicit requirements. | Candidates. |
| Challenge selection | Choose established structures to withhold. | Must not read the repository; output sealed. |
| Blind invention | Invent structures with no knowledge of the foundation. | Must not read the repository; output sealed. |
| Adversarial invention | Invent structures designed to break a *frozen* foundation. | Full frozen specification. |
| Adversarial review | Try to invalidate candidates; find hidden assumptions and counterexamples. | Candidates; not sealed material. |
| Formal verification | Lean 4 definitions, theorems, counterexamples, axiom audits. | Candidates and findings. |
| Prior art | Literature and systems research, verified against primary sources. | Repository; not sealed material. |
| Computational evaluation | Complexity, storage and amplification costs; baselines. | Candidates. |
| Independent review | Re-examine findings without relying on the originating agent's conclusions. | Findings, without the originating agent's reasoning where possible. |
| Synthesis | Consolidate; generalise; **keep disagreements visible**. | Everything that has been disclosed. |

No agent has to agree with any other, and agreement is never forced.
Disagreements are recorded together with the mathematical points they turn on.

### Honest limits of agent independence

- All agents are instances of the same underlying model family. They share
  training data and probably share biases. "Independent" here means *separately
  scoped and separately prompted*, not *independently minded*.
- Telling an agent not to read a path is an instruction, not an enforced access
  control. Agents in this environment share a file system. See
  `validation/PROTOCOL.md` §Isolation for the measures actually taken.
- Withholding a structure stops it from becoming an explicit design target. It
  does not erase the model's prior knowledge of that structure.
- `research/agent-log.md` records which agents were actually run, their briefs
  and what they produced. The log never describes an agent run that did not
  happen.

## 5. Judging candidate foundations

Candidates are judged on the criteria in the README's *How the research will be
judged*: strength of definitions, correctness of theorems, clarity of
assumptions, simplicity, demonstrated minimality, information and invariant
preservation, composability, results against withheld, blind and adversarial
structures, computational viability, explicitly established limits, and
generalisation.

A candidate is not better because it accommodates more named data models. It is
better when the class of structures it accommodates is characterised more
precisely, under weaker assumptions, at an explicit cost.

## 6. Revision log

- 2026-12-10 — Initial version.
