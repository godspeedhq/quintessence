# Stage 0: Orientation, and the working definitions

**Status:** Stage record, version 1 (2026-12-10). Written by the synthesis agent.
**Inputs read:** `README.md`, `RESEARCH.md`, `research/methodology.md`,
`research/prior-art/foundationdb.md`, `research/prior-art/mathematical-foundations.md`,
`foundations/candidates/C-D1-observational.md`, `foundations/candidates/C-D2-constructive.md`,
`research/counterexamples/R1-adversarial-review.md`, `research/stages/stage-01-reduction.md`,
`research/hypotheses/H-001-fact-set-convergence.md`,
`research/findings/F-001-unrestricted-host-vacuity.md`, and the Lean files in
`formal/lean/` (names and statements only). Sealed material was not read.

**What this document is.** It consolidates the working definitions proposed by
the two discovery agents (D1 and D2). It records where they agree and where they
disagree, and what the reviews (R1, stage-01) say about each point. It also gives
an honest inventory of what is established. It does **not** choose a foundation,
and it does not resolve disagreements that the evidence does not resolve.

**How to read it.** Each definition in §3 starts with a short plain-language
gloss for non-specialists. The mathematical detail follows.

## Claim labels

Labels follow `research/methodology.md` §1. Two notes on the mapping:

- The reviews use the label *Counterexample* for a concrete instance that refutes
  a claim. None of these instances has been machine-checked. Here they appear as
  **Informal argument (counterexample)**. A claim they refute is a **Disproven
  claim (informal)**: refuted by an explicit instance written in prose, but not
  machine-checked.
- **Known (UNVERIFIED)** marks a literature result that the agents relied on but
  that `research/prior-art/` has not verified against a primary source. It must
  not be read as verified prior art.

Citations marked VERIFIED were checked as described in
`mathematical-foundations.md` ("Verification conventions"). For some of them
only the bibliographic details were checked. Where that matters, it is said.

---

## 1. Research question

What do the basic notions mean precisely enough to reason about? The notions
are information, data, structure, identity, relationship, state, observation,
operation, valid state transition, invariant, persistence, composition,
information loss, and structure vs semantics. And what can "a structure is
accommodated by a foundation" mean without becoming trivial? (`RESEARCH.md`,
Stage 0.)

## 2. Motivation

The central question asks whether every data structure can be *built on* one
small foundation. That question is empty until "built on" is defined, and the
definition rests on the words above. The project has already learned (F-001,
machine-checked) that the most natural behavioural definition makes the answer
trivially "yes". So definitions are where the research succeeds or fails. They
have to be pinned down, and disagreements about them kept in view, before any
candidate is frozen.

---

## 3. Working definitions

**Format.** Each entry has the same parts:

- a short **gloss** in plain language;
- **C-D1** (observational framing, `C-D1 §1.1`) and **C-D2** (constructive
  framing, `C-D2 §1`);
- **Agreement**;
- **Disagreement**, with its mathematical basis;
- **Prior art**, citing only VERIFIED items unless marked otherwise;
- **Current standing**: the best-supported version, or *Unresolved*.

All the definitions themselves have the class **Definition**. A definition is
stipulated, so it is well or badly chosen rather than true or false. Statements
*about* the definitions carry their own labels.

### 3.1 Information

> **Gloss.** Information is "which possibility you're in". Knowing more means
> being able to tell more possibilities apart.

- **C-D1.** Relative to a set Ω of possible situations, a piece of information is
  a partition (equivalence relation) on Ω. One piece refines another if its
  partition is finer. This ignores meaning, extraction cost and probability.
- **C-D2.** Relative to a set X of alternatives and an observational equivalence
  ≈: knowing which element (or ≈-class) obtains. A process preserves information
  about x if its output determines x's ≈-class.
- **Agreement.** These are the same notion: an ≈-class *is* a block of a
  partition. Both are distinguishability notions with no probabilities. Both make
  the notion relative to a chosen equivalence. [Informal argument]
- **Disagreement.** Only in emphasis. D1 adds the refinement order. D2 ties the
  equivalence to the structure's own observational equivalence. No mathematical
  disagreement.
- **Prior art.** Lossless transformations are exactly the injective ones on the
  support (`mathematical-foundations.md` §8.3; Li & Vitányi VERIFIED; Shannon
  UNVERIFIED (high)). Hull's *absolute dominance* (§1.6, VERIFIED) is information
  preservation in exactly this sense, and Hull shows it is nearly trivial: it is
  essentially cardinality.
- **Current standing.** **Agreed working definition:** information is a
  partition relative to an explicitly named equivalence. **Caution**, agreed by
  both candidates and by prior art: preserving information in this sense is
  necessary for accommodation but nearly worthless on its own. The F-001 blob
  preserves all information. [Informal argument, consistent with F-001, which is
  machine-checked]

### 3.2 Data

> **Gloss.** Data is the concrete stuff that is stored: finite, inspectable and
> comparable. It *carries* information.

- **C-D1.** A finite, concrete, inspectable configuration of symbols (a finite set
  of facts over a finite vocabulary), together with a fixed convention for
  reading it.
- **C-D2.** A finite, inspectable representative of information, built from atoms
  and identities, in a form the system can store and compare.
- **Agreement.** Data is finite and inspectable, and is a carrier of information.
  Both concretely mean finite sets of facts over atoms and identities.
- **Disagreement.** D1 makes the *reading convention* part of data. D2 leaves the
  reading convention to the abstraction map α (see §3.14). The open issue
  underneath is what counts as data *inside an atom*:
  - D2 treats atom contents as uninterpreted (C-D2 §3.4, "large atoms").
  - R1 X3 shows that D2's own tree construction relies on this. Its fractional
    order keys grow to Θ(n) bits, which is invisible to fact-counting.
  - Stage-01 §2.3 shows atoms can be removed by decomposing values into facts.
    This costs "indivisible atoms" accounting (Rq-GRAN).
- **Prior art.** No verified source fixes this distinction. FoundationDB treats
  keys and values as uninterpreted byte strings (`foundationdb.md` §2, [SF]).
  All the structure that layers build lives inside those bytes (§11, [IA]).
- **Current standing.** Agreed at the level of the definition. **Unresolved:**
  whether the bytes inside an atom count as data for the purposes of
  accommodation (fact-level vs bit-level accounting). See H-002.

### 3.3 Structure

> **Gloss.** Structure is what stays the same when you rename things that have no
> meaning of their own, such as internal IDs. The shape survives; the labels
> chosen for the parts don't matter.

- **C-D1.** The relationships among the parts of data that are preserved by the
  admissible re-presentations. Formally: a state space together with a group
  (or monoid) of admissible re-presentations. The structure is what is invariant
  under them. The admissible renamings `Ren_S` are *declared by the structure's
  specification*.
- **C-D2.** The part of data that is invariant under renaming of identities
  **and checkable by the system**: a finite relational structure up to identity
  permutation, together with the predicates that delimit the admissible ones.
- **Agreement.** Both say that structure is invariance under renaming of
  identities. This is Chandra–Harel genericity.
- **Disagreement (substantive).**
  - D2 adds a second condition: "checkable by the system". That makes structure
    *relative to the foundation's logic*.
  - D1's notion is purely an invariance notion and does not depend on any logic.
  - **Mathematical basis.** Invariance under a group action and definability in a
    logic L come apart:
    - Every L-definable property of the kind used here is invariant (genericity).
    - The converse fails for every known fixed generic logic. The candidates cite
      Cai–Fürer–Immerman for this: a generic polynomial-time graph property that
      fixpoint-with-counting logic cannot define. **Known (UNVERIFIED (high))**;
      not in the prior-art file.
  - So under D2, a CFI-type property is *not structure* for a given foundation.
    Under D1 it *is* structure, but the foundation cannot observe it.
    [Informal argument]
- **Prior art.** Chandra & Harel 1980 (VERIFIED, §1.2): computable queries are
  exactly those that commute with isomorphisms (genericity). Goguen & Burstall,
  institutions (VERIFIED, §5.3): the established way to separate models
  (invariance) from sentences (what a logic can say).
- **Current standing.** **Unresolved, with a proposed resolution.** Keep both as
  two named notions:
  - *structure*: D1's invariance notion;
  - *L-visible structure*: D2's notion, relative to a logic L.

  Stage-01 (§5.5) makes the logic a parameter of the foundation, and that only
  makes sense if the two are kept separate. [Definition, proposed by this
  synthesis; not yet adopted by any candidate]

### 3.4 Identity

> **Gloss.** Identity is what makes two things "two" even when every visible
> attribute is the same. It also lets you say "this is still the same thing"
> after it changes.

- **C-D1.** A part has identity if the structure can tell it apart from every
  other part present at the same time even when their data coincide, *and* can
  track it across transitions. There are two flavours: *value* identity (given
  by data) and *referential* identity (independent of data).
  - The foundation's `Id` supports equality only, is allocated by the core, and
    cannot be forged.
  - **Freshness means "not in the current active domain"**, so an Id can be
    reused after its entity is deleted.
- **C-D2.** An identity is an element of an abstract set I. It supports only
  equality and freshness. Sameness means same identity, whatever the attributes.
  Value identity is a separate, derived notion.
  - **Freshness means "never previously allocated"** (a monotone `Alloc` set).
- **Agreement.** Both use an abstract identity sort that supports only equality:
  no order, no arithmetic, no internal parts. Only the core mints identities.
  Value identity and referential identity are distinguished.
  - Both argue that ordered identities (counters) would leak allocation history
    and break genericity (C-D1 §5 P1a; C-D2 §5.1). Stage-01 records this as
    U1/U2 (same primitive).
  - Both show that value identity alone collapses distinct entities: duplicate
    bag rows (C-D1 §4.2) and two identically labelled vertices (C-D2 §4.4).
    [Informal argument (counterexample)]
- **Disagreement.**
  1. **Reuse after deletion.** R1 X5 gives a four-step trace in C-D1's tree:
     - insert a node and keep its handle h;
     - delete the node;
     - insert another node, which is allowed to receive h;
     - relabel(h): the specification says this fails, but C-D1 performs it on
       the new node.

     This refutes C-D1's identity guarantee once clients keep handles.
     [Informal argument (counterexample)] Stage-01 §2.2 confirms the divergence
     (U2′) and adds a second point: C-D1 cannot even *state* "no reuse", because
     it has no transition constraints.
  2. **What identity is.** D1 defines identity as a *property* of parts
     (distinguishability plus tracking). D2 defines it as a *token*. These are not
     in conflict: D1's notion is what a specification demands, and D2's is the
     mechanism that supplies it.
  3. **Which kinds of identity a foundation must support.** The prior art
     distinguishes three formal notions (below). Stage-01 §5.5(c) argues that one
     nominal sort can host all three:
     - constructive identity, via hash-consing with an injectivity constraint
       (Lean target LT-14);
     - observational identity, via a greatest fixpoint in the logic.

     [Informal argument; not checked]
- **Prior art (all VERIFIED).**
  - Abiteboul & Kanellakis 1989: object identity as a query-language primitive
    for sharing and cycles; results are equal only up to renaming of invented
    oids.
  - Spivak & Wisnesky 2015: key generation is needed beyond relational algebra.
  - The trichotomy: constructive/initial (Goguen, Thatcher, Wagner & Wright
    1977), observational/final (Rutten 2000), nominal (oids).
  - RDF 1.1: with anonymous identity, equality becomes graph isomorphism.
- **Current standing.** **Best supported:** nominal identity that supports only
  equality, with *monotone* freshness (no re-minting), as in D2.
  - Basis: R1 X5 and stage-01 §2.2. Both are informal arguments and neither is
    machine-checked (target R1-T2).
  - **Unresolved:** whether one nominal sort really suffices for constructive and
    observational identity (stage-01 §5.5(c)).
  - **Unresolved:** whether identity must persist across "move", or only up to a
    renaming fixed for the whole run (R1 X13).

### 3.5 Relationship

> **Gloss.** A relationship is a fact that connects things: "x is the parent of
> y", "k maps to v". Some are stored; others, like "x can reach y", are worked out
> from what is stored.

- **C-D1.** A relation (set of tuples) among parts or values that holds in a
  state. It is *structural* if stored and *derived* if computed (for example,
  reachability).
- **C-D2.** A fact `(r, u1…un)`, where the relation symbol r is itself an
  identity. A relationship *between entities* is a fact that mentions at least
  two identities.
- **Agreement.** Relationships are tuples or facts over atoms and identities.
- **Disagreement.**
  1. **Stored vs derived.** D1 counts derived relationships as relationships.
     D2 counts only stored facts and treats the rest as queries. This matters for
     the **unit of change**:
     - D1 measures locality in *relationship memberships changed* (A7).
     - D2 measures *facts per element* (A5/A6).
     - R1 X1 gives a multimap whose honest, natural declaration no C-D2
       construction can accommodate: every encoding fails A5, or fails A4 and A2.
       C-D1 handles it in O(1).

     [Informal argument (counterexample)]
  2. **Reflection.** D2 makes relation symbols into identities, so a schema is
     data. D1 uses a static signature. Stage-01 §2.6 shows each can be derived
     from the other, so this is a choice of cost and typing, not of power.
     [Informal argument]
- **Prior art.** Codd 1970 (VERIFIED): data as n-ary relations. RDF 1.1
  (VERIFIED): triples as a minimal carrier. Reduction of n-ary to binary
  (Hodges): UNVERIFIED (high).
- **Current standing.** **Best supported:** D1's stored/derived distinction and
  D1's unit of change (R1 X1), combined with D2's reflective relation symbols
  (stage-01 recommendation). The combination is coherent but untested.
  [Informal argument]

### 3.6 State

> **Gloss.** The state is "everything about the system right now that could make
> a difference later".

- **C-D1.** A complete description of everything that can affect any future
  observation after any future sequence of operations.
  - Behaviourally, a state is determined only up to observational equivalence.
    Representationally, it is a specific configuration.
  - "The gap between the two is where information loss and trivial encodings
    live."
- **C-D2.** A concrete pair `σ = (F, Alloc)`: a finite set of facts, plus the
  finite set of identities ever allocated, with `ids(F) ⊆ Alloc`.
- **Agreement.** Both distinguish the abstract (specification) state from the
  representation (foundation) state. Both connect the two with an abstraction
  map (§3.14).
- **Disagreement.**
  - D1's definition is abstract and behavioural. D2's is a concrete foundation
    state that **includes history** (`Alloc`).
  - **Mathematical basis.** Under D1's accommodation clause A2, the abstraction
    map must be a bijection modulo renaming. So two representation states that
    differ only in history (tombstones, `Alloc`, insertion-dependent order keys)
    but represent the same abstract state are forbidden as "spurious".
  - R1 X4 shows this makes D1's own history workaround (C-D1 §6.4)
    self-refuting. It also shows that D2's `Alloc`, stored as facts, would
    violate D1's A2. [Informal argument (counterexample)]
- **Prior art.** Abadi & Lamport 1991 (VERIFIED): refinement mappings may exist
  only after history or prophecy variables are added. So representations that
  carry history can be *necessary* for accommodation to be provable. Hoare 1972
  (VERIFIED): the abstraction function may be many-to-one.
- **Current standing.** **Best supported:**
  - D1's behavioural definition for the *abstract* state;
  - D2's concrete state, with history allowed, for the *representation*;
  - D2's many-to-one abstraction rather than D1's bijection.

  Basis: R1 X4 and Abadi–Lamport. **Unresolved:** whether the representation
  must be *history-independent* (stage-01 calls this requirement Rq-INJ). That
  decides whether stored witnesses (§3.10) count as legitimate. Stage-01 §5.6
  lists it as a decision required before any freeze.

### 3.7 Observation

> **Gloss.** An observation is a question you can ask the system that doesn't
> change it, such as "what is stored under key k?" or "how many children does
> this node have?".

- **C-D1.** A function from (state, input) to an output that does not change the
  state. Two states are observationally equivalent if no finite sequence of
  operations followed by an observation tells them apart. Genericity is a
  property that a specification *may or may not* have (`Ren_S`).
- **C-D2.** A total function `State → O` that is deterministic up to the choice
  of representative of a set, and **equivariant**: it commutes with every
  permutation of identities. Genericity is *part of the definition*. C-D2 also
  filters observations by principal (`vis_p`).
- **Agreement.** Observations have no side effects. Observations that a
  foundation accommodates must be generic. Both candidates end up there: D1 by
  the clause "accommodates exactly the generic specifications" (C-D1 §4.4), D2 by
  definition.
- **Disagreement.** The two place genericity differently:
  - Under D2, "list the nodes in creation order" is *not an observation at all*.
  - Under D1 it is an observation that C-D1 fails to accommodate (C-D1 §4.4 (i)).

  The practical outcome is the same. The bookkeeping differs: D2 *defines the
  failure away*, while D1 *records* it.
- **Prior art.** All VERIFIED, with the caveats noted:
  - Chandra & Harel 1980: genericity.
  - Goguen & Malcolm 2000: behavioural equality, where states are equal iff no
    visible experiment distinguishes them. Only the bibliographic details were
    verified.
  - Rutten 2000: bisimulation and the final coalgebra.
  - Reynolds 1983 and Mitchell 1986: representation independence. Bibliographic
    and abstract-level verification.
- **Current standing.** **Unresolved on the evidence.** This synthesis
  provisionally prefers D1's placement, on methodological grounds only: it keeps
  non-generic specifications expressible, so failures are recorded rather than
  defined away. That fits README's "negative results count".
  [Informal argument; a judgement, not a result] The read filter (`vis_p`) is
  dropped from stage-01's kernel K0, so read confidentiality is currently out of
  scope.

### 3.8 Operation

> **Gloss.** An operation is something that changes the system, such as "put
> this value under this key", and it either succeeds or fails cleanly. The big
> question is *who works out the change*: the foundation or the client.

- **C-D1.** A partial function `State × Input → State + Error`, where failure
  leaves the state unchanged. Observers are separate. **In the foundation:**
  operations are updates definable in the query logic Q, *evaluated by the core*
  (P4).
- **C-D2.** A partial function `State × Arg → (State × Ret) + Fail`, where the
  only non-determinism allowed is the choice of fresh identities. **In the
  foundation:** an operation is a *client procedure* that computes a ground
  delta and submits one commit (A1, §2.5).
- **Agreement.** Operations are partial functions with all-or-nothing failure.
- **Disagreement (the most consequential one).** The two disagree on who
  computes the transition.
  1. **D2: client computes.**
     - R1 X2 gives an instance: for *any* total computable f, the map operation
       `v := f(v)` satisfies all of D2's clauses A1–A8. So D2's operation clause
       reduces to the behavioural simulation that F-001 shows is vacuous.
       [Informal argument (counterexample); Lean targets R1-T3 and LT-12 are
       stated, not proved]
     - Rogue writers can also make transitions the specification does not allow
       (X2, the grow-only set).
  2. **D1: core computes.** This is non-vacuous, but D1 cannot express:
     - *choice* (R1 X14: repairing a spanning tree after an edge is removed);
     - *value-creating updates* without plug-ins (R1 X6, `bump`).

     [Informal argument (counterexample)]
  3. **Stage-01's proposal (§2.9, K5).** The core evaluates deltas defined by
     logic queries, and ground client deltas are the special case where the
     queries copy their parameters. Vacuity then becomes "explicit and opt-out,
     per operation". [Hypothesis]
- **Prior art.**
  - Hoare 1972 (VERIFIED): an operation must commute with the abstraction
    function.
  - Guttag 1977 (VERIFIED): operations plus axioms, independent of
    representation.
  - FoundationDB atomic operations (`foundationdb.md` §4, [SF]): conflict-free
    increments are possible only because the *store* computes them.
- **Current standing.** **Unresolved.** Neither candidate's definition survives
  review unchanged. The current proposal is the hybrid K0/K5 together with an
  operation-closure condition (H-003). Neither has been tested.

### 3.9 Valid state transition

> **Gloss.** A valid transition is a change the system is allowed to make: one
> that starts and ends in an acceptable state and is permitted by the rules.

- **C-D1.** A pair (s, s′) such that both are valid and `s′ = op(s, in)` for some
  *declared* operation and input.
- **C-D2.** A pair (σ, σ′) such that:
  - σ′ arises from σ by one commit;
  - every installed guard accepts (σ, σ′, principal);
  - `Alloc ⊆ Alloc′`.

  There is no reference to declared operations.
- **Agreement.** A transition is atomic and must land in a valid state.
- **Disagreement.** The two definitions close over different things.
  - **D1** closes over the *declared operations*, so only specified changes
    happen. Its validity check is state-only, so it **cannot enforce two-state
    constraints**. Stage-01 §2.11 gives the instance "a register may only
    increase": any set of state invariants that admits 1→2 also admits 2→1.
    [Informal argument (counterexample); Lean target LT-2]
  - **D2** closes over *whatever the guards admit*. It can enforce two-state
    constraints, and it adds *who* proposes the change. But admitted
    transitions need not be specified ones (R1 X2).
  - **Mathematical basis.** One definition takes the reflexive closure of the
    operation relation. The other takes the set of pairs that satisfy a
    two-state predicate. Neither contains the other.
- **Prior art.** Lynch & Vaandrager 1995 and Abadi & Lamport 1991 (both
  VERIFIED): the standard machinery for relating transition systems.
- **Current standing.** **Unresolved; a combination is proposed.** A transition
  is valid iff:
  - (a) it is admitted by reflective *transition* constraints that may mention
    the principal (D2; K6); and
  - (b) where the specification demands it, it is operation-closed (R1's A2⁺;
    H-003).

  [Hypothesis]

### 3.10 Invariant

> **Gloss.** An invariant is a rule that must always hold, such as "every node
> except the root has exactly one parent". The key question is whether the
> foundation *enforces* the rule against everyone, or merely trusts well-behaved
> code to keep it.

- **C-D1.** A predicate that holds in every state reachable from the initial
  state. A *declared* invariant is one the specification asserts; an *emergent*
  invariant is one that just happens to hold. Invariants concern single states
  only, and the core checks all installed invariants at commit.
- **C-D2.** A predicate preserved by every valid transition: if φ(σ) holds and
  (σ, σ′) is valid, then φ(σ′) holds. An *enforced* invariant holds whoever
  proposes the transition. A *maintained* invariant holds only for transitions
  issued by cooperating code. Guards can also be transition constraints.
- **Agreement.** Invariants must be checked by the core, not left to extension
  code. Both treat invariant enforcement as part of what makes accommodation
  non-trivial.
- **Disagreement.**
  1. **Reachability vs induction.**
     - D1's notion is a *reachable-state invariant*. D2's is an *inductive*
       invariant.
     - An inductive invariant that holds initially holds in every reachable
       state. That direction is machine-checked: `Spec.run_inv` and
       `Spec.reachable_inv` in `formal/lean/Quintessence/Spec.lean`.
     - The converse fails in general: a reachable-state invariant need not be
       inductive.
     - D1's notion is the *semantic target*. D2's is what a core can *check
       locally*.
  2. **Enforced vs maintained** (D2) vs **declared vs emergent** (D1). These are
     different axes. D2's axis is the one the reviews found decisive. R1 §5.1
     concludes that the need for an inspectable core comes from *enforcement
     against non-cooperating writers*, not from non-vacuity as such.
     [Informal argument]
  3. **Two-state invariants.** Only D2 has them. See §3.9 and stage-01 §2.11.
- **Prior art.** All VERIFIED:
  - Hoare 1972: representation invariants.
  - Johnson & Rosebrugh: sketches state invariants natively.
  - Bohannon, Pierce & Vaughan 2006: invariants (functional dependencies)
    determine which updates through views are well behaved. So invariants are
    load-bearing, not decoration.
- **Current standing.**
  - **Best supported:** D2's enforced/maintained distinction, with transition
    constraints included (R1 D3; stage-01 U12). [Informal argument]
  - **Proposed:** keep D1's reachable-state notion as the *specification*-level
    meaning, and D2's inductive and enforced notion as the *foundation*-level
    mechanism.
  - **Open and important:**
    - *Witnesses.* Stage-01 §2.7 D argues that a stored witness lets a
      first-order guard enforce invariants that first-order logic cannot
      otherwise express. Examples are a stored ranking for acyclicity, or a
      stored colouring for 3-colourability. The cost is giving up
      history-independent representation. See H-011 and the Rejected entry
      H-016.
    - *Composition.* Composed invariants can jointly block every transition
      (R1 X8). Whether a composition is satisfiable is undecidable in general
      (Trakhtenbrot: Known, UNVERIFIED (high)).

### 3.11 Persistence

> **Gloss.** "Persistence" is used for at least four different things: the data
> is still there next time; a thing keeps its identity; old versions remain
> available; committed changes survive a crash. These should not be confused.

- **C-D1.** Three senses:
  - (a) *state persistence*: the state survives between operations;
  - (b) *identity persistence*: a part that is not deleted keeps its identity;
  - (c) *version persistence*: past states remain accessible. C-D1 does not
    provide (c).
- **C-D2.** A property of an *implementation* relative to the abstract
  semantics. Once a commit is acknowledged, every later observation reflects a
  state reachable from it. Crashes neither undo it nor apply it partially. It is
  a refinement obligation, not a primitive.
- **Agreement.** Neither makes persistence a structural primitive of the
  foundation.
- **Disagreement.** No conflict; they define different things. D1 defines
  *logical* persistence inside the model. D2 defines *durability* of an
  implementation. `RESEARCH.md` already places crash consistency and recovery
  "as properties added to the abstract model" in a later stage.
- **Prior art.**
  - Driscoll, Sarnak, Sleator & Tarjan 1989 (VERIFIED): version persistence for
    linked structures at O(1) amortised overhead (bounded in-degree).
  - ARIES 1992 (VERIFIED, bibliographic): log as the source of truth.
  - FoundationDB commit durability (`foundationdb.md` §8, [SF]).
  - Abadi & Lamport (VERIFIED): retained history can be necessary for proofs.
- **Current standing.** **Agreed, once disambiguated.** Use four named senses:
  state, identity, version and durability persistence. Version persistence is
  derivable from transition constraints at O(history) storage (C-D2 §7.1(6);
  stage-01 §2.11). [Informal argument] Durability is out of scope for Stage 0–1.

### 3.12 Composition

> **Gloss.** Composition is putting two structures side by side, or connecting
> them, so that each still works and the connections are respected.

- **C-D1.** Forming a structure from components so that:
  - (i) each component's invariants still hold;
  - (ii) each component's observations are unaffected by operations that don't
    touch it (the *frame property*);
  - (iii) cross-component invariants can be stated and enforced.

  The mechanism is namespaced extensions with export/import and acyclic imports.
- **C-D2.** Three operations:
  - (a) structural: disjoint union of vocabularies, plus cross-facts;
  - (b) conjunction of guard sets;
  - (c) composition of transitions: sequential (not atomic), or merging deltas
    (atomic when defined).
- **Agreement.**
  - Disjoint vocabularies do not interfere: D1 G6 / T6; D2 T5. Both are informal
    or stated targets, not machine-checked.
  - Cross-invariants live in a third component.
  - **Installing a constraint over someone else's vocabulary is an exercise of
    authority ("veto").** The two candidates found this independently (stage-01
    U20).
- **Disagreement.** D1 defines composition by the properties it must have. D2
  defines it as a construction. Neither definition includes **liveness** or
  **context**:
  - R1 X7: installing a bridge extension makes a previously accommodated tree
    no longer accommodated. This affects both candidates.
  - R1 X8: two invariants, each consistent on its own, freeze the touched
    extension (D1) or the whole store (D2).
  - R1 X14: composing two deterministic specifications can yield a
    non-deterministic one (D1 fails).
  - R1 X17: cascades need a third extension under D1's acyclic imports.

  [Informal argument (counterexamples)]
- **Prior art.**
  - Accommodation₀ composes transitively: `Accommodation₀.comp`,
    machine-checked. This is *vertical* composition (layering), not the
    side-by-side composition discussed here.
  - Spivak 2012 (arXiv VERIFIED): data migration along schema morphisms
    composes functorially.
  - CALM (VERIFIED): non-monotone operations need coordination in distributed
    settings.
- **Current standing.** **Unresolved.** The best-supported claim is negative:
  accommodation is **not** a property of (foundation, structure) alone. It must be
  indexed by the installed context, and composition theorems need a "no veto"
  side condition (H-004). Composition is "safe but not live" (C-D2 §7.4).
  R1 argues this is inherent. [Informal argument]

### 3.13 Information loss

> **Gloss.** Information is lost when two situations that should be told apart
> end up looking the same.

- **C-D1.** A map `r : States_S → States_T` loses information if it is not
  injective on valid states, modulo admissible re-presentations. *Behavioural*
  loss: some observation of S cannot be recovered from T's observations. C-D1's
  accommodation clause A2 strengthens no-loss to a **bijection**, which also
  forbids spurious representation states.
- **C-D2.** `f : X → Y` loses information about ≈ if it identifies two states
  that are not ≈-equivalent. A representation is lossless iff `α(rep(s)) ≈ s`.
  The abstraction α may be many-to-one.
- **Agreement.** No loss means injectivity modulo the relevant equivalence.
- **Disagreement.** The disagreement is about D1's extra *surjectivity onto
  representations* (bijection), not about the definition of loss. R1 X4 shows
  the bijection is too strong:
  - it forces history-independent representation;
  - it contradicts D1's own §6.4.

  [Informal argument (counterexample)]
- **Prior art.** All VERIFIED:
  - Hull 1986: injectivity alone ("absolute dominance") is nearly trivial. A
    meaningful notion requires the encoding to be query-definable or generic.
  - Hoare 1972: many-to-one abstraction.
  - He, Hoare & Sanders 1986: abstraction functions are incomplete; relations
    and both simulation directions are needed.
- **Current standing.** **Best supported:**
  - D2's form: no loss iff the abstraction recovers the source up to ≈;
  - plus R1's repair to D1: every observation of the representation factors
    through α.

  [Hypothesis (R1 X4 repair)] Hull's lesson stands regardless: **no-loss is
  necessary, never sufficient**.

### 3.14 Structure vs semantics

> **Gloss.** The foundation can promise that the *shape* and the *rules* are
> respected. It cannot promise that a field called "price" really holds a price.
> Where exactly that line falls is the question.

- **C-D1.** Structure is what is invariant under admissible renaming and is
  enforced by the system. Semantics is the users' interpretation of atoms and
  relations. Declared invariants are "a slice of semantics promoted into
  structure", so **the line is a design choice, not a fact**.
- **C-D2.** Structure is what the foundation can store, see (in L) and enforce.
  Semantics is the abstraction α together with human meaning. A foundation can
  guarantee *structural* accommodation only.
- **Agreement.** The foundation owns structure. Meaning lies outside its
  authority. Faulty extension code can produce valid but wrong states, and no
  foundation can detect that (C-D2 §7.3).
- **Disagreement.** Is the line a choice (D1) or fixed by the foundation's
  logic (D2)? The mathematical basis is the same as in §3.3: the line moves
  whenever the logic L or the builtin signature Β changes. Atom contents are a
  concrete case. D2 classifies them as semantics, and that is exactly the gap
  R1 X3 exploits.
- **Prior art.** No VERIFIED source settles this. Institutions (Goguen &
  Burstall, VERIFIED) give the vocabulary: what a logic can say is relative to
  its signature.
- **Current standing.** **Unresolved.** Stage-01 parameterises the foundation
  by (L, Β), and in that sense D1 is right: the boundary is relative to a
  parameter. D2 is right that, *once the parameter is fixed*, the boundary is
  determined. [Informal argument]

### 3.15 Accommodation (the definition all the others serve)

> **Gloss.** "Structure S is accommodated by foundation F" is meant to say that S
> can be built on F faithfully: same behaviour, same identities, same rules
> enforced, at reasonable cost, and *without cheating*. Cheating means storing S
> as an opaque blob and running arbitrary code on it.

- **Established (machine-checked, F-001).** The baseline `Accommodation₀` is a
  standard functional simulation. It is **vacuous** over a host whose operations
  are arbitrary functions (`blob_accommodates`). Every meaningful accommodation
  claim must therefore be relative to restricted permitted mechanisms.
- **C-D1 (A1–A8).** Its anti-blob mechanism is *definability*: entities and
  relationships must be logic-definable in the representation. The other
  clauses are a bijection (A2), bisimulation of operations (A3), core-enforced
  invariants (A5), identity persistence (A6) and locality in relationship
  memberships (A7).
- **C-D2 (A0–A8).** Its anti-blob mechanism is *bounded-degree decomposition*
  (A5). The other clauses are refinement including failure (A1), enforcement
  against non-cooperating writers (A2), stable identity (A3), native
  observability (A4) and delta proportionality (A6).
- **Agreement.** Both require refinement including failure, identity
  persistence, core-enforced invariants and locality. Both concede that the
  result depends on an honest declaration of granularity (C-D1 F4; C-D2 §3.4).
- **Disagreement.** The anti-blob mechanism (definability vs bounded degree) and
  the unit of locality. R1 finds:
  - both are *presentation-dependent* (X1 for D2, X16 for D1);
  - both are *context-dependent* (X7);
  - the real reason neither is vacuous is that "PTIME is not everything" (X12),
    not that interpreters are excluded.

  [Informal argument]
- **Current standing.** **Unresolved.** `RESEARCH.md` (Direction log) already
  retargets Stage 1 to A(F, M, Ctx, S), with a two-sided theorem schema. The
  candidate fix for presentation-dependence is bit-level, reference-relative
  locality (H-002).

### 3.16 Summary table

| Concept | Agreed? | Best supported now | Decisive evidence | Evidence class |
|---|---|---|---|---|
| Information | Yes | Partition relative to a named ≈ | — | Definition |
| Data | Yes (definition); No (atom contents) | Unresolved: fact-level vs bit-level | R1 X3 | Informal |
| Structure | Partly | Two notions: invariance (D1) and L-visible (D2) | CFI (UNVERIFIED) | Definition (proposed) |
| Identity | Mostly | Nominal, equality-only, monotone freshness (D2) | R1 X5 | Informal (counterexample) |
| Relationship | Mostly | D1's stored/derived distinction and change unit, D2's reflective heads | R1 X1 | Informal (counterexample) |
| State | Partly | Abstract (D1) vs representation (D2); many-to-one α | R1 X4; Abadi–Lamport | Informal + VERIFIED prior art |
| Observation | Outcome agreed | Unresolved where genericity is placed (synthesis leans D1) | — | Judgement |
| Operation | No | Unresolved; K5 hybrid proposed | R1 X2, X6, X14 | Informal (counterexamples) |
| Valid transition | No | Unresolved; transition constraints + operation closure proposed | stage-01 §2.11; R1 X2 | Informal |
| Invariant | Partly | Enforced/maintained distinction + transition constraints (D2) | stage-01 §2.11; R1 §5.1 | Informal; `reachable_inv` MC |
| Persistence | Yes, once disambiguated | Four named senses | — | Definition |
| Composition | Partly | Negative: context-indexed, not live | R1 X7, X8 | Informal (counterexamples) |
| Information loss | Mostly | Many-to-one α + factorisation (not a bijection) | R1 X4; Hull | Informal + VERIFIED prior art |
| Structure vs semantics | Partly | Unresolved; parameter-relative | — | Informal |
| Accommodation | No | Unresolved; A(F, M, Ctx, S) | F-001 (MC); R1 | MC + informal |

---

## 4. Assumptions in force

These are assumed by both candidates unless noted. All are **Assumptions**:
they are stated boundaries, not results.

- Finite states. Infinite, lazy and co-inductive states are excluded (R1 C9).
- Closed world: an absent fact is false. NULL and "unknown" need encoding.
- A fixed, closed family of atom sorts. Collations, hashes and floats would need
  a foundation change (C7 in stage-01 §3.2).
- Execution model: serial in C-D1; linearizable commits with optimistic
  concurrency and no liveness guarantee in C-D2.
- No clock. Time must be supplied as input.
- Principals are authenticated outside the foundation (C-D2 only).
- The specification's granularity declaration (C-D1 `Ent_S`; C-D2 `Elem`) is
  honest. R1 X1 and X16 show this assumption is load-bearing.
- Distribution, replication and consensus are out of scope (`README.md`).

## 5. Candidate constructions (summary only)

| | C-D1 (observational) | C-D2 (constructive) | K0 (stage-01 proposal) |
|---|---|---|---|
| Carrier | finite sorted fact set; static signature | finite fact set + `Alloc`; relation symbols are identities | fact set + `Alloc`, reflective |
| Identity | `Id`, equality only; fresh = ∉ active domain | `I`, equality only; fresh = ∉ `Alloc` | generic sort; fresh = ∉ `Alloc` |
| Logic | FO + LFP + counting (FPC) | stratified Datalog¬ + aggregation + ordered atoms + non-recursive `Int ±` | parameter L (default FPC) and builtins Β (default `=`) |
| Transitions | core-evaluated, logic-defined updates; loop-free sequences | client ground delta + read assertions + guards | core-evaluated, logic-defined deltas; ground deltas as a special case |
| Invariants | single-state, static | state, transition and authority guards, reflective | reflective transition constraints |
| Authority | what may write (export-only) | who may write (principals, grants) | principal input + grants as data |
| Status | not frozen; defects X4, X5, X6, X10, X13, X14 | not frozen; defects X1, X2, X3, X8, X9 | proposal; independence is a **Conjecture** |

Details: the candidate files and `stage-01-reduction.md` §5. The README and
`RESEARCH.md` record that no candidate is ready to freeze.

## 6. Prior art (what it contributes to Stage 0)

These points rely only on VERIFIED entries in `research/prior-art/`.

- **Encoding-level universality is trivial.** Hull's absolute dominance
  (§1.6). The informal Gödel/Church–Turing argument (§8.1) carries no citation of
  its own. F-001 restates the point inside this project's formal model.
- **The operation language bounds expressiveness, not the carrier.** Aho &
  Ullman 1979: transitive closure is not first-order (bibliographic VERIFIED;
  the content claim comes from secondary sources). Paredaens & Van Gucht 1992:
  nesting does not add power.
- **Updates through views are ambiguous without a chosen complement or
  policy.** Bancilhon & Spyratos 1981; Gottlob, Paolini & Zicari 1988; lens laws
  in Foster et al. 2007.
- **Identity has at least three formal notions** (§2.6, §5.2, §5.5).
- **Immutability has a proven cost in one model.** Pippenger 1997.
- **Unavoidable lower bounds.** Cell-probe bounds: Fredman & Saks 1989;
  Pătraşcu & Demaine 2006.
- **FoundationDB** shows that a small ordered key-value core with serializable
  transactions can host several models in practice ([SF]). It does not
  establish minimality or universality, and it leaves invariants cooperative,
  not enforced (`foundationdb.md` §13–14, [IA]).

The candidates and reviews also lean on results that the prior-art files have
**not** verified. All are marked UNVERIFIED:

- Immerman–Vardi and Fagin (listed UNVERIFIED (high) in §1.4);
- Cai–Fürer–Immerman;
- Trakhtenbrot;
- Blass–Gurevich–Kozen;
- Gurevich–Shelah;
- Kolaitis;
- the DynFO reachability result;
- Grohe.

**Several of the disagreements above rest on them, so they are verification
priorities** (see §15).

## 7. Mathematical reasoning (Stage 0 core)

1. **Why behaviour alone is not enough.** F-001 (machine-checked): under
   `Accommodation₀`, the `Blob` host accommodates every `Spec`. Both discovery
   agents reached the same conclusion informally (C-D1 F1; C-D2 headline 6).
2. **What fills the gap.** Every proposal so far adds one or more of:
   - (i) restrictions on *who computes* transitions (C-D1; H-003);
   - (ii) core *inspection* and enforcement of invariants (both candidates;
     H-001);
   - (iii) *locality or cost* bounds (C-D1 A7, C-D2 A5/A6; R1 clause L, H-002).

   R1 argues that (iii) alone suffices for non-vacuity, and that (ii) is forced
   only by *enforcement against non-cooperating writers*. This is why H-001 was
   weakened. [Informal argument]
3. **Why the accommodation relation needs more arguments.**
   - F-001 forces the permitted mechanisms M (machine-checked premise; the
     corollary is informal).
   - R1 X7 forces the installed context Ctx (informal counterexample).
   - R1 X1 and X16 show the result depends on how S is *presented*. Either the
     presentation becomes an argument too, or locality must be measured against
     something presentation-independent (H-002).

## 8. Lean specifications

Existing, candidate-neutral (`formal/lean/Quintessence/`):

- `Spec`: a deterministic, partial state-transition system with observations and
  an invariant.
- `Accommodation₀`: functional simulation (`opMap`, `obsMap`, `dec`, relation
  `R`).
- `Blob`: the unrestricted host.

Stated targets (statements only, **none proved**):

- C-D1 T1–T14;
- C-D2 T1–T14;
- R1-T1 to R1-T3;
- stage-01 LT-1 to LT-15.

The smallest targets that pin down claims in this document are:

- LT-1: single-fact commits cannot carry out a tree move;
- LT-2: state invariants cannot enforce transition constraints;
- LT-10: acyclicity iff a ranking exists;
- R1-T2: identity reuse in C-D1;
- R1-T3 / LT-12: operation vacuity of client-computed deltas.

## 9. Machine-checked results

These are the **only** machine-checked results in the project. All are in
`formal/lean/Quintessence/`, and `formal/lean/Audit.lean` runs `#print axioms`
on each one.

| Result | File | What it says |
|---|---|---|
| `blob_accommodates` (F-001) | `Vacuity.lean` | The unrestricted host `Accommodation₀`-accommodates every `Spec`. F-001 reports **no axioms**. |
| `Accommodation₀.run_rel` | `Accommodation.lean` | Related states stay related along any operation sequence, and runs fail in the same places. |
| `Accommodation₀.observe_after_run` | `Accommodation.lean` | Decoded observations agree after any run. |
| `Accommodation₀.run_fail_iff` | `Accommodation.lean` | The source run fails iff the translated host run fails. |
| `Accommodation₀.comp` | `Accommodation.lean` | Accommodation composes (layering). |
| `Accommodation₀.refl` | `Accommodation.lean` | Every structure accommodates itself. |
| `Spec.run_inv`, `Spec.reachable_inv` | `Spec.lean` | An inductive invariant holds along runs and in every reachable state. |

**Caveats.**

- This synthesis agent did not re-run Lean or the audit. The axiom status of the
  non-F-001 theorems is as recorded in `Audit.lean`'s output, which this agent
  has not seen.
- These results concern the **baseline framework**, not any candidate
  foundation. No property of C-D1, C-D2 or K0 is machine-checked.

## 10. Counterexamples

All counterexamples are in `research/counterexamples/R1-adversarial-review.md`
(X1–X18) and `stage-01-reduction.md` (§2.7 D, §2.10, §2.11, §2.20). All are
**informal**: explicit instances written in prose, not machine-checked. The
claims they refute are recorded as Rejected hypotheses H-013 to H-019 (§13.3).

## 11. Alternatives considered

- **Pure behavioural/coalgebraic foundation.** Abandoned by D1 (F1) and
  confirmed vacuous by F-001.
- **Ordered byte map (FoundationDB style) as the substrate.** C-D2 §2.1 argues
  it is inter-encodable with fact sets at O(1) overhead, so the choice is one of
  *cost metric* rather than expressiveness. [Informal argument] R1 §5.1 suggests
  that an ordered byte map *without* a guard language, combined with clause L,
  might already be non-vacuous. That is H-001's own refutation condition, and it
  is untested.
- **Path maps.** Rejected by C-D2: identity becomes positional, and a subtree
  move changes every descendant's identity. [Informal argument (counterexample)]
- **Record heap as the base.** C-D2: it mints spurious row identities for
  set-semantic relations. [Informal argument]
- **Several foundations vs one.** Stage-01 §5.5 proposes "one carrier, three
  complementary components", with a possible fourth (coordination). This is
  H-005.

## 12. Experiments

None run. No experimental results exist.

## 13. Findings and evidence inventory

### 13.1 Established (machine-checked)

- **F-001.** `Accommodation₀` is vacuous over an unrestricted host.
- **Baseline framework.** `Accommodation₀` preserves failure behaviour and every
  reachable observation, is reflexive, and composes. Inductive invariants hold
  in reachable states.

Nothing else in the project is machine-checked.

### 13.2 Informal: arguments, conjectures, hypotheses (not established)

| Claim | Source | Class |
|---|---|---|
| A purely observational foundation is vacuous (prose version of F-001) | C-D1 F1 | Informal argument (consistent with MC F-001) |
| The four substrates inter-encode at O(1) per element | C-D2 §2.1 | Informal argument |
| Sufficiency theorems P(S) → A(F, S) for C-D1 and C-D2 | C-D1 §6.3; C-D2 §6.3 | Conjecture; both authors and R1 call them near-tautological |
| Relative minimality of C-D1 primitives; irredundancy of C-D2 primitives | C-D1 §6.2; C-D2 §6.2 | Conjecture / Hypothesis |
| D2's operation clause is F-001-vacuous | R1 X2; stage-01 §4.3 | Informal argument (counterexample); targets LT-12 and R1-T3 not proved |
| Atomic multi-fact commit is irreducible under enforcement plus identity-preserving move | stage-01 §2.20 | Informal argument (counterexample); target LT-1 |
| Transition constraints are irreducible | stage-01 §2.11 | Informal argument (counterexample); target LT-2 |
| Accommodation must be context-indexed | R1 X7 | Informal argument (counterexample) |
| Both accommodation definitions are presentation-dependent | R1 X1, X16 | Informal argument (counterexample) |
| The candidates' convergence is largely an artefact | R1 §5.1; H-001 update | Informal argument |
| H-001 (weakened) | `hypotheses/H-001` | Hypothesis, Active |
| K0 subsumes both candidates' transitions | stage-01 §5.2 | Informal argument; target LT-15 |
| K0 independence | stage-01 §5.3 | Conjecture (H-006) |
| New hypotheses from the reviews | this stage | H-002 to H-012 |
| CFI, Immerman–Vardi, Trakhtenbrot and the other boundaries | various | Known (UNVERIFIED) |

### 13.3 Refuted (Disproven claims, by informal counterexample)

These are recorded as Rejected entries in `research/hypotheses/`.

| Entry | Refuted claim | Refuted by |
|---|---|---|
| H-013 | C-D1 "semantic strengthening (ordered case)": with a definable order, polynomial-time generic local operations are accommodated | R1 X6 (`bump` on an Int-labelled tree) |
| H-014 | C-D1: operation guards are derivable from invariants | stage-01 §2.10 |
| H-015 | C-D2 headline 3, general form: order on keys is derivable through linked facts | stage-01 §2.4 (value-intrinsic orders) |
| H-016 | C-D2 §5.6/§6.4: an NP-hard invariant (3-colourability) cannot be *enforced* unless P = NP | stage-01 §2.7 D (stored witness + first-order guard) |
| H-017 | Constructions over disjoint vocabularies always remain accommodated when others are installed (C-D2 A7 as worded; C-D1 composition) | R1 X7, X8 |
| H-018 | C-D1: identities are never misattributed (G3/G5 with active-domain freshness), once clients retain handles | R1 X5 |
| H-019 | C-D1: its history-relation workaround (§6.4) is compatible with its own A2 | R1 X4 |

The original wording of H-001 ("forces") is **weakened, not rejected**. See the
H-001 file.

## 14. Limitations of this stage

- **Common origin.** Every agent is from the same model family, and the
  orchestrator briefed them all and chose the visible set. "Independent"
  agreement between D1 and D2 is weak evidence (methodology §4; R1 §5.1).
- **Relational visible set.** The four visible structures (map, table, tree,
  graph) are all relational. None of the definitions has been tested on time,
  concurrency semantics, mergeable state, lazy state, content addressing or
  probabilistic observation.
- **Nothing about candidates is machine-checked.** Every counterexample that
  moved a definition in §3 is prose.
- **Unverified citations matter.** Several pivotal boundaries rely on citations
  the prior-art files have not verified (CFI, Immerman–Vardi, Trakhtenbrot,
  Fagin).
- **No candidate faced withheld material.** No candidate has been tested
  against withheld or blind-invented structures.

## 15. Unresolved questions

1. Is accounting done at the fact level or the bit level? Does a
   reference-relative bit-level locality (clause L) work, and is it
   presentation-robust? (§3.2, §3.15; H-002)
2. Must representations be history-independent (Rq-INJ)? This decides whether
   stored witnesses are legitimate. (§3.6, §3.10)
3. Who computes transitions, and how is operation-level vacuity excluded without
   losing choice and value-creating updates? (§3.8; H-003)
4. How is accommodation indexed by context, and what side conditions make
   composition stable? (§3.12; H-004)
5. Where does genericity belong: in the definition of observation, or as a
   property of specifications? (§3.7)
6. Does one nominal identity sort suffice for constructive and observational
   identity? (§3.4)
7. What is the exact expressive relationship between C-D1's Q and C-D2's L? Is
   `dist` definable in L? (stage-01 §7.1)
8. Is "structure" invariance or definability? Should the foundation be a triple
   with the logic as a parameter? (§3.3; H-005)
9. Verification priorities for prior art: Cai–Fürer–Immerman, Immerman–Vardi,
   Fagin, Trakhtenbrot, Blass–Gurevich–Kozen, Kolaitis.

## 16. Criteria for proceeding

`RESEARCH.md` sets the Stage 0 exit criterion: "at least two candidates written
down with explicit primitives, permitted mechanisms and an accommodation
relation, plus prior art detailed enough to place them".

**Assessment.** The criterion is met in letter but only partly in substance.
[Informal argument]

- **Met:**
  - two candidates, with primitives and accommodation relations;
  - prior art that places them.
- **Partly met:** permitted mechanisms. C-D1 states them fully (§2.6). C-D2
  states them for the core, but leaves the client procedure τ unrestricted.
  That is exactly the gap R1 X2 exploits.

**Recommended before Stage 1 formalisation begins.** These are recommendations,
not changes to `RESEARCH.md`:

1. Adopt the four-way disambiguation of persistence (§3.11). Adopt the
   reachable/inductive and enforced/maintained distinctions for invariants
   (§3.10).
2. Record explicit decisions on Rq-INJ (§3.6) and on fact-level vs bit-level
   accounting (§3.2). Each decision should be labelled an *engineering decision*
   or a *definition*, not presented as a result.
3. Prove the small Lean targets LT-1, LT-2, LT-10, R1-T2 and R1-T3. This would
   turn the most load-bearing counterexamples in §3 from prose into
   machine-checked results.
4. Verify the UNVERIFIED citations in §15 item 9.
