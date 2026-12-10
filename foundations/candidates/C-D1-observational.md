> **Status (2026-12-10):** Candidate under investigation, **not frozen**. It has known defects, recorded in `research/counterexamples/R1-adversarial-review.md` and `research/stages/stage-01-reduction.md`. This file is kept as written. Repairs belong in a new candidate version.

# C-D1: Observational / Behavioural Candidate Foundation

Discovery agent: D1. Starting framing: behavioural/observational (structures as state-transition systems with observations).
Status: candidate, unreviewed. Worked examples limited to: (1) finite key-value map, (2) finite relation/table with schema, (3) rooted ordered labelled tree, (4) directed labelled graph.

## 0. Classification tags and headline findings

Every claim below carries a tag:

| Tag | Meaning |
|---|---|
| [Def] | Definition (stipulated; can be contested but not "wrong") |
| [Assum] | Assumption (taken without justification; a stated boundary) |
| [Hyp] | Hypothesis (believed, testable, not yet argued in detail) |
| [Conj] | Conjecture (precise statement, believed, unproved) |
| [Inf] | Informal argument (reasoning offered, not a proof) |
| [Known] | Result I believe is established in the literature. Citations given only where I am confident; otherwise marked UNVERIFIED |
| [CEx] | Counterexample / negative result |
| [Open] | Unresolved question |

Headline findings:

- **F1 [Inf, negative about the framing].** A *purely* observational foundation, where an extension supplies an arbitrary state set X and arbitrary functions `X x In -> X + Err` and `X x In -> Out`, accommodates everything trivially. Every structure is a coalgebra over Set, and so is the "opaque blob plus external interpreter" encoding. The framing therefore can't serve as the foundation itself. It does work as the **accommodation criterion** (refinement/bisimulation). The foundation has to **own and inspect the carrier and the mechanisms** by which transitions and observations are computed. I kept the behavioural framing for *what accommodation means* and abandoned it for *what the core stores*. Section 1.4 records why.
- **F2 [Inf].** Once the core owns the carrier and restricts the mechanisms, the smallest candidate I could construct converges on a finite relational structure with identities, a fixpoint-plus-counting query logic, and atomic guarded set-updates with fresh-identity invention. The behavioural content that remains is encapsulation (extensions export only operations and observations) and the accommodation relation (definable bisimulation).
- **F3 [CEx, imported].** If the core's mechanisms are representation-independent (generic), then on unordered structures such as graphs there are polynomial-time, representation-independent observations that no candidate of this shape can express (Section 6.4). Fixing this by adding an order on identities breaks representation independence. I don't think this trade-off is an artefact of C-D1. I think it is intrinsic.
- **F4 [Inf, negative].** No syntactic accommodation definition fully blocks trivial encodings. A dishonest specification can always declare the whole structure to be "one atomic value". Accommodation is only meaningful *relative to a declared granularity* (Section 3.4).

---

## 1. First-principles working definitions

### 1.1 Base notions

- **Information [Def].** Relative to a set of possible situations Ω, a piece of information is a partition (or equivalence relation) on Ω: it tells you which class you are in. One piece of information refines another if its partition is finer. *Contestable:* this is the "distinguishability" notion (in the spirit of Shannon and Hartley, without probabilities). It ignores meaning, cost of extraction and uncertainty measures. I use it because it makes "information loss" precise.
- **Data [Def].** A finite, concrete, inspectable configuration of symbols (here, a finite set of facts over a finite vocabulary) together with a fixed convention for reading it. Data *carries* information. The information is the partition on Ω induced by "which data is present".
- **Structure [Def].** The family of relationships among the constituents of data that are *preserved by the operations considered meaningful*. Formally: a structure is a pair (state space, a group or monoid of admissible re-presentations under which everything meaningful is invariant). A structure is what survives admissible renaming. *Contestable:* some traditions call the stored layout "the structure". This document deliberately does not.
- **Identity [Def].** A constituent has identity if the structure can (a) distinguish it from every other co-present constituent even when all their *data* attributes coincide, and (b) track it as "the same" across state transitions. Two flavours:
  - *value identity*: identity determined by attribute data (a map key, a set-semantics tuple);
  - *referential identity*: identity independent of attribute data (a tree node, a graph edge in a multigraph).
  *Contestable:* whether identity can be observed directly (as a printable handle) or only through equality tests. C-D1 chooses equality-only (Section 2).
- **Relationship [Def].** A relation (a set of tuples) among identified constituents or values that holds in a state. A relationship is *structural* if it is part of the state, and *derived* if it is computed from the state (for example, reachability).
- **State [Def].** A complete description of everything that can affect any future observation, given any future sequence of operations. Behaviourally, a state is identified only up to observational equivalence. Representationally, it is a specific configuration. The gap between the two is where information loss and trivial encodings live.
- **Observation [Def].** A function from (state, input) to an output value. It must not change the state. Two states are *observationally equivalent* if no finite sequence of operations followed by an observation distinguishes them.
- **Operation [Def].** A partial function `State x Input -> State + Error`. *Failure semantics [Def]:* an operation that fails returns an error label, and the state is unchanged (atomicity). *Contestable:* some systems have partial-effect failures. These can be modelled as successful operations that report an error observation (Section 7).
- **Valid state [Def].** A state that satisfies the structure's declared invariants.
- **Valid state transition [Def].** A pair (s, s') with s, s' valid and s' = op(s, in) for some declared operation and input.
- **Invariant [Def].** A predicate on states that holds in every state reachable from the initial state by valid transitions. *Declared invariant:* one that the structure's specification asserts and the system must enforce. *Emergent invariant:* one that happens to hold.
- **Persistence [Def].** (a) *State persistence:* the state survives between operations. This is the minimal notion and is all C-D1 provides. (b) *Identity persistence:* an identified constituent that is not deleted keeps its identity across transitions. (c) *Version persistence:* past states stay accessible. C-D1 does **not** provide (c) as a primitive [Open, Section 7].
- **Composition [Def].** Forming a structure from components so that (i) each component's invariants still hold, (ii) each component's observations are unaffected by operations that don't touch it (frame property), and (iii) cross-component invariants can be stated and enforced.
- **Information loss [Def].** A map `r : States_S -> States_T` loses information if it is not injective on valid states modulo the admissible re-presentations of S. Equivalently, the partition it induces is coarser than S's observational-equivalence partition. *Behavioural information loss:* some S-observation can't be recovered from T's observations.
- **Structure vs semantics [Def, contestable].** *Structure* is what is invariant under admissible renaming and is enforced by the system: the shape, identities, relationships and invariants. *Semantics* is the interpretation assigned to atoms and relations by users: that `Label = "p"` means a paragraph, or that an edge means "follows". The foundation owns structure. Semantics is outside the authority boundary except where the foundation enforces it as an invariant. *Contestable* because declared invariants are a slice of semantics that has been promoted into structure. The line is a design choice, not a fact.

### 1.2 Behavioural specification of a structure

**[Def] Behavioural specification.** A structure specification S consists of:

- `X_S`: a set of abstract states, and `x0 ∈ X_S`: an initial state;
- `I_S ⊆ X_S`: the declared invariant (valid states);
- `Mut_S`: a finite set of mutators, `m : X_S x In_m -> X_S + Err_m`;
- `Obs_S`: a finite set of observers, `o : X_S x In_o -> Out_o`;
- `Ent_S`: a *granularity declaration*. For each state x: a finite set of entities `ent(x)` partitioned into entity sorts, a finite set of atomic values `val(x)` drawn from declared atomic value sorts, and a finite set of named relationships `rel_r(x)` over entities and values. Granularity is what S declares to be the indivisible parts.
- `Ren_S`: the admissible re-presentations, meaning bijections of referential-identity entities. S is *generic* if every mutator and observer commutes with Ren_S.

A specification without `Ent_S` is the pure coalgebraic view: `X -> Π_o (In_o -> Out_o) x Π_m (In_m -> X + Err_m)`, a coalgebra of a polynomial functor. [Known] Coalgebras of such functors and their bisimulations are standard (Rutten, *Universal coalgebra: a theory of systems*, TCS 2000).

### 1.3 Behavioural equivalence

**[Def].** States x, y of S are *bisimilar* if they give equal outputs for every observer and input, and for every mutator and input either both fail with the same error, or both succeed and the successors are bisimilar. For finite-branching deterministic systems this coincides with trace equivalence [Inf].

### 1.4 Why the pure framing fails as a foundation (F1)

**[Inf].** Take any S. Let the "foundation" accept any extension `(X, x0, mut, obs)` with X an arbitrary set and mut, obs arbitrary functions. Then S is accommodated by itself. So is the encoding X = ℕ (Gödel numbers) with mut and obs computed by an arbitrary external interpreter. The foundation adds no guarantee, so every guarantee comes from the extension. The final coalgebra makes the point sharper: every structure maps into it, preserving all observable behaviour, yet nothing about identity, relationships or invariants is visible in it as stored data. **Conclusion [Inf]:** for accommodation to carry meaning beyond encoding, the foundation must:

1. own the carrier, so that the core can inspect states;
2. own the computational mechanism, so that transitions and observations are *expressed in core terms*, not delegated;
3. carry identity and relationships *explicitly* in the carrier, not only as behaviour.

This moves the design away from the starting framing. What survives is: (a) accommodation = bisimulation through a *definable* interpretation, and (b) encapsulation, meaning an extension is characterised by its exported operations and observations, and two extensions with bisimilar interfaces are interchangeable.

---

## 2. Candidate foundation C-D1

### 2.1 Primitive structures

**P1. Value universe [Def].** `U = Id ⊎ Atom ⊎ Num`.

- `Id`: a countably infinite set of identities. Supported operations: **equality only**, plus fresh allocation, which only the core does. Not ordered, not printable as data, not forgeable by extensions.
- `Atom`: a fixed finite family of atomic sorts (for example bool, string, integer). Supported: equality within a sort. No other atom operations are primitive. See P7 for the optional, dangerous extension.
- `Num`: natural numbers, used **only** as outputs of counting, with order and addition up to the size of the current state. These are the standard "number sort" of counting logics.

**P2. Finite relational state [Def].** A *signature* Σ is a finite set of relation symbols, each with an arity and a sort for each column (`Id` or an atom sort). A *state* over Σ is a finite set of well-sorted ground facts `R(u1..uk)`. Its *active domain* is the set of values occurring in it. States are compared up to renaming of Ids (bijections of Id that fix Atom and Num).

**P3. Query logic Q [Def].** First-order logic over Σ, extended with:

- (a) least (or inflationary) fixpoint over relations: LFP;
- (b) counting terms `#x.φ` with values in Num, plus `≤` and `+` on Num.

This is essentially "fixed-point logic with counting" (FPC). Its semantics is evaluated over the active domain. All Q-queries are **generic**: renaming Ids commutes with evaluation. [Known] FPC evaluation takes polynomial time in the state size for a fixed query.

**P4. Guarded atomic transaction with identity invention [Def].** A primitive update u is a tuple `(params, guard, del, ins, new)`:

- `params`: the input, which is itself a small finite structure over a parameter signature Π. This lets inputs be structured (for example, a subtree to insert) [Def].
- `guard`: a Q-sentence over Σ ∪ Π.
- `new`: a finite list of *invention clauses* `ν_j : (z_j ← q_j(x̄))`. For each tuple t in the result of Q-query `q_j`, the core allocates one fresh `z_j(t) ∈ Id` not in the active domain. At most polynomially many ids are allocated per step.
- `del`: for each R ∈ Σ, a Q-query `D_R(x̄)` over the pre-state.
- `ins`: for each R ∈ Σ, a Q-query `I_R(x̄)` over pre-state ∪ params ∪ invented ids.

Semantics: `R' = (R \ D_R(s)) ∪ I_R(s)`, evaluated *simultaneously* on the pre-state.

An **operation** is a finite, loop-free sequence `u1; ...; un` of primitive updates, executed atomically. Intermediate states are private to the operation.

**P5. Core-enforced invariants [Def].** Each extension declares a finite set Inv of Q-sentences. **Commit rule:** an operation either

- succeeds: every guard holds at its step, and the final state satisfies *all* invariants of *all* installed extensions whose symbols are touched. The new state is installed. Or
- fails with an error label: the guard's label, or `inv-violation(name)`. The state is unchanged.

**P6. Extension module and composition [Def].** An extension is `E = (Σ_E, Inv_E, Ops_E, Obs_E, Exports_E, Imports_E)`:

- `Σ_E` is namespaced (disjoint from other extensions);
- `Obs_E` are named Q-queries;
- `Ops_E` are operations (P4) whose delete and insert sets touch only `Σ_E`;
- `Imports_E` name *exported observations and operations* of other extensions. E may read imported observations in its guards and queries, and may invoke imported operations as steps of its own operations. It may never write foreign relation symbols directly.
- `Exports_E` is the public interface. Everything else is encapsulated.

**Composition** `E1 ⊕ E2`: disjoint union of signatures, union of invariants, union of exports. A *bridge extension* may hold cross-cutting invariants. These are stated over imported observations, which are Q-definable and therefore allowed in Inv.

**P7 (optional, flagged hazardous). Atom function plug-ins [Def].** An extension may register total, deterministic, side-effect-free functions on atom sorts (such as integer `+` or string concatenation). They can be used as terms in Q. The core treats them as opaque. **This is the loophole through which trivial encodings re-enter** (Sections 3.4 and 7). C-D1 is stated both without P7 (C-D1⁻) and with it (C-D1⁺).

### 2.2 Transition semantics (summary) [Def]

`exec(op, s, p) = ok(s')` iff every guard holds in turn and `s' ⊨ Inv_all`. Otherwise `err(label)` and the state stays s. Execution is deterministic up to the choice of fresh Ids, so the result is unique up to Id-renaming fixing `adom(s)` [Inf; Lean target T3].

### 2.3 Core guarantees (extension contract, core side)

| # | Guarantee | Tag |
|---|---|---|
| G1 | Atomicity: failure leaves the state unchanged | [Def] by commit rule |
| G2 | Invariant preservation: every reachable state satisfies all installed invariants | [Inf]; Lean T4 |
| G3 | Genericity: no observation can depend on *which* Ids were chosen | [Known for FPC] + [Inf] for updates |
| G4 | Termination and polynomial cost per operation, for fixed extension code | [Inf] from FPC evaluation + loop-free sequences |
| G5 | Identity integrity: Ids are only created by the core, never reused while present, never forged | [Def] |
| G6 | Frame/non-interference: an operation of E2 that doesn't invoke E1's exports leaves all of E1's relations, and hence its observations, unchanged | [Inf]; Lean T6 |
| G7 | Encapsulation: two extensions with bisimilar exported interfaces are interchangeable for all importers | [Conj]; Lean T7 |

### 2.4 Extension contract (extension side)

An extension supplies: a signature (its state space), invariants (Q-sentences), operations (P4 sequences), observations (Q-queries), and an export/import interface. Optionally, in C-D1⁺ only, atom plug-ins. It supplies **no executable code** in C-D1⁻.

### 2.5 Authority boundary [Def]

| Core owns | Extension owns |
|---|---|
| Id allocation; commit/rollback; invariant checking (all invariants, of all extensions); evaluation of Q; namespace isolation; the rule that foreign symbols are read only via exports | Choice of signature; invariants; operation and observation definitions; the *meaning* of atoms and relations (semantics) |

### 2.6 Permitted computational mechanisms [Def]

Only: Q evaluation (FO + LFP + counting), simultaneous set-update, bounded fresh-Id invention, loop-free sequencing. In C-D1⁺, also registered pure atom functions. **Not permitted:** unbounded loops, general recursion over state outside LFP, I/O, nondeterministic choice, access to Id order or representation.

---

## 3. Accommodation A(F, S)

### 3.1 Definition [Def]

Let S be a behavioural specification with granularity declaration (Section 1.2), and F a foundation (here C-D1). Then **A(F, S)** holds iff there exist an extension E over F and a map α from E-states to S-states such that the following hold.

- **A1. Definable interpretation (identity and relationships are carried, not encoded).** α is given by a Q-interpretation:
  - For each entity sort σ of S, a Q-query `ent_σ(y)` over Σ_E. In every reachable E-state s, it returns Ids or atom tuples, and there is a bijection `ι_s : ent_σ(s) ≅ ent(α(s))_σ`.
  - Each atomic value of S is represented by an **equal atom** of F, of the same sort.
  - Each relationship `rel_r` of S is defined by a Q-query `ρ_r` such that `ι_s` carries `ρ_r(s)` onto `rel_r(α(s))`.
- **A2. Information preservation.** α restricted to reachable E-states, modulo Id-renaming, is a bijection onto the S-reachable valid states, modulo `Ren_S`. No two distinct S-states collapse, and no spurious E-states exist.
- **A3. Operations (forward and backward simulation, i.e. bisimulation).** For each mutator m of S there is an exported operation m̂ of E, and an input translation that is itself an equality-preserving map on atoms and entities, such that for all reachable s:
  - `m(α(s), in) = ok(x')` iff `m̂(s, in^) = ok(s')` with `α(s') = x'`;
  - `m(α(s), in) = err(e)` iff `m̂(s, in^) = err(e^)`, where `e ↦ e^` is injective.
- **A4. Observations.** For each observer o of S there is an exported Q-query ô with `ô(s, in^) = o(α(s), in)`, modulo ι and a fixed *structural* output encoding. Sequences are output as (position, element) relations, and sets as relations.
- **A5. Invariants.** `I_S(α(s))` holds for every reachable s, and the E-invariants are enforced by the core (P5). Not merely respected by the code of E.
- **A6. Identity persistence.** If an entity of S persists across m (in S, the same entity before and after), then ι maps it to the *same* Id before and after m̂.
- **A7. Update locality (anti-density).** There is a constant c (depending on S and E, not on the state) such that whenever m changes k entity or relationship memberships in S, m̂ changes at most `c·(k+1)` facts in E.
- **A8. Composition.** If S is itself specified as a composite of S1, S2 with cross-invariants, the extension is a composite `E1 ⊕ E2 ⊕ bridge` with `A(F, S_i)` holding for each component through the same ι. (Required only when S declares components.)

**Strong accommodation** `A*` additionally requires a cost bound: each m̂ and ô runs in time polynomial in the S-state size. This is automatic in C-D1⁻ [Inf], but the polynomial can be much worse than S's native complexity (Section 7).

### 3.2 How the definition blocks trivial encodings [Inf]

- **Opaque blob plus external interpreter.** Store the whole S-state as one atom b. Then A1 fails for any S that declares more than one entity: the entities must be in bijection with the results of a Q-query, and with a single atom and no atom operations (C-D1⁻), Q can't extract more than one value from b. A3 fails as well: `put(k, v)` must be a Q-definable update, and Q can't compute the new blob from the old one without atom functions.
- **Gödel number in facts.** Encode the state as a large number spread over bit-facts. This fails A1, since entities don't correspond to definable Ids or atoms in an identity-preserving way, and A7, since a single-entity change rewrites many facts.
- **"Interpreter written in Q".** Represent states as an ordered tape of facts and write each operation as an LFP program simulating a Turing machine. This passes A3 and A4 in principle [Known: on ordered structures FPC, even FO+LFP, captures PTIME — the Immerman–Vardi theorem]. However, it must still satisfy A1 (entities are the Ids, relationships are definable), A6 (identities persist) and A7 (locality). A tape encoding typically violates A7.

### 3.3 What A fails to block [CEx / Inf]

1. **Contrived but local encodings.** A representation can carry all of S's entities and relationships honestly (passing A1, A2 and A6) while *also* keeping a redundant auxiliary encoding (an index, or a "shadow" Turing tape) of bounded size per entity. A7 only bounds changes up to a constant, so a shadow encoding with constant blow-up per entity passes. Whether such auxiliaries are "cheating" or "indexes" can't be told apart syntactically [Open].
2. **Granularity lies (F4).** If S's specification declares its whole state as one atomic value of a sort for which P7 provides `apply(blob, op) -> blob`, then A1–A7 all pass trivially in C-D1⁺. Accommodation is therefore **relative to the honesty of S's granularity declaration**. The best available defence [Hyp] is a *granularity normal form*: S must declare as entities every constituent that has identity, or that some mutator can insert or delete independently. A mechanical check: if some operation of S changes only part of an atom-sorted value, that value must be decomposed. This can't be decided for arbitrary specifications given as black boxes [Inf], so it is a review obligation, not a theorem.
3. **Cost.** A permits exponential-in-degree polynomial overheads (Section 7).
4. **Output encoding.** A4's "fixed structural output encoding" is a meta-level convention. A sufficiently baroque convention could hide computation. I restrict it to: sets as relations, sequences as (Num-position, element) relations, tuples as columns, and nothing else [Def].

### 3.4 Status

The definition is stronger than refinement as in Hoare-style data refinement [Known: Hoare, *Proof of correctness of data representations*, Acta Informatica 1972], because A1, A6 and A7 constrain the *representation* and not only the behaviour. That is deliberate (F1).

---

## 4. Accommodating the four structures

Notation: `K, V, L` are atom sorts; `n, p, c, e` range over Id.

### 4.1 Finite key-value map

- **S [Def].** `X = K ⇀_fin V`. Mutators: `put(k, v)`, `remove(k)`, where remove fails with `absent` if k is not present. Observers: `get(k) -> V + ⊥`, `keys -> Set K`, `size -> Num`. Entities: entries, with value identity by key. `Ren_S` is trivial.
- **E.** `Σ = {Entry(K, V)}`. `Inv: ∀k v w. Entry(k, v) ∧ Entry(k, w) → v = w` (functional dependency).
  - `put`: `D = {(k, x) | Entry(k, x)}`, `I = {(k, v)}`.
  - `remove`: guard `∃x. Entry(k, x)` with label `absent`; `D = {(k, x)}`, `I = ∅`.
  - `get = {v | Entry(k, v)}`, `keys = {k | ∃v Entry(k, v)}`, `size = #k.∃v Entry(k, v)`.
- **Check [Inf].** A1: entities are keys (atoms), definable. A2: bijection, since the map's graph is exactly the facts. A3: direct. A6: vacuous, since identity is the key. A7: put changes at most 2 facts.
- **Note.** If V is itself a structure (nested maps), the value is no longer atomic. The granularity rule requires entries to get Ids and an `Owner(entry, map)` relation. This works, and it is exactly the decomposition that blocks the blob loophole.

### 4.2 Finite relation/table with schema

- **S [Def].** A fixed schema `(A1:D1, ..., An:Dn)`, a key `K ⊆ {A1..An}`, set semantics. Mutators: `insert(t)` (fails on key clash), `delete where φ`, `update set A := c where φ`. Observers: select/project/join (relational algebra), `count`.
- **E.** `Σ = {T(D1..Dn)}`. Inv: the key dependency. Optional foreign keys are inclusion invariants `∀x̄ (T1(x̄) → ∃ȳ T2(...))`. `delete where φ` is `D = φ`, with φ restricted to Q. `update` is `D = φ`, `I = φ[A := c]`; the key invariant is enforced at commit, so a clash yields `inv-violation(key)`. Queries: relational algebra ⊆ FO ⊆ Q [Known: Codd's equivalence of relational algebra and relational calculus; see Abiteboul, Hull, Vianu, *Foundations of Databases*, 1995].
- **Bag semantics (variant).** Rows have no value identity, so duplicates would collapse under set semantics. Use `T(row:Id, D1..Dn)`, with insert inventing a fresh row Id. The bag observation returns `(tuple, multiplicity)` via counting. This is the clearest demonstration that **Id is needed for multiplicity without distinguishing data** [Inf].
- **Schema change [CEx to naive treatment].** `ALTER TABLE` changes Σ, and Σ is fixed per extension. So schema change is *not* a transition in C-D1. Two options:
  - (a) reify the schema as data: `Attr(table:Id, name:String, dom:String)`, `Cell(row:Id, attr:Id, value:Atom?)`. Typing then becomes an invariant rather than sorting. This needs a "universal atom" column, i.e. Atom as a single sort or a sum sort.
  - (b) treat schema change as an extension *upgrade*, outside the transition system.

  (a) keeps everything inside the foundation at the cost of weaker static typing. [Open] Which choice preserves more guarantees? (a) seems to, because migration then becomes an atomic, invariant-checked operation.

### 4.3 Rooted ordered labelled tree

- **S [Def].** Finite rooted tree. Each node has a label in L. Children are a sequence. Identity is *referential*: nodes persist across moves. Mutators:
  - `insertChild(p, i, l)` (fails if i > #children);
  - `deleteSubtree(n)` (fails if n is the root);
  - `move(n, p, i)` (fails if p is a descendant of n);
  - `copySubtree(n, p, i)`;
  - `relabel(n, l)`.

  Observers: `root`, `label(n)`, `children(n)` as a sequence, `parent(n)`, `subtreeEqual(a, b)` (structural equality of subtrees).
- **E.** `Σ = {Node(Id), Root(Id), Label(Id, L), Child(Id, Id), First(Id, Id), Next(Id, Id)}`. Sibling order is a linked chain, not integer positions, which avoids renumbering on insert.
- **Invariants (all Q-sentences).**
  - Exactly one Root: `#n.Root(n) = 1`.
  - Root has no parent. Every other node has exactly one parent: `#p.Child(p, n) = 1`.
  - Acyclic: `¬∃n. Child⁺(n, n)`, where `Child⁺` is defined by LFP.
  - Every node is reachable from the root via `Child*` (LFP).
  - `First(p, c)` is functional and implies `Child(p, c)`. `Next(a, b)` implies a, b are siblings, and is functional and injective. For every p with children, the children of p are exactly `{c | ∃f. First(p, f) ∧ Next*(f, c)}`. Next is acyclic.
  - Label is functional and total on Node.
- **Operations.**
  - Position i is located by counting: `pos(c) = 1 + #a.(Next⁺(a, c))`, so "child at position i" is Q-definable. `insertChild` invents one fresh Id and rewires at most 2 First/Next facts.
  - `deleteSubtree(n)`: `D_R` = every fact mentioning some `d ∈ Desc*(n)` (LFP), plus one sibling-chain repair.
  - `move`: rewires the parent and sibling facts. The guard `¬Child*(n, p)` gives the error `cycle`. Even without the guard, the acyclicity invariant would reject the move with `inv-violation`, which shows G2 acting as a safety net.
  - `copySubtree`: the invention clause `z ← Desc*(n)(d)` allocates one fresh Id per descendant d. Child, Label, First and Next are copied through the map `d ↦ z(d)`. This needs **tuple-indexed invention**. Single-Id invention would require loops.
- **Observers.** `children(n)` returns `{(i, c) | Child(n, c) ∧ pos(c) = i}`. `subtreeEqual` is defined by a simultaneous fixpoint on pairs of nodes: equal labels, equal number of children, and pairwise equal children at equal positions. Positions are in Num, and finite trees make the recursion well-founded [Inf; Lean T9].
- **Check [Inf].**
  - A1: entities = Node Ids. The relationships are parent/child and sibling order, both definable.
  - A2: renaming classes of E-states correspond bijectively to node-identity-respecting trees.
  - A6: move keeps the Id.
  - A7: insert, relabel and move each change O(1) facts. deleteSubtree and copySubtree change O(size of subtree) facts, which equals S's change count k.
- **Structural-identity variant.** If S says trees are equal iff they have the same shape and labels, with no persistent node identity, then `Ren_S` is all node renamings, and genericity (G3) already guarantees that no observation sees Ids. Two identical sibling leaves still need distinct Ids: set semantics would otherwise collapse them [Inf].

### 4.4 Directed labelled graph

- **S [Def].** A multigraph: nodes with a label in L, edges with identity, a label, a source and a target. Mutators: `addNode(l)`, `addEdge(u, v, l)` (fails if an endpoint is absent), `removeNode(n)`. Removing a node has two specification variants: (a) cascade incident edges, or (b) fail with `incident`. `removeEdge(e)`. Observers: `out(n)`, `in(n)`, `reachable(u, v)`, `dist(u, v)`, `degree(n)`.
- **E.** `Σ = {Node(Id), NLabel(Id, L), Edge(Id), Src(Id, Id), Tgt(Id, Id), ELabel(Id, L)}`. Inv: Src, Tgt and ELabel are total and functional on Edge, and endpoints are Nodes (referential integrity). Variant (a): `D` includes all incident edges and their facts. Variant (b): the guard `¬∃e. Src(e, n) ∨ Tgt(e, n)`. `reachable` uses LFP. `dist` uses LFP over (u, v, d) with `d ∈ Num` and the counting-logic number sort [Inf]. `degree` uses counting.
- **Check [Inf].** A1–A7 hold as for the tree. Every mutator changes O(1) facts, except cascade, which changes O(degree) facts and matches S.
- **Where the graph pushes back [CEx].**
  - (i) An observer `canonicalListing()` returning the nodes as a *deterministic sequence* is not generic on graphs with nontrivial automorphisms. Generic Q can only return the set. So any S demanding a deterministic enumeration order not determined by the data is **not accommodated** by C-D1. In S's own terms, though, it isn't generic either. The honest statement: C-D1 accommodates exactly the generic specifications.
  - (ii) Section 6.4 gives a generic, polynomial-time observer that is not expressible.

---

## 5. Seven questions for each primitive

The seven questions: (1) why necessary; (2) derivable from another?; (3) what breaks if removed; (4) assumptions introduced; (5) does it restrict future constructions; (6) does it put complexity in the wrong place; (7) can its properties be established mathematically.

### P1a. Id (equality-only, core-allocated identities)

1. **Necessary [Inf]:** for referential identity and multiplicity without distinguishing data (bag rows, identical sibling leaves, parallel edges).
2. **Derivable?** From Atom-integers plus a counter, yes in expressiveness. But Ids would then carry order and arithmetic, breaking genericity (G3), and extensions could forge them (breaking G5). Not derivable *with its guarantees* [Inf].
3. **If removed:** bags, ordered trees with duplicate subtrees, and multigraphs lose information. Set semantics collapses them [CEx].
4. **Assumptions:** an unbounded supply of identities; identity is not observable beyond equality; identity is global and not scoped.
5. **Restricts?** Prohibits observations that depend on allocation order (for example "nodes in creation order"). Such orders have to be modelled explicitly as data (a `Seq` relation).
6. **Complexity placement:** good. Identity management sits in the core.
7. **Provable?** Yes. Genericity of Q under Id-permutation is a standard, provable property (Lean T2).

### P1b. Atom sorts (fixed, equality-only in C-D1⁻)

1. **Necessary:** for value identity and attribute data, and because data has to bottom out somewhere.
2. **Derivable?** Atoms could in principle be encoded as Ids plus character-fact structures. That is grossly inefficient and makes string equality an LFP query [Inf]. Treating them as primitive is a cost decision, not an expressiveness one.
3. **If removed:** cost explodes and value identity has to be simulated.
4. **Assumptions:** a fixed, closed set of sorts; equality is decidable.
5. **Restricts?** Yes, significantly: without P7, no arithmetic on stored values (for example "increment counter v"). Num only ranges up to the state size [CEx: a map with integer values and an `increment` mutator is not accommodated by C-D1⁻].
6. **Complexity placement:** P7 pushes the missing operations to extensions, which is exactly where opacity lives.
7. **Provable?** Equality properties are trivially provable.

### P1c. Num (counting values)

Treated together with P3(b) below.

### P2. Finite relational state

1. **Necessary:** the carrier must be inspectable by the core (F1). Relations are the most uniform inspectable finite carrier I know: n-ary, sort-typed, with set semantics.
2. **Derivable?** A directed labelled graph carrier could derive n-ary relations by reification, with one Id per fact and role edges. So P2 and "labelled graph" are inter-derivable [Inf]. I picked relations because n-ary invariants are stated more directly. This is a choice, not a necessity [Hyp].
3. **If removed:** nothing remains for the core to inspect.
4. **Assumptions:** finiteness; closed world (absent fact = false); set semantics.
5. **Restricts:** infinite, lazy or co-inductive states are excluded [Assum, boundary].
6. **Complexity placement:** structure-specific encodings (linked sibling chains) live in the extension. That's correct, but each extension author must design them, so this is a burden on authors.
7. **Provable:** yes, as plain finite set theory.

### P3. Query logic Q = FO + LFP + counting

1. **Necessary:** observations, guards, delete/insert sets and invariants all need a language the core evaluates.
   - (a) LFP is needed for tree-ness, reachability and subtree operations.
   - (b) Counting is needed for size, positions and bag multiplicities.
2. **Derivable?** [Known] Reachability is not FO-definable (locality: Gaifman/Hanf; also Fagin's results on connectivity). Parity and size are not definable in FO+LFP on unordered structures. So neither (a) nor (b) is derivable from the rest. Plain FO is the base.
3. **If removed:**
   - LFP: tree invariants can't be checked. Copy/delete subtree would need loops, which are excluded, or extension-maintained transitive closures that are themselves unverifiable.
   - Counting: `size`, `children(n)` as a sequence, and bags are lost.
4. **Assumptions:** polynomial-time evaluation is acceptable; genericity.
5. **Restricts:** yes. Some generic PTIME queries are inexpressible (6.4). Non-generic queries are inexpressible by design.
6. **Complexity placement:** high-arity fixpoints let an extension make the *core* pay n^k (Section 7).
7. **Provable:** yes. The semantics is standard. Inexpressibility results are known theorems, but formalising them in Lean is hard.

### P4. Guarded atomic set-update with tuple-indexed invention

1. **Necessary:** state transitions must be core-defined (F1). Simultaneous set-update is the simplest transition shape that is closed under the needed multi-fact changes.
2. **Derivable?**
   - The guard is derivable from P5 by making an invariant fail. But guards give *specific error labels* for failure semantics (A3), so they're kept for error precision.
   - Sequencing `u1; u2` without invention can be folded into one update by substituting the post-state definitions into u2's queries [Inf: Q is closed under substitution of definable relations].
   - Invention is **not** derivable. Q only returns values already in the active domain.
3. **If removed:** no state change at all. Without invention there's no creation of entities with referential identity.
4. **Assumptions:** serial (single-writer) execution; determinism modulo Id choice; each step makes at most a polynomial number of fresh Ids.
5. **Restricts:** no loops means each operation's work is bounded by a *fixed* Q-definable shape. Operations that need data-dependent iteration beyond LFP (for example fixpoints that interleave invention) are not available [Open: a richer invention-in-fixpoint (Datalog-with-value-invention style) risks non-termination].
6. **Complexity placement:** good. Atomicity sits in the core.
7. **Provable:** yes: determinism modulo renaming, atomicity, termination (Lean T3, T4).

### P5. Core-enforced invariants

1. **Necessary:** compositional safety. If invariants were only guards inside each extension's operations, a *later* extension that imports and invokes operations in new combinations, or a bridge extension, could violate an earlier extension's invariant without either author noticing.
2. **Derivable?** Partly. For updates without invention, the weakest precondition of an FO invariant is Q-expressible by substitution, so each operation's guard could include it [Inf]. With invention, and with LFP invariants over new Ids, the weakest precondition still exists semantically, but syntactic computation is less obvious [Open]. Even when derivable, keeping enforcement in the core removes the burden on the extension.
3. **If removed:** invariant preservation becomes a proof obligation on every extension author, so G2 is lost.
4. **Assumptions:** invariants are state predicates (single-state). Transition invariants ("Ids never reappear", "monotone counters") are not expressible except by storing history [CEx: a two-state constraint can't be stated as a P5 invariant].
5. **Restricts:** invariants must be checkable at commit, so "eventually consistent" invariants are excluded.
6. **Complexity placement:** risky. A global check at every commit costs everyone (Section 7). Mitigation: check only invariants whose symbols intersect the delta. This is sound because a Q-sentence depends only on its symbols [Inf].
7. **Provable:** G2 is a straightforward induction (Lean T4).

### P6. Extension module and composition

1. **Necessary:** the extension contract and authority boundary. Without namespaces and export-only access, there is no frame property (G6).
2. **Derivable?** No. It is a meta-level construct about who may write what.
3. **If removed:** one global signature, where any operation may break any structure's representation. Invariants are still enforced, but encapsulation (G7) is lost.
4. **Assumptions:** extensions are statically installed; their signatures are fixed. A signature change is an upgrade (4.2).
5. **Restricts:** dynamic schema is possible only through reification.
6. **Complexity placement:** import graphs may create coupling. Cyclic imports are disallowed [Def].
7. **Provable:** the frame lemma (T6) is easy. The interchangeability conjecture (T7) is harder.

### P7. Atom plug-ins (optional)

1. **Necessary?** Only for arithmetic and string-like value operations that real structures want.
2. **Derivable?** Some are, by structural encoding of numbers as Id-chains, at a huge cost.
3. **If removed:** C-D1⁻ can't express `increment`.
4. **Assumptions:** plug-ins are total, pure and deterministic. The core *trusts* this, or sandboxes the plug-ins.
5. **Restricts:** no.
6. **Complexity placement:** wrong place, deliberately. It is opaque computation outside the core's analysis. **It reopens the blob loophole** (3.3).
7. **Provable:** only per plug-in.

---

## 6. Sufficiency and minimality

### 6.1 Requirements (explicit) [Def]

| Req | Content | Witness primitive |
|---|---|---|
| R1 | Referential identity and multiplicity without distinguishing data | Id + invention (P1a, P4) |
| R2 | Unbounded-depth relationships (reachability, tree-ness) in invariants, observations and updates | LFP (P3a) |
| R3 | Cardinality and positions | counting (P3b) |
| R4 | Atomic multi-fact transitions with precise failure | P4 + commit rule |
| R5 | Compositional invariant safety | P5 |
| R6 | Isolation and encapsulation of extensions | P6 |
| R7 | Representation independence (genericity) | Id equality-only + Q generic |
| R8 | Core-inspectable carrier (anti-trivial-encoding) | P2 |

### 6.2 Minimality [Conj / Inf]

**[Conj] Relative minimality.** For each primitive in `{P1a, P3a, P3b, P4-invention, P5, P6}` there is a requirement among R1–R8 and one of the four visible structures, such that removing that primitive from C-D1⁻ makes the structure unaccommodated, or makes the requirement unmet. The candidates:

- Id → bag table / tree with duplicate leaves;
- LFP → tree invariants;
- counting → map `size`;
- invention → tree `copySubtree`;
- P5 → R5 under composition;
- P6 → R6.

Evidence: the non-definability results quoted in Section 5 [Known] for LFP and counting. The P5 and P6 arguments are about guarantees rather than expressiveness [Inf].

**This is minimality relative to a decomposition, not absolute minimality.** LFP and counting could be merged into a single primitive (for example, a fixpoint operator over a two-sorted domain). Id and Atom could be merged into one domain with a "referential" flag. [Open] Is there a meaningful size measure under which C-D1⁻ is minimal? I don't know one.

### 6.3 Sufficiency conjecture

**[Def] Property P(S).** S is a behavioural specification (Section 1.2) such that:

- (P-a) **Finite and generic:** states are finite; all mutators and observers commute with `Ren_S`.
- (P-b) **Honest granularity:** S's entities, atomic values and relationships form a finite structure `str(x)` over a finite signature, with atomic values in F's atom sorts. `x ↦ str(x)` is injective modulo `Ren_S`, and every relationship any mutator can change independently is in `str`.
- (P-c) **Definable invariants:** `I_S` is Q-definable on `str(x)`.
- (P-d) **Definable single-step behaviour:** for each mutator m:
  - the success condition and each error condition are Q-definable on `str(x)` ∪ input;
  - the post-structure `str(m(x, in))` is obtained from `str(x)` by a simultaneous delete/insert, with Q-definable delete and insert sets and Q-definable tuple-indexed creation of new entities;
  - persisting entities keep identity.
- (P-e) Each observer's output, in the structural output encoding, is Q-definable.
- (P-f) **Locality:** the delete/insert sets in (P-d) have size O(k + 1), where k is S's own change count. This holds automatically if the sets are exactly the changed facts.

**[Conj] Sufficiency theorem.** For all S: P(S) → A(F_{C-D1⁻}, S).

**[Inf] Status.** This is close to true by construction: take `Σ_E = sig(str)` and transfer each definition. The only non-trivial parts are:

- A2: injectivity, which comes from (P-b);
- A6: identity persistence, which comes from (P-d) together with Ids being transferred as-is;
- the commit rule's interaction with error ordering. S might check errors in a specific priority order. The guards must reproduce that order, which is possible because guards are sequential [Inf].

**The theorem is weak by design.** Its value is in identifying P, and in the observation that the four visible structures satisfy P (Section 4).

**[Conj] Semantic strengthening (ordered case).** Replace (P-d) and (P-e) with "computable in polynomial time". Suppose `str(x)` carries a Q-definable linear order on all of its entities, as ordered trees do via document order (pre-order computed by LFP from First/Next/Child). Suppose also that atom sorts are ordered, or that only equality is used. Then P(S) → A(F, S).

*Argument:* [Known] Immerman–Vardi says FO+LFP captures PTIME on ordered finite structures. With a definable order, every PTIME generic query is FPC-definable [Inf]. Updates: each fact-set of the post-state is a PTIME query on the pre-state, so it is definable. Invention indexed by tuples needs care: new entities must be indexed by definable tuples of old entities. That's a real restriction. A PTIME operation creating, say, 2^k new nodes from k old ones would violate it, but would also violate polynomial *output*, so it is excluded anyway [Inf].

**[Hyp] Bounded-treewidth extension.** It is claimed in the literature that FPC captures PTIME on classes of bounded treewidth (UNVERIFIED as to the exact statement and authors; I believe Grohe and Mariño, 1999). If true, the semantic strengthening extends to graph specifications whose states always have bounded treewidth.

### 6.4 Counterexamples and boundaries

- **[CEx, imported] Unordered graphs.** [Known] Cai, Fürer and Immerman (Combinatorica, 1992) built families of graph pairs that FPC can't distinguish, while a polynomial-time algorithm can (deciding the CFI property reduces to linear algebra over GF(2)). Consider a graph specification S with a generic, polynomial-time observer `cfiProperty()`. Then P-semantic(S) holds but A(F_{C-D1}, S) fails. **No generic polynomial-time core with this design can be semantically sufficient for graphs** unless it captures PTIME. Whether some logic does is an open problem (Gurevich's question, [Known] as open, as far as I know as of my training). [Inf] This is the single most important boundary of the candidate. The obvious "fixes" each break something:
  - (a) add an order on Ids: breaks genericity (R7), and observations start to leak allocation history;
  - (b) add rank logic or other operators: unclear and growing [UNVERIFIED: rank logics were proposed in this context, but later results showed limitations];
  - (c) add plug-ins (P7): breaks transparency.
- **[CEx] Arithmetic on values.** A map with integer values and `increment(k)` is not accommodated by C-D1⁻. It is accommodated by C-D1⁺ with a `+1` plug-in.
- **[CEx] Two-state invariants.** "A deleted Id is never re-observed" or "values only increase" can't be stated in P5. Expressing them requires a history relation. A7 is still satisfied, because history only grows by O(1) facts per change. The cost is unbounded state growth. [Open]
- **[CEx] Nondeterministic specifications.** "Remove an arbitrary element" is not deterministic modulo renaming, unless the choice is generic, i.e. all candidates are automorphic. C-D1 can't express choice.
- **[Boundary, Assum]** Infinite, lazy or co-inductive states, concurrency, distribution and partial failure are all outside scope. They are not counterexamples to the conjecture, which assumes finiteness and serial execution, but they are limits of the foundation.
- **[Boundary] Signature change at runtime** is accommodated only via reification (4.2), at the cost of sort-checking being demoted to invariants.

---

## 7. Adversarial self-critique

### 7.1 Hidden assumptions

1. **Serial execution.** No concurrency semantics. All of G1–G6 assume one writer. Isolation levels are an entire unaddressed dimension [Assum].
2. **Closed world and set semantics** are baked into P2. Open-world or "unknown" values (nulls) have to be encoded, for example by a separate `Known` relation. [Inf] SQL NULL's three-valued logic is not accommodated faithfully without an explicit encoding, and the encoding changes observations unless every observer is rewritten.
3. **Genericity as a virtue.** I assumed representation independence is desirable. Many real structures *expose* incidental order (insertion order of a map, row order of a table). A specification with insertion-ordered keys is accommodable only by storing the order explicitly as data. That's fine, but it means "the same" abstract map comes in two specifications [Inf].
4. **Polynomial time is "cheap".** It isn't. See 7.2.
5. **Finite, fixed atom sorts.** Choosing them is a design decision sitting inside the "foundation".
6. **The granularity declaration** is provided by S's author and is trusted (F4).

### 7.2 Where complexity hides

- **In extension-authored encodings.** The linked sibling chain, cascade policies and position computation are all written by extension authors. The foundation is small because the *structure knowledge* lives in extensions. That's arguably the point, but it means C-D1 by itself guarantees nothing about whether a tree extension is a *correct* tree. It only guarantees that whatever the extension's invariants say is enforced. Correctness relative to S is A, which is proved per extension [Inf].
- **In evaluation cost.** Per-operation cost is polynomial, but the exponent depends on the fixpoint arity. `children(n)` with positions computed by counting over `Next⁺` is O(n²) or worse. A native tree is O(degree). [Inf] Without an incremental-maintenance mechanism (dynamic complexity / incremental view maintenance [Known area; the Dyn-FO line of work by Patnaik and Immerman, details UNVERIFIED]), C-D1 is asymptotically far worse than native implementations. A only requires polynomial cost (A*), so this cost is not penalised by the definition. [Open] Should accommodation require cost-preservation up to a polylog factor? If so, C-D1 needs a primitive for indexes / incrementally maintained views, and the core grows.
- **In invariant checking.** As above.

### 7.3 How a malicious or expensive extension breaks guarantees

1. **DoS via invariants.** Under P5 every commit checks every installed invariant over the touched symbols. An extension that imports a widely used observation and declares an invariant with a high-arity LFP over it makes every other extension's operations expensive. *Mitigation:* charge invariant cost to the declaring extension, and bound arity or quantifier depth per extension. This is policy, not foundation [Inf].
2. **Veto via invariants.** A bridge extension can declare an invariant that makes another extension's exported operations always fail, effectively disabling it. G2 is preserved, but availability is not. [CEx to "composition is harmless"]. *Mitigation:* invariants over imported observations require consent from the exporter. That is an authority rule to add to P6 [Hyp].
3. **Invention flooding.** Tuple-indexed invention over a large query (for example `z ← q(x, y, w)` over a cubic result) allocates O(n³) Ids per operation. The bound is polynomial but unbounded in degree. *Mitigation:* an invention arity limit [Inf].
4. **Plug-in abuse (C-D1⁺).** A plug-in that is not pure, not total or not deterministic silently breaks G1 (atomicity, if it has side effects), G3 and G4. Even an honest plug-in reopens the blob loophole.
5. **Observation leakage.** Exported observations may reveal more than intended. This is a semantic issue, not something the core detects.
6. **Upgrade attacks.** Changing an extension's signature (4.2b) sits outside the transition system, so none of G1–G6 apply during an upgrade [Open].

### 7.4 Is C-D1 "just the relational model"?

[Inf] Substantially, yes: relational state, a fixpoint/counting query language, transactions with value invention, and constraints. The behavioural framing's contributions are:

- (i) the accommodation definition (definable bisimulation with identity persistence and locality);
- (ii) encapsulation via export-only interfaces, plus the conjecture G7 that bisimilar interfaces are interchangeable;
- (iii) the negative result F1.

I count the convergence as evidence, not a failure. Starting from behaviour and demanding non-trivial accommodation forced an inspectable relational carrier. [Hyp] A graph-carrier foundation would be inter-derivable with C-D1 (5, P2.2), so the choice of relations over graphs is not deep.

---

## 8. Lean 4 formalisation targets (statements only)

Suggested definitions: `Sort`, `Sig`, `Val` (`Id ⊕ Atom ⊕ Num`), `State Σ := Finset (Fact Σ)`, `Formula Σ` (FO + LFP + count, with a positivity side-condition on LFP), `eval`, `Update`, `Op`, `exec`, `Ext`, `Spec`, `Accommodates`.

- **T1 (Evaluation well-defined and terminating).** For all Σ, φ : Formula Σ, s : State Σ, `eval φ s` is defined (total). For a fixed φ, its cost is bounded by `poly_φ(|adom s|)`. Statement:
  `∃ p : Polynomial ℕ, ∀ s, cost (eval φ s) ≤ p.eval (adom s).card`
- **T2 (Genericity).** For all permutations σ of Id, `eval φ (σ • s) = σ • eval φ s`.
- **T3 (Determinism modulo renaming).** If `exec op s p = ok s1` and `exec op s p = ok s2` under two fresh-Id oracles, then `∃ σ, σ fixes adom s ∧ σ • s1 = s2`.
- **T4 (Atomicity and invariant preservation).**
  - `exec op s p = err e → resultState = s`;
  - `Reachable E s → ∀ ι ∈ Inv E, s ⊨ ι`.
- **T5 (Sequencing fold, no invention).** For updates u1, u2 without invention clauses, `∃ u, ∀ s p, exec (u1; u2) s p = exec u s p`.
- **T6 (Frame lemma).** If op belongs to E2, and invokes no export of E1, then `exec op s p = ok s' → s'.restrict Σ_E1 = s.restrict Σ_E1`.
- **T7 (Encapsulation, conjecture).** If E1 and E1' export the same interface and their exported behaviours are bisimilar, then for every E2 importing that interface, the composites' E2-observations are trace-equivalent.
- **T8 (Accommodation of the visible structures).**
  - `Accommodates C_D1 MapSpec`;
  - `Accommodates C_D1 BagTableSpec`;
  - `Accommodates C_D1 OrdTreeSpec`;
  - `Accommodates C_D1 MultigraphSpec_cascade`.

  Each statement includes the A1–A7 components. The OrdTree statement is the most valuable: it exercises LFP, counting, invention and identity persistence.
- **T9 (subtreeEqual correctness).** The Q-definition of `subtreeEqual` agrees with structural equality of the extracted inductive `Tree L` values.
- **T10 (Accommodation implies trace equivalence).** `Accommodates F S E α →` for all op-sequences w and observers o, `o(run_S w x0) = ι(ô(run_E ŵ s0))`.
- **T11 (Sufficiency, by construction).** `P S → Accommodates C_D1 S`, with P as in 6.3.
- **T12 (Anti-blob lemma).** In C-D1⁻, if E has a single relation of arity 1 over one atom sort and at most one fact, then the set of S-specifications with ≥ 2 independently mutable entities that E accommodates is empty. (A1 cardinality argument.)
- **T13 (Negative, hard).**
  - Parity of |Id-domain| is not definable by any closed Q-formula without counting. Expected to be hard to formalise; this states why P3(b) is needed.
  - Statement only, very hard: there exists a generic PTIME property of finite graphs not definable in FPC (CFI). Probably out of reach. It could be *assumed* as an axiom to formalise the downstream consequence "C-D1 is not semantically sufficient for graphs".
- **T14 (Locality).** For MapSpec, `|Δ(put)| ≤ 2`. For OrdTreeSpec, `|Δ(insertChild)| ≤ c` for a stated constant.

---

## 9. Unresolved questions (collected)

1. [Open] Is there an absolute size measure under which some foundation of this shape is minimal?
2. [Open] Can "honest granularity" be made checkable, or is it inherently a review obligation?
3. [Open] Should accommodation require cost preservation? If so, what primitive (incremental views or indexes) is minimal?
4. [Open] Order on identities versus genericity: is there a principled middle ground (for example, order only within declared sequences) that recovers PTIME-sufficiency for unordered structures? (Probably no, given that capturing PTIME on unordered structures is open.)
5. [Open] How to treat two-state invariants and version persistence without a history primitive?
6. [Open] Semantics of extension upgrade and signature change as first-class transitions.
7. [Open] Concurrency: what do G1–G6 become under concurrent operations?
8. [Open] Does tuple-indexed invention inside fixpoints (recursive invention) add necessary power for any of the four structures? My current answer is no: copySubtree needs only one level of invention, indexed by an LFP result.
