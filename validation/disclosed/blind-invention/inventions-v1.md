# Sealed blind invention set v1

- Date: 2026-12-10
- Author: independent blind agent
- Provenance: written without reading the research repository or any description of the candidate foundation.
- Count: 6 inventions (B1–B6)

Conventions. `⊥` means "undefined / no answer". A partial operation either returns a new state or fails with a named error, and **a failed operation leaves the state unchanged** (atomic failure) unless stated otherwise. "Observation" means a query that does not change the state. Two states are *observationally equivalent* if every finite sequence of operations followed by an observation gives the same result from both.

Coverage of the required properties:

| Requirement | Inventions |
|---|---|
| Family parameterised by something | B1 (group G), B4 (matroid M, priority w), B5 (dependency alphabet (Σ,D)), B2 (label set L) |
| Identity that is not a stable atomic key | B2 (bisimulation class), B5 (trace class; occurrence-indexed events), B6 (closure-generated concepts) |
| Observations other than "read the stored value" | B1 (path holonomy), B2 (modal formulas), B3 (LP envelopes), B4 (rank/closure), B6 (implication validity) |
| Invariant coupling many elements globally | B1 (flatness on all cycles), B2 (extensionality), B3 (non-empty feasible set), B4 (independence) |

---

## B1. Flat Torsor Graph, family FT(G)

**Parameter.** A group (G, ·, 1, ⁻¹), which may be non-abelian.

**Definition.** Fix a countable universe U of vertex handles. A state is a triple S = (V, E, λ) where
- V ⊆ U is finite;
- E is a finite set of edge identifiers, with source/target maps s, t : E → V;
- λ : E → G labels each edge.

A *step* is a pair (e, ε) with e ∈ E and ε ∈ {+1, −1}. It goes from s(e) to t(e) when ε = +1, and from t(e) to s(e) when ε = −1. Its weight is λ(e)^ε. A *walk* from u to v is a finite sequence of consecutive steps. Its *holonomy* hol(w) is the ordered product of the step weights. The empty walk at u has holonomy 1.

**Invariant (Flatness, F).** Every closed walk has holonomy 1.

**Lemma 1 (potential characterisation).** (F) holds iff there is φ : V → G with λ(e) = φ(s(e))⁻¹ · φ(t(e)) for all e. Such a φ is unique up to replacing φ|_K with h_K · φ|_K, for an independent h_K ∈ G on each connected component K.
*Proof sketch.* (⇐) The holonomy of any walk from u to v telescopes to φ(u)⁻¹φ(v), so a closed walk gives 1. (⇒) In each component, choose a root r and set φ(r) = 1 and φ(v) = hol(w) for any walk w from r to v. Two such walks w and w′ give a closed walk w·w′⁻¹, and (F) gives hol(w) = hol(w′), so φ is well defined. Then λ(e) = φ(s(e))⁻¹φ(t(e)) because the walk to t(e) can go through s(e). Uniqueness: if φ and ψ both work, then for every edge e we have φ(s)⁻¹φ(t) = ψ(s)⁻¹ψ(t), so ψ(s)φ(s)⁻¹ = ψ(t)φ(t)⁻¹. Hence v ↦ ψ(v)φ(v)⁻¹ is constant on each component, and ψ = h_K·φ there. ∎

**Observations.**
- `rel(u, v)` returns hol(w) for any walk w from u to v, or ⊥ if u and v lie in different components. Lemma 1 makes this independent of the walk chosen. Its value is φ(u)⁻¹φ(v).
- `conn(u, v)` returns a Boolean.
- `verts()` returns V.

Nothing observable depends on the absolute value φ(v). Only relative values are observable, so each component is a G-torsor.

**Operations.**
- `addVertex(v)`: fails with `Exists` if v ∈ V. Otherwise V := V ∪ {v}.
- `assert(u, v, g)`: fails with `Unknown` if u ∉ V or v ∉ V.
  - If conn(u, v) and rel(u, v) = g, add a fresh edge e: u → v with λ(e) = g.
  - If conn(u, v) and rel(u, v) ≠ g, fail with `Conflict`.
  - If ¬conn(u, v), add the edge.
- `retract(e)`: fails with `Unknown` if e ∉ E. Otherwise remove e.
- `removeVertex(v)`: removes v and all edges incident to v.

**Preservation.**
- `assert` in the connected, agreeing case: φ still satisfies the new edge's equation.
- `assert` in the disconnected case: take a potential φ, let K be v's component, and set h = φ(u)·g·φ(v)⁻¹. Replace φ|_K with h·φ|_K. Edges inside K keep their equations, because left multiplication cancels in φ⁻¹φ. The new edge satisfies φ(u)⁻¹·h·φ(v) = g. By Lemma 1, (F) holds.
- `retract` and `removeVertex`: every closed walk in a subgraph is a closed walk in the original graph.

**Satisfiability.** The empty state (∅, ∅, ∅) satisfies (F) vacuously. So does a single vertex with no edges. A non-trivial model: G = ℤ, V = {a, b, c}, edges a→b with label 2, b→c with label 3, a→c with label 5.

**Identity semantics.** Vertices have stable opaque handles, but the *position* of a vertex is an element of a torsor, not a value. Two states are observationally equivalent iff they have the same V, the same components, and the same rel function, **and** the same multiset of edges. Edges matter because `retract` can split a component, which changes later rel answers. With edges ignored, the "current-information" equivalence is (V, rel).

**Observer.** The observer sees relative group elements and connectivity. The observer never sees absolute values or which path was used.

**Faithful implementation (proof obligations).**
1. *Path independence:* rel never depends on traversal order or on the spanning structure.
2. *Exact rejection:* `assert` fails if and only if rel(u, v) is defined and differs from g. In particular, the implementation must not reject a consistent redundant assertion.
3. *Deletion correctness:* after `retract`, rel(u, v) = ⊥ exactly when no remaining walk connects u and v. A plain weighted union-find has no deletion and does not meet this obligation without extra machinery.
4. *Non-commutativity:* for non-abelian G, the products must be computed in walk order. An implementation that quietly assumes commutativity is wrong.
5. *Gauge blindness:* no observation may reveal internal potentials.

**Internal-consistency check.** Lemma 1 is the standard cocycle/potential argument. I see no contradiction.

**Resemblance (honest).** This closely resembles weighted ("potential") union-find, voltage/gain graphs, flat connections in lattice gauge theory, and, for G = ℤ or ℝ, systems of difference equalities. The only possibly unusual part is packaging it as a persistent store with retractable assertions, a torsor-only observation interface, and a group-generic family. It is not claimed to be novel.

---

## B2. Bisimulation-Canonical Store BC(L)

**Parameter.** A set L of edge labels.

**Definition.** Fix a countable set Nm of external names. A state is S = (N, T, r) where
- N is a finite set of nodes;
- T ⊆ N × L × N is a finite set of labelled transitions;
- r : Nm ⇀ N is a finite partial map called the root binding.

A *bisimulation* on (N, T) is a relation B ⊆ N × N such that, whenever (x, y) ∈ B:
- for every (x, l, x′) ∈ T there is some (y, l, y′) ∈ T with (x′, y′) ∈ B;
- the symmetric condition holds with x and y swapped.

Let ~ be the largest bisimulation. It exists because the union of bisimulations is a bisimulation, and it is an equivalence relation.

**Invariants.**
- (I1) *Extensionality:* ~ is the identity relation on N. This is a global coupling: whether two nodes are distinct depends on the entire reachable graph from each of them.
- (I2) *Reachability:* every node is reachable from some r(a).

**Normalisation.** Define norm(N, T, r) in three steps:
1. Quotient by ~, giving N/~ with transitions ([x], l, [y]).
2. Compose r with the quotient map.
3. Keep only the part reachable from the image of r.

*Lemma 2.* norm(S) satisfies (I1) and (I2), and norm is idempotent.
*Proof sketch.*
- Let B be a bisimulation on the quotient. Its pullback {(x, y) : ([x], [y]) ∈ B} is a bisimulation on the original graph, so it is contained in ~. Therefore B ⊆ identity.
- Restricting to a successor-closed subgraph preserves (I1). The successors of retained nodes are the same as before, so any bisimulation of the subgraph is a bisimulation of the quotient, and hence the identity.
- (I2) holds by construction.
- Idempotence holds because a state that already satisfies (I1) and (I2) is a fixed point. ∎

**Operations.** Each operation builds a pre-state and then applies norm.
- `mk(a, [(l₁, b₁), …, (lₖ, bₖ)])`: fails with `Bound` if a ∈ dom r, and with `Unbound` if some bᵢ ∉ dom r. Otherwise add a fresh node n with transitions (n, lᵢ, r(bᵢ)), set r(a) := n, and normalise. **Effect:** a may become identical to an entity that already exists.
- `mkCyclic(a, [(l₁, β₁), …])`: like `mk`, except that each βᵢ is either a bound name or the special symbol `self`, which denotes n itself. This is the only way to create cycles at creation time.
- `link(a, l, b)`: fails with `Unbound` if a ∉ dom r or b ∉ dom r. Otherwise add (r(a), l, r(b)) and normalise. **Effect:** this changes the entity denoted by a *and every entity from which r(a) is reachable*. The identities of those entities can merge with, or split from, others.
- `unlink(a, l, b)`: removes the transition if it is present (otherwise a no-op), then normalises.
- `unbind(a)`: removes a from dom r and normalises. This acts as garbage collection.

The set of nodes reachable from r(a) can be very large, so one `link` can re-identify many entities. That re-identification is the intended semantics.

**Observations.**
- `same(a, b)` returns whether r(a) = r(b).
- `sat(a, φ)` evaluates a Hennessy–Milner formula, given by φ ::= ⊤ | ¬φ | φ ∧ φ | ⟨l⟩φ, at r(a).
- `labels(a)` returns {l : ∃y. (r(a), l, y) ∈ T}.

No observation returns node identities. By the Hennessy–Milner theorem, which applies because the graphs are finite and hence image-finite, `sat` distinguishes exactly the non-bisimilar nodes. Under (I1), the observational and structural notions of identity therefore coincide.

**Satisfiability.**
- The empty state satisfies (I1) and (I2) vacuously.
- A state with one node n, no transitions and r(a) = n.
- A state with one node and a self-loop (n, l, n). This is the "Quine atom" Ω = {Ω}. It is the unique node of its class, and a 2-cycle a→b→a with the same label would normalise to it.

**Identity semantics.** An entity is a bisimulation class, which is the same as an equivalence class of possibly infinite unfolded trees. Names are references to entities and are not identities. Identity is not stable under mutation: `link` can make two previously distinct names denote the same entity, and `unlink` can separate them again. There are no stable atomic keys at all.

**Faithful implementation (proof obligations).**
1. After every mutation, `same` must agree with bisimilarity of the pre-normalisation graph. This includes cyclic structures. Hash-consing on acyclic terms is not sufficient, so the implementation needs partition refinement or an equivalent method.
2. Normalisation must be confluent: the result is independent of the order in which classes are merged.
3. `sat` must agree with the standard HML semantics.
4. Garbage collection must not be observable except through `same` and `sat`.
5. Lazy normalisation is permitted only if it is observationally indistinguishable.

**Internal-consistency check.** Lemma 2 is standard. One subtlety: under this semantics `link` is not "local". That is intentional, not a contradiction.

**Resemblance (honest).** This is very close to Aczel's anti-foundation axiom (AFA), where sets are accessible pointed graphs up to bisimulation. It is also close to minimisation of labelled transition systems (Paige–Tarjan partition refinement) and to hash-consing with cycle support. The store framing with mutation-induced re-identification may be an uncommon presentation, but the ingredients are classical.

---

## B3. Polyhedral Envelope Store PE

**Definition.** Work over the ordered field ℚ. I restrict to ℚ for safety: I believe the argument goes through over any ordered field, but I am not relying on that. Fix countable sets Var of variable names and Kid of constraint ids.

A state is S = (X, C), where X ⊆ Var is finite and C is a finite partial map Kid ⇀ Ineq(X). An element of Ineq(X) is a pair (a, b) with a ∈ ℚ^X, a ≠ 0 and b ∈ ℚ, read as the halfspace {x : a·x ≤ b}. Write P(C) = {x ∈ ℚ^X : a·x ≤ b for all (a, b) ∈ ran C}.

**Invariant (Feas).** P(C) ≠ ∅. This couples all constraints globally: whether a new constraint is admissible depends on every other constraint.

**Observations.** None of these values is stored. Each is computed by linear programming.
- `env(x)` = [inf_{P} x, sup_{P} x] ∈ (ℚ ∪ {−∞}) × (ℚ ∪ {+∞}). When an endpoint is finite, it is attained and rational, because a bounded feasible LP over ℚ has a rational optimal vertex/face point (LP duality and the simplex method over ℚ).
- `entails(a, b)` returns whether sup_P a·x ≤ b.
- `envOf(a)` returns the same pair of values for an arbitrary linear form a.
- `dim()` returns the affine dimension of P.

**Operations.**
- `addVar(x)`: fails with `Exists` if x ∈ X. The new variable is unconstrained: P becomes P × ℚ, which is non-empty.
- `removeVar(x)`: fails with `InUse` if x occurs with a non-zero coefficient in some constraint. Otherwise remove x; P is projected and remains non-empty.
- `tighten(k, a, b)`: fails with `Exists` if k ∈ dom C, and with `Unknown` if a mentions variables outside X. Fails with `Infeasible` if P(C) ∩ {a·x ≤ b} = ∅. Otherwise C := C[k ↦ (a, b)].
- `relax(k)`: fails with `Unknown` if k ∉ dom C. Otherwise remove k. P can only grow, so it stays non-empty.
- `tightenOrClip(k, a, b)`: this variant never fails because of infeasibility. It inserts (a, max(b, m)) where m = inf_P a·x. If m = −∞, it inserts (a, b). It fails only with `Exists` or `Unknown`, under the same conditions as `tighten`. The inserted constraint always keeps P non-empty.

**Preservation.** `addVar`, `removeVar` (when it applies) and `relax` all keep or enlarge P relative to its projection. `tighten` checks (Feas) explicitly. `tightenOrClip` chooses b′ ≥ m, and m is attained, so a point of P satisfies the new constraint.

**Satisfiability.** S₀ = (∅, ∅): P = ℚ^∅ = {()} is non-empty. A non-trivial example: X = {x, y} with x + y ≤ 1, −x ≤ 0, −y ≤ 0, which gives env(x) = [0, 1].

**Identity semantics and the subtlety of equivalence.**
- Two states with the same X and the same P agree on every *immediate* observation.
- They are **not** necessarily observationally equivalent. Take C = {k₁: x ≤ 1, k₂: x ≤ 2} and C′ = {k₁: x ≤ 1}. Then `relax(k₁)` leaves P = {x ≤ 2} in the first state and P = ℚ in the second.
- Full behavioural identity is therefore (X, C) up to positive rescaling of each individual constraint. Constraints are the identity-bearing objects, and values have no identity at all.

**Observer.** The observer sees envelopes and entailments, which are tight projections of a convex set. A point of P is never stored, and no observation returns one.

**Faithful implementation (proof obligations).**
1. Exact rational arithmetic, or results provably equal to it. Floating-point LP is not a faithful implementation.
2. `tighten` rejects iff the conjunction is infeasible (soundness and completeness of the infeasibility test).
3. `env` endpoints are exact suprema and infima, including correct ±∞ for unbounded directions.
4. Constraint identity is preserved: `relax(k)` removes exactly that constraint even when it is redundant.
5. Observations are invariant under positive rescaling of a constraint.

**Internal-consistency check.** I briefly worried about `tightenOrClip`. If inf_P a·x = −∞, then {a·x ≤ b} meets P for every b, so (a, b) is feasible. If m is finite and attained, (a, max(b, m)) is feasible. No contradiction: `tightenOrClip` never fails for infeasibility. **Flag:** I am confident about ℚ. The generalisation to arbitrary ordered fields is believed but not relied on.

**Resemblance (honest).** This resembles constraint databases (Kanellakis–Kuper–Revesz style), the convex-polyhedra abstract domain from abstract interpretation, and incremental LP and SMT solvers for linear real arithmetic with retractable assertions. Not claimed novel.

---

## B4. Matroid-Independent Store, family MI(M, w)

**Parameters.**
- A matroid M = (E, ℐ) on a **finite** ground set E. It satisfies the usual axioms: ∅ ∈ ℐ; ℐ is closed under subsets; and if I, J ∈ ℐ with |I| < |J|, then ∃ e ∈ J∖I with I + e ∈ ℐ.
- An injective priority function w : E → ℕ.

**Definition.** A state is S ⊆ E.

**Invariant (Ind).** S ∈ ℐ. This is a global coupling. In a linear matroid, for instance, no element of S may lie in the span of the others. In a graphic matroid, S must be a forest.

**Lemma 3 (fundamental circuit).** If S ∈ ℐ, e ∉ S and S + e ∉ ℐ, then S + e contains a unique circuit C(S, e), and e ∈ C(S, e). (Standard matroid lemma.)

**Operations.**
- `insert(e)`: fails with `Present` if e ∈ S, and with `Dependent` if S + e ∉ ℐ. Otherwise S := S + e.
- `delete(e)`: fails with `Absent` if e ∉ S. Otherwise S := S − e.
- `exchange(e)`: fails with `Present` if e ∈ S.
  - If S + e ∈ ℐ, then S := S + e and the operation returns "no eviction".
  - Otherwise let C = C(S, e). If C = {e}, so that e is a loop, fail with `Loop`.
  - Otherwise let f = argmin_{w}(C ∖ {e}). This is well defined because w is injective and the set is non-empty. Set S := S + e − f and return f.

**Preservation.**
- `insert` and `delete` are immediate from the axioms.
- `exchange`: suppose S + e − f contains a circuit C′. Then C′ ⊆ S + e, and f ∈ C but f ∉ C′, so C′ ≠ C. That gives two distinct circuits in S + e, which contradicts the uniqueness in Lemma 3. So S + e − f ∈ ℐ. ∎

**Observations.** None of these is a stored value.
- `rank(A)` = max{|I| : I ⊆ A, I ∈ ℐ}.
- `spans(x)` returns whether x ∈ cl(S), where cl(S) = {x : rank(S + x) = rank(S)}.
- `isBasis()` returns whether |S| = rank(E).
- `circuit(e)` returns C(S, e) or ⊥.

**Satisfiability.** ∅ ∈ ℐ by axiom, so S₀ = ∅. Every matroid admits this model. Example: the uniform matroid U_{2,4} with S = {1, 2}; there, `exchange(3)` evicts whichever of 1 and 2 has the lower priority.

**Family instances.**
- Uniform U_{k,n}: a capacity-k set.
- Graphic: a spanning-forest store.
- Linear over 𝔽: a store of linearly independent vectors.
- Partition matroid: per-class quotas.
- Transversal matroid: sets that can be matched to resources.

**Identity semantics.** Elements of E have stable identity. What is novel-ish is that *membership is conditional on everything else*: whether e can be in S depends globally on S.

**Faithful implementation (proof obligations).**
1. Agreement with the independence oracle of M on every reachable state.
2. Correct computation of fundamental circuits.
3. Deterministic eviction exactly as specified by w; any other tie-break is unfaithful.
4. `rank` and `spans` agree with the matroid rank function. It is not enough for them to agree on the current S only, since `rank(A)` takes arbitrary A.

**Internal-consistency check.** Consistent, given finite E. **Flag:** for infinite E one would need finitary matroids and care over rank(E), which may be infinite. I have excluded that case.

**Resemblance (honest).** This is standard matroid theory: the greedy/exchange property and fundamental circuits. Dynamic spanning-forest maintenance is the graphic instance. Viewing it as a generic constraint-store family is a framing, not new mathematics.

---

## B5. Trace-Identity Event Store, family TR(Σ, D)

**Parameters.**
- A finite alphabet Σ of event kinds.
- A dependency relation D ⊆ Σ × Σ that is reflexive and symmetric.

The independence relation is I = (Σ × Σ) ∖ D.

**Definition.** ≡_I is the least congruence on Σ* containing ab ≡ ba for all (a, b) ∈ I. A state is a **trace** t ∈ 𝕄(Σ, I) = Σ*/≡_I. The state is the class itself, not any particular word.

Each trace has a dependency poset dep(t) = (Ev(t), ≤, ℓ):
- Ev(t) = {(a, k) : a ∈ Σ, 1 ≤ k ≤ |t|_a};
- the *k-th occurrence of a* is well defined because a D a, so occurrences of a are totally ordered in every representative;
- ≤ is the reflexive-transitive closure of "(a, i) precedes (b, j) in a representative and (a, b) ∈ D". This is independent of the representative chosen.

**Invariants.**
- (T1) Any two events with dependent labels are comparable in ≤.
- (T2) Events with the same label are ordered by occurrence index.
- (T3) ≤ is a partial order (acyclic).

These are properties of every dep(t), and they are what an implementation that stores the poset directly must maintain.

**Operations.**
- `append(a)`: total. It maps t to t·a, which in dep(t) means adding (a, |t|_a + 1) above every event whose label is dependent on a. (T1)–(T3) are preserved: the new event is comparable with every dependent event, and it is maximal, so no cycle is created.
- `undo(a)`: defined iff (a, |t|_a) is maximal in dep(t), equivalently iff t = u·a for some trace u. Otherwise it fails with `NotLast`. The u is unique because trace monoids are right-cancellative. Removing a maximal element preserves (T1)–(T3).
- `undoEvent(a, k)`: fails with `NotMaximal` unless k = |t|_a and the event is maximal.

**Observations.**
- `eq(t, t′)`: equality of classes. This is decidable through Foata or lexicographic normal forms, or through the projection lemma.
- `before((a, i), (b, j))` ∈ {<, >, concurrent, ⊥}.
- `proj_A(t)` for A ⊆ Σ: the image of t under erasing letters outside A. For a D-clique A this is a word.
- `foata(t)`: the canonical sequence of steps, each a set of pairwise-independent letters.
- `count(a)` = |t|_a.

**Projection lemma (classical).** t = t′ iff proj_{{a,b}}(t) = proj_{{a,b}}(t′) for all (a, b) ∈ D. So identity of the state is determined by many local observations jointly.

**Satisfiability.** The empty trace ε. Example: Σ = {a, b, c}, D = reflexive pairs ∪ {(a, c), (c, a)}. Then ab ≡ ba while ac ≢ ca. The trace [abc] = [bac] = [bca] has a < c and b concurrent with both.

**Identity semantics.**
- *State identity* is a trace class: two histories recorded in different orders are the **same** state when they differ only by commuting independent events.
- *Event identity* is (kind, occurrence index). It is derived from the structure, not from a stored key.
- An event's identity is stable under `append`. Under `undo`, it is stable for every event except the one removed.

**Faithful implementation (proof obligations).**
1. `eq` identifies exactly the ≡_I classes. It must be neither coarser (for example, equating multisets) nor finer (for example, equating only words).
2. `undo` accepts exactly the maximal events.
3. `before` is representative-independent.
4. If the implementation stores linear logs, every observation must be invariant under I-commutation.

**Internal-consistency check.** All of this is classical and consistent. Right cancellativity of trace monoids is a known theorem.

**Resemblance (honest).** These are Mazurkiewicz traces and the Cartier–Foata partially commutative monoid. The setting is also related to causal-history and partial-order logs used in replicated systems, and to pomset semantics. The store framing (a state that *is* a trace class, with occurrence-indexed identity and undo-at-maximal-events) is a presentation choice, not new mathematics.

---

## B6. Closure-Generated Concept Store CC (handle re-anchoring)

**Definition.** Fix countable universes Obj and Att. A state is S = (O, A, R), where O ⊆ Obj and A ⊆ Att are finite and R ⊆ O × A. The derivation operators are:
- X′ = {m ∈ A : ∀g ∈ X. (g, m) ∈ R} for X ⊆ O;
- Y′ = {g ∈ O : ∀m ∈ Y. (g, m) ∈ R} for Y ⊆ A.

A **concept** is a pair (X, Y) with X′ = Y and Y′ = X. Ordered by (X₁, Y₁) ≤ (X₂, Y₂) iff X₁ ⊆ X₂, the concepts form a complete lattice 𝔅(S). This is the basic theorem of formal concept analysis, and it holds automatically.

**Handles.** Handles are the non-atomic part of identity. A *handle* is a finite generator set η ⊆ Att, called intent-anchored, or η ⊆ Obj, called extent-anchored, tagged with its anchor kind. In state S, an intent-anchored handle η denotes the concept ⟦η⟧_S = ((η ∩ A)′, (η ∩ A)″), and an extent-anchored handle denotes ((η ∩ O)″, (η ∩ O)′).
- A concept has no key. It is whatever its generators close to *in the current state*.
- After a mutation, the same handle may denote a different concept.
- Two handles that denoted the same concept may come to denote different ones.

**Invariants.**
- (C1) R ⊆ O × A. Referential integrity.
- (C2) 𝔅(S) is a complete lattice. This is a theorem, so it holds for every S; it is listed to state the obligation on implementations that materialise the lattice.
- (C3) For each materialised concept (X, Y), X′ = Y and Y′ = X.

(C2) and (C3) couple the whole relation globally: a single incidence change can create, destroy or re-shape many concepts.

**Operations.**
- `addObject(g, Y)`: fails with `Exists` if g ∈ O, and with `Unknown` if Y ⊄ A. Otherwise O += g and R += {g} × Y.
- `addAttribute(m, X)`: the dual of `addObject`.
- `setIncidence(g, m, bit)`: fails with `Unknown` unless g ∈ O and m ∈ A.
- `removeObject(g)` and `removeAttribute(m)`: remove the element together with its incidences.

Every operation preserves (C1) by construction. (C2) and (C3) are recomputed or re-derived.

**Observations.** None of these is a stored value.
- `deref(η)` returns ⟦η⟧_S.
- `leq(η₁, η₂)` is the lattice order on the denoted concepts.
- `meet(η₁, η₂)` returns the concept (X₁ ∩ X₂, (X₁ ∩ X₂)′), where (Xᵢ, Yᵢ) = ⟦ηᵢ⟧_S. The result is returned as a concept value, not as a handle.
- `join(η₁, η₂)` is the dual of `meet`.
- `implies(Y₁, Y₂)` returns Y₂ ⊆ Y₁″, that is, whether the attribute implication Y₁ → Y₂ holds in S.
- `stemBase()` returns the canonical (Duquenne–Guigues) basis of the valid implications. This is a canonical derived object.

**Satisfiability.** S₀ = (∅, ∅, ∅) has exactly one concept, (∅, ∅). Any finite context is a model.

**Identity semantics (the point of this invention).** Identity of the composite objects (concepts) is *generator-relative and state-relative*. The two anchoring disciplines genuinely differ. Example: O = {g₁, g₂}, A = {m₁, m₂}, R = {(g₁, m₁), (g₂, m₁), (g₂, m₂)}.
- The intent handle {m₁} denotes ({g₁, g₂}, {m₁}).
- The extent handle {g₁, g₂} denotes the same concept.

Now apply `setIncidence(g₁, m₁, 0)`.
- The intent handle {m₁} denotes ({g₂}, {m₁, m₂}).
- The extent handle {g₁, g₂} denotes ({g₁, g₂}, ∅).

So "the same concept" before the mutation has two non-equal successors, and the specification must say which anchoring an operation uses. That is why handles carry their anchor kind.

**Faithful implementation (proof obligations).**
1. `deref` must be computed with respect to the *current* state, never cached across mutations, unless invalidation is exact.
2. Anchoring is honoured.
3. `meet` and `join` agree with the closure-system definitions.
4. `implies` and `stemBase` agree with closure semantics. The stem base is unique, so an implementation must return exactly it up to ordering.

**Internal-consistency check.** Consistent. The basic theorem guarantees (C2). One point I am unsure how a challenger might treat: (C2) is a theorem rather than a constraint. It can never fail, so as an "invariant" it is trivially satisfiable and serves only as an implementation obligation. **Flag:** this weakens B6 as a "global invariant" example. B6 is meant mainly as the identity example; B1–B4 carry the global-invariant requirement.

**Resemblance (honest).** This is formal concept analysis (Wille; Ganter–Wille) together with Galois connections, closure systems and the Duquenne–Guigues basis. The handle-anchoring identity semantics is my own framing, but I make no claim that it is new.

---

## Summary of flags

- B3: proved for ℚ only. The extension to general ordered fields is believed but not relied on.
- B4: requires a finite ground set E.
- B6: (C2) is a theorem, not a restrictive invariant. B6's main contribution is its identity semantics.
- None of the six is claimed to be novel. Each is a known mathematical structure, or a combination of known structures, presented as a persistent store with explicit operations, failure semantics and observation interfaces.
