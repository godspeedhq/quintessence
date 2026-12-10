# R1: Adversarial review of C-D1 (observational) and C-D2 (constructive)

**Role:** adversarial review agent (round 1). **Date:** 2026-12-10.
**Targets:** `foundations/candidates/C-D1-observational.md` (D1), `foundations/candidates/C-D2-constructive.md` (D2).
**Baseline used:** `research/findings/F-001-unrestricted-host-vacuity.md`, `formal/lean/Quintessence/{Spec,Accommodation,Vacuity}.lean`, `research/hypotheses/H-001-fact-set-convergence.md`, `research/prior-art/*.md`.
**Access:** sealed material was not read. Instances use only the visible set (map, relation, tree, graph) and generic mathematical classes.
**Aim:** to invalidate. Where a candidate survives an attack, this file says so.

Every claim carries one label from `research/methodology.md` §1. Mostly these are **Counterexample** (a concrete instance refuting a stated claim or definition, under the reading given), **Informal argument**, **Hypothesis** or **Unresolved question**. Citations I am not sure of are marked UNVERIFIED. Section numbers such as "D1 §3.3" refer to the candidate files.

---

## 0. Scoreboard

| # | Attack | Hits D1 | Hits D2 | Label |
|---|---|---|---|---|
| X1 | Coarse-but-honest granularity (a multimap whose elements are entries) | survives | **fails** (A5 rejects every honest encoding; only a blob passes A5/A6) | Counterexample |
| X2 | Client-side τ: D2's A accepts operations of any computable function. Rogue writers can make non-S transitions | n/a (core runs the ops) | **fails** (accommodation of operations collapses to F-001 behavioural simulation) | Counterexample |
| X3 | Large atoms in D2's *own* tree: fractional order keys grow to Θ(n) bytes | n/a | **fails** byte-level locality; passes fact-level A only through the large-atom loophole | Counterexample |
| X4 | D1's A2 (bijection) forbids history-dependent representations. D1's own history-relation workaround (§6.4) violates it | **fails** (internal inconsistency; too strict) | survives (α may be many-to-one) | Counterexample |
| X5 | D1 permits identity reuse after deletion: a stale handle silently hits a new entity | **fails** (A3/G3 under retained handles) | survives (monotone `Alloc`) | Counterexample |
| X6 | D1's "semantic strengthening" conjecture is false as stated (increment on an ordered tree) | **fails** | n/a | Counterexample |
| X7 | Accommodation is not stable under installing other extensions (veto by a bridge) | **fails** | **fails** | Counterexample |
| X8 | Jointly unsatisfiable invariants from two authors, each consistent on its own: a permanent freeze | freezes the touched extension | **freezes the whole store** (guards checked globally, and not checked at installation) | Counterexample |
| X9 | D2 bootstrap guard: write access to `Meta` is per relation head, not per fact. Any relation creator can strip other parties' guards | n/a | **fails** (literal reading) | Counterexample (to the text) |
| X10 | D1⁻ cannot accommodate a sorted map, range selection or SUM: these are standard variants of visible-set structures | **fails** (needs hazardous P7) | survives | Counterexample |
| X11 | Cost: fixpoint invariants recomputed on each commit (Θ(n³) to build an n-path tree in D1). D2's "TC is forced" moves O(s·d) work into the evaluator | **fails** under any cost bound | **fails** under any cost bound; its §4.3 argument is accounting-relative | Informal argument |
| X12 | Interpreter in the logic: one generic "PTIME machine" extension passes A1–A7 for every ordered, local, n^k-time S | weakens A to a complexity class | same | Informal argument |
| X13 | G7 (encapsulation) fails when importers store foreign Ids: move-as-copy | **fails** under per-state renaming | analogous | Counterexample |
| X14 | Choice under composition (graph plus spanning tree, edge removal) | **fails** | survives | Counterexample |
| X15 | Generic classes defeating both: CFI-type observers; identity by isomorphism; atom-internal functional invariants; cost-preserving dynamic invariants | fail | fail | Known + Informal + Hypothesis |

**Overall [Informal argument].**
- D1 is not vacuous. It is too strict in three places: the bijection in A2, its atom poverty (D1⁻), and identity reuse.
- D2 is non-vacuous for state. For operations it is effectively vacuous, because a client computes the delta and the core checks only state invariants. It is also too strict for coarse elements (A5), and too lax for bytes.
- Neither conjectured theorem has much content as stated. §2 proposes a sharper schema.

---

## 1. Do the definitions block trivial encodings? (Q1)

### X1. Coarse-but-honest granularity defeats D2's A5 in both directions [Counterexample]

**Instance.** `S_mm` is a multimap.
- States are finite partial maps `K ⇀ P_fin⁺(V)`.
- `Elem(s) = {(k, s(k))}`: one element per key, whose content is its value set. `Ids = ∅`.
- Ops: `add(k, v)` and `remove(k, v)`. Removing the last value removes the key.
- Obs: `contains(k, v)` and `members(k)`.

This is an honest declaration. "Entry of a map" is the natural element, and every operation changes exactly one element (‖s, s'‖ = 1).

**C-D2, representation R1** (one fact `mm(k, v)` per pair). Element `(k, s(k))` is determined only by all `|s(k)|` facts `mm(k, ·)`. A5 requires each element to be incident to at most `c2` facts, with `c2` independent of the state. That bound fails because `|s(k)|` is unbounded. A6, A4 and A2 all hold. **R1 is rejected.**

**C-D2, representation R2** (one fact `mm(k, b)` with `b ∈ Bytes` encoding the set).
- A5 and A6 hold: `c1 = c2 = 1` and `|Δ| = 2`.
- A4 fails: `contains(k, v)` needs membership inside `b`, and `L` has only `=` and lexicographic `<` on `Bytes`.
- A2 fails: no guard can check that `b` is well formed.

**Every construction fails.** Any construction needs, for each key, either unboundedly many incident facts (failing A5) or a single atom holding the whole set (failing A4 and A2). Hence `¬A(C-D2, S_mm)`.

Now redeclare `Elem` as pairs to get `S'_mm`. This is the same behaviour. R1 passes, so `A(C-D2, S'_mm)`. A further variant `S''_mm` replaces `add`/`remove` with `setMembers(k, b)`, and `members` returns `b` as a `Bytes` value. R2 passes everything for `S''_mm`, and that is the blob.

**Conclusion.** For D2, accommodation depends on the presentation of `S` in two directions. A coarser `Elem` can make an honest structure unaccommodable. A coarser operation set makes the blob accommodable. D2 §3.4 records only the second direction.

**C-D1 survives.** D1's A1 bijects entities and represents relationships as Q-queries (here `Member(entry, v)`), with no per-entity fact bound. A7 counts changed *relationship memberships*, so `add` counts 1 and is represented in O(1) facts. D1's design is the better one here [Informal argument].

**Repair for D2 [Hypothesis].** Measure A5 incidence against `Elem ∪ Rel`, where `Rel` is the set of relationship memberships (as D1 does), and not against elements alone. Alternatively, drop A5 and adopt bit-level locality (§2.3, clause L).

### X2. The client-side τ makes D2's operation dimension vacuous [Counterexample]

D2's `τ_o` is "a client procedure" (§3.2). By §2.5, all extension logic runs *outside* the foundation. A1 constrains only the number of commits (at most 1), the returned value and the resulting state. Nothing restricts how `τ_o` computes Δ.

**Instance (arbitrary computable operation).** `S_f` is a map `K ⇀ ℕ` with the op `apply(k)`: `v := f(v)`, where `f` is any fixed total computable function. Take `f(v)` = "the least prime above 2^v", or any EXPTIME-complete function.
- Construction: `kv` plus the FD guard.
- `τ_apply` reads `v`, computes `f(v)` on the client, and commits `R = {(q(k), v)}`, `Δ = (Del kv(k, v); Ins kv(k, f(v)))`.
- A1–A8 all hold: A5 with `c = 1`, A6 with `|Δ| = 2`, and A2 because the FD is preserved.

So `A(C-D2, S_f)` holds for every computable `f`. On the operation side this is exactly `Accommodation₀` over the `Blob` host (`Vacuity.lean`), restricted to local deltas. The restriction F-001 calls for is missing for operations.

**Instance (rogue non-S transitions).** `S_G` is a grow-only set: ops `add(x)` only, and the observation `contains(x)`. Construct it with `g := ν` and no guards beyond sorting.
- D2's A2 asks only that every admitted commit keeps `α(σ')` in `Inv`.
- A principal with write access commits `Del g(x)`.
- `α(σ')` is still a set, so it is in `Inv`, and A2 holds.
- But `S_G`'s observable guarantee ("once contained, always contained") is broken.

A careful author *could* add the transition guard `← pre g(x), ¬post g(x)`, but A does not require it. In D2, "enforcement" means enforcement of state invariants only.

**C-D1** does not have this problem. Operations are Q-definable updates executed by the core, and only E's exported operations write `Σ_E`. `S_f` is accommodated by C-D1⁻ only if `f` is Q-definable (it is not here), or by C-D1⁺ with `f` as a plug-in (flagged hazardous). D1 enforces operation semantics, and D2 does not.

**Repair [Hypothesis]. A2⁺ (operation closure).** For every admitted commit `σ → σ'`, either `α(σ') ≈ α(σ)`, or there are `o, arg` with `o(α(σ), arg) = (α(σ'), _)`. With A2⁺, `S_f` requires a guard stating `post v = f(pre v)`. That guard exists in `L` only when `f` is `L`-definable, which restores non-vacuity. The price is that the guard must be existential over the arguments, and arguments are atoms that may lie outside the active domain. That is fine when the delta mentions them.

### X3. D2's tree construction relies on the large-atom loophole [Counterexample]

D2 §4.3 orders siblings by fractional `Bytes` keys. Take a sequence of `n` calls to `insertChild(p, 2, ℓ)`, each placing a node just after the first child:
- The key space between the first key `a` and the current second key at least halves each time.
- After `n` inserts, some key has length Ω(n) bits [Informal argument]: there are only 2^m keys of length ≤ m strictly between two fixed keys of bounded length, and each insertion consumes one of them.

So the total stored size is Θ(n²) bits for an n-node tree. A5 and A6 count *facts*, so this passes. Under a byte-level A6′ (D2 §3.3 leaves this open), it passes only with relabelling, and relabelling a sibling block is an `|Δ| = O(deg)` write that the S-operation did not ask for. That violates worst-case A6 (D2 §7.2 concedes "amortized" for this case).

This is the same loophole D2 §3.4 calls "intended" (structure inside atoms). Here the foundation's own canonical construction exploits it. D2 must close the large-atom loophole, and then its tree needs a different order representation. One option is D1's linked `First`/`Next` chain, which costs O(deg) to find position *i*.

### X4. D1's A2 is a uniqueness-of-representation requirement and contradicts D1 §6.4 [Counterexample]

D1 A2: "α restricted to reachable E-states, modulo Id-renaming, is a bijection onto S-reachable valid states modulo Ren_S. No ... spurious E-states."

This requires the representation to be a function of the abstract state, which means it must be **history-independent**. Consequences:

1. **D1 §6.4 workaround is self-refuting.** Take a set spec `S` with ops `insert(x)` and `delete(x)`, and the transition invariant "a deleted Id is never re-observed". D1 suggests adding a history relation `Deleted(x)`. Compare the E-states reached by `[]` and by `[insert a; delete a]`: they are `∅` and `{Deleted(i_a)}`. These are not Id-renaming-equivalent, but both map to the S-state `∅`. So A2 fails. The workaround is valid only if `S`'s *state* is redefined to include the history, which gives a different `S`.
2. **D1 §3.3(1) overstates what passes.** A "redundant auxiliary encoding" passes A2 only if it is a function of `α(s)` up to renaming. Indexes pass. Tombstones, version counters, allocation-order chains and insertion-order-dependent layouts all fail.
3. **Cross-candidate.** D2's fractional-key tree is not a D1-accommodation, since two insertion histories give the same tree with different keys. D2's `Alloc` would also violate A2 if it were stored as facts.
4. **Cost [Hypothesis].** Uniquely represented (history-independent) data structures have known cost penalties in some models. Prior art: Naor & Teague, "Anti-persistence: history independent data structures", STOC 2001; Andersson & Ottmann on uniquely represented dictionaries, around 1995. Both UNVERIFIED as to the exact bounds. If such penalties carry over, D1's A2 imports them silently.

**C-D2 survives.** Its `α` is partial and many-to-one. Information preservation is stated as `α(rep(s)) ≈ s`.

**Repair for D1 [Hypothesis].** Replace bijectivity with "α is surjective onto reachable S-states, and every E-observation factors through α." That is D2's form of no-information-loss together with D1's genericity.

### X18. Builtins and arithmetic as interpreters [Informal argument]

- **C-D1⁺ (P7)** concedes the loophole. Nothing to add, except that X10 shows P7 is needed for the *visible* table and map variants. The hazard therefore cannot be kept optional.
- **C-D2 Int (+, −, order; no recursion through arithmetic).** Clients can supply witness facts that a non-recursive guard checks. Examples: power tables `pow(i, x)` with the check `← pow(i, x), pow(i+1, y), y ≠ x + x`, and bit decompositions `bit(N, i, b)` with a non-recursive `sum` check. Together these let guards inspect the inside of an `Int` atom.
  - Gain is limited: decoding an atom costs Θ(log N) persistent facts, so A5 still bounds the trick per element.
  - Lesson: "atoms are opaque to `L`" is not a semantic barrier. It is a cost barrier that A5 converts into a structural one.

### X12. The query/guard logic is itself an interpreter [Informal argument]

Fix `k`. Let `U_k` be an extension with:
- cell entities with an explicit successor order `Succ`, symbols `Sym(c, a)`, and a program stored as facts `Code(...)`;
- operations given by one fixed FO+LFP formula of arity about `k` that simulates `n^k` steps of the stored program. This is the standard Immerman–Vardi simulation, which needs an order, and `Succ` provides it.

Let `S` have a definable linear order on its entities (an ordered tree has document order), operations computable in time `n^k`, and local changes. Then, informally, `U_k` with `Code := program(S)` meets:
- A1, since entities are cells and relationships are LFP-decodable from an ordered tape;
- A2, since the encoding is canonical given the order;
- A6, since cells persist;
- A7, since the program edits O(k) cells and inserts cells via top-level invention.

**Consequence.**
- On ordered structures, D1's A collapses to "local, identity-preserving, n^k-time, generic" whatever the extension looks like.
- A1's "definable interpretation" does no anti-interpreter work beyond what the complexity class already does.
- The same holds for D2 whenever an ordered atom sort is in definable bijection with the Ids, which an extension can arrange (§5, difference D6).

This is not fatal. Both candidates avoid F-001 because PTIME is not everything, not because interpreters are excluded. That should be stated as the real anti-vacuity mechanism. **Unresolved:** whether `U_k` passes D1's A7 for operations that insert into the middle of a sequence. I believe it does, using linked cells, but I have not written it out.

### X16. A is not invariant under definitional extension of the operation set [Counterexample, D1]

`S_doc` is a map from document id to string, with `get(d)` and `set(d, s)`. In C-D1⁻, strings are atoms, and `A` holds trivially (two facts change per `set`).

`S'_doc` adds `insertChar(d, i, c)`. This is definable as `set(d, splice(get(d), i, c))` and adds no behaviour. Then `¬A(C-D1⁻, S'_doc)` as declared, because `splice` is not Q-definable on atoms. D1's granularity normal form forces character entities instead.

So `A(F, S) ∧ S' = S + derived op ⇏ A(F, S')`. "Accommodating a data structure" is therefore undefined until the operation set is fixed. Reviewers must treat the operation set, not only the state space, as part of the challenge.

D2 passes `S'_doc` through client computation (X2), but only by being vacuous on operations.

---

## 2. Are the theorems tautological? A sharper formulation (Q2)

### 2.1 Both are near-tautological, and both authors say so [Informal argument]

`P(S)` is in effect "S's invariants, updates and observations are definable in F's own logic, with local deltas". `A(F, S)` follows by copying the definitions. The non-trivial residues are:
- (i) that the four visible structures satisfy `P`;
- (ii) the *negative* boundary results (TC is not FO, parity is not FO+LFP, CFI is not FPC);
- (iii) identity-persistence plumbing.

### 2.2 D2's hypothesis is stronger than its own definition requires, and that exposes X2 [Informal argument]

D2's P-c requires updates to be `L`-definable. But D2's A1 lets `τ_o` be any client code. The class D2 actually accommodates is

> `P_D2^true(S)`: `Inv` and observations are `L`-definable, `Elem` is bounded-degree, and every operation is a *total computable* function whose delta is local.

That is far larger than `P`. The theorem understates what A admits, so it says nothing about operation mechanisms. This matters because operation mechanisms are where F-001 vacuity lives.

### 2.3 (X6) D1's "semantic strengthening (ordered case)" is false as stated [Counterexample]

Hypotheses: `str(x)` carries a Q-definable linear order, and the operations are PTIME, generic and local.

**Instance.** An ordered labelled tree with `Int`-valued labels and op `bump(n)`: `label(n) := label(n) + 1`.
- Document order is LFP-definable from `First`, `Next` and `Child`, so the order hypothesis holds.
- `bump` is O(1), generic, changes one relationship membership, and persists identity.

In C-D1⁻, Q returns only active-domain values. `label(n) + 1` is generally not in `adom(s) ∪ adom(in)`, and D1's A3 forbids adding it as an extra parameter (the input translation is fixed by S's own signature). So `¬A(C-D1⁻, S)`.

**Repair.** Add a hypothesis "domain-preserving: `adom(post) ⊆ adom(pre) ∪ adom(in) ∪ invented Ids`", or include an ordered arithmetic sort. Immerman–Vardi concerns queries, not value-creating updates, so the argument in D1 §6.3 does not cover them.

### 2.4 Proposed sharper theorem schema [Definition + Conjectures]

A non-tautological sufficiency claim must name the class of structures *independently of F*. It must also be paired with a soundness ("no hidden power") direction. Proposed shape, with clause names kept as obligations:

1. **(Soundness / non-vacuity.)** `A(F, S) ⇒ S ∈ 𝒞_F`, where `𝒞_F` is an explicit complexity and genericity class stated without F's syntax. For example: generic, PTIME observations, PTIME- or computable-and-*F-checkable* operations, local deltas. Add `∃S. S ∉ 𝒞_F`.
   - D1 has witnesses: increment for D1⁻, and CFI.
   - D2 needs the time hierarchy theorem for observations. On operations it has **no** witness (X2) until A2⁺ is adopted.
   - F-001 is precisely the statement that `𝒞_Blob` is everything.
2. **(Relative completeness.)** `S ∈ 𝒞' ⇒ A(F, S)` for an F-independent `𝒞'`. The candidate class is: finite, generic, domain-preserving, local, PTIME, with states drawn from a class on which FPC captures PTIME.
   - Ordered structures qualify by Immerman–Vardi.
   - I believe classes excluding a fixed minor qualify by Grohe's result. UNVERIFIED as to exact statement and venue: Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure Theory*, 2017.
   - This statement can be **false**, which makes it informative.
3. **(Gap.)** Exhibit `S ∈ 𝒞_F \ 𝒞'` with `¬A(F, S)`, for example CFI. This measures how far the candidate is from semantic sufficiency.
4. **(Context stability.)** If `A_Γ(F, S)` holds in context `Γ` (the installed extensions), and `Γ'` holds no veto over `V_K`, then `A_{Γ∪Γ'}(F, S)`. See X7: this is currently false without an explicit no-veto side condition.
5. **(Presentation robustness.)** If `S` and `S'` are behaviourally equivalent presentations differing in `Elem` or by derived operations, then `A(F, S) ⇔ A(F, S')`. This is currently false for D2 (X1) and for D1 (X16). The likely fix is **L**:
   - **L (bit-level cost locality).** The bits written per operation are at most `c · (bits changed by a fixed reference RAM implementation + log|s|)`.
   - L kills blobs and large atoms *without* trusting `Elem`. Rewriting an m-byte atom costs Θ(m) bits, against O(log n) for the reference.
   - L is presentation-robust because it refers to a reference implementation, not to a declared granularity. The reference itself becomes the trusted artefact, but it is checkable by running it.
6. **(Cost.)** `A_cost(F, S, g)`: each operation costs `O(T_ref · g(n))`. The open problem is for which `g` (polylog?) the visible set is `A_cost`-accommodated (§4, X11).

**Hypothesis.** Clauses 1, 2 and 5(L) together are not tautological for either candidate, and at least clause 2 is provable in Lean for ordered states once evaluation is formalised (D1 T1/T2).

---

## 3. Hidden assumptions (Q3)

| Assumption | D1 | D2 | Concrete consequence | Label |
|---|---|---|---|---|
| Finiteness | yes | yes | Streams, lazy or co-inductive states and infinite relations are excluded. Both state this. | Assumption (both) |
| Determinism | yes (modulo Id) | no (the client chooses) | D1 cannot do "remove any element" or spanning-tree repair (X14). | Counterexample (D1) |
| Closed world | yes | yes | NULL and unknown need encoding. Both say so. | Assumption |
| Decidability / complexity of guards | data complexity poly *for a fixed guard* | same | **Guards are extension-supplied, so combined complexity governs.** Combined complexity of Datalog is EXPTIME-complete (Dantsin, Eiter, Gottlob & Voronkov, ACM Computing Surveys 2001; details UNVERIFIED). A constant-size invariant with a `k`-ary fixpoint costs Θ(n^k) on every commit that touches its vocabulary, and `k` is chosen by the attacker. Example: a 4-ary "synchronised descendant pairs" fixpoint over a dense graph extension's edge relation costs Θ(n⁴) per commit; at n = 10⁴ that is 10¹⁶. | Informal argument |
| Identity creation | fresh = "not in active domain" | fresh = "not in monotone `Alloc`" | D1 allows reuse after deletion (X5 below). | Counterexample (D1) |
| Identity handles | Ids "not printable", yet clients pass them as inputs across operations | Ids visible to readers | D1's G3 claim "no observation depends on which Ids" fails once clients retain handles (X5). | Counterexample |
| Single writer | yes (everything assumes serial execution) | linearizable OCC, no liveness | D2 A1 is stated "in isolation". With contention, `τ_o` may return `Conflict`, which no `S` has as a failure code, and retry may starve. A says nothing about concurrent runs. | Informal argument |
| Time | none | none | Leases, TTL and expiry need a clock as an input parameter. D1⁻ cannot even compare times (no atom order). | Counterexample (D1⁻) |
| Cost | A* = polynomial only | A counts facts, not work or bytes | X3, X11. | Informal argument |
| Trust of extension authors | Invariants of *any* extension bind importers (veto). Plug-ins trusted. | Guards trusted for cost. Owners can install unchecked guards (X8, X9). | X7, X8, X9. | Counterexample |
| Guard installation semantics | unspecified | **a new guard is not checked against the current state** (§2.3) | X8: installing a guard that the current state already violates freezes the store. | Counterexample |
| Atom sorts fixed | yes (D1⁻ equality-only) | yes (Bytes, Int, Bool) | Collations, hashes and floats need a foundation change. Both concede this. | Assumption |

### X5. Identity reuse in D1 [Counterexample]

Spec: D1's ordered tree (§4.3), where node identity is referential and `relabel(n, l)` fails with `absent` if `n` is not a node.

**Trace.**
1. `insertChild(root, 1, a)` returns handle `h = ι(n)`.
2. `deleteSubtree(n)`.
3. `insertChild(root, 1, b)` invents `m`. By P4 ("fresh z ∉ adom(s)"), `ι(m) = h` is allowed, because `h` left the active domain in step 2.
4. `relabel(h, c)`.

In `S`, step 4 fails with `absent`. In `E` it succeeds and relabels `m`. A3's error clause fails on an execution permitted by D1's own semantics. D1's T3 ("unique up to renaming fixing adom(s)") explicitly allows this allocation.

**Fix:** D2's monotone `Alloc`, or a statement that handles never outlive a single operation. The second option makes the tree's `relabel(n, …)` interface unusable.

---

## 4. Composition (Q4)

### X7. Accommodation is not stable under installing other extensions [Counterexample, both]

- **D1.** `E_tree` accommodates `S_tree` in an empty context. Install a bridge `B` holding `Ref(g, n)` with the invariant `∀g n. Ref(g, n) → node(n)`, where `node` is an imported observation of `E_tree`.
  - Then `deleteSubtree(n)` for a referenced `n` returns `inv-violation(B)`, although `S_tree` says it succeeds.
  - A3's failure clause now fails. `A(C-D1, S_tree)` was true and becomes false without any change to `E_tree`.
  - (If "touched" in P5 is read syntactically and does not expand imports, the invariant is not checked at all, and G2 fails instead. Either way something breaks.)
- **D2.** Same construction with a `veto` grant. A7 ("can coexist with any other construction over disjoint vocabulary") is true only for guard sets that do not import `V_K`, and the veto mechanism exists precisely to allow such guards.

**Consequence.** `A` must be indexed by a context, `A_Γ(F, S)`, and composition theorems need a "no-veto-over-`V_K`" side condition (clause 4 of §2.4). Both candidates name veto as a problem (D1 §7.3(2), D2 §7.3). Neither builds it into the *definition* of `A`, so as written `A` is not a property of `(F, S)`.

### X8. Two individually consistent invariants that together freeze the store [Counterexample, both. D2 worse]

**Instance.** `E_tree` is installed with 3 nodes.
- Author X installs bridge `B_X`: `#n. node(n)` is even.
- Author Y installs bridge `B_Y`: `#n. node(n)` is odd.
- Each is satisfiable on its own, and jointly consistent with `E_tree`'s invariants only on the empty tree. `E_tree` forbids the empty tree ("exactly one root").

**D1.** If installation is not checked (D1 does not say), every operation touching tree symbols fails forever. In D1 the effect is confined to the touched symbols and their importers.

**D2.** The effect is **global**:
1. D2 checks *every* installed guard on the post-state of *every* commit (§2.3), and does not check a new guard against the state it is installed in.
2. So after `B_X` and `B_Y` are installed, `g(σ')` is false for every commit, including commits to unrelated relations. T4 only says such commits do not change `g`'s value, and that value is already false.
3. Removing a guard is itself a commit, checked under the same guards, so it is rejected too.

So one principal holding `veto` on one relation (or simply owning one fresh relation and installing `← post r(x)` together with `← ¬post r(c0)`) can permanently brick the store.

**Required repairs (all needed):**
- (a) Check a new guard against the current state at installation.
- (b) Evaluate state guards only over the vocabularies a commit touches.
- (c) Exempt guard removal by the guard's installer from that guard.

Even with (a)–(c), joint *finite* satisfiability of `L`-guards is undecidable (Trakhtenbrot, as D2 notes). So "composition is safe but not live" holds *inherently*, not only in edge cases.

### X9. D2's bootstrap guard does not protect guards per fact [Counterexample, literal reading]

D2 §2.4: a commit touching a fact whose head is in `Meta` is admitted if `GRANT(p, r, write)` holds or `p` owns `r`. For a `Meta` fact, the head *is* the `Meta` identity (`REL`, `GUARD`, ...).

Registering a new relation means inserting `REL(r, p)`, which needs write on `REL`. Write on `REL` (or `GUARD`) is per head, so the same principal can delete any other party's `REL` and `GUARD` facts, which uninstalls their guards. A2 then collapses for every construction.

**Fix [Hypothesis].** Give per-fact ownership to `Meta` facts: a `GUARD(g, ...)` fact can be deleted only by `g`'s installer or by a holder of `GRANT(p, g, admin)`. This adds one more hard-wired rule to the TCB.

### X13. D1's encapsulation conjecture G7 fails when importers retain foreign Ids [Counterexample under per-state renaming]

- `E1` is D1's tree, where `move` keeps the Id.
- `E1'` implements `move(n, p, i)` as `copySubtree; deleteSubtree`, so the moved subtree gets fresh Ids.
- In every state, the two are observationally equivalent up to a per-state Id renaming.
- Importer `B` stores `Ref(g, n)` (Ids are global values in D1). After `move`, `B`'s `Ref` dangles under `E1'` but not under `E1`.

So the two are interchangeable only if bisimulation is required up to a *single renaming fixed across the whole run*. D1 §1.3 / G7 should state that. With that stronger definition, `E1'` is not bisimilar and G7 may survive [Unresolved].

### X14. Choice under composition: graph plus spanning tree [Counterexample, D1]

Compose D1's graph and tree with the cross-invariant "the tree's edges are a spanning tree of the graph", which is LFP-definable.

The composite op `removeEdge(e)` on a tree edge must pick a replacement edge crossing the cut. In general several candidates exist and are not related by an automorphism. D1 has no choice operator, so `¬A(C-D1, S_graph ⊗ S_span)`, although both components and the cross-invariant are accommodated.

D2 survives: the client chooses, and the guard checks spanning-ness.

**Lesson [Informal argument].** Composites of deterministic specifications with definable cross-invariants can be nondeterministic *as specifications*. D1's A8 cannot be closed under composition.

### X17. Cascades require a third extension, because D1 forbids import cycles [Informal argument]

With `B` importing `E_tree` (as in X7), a cascading delete of `Ref`s needs `E_tree` to invoke `B.unlink`, which would require `E_tree` to import `B`. That is a cycle, so it is disallowed.

The cascade must instead be a new operation in `B` (or in a fourth extension). `E_tree`'s own `deleteSubtree` becomes permanently partial. This is D2's "loss of modularity" (§7.4), reproduced in D1 by the acyclic-import rule.

---

## 5. Convergence: evidence or artefact? (Q5)

### 5.1 Why the convergence is weak evidence [Informal argument]

Beyond H-001's own caveats:

1. **The visible set is relational by construction.** A map is a functional binary relation. A table is a relation. A tree and a graph are binary relations with identity. None of the four exercises:
   - value-creating arithmetic (except as an afterthought);
   - time or concurrency *as semantics*;
   - lazy or infinite state;
   - content addressing;
   - versions;
   - approximate or probabilistic observation;
   - mergeable state.

   A designer optimising for these four will converge on "relations + TC + counting" whatever the framing.
2. **The briefs supplied the anti-blob pressure.** Both were told that accommodation is not encoding. With F-001 vacuity in mind (D1 F1, D2 §3.3), an inspectable carrier is the obvious response.
3. **Shared citation base.** Both cite Immerman–Vardi, Aho–Ullman and Abiteboul–Hull–Vianu, and D2 also cites FoundationDB.
4. **The divergences track the briefs.** D2's "constructive / compare ≥3 substrates" brief (with FoundationDB in the prior art) produced concurrency, commit validation and authority. D1's "behavioural" brief produced bisimulation and encapsulation. Agreement follows the shared visible set and prior. Disagreement follows the brief differences.
5. **The convergence is shallower than it looks.** The two converge on the *carrier* (fact set plus identities) and the *logic family* (fixpoint plus counting). They diverge on the *transition mechanism*, which is exactly where F-001 vacuity re-enters (X2). "Converged on the same design" overstates it.

**Hypothesis (test).** Run a third discovery agent with a visible set drawn from a different region, e.g. a priority queue, an append-only log with time, an interval map, a probabilistic sketch. If it still converges on fact sets with core-checked invariants, the evidence strengthens. If it converges on something else, H-001 is visible-set-relative.

**Challenge to H-001's "forces" [Informal argument].** Clause L of §2.4 (bit-level cost locality against a reference implementation), plus identity persistence, already excludes the F-001 blob host *without* core inspection. A blob rewrite costs Θ(n) bits where the reference costs O(log n). A core that provides only atomic multi-key commits, fresh identities and an ordered byte map (no guard language) would then have a non-vacuous accommodation relation. That is H-001's stated refutation condition.

What it would lose is *enforcement against non-cooperating writers* (D2's A2). So H-001 should be weakened: "non-trivial accommodation **with non-cooperative invariant enforcement** forces an inspectable core". Inspectability is forced by enforcement, not by non-vacuity.

### 5.2 Where they actually differ, and which is better supported

| # | Axis | D1 | D2 | Better supported | Why |
|---|---|---|---|---|---|
| D1 | Who computes transitions | core (Q-definable updates) | client (ground Δ) plus core guards | **D1 for enforcement, D2 for choice and concurrency.** A hybrid (D2 with A2⁺) is best | X2, X14 |
| D2 | Concurrency | serial | linearizable OCC, value-based read sets | D2 | D1 ignores it. D2's value-based validation avoids write skew, because guards run on the real pre-state at commit time |
| D3 | Invariants | single-state only | state, transition and authority guards | D2 | D1 §6.4 has to fall back on history relations, which contradicts its own A2 (X4) |
| D4 | Identity freshness | not in active domain (reuse allowed) | monotone `Alloc` | D2 | X5 |
| D5 | Information preservation | bijection (canonical representation) | `α(rep s) ≈ s`, many-to-one α | D2 | X4 |
| D6 | Atom sorts | D1⁻ equality only (D1⁺ plug-ins) | ordered `Bytes`/`Int`, `+`/`−` | D2 for coverage. D1 for genericity purity | X10. D2's order lets extensions make Ids ordered through data; that breaks nothing formally but bypasses the genericity story |
| D7 | Locality measure | relationship memberships changed | facts per element (A5) plus facts per op (A6) | D1 | X1 |
| D8 | Anti-blob mechanism | definability (A1) plus atom opacity | bounded degree (A5) | Neither alone. Bit-level L is better | X1, X3, X12 |
| D9 | Sibling order | linked `First`/`Next` (canonical, O(deg) positions) | fractional keys (history-dependent, Θ(n)-bit growth) | D1 on correctness, D2 on positional cost | X3, X11 |
| D10 | Authority | static namespaces, export-only writes | reflective guards-as-data with grants | D1 is simpler and safer as written. D2 is more expressive but currently brickable | X8, X9 |
| D11 | Composition of foreign writes | impossible (writes only through imported operations) | possible with grants | D1 | A grant-based foreign write is exactly the rogue transition in X2 |

---

## 6. Visible-set structures handled incorrectly or at unacceptable cost (Q6)

### X10. D1⁻ fails ordered variants of the map and the table [Counterexample]

- **Sorted map.** `S_sm` is a map over `Int` keys with observers `range(k1, k2)` (as a sequence) and `next(k)`.
  - D1⁻ atoms support equality only, so no Q-query can compare keys. An explicit order chain cannot be maintained either: `put(k, v)` must find `k`'s predecessor, which takes a comparison.
  - `¬A(C-D1⁻, S_sm)`.
- **Table with range selection or SUM.** `σ_{age > 30}(T)` and `SUM(salary)` are not Q-definable on equality-only atoms. Q's `Num` is cardinalities only.
  - D1 §4.2 quietly restricts relational algebra to equality selections.
  - The "relation/table with schema" as normally understood (comparison predicates) needs P7, which D1 itself flags as the blob re-entry point.
- **D2 survives.** It has ordered `Int`/`Bytes` with comparison and stratified aggregation.

### X11. Cost blow-ups [Informal argument; instances concrete]

1. **D1 tree, invariant re-evaluation.**
   - `insertChild` touches `Child`, so the acyclicity and reachability LFP invariants are re-evaluated.
   - On a path-shaped tree, `Child⁺` has n(n−1)/2 tuples.
   - Building an n-node path costs Σ Θ(i²) = Θ(n³) tuple derivations without incremental maintenance. At n = 10⁵ that is about 3×10¹⁴. Native cost is O(n).
   - D1 G4 and A* accept this as "polynomial".
2. **D1 positions.** `pos(c) = 1 + #a. Next⁺(a, c)` materialises `Next⁺` over sibling lists. A node with 10⁵ children gives about 5×10⁹ tuples for one `children(n)` observation, against O(deg) natively.
3. **D2 tree `move`.**
   - D2 §4.3 rejects an explicit `anc` relation because `move` would rewrite O(s·d) facts, violating A6, and concludes "(c) TC in guards is forced".
   - But any incremental evaluator that *materialises* `anc` does the same O(s·d) work on `move`. DRed-style over-deletion removes every `anc` tuple through the moved subtree.
   - An evaluator that does *not* materialise it re-checks reachability at O(n) per commit, unless it specialises the check to "walk the ancestors of p′". That specialisation relies on the FD guard and is structure-specific code in the TCB.
   - The "forced" conclusion is correct for *expressiveness* under A3 + A6. As a cost argument it is an accounting artefact: the work moves from Δ into the evaluator, which A does not measure.
4. **D1 graph `dist`.** An LFP over `(u, v, d)` has Θ(n³) tuples for one pair query, against O(n + m) for BFS.
5. **Lower-bound context [Known].** Cell-probe bounds for dynamic connectivity (Ω(log n), Pătraşcu–Demaine, as surveyed in `mathematical-foundations.md` §12.1) show that *some* overhead is unavoidable for dynamic graph invariants. The candidates' overheads are polynomial, not logarithmic.

**Hypothesis.** Under clause 6 of §2.4 with `g = polylog`, neither candidate accommodates D1's ordered tree (with its invariants as stated) unless the evaluator contains a specialised dynamic-forest structure, such as link-cut trees (Sleator & Tarjan; confident it exists). That would put structure-specific code in the TCB, which both candidates try to avoid.

---

## 7. Generic classes likely to defeat both (Q7)

Each class is stated mathematically. None is designed around a named data model.

- **C1 (definability gap) [Known + Informal argument].** Let `𝒦` be an isomorphism-closed class of unordered finite τ-structures, and `q` an isomorphism-invariant, PTIME Boolean query on `𝒦` not definable in FPC. For `𝒦` = all finite graphs such a `q` exists (Cai–Fürer–Immerman 1992). Let `S_q` have states `𝒦` with local edit operations and the observer `q`.
  - `¬A(C-D1, S_q)`.
  - `¬A(C-D2, S_q)` when no ordered atom sort is in definable bijection with the entities.
  - D2 escapes only by storing a client-chosen order (§5, D6). Then the order-invariance of `q`'s `L`-definition is an *undecidable* proof obligation, so the genericity guarantee is lost.
- **C2 (identity by an undefinable equivalence) [Informal argument].** `S_≡` is a finite set of entities, each owning a substructure. The invariant is "no two entities have ≡-equivalent substructures", and the op is `insert-if-new`, where `≡` is, for example, isomorphism of finite graphs.
  - By C1-style arguments, `≡` is not FPC-definable (the CFI pairs).
  - D1: the invariant is not in Q, so `¬A`.
  - D2: clients can compute canonical forms off-core and store them as atoms. No guard can verify those forms, so a rogue commit inserts a duplicate class and A2 fails. **Both fail.**
- **C3 (atom-internal functional invariants) [Informal argument].** Invariants `∀x. h(attr(x)) = g({attr(y) : R(x, y)})` where `h` or `g` lies outside the fixed builtin closure. Examples are hash-linked or checksummed structures, and collation-sorted keys.
  - Both fail, unless the foundation is extended by pure builtins (D1 P7, D2's "pluggable builtins"). Each such builtin re-opens the blob loophole.
  - Clause L of §2.4 is the only mechanism found here that tolerates builtins without being vacuous.
- **C4 (domain-generating updates) [Counterexample for D1⁻].** Operations whose post-state contains atoms outside `adom(pre) ∪ adom(in)` (arithmetic, concatenation). D1⁻ fails (X6). D2 handles `Int ±` only.
- **C5 (nondeterministic or choice specifications) [Counterexample for D1].** Operations `o ⊆ Σ × Arg × Σ` that are not functional modulo automorphisms. D1 fails (X14). D2 survives.
- **C6 (specifications given by concurrent histories) [Hypothesis].** Specs whose allowed histories are not the linearisations of any sequential spec. Both fail *if* the spec's concurrency must coincide with the foundation's own. Both survive if replicas are modelled explicitly as data. Unresolved which reading the programme intends.
- **C7 (cost-preserving dynamic invariants) [Hypothesis].** Specs with a recursive invariant (acyclicity, connectivity) and operations whose reference cost is polylog. Under `A_cost` with polylog overhead, both fail unless the evaluator embeds a specialised dynamic algorithm (X11).
- **C8 (coarse elements with collection-valued content) [Counterexample for D2].** `Elem` kinds whose content is an unbounded finite collection (X1). D2 fails. D1 survives.
- **C9 (infinite or co-inductive states) [Assumption boundary].** Both exclude these by assumption.

---

## 8. What survives, and recommended repairs

**Survives scrutiny [Informal argument]:**
- Both candidates' negative boundaries (TC is not FO; CFI; Trakhtenbrot for composition).
- D1's definable-interpretation framing of entities and relationships, and its relationship-level locality.
- D2's monotone `Alloc`, transition guards, many-to-one α, and value-based commit validation.
- Atomicity, and invariant preservation for *single-context* extensions (D1 G1/G2, D2 T1/T2). These are straightforward inductions, consistent with `Spec.reachable_inv`.

**Must change before Stage 1:**
1. Index `A` by context, and add a no-veto side condition (X7).
2. D2: adopt A2⁺ (operation closure), or concede that operations are only behaviourally accommodated (X2).
3. D2: check guards at installation, localise guard checking to touched vocabularies, and protect `Meta` per fact (X8, X9).
4. D1: switch to monotone freshness (X5), and replace the A2 bijection with surjection plus factorisation (X4).
5. D1: drop "semantic strengthening" or add the domain-preserving hypothesis (X6).
6. Both: replace granularity-relative locality with bit-level, reference-relative locality (clause L), or prove it equivalent on honest specifications (X1, X3, X16).
7. Both: state the theorem in the two-sided, F-independent form of §2.4.
8. H-001: weaken "forces" to "forces, given non-cooperative enforcement" (§5.1).

**Lean targets suggested by this review (statements only):**
- **R1-T1 (X8, D2 brick).** For the D2 commit semantics as written, there exist two guards `g1`, `g2` over a fresh relation `r` and a reachable state `σ` such that `σ ⊭ g1 ∧ g2`, and for every later commit, `commit σ p R Δ = .err`.
- **R1-T2 (X5).** Under "fresh ∉ adom", there exists a trace of D1's tree spec on which the representation's `relabel` succeeds and the spec's fails.
- **R1-T3 (X2).** For every total `f : ℕ → ℕ`, there is a D2 construction satisfying A1–A7 for `S_f`. This is a corollary of `blob_accommodates` restricted to single-fact deltas.

---

## 9. Claim index

| Claim | Label |
|---|---|
| X1, X2, X3, X4, X5, X6, X7, X8, X10, X13 (per-state renaming), X14, X16 | Counterexample |
| X9 | Counterexample (to the literal text) |
| X11, X12, X17, X18; §2.1, §2.2; §5.1 | Informal argument |
| Repairs A2⁺, clause L, `Meta` per-fact ownership, the H-001 weakening, C6, C7, the X11 cost hypothesis (§6) | Hypothesis |
| The §2.4 schema | Definition + Conjectures |
| G7 under a fixed global renaming; full write-up of `U_k` locality; the intended reading of C6 | Unresolved |
| Grohe excluded-minor capture; Naor–Teague / Andersson–Ottmann bounds; Dantsin et al. combined complexity | UNVERIFIED citations |
