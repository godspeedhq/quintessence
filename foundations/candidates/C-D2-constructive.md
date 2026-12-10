> **Status (2026-12-10):** Candidate under investigation, **not frozen**. It has known defects, recorded in `research/counterexamples/R1-adversarial-review.md` and `research/stages/stage-01-reduction.md`. This file is kept as written. Repairs belong in a new candidate version.

# C-D2 — A Constructive / Representational Foundation Candidate

Status: discovery draft (agent D2). Written independently of D1, without access to sealed challenges.
Allowed worked examples: (1) a finite key-value map, (2) a finite relation/table with a schema, (3) a rooted, ordered, labelled tree, (4) a directed labelled graph. No other data model was used as a design target.

## 0. Claim-classification legend

Every substantive claim carries one tag:

| Tag | Meaning |
|---|---|
| **[D]** | Definition: stipulated, not true or false |
| **[A]** | Assumption: taken as given; the results depend on it |
| **[H]** | Hypothesis: a testable claim I believe but have not established |
| **[C]** | Conjecture: a precise mathematical statement that is open here |
| **[IA]** | Informal argument: reasoning, not a proof |
| **[CE]** | Counterexample: a concrete case that refutes or bounds a claim |
| **[U]** | Unresolved question |

Citation policy: I cite only results I am confident exist. Where I am unsure of the exact attribution or the details, the citation is marked UNVERIFIED.

### 0.1 Headline findings (read these first)

1. **[IA]** The *storage substrate* matters less than the starting framing assumed. Ordered byte maps, fact sets, record heaps and path maps can encode each other cheaply: an O(1) factor per element (§2.1). Three components carry the weight: (a) **what the foundation can see** (the guard and query language), (b) **identity** (abstract, fresh, never reused), and (c) **who may veto which transitions** (authority). I keep the constructive framing, but the "smallest stored substrate" alone is not the right minimality target. Recorded as a partial abandonment of the framing.
2. **[IA]** Once concurrency and non-cooperating clients are modelled, the irreducible transition primitive is a **validated, guarded, multi-fact commit**: a compare-and-swap whose comparand is a *predicate* over the state. Multi-key atomicity can be derived for *cooperating* clients. It cannot be derived *under an authority boundary* (§5.5).
3. **[IA]** Order on keys is **not** semantically fundamental: it is derivable through linked facts. It is a **cost primitive**, and it can be confined to *some atom sorts*. Order on **identities** is deliberately absent, so that identities carry no information. As a consequence, enumeration is set-valued (non-deterministic as a sequence).
4. **[IA]** Namespaces are **derivable**: relation symbols are fresh identities. Authority is **not** derivable from the data alone; it needs a principal input to the commit and a fixed bootstrap guard.
5. **[CE]** Identity-preserving subtree *move* in a tree forces the invariant language to include **transitive closure** (or an equivalent recursion). First-order guards are not enough without either losing identity or breaking delta-proportionality (§4.3).
6. **[IA]** My accommodation definition blocks opaque-blob encodings mainly through *bounded-degree decomposition* and *delta proportionality*, **not** through observability. Observability alone fails, because Datalog over ordered domains captures PTIME and can parse a fact-encoded blob (§3.3).
7. **[IA]** The conjectured sufficiency theorem is close to tautological: "F accommodates what F's guard and query language can define." Its real content moves to two questions: is that language the right boundary, and do cost bounds hold? I say so explicitly (§6).

---

## 1. First-principles working definitions

Fix a countably infinite set **I** of *identities* and a family of *atom sorts* `A = ⊎_s A_s`. Each `A_s` is a countable set with decidable equality. **[D]**

1. **Information [D].** Relative to a set of distinguishable alternatives `X`: knowing which element of `X` (or which equivalence class under an observational equivalence `≈`) obtains. A process *preserves information* about `x` if its output determines `x`'s `≈`-class.
2. **Data [D].** A finite, inspectable representative of information: a finite object built from atoms and identities, given in a form the system can store and compare.
3. **Structure [D].** The part of data that is invariant under renaming of identities and is checkable by the system. Formally, a structure is a finite relational structure (a finite set of facts over `A ∪ I`) taken up to identity-permutation, together with the predicates that delimit the admissible ones.
4. **Identity [D].** An element of `I`. It supports only equality and freshness. It has no order, arithmetic or internal parts. Two entities are *the same* iff they have the same identity, regardless of their attributes. *Value identity* (sameness by content) is a separate, derived notion: equality of atoms, or of structures up to isomorphism.
5. **Relationship [D].** A fact: a finite tuple `(r, u1, …, un)` with `r` a relation symbol and `ui ∈ A ∪ I`. A relationship *between entities* is a fact mentioning two or more identities.
6. **State [D].** A pair `σ = (F, Alloc)`. `F` is a finite set of facts. `Alloc ⊆ I` is the finite set of identities ever allocated, with `ids(F) ⊆ Alloc`.
7. **Observation [D].** A function `obs : State → O` that is (i) total, (ii) deterministic up to the choice of representative of a set, and (iii) *equivariant*: `obs(π·σ) = π·obs(σ)` for every permutation `π` of `I` that fixes atoms. An observation never changes the state.
8. **Operation [D].** A partial function `op : State × Arg → (State × Ret) + Fail`. Its only allowed non-determinism is the choice of fresh identities.
9. **Valid state transition [D].** A pair `(σ, σ')` such that (a) `σ'` arises from `σ` by one commit (§2.3), (b) every installed guard accepts `(σ, σ', principal)`, and (c) `Alloc ⊆ Alloc'`.
10. **Invariant [D].** A predicate `φ` on states such that, if `φ(σ)` holds and `(σ, σ')` is a valid transition, then `φ(σ')` holds. An *enforced* invariant holds for every valid transition regardless of who proposes it. A *maintained* invariant holds only for transitions issued by cooperating code. This distinction is central (§3, §7).
11. **Persistence [D].** A property of an implementation relative to the abstract semantics. After a commit is acknowledged as successful, every later observation reflects a state reachable from the committed state through valid transitions. Crashes neither undo it nor partially apply it. Persistence is a *refinement obligation*, not a structural primitive.
12. **Composition [D].** (a) *Structural*: the disjoint union of two states over disjoint relation vocabularies, plus optional cross-facts. (b) *Guard composition*: the conjunction of guard sets. (c) *Transition composition*: the sequential composition of commits, which is not itself atomic, or the merger of two deltas into one commit, which is atomic when it is defined.
13. **Information loss [D].** A map `f : X → Y` loses information about `≈` if there exist `x ≉ x'` with `f(x) = f(x')`. A representation `rep : S-states → F-states` with abstraction `α` is *lossless* iff `α(rep(s)) ≈_S s` for all `s`.
14. **Structure vs semantics [D].** *Structure* is what the foundation can store, see (through its query language), and enforce (through guards). *Semantics* is the interpretation `α` together with the meaning humans or programs attach to atoms and relation symbols. **[IA]** A foundation can guarantee structural accommodation only. Semantic fidelity (for example, that a label "price" means a price) is outside any foundation's authority.

---

## 2. Candidate foundation C-D2

### 2.1 Substrate comparison (at least three options)

| | Substrate | Stored object | Identity | Order | Built-in invariants |
|---|---|---|---|---|---|
| **S-A** | Ordered partial map over byte keys (in the style of FoundationDB) | `Bytes ⇀ Bytes`, lexicographic order | none (minted via counters or versionstamps) | primitive, total on keys | single-valuedness per key |
| **S-B** | Finite set of facts over atoms and abstract identities | finite `F ⊆ (A ∪ I)^+` | primitive, abstract | none on `I`; optional per atom sort | none |
| **S-C** | Identity-indexed record heap | `I ⇀ (Label ⇀ A ∪ I)` | primitive | none | single-valuedness per `(id, label)` |
| **S-D** (devised) | Path map ("free hierarchical map") | `(A ∪ I)* ⇀ A ∪ I ∪ {•}` with prefix closure | path = identity | none | prefix closure |

**Mutual encodings [IA]** (overhead is per stored element):
- S-B → S-A: a fact becomes a key, encoded with an order-preserving, self-delimiting tuple codec, and the value is empty. Overhead is O(1) facts per fact, plus O(length) bytes. FoundationDB's tuple layer does exactly this (I am confident it exists; I have not re-verified the details of its codec).
- S-A → S-B: one binary relation `kv(k, v)` with a functional-dependency guard and an ordered atom sort `Bytes`. Overhead is O(1).
- S-C → S-B: ternary facts `(id, label, val)` with an FD guard `(id, label) → val`. Overhead is O(1).
- S-B → S-C: reify each n-ary fact as a fresh identity with n labelled fields, plus a uniqueness guard. Overhead is ≤ n+1 records per fact.
- S-D → S-B: facts `(path_prefix, step)` plus a prefix-closure guard. S-B → S-D: put each fact under a path. In both directions identity becomes positional (see the CE below).

**Which is more fundamental?** The argument for S-B **[IA]**:
- (i) *Assumption strength.* S-A, S-C and S-D are each S-B with one specific invariant built in (FD, FD, prefix closure) and, for S-A, a specific order. S-B builds in none, and those invariants become opt-in guards. Ordering substrates by "built-in invariants", S-B is the least committed.
- (ii) *Visibility.* In S-A, structure lives inside key bytes, which the store does not interpret. Any foundation-level guard would have to parse keys, which means adding the tuple structure back (§2.6). S-A plus guards collapses into S-B plus order.
- (iii) *Identity.* S-A has no abstract identity. Minted identities (counters) are atoms, so they carry allocation-order information that observers can exploit (§5.1). S-D makes identity positional.
- **[CE]** *Against S-D.* Move a subtree in a path-map tree: every descendant's path changes, so every descendant's identity changes. Identity-preserving move is impossible without adding separate identities, at which point S-D becomes S-B.
- **[CE]** *Against S-C as the base.* A set-semantic relation without row identity (for example `R = {(1,'a'),(2,'b')}`) has to mint a spurious identity per row and add a uniqueness guard. The structure then contains identities that S does not have. Abstraction can hide them, but they are not *minimal*.
- *Honest counterpoint.* Under a **cost** metric, S-A may be "more fundamental". It is implementable with one ordered index, and its order gives range scans and prefix hierarchies for free. S-B needs one or more indexes per access pattern to match it. The two are inter-encodable at O(1) overhead, so the choice between them is a choice of **which metric**, not of expressiveness. **[H]**

**Decision:** C-D2 uses S-B, with order confined to atom sorts.

### 2.2 Primitive structures

- **P1. Universe [D].** `U = A ⊎ I`. Atom sorts are a **fixed, small** foundation set: `Bytes` (equality plus lexicographic order), `Int` (equality, order, +, −), and `Bool`. Atoms are **opaque** to the query and guard language: no decomposition, slicing or parsing builtins. Identities support equality only. **[A]** These sorts suffice for the four examples. Whether they suffice in general is an open boundary (§6.3).
- **P2. State [D].** `σ = (F, Alloc)`, with `F` a finite set of facts. A fact is a tuple `(r, u1…un)` whose head `r ∈ I` is a *relation identity*. `Alloc` is monotone. A small **reserved vocabulary** `Meta = {REL, GUARD, GRANT, NAME}` of identities is fixed at genesis.

### 2.3 Primitive operations

- **P3. Fresh.** Inside a commit, the delta may contain identity *binders* `ν x1…xk`. At commit time each `xi` is replaced by an identity in `I \ Alloc`, and those identities are added to `Alloc`. **[D]**
- **P4. Observe.** `observe(p, q, σ)` evaluates a query `q ∈ L` (the language of §2.5) on the principal-visible part `vis_p(σ)` of the state, and returns a finite set of tuples. The minimal semantic primitive is "return `vis_p(F)`". Every query is then a derived pure function over that snapshot. Indexed evaluation is a **cost primitive** that the foundation offers so that clients do not pay O(|F|). **[D]/[IA]**
- **P5. Commit.** `commit(p, R, Δ)` with:
  - `R`: a finite set of *read assertions* `(q_i, expected_i)`, each meaning "query `q_i` currently returns exactly `expected_i`";
  - `Δ = (ν x̄; Del; Ins)`: finite sets of ground facts, where `Ins` may mention the binders `x̄`.

  Semantics **[D]**: let `F' = (F \ Del) ∪ Ins[x̄ := fresh]` and `σ' = (F', Alloc ∪ fresh)`.
  ```
  if ∃i. eval(q_i, vis_p(σ)) ≠ expected_i          → Conflict(i),      σ unchanged
  else if ∃g ∈ guards(σ). ¬ g(σ, Δ, σ', p)         → Violation(g, w),  σ unchanged
  else                                              → Ok(fresh), state := σ'
  ```
  Guards are read from `σ` (the pre-state), so a commit that installs a guard is checked under the old guards; the new guard governs later commits. **[D]**
  Clients may also see **Unknown** (lost acknowledgement). The foundation offers no extra primitive for this. Idempotence is derived by including a client-fresh marker fact in `Ins` and checking for it afterwards. **[IA]** (FoundationDB documents a `commit_unknown_result` condition of this kind; I am confident of the concept and have not re-checked the exact name.)
- **Concurrency semantics [D].** Commits are linearizable: there is a total order of successful commits consistent with real time. The `R` validation is *value-based* (it compares query results, not versions), so no clock or version primitive is needed.

### 2.4 Invariants and guards

- **P6. Guards [D].** A guard is a denial `← body` (it fails when `body` is derivable) in the language `L` of §2.5. Its vocabulary is `pre(·)`, `post(·)` (the state relations before and after), `del(·)`, `ins(·)` (the delta), and `principal(p)`.
  - *State invariants* mention only `post`.
  - *Transition constraints* (append-only, immutable-once-written, no-reuse) mention `pre`, `post`, `del` and `ins`.
  - *Authority rules* mention `principal`.

  One mechanism covers all three. Guards are stored as facts `GUARD(g, rule-atoms…)` and interpreted by the foundation.
- **Bootstrap guard [D]** (the only hard-wired guard): a commit whose `Del ∪ Ins` touches a fact with head in `Meta`, or with head `r` such that `REL(r, owner)` holds, is admitted only if `GRANT(p, r, write)` holds, or `p` is `r`'s owner. Installing a guard whose body mentions relation `r` requires `GRANT(p, r, veto)` (see §7.3 for why *veto* is an authority).

### 2.5 Permitted computational mechanisms (one language, `L`)

**[D]** `L` = stratified Datalog with negation, plus:
- (a) a built-in transitive-closure / recursion fixpoint (Datalog provides it natively);
- (b) comparison builtins on ordered sorts, and `+`/`−` on `Int`, but **no recursion through arithmetic** (any rule that creates a new `Int` value must be non-recursive). This restriction is what makes termination hold;
- (c) stratified aggregation `count`, `min` and `max` (`sum` is non-recursive only);
- (d) evaluation over the active domain plus the constants in the query.

**Properties [IA]/[H]:**
- Every query terminates, with polynomial *data* complexity. **[H]** This is standard for stratified Datalog¬. With the restricted arithmetic I believe it still holds, but I have not proved it here.
- `L` is equivariant (generic) with respect to `I`.
- On structures with an ordered atom sort, Datalog/LFP-style languages capture PTIME queries (Immerman 1986; Vardi 1982; I am confident in the result and less sure of the exact theorem form for this exact language: UNVERIFIED for `L`).

The **same** `L` serves queries (P4), read assertions (P5) and guards (P6).

**Mechanisms forbidden inside the foundation [D]:** client code, general recursion over values, I/O, clocks, randomness. All extension logic runs *outside* the foundation and interacts only through `observe` and `commit`.

### 2.6 Composition rules [D]

- **Vocabulary.** Each construction allocates its relation symbols as **fresh identities**. Two constructions therefore never collide.
- **Guard conjunction.** The installed guards are the union of all extension guards plus the bootstrap guard.
- **Cross-structure facts.** These live in a relation that one of the two extensions owns, or a third party owns, and require read grants on both.
- **Delta merging.** `Δ1 ⊕ Δ2` is defined iff `Ins1 ∩ Del2 = Ins2 ∩ Del1 = ∅` and the binders are disjoint. A merged commit carries `R1 ∪ R2`.

### 2.7 Extension contract [D]

An extension `E` consists of:
1. a vocabulary `V_E` of fresh relation identities, plus `NAME` facts giving human-readable names (namespaces are therefore *derived*);
2. guards `G_E` in `L`, over `V_E` and declared imports;
3. views (named `L` queries);
4. a client-side operation library that uses only `observe` and `commit`;
5. `GRANT` facts.

Installation is one commit by an authorized principal.

**The foundation guarantees to `E`:**
- vocabulary isolation: no write to `V_E` without a grant;
- atomic, all-or-nothing commits;
- enforcement of `G_E` against **every** principal;
- fresh identities are never reused;
- equivariance.

**`E` promises nothing to the foundation**, so the foundation's guarantees must not depend on `E` behaving well. The exception is guard cost (§7.2).

### 2.8 Authority boundary [D]

The TCB consists of: the state, the commit algorithm, the evaluator for `L`, the bootstrap guard, and the `vis_p` read filter. The read filter is driven by `GRANT(p, r, read)` and is also expressible as an `L` predicate. Everything else is outside the boundary.

Principals are atoms, authenticated outside the foundation. **[A]**

---

## 3. Accommodation `A(F, S)`

### 3.1 Data structure specification [D]

`S = (Σ, ≈, Inv, Ops, Obs, Elem, Ids, ‖·‖)`:
- `Σ`: a set of states, with observational equivalence `≈`;
- `Inv ⊆ Σ`: the valid states;
- `Ops`: partial operations `Σ × Arg → (Σ × Ret) + Fail_S`, where `Fail_S` is a finite set of failure codes;
- `Obs ⊆ Ops`: the state-preserving operations;
- `Elem(s)`: a finite set of *elements* (entries, rows, nodes, edges…) that decomposes the state;
- `Ids(s) ⊆ Elem(s)`: the elements that have *abstract* identity, as opposed to value identity;
- `‖s, s'‖`: the change measure, defined as the number of elements added, removed or modified.

**[A]** The specification, including the choice of `Elem`, is given externally. This is the weak point exploited in §3.4.

### 3.2 Definition [D]

`A(F, S)` holds iff there exists a construction `K = (V_K, G_K, rep, α, τ, ι)` with the following components:
- `V_K`: fresh relation identities;
- `G_K`: guards in `L` over `V_K`;
- `α`: a partial abstraction from F-states to `Σ`;
- `τ`: a translation from each `o ∈ Ops` to a client procedure;
- `ι`: a per-state injection from `Ids(s)` into `I`.

`K` must satisfy all of the following. A1–A7 give `A`. A1–A8 give strict accommodation `A⁺`.

- **A0 Foundation invariance.** `K` is installed by commits only. The definition of F is unchanged.
- **A1 Refinement (including failure).** For every F-state `σ` satisfying `G_K` with `α(σ) = s ∈ Inv`, and every `o`, `arg`, running `τ_o(arg)` in isolation from `σ` does the following:
  - If `o(s, arg) = (s', ret)`, then `τ_o` performs at most one commit, ending in `σ'` with `α(σ') ≈ s'`, and returns `ret`.
  - If `o(s, arg) = Fail(c)`, then `τ_o` returns `c` and `σ` is unchanged.

  Observations perform zero commits.
- **A2 Enforcement (non-cooperative closure).** For every `σ` with `α(σ) ∈ Inv` and **every** commit admitted by F, from any principal and not only through `τ`, the resulting `σ'` satisfies `α(σ')` defined and in `Inv`. Equivalently, `Inv ∘ α` is an F-enforced invariant.
- **A3 Identity.** For each `s = α(σ)`, `ι_s : Ids(s) → I` is injective. It is stable across operations: if element `e` persists from `s` to `s'`, then `ι_{s'}(e) = ι_s(e)`. And `α` is equivariant: `α(π·σ) ≈ α(σ)`, with identities renamed through `π`.
- **A4 Native observability.** Each `o ∈ Obs` is `post ∘ eval(q_o)` for some `q_o ∈ L`. Here `post` is drawn from a fixed, finite, structure-independent library: sort a set of tuples by an ordered column, or project. In particular, the foundation and every other authorized extension can see S's elements and relationships.
- **A5 Bounded-degree decomposition.** There exist constants `c1, c2` (independent of the state) and an incidence relation between facts of `σ` and `Elem(α(σ))` such that:
  - each fact is incident to ≤ `c1` elements;
  - each element is incident to ≤ `c2` facts;
  - each element's content (up to `≈`) is determined by its incident facts together with the identities they mention.
- **A6 Delta proportionality.** Every commit issued by `τ_o` has `|Del| + |Ins| ≤ c3 · (‖s, s'‖ + 1)`.
- **A7 Composability.** `G_K` mentions only `V_K` (plus explicitly declared imports). Hence `K` can coexist with any other construction `K'` over disjoint vocabulary, and both A1–A6 remain valid (see Lean target T5).
- **A8 Independence preservation (strict only).** If `o1(a1)` and `o2(a2)` commute in S and touch disjoint elements, then the read assertions of `τ_{o1}` are unaffected by the delta of `τ_{o2}`, and vice versa. Concurrent execution therefore cannot produce a `Conflict` between them.

### 3.3 How the definition blocks the opaque blob plus external interpreter [IA]

Encoding: the whole S-state is serialized into one `Bytes` atom inside one fact `(blob_r, b)`, and the client interprets it.

- **A5 fails.** One fact is incident to *all* elements, so `c1` is unbounded.
- **A6 fails.** Every operation rewrites the whole blob: `|Δ| = 2` facts but O(|s|) bytes. *Caveat:* A6 counts facts, not bytes. Without A5 a blob would pass A6, so A5 is doing the work here. One could add a byte-level A6′; I leave this open. **[U]**
- **A4 fails.** Atoms are opaque to `L`, so no `q_o` can extract an element from `b`.
- **A2 fails.** No guard can inspect `b`, so any principal with write access can store a `b` that decodes to an invalid state, or to nothing.
- **A3 fails** for structures with abstract identity: those identities would be bytes inside `b`, not elements of `I`.
- **A8 fails.** All operations conflict on the single fact.

**Second attack: the fact-encoded blob.** One fact `(byte_r, blob, pos, byte)` per byte, with positions in an ordered sort, plus an `L` program that parses the byte sequence. Because `L` has ordered sorts and recursion, I believe a parser for a context-free serialization *is* expressible (PTIME capture). **A4 and A2 can therefore be passed.** **[H]** A5 is what blocks it: an element of size `m` bytes is incident to `m` facts, which is not bounded independently of the data.

### 3.4 What it fails to block (honest limits)

- **[CE] Spec gaming.** A designer can declare `Elem(s) = {s}`, a single element. A5 and A6 then become vacuous, and a blob passes. `A` is only as good as an honest `Elem`. A possible fix is to require `Elem` to be the *finest* decomposition under which `Ops` are definable. I have not formalized this. **[U]**
- **[IA] Large atoms.** An element whose content is one huge `Bytes` atom (for example a document stored as a single string) passes. `A` treats atom content as uninterpreted *semantics*, not structure. This is intended, but it means "structure inside atoms" escapes the definition.
- **[IA] Perverse but bounded encodings.** Gödel-style encodings of positions into `Int` atoms satisfy A5 and A6 if each element uses O(1) facts. `A` rules out unbounded opacity, not obfuscation.
- **[IA] Cost.** A1 to A8 bound the *number of facts touched*, not guard-evaluation time or query time. An accommodation can be correct and still asymptotically slow (§7.2). A cost-graded `A_cost` would add: each `τ_o` costs `O(T_S(o) · polylog |σ|)` relative to a reference RAM implementation. Not yet established for the four examples. **[U]**
- **[IA] Semantics.** Labels and meanings remain unchecked.
- **[IA] Multi-step operations.** S-operations that are not single atomic steps (long-running transactions, blocking operations) fall outside A1.

---

## 4. Constructions of the four visible structures

Notation: `r := ν` means a fresh relation identity allocated at installation. Facts are written `r(u1,…)`. A guard `← body` is a denial.

### 4.1 Finite key-value map `M : K ⇀ V`

- **Installation.** `kv := ν`. Facts: `kv(k, v)`, with `k ∈ A_{sK}` and `v ∈ A_{sV}`. If values are structured, `v ∈ I` refers to another construction (see composition).
- **Guards.**
  - FD: `← post kv(k,v), post kv(k,v'), v ≠ v'`.
  - Sorts: `← post kv(k,v), ¬sort_sK(k)`.
- **Identity.** The map itself is identified by `kv` (one map per relation; for many maps use `kv(m, k, v)` with `m ∈ I` and FD `(m,k) → v`). Entries have **value identity** (by key), so `Ids = ∅`.
- **Operations.**
  - `get(k)`: `q = {v | kv(k,v)}`. Zero or one result.
  - `put(k,v)`: read `old = q(k)`. Commit `R = {(q(k), old)}`, `Δ = (Del old-fact; Ins kv(k,v))`.
  - `delete(k)`: the same, with an empty `Ins`.
  - Ordered range `scan(k1,k2)`: an `L` query with `<` on an ordered key sort, sorted by `post`.
- **Overhead.** One fact per entry, with `c1 = c2 = 1`. `|Δ| ≤ 2`. Each operation costs O(1) commits and an index lookup (O(log n) with an ordered index). The FD guard is incrementally checkable in O(log n) through the same index. **[IA]**
- **Note [IA].** Blind `put` (no read) is *not* expressible: the delete must name the old fact. This costs a read and creates conflict exposure. A pattern-delete form `Del := {kv(k, _)}` would be a **cost/conflict primitive**, not a semantic one. **[U]** Whether to add it.

### 4.2 Finite relation with schema

Schema: relation name, attributes `a1..an` with sorts, candidate keys, foreign keys, and nullability.

**Encoding E1 ("wide", set semantics).**
- `t := ν`, with facts `t(v1,…,vn)`.
- Guards:
  - sort per position;
  - each key `K ⊆ {1..n}` is an FD, `← t(x̄), t(ȳ), x̄_K = ȳ_K, x̄ ≠ ȳ`;
  - each foreign key `← t(x̄), ¬ t2(… x̄_FK …)`, using an auxiliary projection rule.

**Encoding E2 ("columnar/EAV", row identity, bag semantics, nulls).**
- Per attribute `a_i := ν`, plus `row_t := ν`.
- Facts `row_t(ρ)` and `a_i(ρ, v)` with `ρ` fresh.
- Guards: `a_i` is an FD on `ρ`; `a_i(ρ, _) → row_t(ρ)`; a NOT NULL attribute requires `row_t(ρ) → ∃v. a_i(ρ, v)` (safe via negation of an auxiliary rule); keys as before, over joined attributes.

**Schema as data.**
- Facts `SCHEMA(t, a_i, i, sort, nullable)`. Schema changes are commits.
- **[IA] Finding.** Under E1, `ADD COLUMN` rewrites every row: `|Δ| = O(n)`, which violates A6 if schema change is an S-operation. Under E2 it is O(1). *Binary decomposition with row identity is the encoding that makes schema evolution local.*

**Operations.**
- `INSERT` is one commit.
- `UPDATE … WHERE p` and `DELETE … WHERE p` read the matching rows (`R = {(q_p, result)}`, which also protects against phantoms) and delete or insert those rows: `|Δ| = O(k)`.
- `SELECT`: relational algebra is a subset of non-recursive Datalog¬ (standard, e.g. Abiteboul, Hull & Vianu, *Foundations of Databases*, 1995). GROUP BY uses the aggregates.
- A multi-statement transaction is one commit. Its `R` is the union of the statements' reads, with read-your-writes provided by a client-side overlay.
- Constraint violation returns `Violation(g)`. This matches *deferred* constraint checking. Immediate, per-statement failure points must be reproduced client-side. **[IA]**

**Boundaries.**
- **[CE]** SQL NULL three-valued logic is not native to two-valued Datalog. Each SQL predicate must be translated (the absence of a fact plus explicit unknown-propagation rules). This is expressible but not trivial. **[IA]**
- **[CE]** Bag semantics without row identity requires a multiplicity `Int` column and arithmetic in the delta. That is fine, but the A6 change measure must count multiplicity changes as a single element change.

**Overhead.** E1: one fact per row. E2: `≤ n+1` facts per row, with `c2 = n+1`, which is bounded by the schema and not by the data. Key checks cost O(log n) with indexes.

### 4.3 Rooted, ordered, labelled tree

- **Installation.** `node, lab, child, root := ν`.
- **Facts.**
  - `node(T, x)`: node `x ∈ I` belongs to tree `T ∈ I`;
  - `lab(x, ℓ)`;
  - `child(p, k, c)`: `c` is a child of `p` with order key `k` from a dense ordered sort. `Bytes` under lexicographic order, as used in fractional indexing, works if keys avoid trailing minima **[H]**;
  - `root(T, x)`.
- **Guards.**
  1. `lab` is a total FD on nodes.
  2. FD `c → p` in `child`: at most one parent.
  3. `← child(p, k, c), child(p, k, c'), c ≠ c'`: sibling keys are unique.
  4. `root` is an FD on `T`, and the root has no parent.
  5. Every non-root node of `T` has a parent: `← node(T,x), ¬root(T,x), ¬hasParent(x)`.
  6. Parent and child are in the same tree.
  7. **Acyclicity:** `anc(x,y) ← child(x,_,y)`, `anc(x,z) ← anc(x,y), child(y,_,z)`, and the denial `← anc(x,x)`.
- **Connectivity is derived [IA].** In a finite structure, unique parent, acyclicity and a unique parentless node imply that every node reaches the root by following parents, so (5) together with (7) gives connectivity.
- **Identity.** Nodes have abstract identity: `Ids` = all nodes. Path-based addresses (child-index sequences) are derived queries, not identities.
- **Operations.**
  - `insertChild(p, i, ℓ)`: range-read the neighbours at index `i−1` and `i` (`R` asserts exactly those neighbour keys, which requires an order-statistic index or reading all siblings: a cost primitive). Choose `k` between them. Commit with `ν x`, inserting `node`, `lab` and `child`. `|Δ| = 3`.
  - `relabel`: `|Δ| = 2`.
  - `deleteSubtree(x)`: recursive read of the subtree. `|Δ| = O(size)`, and that size *is* the S-change measure, so A6 holds.
  - `move(x, p', i)`: delete one `child` fact and insert one. `|Δ| = 2`. The acyclicity guard rejects moves into a node's own descendants (`Violation`, which maps to S's failure code).
- **Observations.** Ordered children are a query plus a sort by `k`. The i-th child needs `count` of siblings with a smaller `k` (O(k)) or an order-statistic index (O(log k)). Document-order traversal is recursion plus order. Tree equality up to isomorphism is a canonical-form query, polynomial for ordered trees. **[IA]**
- **[CE] (headline 5).** Compare three ways of enforcing acyclicity without TC:
  - (a) Allow only fresh leaves to be attached, so acyclicity holds by construction (a transition guard: "the child in `ins child` is fresh"). Then `move` must recreate the subtree with fresh identities, which violates A3 identity stability.
  - (b) Maintain an explicit `anc` relation checked in FO. A move of a subtree of size `s` under depth change `d` rewrites `O(s·d)` facts, which violates A6.
  - (c) Include recursion in the guard language.

  Under A3 and A6 together, **(c) is forced.** FO alone cannot express acyclicity: transitive closure is not first-order definable (Aho & Ullman 1979, confident). **[IA]** A Lean-provable version is target T9.
- **Overhead.** Three facts per node (`node`, `lab`, `child`). The acyclicity check on `move` is O(depth) with an incremental evaluator (walk the ancestors of `p'`). A naive Datalog re-evaluation is O(n) or worse: **the cost hides in the evaluator** (§7.2).

### 4.4 Directed labelled graph

- **Installation.** `vtx, vlab, edge := ν`. Facts:
  - `vtx(G, n)`;
  - `vlab(n, ℓ)`, which may be multi-valued if the specification allows label sets;
  - either `edge(s, ℓ, t)` for a simple labelled graph,
  - or `edge(e, s, ℓ, t)` with `e ∈ I` for a multigraph or edges with their own identity.
- **Guards.** Endpoints exist: `← edge(_, s, _, _), ¬vtx(_, s)`, and the same for `t`. For multigraph edges, an FD `e → (s, ℓ, t)`. Endpoints belong to the same graph `G`.
- **Identity.** Vertices are always abstract identities. Edges are value-identified (simple form) or identity-carrying (multigraph form).
- **[CE] Value identity is insufficient.** Take a graph with two isolated vertices, both labelled `a`. With only value identity they collapse into one vertex. Primitive identity, or minted surrogate identity, is required. **[IA]** Minted *atom* counters would suffice for expressiveness. Abstract identity is needed only for the A3 equivariance property (§5.1).
- **Operations.**
  - Adding a vertex or edge costs O(1).
  - `removeVertex(n)`: per specification, either reject when `n` has edges (the guard yields a violation) or cascade with `|Δ| = O(deg)`, which is the S-change measure.
  - Neighbourhood queries are conjunctive queries.
  - Reachability uses recursion.
  - Labelled path patterns are Datalog. Regular path queries are expressible via a product with an automaton encoded as facts. **[H]**
- **Overhead.** One fact per vertex (plus its labels) and one per edge.

### 4.5 Composition across the four

**[IA]** Example: graph vertices that reference tree nodes, or KV values that are relation-row identities.
- A cross-fact `xref(n, x)` lives in a third vocabulary.
- Its guard (`x` must exist in the tree) mentions the tree's vocabulary, so installing it needs a `veto` grant from the tree's owner (§2.4).
- Deleting a tree node that is referenced by `xref` is then *rejected for the tree's own client*. This is exactly the cross-structure invariant interference analysed in §7.3.

---

## 5. Seven questions per primitive

Abbreviations: **N** = why necessary; **Der** = derivable?; **Rm** = what breaks if removed; **As** = assumptions; **Fut** = does it restrict future constructions?; **Cx** = complexity in the wrong place?; **Pr** = provable properties.

### 5.1 P1 Universe: atoms (opaque, sorted) and identities (abstract)

- **N.** Atoms carry the values that information is ultimately about. Identities separate *sameness* from *content* (CE in §4.4).
- **Der.**
  - Identities are derivable *expressively* from an `Int` counter fact plus atomic read-modify-write. **[IA]**
  - They are *not* derivable while also preserving equivariance. Counter identities are ordered integers, so a client can observe allocation order (`id1 < id2`). Observations then depend on history, and two states that differ only in allocation order become distinguishable. **[IA]**
  - Atom sorts beyond `Bytes` are derivable through order-preserving byte encodings (for example a sign-flipped big-endian `Int`). **[H]** Arithmetic is not: `+` on encoded bytes is not expressible without builtins.
- **Rm.** Without identities: graphs and trees with indistinguishable nodes, and identity-preserving `move`, become impossible or need surrogate values. Without atom order: range scans and tree order still work through linked facts, at higher cost.
- **As.** Countable atoms; decidable equality; values are immutable; finite tuples.
- **Fut.** **Yes, potentially.** The atom sorts are fixed by the foundation. A future structure whose invariants need a computation on atom internals (a hash, a collation, a checksum) needs a new builtin, which is a **foundation change**. This is the main extensibility risk (§6.3).
- **Cx.** Opacity pushes all parsing to the clients. That is intended.
- **Pr.** Equivariance of `L` and of commit (T6). No identity reuse (T7).

### 5.2 P2 State as a finite fact set with monotone `Alloc`

- **N.** Some stored object is required. A set with no built-in invariants is the least committed choice (§2.1).
- **Der.** Inter-encodable with S-A and S-C (§2.1). `Alloc` is derivable only if identities are never garbage-collected *and* every allocated identity stays mentioned in some fact, which deletion breaks. Without `Alloc`, a freed identity could be re-minted while an external party still holds it: an ABA problem, or resurrection of dangling references. **[IA]**
- **Rm.** Without `Alloc`, A3 stability fails under deletion followed by reuse.
- **As.** Closed world: an absent fact is false. Finiteness.
- **Fut.** Sets have no multiplicity and no order. Bags and sequences must be built through identities or positions (§4.2, §4.3). The overhead is constant, so I see no hard restriction. **[H]**
- **Cx.** `Alloc` grows without bound. An implementation can store it as a counter with a high-water mark *privately*, keeping it unobservable to clients. **[IA]** This is fine as long as identities are drawn from an implementation-private order.
- **Pr.** `Alloc` is monotone. `ids(F) ⊆ Alloc`.

### 5.3 P3 Fresh

- **N.** Identity creation must be guaranteed unique across concurrent clients.
- **Der.** Derivable from an `Alloc`-like counter plus a commit, but at the cost of a hot-spot conflict on the counter. Equivalently, it needs a conflict-free cost primitive anyway. **[IA]**
- **Rm.** Concurrent clients would have to coordinate on a counter, which loses A8.
- **As.** `I` is infinite.
- **Fut.** None that I can see.
- **Cx.** None.
- **Pr.** Freshness: chosen identities are not in `Alloc`.

### 5.4 P4 Observe

- **N.** Without reading, nothing can be accommodated.
- **Der.** Whole-snapshot read is the semantic primitive. Every `L` query is derivable client-side from it, at O(|F|) cost. Indexed `L` evaluation is a **cost primitive**. Read-visibility filtering (`vis_p`) is not derivable client-side, because a client that receives everything cannot be prevented from seeing it. **[IA]**
- **Rm.** No reads means no use.
- **As.** Snapshot consistency: an observation sees a single linearization point.
- **Fut.** **[U]** There is no *waiting* or *notification* primitive. A structure whose observable behaviour includes "block until a predicate holds" can only be emulated by polling, with unbounded latency and cost. A `watch(q)` cost primitive may be needed. (FoundationDB offers watches. I am confident they exist but have not verified their semantics in detail.)
- **Cx.** Set-valued results without an order on identities mean the enumeration order is an implementation artifact, and clients must not depend on it. If they do, an **observable behaviour leak** appears that the foundation cannot prevent. **[IA]**
- **Pr.** Observations are equivariant (T6) and have no side effects.

### 5.5 P5 Commit (validated, guarded, atomic, multi-fact)

- **N.** Read-compute-write cycles must be serializable against concurrent commits, and invariants spanning several facts must change together (the tree `move`; an SQL transaction).
- **Der.**
  - (a) In a *sequential* semantics, every state change is trivially atomic. Multi-fact atomicity is only non-trivial under concurrency or failure. **[IA]**
  - (b) *Cooperative* derivation: from single-fact linearizable CAS, multi-fact atomicity is obtainable by (i) a persistent structure plus a root-pointer swap (copy-on-write), or (ii) a commit-record protocol with intents. Percolator (Peng & Dabek, OSDI 2010) is an instance; I am confident it exists. Both protocols work only if *all* readers and writers follow them. **[IA]**
  - (c) *Non-cooperative:* a client that ignores the protocol can observe or write intermediate states. So atomicity cannot be derived *under an authority boundary* unless the foundation mediates every access, and that mediation *is* the primitive. **Conclusion: atomic multi-fact commit is irreducible relative to the authority boundary, and derivable relative to cooperating code.** **[IA]** (Lean target T11.)
  - (d) Value-based `R` against version-based validation: value-based is semantically sound. If the client's delta is a deterministic function of the results of `R` (and fresh names), then validating `R` at commit time makes the commit equivalent to a serial run (T3). Versions are a cost optimisation.
  - (e) Transaction-as-function (`commit(f)` with `f : State → Δ` run inside the foundation) is *equivalent in expressiveness*, but it puts arbitrary client code inside the TCB. Rejected. **[IA]**
- **Rm.** Without validation, lost updates occur. Without multi-fact atomicity, the tree `move` has an intermediate state with two parents or none, which breaks A2.
- **As.** Linearizability of the commit stream. No partial application.
- **Fut.** Optimistic concurrency gives no liveness guarantee. Under contention (counters, hot keys) commits may starve. Commutative updates (increment) need either a transaction-as-function escape or atomic-op cost primitives. **[U]** I have not decided whether to add `Int` increment as a blind-delta primitive.
- **Cx.** Large read sets (for example "the whole subtree is unchanged") make validation cost O(|R|) and inflate conflicts. Complexity hides in `R`'s granularity.
- **Pr.** Atomicity, all-or-nothing (T1). Guard soundness (T2). Serializability under value-based validation (T3).

### 5.6 P6 Guards in `L` (state, transition and authority rules)

- **N.** A2 (non-cooperative enforcement) is impossible without a foundation-evaluated predicate on the transition. Client-side checking is only a *maintained* invariant.
- **Der.**
  - State invariants are a special case of transition guards.
  - Authority is a special case of guards that mention `principal`.
  - FO alone is insufficient for the four examples (§4.3), so recursion is needed.
  - Aggregation is needed for count constraints (e.g. "at most k children"). **[IA]** Pure FO with counting quantifiers would also work there.
- **Rm.** Without guards: everything becomes "maintained, not enforced". Without recursion: no identity-preserving tree `move` (§4.3).
- **As.** `L` evaluation terminates and is deterministic. Builtins are total.
- **Fut.** **Yes, this is where the foundation's expressive ceiling sits.** Invariants outside `L` (NP-hard properties, or invariants that need atom-internal computation) cannot be *enforced*, only *maintained*. **[CE]** For example, an invariant "the graph is 3-colourable" cannot be expressed in `L` unless P = NP. If `L` is PTIME on ordered inputs, nothing NP-complete is expressible in it unless P = NP. **[IA]**
- **Cx.** **Yes, the guard evaluator is the largest part of the TCB and the main hiding place for cost.** Incremental maintenance of recursive views under deletion is hard. Reachability has dynamic-complexity results (Datta, Kulkarni, Mukherjee, Schwentick, Zeume, "Reachability is in DynFO", around ICALP 2015: UNVERIFIED details), but a practical evaluator is a significant engineering artifact.
- **Pr.** Vocabulary locality (T4). Composition non-interference for disjoint vocabularies (T5). Guard soundness (T2). Undecidability of composition satisfiability (§7.3).

### 5.7 P7 Authority: principal input plus the bootstrap guard

- **N.** A2 is meaningless if anyone can uninstall a guard, and vocabulary isolation (A7) needs write control.
- **Der.**
  - Namespaces are derived from P3 (relation symbols are fresh identities).
  - Capabilities as identities are **not** sufficient. An identity is visible to anyone who can read a fact that mentions it, so possessing it is not authority. **[IA]**
  - Without a principal input, the set of admitted commits is principal-independent, which means no access control is possible (T12). **[IA]**
- **Rm.** Without authority, any client can remove any guard, and A2 collapses into a maintained invariant.
- **As.** Authentication of principals is external and correct.
- **Fut.** The bootstrap guard is fixed. Richer authority models (delegation, revocation, time-limited grants) must be expressible as `L` guards over `GRANT` facts. **[H]** This is plausible, since `GRANT` facts plus recursion give delegation chains.
- **Cx.** Read filtering `vis_p` interacts with `R`. A client cannot assert facts it cannot see, so its validated commits may be weaker than its intent. **[U]**
- **Pr.** Principal-independence without P7 (T12). Bootstrap soundness: guard facts change only with an authorized principal.

---

## 6. Sufficiency, minimality and a conjectured theorem

### 6.1 Notions of sufficiency [D]

- **Expressive:** `∀S ∈ 𝒮. A(F, S)`.
- **Strict:** `∀S ∈ 𝒮. A⁺(F, S)`, which adds independence preservation.
- **Cost-bounded:** `A` plus each `τ_o` costing within `O(T_ref(o) · polylog |σ|)` of a reference RAM implementation, and guard checks costing within `polylog` of the delta size for "local" invariants.
- **Compositional:** `A(F, S1) ∧ A(F, S2) → A(F, S1 ⊗ S2)`, where `⊗` is disjoint union plus a declared set of cross-invariants in `L`.

### 6.2 Notions of minimality [D] (they conflict)

- **Irredundancy:** no primitive is derivable from the others *under the same authority boundary*. Claimed for P1 to P7, with P4-indexing marked as cost-only. **[H]**
- **Assumption strength:** the fewest built-in invariants (S-B beats S-A and S-C).
- **Shape count:** binary or ternary facts only. These are minimal in the number of shapes but worse in fact count (§2.1, reification).
- **TCB size:** dominated by the `L` evaluator. A weaker `L` makes the TCB smaller but breaks §4.3.
- **Cost:** S-A with one ordered index may be cheaper.

**[IA]** No single candidate minimizes all of these. C-D2 minimizes *assumption strength subject to A2 and A3*.

### 6.3 Conjectured theorem

**[C]** Let `P(S)` be the conjunction of the following:
- **P-a (finite, decomposed).** States are finite and `Elem` is a finite decomposition. Each element kind has a fixed finite arity of atom- or element-valued attributes (bounded per kind, independent of the data). Elements have either abstract identity or value identity determined by O(1) attributes.
- **P-b (definable validity).** `Inv` is definable in `L` over the canonical fact representation (one relation per element kind and attribute), and is generic: invariant under identity permutation.
- **P-c (definable, local updates).** For each `o`, the changed element set and its new content are `L`-definable from `(s, arg)`. Fresh elements are the only non-determinism. The number of facts that change is `O(‖s, s'‖ + 1)`.
- **P-d (definable observations).** Each observation is an `L` query followed by an order-by on an ordered sort.
- **P-e (single-step).** Each operation is a single atomic step with no blocking.
- **P-f (finite failure).** Failure conditions are `L`-definable on `(s, arg)`.

Then `A(F_{C-D2}, S)`.

*Proof idea [IA].* The canonical construction uses one fresh relation per (kind, attribute). `G_K` is `Inv` translated, with failure conditions turned into `R`-assertions or guards. `τ_o` evaluates the definable update client-side and commits it, with `R` set to the footprint of the queries it evaluated. A5 holds by P-a, A6 by P-c, A4 by P-d, A2 by P-b, A3 by the canonical choice of `ι`, and A1 by T3.

**[IA] Self-critique.** The theorem is near-tautological: P is "definable in F's own language". Its value is (i) that the four examples satisfy P (§4: this needs TC and aggregation), and (ii) that it makes the boundary explicit. The real open question is whether "generic, PTIME-ish, Datalog-definable with fixed atom builtins" is the right boundary for *future* structures.

**[C]** Compositional corollary: if `A(F, S1)` and `A(F, S2)` hold via constructions with disjoint vocabularies, and the cross-invariants are in `L`, then `A(F, S1 ⊗ S2)` holds, **provided the conjoined guards are jointly satisfiable at every reachable state where each is**. That proviso is undecidable in general (§7.3).

### 6.4 Likely counterexamples and boundaries

- **[CE]** Invariants that need computation on atom internals (a content hash equal to H(children), checksums, collations): these are not expressible with fixed builtins. Either the foundation changes, or the invariant downgrades to maintained.
- **[CE]** NP-hard validity predicates: not in `L` unless P = NP.
- **[CE]** Unbounded-arity elements, for example a row with a data-dependent number of columns. P-a fails unless the element is reified into child elements, which changes `Elem`.
- **[CE]** Bag semantics where the change measure counts duplicates individually, while the encoding uses multiplicity: A6 is measured in the wrong unit.
- **[U]** Structures whose observable behaviour includes blocking or notification: no `watch` primitive.
- **[U]** Contended commutative updates: correct but not live under optimistic concurrency.
- **[U]** Value-equality by bisimulation (for cyclic values). I believe it is expressible as a greatest fixpoint through stratified negation, but this is unverified for `L` as defined here. **[H]**
- **[IA]** Structures that require *order on identities* in their semantics (for example "iterate entries in insertion order") must store explicit order data. That is fine, but it pushes order into atoms.

---

## 7. Adversarial self-critique

### 7.1 Hidden assumptions

1. A single, global, linearizable state. Distribution, partitions and geo-replication are invisible in the semantics, and all their difficulty is pushed into the refinement proof. **[A]**
2. Closed-world semantics, which treats absence as negation. Structures with explicit "unknown" need an extra relation.
3. Principals are authenticated perfectly, outside the system.
4. Guards are deterministic and total. Builtins never fail. `Int` overflow is assumed away (arbitrary precision).
5. The fixed atom sorts are enough (§6.4).
6. Time, ordering of commits and history are not observable. History is derivable (append-only facts with fresh version identities and transition guards forbidding deletion) but costs O(history).
7. Atom size is unbounded and uncounted by A5 and A6 (§3.4).
8. The specification's `Elem` and change measure are honest.

### 7.2 Where complexity hides

- **The `L` evaluator.** Recursive and aggregated guards need incremental view maintenance to be efficient. A naive implementation is O(|F|) per commit. The TCB-size and cost minimality claims depend on an evaluator I have not designed. **This is the single biggest risk.**
- **Order-statistic and range indexes.** Needed for `insertChild` at index `i` and similar operations. They are not part of the semantics but are essential for cost.
- **Read-set granularity.** Coarse `R` causes spurious conflicts. Fine `R` costs validation time.
- **Fractional order keys** can grow in length under adversarial insertion patterns. Rebalancing them is an `|Δ| = O(k)` operation that the S-operation did not ask for, which violates A6 occasionally (amortized). **[H]**
- **`Alloc` bookkeeping** and identity indexing.

### 7.3 Faulty, malicious and expensive extensions

- **Expensive guard (denial of service).** Extension `E` installs a guard with a costly recursion over its own vocabulary. Vocabulary locality (T4) ensures it runs only when `Δ` touches `V_E`. But a guard that *imports* another vocabulary `V_D` runs on every commit to `V_D`, which slows `D`. Mitigations: per-guard cost budgets (a new primitive? **[U]**) and the `veto` grant.
- **Veto is authority.** A guard over `V_D` can *forbid* `D`'s legitimate transitions. For example "no tree node may be deleted" blocks the tree's own `deleteSubtree`. **Installing an invariant is therefore an exercise of authority over everyone whose transitions it constrains.** Hence the `veto` grant. **[IA]**
- **Unsatisfiable or deadlocking composition.** `G1 ∧ G2` may admit no transition at all from a reachable state, or no non-trivial transition. Deciding whether a conjunction of FO (let alone `L`) constraints is finitely satisfiable is undecidable (Trakhtenbrot's theorem, confident). So **static checking of composed invariants is impossible in general**. Only runtime rejection (`Violation`) is guaranteed. **[IA]**
- **Faulty client library.** A buggy `τ_o` cannot break `G_K` (A2). It can still produce valid-but-wrong states, a *semantic* fault outside the authority of any foundation.
- **Malicious reader.** Identities leak through reads, so no identity-based capability is possible (§5.7). Read filtering composes poorly with validation: a commit whose `R` mentions invisible facts cannot be expressed. **[U]**
- **Guard bootstrap.** The meta-guard is the root of trust. A compromised admin principal can uninstall every guard. This is inherent to any reflective design. **[IA]**

### 7.4 Composition of invariants across structures

- Disjoint vocabularies do not interfere (T5, provable).
- Cross-invariants create **mutual veto** (§7.3), **ordering obligations** (deleting a referenced tree node needs the referencing `xref` deleted in the *same* commit, so clients must know about each other's structures: loss of modularity), and **undecidable joint satisfiability**.

**[IA]** Composition is *safe* (it cannot silently break an invariant) but not *live* (it can block progress), and not *modular* (cascades need cross-knowledge). A cascade primitive ("triggers") would restore modularity at the cost of placing computation in the TCB. Rejected for now. **[U]**

### 7.5 Ways C-D2 could simply be wrong

- If a deciding test needs atom-internal invariants, C-D2's fixed builtins force a foundation change. The extension contract would need *pluggable pure builtins*, with a termination and totality obligation on the extension, which enlarges the TCB.
- If observations must be deterministic sequences without an order on identities, C-D2 must expose an (implementation-chosen) identity order, which breaks equivariance.
- If the change measure must be in bytes, the large-atom loophole (§3.4) must be closed, possibly by bounding atom size, which would push large values into fact chains.

---

## 8. Suggested Lean 4 formalisation targets (statements only)

Suggested types: `Ident` (with `DecidableEq` and `Infinite`), `Atom` (a sorted sum type), `Val := Atom ⊕ Ident`, `Fact := Ident × List Val`, `State := { F : Finset Fact, Alloc : Finset Ident // ids F ⊆ Alloc }`, `Delta`, `Guard := State → Delta → State → Principal → Prop` with `DecidablePred`, and `commit : State → Principal → ReadSet → Delta → Result`.

- **T1 (atomicity).** `commit σ p R Δ = .ok σ' ∨ (∃ e, commit σ p R Δ = .err e ∧ stateAfter = σ)`. On success, `σ'.F = (σ.F \ Δ.del) ∪ Δ.ins.subst fresh`.
- **T2 (guard soundness).** `∀ σ, Reachable σ₀ σ → ∀ g ∈ installedGuards σ, holdsState g σ`. This holds by induction over commits, given that the commit checks guards in `σ`.
- **T3 (serializability by value validation).** For a client `c : Obs → Delta` where `Obs` is the result of `R` on the visible state: if `R` holds at `σ_commit`, then `commit σ_commit p R (c (eval R σ_read))` equals `commit σ_commit p R (c (eval R σ_commit))`.
- **T4 (vocabulary locality).** `vocab g ∩ heads Δ = ∅ → stateOnly g → (g σ ↔ g (apply σ Δ))`.
- **T5 (non-interference).** If `K1` and `K2` have disjoint vocabularies and `G_{K_i}` mention only their own vocabulary, then `α₁ (apply σ Δ₂) = α₁ σ` for any `Δ₂` with `heads Δ₂ ⊆ V₂`.
- **T6 (equivariance).** `∀ π : Equiv.Perm Ident, commit (π • σ) p (π • R) (π • Δ) = π • commit σ p R Δ` (up to the choice of fresh identities, i.e. stated modulo a fresh-renaming relation). Likewise `eval q (π • σ) = π • eval q σ`.
- **T7 (no reuse).** `Reachable σ σ' → σ.Alloc ⊆ σ'.Alloc`, and fresh identities chosen in a commit are `∉ σ.Alloc`.
- **T8 (KV construction refinement).** With `α σ = fun k => {v | kv(k,v) ∈ σ}` and the FD guard: `α σ` is a function, and `α (put σ k v) = Function.update (α σ) k (some v)`.
- **T9 (tree guards characterize trees).** If the guards hold, then `child` restricted to `T` with `root` forms a finite rooted tree (every node reaches the root via the parent function, and there are no cycles). `move` that succeeds preserves `ids` and the guards. Negative part: there is no FO sentence over `child` that holds exactly on the acyclic instances (state it; proof via Ehrenfeucht–Fraïssé or Hanf locality, a known but laborious formalization).
- **T10 (n-ary vs triples).** There is a bijection between n-ary fact states and reified triple states satisfying the uniqueness guards, modulo renaming of the reification identities, and it commutes with `apply`.
- **T11 (atomicity relative to authority).**
  - (a) With single-fact CAS and a commit-record protocol, cooperating clients observe only states equal to applying whole deltas.
  - (b) There exists a non-cooperating reader that observes an intermediate state. Hence (a) cannot be strengthened to all readers without mediation.
- **T12 (authority needs principal).** If the guards do not mention `principal`, then for all `p`, `p'`: `admits σ p R Δ ↔ admits σ p' R Δ`.
- **T13 (identity leakage of counters).** Under a counter-minting scheme, there exist two histories reaching α-equal states and an `L`-plus-`<` observation that distinguishes them. With abstract identities and equivariant `L`, no such observation exists.
- **T14 (blob rejection).** Any construction in which a single fact is incident to all elements violates A5 for structures with unbounded element counts (trivial, but it pins the definition).

---

## 9. Summary of primitive inventory

| # | Primitive | Semantic or cost | Derivable? |
|---|---|---|---|
| P1 | Universe: opaque sorted atoms plus abstract identities | semantic | identity: only with leakage (counters) |
| P2 | State: finite fact set plus monotone `Alloc` | semantic | inter-encodable with S-A and S-C |
| P3 | Fresh (in commit) | semantic (concurrency) | from counter, with a hot spot |
| P4 | Observe (snapshot plus `L` evaluation, read filter) | snapshot: semantic; indexing: cost | indexing: yes; filter: no |
| P5 | Commit(p, R, Δ): validated, guarded, atomic | semantic | only for cooperative clients |
| P6 | Guards in `L` (stratified Datalog¬ + recursion + stratified aggregation + fixed builtins) | semantic | no (enforcement) |
| P7 | Principal input plus bootstrap meta-guard | semantic | no |

**Derived, not primitive:** namespaces, key order, multi-key atomicity (cooperatively), schema, history, idempotence, path addressing, value identity.

**Open candidate additions:** `watch`, pattern-delete or blind atomic ops, guard cost budgets, pluggable pure builtins.
