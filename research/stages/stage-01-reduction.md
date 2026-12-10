# Stage 1: Reduction of the candidate primitives

Status: reduction report, version 1 (2026-12-10). Agent role: **Reduction** (agent 8, Round 2).
Inputs read: `foundations/candidates/C-D1-observational.md`, `foundations/candidates/C-D2-constructive.md`, `research/findings/F-001-unrestricted-host-vacuity.md`, `research/prior-art/mathematical-foundations.md`, `research/prior-art/foundationdb.md`, `formal/lean/Quintessence/*.lean` (names only). Sealed material was not read.

**Research question.** For each primitive of C-D1 and C-D2: can it be removed, derived from the others, or merged with another one? If not, relative to *which explicitly stated requirement* is it irreducible, and what does its absence cost?

## 0. Conventions

### 0.1 Claim tags

| Tag | Meaning |
|---|---|
| **[Def]** | Definition |
| **[Assum]** | Assumption (stated boundary) |
| **[IA]** | Informal argument (reasoning, not machine-checked) |
| **[Conj]** | Conjecture (precise, believed, unproven) |
| **[Known]** | Known result, with citation. "VERIFIED" means verified in `mathematical-foundations.md`. "UNVERIFIED (conf.)" means from background knowledge and not checked in this session. |
| **[MC]** | Machine-checked in this repository (with file) |
| **[CEx]** | Counterexample |
| **[Unres]** | Unresolved |

### 0.2 Requirement catalogue

Irreducibility is always *relative*. Every irreducibility claim below names one or more of these requirements. Each is a **[Def]**.

| Id | Requirement |
|---|---|
| **Rq-INSP** | The core can inspect the carrier: transitions, guards and observations are expressed in core terms, not delegated to opaque code (F1 of C-D1; F-001). |
| **Rq-REF** | Referential identity: distinct entities with identical data (parallel edges, duplicate bag rows, equal sibling leaves) are representable, and an entity keeps its identity across transitions (identity-preserving `move`). |
| **Rq-GEN** | Genericity: no observation depends on *which* identities were chosen. Formally, everything commutes with permutations of the identity sort (Chandra–Harel genericity [Known, VERIFIED]). |
| **Rq-ENF** | Enforcement: declared constraints hold after *every* admitted commit, from *any* writer, including non-cooperating ones (C-D2's "enforced", as opposed to "maintained"). |
| **Rq-TRANS** | Two-state (transition) constraints, such as append-only or monotone, are enforceable without storing history. |
| **Rq-ATOM** | Multi-fact atomicity is visible to *all* readers, including non-cooperating ones. |
| **Rq-LOC** | Delta locality: a source change of size k causes O(k+1) fact changes (C-D1 A7 / C-D2 A6). |
| **Rq-INJ** | No spurious representation states: the abstraction map is injective modulo identity renaming (C-D1 A2). C-D2's A allows many-to-one α, so it does **not** impose this. |
| **Rq-WHO** | Admission of a commit may depend on *who* proposes it. |
| **Rq-RCONF** | Read confidentiality: some principals must be unable to read some facts. |
| **Rq-CONC** | Concurrent, non-cooperating clients; the commit stream is linearizable. |
| **Rq-DET** | Deterministic core with no entropy or cryptographic assumptions. |
| **Rq-NOABA** | An identity is never re-minted after its entity is deleted. |
| **Rq-POLY** | Every query, guard and commit terminates in time polynomial in the state, for fixed code. |
| **Rq-EXPR** | The four visible structures, with all the observers listed in C-D1 §4 (including `size`, `children` as a sequence, `subtreeEqual`, `reachable`, `dist`, `degree`) and all their invariants, are accommodated. |
| **Rq-GRAN** | Accommodation cost is measured in facts and assumes atoms are indivisible (C-D1 A7, C-D2 A5/A6). |
| **Rq-COST** | Native asymptotic cost up to a polylog factor. Neither candidate meets it. Listed so trade-offs can refer to it. |

---

## 1. Unified primitive inventory

### 1.1 Table

"Same" means the two candidates have the same primitive under different names. "Diverge" means they look alike but have semantically different content, which is recorded because it matters.

| U# | Unified primitive | C-D1 name | C-D2 name | Relation |
|---|---|---|---|---|
| U1 | Generic identity sort (equality only, permutation-invariant) | P1a `Id` | P1 identities `I` | **Same.** |
| U2 | Fresh minting | P4 invention clauses (tuple-indexed by a Q-query, core-evaluated) | P3 `ν` binders (fixed k per commit) | Same primitive. C-D1's is *more general*: the number of ids is data-dependent. |
| U2′ | Allocation record (no re-minting) | **absent**: freshness is relative to the *active domain*, so a deleted Id may be reused (C-D1 P4, G5 "never reused while present") | `Alloc`, monotone | **Diverge.** C-D1 permits ABA re-minting. C-D1 also cannot *state* no-reuse, because it lacks transition constraints (C-D1 §6.4). |
| U3 | Valued atom sorts | P1b fixed sorts, equality only | P1 `Bytes`, `Int`, `Bool` | Same primitive, different parameter. |
| U4a | Order on atoms | none (C-D1⁻) | on `Bytes`, `Int` | Builtin parameter (see U4). |
| U4b | Builtin functions on atoms | P7 plug-ins (optional, "hazardous") | fixed `+`, `−` on `Int`, non-recursive | **Same primitive**: a *builtin signature* Β over the valued sorts. C-D1 makes Β open (plug-ins); C-D2 makes Β closed and small. |
| U5 | Number/counting sort | P1c `Num`, bounded by state size | merged into `Int` + aggregates | Same role. **Diverge** on termination discipline: C-D1 bounds Num; C-D2 bans recursion through arithmetic. |
| U6 | Finite fact-set state | P2, static sorted signature Σ | P2, relation heads are identities (reflective), untyped | Same carrier. **Diverge** on reflection: C-D2's schema is data. |
| U7 | Logic, FO base | P3 FO | stratified Datalog¬ (non-recursive part) | Same. |
| U7a | Recursion | LFP/IFP (inside FO) | Datalog recursion, stratified | Same role. The languages are probably **not equivalent** (§2.7). |
| U7b | Counting/aggregation | counting terms `#x.φ`, usable *inside* fixpoints (FPC) | stratified `count/min/max`, `sum` non-recursive | Same role. **Diverge**: C-D1 allows counting/arithmetic inside recursion; C-D2 forbids it. |
| U8 | Delta specification | Q-defined `del`/`ins` sets evaluated *in core* over the pre-state + params | ground `Del`/`Ins` computed *by the client* | **Diverge** in where computation happens. Interderivable (§2.9). |
| U9 | Atomic multi-fact commit | commit rule (P4 + P5): an operation succeeds or fails as a whole | P5 `commit` | Same. |
| U10 | Operation precondition (guard with error label) | P4 `guard` | the `R` read assertions + guards with witness `w` | Merged in §2.10. |
| U11 | State invariants | P5 | guards mentioning only `post` | **Same.** |
| U12 | Transition constraints | **absent** | guards over `pre/post/del/ins` | C-D2 strictly stronger (§2.11). |
| U13 | Read validation | none (serial) | `R = {(q_i, expected_i)}` | Merged with U10 (§2.12). |
| U14 | Operation sequencing | loop-free `u1; …; un` | client-side; one commit per operation | Derivable (§2.13). |
| U15 | Namespaces / vocabulary disjointness | P6 namespaced Σ_E (meta-level) | derived: heads are fresh identities | Same requirement. C-D2's derivation is valid (§2.14). |
| U16 | Encapsulation (export-only reads, write via own operations only) | P6 exports/imports | read grants + views + write grants | Same requirement, different mechanism (§2.15). |
| U17 | Principals and grants | **implicit**: "the extension that owns Σ_E" is the only writer; no caller identity | P7 principal input + `GRANT` facts | **Diverge.** C-D1 has *what-authority* (only these operations may write); C-D2 has *who-authority* (only these callers). |
| U18 | Reflective constraints + bootstrap meta-guard | none: invariants are static extension declarations | `GUARD` facts interpreted by the core; hard-wired bootstrap guard | C-D2-only. |
| U19 | Read filter `vis_p` | none | P4 read filter | C-D2-only. |
| U20 | Veto authority over foreign vocabularies | §7.3(2), "consent from exporter" [Hyp] | `GRANT(p, r, veto)` | **Same** primitive; both candidates found it independently. |
| U21 | Concurrency semantics | serial (assumption) | linearizable commits | An assumption, not a primitive. Its strength differs. |
| U22 | Output post-processing | A4 fixed structural encoding | A4 `post` library (sort, project) | Accommodation-level, not foundation-level. Same role. |

### 1.2 Headline observations from the inventory

- **[IA] The candidates agree on a common spine:** U1, U2, U3, U6, U7 (FO + recursion + counting), U9, U11, U20. Both developed it independently from different framings. (Both agents are the same model family, so this agreement is weaker evidence than it looks; see `methodology.md` §4.)
- **[IA] Most real divergences are about *where* something is placed, not *whether* it exists.** Examples: the delta computed in the core or in the client (U8); authority attached to operations or to callers (U17); constraints static or reflective (U18); termination by bounding numbers or by stratification (U5/U7b). Several of these turn out to be interderivable (§2), so they are not foundational disagreements.
- **[CEx] Two divergences are substantive and favour C-D2:** U2′ (C-D1 allows ABA identity reuse) and U12 (C-D1 cannot enforce transition constraints). **One divergence favours C-D1:** U7b (counting inside recursion, needed for `dist`; see §2.7).

---

## 2. Elimination and derivation attempts, primitive by primitive

Format for each primitive: **Attempt** (how one might remove it), **Result** (derivable / mergeable / irreducible), **Relative to** (requirement ids), **Cost of the derivation** or **What is lost**.

### 2.1 U1 Generic identity sort

- **Attempt A, value identity only (no identity sort).** Result **[CEx]**: two isolated vertices with the same label collapse under set semantics (C-D2 §4.4); so do duplicate bag rows (C-D1 §4.2). Fails **Rq-REF**.
- **Attempt B, identities as atoms of an ordered sort (counters).** Result **[IA]**, expressively derivable. What is lost: **Rq-GEN**. An observation `id1 < id2` distinguishes two histories that reach α-equal states (C-D2 T13).
- **Attempt C, merge U1 into U3 as a per-sort flag.** Result **[IA]: mergeable, and the merge is cosmetic.** Define the universe as a family of sorts, each marked *generic* or *valued*. A generic sort has no builtins except `=`, and the core's semantics must commute with every permutation of it. "Identity" is then just "the generic sort(s)". This reduces the primitive *count* by one, but the genericity obligation remains, attached to a sort flag instead of a sort. **Recommendation:** adopt the flagged-sort presentation in K0 (§5). It allows several generic sorts (for example node ids vs relation-head ids) at no cost.
- **Irreducible relative to** {Rq-REF, Rq-GEN} jointly **[IA]**. Rq-REF alone is satisfied by counters. Rq-GEN alone is satisfied by value identity. *The conjunction forces a sort that carries no information beyond equality.*

### 2.2 U2 Fresh minting, and U2′ the allocation record

- **Attempt A, no minting at all.** **[Known]** Generic queries are domain-preserving: the output of a generic query q on s mentions only `adom(s) ∪ consts(q)`. This follows from genericity (Chandra–Harel, VERIFIED; standard in Abiteboul–Hull–Vianu, VERIFIED). So without minting, and without client-supplied identities, the reachable identities are those of the initial state, and **Rq-REF** fails for any structure that creates entities. Key generation / oid invention is exactly what the literature adds beyond relational algebra (Abiteboul–Kanellakis 1989/1998; Spivak–Wisnesky 2015; both VERIFIED).
- **Attempt B, client-supplied identities plus a freshness guard.** This is a new derivation, not present in either candidate. Let clients put values of the generic sort directly into `Ins`, chosen at random from a large space (as UUIDs are). Install a transition constraint: "every identity in `ins` that is not in `adom(pre)` is not in `Dead`", where `Dead` is an append-only tombstone relation, itself enforced by a transition constraint. **[IA]** This yields:
  - *Safety*: no id collides with a live or dead id, because the guard rejects collisions. This holds with certainty, not with high probability.
  - *Rq-GEN*: preserved, since the sort is still generic.
  - *Rq-NOABA*: preserved, via `Dead`.
  - *Tuple-indexed invention* (C-D1 `copySubtree` in one commit): the client supplies the map `d ↦ z(d)` as params, and the guard checks injectivity and freshness. Both are FO.

  **Cost:** (i) **Rq-DET** is lost: liveness needs client entropy, and an adversary who can predict a client's choices can force rejections (DoS, not corruption). (ii) Rq-TRANS (U12) is required, so this derivation is unavailable in C-D1. (iii) `Dead` is *observable* storage of size Θ(ids ever allocated), where `Alloc` could be a private counter (C-D2 §5.2). (iv) A guard evaluation on every insert. **Result:** U2 is **derivable relative to ¬Rq-DET**, given U12. It is **irreducible relative to {Rq-REF, Rq-GEN, Rq-DET}** [IA].
- **U2′ (`Alloc`).** **[IA] Derivable** from active-domain freshness plus the `Dead` tombstone relation plus an append-only transition constraint. Cost: observable Θ(ever-allocated) storage, compared with C-D2's implementation-private high-water mark. **Required by Rq-NOABA**, which C-D1 does not meet. **Recommendation:** treat `Alloc` as part of the *semantics* of minting (fresh = `∉ Alloc`), not as a separate primitive.

### 2.3 U3 Valued atom sorts

- **Attempt, eliminate all valued sorts.** Encode values as hash-consed structures over the generic sort. For example, a bit-string is a cons-list of cells `Cons(c, bit, tail)`, the bits are distinguished by two unary relations `B0`, `B1`, and `Nil` is a unary relation. Install the uniqueness guard "`(bit, tail) → c` is a function", i.e. hash-consing.
  - **[IA]** Under that guard, two cells denote equal lists iff they are the same identity (Lean target LT-14). So *value identity reduces to nominal identity plus an injectivity constraint*. This is the constructive/initial notion of identity from the prior-art trichotomy, obtained inside a nominal substrate.
  - **[IA]** Order and arithmetic on such encoded values are FO+LFP-definable, because each list is linearly ordered by its links and the operations are PTIME on ordered structures (Immerman–Vardi [Known, UNVERIFIED (high)], applied to the definably ordered component). Even PTIME functions such as a cryptographic hash are definable in principle. The relativisation step is **[Conj]**, not checked in detail.
- **What is lost.** **Rq-GRAN**: an integer becomes Θ(log v) facts, and a string becomes Θ(length) facts. Both accommodation definitions count facts and assume indivisible atoms, so per-element fact counts become data-dependent. C-D2's A5 (bounded degree) then *fails for any structure with string attributes*. Huge constant and polynomial factors also hit **Rq-COST**.
- **Result:** valued sorts are **not irreducible for expressiveness**. They are **irreducible relative to Rq-GRAN** (and practically to Rq-COST) **[IA]**. Valued sorts are a *cost-and-accounting* primitive. C-D1 already said this (§5 P1b.2); here it is made precise.

### 2.4 U4 Builtins on atoms (U4a order, U4b functions)

- **[IA]** By §2.3, every PTIME builtin is derivable from decomposed values plus LFP, at the cost of Rq-GRAN. So **no builtin is expressively necessary**. Each builtin is a cost primitive.
- **Correction to C-D2 headline 3** ("order on keys is derivable through linked facts"). **[CEx]** This holds for orders that are *part of the state*: insertion order and sibling order, which the structure owns as data. It is **false for value-intrinsic orders** such as lexicographic order on strings, when atoms are opaque. With equality-only `Bytes` atoms, no linked-fact structure can *place a new atom* into lexicographic position, because placement needs the comparison. So the order is recoverable only by decomposing values (§2.3), at the cost of Rq-GRAN. Range scans by key value therefore need either U4a or decomposition.
- **The real hazard of U4b is openness, not existence [IA].** A *fixed, closed, total, deterministic* builtin signature Β (C-D2) keeps the core analyzable. An *open* signature (C-D1 P7) lets an extension register `apply(blob, op) → blob`, which reopens the F-001 vacuity at the atom level (C-D1 §3.3(2)). **Relative to Rq-INSP, open plug-ins are inadmissible.** A closed Β is admissible, but every new invariant over atom internals (C-D2 §6.4: content hashes, collations) then requires a *foundation change*. That is a conflict between Rq-INSP and closure under future structures (§3).
- **Result:** K0 takes Β as a **parameter** of the foundation (§5), with Β = {=} on valued sorts plus the arithmetic of the counting sort as the minimal instance.

### 2.5 U5 Number/counting sort

- **Merge with `Int` (C-D2's choice).** **[IA]** This is possible only with a termination discipline. With unrestricted `Int` and recursion through `+`, queries can diverge (for example `n(x+1) ← n(x)`). C-D2 bans recursion through arithmetic. C-D1 bounds `Num` by the size of the active domain, which is the standard FPC number sort.
- **[IA]** These are *different* disciplines with different power. The bounded sort allows `+1` inside a fixpoint, so BFS distance `dist(u, v)` is definable (C-D1 §4.4). The stratification ban does not allow it (see §2.7). **Recommendation:** K0 adopts the **bounded counting sort** (C-D1). It meets Rq-POLY *and* Rq-EXPR (`dist`), while unbounded `Int` stays a valued sort with non-recursive builtins.
- **Result:** U5 merges with U7b (counting). It is one primitive: "the counting sort and counting terms".

### 2.6 U6 Finite fact-set state

- **Attempt A, drop the inspectable carrier (pure coalgebra).** **[MC]** F-001 (`formal/lean/Quintessence/Vacuity.lean`, `blob_accommodates`): an unrestricted host accommodates every specification, so this is vacuous. **Irreducible relative to Rq-INSP**, in the sense that *some* inspectable carrier is required. The specific choice is not forced.
- **Attempt B, alternative carriers.** **[IA]** Byte-ordered maps, record heaps and labelled graphs are inter-encodable with fact sets at O(1) overhead per element (C-D2 §2.1; C-D1 §5 P2). **[Known]** Under Hull's dominance hierarchy (VERIFIED), these encodings are at least query-definable ("calculous"). Choosing fact sets is an engineering decision, not an irreducibility result.
- **Attempt C, minimal shape.** **[IA]** n-ary facts reduce to binary facts plus one minted id per fact plus an n-way uniqueness guard (C-D2 T10). **[Known, UNVERIFIED (high)]** Every finite structure is FO-interpretable in a graph, i.e. in a single binary relation (standard; see e.g. Hodges, *Model Theory*). So "number of relation symbols" can be driven to 1. This shows that **primitive count is gameable** (§3.1).
- **Reflection (static Σ vs relation heads as identities).** **[IA]** Reflection is *derivable* from a static signature by the EAV/meta encoding (C-D1 §4.2(a): `Attr`, `Cell`). The cost is that sort checking is demoted to guards. Conversely, a static signature is a reflective state with a guard that freezes `REL` facts. **Mergeable; the choice is a cost/typing decision.** K0 uses reflection because it makes U15 derivable (§2.14) and makes schema change a transition, not an upgrade (C-D1 §9, item 6).

### 2.7 U7 The logic (FO + recursion + counting)

**U7a recursion.**
- **Attempt A, plain FO.** **[Known]** Transitive closure is not FO-definable (Aho–Ullman 1979, VERIFIED). Acyclicity of `child` is therefore not FO-definable. **Irreducible for *observations*** (`reachable`, `subtreeEqual`) **relative to Rq-EXPR**.
- **Attempt B, materialised closure (C-D2 §4.3(b)).** Maintain `anc` and check it in FO. **[IA]** A move rewrites O(s·d) facts, which violates **Rq-LOC**. Worse, under **Rq-ENF** an FO guard cannot check that `anc` *is* the transitive closure of `child` (that check is itself TC). A non-cooperating writer can corrupt `anc` undetected. So this route also needs write-encapsulation: only the core's maintenance program may write `anc`.
- **Attempt C, dynamic complexity.** **[Known, UNVERIFIED (high) for existence; details UNVERIFIED]** Directed reachability is maintainable in DynFO: FO-definable updates to polynomial-size auxiliary relations (Datta, Kulkarni, Mukherjee, Schwentick, Zeume, "Reachability is in DynFO", ICALP 2015; journal version in J. ACM). **[IA]** So LFP can be removed from the *logic* by moving it into (i) auxiliary state of size poly(n), (ii) in-core bulk updates that are FO-definable but non-local (violating **Rq-LOC** and C-D1's **Rq-INJ**, since auxiliary relations are extra state), and (iii) write-encapsulation of the auxiliary relations. **This is relocation, not removal (§4).**
- **Attempt D, stored witnesses (new; "proof-carrying state").** **[IA]** A finite directed graph is acyclic iff it admits a rank function `r` with `r(child) > r(parent)`. This is FO-checkable over a valued sort with order. Store `rank(x, k)` as data and install the FO guard `child(p,_,c), rank(p,k), rank(c,k') → k < k'`. Acyclicity is then **enforced** (Rq-ENF) by an **FO** guard. More generally **[Known]**, Fagin's theorem (∃SO = NP; UNVERIFIED (high) in prior-art) implies that *any* NP-definable invariant can be enforced by an FO guard over stored witness relations. This **refutes the framing** of C-D2 §5.6 and §6.4 that "3-colourability cannot be enforced unless P = NP". It *can* be enforced if a colouring is stored. The costs:
  - **Rq-INJ** fails: many rankings or colourings per abstract state. This is fine under C-D2's many-to-one α and fatal under C-D1's A2.
  - **Rq-GEN** may fail, because the witness is non-canonical data visible to observers.
  - **Rq-LOC** fails in the worst case: a move may force re-ranking a whole subtree. That ranking schemes cannot avoid Ω(subtree) worst-case changes is **[Conj]** (cf. dynamic topological ordering; no citation verified).
  - Clients bear the burden of computing witnesses.

  Witnesses do not help *observations*: `reachable(u, v)` still has to be computed.
- **Result:** recursion is **irreducible in queries relative to {Rq-EXPR, Rq-POLY-with-FO}** (Aho–Ullman). It is **irreducible in guards relative to {Rq-ENF, Rq-LOC, Rq-INJ}** jointly [IA]. Dropping Rq-INJ or Rq-LOC makes it derivable (Attempt D or C).

**U7b counting.**
- **[Known, UNVERIFIED (high)]** Parity of the domain is not definable in FO+LFP on unordered structures. This follows from the 0-1 law for fixpoint logic (Blass, Gurevich, Kozen, *Information and Control*, 1985). So `size` is not derivable from U7a. **Irreducible relative to {Rq-EXPR (`size`, bag multiplicity), Rq-GEN}**.
- **Attempt, ranking witness.** Store a bijection `rank: entries → {1..n}` and check in FO: injective, `rank ≥ 1`, and every `k > 1` in use has a predecessor `k − 1` in use. This needs `−1` in Β. **[IA]** Then `size = max rank`. **Cost:** this is an order on the entries stored as data. It is non-canonical, so it leaks history and fails **Rq-GEN**. It also needs O(n) renumbering on delete, which fails **Rq-LOC**. **[IA]** This is the Immerman–Vardi picture in miniature: with order, counting comes for free; without order, counting must be primitive.
- **Divergence check.** Is C-D2's L (stratified aggregation, no arithmetic in recursion) able to define `dist(u, v)`? **[Conj]** No. Shortest-path length needs either `+1` inside recursion or a pre-existing ordered numeric domain of size ≥ diameter in the active domain. C-D2 has neither in general. If this is right, **C-D2 fails Rq-EXPR for C-D1's graph observer set.** C-D2 did not claim `dist`, so this is a gap between the candidates' visible-structure specifications, not an internal error. **[Unres]**, Lean target LT-9.
- **Comparison of U7 as a whole.** **[Known, UNVERIFIED (medium)]** Stratified Datalog¬ is strictly less expressive than fixpoint logic on unordered finite structures (Kolaitis, "The expressive power of stratified logic programs", *Information and Computation*, 1991). **[Known, UNVERIFIED (high)]** Least and inflationary fixpoints have equal power on finite structures (Gurevich–Shelah 1986). So **C-D1's Q ⊋ C-D2's L on the Id-part** (modulo C-D2's atom order and arithmetic, which C-D1⁻ lacks). Their exact relationship is **[Unres]**. **Recommendation:** K0 uses FO + IFP + counting with a bounded counting sort (FPC), plus Β.
- **The CFI boundary applies to any fixed generic logic [Known, UNVERIFIED (high)].** Cai–Fürer–Immerman (Combinatorica 1992) show FPC ⊊ generic PTIME on unordered graphs. Whether *any* logic captures PTIME on unordered structures is open (Gurevich's question). **[IA] Consequence for reduction:** the logic cannot be "completed" by adding one more primitive. Any fixed choice is a point in an open-ended hierarchy. This is the main reason, in §5.2, to treat the logic as a **parameter**.

### 2.8 U7c Negation discipline

**[IA]** C-D1 uses full FO negation with positivity for LFP. C-D2 uses stratified negation and denial guards. Under IFP, non-positive bodies are allowed. This is not a separate primitive. It is subsumed by the choice of fixpoint (IFP), and K0 inherits FO negation.

### 2.9 U8 Delta specification: in-core queries (C-D1) vs ground client deltas (C-D2)

- **C-D2 ⊆ C-D1 [IA].** A ground delta is a Q-defined delta whose `del`/`ins` queries copy the params: `D_R = Del-param_R`, `I_R = Ins-param_R`. The binders `ν x̄` become invention clauses indexed by a one-tuple query.
- **C-D1 ⊆ C-D2 under Rq-CONC [IA].** The client evaluates C-D1's `D_R` and `I_R` on its snapshot. It commits the ground delta with read assertions `R = {(q, q(snapshot)) | q among the queries evaluated}`. By C-D2's T3 (value-based validation ⇒ serial equivalence), the effect equals in-core evaluation. Tuple-indexed invention becomes `ν` over a client-computed number of binders.
- **The costs differ, and neither dominates [IA]:**
  - *Core work.* Validating `R` means re-evaluating each `q_i` at commit. That is **at least** the core work of evaluating C-D1's queries in-core, so C-D2's design does not reduce core evaluation for Q-definable updates. It adds conflict exposure (false aborts) and a round trip.
  - *Contention.* Increment is not expressible as a ground delta without a read. That is C-D2's open item ("blind atomic ops", §5.5 Fut). As an in-core Q-defined delta with `+` in Β, `ins = {kv(k, v+1) | kv(k, v)}` is **conflict-free by construction**, which is the FDB atomic-op pattern (`foundationdb.md` §4). **Merging U8 in C-D1's direction resolves C-D2's open question without a new primitive.**
  - *Generality.* C-D2's client deltas allow updates that are **not definable** in L (arbitrary client computation). C-D1 forbids these. This matters a great deal (§4.3): it is where C-D2's operation clause becomes F-001-vacuous.
- **Result:** **mergeable.** K0 offers Q-defined deltas over (pre-state, params). Ground deltas are the special case where the queries copy params.

### 2.10 U10 Operation guards, and U11 state invariants

- **C-D1's claim, "guards are derivable from invariants".** **[CEx]** This is false as stated. An invariant is a predicate on states. An operation guard is a predicate on `(state, params)`, and it can reject an operation whose result would be *valid* (for example, "remove fails with `absent`" is a precondition, not a state property). With **transition** constraints that see `del`/`ins` (U12), an op-guard *is* derivable. The operation inserts a transient marker fact `Op_m(params)`, which the same commit also deletes, so it lives only in `ins`. A transition constraint "if `ins` contains `Op_m(p)` then `guard_m(pre, p)`" enforces it. **[IA]** Cost: O(1) extra facts per commit. Error labels come from the constraint's name. So U10 merges into U12 if U12 exists, and is *not* derivable in C-D1.
- **U11 ⊂ U12.** A state invariant is a transition constraint mentioning only `post` (C-D2 §2.4). This merge holds **[Def]**.

### 2.11 U12 Transition constraints

- **Attempt, derive from state invariants.** Two routes:
  - **[CEx]** Without history, the derivation is impossible. Take the specification "Int register, may only increase". The states `{v=1}` and `{v=2}` are both valid. Any set of state invariants that admits the transition 1→2 also admits 2→1, because admission depends only on the target state. Fails **Rq-TRANS**. (Lean LT-2; trivial.)
  - **[IA]** With history, the derivation is possible: store `Prev(v)` facts in an append-only log and impose the state invariant "current ≥ every `Prev`". But the log's append-only property is *itself* a transition constraint. Without U12 it can only be *maintained*, not enforced, and it can always be deleted. So **under Rq-ENF the derivation is circular**. State invariants plus history cannot enforce history's own immutability **[IA]**.
- **Result: irreducible relative to {Rq-TRANS} or {Rq-ENF + any two-state constraint}.** C-D1 lacks U12, and that is a defect of C-D1 relative to Rq-NOABA (§2.2) and to version persistence (C-D1 §9, item 5). With U12, history is derivable (C-D2 §7.1(6)), with O(history) storage.

### 2.12 U13 Read validation

- **[IA] Read validation is a parametrised guard.** A read assertion `(q_i, expected_i)` is the admissibility condition `∀x̄. q_i(x̄) ↔ Expected_i(x̄)` over the pre-state, with `Expected_i` passed as params. That is an FO formula over Q plus the params. C-D2's `Conflict(i)` is a guard-violation label. Commit semantics coincide if `Conflict` is checked before `Violation` (an ordered guard list). **Result: mergeable into the admissibility predicate (U10/U12).** The cost is zero in mechanism; there is a naming change in the error taxonomy. (Lean LT-4.)
- **Is it needed at all?** **[IA]** Under serial semantics, no. Under Rq-CONC with *in-core* deltas (U8 merged), a client that needs no snapshot-dependent computation needs no read assertions, because the core evaluates the operation's queries at commit time. Read validation is required exactly for **client-side computation that is not L-definable** under Rq-CONC. So its necessity is tied to permitting non-definable client computation (§4.3).

### 2.13 U14 Operation sequencing

- **[IA] / [Conj]** Without invention, `u1; u2` folds into a single update by substituting `u1`'s post-state definitions into `u2`'s queries (C-D1 T5). **[Conj]** *With* invention, sequences fold into a single update with tuple-indexed invention. Ids invented in `u1` are indexed by old tuples, so `u2`'s invention over tuples containing them can be re-indexed by tuples of old values (composition of Skolem functions). Intermediate guards fold by the same substitution. **Result: derivable.** It is a convenience, not a primitive. Cost: the folded queries can be larger, up to the product of the step sizes.

### 2.14 U15 Namespaces

- **[IA] Derivable** (C-D2's derivation is correct): with reflective heads (U6) and minting (U2), each installation allocates fresh heads, so vocabularies are disjoint by construction (Lean LT-6). Human-readable names (`NAME` facts) are optional data.
- **The distinction that matters.** Namespaces give *disjointness*. *Isolation* (who may write a vocabulary) is authority, U17. C-D1's P6 bundles the two; separating them is a reduction.

### 2.15 U16 Encapsulation (export-only reads; writes only through own operations)

- **Write side.** **[IA]** C-D1's "only `Ops_E` may write `Σ_E`" is derivable in a K0-like system as a transition constraint on `V_E`. The constraint says: "Δ restricted to `V_E` equals the delta of some `m ∈ Ops_E` for some params `p`, where `p` is carried as a marker fact". The delta of `m` is Q-definable, so the equality "post|V_E = (pre|V_E \ D_m) ∪ I_m" is a Q-formula. Cost: the constraint evaluates the operation's queries, the same work C-D1 does. Invention appears as an existential over fresh ids, which needs care: the fresh ids must be exactly `ins`-ids `∉ Alloc`, checkable in FO. (Lean LT-13.)
- **Read side.** **[CEx]** In C-D2, "E may read E1's view but not E1's base relations" is **not** expressible. `vis_p` filters base facts, so a view evaluated under `vis_p` sees nothing of an invisible base. **Derivation:** materialise the view into a relation `V` that the reader can see, and install the enforced guard `post V = q(post base)`. **Cost:** storage, maintenance deltas that can be non-local (fails Rq-LOC), and evaluating `q` on every commit to the base. The alternative primitive is *definer-rights views* (`vis_p` extended to named views), which enlarges U19.
- **Result:** write-encapsulation is derivable from U12 plus U17. Read-encapsulation is derivable from U12 plus U19 plus materialisation (cost: Rq-LOC), or needs an enlarged U19. C-D1's G7 (interchangeability of bisimilar interfaces) depends on read-encapsulation. **Without some form of U19, G7 is unavailable in any merged design** [IA].

### 2.16 U17 Principals and grants

- **Attempt A, no principal input.** **[IA]** If admission does not mention the principal, then for all `p`, `p'`, `admits(σ, p, Δ) ↔ admits(σ, p', Δ)` (C-D2 T12). **Rq-WHO** fails. *C-D1 has no principals, and its "authority" is what-authority (U16 write side). C-D1 therefore fails Rq-WHO: anyone may invoke any exported operation.*
- **Attempt B, capabilities as identities.** **[CEx]** (C-D2 §5.7) Identities are readable, so possessing one is not authority. This fails unless Rq-RCONF already holds, which is circular.
- **Attempt C, secrets plus a one-way builtin (new).** **[IA]** Store `Cred(role, h)` with `h = H(s)` for a secret `s` known only to the role holder. A commit carries `s` in a transient marker fact, deleted in the same commit, and a transition constraint checks `H(marker) = h`. Replay protection uses a fresh nonce from U2 and a `Used` tombstone (U12). This derives Rq-WHO **without a principal primitive**, *provided*:
  - Β contains a one-way function H. That adds an assumption: one-way functions exist, which is unproven and stronger than P ≠ NP. **[Known, UNVERIFIED (high)]** (standard cryptographic folklore). It also adds a trusted builtin to the TCB.
  - Commit contents are confidential in transit and are not logged in readable form.
  - **Rq-DET** is weakened in spirit: security is computational, not absolute.

  **Result:** U17 is **irreducible relative to {Rq-WHO, no cryptographic assumption}**, and **derivable relative to {Rq-WHO, one-way H ∈ Β, confidential commit channel}**. Note: C-D2 *also* assumes authentication is external. **The principal input is the interface to an authentication assumption that lives outside the foundation either way.** The derivation makes that assumption explicit rather than removing it.
- **Grants as data.** **[IA]** `GRANT` facts plus guards with recursion give delegation chains (C-D2 §5.7, [H] there). Grants are derivable data on top of U17 + U12. They are not a separate primitive.

### 2.17 U18 Reflective constraints and the bootstrap meta-guard

- **Bootstrap guard.** **[IA] Derivable from the genesis state.** Put a *self-protecting* guard `g0` in the genesis state. `g0` says: "a commit that touches any `Meta`-headed fact, or that deletes `GUARD(g0, …)`, is admitted only if `principal ∈ Admin`". C-D2 checks guards against the pre-state, so a commit deleting `g0` is checked by `g0`. Hence `g0` is as permanent as the hard-wired guard, relative to non-admin principals. (Lean LT-5.) Cost: none in mechanism. The fixed point lives in data. A hard-wired guard differs only in that *no* principal can remove it. If that is required ("the root of trust cannot be removed even by admins"), use the variant "no commit deletes `GUARD(g0, …)`", which is still data.
- **Reflection itself** (the core interprets `GUARD` facts as constraints). **[IA]** This is **irreducible relative to {Rq-ENF, constraints installable at runtime}**. Without it, constraints are static extension declarations (C-D1). Installing a new extension is then an *upgrade outside the transition system*, where none of the commit guarantees apply (C-D1 §7.3(6), §9 item 6). Static installation is a coherent alternative if runtime installation is not required. *This is the one place where K0 is chosen to be stronger than strictly necessary,* because C-D1's upgrade gap is a guarantee hole.
- **Well-foundedness.** **[IA]** "Guards are read from the pre-state" is what makes reflection well defined. Reading guards from the post-state would let a commit disable the guard that should reject it. This is a **Definition**-level rule, not a primitive, and K0 keeps it.

### 2.18 U19 Read filter

- **[IA]** It cannot be derived from write-side mechanisms: guards govern admission of commits, not observations. A client given the whole snapshot cannot be made to un-see it (C-D2 §5.4). **Irreducible relative to Rq-RCONF.** **K0 excludes Rq-RCONF** (§5.1), so K0 has no U19. The cost is listed in §5.4: no read-encapsulation, so no G7.

### 2.19 U20 Veto authority

- **[IA]** Both candidates independently found that installing a constraint over someone else's vocabulary is an exercise of authority, because it can block their transitions. In K0 this is derivable: the bootstrap guard `g0` (§2.17) admits a `GUARD` fact mentioning head `r` only if `GRANT(p, r, veto)` holds. It is **not a primitive**; it is a policy written in U12 + U17.
- **[Known, UNVERIFIED (high)]** Joint satisfiability of composed constraints is undecidable, because finite satisfiability of FO is undecidable (Trakhtenbrot). So veto conflicts cannot be prevented statically under any merge. This is a property of composition, not of any primitive.

### 2.20 U9 Atomic multi-fact commit

- **Attempt, single-fact commits only.** **[CEx]** (new, and cleanly formalizable). Take the tree invariants: unique parent (FD) and every non-root node has a parent. Consider `move(c, p → p′)`. The states before and after differ in exactly two `child` facts. Every path of single-fact commits between them passes through a state with either two parents for `c` (insert first, which violates the FD) or no parent (delete first, which violates the parent requirement). So, with **Rq-ENF** checked at every commit and **Rq-REF** (`c` keeps its identity), `move` is impossible. Single-fact commits force giving up one of: enforcement at every commit, identity-preserving move, or the tree invariants. (Lean LT-1.)
- **Attempt, cooperative protocols** (intent records, copy-on-write root swap; Percolator). **[IA]** These satisfy Rq-ATOM only for cooperating readers (C-D2 T11). Under Rq-ENF the invariant has to be weakened to "valid unless an intent is pending", so it is no longer the specification's invariant.
- **Result: irreducible relative to {Rq-ENF, Rq-REF, Rq-EXPR(tree move)}**, or to {Rq-ATOM}. Under serial semantics *with simultaneous multi-fact update* (C-D1 P4), U9 is not a separate mechanism. It is the statement that one update is one transition. The primitive is "one admitted transition may change many facts". Concurrency adds nothing to that primitive beyond linearizability (U21, an assumption).

### 2.21 Summary of §2

| U# | Verdict | Irreducible relative to | Derivable relative to (cost) |
|---|---|---|---|
| U1 | keep (as generic sort flag) | Rq-REF ∧ Rq-GEN | counters (lose Rq-GEN) |
| U2 | keep | Rq-REF ∧ Rq-GEN ∧ Rq-DET | client random ids + freshness guard + tombstones (lose Rq-DET; needs U12) |
| U2′ | fold into U2 semantics | Rq-NOABA (some mechanism) | tombstones + U12 (observable storage) |
| U3 | keep | Rq-GRAN | hash-consed decomposition (lose Rq-GRAN, Rq-COST) |
| U4 | parameter Β | none for expressiveness | decomposition + LFP (lose Rq-GRAN); value-intrinsic order needs U4a or decomposition |
| U5 | merge into U7b | — | — |
| U6 | keep (some inspectable carrier) | Rq-INSP [MC F-001] | other carriers at O(1) (engineering choice) |
| U7a | keep | Rq-EXPR queries [Known]; guards: Rq-ENF ∧ Rq-LOC ∧ Rq-INJ | DynFO aux state (lose Rq-LOC, Rq-INJ); stored witnesses (lose Rq-INJ, Rq-LOC, maybe Rq-GEN) |
| U7b | keep (bounded counting sort) | Rq-EXPR(size) ∧ Rq-GEN [Known, UNVERIFIED] | stored ranking (lose Rq-GEN, Rq-LOC) |
| U8 | merge (in-core Q-defined deltas ⊇ ground deltas) | — | — |
| U9 | keep | Rq-ENF ∧ Rq-REF ∧ tree move; or Rq-ATOM | cooperative protocols (lose Rq-ATOM/Rq-ENF) |
| U10 | merge into U12 | — | marker facts (O(1) per commit) |
| U11 | special case of U12 | — | — |
| U12 | keep | Rq-TRANS; Rq-ENF + any two-state constraint | history + state invariants (circular under Rq-ENF) |
| U13 | merge into admissibility | needed only for non-definable client computation under Rq-CONC | parametrised guard (zero cost) |
| U14 | derived | — | folding (Conj with invention) |
| U15 | derived | — | fresh heads (needs reflective U6) |
| U16 | derived (write); needs U19 (read) | read-encapsulation: Rq-RCONF-like | transition constraint; materialised views (lose Rq-LOC) |
| U17 | keep | Rq-WHO ∧ no crypto assumption | one-way H in Β + confidential channel |
| U18 | keep reflection; derive bootstrap | Rq-ENF ∧ runtime installation | static constraints (lose runtime installation; upgrade gap) |
| U19 | drop in K0 | Rq-RCONF | none |
| U20 | derived policy | — | g0 + grants |
| U21 | assumption | — | — |

---

## 3. Minimality notions and their conflicts

### 3.1 The notions [Def]

| Notion | Measure | Notes |
|---|---|---|
| **M1 Primitive count** | number of independent primitives | **Gameable [IA]**: everything can be merged into one "admissible transition" primitive `commit(p, x)` whose admissibility is one huge formula. Relation count goes to 1 by graph interpretation (§2.6). Count is meaningful only *together with* an independence proof (prior-art §8.3 recommendation): no primitive definable from the others **relative to a fixed requirement set**. |
| **M2 Assumption strength** | built-in invariants, environmental assumptions (determinism, entropy, cryptography, authentication, linearizability) | C-D2's S-B argument is an instance. |
| **M3 TCB size** | what must be trusted: evaluator, builtins, commit algorithm, bootstrap | dominated by the logic's evaluator (both candidates). |
| **M4 Evaluation cost** | per-commit, per-query asymptotic cost | for fixed code; not the same as data complexity. |
| **M5 Composition complexity** | number and kind of cross-extension interaction channels: reads, constraints (veto), operation invocation; decidability of their interaction | |

### 3.2 Concrete conflicts

| # | Trade-off | Improves | Worsens | Evidence |
|---|---|---|---|---|
| C1 | Remove U7a from guards using stored witnesses (rank) | M3 (FO evaluator only), M1 | Rq-INJ, Rq-LOC, M4 (worst-case re-ranking), client burden | §2.7 D |
| C2 | Remove U7a using DynFO auxiliary state | M3 (logic) | M4 storage poly(n); M3 grows again (in-core maintenance program must be trusted); Rq-LOC | §2.7 C |
| C3 | Remove U2 (client random ids) | M1 | M2 (entropy; probabilistic liveness), observable storage | §2.2 B |
| C4 | Remove U3/U4 (decompose values) | M2 (no trusted builtins), M3 | M4 (log/linear blow-up), Rq-GRAN | §2.3 |
| C5 | Remove U17 (secrets + one-way H) | M1 | M2 (one-way functions), M3 (H trusted) | §2.16 C |
| C6 | Open builtins (C-D1⁺ P7) | expressiveness for future structures | Rq-INSP (blob loophole), M3 unbounded | §2.4 |
| C7 | Closed builtins (C-D2) | Rq-INSP, M3 | every new atom-internal invariant is a foundation change | §2.4 |
| C8 | In-core Q-defined deltas (C-D1 U8) | M4 under contention (no read conflicts; conflict-free increment); fewer round trips | M3 slightly (delta evaluation; same evaluator); DoS surface: core runs extension queries | §2.9 |
| C9 | Client-computed deltas (C-D2 U8) | expressiveness of operations (non-definable updates allowed) | operation clause becomes F-001-vacuous (§4.3); validation cost ≥ in-core evaluation | §2.9, §2.12 |
| C10 | Reflective constraints (U18) | runtime installation; schema change as a transition | M5: any principal with veto grants can block others; M3: reflective evaluator | §2.17 |
| C11 | Bounded counting sort (C-D1) vs stratified Int (C-D2) | bounded: Rq-EXPR (`dist`) with Rq-POLY | bounded: Num is not a stored value sort, so there are two number-like sorts (M1 +1) | §2.5 |
| C12 | Order on Ids | Rq-EXPR on unordered graphs, up to PTIME capture [Known, Immerman–Vardi, UNVERIFIED (high)] | Rq-GEN | C-D1 §6.4 |
| C13 | Fewer relation shapes (binary/EAV) | M1 (shapes) | M4 (joins per fact), M5 (n-ary keys become multi-relation guards) | §2.6 C |

**[IA] There is no simultaneous minimum.** C1–C5 each lower M1 or M3 and raise M2, M4 or a requirement violation. C6 vs C7 is a direct conflict between Rq-INSP and closure under future structures. C12 is a direct conflict between expressiveness and Rq-GEN, and **[Known]** CFI plus the open status of Gurevich's question mean no known primitive removes it. Every "minimal" claim must therefore name its notion and its requirement set. K0 (§5) is minimal **in M1 subject to a fixed requirement set**, with M2 as tie-breaker.

---

## 4. Relocation audit: where complexity went

### 4.1 Into the evaluator [IA]

Both candidates keep the core small by putting all expressiveness into one language (Q or L). The *evaluator* is then the TCB (C-D2 §7.2 says this explicitly) and the cost centre:
- naive recursive guard checking is O(|state|) per commit;
- incremental maintenance of recursive views under deletion is hard;
- per-commit cost is polynomial, but the exponent is chosen by the extension author through fixpoint arity (C-D1 §7.3(1)).

Neither candidate counts the evaluator's design in its minimality claims. **Every reduction in §2 that removes a mechanism by "expressing it in L" moves weight into this component.**

### 4.2 Into extensions and encodings [IA]

Linked sibling chains, positions-by-counting, fractional order keys, schema-as-data, tombstones, marker facts, materialised views and witness relations are all patterns that each extension author must get right. The foundation enforces only whatever the author declares (C-D1 §7.2). The §2 derivations (U2 via tombstones, U10 via markers, U16 via materialised views, U17 via secrets) are *patterns*, and patterns are where correctness obligations accumulate. **Recommendation:** each pattern should become a library with a machine-checked correctness lemma (an LT-target), or its removal from the primitives is only nominal.

### 4.3 Into the client, and the vacuity it reintroduces [IA]

In C-D2, operations `τ_o` are *arbitrary client procedures* that end in one commit (C-D2 A1). Apply F-001's argument to the **operation clause alone**: for any S whose states decompose (A5) and whose invariants are L-definable (A2), *every* computable operation is accommodated, because the client computes `s'` however it likes and commits the difference. **Consequences:**
- C-D2's foundation guarantees "every transition lands in `Inv`". It does not guarantee "the transition is the specified one". C-D2 acknowledges this as a semantic fault (§7.3).
- The non-trivial content of C-D2's accommodation is in A2/A4/A5/A6, not in A1.
- C-D1 restricts operations to Q-definable updates, so its operation clause is non-vacuous, at the cost of expressiveness (`increment` fails in C-D1⁻).

K0 (§5) keeps both options. Q-defined deltas give operation-level guarantees. Ground deltas are allowed, and a transition constraint can pin an operation's input-output relation when the extension wants it enforced (§2.15). **The vacuity is then explicit and opt-out, per operation.** (Lean LT-12 states it.)

### 4.4 Into the accommodation definition [IA]

Both candidates block blob encodings by *granularity honesty*:
- C-D1 F4 / §3.3(2): the granularity declaration;
- C-D2 §3.4: the choice of `Elem`.

This is a review obligation, not a theorem. Removing atom builtins (§2.3) makes it worse, because A5 then penalises every string. The reduction exercise shows that **Rq-GRAN is load-bearing for the irreducibility of U3**. If a later stage changes the cost measure (bytes instead of facts), the U3 verdict must be redone.

### 4.5 Into assumptions [IA]

- Authentication is external (C-D2 §2.8). The §2.16 derivation turns it into a cryptographic assumption, which is visible but still outside.
- Linearizability and durability are refinement obligations (C-D2 §1.11).
- Entropy (for §2.2 B).

### 4.6 Into genesis data [IA]

The bootstrap guard moves from code to genesis data (§2.17). That does not shrink trust. It shrinks the *mechanism*: the trusted thing becomes "the genesis state", which is inspectable and checkable by the same evaluator.

### 4.7 Into the meta-level [IA]

C-D1's modules, static signatures and upgrades sit outside the transition system, so C-D1's guarantees have a hole at upgrade time. C-D2's reflection removes the hole by paying with M5 (§3.2 C10).

---

## 5. Proposed minimal kernel K0

### 5.1 Requirement set R(K0) [Def]

K0 is required to meet **exactly**:

> Rq-INSP, Rq-REF, Rq-GEN, Rq-ENF, Rq-TRANS, Rq-ATOM, Rq-LOC, Rq-WHO, Rq-CONC, Rq-DET, Rq-NOABA, Rq-POLY, Rq-EXPR, Rq-GRAN, and **runtime installation of constraints**.

K0 is **not** required to meet: Rq-RCONF (read confidentiality), Rq-INJ (C-D1's no-spurious-states; K0 follows C-D2's many-to-one α), Rq-COST (native asymptotics), notification/watch, version persistence (derivable), distribution, or PTIME-completeness on unordered structures (blocked by CFI).

Choosing Rq-DET means no entropy or cryptographic assumptions are allowed, and that choice keeps U2 and U17 primitive. Dropping Rq-INJ is what makes witness-based patterns *available* to extensions, but K0 does not rely on them.

### 5.2 K0 primitives [Def]

K0 is parameterised by a **logic L** (default: FO + IFP + counting with a bounded counting sort, i.e. FPC) and a **closed builtin signature Β** over the valued sorts (default: equality only).

| # | K0 primitive | Merges / replaces | Justification (irreducible relative to) |
|---|---|---|---|
| K1 | **Sorted universe:** finitely many sorts, each flagged *generic* (equality only, permutation-invariance required) or *valued* (with Β). One generic sort `Ident` is mandatory. | U1, U3, U4 (as parameter Β) | Rq-REF ∧ Rq-GEN (generic); Rq-GRAN (valued) |
| K2 | **State:** finite set of facts whose heads are `Ident`s (reflective), together with the minting record `Alloc` | U6, U2′, U15 (derived) | Rq-INSP [MC F-001] |
| K3 | **Fresh minting**, tuple-indexed by an L-query, with fresh = `∉ Alloc` | U2, U2′ | Rq-REF ∧ Rq-GEN ∧ Rq-DET ∧ Rq-NOABA |
| K4 | **Logic L** with Β: one language for queries, deltas and constraints | U7, U5, U7c | Rq-EXPR [Known: Aho–Ullman; Blass–Gurevich–Kozen (UNVERIFIED)] |
| K5 | **Admissible atomic commit:** `commit(p, params, op)`, where `op = (del, ins, new)` are L-queries over (pre-state, params); ground deltas are the case where the queries copy params. The result is applied iff every installed constraint (read from the pre-state, in a fixed order, giving labelled errors) holds. Commits are linearizable. | U8, U9, U10, U13, U14, U21 | Rq-ATOM; Rq-ENF ∧ Rq-REF ∧ tree move [CEx §2.20] |
| K6 | **Reflective transition constraints:** `GUARD` facts holding L-formulas over `pre, post, del, ins, params, principal` | U11, U12, U18 (bootstrap → genesis `g0`), U16-write, U20 | Rq-TRANS; Rq-ENF ∧ runtime installation |
| K7 | **Principal input** to admission | U17 (grants are data) | Rq-WHO ∧ Rq-DET (no crypto) |

**Genesis [Def].** The initial state contains the self-protecting meta-guard `g0` (§2.17) and the `REL`/`GUARD`/`GRANT`/`NAME` heads.

**Count.** Seven kernel primitives plus two parameters (L, Β). C-D2 had seven primitives plus a hard-wired bootstrap, a separate read-validation mechanism and a read filter. C-D1 had seven primitives plus a meta-level module system. K0's count is not the point: **[IA] K0 strictly subsumes the transition-level guarantees of both candidates** (C-D1's Q-defined operations via K5; C-D2's ground deltas and read assertions via K5, and its transition guards via K6). It also fixes C-D1's U2′ and U12 gaps. It drops only U19.

### 5.3 Independence of K1–K7 relative to R(K0) [Conj]

**[Conj] (K0 independence).** For each `Ki`, the system `K0 \ Ki`, with `Ki` replaced by any construction from the remaining primitives that meets R(K0) \ {the requirement named for `Ki`}, fails the named requirement.

Evidence by primitive:
- K1 (generic flag): [IA] §2.1.
- K2: [MC] F-001 (relative to a carrier-free host).
- K3: [Known] domain preservation of generic queries + [IA] §2.2.
- K4 recursion and counting: [Known] for queries.
- K5: [CEx] §2.20.
- K6: [CEx] §2.11.
- K7: [IA] §2.16 (T12-style).

This is a conjecture because "any construction from the remaining primitives" is not yet formally delimited. It needs the restricted-mechanism notion of accommodation that F-001 calls for.

### 5.4 Cost of each removed or merged primitive

| Removed from K0 | What the absence costs |
|---|---|
| U19 read filter | No read confidentiality. No read-encapsulation, so C-D1's G7 (bisimilar interfaces interchangeable) is unavailable. Observations of one extension can depend on another's internals. |
| Hard-wired bootstrap (U18) | None in power. Trust is placed in the genesis state. An admin-removable `g0` is weaker than hard-wired unless the "never delete g0" variant is used. |
| Separate read validation (U13) | None in power. The error taxonomy merges `Conflict` into labelled guard failures (ordered first). |
| Separate op guards (U10) | One O(1) marker fact per guarded operation when the guard must be *enforced* (not merely checked by the operation's own admissibility). |
| Static modules / namespaces (C-D1 P6, U15) | Sort typing is demoted to constraints. Disjointness comes from minting, not from naming. No acyclic-import discipline is enforced unless written as a constraint. |
| Separate Num sort as a stored value (U5) | Numbers bigger than the state size are valued `Int` atoms with non-recursive Β only. |
| Open builtins (C-D1⁺ P7) | Structures needing atom-internal computation (hashes, collations) need a Β change, i.e. a foundation-version change. This is a deliberate cost (C7). |
| Watch/notification (C-D2 Unres) | Polling. Unbounded latency. A cost primitive, not semantic. |
| Order on Ids | No PTIME-capture on unordered states (CFI). Structures that need canonical enumeration must store order as data. |

### 5.5 One foundation or several? [IA]

**Proposal: one carrier, three complementary components.** The result is a foundation *triple* (Substrate, Logic, Discipline), not a single structure. It is also not several independent foundations.

1. **Substrate** (K1, K2, K3): finite sorted relational structures with generic identity and minting. This is the *model* side.
2. **Logic** (K4 with parameter Β): what the core can see and define. This is the *sentence* side.
3. **Transition discipline** (K5, K6, K7): admissible atomic commits under reflective constraints and principals. This is the *dynamics and authority* side.

Reasons:

- **(a) Each component is irreducible relative to a requirement that the other two cannot address.** Substrate without logic satisfies Rq-INSP only nominally: there is nothing to check with, so the result is close to F-001. Logic without discipline gives no enforcement (Rq-ENF, Rq-ATOM). Discipline without a sufficiently strong logic cannot even state tree-ness (§2.7) or two-state constraints (§2.11).
- **(b) The components vary independently.** The logic must be a *parameter* because the CFI result and the open capture question [Known, UNVERIFIED (high)] mean no fixed generic logic is complete for PTIME on unordered structures. Future structures may need a stronger L (rank operators, choice) or a bigger Β, and neither change should touch the substrate or the discipline. The prior-art institution framework (Goguen–Burstall, VERIFIED) is the established way to make "same substrate, varying logic" precise: substrate = models, L = sentences, satisfaction = evaluation. The discipline is a transition system over the models.
- **(c) The three identity notions of the prior-art trichotomy are all available without a second carrier:** nominal (K1 generic sort), constructive/initial (hash-consing via an injectivity constraint, §2.3, LT-14), and observational/final (bisimilarity as a greatest fixpoint, definable in L when L has fixpoints with negation). **This argues against "several foundations" in the sense of several carriers.**
- **(d) A fourth component is likely but not established.** Distribution and replication: under CALM [Known, VERIFIED], non-monotone operations need coordination. K0's linearizable commit stream hides this. A replicated variant would need a *coordination* component (monotone fragment vs coordinated fragment) on top of the discipline. **[Unres]**

### 5.6 Criteria for proceeding

- Adversarial review (agent 7) should attack: the K5 merge (§2.9, §2.12), the witness refutation of C-D2 §6.4 (§2.7 D), and the K0 independence conjecture (§5.3).
- Formal verification should start with LT-1, LT-2, LT-3, LT-4 and LT-5: they are small and pin down the key irreducibility claims.
- Before freezing, decide Rq-INJ (C-D1's A2) explicitly. It decides whether witness patterns are legitimate accommodations.

---

## 6. Lean 4 targets (statements only)

These build on `Quintessence.Spec` and `Accommodation₀`. New definitions are suggested: `Sort`, `Val`, `Fact`, `KState := {F : Finset Fact, Alloc : Finset Ident // idsOf F ⊆ Alloc}`, `Formula` (generic over `Ident`), `eval`, `Constraint := KState → Delta → KState → Principal → Prop`, `commitK0`.

- **LT-1 (single-fact commits cannot move with enforced tree invariants).** Let `TreeInv : Finset (Ident × Ident) → Prop` be "child relation is a rooted tree" (unique parent, unique root, acyclic). For distinct `c, p, p'` with `TreeInv E` and `TreeInv E'`, where `E' = (E.erase (p,c)).insert (p',c)`: there is no sequence `E = E₀, E₁, …, Eₙ = E'` over the fixed node set N with `|Eᵢ ∆ Eᵢ₊₁| = 1` and `TreeInv Eᵢ` for all i. It follows from the **lemma form**: `TreeInv_N E → |E ∆ E₁| = 1 → ¬ TreeInv_N E₁`. Adding an edge gives some node two parents, or gives the root a parent. Removing an edge orphans a node, which yields two parentless nodes. Node creation and deletion are separate facts and are excluded by fixing N.
- **LT-2 (state invariants cannot enforce transition constraints).** `∃ (S : Spec) (T : S.State → S.State → Prop), ¬ ∃ I : S.State → Prop, ∀ s s', S.inv s → (I s' ↔ T s s')`. Witness: an Int register with `T s s' := s ≤ s'`.
- **LT-3 (domain preservation ⇒ minting is necessary).** For every generic formula `φ` (commuting with `Equiv.Perm Ident`), `idsOf (eval φ s) ⊆ idsOf s ∪ consts φ`. Corollary: in a system whose deltas are L-queries without invention, and without client-supplied identities, `Reachable s → idsOf s ⊆ idsOf init ∪ consts ops`.
- **LT-4 (read validation is a parametrised guard).** For every C-D2 commit `(p, R, Δ)` there is a K0 constraint `g_R` with `commitD2 σ p R Δ = mapErr f (commitK0 σ p (params := expectedOf R) Δ [g_R] ++ guards σ)`, where `f` maps the `g_R` label to `Conflict`.
- **LT-5 (bootstrap from genesis).** Let `g0` be the self-protecting meta-guard. Then for all reachable σ from `genesis ∪ {g0}` and all `p ∉ Admin`: `admitsK0 σ p Δ ↔ admitsD2 σ p Δ` (with the D2 bootstrap hard-wired), and `g0 ∈ guards σ`.
- **LT-6 (namespaces from minting).** If two installations allocate their heads by `fresh` in distinct commits, their vocabularies are disjoint in every reachable state.
- **LT-7 (counters leak, generic ids do not).** (a) There exist two histories reaching states equal modulo id renaming, and a formula over `Ident` with `<` that distinguishes them. (b) For every `φ` without `<` on `Ident`, `eval φ (π • σ) = π • eval φ σ`.
- **LT-8 (principal necessity).** `(∀ g ∈ guards σ, principalFree g) → ∀ p p', admitsK0 σ p Δ ↔ admitsK0 σ p' Δ`.
- **LT-9 (counting and recursion are needed; stated, likely assumed as axioms).**
  - (a) No FO formula defines acyclicity of a binary relation on finite structures.
  - (b) No FO+IFP sentence without counting defines even cardinality of a pure set.
  - (c) [Conj] `dist` is not definable in stratified Datalog with stratified aggregation and no arithmetic in recursion.
  - Recommendation: introduce (a) and (b) as named axioms, with citations, so their downstream consequences are machine-checked and the dependency shows up in `#print axioms`.
- **LT-10 (witness reduction, positive part).** For a finite relation `E` on `α`: `Acyclic E ↔ ∃ r : α → ℕ, ∀ x y, E x y → r x < r y`. This makes the §2.7 D enforcement claim exact.
- **LT-11 (ranking-witness breaks genericity).** There is a state with a nontrivial automorphism π such that no ranking witness `r` satisfies `r ∘ π = r`. Hence a stored counting witness is non-generic.
- **LT-12 (operation-clause vacuity under client-computed deltas).** For every `S` and every representation `rep` with `α ∘ rep = id` such that every pair of represented states differs by a finite delta: for every `op` of S there is a ground-delta client procedure τ with `Accommodation₀`-style commutation. Hence C-D2's A1 alone does not constrain operations (F-001 restricted to operations).
- **LT-13 (write-encapsulation as a transition constraint).** For a C-D1 extension E with Q-defined operations, there is a K0 constraint `g_E` over `V_E` such that, for all σ and deltas Δ touching `V_E`, `admitsK0 σ Δ [g_E] ↔ ∃ m ∈ Ops_E, ∃ p, Δ = deltaOf m σ p` (modulo fresh renaming).
- **LT-14 (hash-consing gives constructive identity).** Under the constraints "`Cons(c, h, t)` is functional in `c` and injective in `(h, t)`" and acyclicity of `t`, the decoding `dec : Ident → List Bool` satisfies `dec c₁ = dec c₂ → c₁ = c₂` for all live cells.
- **LT-15 (K0 subsumes C-D1 and C-D2 transitions).** There are simulations `D1.exec ↪ commitK0` and `D2.commit ↪ commitK0` that preserve outcomes up to an injective error-label map and fresh renaming. Stated as two `Accommodation₀` instances whose host operations are restricted to `commitK0` calls. This needs the restricted-mechanism notion that F-001 asks for.

---

## 7. Unresolved questions

1. **[Unres]** Exact expressive relationship between C-D1's Q (FPC) and C-D2's L (stratified Datalog¬ + stratified aggregates + ordered atoms + non-recursive arithmetic). Is `dist` definable in L (LT-9c)?
2. **[Unres]** Does tuple-indexed invention fold across sequences (§2.13 Conj)?
3. **[Unres]** Is there a ranking-witness policy for acyclicity with O(1) worst-case changes per move? (Conjectured no; §2.7 D.)
4. **[Unres]** Should Rq-INJ be required? It decides whether stored witnesses (and so NP-invariants via FO guards) count as legitimate accommodation.
5. **[Unres]** What is the minimal read-side primitive that recovers G7: `vis_p` with definer-rights views, or something else?
6. **[Unres]** Is a coordination component needed as a fourth part of the foundation triple under replication (CALM)?
7. **[Unres]** The K0 independence conjecture (§5.3) needs a formal notion of "construction from the remaining primitives". This is the same restricted-mechanism notion F-001 calls for.

## 8. Citations used, and their status

All are taken from `research/prior-art/mathematical-foundations.md` unless marked otherwise. None were newly verified in this session.

- Aho & Ullman 1979: VERIFIED (prior-art §1.3).
- Chandra & Harel 1980: VERIFIED (§1.2).
- Abiteboul, Hull & Vianu 1995: VERIFIED (§1.5).
- Hull 1986: VERIFIED (§1.6).
- Abiteboul & Kanellakis 1989/1998: VERIFIED (§2.6).
- Spivak & Wisnesky 2015: VERIFIED (§3.2).
- Goguen & Burstall 1992: VERIFIED (§5.3).
- CALM (Ameloot, Neven & Van den Bussche 2013; Hellerstein & Alvaro 2020): VERIFIED (§9.3).
- Fagin 1974; Immerman 1986; Vardi 1982: UNVERIFIED (high) (§1.4).
- Cai, Fürer & Immerman 1992: UNVERIFIED (high). Cited in C-D1, not in the prior-art file.
- Blass, Gurevich & Kozen 1985 (0-1 law for fixpoint logic): UNVERIFIED (high). New here.
- Gurevich & Shelah 1986 (LFP = IFP on finite structures): UNVERIFIED (high). New here.
- Kolaitis 1991 (stratified Datalog ⊊ fixpoint logic): UNVERIFIED (medium). New here.
- Datta, Kulkarni, Mukherjee, Schwentick & Zeume 2015 (Reachability in DynFO): UNVERIFIED (high existence; details unverified). Cited in C-D2.
- Trakhtenbrot (finite satisfiability undecidable): UNVERIFIED (high). Cited in C-D2.
- Graph-universality of FO interpretations (Hodges, *Model Theory*): UNVERIFIED (high). New here.
- One-way functions as an assumption stronger than P ≠ NP: UNVERIFIED (high), standard folklore. New here.
- F-001 (`blob_accommodates`): machine-checked in this repository.
