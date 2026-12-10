# Prior art: mathematical and theoretical foundations

Status: prior-art survey, version 1 (2026-12-10).
Scope: mathematical and theoretical work bearing on the Quintessence question. Can a minimal foundational structure, or a few complementary ones, *accommodate* existing and future data structures? Here "accommodate" means preserving information, identity, operations, observations, invariants and state transitions. Serialization alone does not count.

## Verification conventions

- **VERIFIED**: bibliographic details were checked in this session against a primary or authoritative index: publisher page, DOI/Crossref, DBLP, arXiv, the author's or institution's page, or the JACM bibliography. It means the citation exists with these details. It does not always mean the full text was re-read. Where a claim about content rests on abstracts or secondary summaries, the entry says so.
- **UNVERIFIED (confidence: high/medium/low)**: not checked against a primary source in this session. These come from background knowledge and must be checked before anyone cites them externally.
- **Classification of what each item establishes**:
  - *Theorem*: a proved mathematical result.
  - *Framework*: a definitional or organising apparatus. It enables theorems but is not itself a result.
  - *Engineering result*: a system, algorithm or method with empirical or constructive validation.
- "Relevance" paragraphs are our interpretation. They are not claims made by the cited authors.

---

## 1. Relational model, query languages and expressiveness limits

### 1.1 Codd 1970: the relational model
- **Citation**: E. F. Codd. "A Relational Model of Data for Large Shared Data Banks." *Communications of the ACM* 13(6):377–387, June 1970. VERIFIED (CACM listing; multiple hosted copies).
- **Establishes** (framework): data as n-ary relations over domains, normal forms, and a "universal data sublanguage". The paper's central aim is *data independence*: applications are insulated from physical representation.
- **Relevance**: the canonical precedent for one foundational structure (the finitary relation) proposed as universal for data. Codd's data-independence goal is close to Quintessence's "accommodation ≠ serialization". The relational model claims to capture logical content independent of representation. It does not natively give object identity (values identify tuples), ordering, nesting, or operation semantics beyond queries. Its history therefore shows that a single structure can be universal for *stored facts* without being universal for *behaviour*.

### 1.2 Chandra & Harel 1980: computable queries and genericity
- **Citation**: A. K. Chandra, D. Harel. "Computable Queries for Relational Data Bases." *Journal of Computer and System Sciences* 21(2):156–178, 1980. Preliminary version STOC 1979, 309–318. VERIFIED (DBLP).
- **Establishes** (theorem + framework): it characterises the computable queries as partial recursive functions that commute with isomorphisms of the domain. That condition is now called *genericity*. It also gives a language complete for that class.
- **Relevance**: genericity is a formal statement that **a query may observe structure but not the arbitrary choice of atom names**. This is a precise, reusable template for "preserving observations while forgetting representation". It is directly usable as one clause of a definition of accommodation: an accommodated structure's observations must be generic with respect to encoding choices.

### 1.3 Aho & Ullman 1979: transitive closure is not relationally expressible
- **Citation**: A. V. Aho, J. D. Ullman. "Universality of Data Retrieval Languages." *POPL 1979*, pp. 110–120 (page ranges vary across indexes). DOI 10.1145/567752.567763. VERIFIED (bibliographic). The content claim is from secondary sources (lecture notes and surveys).
- **Establishes** (theorem): no relational algebra (equivalently first-order) expression computes the transitive closure of an arbitrary binary relation. The authors propose adding a least-fixpoint operator.
- **Relevance**: the founding *non-definability* result. If the foundational substrate's *operation language* is first-order, it cannot express reachability, so graphs and trees would be accommodated as *data* but not their characteristic *operations*. Any accommodation claim must therefore fix the operation language, not only the carrier structure.

### 1.4 Descriptive complexity (Fagin; Immerman; Vardi)
- **Citations**:
  - R. Fagin. "Generalized first-order spectra and polynomial-time recognizable sets." In *Complexity of Computation*, SIAM-AMS Proceedings 7, 1974, pp. 43–73. UNVERIFIED (confidence: high for existence, medium for page range). Existence and the theorem statement were confirmed via secondary sources (Immerman's pages, encyclopaedic entries).
  - N. Immerman. "Relational queries computable in polynomial time." *Information and Control* 68:86–104, 1986 (STOC 1982 version). UNVERIFIED (confidence: high).
  - M. Y. Vardi. "The complexity of relational query languages." *STOC 1982*, pp. 137–146. UNVERIFIED (confidence: high).
- **Establishes** (theorems): ∃SO = NP (Fagin). FO+LFP = PTIME *on ordered structures* (Immerman–Vardi). The ordering caveat matters: no logic is known to capture PTIME on unordered structures, which is an open problem.
- **Relevance**: these results tie *the logic of operations* to *computational cost*. They warn that "the substrate can express operation X" must be paired with "at what complexity". They also show that a built-in *order* (or, equivalently, canonical identity for atoms) changes expressive power. Whether the substrate provides ordered or canonical identifiers is therefore a substantive decision about expressiveness, not just about representation.

### 1.5 Abiteboul, Hull & Vianu, *Foundations of Databases*
- **Citation**: S. Abiteboul, R. Hull, V. Vianu. *Foundations of Databases*. Addison-Wesley, 1995. ISBN 0-201-53771-0. VERIFIED (DBLP, library catalogues). The book is also distributed free by the authors as the "Alice book"; that distribution was not verified this session.
- **Establishes** (survey/framework): the standard reference for relational calculus and algebra equivalence, Datalog and fixpoint languages, complex-object models, object identity (IQL), and dependency theory.
- **Relevance**: the single best reference text for the "query language over a foundational structure" part of the programme.

### 1.6 Hull 1986: relative information capacity
- **Citation**: R. Hull. "Relative Information Capacity of Simple Relational Database Schemata." *SIAM Journal on Computing* 15(3):856–886, 1986. DOI 10.1137/0215061. PODS 1984 extended abstract pp. 97–109. VERIFIED (Scilit, DBLP).
- **Establishes** (framework + theorems): four progressively less restrictive notions of one schema *dominating* another (calculous, generic, internal, absolute), based on the existence of injective instance mappings of varying definability. For simple schemata, Hull shows that natural capacity-equivalence notions collapse to near-identity of the schemas (the summary of this result comes from secondary sources).
- **Relevance (high)**: this is the closest existing formalisation of "can schema B accommodate schema A without information loss". Its graded hierarchy is the key lesson:
  - **absolute dominance** (any injection exists) is nearly trivial. It is essentially cardinality, the "everything encodes as bits" level.
  - **calculous / generic dominance** (the injection and its inverse must be query-definable or generic) is meaningful.
  
  Quintessence's accommodation should be defined at the calculous/generic end of this spectrum, or stronger, never at the absolute end.

### 1.7 Miller, Ioannidis & Ramakrishnan 1993: information capacity in integration and translation
- **Citation**: R. J. Miller, Y. E. Ioannidis, R. Ramakrishnan. "The Use of Information Capacity in Schema Integration and Translation." *VLDB 1993*, pp. 120–133. VERIFIED (VLDB/DBLP).
- **Establishes** (framework + analysis): information-capacity equivalence is often *stronger than needed*. The correct criterion depends on the task (integration or translation, and whether queries or updates must be supported).
- **Relevance**: supports a *task-indexed* notion of accommodation. "Accommodates for querying" and "accommodates for updating" are different, and the second is stricter. This argues for a graded or parameterised definition rather than a single yes/no notion.

---

## 2. Complex objects, nested relations and collection monads

### 2.1 Buneman, Naqvi, Tannen & Wong 1995
- **Citation**: P. Buneman, S. Naqvi, V. Tannen, L. Wong. "Principles of Programming with Complex Objects and Collection Types." *Theoretical Computer Science* 149(1):3–48, 1995. DOI 10.1016/0304-3975(95)00024-Q. VERIFIED (Crossref, DBLP, Wong's project page).
- **Establishes** (framework + theorems): query languages for sets, bags and lists, organised around structural recursion and the monad structure of collection types. This leads to the nested relational calculus (NRC). Structural recursion over the free collection structure is shown to be uniform across collection kinds.
- **Relevance**: this is the strongest prior evidence that *a few complementary structures* (products, sums, and a family of collection monads: set, bag, list) give a principled, compositional basis for complex data. It is a concrete candidate for Quintessence's "few complementary structures" hypothesis.

### 2.2 Paredaens & Van Gucht 1992: the flat–flat theorem
- **Citation**: J. Paredaens, D. Van Gucht. "Converting Nested Algebra Expressions into Flat Algebra Expressions." *ACM TODS* 17(1):65–93, 1992. DOI 10.1145/128765.128768. VERIFIED.
- **Establishes** (theorem): every nested-algebra query from flat input to flat output is expressible in flat relational algebra. A consequence is that nesting does not add transitive closure.
- **Relevance**: **adding structure to the carrier (nesting) need not add expressive power to the operations.** Accommodation of nested data by flat relations is therefore *conservative*. This is a positive result for a flat foundation, but only for flat-to-flat observations.

### 2.3 Wong 1996: conservative extension
- **Citation**: L. Wong. "Normal Forms and Conservative Extension Properties for Query Languages over Collection Types." *JCSS* 52(3):495–505, 1996. PODS 1993 version pp. 26–36. VERIFIED via the author's project page. Independent indexes disagree slightly on the venue/year listing, so treat volume and pages as medium-confidence until checked on the publisher page.
- **Establishes** (theorem): NRC is conservative over its flat fragment at all input/output heights, generalising the flat–flat theorem. Related: Libkin & Wong, "Conservativity of nested relational calculi with internal generic functions," *IPL* 49(6):273–280, 1994 (from the same author page; not independently checked).
- **Relevance**: confirms that conservativity results are the right *proof shape* for "structure A adds nothing observable to structure B".

### 2.4 Wadler 1992: comprehending monads
- **Citation**: P. Wadler. "Comprehending Monads." *Mathematical Structures in Computer Science* 2(4):461–493, 1992. DOI 10.1017/S0960129500001560. VERIFIED.
- **Establishes** (framework): comprehension syntax generalises to any monad.
- **Relevance**: comprehensions give a single *operation* notation across collection kinds. This is a candidate basis for a uniform query and operation layer over the foundation.

### 2.5 Kleisli query system
- **Citation**: L. Wong. "Kleisli, a functional query system." *Journal of Functional Programming* 10(1):19–56, 2000. UNVERIFIED for volume and pages (confidence: medium). The title and JFP venue were seen in a Cambridge Core URL during search.
- **Establishes** (engineering result): an NRC-based system used for bioinformatics data integration across heterogeneous sources.
- **Relevance**: evidence that collection-monad foundations scale to real heterogeneous integration.

### 2.6 Abiteboul & Kanellakis 1989/1998: object identity as a primitive
- **Citation**: S. Abiteboul, P. C. Kanellakis. "Object Identity as a Query Language Primitive." *SIGMOD 1989*, pp. 159–173. Journal version in *J. ACM* 45(5):798–842, 1998. SIGMOD version VERIFIED (DBLP). JACM volume and pages VERIFIED only via a secondary index (confidence: high).
- **Establishes** (framework + theorems): the IQL language uses object identities to represent *shared and cyclic structure*. With oid invention it expresses all computable database queries, subject to the genericity subtleties of invented oids.
- **Relevance (high)**: value-based foundations (pure relations or pure trees) cannot natively represent sharing or cycles without some identity mechanism. **Identity appears to be an irreducible complementary primitive** alongside values. Invented identifiers also introduce a known theoretical wrinkle: results are equal only up to renaming of the invented oids ("determinacy up to oid isomorphism"). Quintessence's "identity preservation" must say whether identity is *extensional* (value), *intensional* (oid), or *observational* (bisimulation; see §5).

---

## 3. Categorical databases

### 3.1 Spivak 2012: functorial data migration
- **Citation**: D. I. Spivak. "Functorial Data Migration." *Information and Computation* 217:31–51, 2012. arXiv:1009.1166. arXiv VERIFIED. The journal venue was not confirmed in-session (confidence: high), so check it against DBLP.
- **Establishes** (framework + theorems): a schema is a (finitely presented) category C, and an instance is a functor C → Set. A schema morphism F : C → D induces three adjoint functors Σ_F ⊣ Δ_F ⊣ Π_F between instance categories.
- **Relevance (high)**: this gives a *mathematically canonical* notion of moving data between structures, with universal properties. If Quintessence's foundation is "categories of instances", accommodation can be stated as the existence of a schema mapping whose induced migration is (part of) an equivalence or a full and faithful embedding of instance categories. That is far stronger and more meaningful than an injection of serialisations.

### 3.2 Spivak & Wisnesky 2015: relational foundations
- **Citation**: D. I. Spivak, R. Wisnesky. "Relational Foundations for Functorial Data-Migration." *DBPL 2015*. arXiv:1212.5303. VERIFIED (arXiv, SPLASH/DBPL programme).
- **Establishes** (theorem): the FQL query language can be implemented in SPCU relational algebra extended with key generation, and conversely.
- **Relevance**: *key generation* (identity invention) is again what is needed beyond the plain relational algebra. This independently corroborates §2.6.

### 3.3 Schultz, Spivak, Vasilakopoulou & Wisnesky 2017: algebraic databases
- **Citation**: P. Schultz, D. I. Spivak, C. Vasilakopoulou, R. Wisnesky. "Algebraic Databases." *Theory and Applications of Categories* 32(16):547–619, 2017. arXiv:1602.03501. VERIFIED (TAC page).
- **Establishes** (framework): schemas combine an entity category with an *algebraic theory* of attribute types and operations (via algebraic profunctors). The three data-migration functors carry over.
- **Relevance**: this is the closest existing mathematical object to "a foundation that carries **data + typed operations + equational invariants** together". It is a strong candidate formal substrate, or at least a strong comparator. The companion paper is "Algebraic Data Integration," *JFP* 2017. Its existence was seen in search, but volume and pages were not checked. The CQL tool is the engineering realisation; its current status was not verified.

### 3.4 Johnson & Rosebrugh: sketches and lenses
- **Citations**:
  - M. Johnson, R. Rosebrugh, R. J. Wood. "Entity-Relationship-Attribute Designs and Sketches." *Theory and Applications of Categories* 10(3):94–112, 2002. VERIFIED (TAC).
  - M. Johnson, R. Rosebrugh. "Sketch Data Models, Relational Schema and Data Specifications." *ENTCS* 61:51–63, 2002. VERIFIED (bibliographic).
  - M. Johnson, R. Rosebrugh, R. J. Wood. "Lenses, Fibrations and Universal Translations." *Mathematical Structures in Computer Science* 22:25–42, 2012. DOI 10.1017/S0960129511000442. VERIFIED.
- **Establishes**:
  - Sketches: finite-limit/finite-sum ("EA") sketches as data-model specifications (framework).
  - Lenses paper: constant-complement view updates form lenses in a categorical model. "c-lenses" correspond to Grothendieck opfibrations and give *universal* solutions to view updates (theorem).
- **Relevance**: sketches let a schema state *invariants* (limits = constraints, sums = disjoint alternatives) natively. The lens/opfibration result gives a precise categorical criterion for when *updates* (state transitions) through a view are well-defined. That bears directly on the "state transitions" clause of accommodation.

---

## 4. View update, bidirectional transformations and lenses

### 4.1 Bancilhon & Spyratos 1981: constant complement
- **Citation**: F. Bancilhon, N. Spyratos. "Update Semantics of Relational Views." *ACM TODS* 6(4):557–575, 1981. DOI 10.1145/319628.319634. VERIFIED (bibliographic). The content summary comes from abstracts and secondary sources.
- **Establishes** (framework + theorems): a view update is translated unambiguously by holding a chosen *complementary view* constant. The translation depends on which complement is chosen.
- **Relevance (high)**: this is the canonical **ambiguity** result. A view (a lossy observation) does not determine how updates propagate back. Some extra structure (the complement) must be fixed. For Quintessence, if a source structure is accommodated as a *view* of the foundation, its *update operations* are generally under-determined unless the accommodation also specifies a complement or policy. Information preservation for reads does not imply well-defined writes.

### 4.2 Gottlob, Paolini & Zicari 1988: consistent views
- **Citation**: G. Gottlob, P. Paolini, R. Zicari. "Properties and Update Semantics of Consistent Views." *ACM TODS* 13(4):486–524, 1988. DOI 10.1145/49346.50068. VERIFIED.
- **Establishes** (theorem): constant-complement views are a proper subclass of "consistent views". Some consistent views do not translate under constant complement.
- **Relevance**: there is no single canonical update-translation principle, only a lattice of increasingly permissive ones.

### 4.3 Foster, Greenwald, Moore, Pierce & Schmitt 2007: lenses
- **Citation**: J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce, A. Schmitt. "Combinators for Bidirectional Tree Transformations: A Linguistic Approach to the View-Update Problem." *ACM TOPLAS* 29(3), article 17, 2007. DOI 10.1145/1232420.1232424. POPL 2005 version. VERIFIED.
- **Establishes** (framework + theorems): lenses (get/put) with well-behavedness laws (GetPut, PutGet; "very well-behaved" adds PutPut), and a combinator language whose combinators preserve these laws by construction. The paper relates very well-behaved lenses to constant complement.
- **Relevance (high)**: the lens laws are a ready-made, *checkable* specification of "round-trip preservation" in both directions. They are a strong candidate for the formal core of Quintessence's accommodation contract for state transitions:
  - GetPut ≈ "a no-op update preserves the source".
  - PutGet ≈ "an update made through the accommodated structure is observed exactly".

### 4.4 Bohannon, Pierce & Vaughan 2006: relational lenses
- **Citation**: A. Bohannon, B. C. Pierce, J. A. Vaughan. "Relational Lenses: A Language for Updatable Views." *PODS 2006*. DOI 10.1145/1142351.1142399. VERIFIED.
- **Establishes** (framework + theorems): select/project/join lenses with functional-dependency-aware typing that guarantees well-behavedness.
- **Relevance**: well-behaved updatability depends on *invariants* (functional dependencies). Invariants are therefore not decoration. They determine which transitions are accommodable.

---

## 5. Algebraic specification, institutions, behavioural equivalence and coalgebra

### 5.1 Guttag 1977: algebraic specification of ADTs
- **Citation**: J. V. Guttag. "Abstract Data Types and the Development of Data Structures." *Communications of the ACM* 20(6):396–404, 1977. DOI 10.1145/359605.359618. VERIFIED (DOI/CACM). The page range was not confirmed in-session (confidence: medium).
- **Establishes** (framework): data types specified by operations and equational axioms, independent of representation. The paper also discusses the difficulty of achieving consistency and sufficient completeness.
- **Relevance**: the "operations + axioms, not representation" view is exactly the dual of serialisation. Sufficient completeness (every observable term reduces to a primitive value) is a natural precedent for "observations are fully determined".

### 5.2 Goguen, Thatcher, Wagner & Wright 1977: initial algebra semantics
- **Citation**: J. A. Goguen, J. W. Thatcher, E. G. Wagner, J. B. Wright. "Initial Algebra Semantics and Continuous Algebras." *J. ACM* 24(1):68–95, 1977. DOI 10.1145/321992.321997. VERIFIED.
- **Establishes** (framework + theorems): the meaning of a syntax or specification is the initial algebra, unique up to isomorphism. Continuous algebras handle recursion.
- **Relevance**: initiality is the canonical sense in which a *constructed* (inductive) data type is determined "up to isomorphism, independent of representation". This yields the **constructor/initial** view of identity: two values are equal iff they are built the same way.

### 5.3 Goguen & Burstall 1992: institutions
- **Citation**: J. A. Goguen, R. M. Burstall. "Institutions: Abstract Model Theory for Specification and Programming." *J. ACM* 39(1):95–146, 1992. DOI 10.1145/147508.147524. VERIFIED.
- **Establishes** (framework + theorems): an abstract notion of "logical system": signatures, sentences, models, and a satisfaction relation invariant under change of notation. It gives results on structuring theories and on when institution morphisms preserve them.
- **Relevance**: if different data structures are specified in *different logics* (equational, Horn, first-order, temporal), institutions and their morphisms (comorphisms) are the established way to state "structure in logic L₁ is faithfully represented in L₂". That is a meta-level template for accommodation across heterogeneous specifications.

### 5.4 Hidden algebra: behavioural equivalence
- **Citation**: J. Goguen, G. Malcolm. "A Hidden Agenda." *Theoretical Computer Science* 245(1):55–101, 2000. DOI 10.1016/S0304-3975(99)00275-3. VERIFIED (bibliographic only).
- **Establishes** (framework): hidden sorts represent internal state. Equality is *behavioural*: two states are equal iff no visible experiment distinguishes them. The paper develops coinductive proof methods (the companion paper "Hidden Coinduction" appeared in *MSCS* 9:287–319, 1999).
- **Relevance (high)**: this is the precise formal version of "preserve observations, not representation". Two implementations accommodate each other behaviourally if they satisfy the same visible equations, even when internal states differ.

### 5.5 Rutten 2000: universal coalgebra
- **Citation**: J. J. M. M. Rutten. "Universal Coalgebra: A Theory of Systems." *Theoretical Computer Science* 249(1):3–80, 2000. DOI 10.1016/S0304-3975(00)00056-6. VERIFIED.
- **Establishes** (framework + theorems): systems as coalgebras X → F(X). Bisimulation is the dual of congruence, and the final coalgebra is the universe of all behaviours. For suitable functors, two states are bisimilar iff they map to the same element of the final coalgebra.
- **Relevance (high)**: this gives the **observational/final** view of identity, dual to the initial view of §5.2. Quintessence must decide whether identity is:
  - (a) constructive/initial (how a thing was built),
  - (b) observational/final (what can be observed of it), or
  - (c) nominal (an oid; §2.6).
  
  Many real structures need all three: values (initial), mutable objects (nominal), and streams or processes (final). This is perhaps the strongest theoretical argument for *a few complementary* foundations rather than one.

---

## 6. Data refinement and simulation

### 6.1 Hoare 1972: abstraction functions
- **Citation**: C. A. R. Hoare. "Proof of Correctness of Data Representations." *Acta Informatica* 1(4):271–281, 1972. DOI 10.1007/BF00289507. VERIFIED.
- **Establishes** (framework/method): a concrete representation is correct w.r.t. an abstract type if an *abstraction function* from concrete to abstract states commutes with each operation and maps initialisation correctly, under a representation invariant.
- **Relevance (high)**: this is the original and still central formal template for accommodation. The foundation is the "concrete" representation, and each source structure is the "abstract" type. Accommodation = abstraction function + representation invariant + per-operation commutation. Note the direction: concrete → abstract, many-to-one is allowed. Several foundation states may represent one source state, which is acceptable when the many-to-one collapse is unobservable.

### 6.2 He, Hoare & Sanders 1986: data refinement refined
- **Citation**: J. He, C. A. R. Hoare, J. W. Sanders. "Data Refinement Refined." *ESOP '86*, LNCS 213, pp. 187–196. DOI 10.1007/3-540-16442-1_14. VERIFIED.
- **Establishes** (theorem): two simulation proof methods (downward/forward and upward/backward), each sound and *jointly complete* for data refinement (summary from abstract).
- **Relevance**: abstraction *functions* alone are incomplete. Relations, and both simulation directions, are needed in general. An accommodation definition based only on a function from foundation to source will reject some legitimate encodings.

### 6.3 Lynch & Vaandrager 1995: forward and backward simulations
- **Citation**: N. Lynch, F. Vaandrager. "Forward and Backward Simulations, Part I: Untimed Systems." *Information and Computation* 121(2):214–233, 1995. VERIFIED.
- **Establishes** (theorems): a systematic taxonomy of refinements, forward and backward simulations, hybrid forms, and history/prophecy relations for automata, with soundness and completeness results.
- **Relevance**: the standard toolkit for proving that one *state-transition system* implements another. It applies directly to the "state transitions" clause.

### 6.4 Abadi & Lamport 1991: existence of refinement mappings
- **Citation**: M. Abadi, L. Lamport. "The Existence of Refinement Mappings." *Theoretical Computer Science* 82(2):253–284, 1991. DOI 10.1016/0304-3975(91)90224-P. LICS 1988 version. VERIFIED.
- **Establishes** (theorem): if S₁ implements S₂, then under stated conditions (S₁ machine-closed, S₂ with finite invisible nondeterminism and internally continuous), adding history and prophecy variables to S₁ guarantees a refinement mapping exists.
- **Relevance**: shows exactly when *state-function-based* accommodation is complete. Without auxiliary history or prophecy state, refinement mappings can fail to exist even when implementation holds. A foundation may therefore need to *retain history* (cf. immutable logs, §8.3) to make accommodation provable.

### 6.5 Z / B / VDM, TLA+
These are methods, not single results. Each embodies abstraction-function or simulation-based refinement as engineering practice. No specific citations were verified this session. Spivey's *The Z Notation*, Abrial's *The B-Book*, Jones's *Systematic Software Development using VDM* and Lamport's *Specifying Systems* are UNVERIFIED (confidence: high for existence).

---

## 7. Persistence and purely functional data structures

### 7.1 Driscoll, Sarnak, Sleator & Tarjan 1989
- **Citation**: J. R. Driscoll, N. Sarnak, D. D. Sleator, R. E. Tarjan. "Making Data Structures Persistent." *JCSS* 38(1):86–124, 1989. STOC 1986 version. VERIFIED (DBLP).
- **Establishes** (theorems/algorithms): general transformations (fat node, node copying, path copying) that make pointer-based structures partially or fully persistent. For bounded in-degree, partial persistence costs O(1) amortised extra time and space per operation.
- **Relevance**: "preserve all prior states" is achievable generically for linked structures at low overhead. Version history can therefore be a *property of the foundation* rather than per-structure engineering, within the bounded-in-degree pointer-machine assumptions.

### 7.2 Okasaki 1998
- **Citation**: C. Okasaki. *Purely Functional Data Structures*. Cambridge University Press, 1998. ISBN 978-0-521-63124-2. VERIFIED.
- **Establishes** (engineering + analysis): persistent structures with amortised and worst-case bounds under laziness (the banker's and physicist's methods).
- **Relevance**: shows how far immutable foundations can match mutable efficiency.

### 7.3 Pippenger 1997; Bird, Jones & de Moor 1997: the cost of purity
- **Citations**:
  - N. Pippenger. "Pure versus Impure Lisp." *ACM TOPLAS* 19(2):223–238, 1997. POPL 1996 version. VERIFIED.
  - R. Bird, G. Jones, O. de Moor. "More Haste, Less Speed: Lazy versus Eager Evaluation." *JFP* 7(5):541–547, 1997. VERIFIED.
- **Establishes** (theorems):
  - Pippenger: an eager pure (mutation-free) Lisp can simulate impure Lisp with O(log n) overhead, and *for some online problems Ω(n log n) total is necessary* where impure achieves O(n).
  - Bird et al.: laziness removes the gap for Pippenger's problem.
- **Relevance (high)**: a **proven complexity separation** between an immutable foundation and a mutable one, under the stated model. If the Quintessence foundation is immutable and eager, some structures cannot be accommodated with their native asymptotic complexity. "Preserving operations" must therefore specify whether complexity is preserved, and up to what overhead.

---

## 8. Encodings, representation independence and triviality of mere sufficiency

### 8.1 Why "everything encodes as bits" is trivial
This is informal but standard.
- Every finite or countable structure has an injective encoding into bit strings (Gödel numbering).
- Every computable operation on it is then a computable function on codes (Church–Turing).
- Sufficiency in the sense of *some injective encoding plus some computable operations* therefore holds for **any** Turing-complete substrate.

This is Hull's *absolute dominance* (§1.6). It carries no information about the substrate's merit. The non-trivial content of a universality claim must lie in *what the encoding is required to preserve*:
- definability or genericity of the encoding (Chandra–Harel, Hull),
- commutation with operations (Hoare),
- observational equivalence (hidden algebra, coalgebra),
- complexity bounds (Pippenger, cell-probe),
- update well-definedness (lenses).

### 8.2 Reynolds 1983; Mitchell 1986: parametricity and representation independence
- **Citations**:
  - J. C. Reynolds. "Types, Abstraction and Parametric Polymorphism." *Information Processing 83* (IFIP Congress), pp. 513–523, 1983. VERIFIED (bibliographic, via course bibliographies; publisher page not reached).
  - J. C. Mitchell. "Representation Independence and Data Abstraction." *POPL 1986*. DOI 10.1145/512644.512669. VERIFIED (DOI/abstract).
- **Establishes** (theorems): the abstraction theorem. Programs typed polymorphically behave uniformly across *related* instantiations. Hence two implementations of an abstract type related by a simulation relation are indistinguishable by any client.
- **Relevance (high)**: this is the logical-relations form of accommodation. If the foundation exposes source structures only through an abstract interface, any representation related to the source by a logical relation is observationally equivalent *for all clients*. This is the strongest "observation preservation" notion available, and it is checkable via relational reasoning.

### 8.3 Information theory and Kolmogorov complexity (caution)
- **Citations**:
  - C. E. Shannon. "A Mathematical Theory of Communication." *Bell System Technical Journal* 27, 1948. UNVERIFIED (confidence: high).
  - M. Li, P. Vitányi. *An Introduction to Kolmogorov Complexity and Its Applications*, 4th ed. Springer, 2019. ISBN 978-3-030-11297-4. VERIFIED (Springer).
- **Establishes** (theorems):
  - Lossless transformations are exactly injective ones on the support. Information cannot be increased by deterministic processing (data-processing inequality).
  - Kolmogorov complexity is invariant up to an additive constant across universal machines and is incomputable.
- **Relevance**:
  - *Information preservation* in the narrow sense is simply injectivity and cheap to state.
  - Any "minimality" claim phrased as *shortest description* of the foundation is machine-relative up to a constant and **not computable**. Minimality should instead be defined structurally: no primitive is definable from the others, i.e. *independence* of primitives, in the style of axiom independence.

---

## 9. Lattices, CRDTs and monotone computation

### 9.1 Shapiro, Preguiça, Baquero & Zawirski 2011: CRDTs
- **Citation**: M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski. "Conflict-Free Replicated Data Types." *SSS 2011*, LNCS 6976, pp. 386–400. DOI 10.1007/978-3-642-24550-3_29. VERIFIED (Springer).
- **Establishes** (theorems + framework): state-based replicas whose states form a join-semilattice, with monotone updates and merge = join, converge (strong eventual consistency). There is an equivalent op-based formulation with commutative operations.
- **Relevance**: a mathematically clean foundation for *mergeable* state. It is not universal, however: only structures whose intended semantics admit a semilattice embedding are accommodable without semantic change. Counters, sets and registers need deliberate semantic choices (e.g. add-wins vs remove-wins). Accommodating a structure *as* a CRDT can alter its observations.

### 9.2 Conway, Marczak, Alvaro, Hellerstein & Maier 2012: Bloom^L
- **Citation**: N. Conway, W. R. Marczak, P. Alvaro, J. M. Hellerstein, D. Maier. "Logic and Lattices for Distributed Programming." *ACM SoCC 2012*. Also UCB/EECS-2012-167. VERIFIED (Berkeley technical report and project page).
- **Establishes** (engineering + framework): Datalog-style logic generalised from sets to arbitrary lattices, with monotonicity analysis (CALM) extended to them.
- **Relevance**: shows that *sets* and *lattices* can share one logic-programming foundation. This is a concrete "few complementary structures" example.

### 9.3 CALM theorem
- **Citations**:
  - T. J. Ameloot, F. Neven, J. Van den Bussche. "Relational Transducers for Declarative Networking." *J. ACM* 60(2):15:1–15:38, 2013. DOI 10.1145/2450142.2450151. VERIFIED (DBLP).
  - J. M. Hellerstein, P. Alvaro. "Keeping CALM: When Distributed Consistency Is Easy." *CACM* 63(9):72–81, 2020. VERIFIED.
- **Establishes** (theorem, in a specific relational-transducer model): coordination-free computability coincides with monotone queries (under stated model assumptions).
- **Relevance**: a sharp *boundary*. Non-monotone operations (negation, deletion, "absence" observations) on a distributed foundation require coordination. An accommodation that claims to preserve such operations in a distributed setting must pay for coordination.

---

## 10. Transactions and recovery

### 10.1 Papadimitriou 1979: serializability
- **Citation**: C. H. Papadimitriou. "The Serializability of Concurrent Database Updates." *J. ACM* 26(4):631–653, 1979. DOI 10.1145/322154.322158. VERIFIED.
- **Establishes** (theorem): testing whether a history is (view-)serializable is NP-complete. Polynomial subclasses (e.g. conflict serializability) are used in practice.
- **Relevance**: even the *correctness criterion* for concurrent state transitions has intrinsic complexity. A foundation that promises to preserve transactional semantics must choose a tractable subclass.

### 10.2 Bernstein, Hadzilacos & Goodman 1987
- **Citation**: P. A. Bernstein, V. Hadzilacos, N. Goodman. *Concurrency Control and Recovery in Database Systems*. Addison-Wesley, 1987. Free PDF on the Microsoft Research author page. VERIFIED.
- **Establishes** (framework + theorems): the serializability theorem (conflict-graph acyclicity), and recoverability, cascadelessness and strictness hierarchies.
- **Relevance**: a standard vocabulary for the "state transitions" clause under concurrency.

### 10.3 ARIES 1992
- **Citation**: C. Mohan, D. Haderle, B. Lindsay, H. Pirahesh, P. Schwarz. "ARIES: A Transaction Recovery Method Supporting Fine-Granularity Locking and Partial Rollbacks Using Write-Ahead Logging." *ACM TODS* 17(1):94–162, 1992. VERIFIED (bibliographic via IBM Research and hosted copies).
- **Establishes** (engineering result): WAL with page LSNs, repeating history on redo, logical undo, and compensation log records.
- **Relevance**: the "log as source of truth, state as derived" pattern, from which state is reconstructed by replay. Compare Abadi–Lamport's history variables (§6.4) and immutable fact logs (§11).

---

## 11. Triples, RDF, fact logs and relation tuples

### 11.1 RDF 1.1
- **Citation**: W3C. "RDF 1.1 Concepts and Abstract Syntax." W3C Recommendation, 25 February 2014. https://www.w3.org/TR/rdf11-concepts/. VERIFIED (W3C TR). The final-text wording of graph isomorphism was not re-read; it matches earlier drafts.
- **Establishes** (framework/standard): a graph is a set of (subject, predicate, object) triples over IRIs, literals and blank nodes. Graph equality is isomorphism up to blank-node bijection. Companion: W3C "RDF Dataset Canonicalization" Recommendation (2024), which notes that canonicalisation is a graph-isomorphism problem (VERIFIED existence).
- **Relevance**: triples are a strong *minimal-carrier* candidate (binary relations plus identity). The blank-node story shows the cost: once identity is anonymous, *equality becomes graph isomorphism*, whose general complexity is not known to be polynomial. A foundation with anonymous identity inherits that cost for equality and observation.

### 11.2 Entity–attribute–value, Datomic-style immutable fact logs
- **Status**: engineering practice. Datomic's datom model (entity, attribute, value, transaction, added?) is documented by its vendor. No peer-reviewed primary source was verified this session. UNVERIFIED (confidence: high that the model is as described; no academic citation offered).
- **Relevance**: a fact log combines triples (§11.1), identity (entity ids), time/versioning (§7.1) and replay-based state (§10.3). It is one of the most plausible engineering embodiments of a "few complementary structures" foundation. It still faces every limit in the next section.

### 11.3 Zanzibar
- **Citation**: R. Pang et al. "Zanzibar: Google's Consistent, Global Authorization System." *USENIX ATC 2019*, pp. 33–46. VERIFIED (USENIX).
- **Establishes** (engineering result): ACLs as relation tuples ⟨object#relation@user⟩ with userset rewrite rules evaluated at scale, with external consistency.
- **Relevance**: evidence that a tuple foundation plus a *small rule language* (union, intersection, exclusion, tuple-to-userset) accommodates a wide policy space. As in §1.3, the rule language (here, graph traversal through usersets) carries the expressive power that plain tuples lack.

---

## 12. Lower bounds and simulation overhead

### 12.1 Cell-probe lower bounds
- **Citations**:
  - M. L. Fredman, M. E. Saks. "The Cell Probe Complexity of Dynamic Data Structures." *STOC 1989*, pp. 345–354. DOI 10.1145/73007.73040. VERIFIED (DBLP).
  - M. Pătraşcu, E. D. Demaine. "Logarithmic Lower Bounds in the Cell-Probe Model." *SIAM J. Computing* 35(4):932–963, 2006. arXiv:cs/0502041. VERIFIED (arXiv; author page).
- **Establishes** (theorems): unconditional lower bounds on dynamic data-structure problems in the cell-probe model, which charges only memory accesses:
  - Fredman–Saks: Ω(log n / log log n) for problems such as union-find and dynamic partial sums.
  - Pătraşcu–Demaine: Ω(log n) for partial sums and dynamic connectivity.
- **Relevance (high)**: these bounds hold for *every* representation in the model. Consequences for Quintessence:
  - (a) No foundation can beat them.
  - (b) A foundation whose primitive operations are coarser than cell probes can only *add* cost.
  - (c) "Preserving operations" with complexity is therefore bounded below by problem-intrinsic limits, and any overhead the foundation adds is additional.
  
  They also suggest a measurable criterion: accommodation is *efficient* if overhead is O(1), or polylog, relative to the best known structure.

### 12.2 Other simulation overheads (pointers for follow-up, UNVERIFIED)
- Pointer machine vs RAM separations (e.g. Tarjan's union-find lower bound for pointer machines, *JCSS* 1979). UNVERIFIED (confidence: medium on exact venue).
- External-memory / I/O model (Aggarwal & Vitter, *CACM* 1988). UNVERIFIED (confidence: high). These show that a foundation that hides layout from the structure designer can incur Θ(B) factor losses in I/O.

---

## Implications for defining accommodation

*This section is informal argument, not theorem.*

1. **Bare injectivity is useless as a criterion.** By §8.1 and Hull's *absolute dominance* (§1.6), any Turing-complete substrate accommodates anything up to injective encoding. Quintessence's definition must sit at least at the level of *definable/generic* encodings: Chandra–Harel genericity (§1.2) and Hull's calculous/generic dominance.

2. **Accommodation should be a structured contract with named components**, each with a pre-existing formal template:

   | Clause | Formal template |
   |---|---|
   | Information | injective (or section/retraction) encoding of states; Hull dominance |
   | Identity | explicit choice among constructive (initial algebra §5.2), nominal (oid §2.6, key generation §3.2) and observational (bisimulation §5.5) |
   | Operations | commutation with abstraction function/relation (Hoare §6.1; He–Hoare–Sanders §6.2) |
   | Observations | behavioural/observational equivalence (hidden algebra §5.4); representation independence via logical relations (§8.2) |
   | Invariants | representation invariant (Hoare); sketch constraints (§3.4); algebraic-theory equations (§3.3) |
   | State transitions | forward/backward simulation (§6.3), refinement mappings with history/prophecy (§6.4); lens laws for updates through views (§4.3) |
   | Complexity (proposed addition) | bounded overhead relative to the native structure (§7.3, §12) |

3. **Use relations, not functions.** Completeness results (He–Hoare–Sanders; Lynch–Vaandrager; Abadi–Lamport) show that function-only abstraction is incomplete. The definition should allow simulation *relations*, possibly with auxiliary history/prophecy state.

4. **Grade it rather than make it binary.** Miller–Ioannidis–Ramakrishnan (§1.7) and the view-update lattice (§4.1–4.2) suggest levels such as:
   - read-accommodation (observations preserved),
   - update-accommodation (well-behaved lens),
   - behavioural accommodation (all client contexts),
   - efficient accommodation (bounded overhead).

5. **"Minimal" should mean independence of primitives**: no primitive is definable from the others in the foundation's operation language. This mirrors axiom independence and the strict hierarchies in query languages. It should not mean shortest description, which is incomputable and machine-relative (§8.3).

6. **Categorical data migration offers a ready-made stronger notion.** Accommodation as a full and faithful functor, or an equivalence, between instance categories (Spivak §3.1; Schultz et al. §3.3) comes with Σ/Δ/Π adjoints for free. This deserves evaluation as the formal backbone.

## Known boundaries any universality claim must respect

*This section is informal argument. Each bullet cites the result it leans on; the leap from that result to Quintessence is ours.*

1. **The operation language bounds expressiveness, not the carrier.** First-order operations cannot express transitive closure (Aho–Ullman), and nesting does not help (Paredaens–Van Gucht). A universal *carrier* with a weak operation language is not universal for operations. Adding recursion or fixpoints changes the complexity class (descriptive complexity).

2. **Order and identity change expressive power.** Logics capture PTIME only on ordered structures (Immerman–Vardi). Oid invention or key generation is needed beyond plain relational algebra (Abiteboul–Kanellakis; Spivak–Wisnesky). A foundation must take an explicit stance on canonical order and identity invention, and that stance is not neutral.

3. **Updates through views are generally ambiguous.** Fixing reads does not determine writes. A complement or policy must be chosen, and the class of translatable views depends on the principle chosen (Bancilhon–Spyratos; Gottlob–Paolini–Zicari; lenses). No universal, policy-free update accommodation exists.

4. **Identity has at least three inequivalent formal notions:** initial/constructive, final/observational, and nominal. Real structures use all of them. A single-notion foundation will mis-accommodate some structures.

5. **Immutability has a proven cost in some models.** Eager pure computation needs Ω(n log n) where impure needs O(n) on some problems (Pippenger). Laziness can close particular gaps (Bird–Jones–de Moor), but not as a general theorem we can cite.

6. **Problem-intrinsic lower bounds cannot be beaten by any foundation** (cell-probe bounds). A foundation can only match or exceed them. Coarse-grained primitives that hide layout risk extra I/O-model losses.

7. **Distributed accommodation of non-monotone operations needs coordination** (CALM: Ameloot–Neven–Van den Bussche; Hellerstein–Alvaro). Lattice/CRDT foundations accommodate only structures whose semantics embed monotonically. Others need changed semantics or coordination.

8. **Correctness criteria themselves can be intractable.** View-serializability testing is NP-complete (Papadimitriou). Equality under anonymous identity is graph isomorphism (RDF canonicalisation).

9. **Existence of refinement mappings may require auxiliary state.** Without history or prophecy variables, valid implementations can lack state-function proofs (Abadi–Lamport). A foundation that discards history can make accommodation *unprovable* by state mappings even when it holds.

10. **Encoding-level universality is trivial** (Gödel numbering / Church–Turing; Hull's absolute dominance). Any non-trivial claim must specify which of the preservation properties above it guarantees, and at what cost.

## Items flagged for follow-up verification

- Spivak 2012, *Information and Computation* 217:31–51 (confirm volume and pages on the publisher page or DBLP).
- Fagin 1974, Immerman 1986, Vardi 1982 (bibliographic details).
- Wong 2000 Kleisli JFP volume and pages. Wong 1996 JCSS volume and pages (one index disagreed).
- Guttag 1977 page range.
- Schultz–Spivak–Wisnesky "Algebraic Data Integration" (*JFP* 2017) volume and pages.
- Shannon 1948, Tarjan 1979, Aggarwal–Vitter 1988, and the Z/B/VDM/TLA+ books.
- Datomic: no academic primary source; vendor documentation only.
