# Stage 3: Integrity of committed state

Status: integrity research report, version 1 (2026-12-10). Agent role: **Integrity research**.
Inputs read: `README.md`, `research/methodology.md`, `research/stages/stage-01-reduction.md` (conventions), `foundations/candidates/C-4.3.md` (FS-0 to FS-10, §5 limitations L-11, L-12, L-40, §6), `research/hypotheses/H-012`, H-018 (headers only). Sealed material was not read. Concurrent work on persistence (`research/stages/stage-02-persistence.md`, `research/prior-art/zfs.md`, `research/prior-art/comparative-fdb-zfs.md`, `formal/lean/Quintessence/Persistence/`) was **not** read and is not relied on. Where this report needs a fact about ZFS, it cites a primary or secondary source directly.

**Research question.** What does "integrity" of committed state mean for a Quintessence-style foundation? Which integrity properties are independent of each other? Which hierarchical schemes provide which ones, under which assumptions? Can integrity verification *emerge* from the foundation for every structure built on it, without the core understanding those structures, and what must the core minimally supply? How should detected corruption be contained?

**Short answer.** [IA, details below]
1. At least eight distinct properties hide under the word "integrity". None of them implies any other (§1, with an independence table and examples, one machine-run).
2. Under C-4.3, integrity of *all* structures can be obtained generically by committing to the **fact set and `Alloc`**, because every structure is facts. The core never needs to understand a structure (§3.1).
3. Integrity **cannot** be obtained *inside* L₀ by an extension. Two separate reasons: Β₀ has no hash (L-12), and, more fundamentally, any L₀-definable digest is invariant under Ident renaming, so it cannot detect a corruption that permutes identities (§3.3, Proposition P-GEN).
4. The tension between canonical serialisation and genericity dissolves once integrity is placed **below the genericity boundary**: the digest is a function of the *concrete* state, it is not readable by any formula (like `Alloc`, FS-2.6), and so L₀ stays generic. Renaming-invariant digests are possible only at the cost of canonical labelling, and are the wrong notion anyway (§3.4).
5. Corruption should be contained per **subject partition** (roughly: per head, with meta facts assigned to the head or object they are about), fail-closed for reads and for every guard whose scope meets the partition. Physical repair must be digest-exact; anything else is a semantic repair and must be a commit (§4).
6. A new mechanism, **HPC (head-partitioned commitment)**, is proposed and analysed honestly (§5). Fifteen Lean obligations are listed (§6).

---

## 0. Conventions

### 0.1 Claim tags

As in `stage-01-reduction.md` §0.1, plus [Exp] and [Hyp].

| Tag | Meaning |
|---|---|
| **[Def]** | Definition |
| **[Assum]** | Assumption, listed where used |
| **[Hyp]** | Hypothesis, to be tested |
| **[IA]** | Informal argument |
| **[Conj]** | Conjecture (precise, believed, unproven) |
| **[Known]** | Cited result. **VERIFIED** means the bibliographic record and the specific claim used here were checked in this session against the source named (the abstract, the official documentation, or the source code). **VERIFIED-biblio** means only the bibliographic record and the general topic were checked; the specific technical claim is from background knowledge. **UNVERIFIED (conf.)** means background knowledge with a confidence level, not checked |
| **[MC]** | Machine-checked in this repository (file given). This report adds **no** Lean; every [MC] cited here is from F-008 on Model-C4.2 |
| **[Exp]** | Experimental result, reproducible from the script in Appendix A |
| **[CEx]** | Counterexample |
| **[Eng]** | Engineering decision |
| **[Unres]** | Unresolved question |

### 0.2 Setting [Def]

A **store** holds a committed state `σ = (F, Alloc)` of C-4.3 (FS-2.1) in some physical representation `ρ`. A **representation map** `dec : Repr ⇀ State` reads a state back. `σ_t` is the state after the `t`-th commit. A **reader** obtains some `ρ′` (from disk, from a replica, from a remote server) and computes `dec(ρ′)`.

Threat models, used throughout [Def]:
- **T-RAND** (random faults): bit flips, torn sectors, lost or misdirected writes, caused by physics or firmware bugs, independent of the data and of any code used to protect it.
- **T-MEM** (in-memory faults): corruption of a buffer *before* any protection is computed over it.
- **T-ADV** (adversarial storage): whoever controls the medium or the server can write any bytes, but cannot break the stated cryptographic assumptions and does not know any secret keys.
- **T-ROLL** (rollback): T-ADV restricted to replaying bytes that were once legitimately written.
- **T-BUG** (semantic faults): a correct physical copy of a state that should never have been committed (a buggy writer, a guard that was too weak).

---

## 1. Eight properties, and why they are independent

### 1.1 Definitions [Def]

Let `σ_t` be the state committed at step `t`, and `ρ′` what the reader obtained.

| Id | Property | Precise meaning |
|---|---|---|
| **P1** | Structural validity | `dec(ρ′)` is defined and is a well-formed state: parses, every user fact is well-typed (FS-2.2), the meta vocabulary is well-formed (FS-3). A property of `ρ′` alone |
| **P2** | Semantic validity | `dec(ρ′)` satisfies the core invariants (FS-8: Inv-ID, Inv-UNIQ, …) and every installed state constraint (Inv-STATE). A property of `dec(ρ′)` alone |
| **P3** | Physical integrity | `dec(ρ′) = σ_t` for the `t` the reader believes it is reading. A *relation* between the read and the history of writes |
| **P4** | Error detection | A test `chk(ρ′)` such that, under a stated fault model, `¬P3 ⇒ chk fails` except with stated probability. Detection is a *procedure*; P3 is a *fact* |
| **P5** | Error correction | A procedure `fix(ρ′)` that returns `σ_t` under a stated bound on the faults (number of symbol errors, or erasures at known positions), **from `ρ′` alone** |
| **P6** | Cryptographic authenticity | A test `auth(ρ′, a)`, against a trust anchor `a` (a public key, or a root hash obtained over a trusted channel), such that under T-ADV, `auth` succeeds ⇒ `dec(ρ′)` is *some* state that the anchor's owner committed to, except with negligible probability |
| **P7** | Recovery from redundancy | Given copies `ρ₁, …, ρ_k`, a procedure that returns `σ_t` if at least one copy (or enough fragments) is intact *and* the intact one can be recognised |
| **P8** | Freshness (rollback protection) | The authenticated state is the **latest**: the `t` of the state read equals the current commit index, or is at least a trusted lower bound |

Crash consistency (that a crash leaves some `σ_t`, not a mixture) is a ninth property. It belongs to stage 2 and is mentioned only where it interacts (§4.5).

### 1.2 Independence table [IA; one cell Exp]

Each row exhibits a situation where the property in the left column **holds** and the property in the named column **fails**. Every pair (Pi holds, Pj fails) for i ≠ j that matters for design is covered; the remaining pairs follow by the same constructions.

| # | Holds | Fails | Example |
|---|---|---|---|
| E1 | P1 structural | P3 physical | A user fact `Balance(a, 100)` written; a bit flip in the integer payload yields `Balance(a, 108)`. Still an `Int`, still well-typed, still parses. Structurally perfect, physically corrupt |
| E2 | P2 semantic | P3 physical | Same as E1, in a store whose only constraint is "every account has exactly one balance". The corrupt state satisfies every invariant. **Invariants are not a checksum**: they have no redundancy over most fields (§5.4) |
| E3 | P4 detection (checksum verifies) | P2 semantic | T-MEM: a tree node's parent pointer is corrupted in memory, then the block is checksummed and written. The checksum verifies on every later read; the stored tree has a cycle, violating `Inv_TR`. Zhang et al. report that ZFS "often fails" to preserve integrity under memory corruption, for this kind of reason [Known, VERIFIED-biblio: Zhang, Rajimwale, Arpaci-Dusseau, Arpaci-Dusseau, "End-to-end Data Integrity for File Systems: A ZFS Case Study", FAST 2010; search-result summary of the abstract]. T-BUG gives the same failure with no hardware fault at all |
| E4 | P4 detection (CRC-32) | P6 authenticity | **[Exp, Appendix A]** CRC-32 is affine over GF(2): `crc(a⊕b⊕c) = crc(a)⊕crc(b)⊕crc(c)` for equal-length inputs (held in 1000/1000 random trials). Hence an adversary with no key changes `Balance(acct#17, 0000000100)` to `Balance(acct#17, 0000999999)` and solves a 32×32 linear system over GF(2) for four pad bytes so that the CRC-32 is unchanged (`0x76ad9bbb` before and after). SHA-256 of the two differ. A random-error code authenticates nothing |
| E5 | P6 authenticity | P8 freshness | A root `r₅` signed at commit 5 is replayed at commit 7. Signature and Merkle paths all verify; the state is genuine and stale. Under T-ROLL, no amount of hashing detects this without an external monotone anchor (a trusted counter, or a gossip of the latest root). SUNDR names the multi-client form: a server can fork clients' views, and the best achievable without trusted state is fork consistency [Known, VERIFIED-biblio + claim from FAQ: Li, Krohn, Mazières, Shasha, "Secure Untrusted Data Repository (SUNDR)", OSDI 2004, pp. 121–136] |
| E6 | P6 authenticity | P2 semantic | T-BUG: a buggy but honest writer commits and signs a state with a dangling reference. Authenticity certifies *who* committed it, not that it is valid |
| E7 | P4 detection | P5 correction | Two mirrors disagree and neither carries a checksum: detection (the disagreement) without the ability to say which is right. Conversely a lone block with a failing CRC: detected, not correctable |
| E8 | P5 correction | P6 authenticity | Reed–Solomon is linear: every codeword decodes "successfully". An adversary writes any codeword and the decoder returns it without complaint. Correction under a bounded random-error model says nothing about T-ADV [IA from linearity; RS: Reed and Solomon, "Polynomial Codes over Certain Finite Fields", J. SIAM 8(2):300–304, 1960, Known VERIFIED-biblio] |
| E9 | P7 recovery | P8 freshness | All replicas are rolled back together (a restored backup, or an adversary replaying a whole disk set). Every copy is intact and consistent; the state is old |
| E10 | P7 recovery | P4 detection | Redundancy without a detector cannot *choose*. P7 needs a recogniser: ZFS RAID-Z reconstruction tries combinations of columns as failed and accepts the combination whose result passes the block checksum (§2, row 9). Remove the checksum and RAID-Z can only rebuild known-missing columns (erasures) |
| E11 | P3 physical | P2 semantic | T-BUG again: a perfect copy of a bad state |
| E12 | P8 freshness | P6 authenticity | A trusted monotone counter says "the latest commit is 7". A forged state labelled 7 passes the freshness test unless the counter is bound to the root by authentication |

**Consequence [IA].** A design must say, for each of P1 to P8, *which mechanism provides it under which threat model*. "The store has checksums" answers P4 under T-RAND only.

**Dependencies that do hold [IA].**
- P7 needs P4 (or a known erasure position) to select a copy.
- P6 implies P4 under T-RAND as well as T-ADV, at greater cost.
- P8 is meaningful only together with P6: freshness of an unauthenticated label is forgeable (E12).
- P5 by an MDS code implies P4 up to the code's distance, under T-RAND.

---

## 2. Hierarchical and non-hierarchical schemes compared

All entries are [Known] with the stated status, or [IA] where marked. "n" is the number of protected items or blocks, "λ" the hash output size.

| # | Scheme | Threat model | What is guaranteed | Cost | Assumptions | Status |
|---|---|---|---|---|---|---|
| 1 | **CRC-n** | T-RAND | Detects every burst of length ≤ n; Hamming distance depends on the polynomial and the data length, and many common polynomials are worse than they could be | O(len) per check, very cheap; no partial verification | Errors independent of the data and of the code. Affine, so no T-ADV protection (E4) | Koopman & Chakravarty, "CRC Polynomial Selection for Embedded Networks", DSN 2004, pp. 145–154: VERIFIED (abstract). Burst bound: textbook, UNVERIFIED (conf. high) |
| 2 | **Fletcher / Adler** | T-RAND | Weaker detection than a CRC of the same width, cheaper to compute | O(len) | As CRC. Modular sums, trivially forgeable | Fletcher, "An Arithmetic Checksum for Serial Transmissions", IEEE Trans. Commun. COM-30(1):247–252, 1982: VERIFIED-biblio. "CRCs provide much superior error detection to a Fletcher checksum": Maxino & Koopman, IEEE TDSC 2009, VERIFIED (abstract) |
| 3 | **Reed–Solomon (n, k)** | T-RAND with bounded symbol errors | Corrects up to ⌊(n−k)/2⌋ symbol errors, or n−k erasures (MDS) | Encode O(n·(n−k)) field ops naïvely; storage overhead n/k | Bounded number of faulty symbols. Linear, so no T-ADV (E8) | Reed & Solomon 1960, VERIFIED-biblio. MDS bounds: textbook, UNVERIFIED (conf. high) |
| 4 | **RAID-Z / RAID-5/6 parity** | T-RAND, device failure | Erasure recovery of up to p failed columns (p = parity). With a block checksum, recovery from up to p *silently wrong* columns by trial | p extra columns per stripe; combinatorial trial cost C(w, p) reconstructions in the worst case | Checksum recognises the right reconstruction (row 5) | OpenZFS `module/zfs/vdev_raidz.c`, `vdev_raidz_combrec` and `raidz_reconstruct` ("returns ECKSUM if this specific reconstruction failed"): **VERIFIED from source** (master, fetched 2026-12-10) |
| 5 | **ZFS block-pointer checksums** | T-RAND; with SHA-256 also detection of non-random corruption, but see assumptions | A tree of checksums: each block's checksum is stored in the *parent's* block pointer, so the pool self-validates from the root (uberblock). Because the checksum is not stored with the data, a block that is internally consistent but *wrong* (a misdirected write, a phantom write, a stale version) fails its parent's check [IA for the misdirected/phantom-write consequence]. Detected corrupt blocks are repaired from RAID or redundant copies when possible | One checksum per block pointer; verification of a block costs its own checksum plus trusting its parent; partial verification along one root-to-leaf path | Default fletcher4 is non-cryptographic: T-RAND only. With sha256 and no key, anyone who can write the medium can recompute the whole tree up to the uberblock, so authenticity (P6) needs an external anchor for the root, or a keyed MAC | Algorithm-per-block-pointer, self-healing, fletcher4 default, sha256 "ok for dedup and nopwrite": OpenZFS docs "Checksums and Their Use in ZFS", **VERIFIED**. "Checksum stored in parent block pointer": VERIFIED-secondary (Sun ZFS overview slides and Wikipedia via search results; primary Bonwick blog not retrieved) |
| 6 | **Merkle tree** | T-ADV | A single trusted root authenticates n leaves; membership proof of O(log n) hashes; with sorted leaves, also non-membership (two adjacent leaves) | Update O(log n) hashes; proof O(λ log n) | Collision resistance (CR) of the hash; a trusted root | Merkle, "A Digital Signature Based on a Conventional Encryption Function", CRYPTO '87, LNCS 293:369–378 (abstract: signature size grows logarithmically in the number of messages signed): VERIFIED. "A Certified Digital Signature", CRYPTO '89, LNCS 435: VERIFIED-biblio |
| 7 | **Merkle DAG / content addressing** (git, IPFS) | T-ADV | Identity *is* the hash of the content (including children's hashes): immutable nodes, structural sharing, deduplication, self-certifying references | One hash per node; any change re-hashes the path to the root | CR. **Content address ≠ abstract value**: IPFS docs state that "two identical files can produce different CIDs", depending on chunk size, DAG layout, codec, CID version and hash function. A content address names a *representation*. git: object id = SHA-1 of `"<type> <size>\0" ++ content`; tree entries carry children's ids | git: Pro Git §10.2 "Git Objects", VERIFIED. IPFS: docs.ipfs.tech "Content addressing", VERIFIED. SHA-1 practical collision (CR assumption failed for git's original hash): Stevens et al., "The First Collision for Full SHA-1", CRYPTO 2017, LNCS 10401:570–596, VERIFIED-biblio |
| 8 | **Authenticated data structures (ADS)** | T-ADV, three parties: trusted source, untrusted responder, verifying user | Answers to queries come with proofs checkable against a small digest | Per-structure design; typically O(log n) proof | CR (or other primitives, e.g. accumulators) | Tamassia, "Authenticated Data Structures", ESA 2003, LNCS 2832:2–5 (survey; three-party model): VERIFIED-biblio + model from abstract |
| 9 | **Generic ADS (λ●)** | T-ADV | *Any* data structure written with ordinary algebraic types plus an `auth` annotation gets prover and verifier versions automatically; correctness and security proved for the language | Overhead reported small relative to hand-built ADSs | CR | Miller, Hicks, Katz, Shi, "Authenticated Data Structures, Generically", POPL 2014, pp. 411–424, DOI 10.1145/2535838.2535851: VERIFIED (abstract via author page summary) |
| 10 | **Cryptographic commitment** (hash-based) | T-ADV | Binding (cannot open to two values); hiding if randomised | One hash | CR (binding); random oracle or similar (hiding) | Textbook, UNVERIFIED (conf. high) |
| 11 | **Incremental multiset hash** | T-ADV (memory checking) | Hash of a multiset, order-independent, updatable in time proportional to the change; set-collision resistance | O(1) group ops per inserted/removed element | Varies: MuHASH on discrete log; AdHASH on lattice/weighted subset sum; underlying hash often modelled as a random oracle | Bellare & Micciancio, "A New Paradigm for Collision-Free Hashing: Incrementality at Reduced Cost", EUROCRYPT 1997, LNCS 1233: VERIFIED (abstract). Clarke, Devadas, van Dijk, Gassend, Suh, "Incremental Multiset Hash Functions and Their Application to Memory Integrity Checking", ASIACRYPT 2003, LNCS 2894:188–207: VERIFIED (abstract). XOR-combining variants are insecure and Wagner's generalised-birthday (k-tree) algorithm underlies attacks on additive variants with too-small parameters: UNVERIFIED (conf. medium); Wagner, "A Generalized Birthday Problem", CRYPTO 2002, LNCS 2442:288–304, VERIFIED-biblio only |
| 12 | **Memory checking** | T-ADV on memory, small trusted state | Online checking with O(log n) overhead via hash trees; offline (batch) checking via multiset hashes | As above | CR or keyed functions | Blum, Evans, Gemmell, Kannan, Naor, "Checking the Correctness of Memories", FOCS 1991 / Algorithmica 12:225–244, 1994: VERIFIED-biblio |
| 13 | **Rollback protection with trusted NVRAM** | T-ROLL | State continuity across crashes without trusting storage: a summary of request history in a small protected NVRAM | Reported ~76 ms per request before optimisation (TPM NVRAM) | Trusted monotone storage; deterministic module | Parno, Lorch, Douceur, Mickens, McCune, "Memoir: Practical State Continuity for Protected Modules", IEEE S&P 2011, pp. 379–394: VERIFIED (abstract summary) |

**Observations [IA].**
- O1. Rows 1–5 address T-RAND; rows 6–13 address T-ADV. ZFS with fletcher4 is a Merkle-*shaped* tree with a non-cryptographic node function: it has the topology of row 6 and the security of row 2.
- O2. The decisive structural idea shared by rows 5, 6 and 7 is **"the checksum of a child is stored in its parent"**. That converts local detection into *global* detection from one root, catches misplaced and stale blocks, and gives partial verification along a path.
- O3. Content addressing (row 7) fuses identity with content. That is incompatible with Quintessence's *referential* identity (Rq-REF, stage-01 §0.2): two entities with equal data must remain distinct, and an entity keeps its Ident while its facts change. So content addressing can serve the **representation** (pages, blocks, chunks), never the logical identity of entities [IA].
- O4. Every hierarchical scheme needs a **canonical layout**: a deterministic way to place items in the tree. Row 7's IPFS caveat shows what happens without one: equal abstract content, different roots.
- O5. Order-free schemes (row 11) need **no layout** but give no succinct proofs of membership or absence. That trade-off is central to §3.4 and §5.

---

## 3. Can integrity verification emerge from the foundation?

### 3.1 What C-4.3 already gives [IA]

- The committed state is a **finite set** of facts plus `Alloc` (FS-2.1). Every structure built on the foundation, accommodated or not, is a set of facts in some heads. There is no per-structure storage format.
- Therefore **one** commitment over `(F, Alloc)` covers every structure, including structures invented after the freeze, without the core understanding them. This is the cleanest form of "integrity emerges": it is not derived from structure semantics; it is *inherited* from the uniformity of the carrier. [IA]
- Commits are atomic and form a linearisable stream (FS-2.8), and a commit's result is a function of the pre-state *as a set* (FS-2.8; `same_state_same_result`, `set_extensionality` [MC, F-008 on Model-C4.2]). So "the state after commit t" is a well-defined mathematical object to commit to.

What C-4.3 does **not** have: the committed state is *not* a DAG of immutable nodes. Idents are opaque names (FS-1.1), not hashes, and references between entities are by Ident. So the "hash of children" construction does **not** apply to the logical state directly: there are no children, only a flat set with name references, possibly cyclic (graphs). A hash-of-children commitment applies to the **representation** (e.g. a copy-on-write tree of pages holding the fact set, as ZFS does for blocks). [IA]

### 3.2 What the core (or the layer beneath it) minimally needs [Def + IA]

Call the following **N1–N6**. Each is stated with the reason it is needed.

- **N1. Injective encoding of a fact.** `encf : Fact → Bytes`, injective, including meta facts and concrete Ident values. Needed so that distinct facts have distinct digests' preimages. Without it, two different states collide by construction.
- **N2. Commitment to a set.** Either
  - (a) **canonical order**: a fixed total order `≺` on encoded facts (e.g. bytewise order of `encf`), and a sorted-tree commitment (Merkle tree over the sorted list); or
  - (b) **order-free**: a set-collision-resistant multiset hash `MH(F) := ⊞_{f∈F} h(encf f)` (§2 row 11).
  
  (a) gives O(log n) membership and **absence** proofs; (b) gives O(|Δ|) incremental update with no ordering at all, but proofs only by recomputing a whole partition.
- **N3. `Alloc` is committed too.** Corruption of `Alloc` (e.g. a lost Ident) lets the allocator re-mint a live or previously used Ident, breaking Inv-NOABA and Inv-NORES (`never_reminted`, `no_resurrection` [MC on Model-C4.2]) and producing exactly the identity misattribution of H-018. So `Alloc` is integrity-critical, not bookkeeping.
- **N4. Atomic publication.** The root `r_t = R(σ_t, t)` is made durable *in the same atomic step* as `σ_t` (an extension of FS-2.8's atomicity to the representation). Otherwise a crash between "state durable" and "root durable" produces a correct state that fails verification, or vice versa.
- **N5. Version binding.** `t` (the commit index) is inside the root, so P8 can be checked against a monotone anchor (E5, E12).
- **N6. Non-observability.** No L₀ formula can read the root, exactly as no formula can read `Alloc` (FS-2.6). This is what keeps genericity (§3.4).

Nothing in N1–N6 refers to any extension's heads, constraints or meaning. [IA]

### 3.3 Integrity *inside* L₀ is impossible for identity-bearing state

One might hope that integrity could be an *extension*: an owner registers a head `Digest(Str)` and a guard that checks it against its other heads. Under C-4.3 this fails twice.

**Reason 1: no hash in Β₀ [IA from L-12].** Β₀ is closed and has no hash, no concatenation and no multiplication (C-4.3 L-12). A guard cannot compute a digest, so it can only check a digest a client supplied against nothing. Such a digest is *maintained*, not *enforced* (Rq-ENF), and verifies nothing.

**Reason 2: genericity (the deeper one).**

**Proposition P-GEN [IA; follows from MC-T10a′].** Let `q` be any L₀ query whose output columns have value sorts other than `Ident` (so the output is a set of tuples of `Int`, `Str`, `Bool`, `Prin`). Let π be any injective renaming of `Ident` that fixes every Ident constant of `q` and the parameters. Then `evalQ(q, πS) = evalQ(q, S)`.

*Argument.* `evalQ_generic` [MC on Model-C4.2, `Quintessence.C42`, F-008] gives `evalQ(πq, πS, ππ̄) = π·evalQ(q, S, π̄)`. If π fixes the constants of `q` and `π̄`, then `πq = q` and `ππ̄ = π̄`; π acts as the identity on Ident-free tuples. ∎

**Corollary [IA].** Any digest computed by an L₀ query (even if Β₀ were extended with a hash on value sorts) is blind to every corruption that acts on stored Idents as a renaming fixing the query's constants. **Concrete [CEx, by hand]:** a store holds `Owns(i₁, "alice")`, `Owns(i₂, "bob")`. A corruption swaps `i₁ ↔ i₂` in every user fact. A client holding handle `i₁` now reads Bob's data. Every L₀-definable invariant and digest is unchanged. Only a digest over the *concrete* Ident values detects it.

**Consequence [IA].** Integrity of identity-bearing state must be computed by something **non-generic**: the core or the storage layer, using the concrete representation of Idents. It cannot emerge as an L₀ extension, for any L₀-like generic logic. This is a precise sense in which integrity *must* be a sub-core service, even though it need not understand any structure.

A second, weaker obstruction applies even to Ident-free digests of *structure up to isomorphism*: a digest that is invariant under renaming but separates non-isomorphic states is a canonical-form computation. Cai, Fürer and Immerman show that no fixed number of variables in counting logics identifies all graphs [Known, VERIFIED (abstract): "An optimal lower bound on the number of variables for graph identification", Combinatorica 12(4):389–410, 1992]. If L₀ is contained in a bounded-variable fragment of fixed-point logic with counting (UNVERIFIED for L₀; [Unres]), no L₀ query computes such a digest. Outside any logic, graph canonical forms are computable in quasipolynomial time [Known, VERIFIED-biblio: Babai, STOC 2019 canonical-form report; Babai, "Graph Isomorphism in Quasipolynomial Time", arXiv:1512.03547], far above the O(|Δ|) per-commit budget the foundation aims at.

### 3.4 Canonical serialisation versus genericity: the tension and its resolution

**The tension [IA].** C-4.3 makes Idents opaque, with equality only, and proves that every observation commutes with renaming (𝓛1 genericity, MC-T10a′). A canonical serialisation needs a total order on facts, hence on Idents. Does committing to a serialisation leak an order, and break representation independence?

**Resolution R1: integrity lives below the genericity boundary [IA].**
- Genericity in C-4.3 is a property of *observations by formulas* (FS-4.3, 𝓛1). It is not a property of the representation. FS-1.1 already permits a model to take `Ident = ℕ` "provided that no formula, decoder or core rule uses the order of ℕ", and L-11 records that genericity "holds inside the core only".
- A digest over concrete states is a function of the representation. If, by N6, no formula can read it, then no observation depends on it, and every genericity theorem is untouched. FS-1.1's phrase "no … core rule uses the order" needs a one-line amendment: the **integrity layer** may use a fixed order on the encoding, because its outputs never enter a formula or a core admission decision (verification failure is a *fault*, not an admission rule; §4).
- The root is *deliberately not* renaming-invariant. P-GEN shows that a renaming-invariant digest is blind to identity swaps. Integrity must certify the concrete state, including *which* Idents, because clients hold handles.

**Resolution R2: avoid order altogether [IA].** Use N2(b): an order-free multiset hash over `encf`. Only *per-fact* injective encoding of concrete Idents is needed; no order among facts or Idents is ever chosen. The price is no succinct absence proofs (O5).

**Resolution R3: order on encodings, not on Idents [IA].** Under N2(a), order facts by the bytes of `encf`. That order is an artefact of the encoding, like a hash-table layout. It can change between implementations without changing any observation. Two stores with different allocators may hold isomorphic states with different roots. That is correct: the root certifies a **run** (a concrete history of allocator choices), not an isomorphism class. Replicas agree on roots iff they run the same deterministic allocator (FS-0: an allocator is a function of history, commit and `k`).

**History independence [IA].** Under N2(a) with a history-independent tree shape (e.g. a sorted list hashed by a balanced tree whose shape depends only on n), or under N2(b), the root depends only on `(F, Alloc, t)`, not on the order of past inserts and deletes. Physical layouts may still be history-dependent; the *commitment* is not. This is weaker than Naor–Teague history independence of the memory layout [Known, VERIFIED-biblio: Naor & Teague, "Anti-persistence: History Independent Data Structures", STOC 2001, pp. 492–501], and it does not settle H-012, which is about the abstraction map, not the commitment.

### 3.5 Structure-level authenticated queries [Conj]

N1–N6 give **whole-store** (or whole-partition) verification. A remote client that wants to verify *one answer* (e.g. "the children of node x are [a, b]") without fetching the whole partition needs query-level proofs, including proofs of **absence** (L₀ has negation and universal quantification). The generic route is Miller et al.'s: instrument the evaluator, not the structure.

**Conjecture C-AQ.** Let the representation store each head's facts in a CR-hashed sorted Merkle tree keyed by `encf`, with the per-head indexes of FS-12.7 also authenticated. Then for every L₀ formula φ, an untrusted evaluator can produce a proof π_φ with `|π_φ| = O(E₀(φ) · λ · log n)`, checkable in time `O(E₀(φ) · log n)` hash evaluations, such that acceptance implies the returned value equals `eval(φ, S_F)` for the committed `F`, unless a collision is exhibited.

Reasoning [IA]: every primitive step of E₀ is an index lookup or scan; each lookup is a Merkle path, each scan boundary is an adjacency proof. This is the analogue of λ●'s claim that verifier work tracks prover work. Unproved; IFP stages and aggregates (Σ) need care, and E₀ charges index updates differently from reads.

---

## 4. Containment and recovery

### 4.1 Granularity options [IA]

| Unit | Detected corruption stops | Pro | Con |
|---|---|---|---|
| Whole store | Everything | Simple; no partial-state reasoning | One bad sector stops every extension; a large store is never fully available |
| Block / page | Reads of that page | Finest | Pages hold arbitrary mixtures of facts; a partial read of a head can *look* like a valid smaller state (below) |
| Fact | That fact | Fine | Absence of a fact is not detectable as "corrupt" without a partition-level digest |
| **Subject partition** (proposed) | Every read, invocation and guard whose read set meets the partition | Aligns with C-4.3's authority boundaries (Inv-SEAL, grants, scopes); FS-9.1 frame gives isolation for free (§4.3) | Meta facts need careful assignment; `Alloc` is store-wide |

**Why not "return what you can" [IA, CEx-hand].** Suppose page loss removes some facts of head `Edge`. A partial read returns a *smaller valid-looking* graph. A client checking "is there an edge a→b?" receives *no*, which is a semantically valid answer about a state that was never committed. Worse, the client may then insert a→b again, and if Idents of the lost facts were also lost from the client's view, may create duplicate entities. **Absence must never be inferred from a partially available partition.** Reads of a corrupt partition must fail, not shrink.

### 4.2 Subject partitions [Def]

Assign every fact to a partition key `pk(f) ∈ Ident`:
- user fact `h(v̄)` → `h`;
- `REL(r, …)`, `SEAL(r, o)`, `NAME(p, s, r)` → `r`;
- `OP(o, …)` → `o`;
- `GUARD(c, …)` → `c`; `GRANT(g, …)` → `g`.

`Alloc` is a distinguished partition `⊤`. A state's **partition** `P_x := {f ∈ F : pk(f) = x}`.

For an invocation of `o`, its **core read set** `CR(o)` is: `{o}` (its `OP` fact), `W ∪ Rd` of its code, every `h` whose `SEAL` facts the core consults for its writes, every guard `c` in step 9's `𝒢`, every grant those guards cite, and `⊤` if it mints.

**Quarantine rule [Def, proposal].** If verification of `P_x` fails, mark `x` quarantined. Then:
1. every client read of `P_x` fails with a fault (not an empty answer);
2. every invocation `o` with `x ∈ CR(o)` fails with a fault, leaving the state unchanged (as FS-2.8's failed commit);
3. every meta-commit whose checks read `P_x` fails;
4. if `x = ⊤`, minting is suspended store-wide; reads and non-minting invocations continue.

Under C-4.3 a guard under a grant reads only `H` (L-40, no co-scope), so the blast radius of a quarantined user head `h` is exactly: programs that read or write `h`, and guards whose scope meets `h`. That is the extension `K ∋ h` plus its declared dependants, which is what FS-10 already treats as the unit of authority. [IA]

### 4.3 Containment theorem (target) [Conj]

**Conjecture C-CONT.** Let `σ` be the committed state and `σ′` the state as stored, and suppose `σ′` differs from `σ` only inside quarantined partitions `Q`. Then for every invocation `o` with `CR(o) ∩ Q = ∅`, the outcome and E₀ charge of `o` on `σ′` equal those on `σ`, and the post-states agree outside `Q`.

Reasoning [IA]: this is FS-9.1 Frame (`frame`, `locality`, `query_locality` [MC on Model-C4.2]) applied to the heads in `CR(o)`, plus the observation that core rules read meta facts only through the unique-or-undefined rule (FS-2.4), which reads only partitions named in `CR(o)`. The missing piece is a Lean statement of `CR(o)` that provably covers every core read, including step 9's set `𝒢` (FS-2.4's exception) and MO5's test.

### 4.4 Invariants under quarantine [IA]

- Inv-STATE holds of the committed state σ. Under quarantine the *observable* state is σ restricted to unquarantined partitions. A state constraint whose scope avoids `Q` still holds of what clients see. A constraint whose scope meets `Q` is **not claimed**; its guarded writes are blocked by rule 2.
- Cross-partition invariants that are not constraints (e.g. Inv-ENT: an Ident at a value position is a registered head or a plain entity) may *appear* violated to a client that can see a reference into `Q` but not `Q`'s `REL` fact. Rule 1 makes that client's read of `Q` fail rather than return "unregistered". So no client observes a false invariant violation; it observes a fault.
- Restartable services: an extension whose heads are quarantined is **down**, not **inconsistent**. Its programs fail cleanly (rule 2). When its partitions are repaired (§4.5), it resumes with exactly its committed state, so its invariants hold again with no recovery code of its own. Extensions need no integrity logic. [IA]

### 4.5 Recovery [Def + IA]

Two kinds of recovery must be kept apart.

- **Physical repair** restores partition `P_x` from a redundant copy (mirror, parity, replica, backup) **only if** the restored bytes verify against the digest of `x` held in the authenticated root. It is digest-exact: afterwards the store holds σ again. It needs no guard, no commit and no principal, because it does not change the committed state. This is ZFS's self-healing, with "the parent's checksum" replaced by "the root's partition digest".
- **Semantic repair** happens when no verifying copy exists. Any "fix" (dropping facts, rebuilding an index from another head, re-deriving from a log) produces a state that was never committed. It **must** be a commit: it goes through guards, is attributed to a principal, and receives a new root. The core needs an explicit, owner-authorised meta-operation "abandon partition x" (delete `P_x`'s user facts) that is itself guarded. Whether such an operation can respect Inv-FROZEN for frozen heads is [Unres]: a frozen head's writer set is fixed forever, so the honest options are "the head stays quarantined forever" or "freezing admits a disaster exception", and C-4.3 currently has neither.
- **Crash interaction.** With N4, a crash yields some `(σ_t, r_t)` pair with matching root. A torn representation fails verification and is treated as corruption, *not* as a valid earlier state, unless stage 2's recovery protocol proves it is a complete earlier `σ_{t′}` with its own root. That is the place where integrity and crash consistency meet, and it belongs to stage 2.
- **Freshness after repair.** A repaired partition must verify against the **current** root. Restoring an older but self-consistent copy would pass a per-partition checksum stored with the data, and fail only because the digest lives in the (newer) root. This is the per-partition analogue of O2.

---

## 5. A new mechanism: HPC, the head-partitioned commitment

### 5.1 Definition [Def]

Fix:
- `encf` injective on facts (N1) and `enci` injective on Idents;
- a finite abelian group `G` with a set-collision-resistant incremental multiset hash `h : Bytes → G` (§2 row 11), and a CR hash `H : Bytes → {0,1}^λ`.

For a state `σ = (F, Alloc)`, commit index `t`, and partition key `x`:
- **partition digest** `D_x(F) := Σ_{f ∈ F, pk(f) = x} h(encf f)` ∈ G;
- **allocation digest** `D_⊤ := Σ_{i ∈ Alloc} h(enci i)`;
- **directory digest** `D_dir := Σ_{x : P_x ≠ ∅} h(enci x ‖ ser(D_x))`;
- **root** `R(σ, t) := H("Q-ROOT" ‖ t ‖ ser(D_dir) ‖ ser(D_⊤))`.

The store keeps, durably and atomically with σ (N4): `R`, the table `x ↦ D_x`, and `D_⊤`.

**Update.** A commit with delta `(Δ⁺, Δ⁻)` and minted set `M` updates `D_x` for each touched `x` by adding `h(encf f)` for `f ∈ Δ⁺` and subtracting for `f ∈ Δ⁻`; `D_⊤ += Σ_{i∈M} h(enci i)`; `D_dir` is adjusted by removing the old term for each touched `x` and adding the new one; then `R` is recomputed.

**Verification of partition x.** Recompute `D_x` from the stored `P_x`; compare with the table; verify the table against `D_dir` (O(#partitions) group operations, or cached), and `D_dir` against `R`, and `R` against the anchor.

### 5.2 Properties claimed

| Id | Claim | Status |
|---|---|---|
| HPC-1 | **Order-free.** `R` depends only on the set `F`, the set `Alloc` and `t`. No order on Idents or facts is ever used | [IA]; immediate from commutativity of `G`. Lean obligation I-4 |
| HPC-2 | **History-independent commitment.** Two runs reaching the same `(F, Alloc)` at the same `t` have the same root | [IA], corollary of HPC-1 |
| HPC-3 | **Delta-local update.** Commit cost `O(|Δ⁺| + |Δ⁻| + |M| + #touched partitions)` group operations plus one `H`. Matches Rq-LOC | [IA] |
| HPC-4 | **Binding.** If verification of every partition and of `D_⊤` succeeds against a trusted `R(σ, t)`, then the stored state equals σ, unless a set-collision of `h` or a collision of `H` is exhibited | [Conj], reduction to the stated assumptions; Lean obligation I-3 (as an extraction statement, no probability) |
| HPC-5 | **Localisation.** If exactly the partitions in `Q` are corrupted (and no collision occurs), verification fails exactly for `Q` | [IA] |
| HPC-6 | **Identity sensitivity.** Swapping Idents (the §3.3 CEx) changes `D_x` for every affected partition | [IA], since `encf` encodes concrete Idents |
| HPC-7 | **Invisible to L₀.** No formula reads `R`, `D_x` or `D_⊤` | [Def] (N6) |

### 5.3 Honest limitations

- **No succinct partial proofs.** Verifying one fact requires recomputing its whole partition: Θ(|P_x|). A remote client cannot check a single answer cheaply. For that, replace `D_x` by the root of a sorted Merkle tree over `encf` (N2(a)); the directory and root stay as above. That hybrid loses HPC-3's O(1)-per-fact update (it becomes O(log |P_x|)) and needs an order on encodings (R3). [IA]
- **Security of the multiset hash is the weak point.** Additive and XOR-combining multiset hashes are fragile; parameters must follow the literature (MuHASH-style multiplicative groups, or lattice-based sizes), and the "set-collision resistance" assumption of Clarke et al. is stronger than plain CR. [Known for the general fragility, UNVERIFIED (conf. medium) for specific attack parameters]
- **Rq-DET.** HPC is deterministic, but its *guarantees* rest on cryptographic assumptions, which stage-01's Rq-DET excludes from the **core**. HPC is therefore placed beneath the core, as a representation-layer service with its own assumption list. The core's theorems do not change. [Eng]
- **T-MEM is not addressed.** If a fact is corrupted in memory before its `h` term is computed, HPC faithfully commits to the corrupt fact (E3). Mitigation [Eng, untested]: compute `Δ`'s digest terms from the *same* buffer the guards evaluated, so that guards and digest agree about what was committed, and re-verify after write.
- **T-ROLL needs an anchor.** `t` inside `R` gives freshness only against a trusted monotone record of the latest `t` (Memoir-style NVRAM, a TPM counter, or an external log). Without one, HPC gives fork consistency at best (SUNDR).
- **Partition skew.** One huge head is one partition; corruption anywhere in it quarantines all of it. Sub-partitioning by a hash of `encf` (buckets) restores granularity for reads but not for guards, which read whole heads.

### 5.4 A second, weaker idea, recorded because it fails: invariants as a free checksum [Hyp, mostly refuted by E2]

**Idea.** Installed state constraints are redundancy: re-evaluating them on a loaded state ("invariant scrub") detects some corruption for free, with no extra storage.

**Analysis [IA].** Detection power equals the fraction of corruptions that leave the constraint set's models. For most fields, constraints say nothing (E2: any integer balance is valid), so the "minimum distance" of the constraint code is one bit. Under T-ADV it detects nothing an adversary does not wish it to. It is useful only as a *last-line* check for T-BUG (a state that should have been refused), never as P4. **Status: rejected as an integrity mechanism; retained as a diagnostic.**

### 5.5 A third idea: commit-chain roots for history authentication [Def + IA]

Let `C_t := H("Q-CHAIN" ‖ C_{t−1} ‖ R(σ_t, t) ‖ H(encκ κ_t))`, with `C_0` fixed. Publishing `C_t` authenticates the whole commit history, not only the current state, like a git commit chain. Combined with a trusted record of `(t, C_t)`, a reader can check that a claimed past state `σ_s` (s < t) is on the authentic history by a hash chain of length `t − s`, or O(log t) with a Merkle-ised log (an authenticated append-only log; UNVERIFIED (conf. high) that such logs give logarithmic consistency proofs, e.g. Certificate Transparency's design). This also authenticates *transitions*, which matters because C-4.3 has transition constraints: a reader can re-run the guards of `κ_t` on `σ_{t−1}` to audit that the commit was admissible. [IA]

---

## 6. Candidate Lean proof obligations

Namespace proposal: `Quintessence.Integrity` (not created by this report; must not collide with `Persistence/` or `C43/`). Cryptographic assumptions are stated **without probability**, as *extraction* statements: "either the claim holds or we can exhibit a collision". This is the standard way to make hash-based arguments machine-checkable without a probability library, and it is sound as a reduction: a forger that succeeds yields an explicit collision. [Def]

| Id | Statement | Kind |
|---|---|---|
| **I-1** `encf_injective` | `encf` is injective on facts of Model-C4.3, including meta facts and concrete Idents | Def + theorem |
| **I-2** `encState_setext` | The state encoding (or digest) depends only on the set `F` and the set `Alloc`: `F₁ = F₂ (as Finset) → Alloc₁ = Alloc₂ → root F₁ Alloc₁ t = root F₂ Alloc₂ t` | Theorem (pairs with `set_extensionality`) |
| **I-3** `root_binding` | For hash `H` and multiset hash `h`: if `verifyAll (stored) r = true` and `r = R σ t`, then `dec stored = σ ∨ ∃ x y, x ≠ y ∧ H x = H y ∨ SetCollision h`. Explicit witnesses, constructive | Theorem under no axioms beyond Lean's |
| **I-4** `msh_incremental` | For `h : Bytes → G` into a commutative group: `MH (F ∪ Δ⁺ \ Δ⁻) = MH F + Σ_{Δ⁺} h − Σ_{Δ⁻} h` when `Δ⁺ ∩ F = ∅` and `Δ⁻ ⊆ F`. Pure algebra | Theorem |
| **I-5** `merkle_path_sound` | For a Merkle tree over a list: `verifyPath (merkleRoot l) a p = true → a ∈ l ∨ ∃ collision of H` | Theorem |
| **I-6** `merkle_absence_sound` | For a Merkle tree over a strictly sorted list: an adjacency proof for `(a, b)` with `a < k < b` implies `k ∉ l`, or a collision | Theorem |
| **I-7** `root_atomic_reachable` | In the persistence model (stage 2), every durable reachable configuration `(ρ, r)` satisfies `r = R (dec ρ) t` for the `t` recorded. (N4.) Depends on stage 2's model; stated here only as an interface | Theorem target, cross-stage |
| **I-8** `root_identity_sensitive` | For every renaming π that is non-identity on `live F ∪ Alloc`: `π • σ ≠ σ`, hence (by I-1) `enc (π • σ) ≠ enc σ`. So identity swaps are detected (modulo collision) | Theorem |
| **I-9** `generic_digest_blind` | (P-GEN.) For every L₀ query `q` with Ident-free output and every π fixing `consts q`: `evalQ q (π • S) = evalQ q S`. Corollary: there is σ and a corruption σ′ ≠ σ that no such `q` distinguishes | Theorem from `evalQ_generic`; CEx corollary |
| **I-10** `root_unobservable` | The root is not in the L₀ vocabulary: `eval φ S` is independent of the integrity metadata for every φ. (Trivial by construction; recorded so that adding the integrity layer provably leaves MC-T10a′ unchanged) | Theorem |
| **I-11** `quarantine_frame` | (C-CONT.) If `σ` and `σ′` agree outside partitions `Q` and `CR o ∩ Q = ∅`, then `invoke σ o = invoke σ′ o` on outcome and E₀ charge, and post-states agree outside `Q`. Includes a definition of `CR o` and a proof that it covers every core read | Theorem target; reuses `frame`, `locality` |
| **I-12** `quarantine_no_false_absence` | Under rules 1–3, every client read either returns the value it has on the committed σ or a fault; never a different value | Theorem |
| **I-13** `repair_exact` | If a replacement copy `P′` verifies against `D_x` from an authentic `R`, then after repair the stored state equals σ, or a collision is exhibited | Theorem |
| **I-14** `freshness` | With a trusted monotone anchor `A` (a natural number that never decreases) and `t` bound in `R`: any accepted `(σ, t)` has `t = A`. A replayed `(σ_s, R(σ_s, s))` with `s < A` is rejected | Theorem |
| **I-15** `crc_not_binding` | CEx: a concrete CRC-32 (or a small CRC over GF(2)[x]) and two distinct equal-length messages with the same check value, found by `decide`. Formalises E4: a random-error code is not a commitment | CEx-MC target |

Two obligations the stage should **not** claim [IA]: (i) any probabilistic bound on detection under T-RAND (needs a fault model and probability theory; out of scope for the current Lean set); (ii) that a concrete hash function is collision resistant (an assumption, never a theorem).

---

## 7. Findings

| Id | Finding | Status |
|---|---|---|
| S3-1 | P1 to P8 are pairwise independent in the sense of §1.2. Every design must name a mechanism per property and threat model | IA + Exp (E4) |
| S3-2 | CRC-32 forging by linear algebra, keyless, 4 free bytes | Exp (Appendix A) |
| S3-3 | Under C-4.3, one commitment over `(F, Alloc)` gives integrity for every structure, present or future, with no knowledge of any structure | IA |
| S3-4 | Integrity of identity-bearing state cannot be computed by any generic logic (P-GEN). It is necessarily a non-generic, sub-core service | IA from MC-T10a′; Lean I-9 |
| S3-5 | Canonical serialisation does not conflict with genericity, provided the digest is unobservable by formulas (N6). A renaming-invariant digest is both expensive (canonical labelling) and wrong (blind to identity swaps) | IA |
| S3-6 | `Alloc` is integrity-critical (N3) | IA |
| S3-7 | Containment by subject partition aligns with C-4.3's authority boundaries; reads of a corrupt partition must fault, never shrink | IA; Conj C-CONT |
| S3-8 | Physical repair is digest-exact and needs no commit; semantic repair is a commit. Frozen heads have no semantic repair path in C-4.3 | IA; Unres |
| S3-9 | HPC: order-free, history-independent, delta-local root; no succinct partial proofs; T-MEM and T-ROLL not addressed by it alone | Def + IA + Conj (HPC-4) |
| S3-10 | Invariant scrubbing is not an integrity mechanism | IA (E2) |

## 8. Unresolved questions

- **U-1.** Is L₀ contained in a bounded-variable fragment of a fixed-point logic with counting? If so, the CFI bound gives a second, structural impossibility for in-logic isomorphism-invariant digests.
- **U-2.** Can C-AQ (authenticated L₀ evaluation with overhead `O(E₀ · log n)`) be proved, at least for the TC-free fragment?
- **U-3.** What is the semantic-repair story for frozen heads (§4.5)? A disaster exception weakens Inv-FROZEN; no exception means permanent quarantine.
- **U-4.** Where exactly does the trust anchor for freshness live, given that distribution and consensus are out of scope (README)? A single-node design needs trusted monotone storage; the README's scope suggests recording this as an assumption rather than solving it.
- **U-5.** Should the integrity layer's order on encodings be added to FS-1.1's list of permitted non-formula uses of Ident order? (Proposed one-line amendment, §3.4 R1.)
- **U-6.** Should a read fault (rule 1) be visible to L₀ guards as a distinct outcome, or only to clients? Making it visible to guards would make admission depend on physical state, which FS-2.8 currently forbids.

## 9. Criteria for proceeding

1. Stage 2's persistence model exposes a durable configuration type, so that I-7 (atomic root) can be stated.
2. I-1, I-2, I-4, I-8, I-9 and I-15 are proved (they need no persistence model).
3. A decision, recorded as [Eng], between N2(a) (ordered Merkle, absence proofs) and N2(b)/HPC (order-free, incremental), or the hybrid.
4. C-CONT (I-11) is stated against Model-C4.3 with an explicit `CR(o)`.

---

## Appendix A. Reproducible experiment for E4 (CRC-32 is not authentication)

Run with `python -I crc_demo.py` (Python 3, standard library only). Output observed on 2026-12-10:

```
E1 affine identity held in 1000 of 1000 trials
E2 orig  : b'Balance(acct#17, 0000000100)\x00\x00\x00\x00' 0x76ad9bbb
E2 forged: b'Balance(acct#17, 0000999999)C\xde \xa4' 0x76ad9bbb
E2 CRC32 equal: True ; SHA-256 equal: False
```

```python
import zlib, hashlib, os
# E1: CRC32 is affine: crc(a^b^c) == crc(a)^crc(b)^crc(c) for equal-length a,b,c
def x(*bs):
    r = bytearray(len(bs[0]))
    for b in bs:
        for i,v in enumerate(b): r[i]^=v
    return bytes(r)
ok=0
for _ in range(1000):
    n=64; a,b,c=(os.urandom(n) for _ in range(3))
    ok += zlib.crc32(x(a,b,c)) == zlib.crc32(a)^zlib.crc32(b)^zlib.crc32(c)
print("E1 affine identity held in", ok, "of 1000 trials")
# E2: change a value field and restore the CRC by choosing 4 pad bytes,
# solving a linear system over GF(2). No key is involved.
orig = b"Balance(acct#17, 0000000100)" + b"\x00\x00\x00\x00"
target_prefix = b"Balance(acct#17, 0000999999)"
crc_orig = zlib.crc32(orig)
L=len(orig); base = target_prefix + b"\x00\x00\x00\x00"
zero = bytes(L)
def delta(pos_bit):
    m = bytearray(L); m[len(target_prefix)+pos_bit//8] ^= 1<<(pos_bit%8)
    return zlib.crc32(bytes(m)) ^ zlib.crc32(zero)
cols=[delta(i) for i in range(32)]
need = zlib.crc32(base) ^ crc_orig
basis={}
for i,v in enumerate(cols):
    m=1<<i
    for p in sorted(basis, reverse=True):
        if v>>p &1: v^=basis[p][0]; m^=basis[p][1]
    if v: basis[v.bit_length()-1]=(v,m)
v=need; m=0
for p in sorted(basis, reverse=True):
    if v>>p &1: v^=basis[p][0]; m^=basis[p][1]
assert v==0
forged = bytearray(base)
for i in range(32):
    if m>>i &1: forged[len(target_prefix)+i//8]^=1<<(i%8)
forged=bytes(forged)
print("E2 orig  :", orig, hex(crc_orig))
print("E2 forged:", forged, hex(zlib.crc32(forged)))
print("E2 CRC32 equal:", zlib.crc32(forged)==crc_orig, "; SHA-256 equal:", hashlib.sha256(forged).digest()==hashlib.sha256(orig).digest())
```

## Appendix B. Sources checked in this session

- Merkle 1987: dblp / Springer DOI 10.1007/3-540-48184-2_32; Merkle 1989: DOI 10.1007/0-387-34805-0_21.
- Tamassia 2003: DOI 10.1007/978-3-540-39658-1_2.
- Miller, Hicks, Katz, Shi 2014: https://www.cs.umd.edu/~mwh/papers/miller14gpads.html, DOI 10.1145/2535838.2535851.
- Reed & Solomon 1960: JSTOR 2098968.
- Fletcher 1982: DOI 10.1109/TCOM.1982.1095369.
- Koopman & Chakravarty 2004: DOI 10.1109/DSN.2004.1311885. Maxino & Koopman 2009: https://users.ece.cmu.edu/~koopman/pubs/maxino09_checksums.pdf.
- Bellare & Micciancio 1997: https://eprint.iacr.org/1997/001.
- Clarke et al. 2003: DOI 10.1007/978-3-540-40061-5_12.
- Wagner 2002: DOI 10.1007/3-540-45708-9_19 (bibliographic only; full text not retrieved).
- Blum et al. 1994: DOI 10.1007/BF01185212.
- Li, Krohn, Mazières, Shasha 2004: https://www.usenix.org/legacy/event/osdi04/tech/li_j.html.
- Parno et al. 2011: https://www.microsoft.com/en-us/research/?p=160971.
- Naor & Teague 2001: https://www.wisdom.weizmann.ac.il/~naor/PAPERS/history_abs.html.
- Cai, Fürer, Immerman 1992: DOI 10.1007/BF01305232. Babai: arXiv:1512.03547; STOC 2019 canonical-form report (search summary only).
- Stevens et al. 2017: DOI 10.1007/978-3-319-63688-7_19.
- Zhang et al. FAST 2010: https://www.usenix.org/conference/fast-10/end-end-data-integrity-file-systems-zfs-case-study (abstract via search summary; PDF text not extracted).
- OpenZFS checksums: https://openzfs.github.io/openzfs-docs/Basic%20Concepts/Data%20Storage/Checksums.html.
- OpenZFS RAID-Z source: https://raw.githubusercontent.com/openzfs/zfs/master/module/zfs/vdev_raidz.c (`vdev_raidz_combrec`, `raidz_reconstruct`).
- git: https://git-scm.com/book/en/v2/Git-Internals-Git-Objects. IPFS: https://docs.ipfs.tech/concepts/content-addressing/.
