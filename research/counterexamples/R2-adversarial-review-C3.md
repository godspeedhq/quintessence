# R2: Adversarial review of candidate C-3

**Role:** adversarial review agent (round 2). **Date:** 2026-12-10.
**Target:** `foundations/candidates/C-3.md` (version 1). Section numbers such as "C-3 §8.3" refer to that file.
**Also read:** `research/counterexamples/R1-adversarial-review.md` (R1), `research/findings/F-001*`, `F-002*`, `F-003*`, `research/stages/stage-00-orientation.md` (headings), `research/stages/stage-01-reduction.md`, `research/hypotheses/H-001-fact-set-convergence.md`, `research/methodology.md`.
**Isolation:** sealed material was not read. The only named data models are the visible set: KV map, relation/table, rooted ordered labelled tree, directed labelled graph. Everything else is a generic mathematical class.
**Aim:** to invalidate C-3. Where an attack fails, this file says so.

Every claim carries one label from `research/methodology.md` §1: **Counterexample** (a concrete instance refuting a stated claim or definition, under the reading given), **Informal argument**, **Hypothesis**, **Conjecture**, **Unresolved**. Citations not already marked VERIFIED in `research/prior-art/` are marked UNVERIFIED with a confidence.

---

## 0. Scoreboard

| # | Attack | Target in C-3 | Result | Label |
|---|---|---|---|---|
| Y1 | The owner can always unseal and rewrite its own vocabulary, so A2 ("any principal, any program") fails for almost every S | A2, A7, Π0 rule 3, LT3-2 | **A is unsatisfiable as written** for every S whose transition relation is not complete | Counterexample |
| Y2 | Reference costs are functions of the *reference's* memory, not of the abstract state | §8.1 `time_R`, `wbits_R`, `space_R`; all of A6 | **ill-defined**. Splay, amortised, lazy and randomised references give no value, or values that flip verdicts | Counterexample |
| Y3 | Under the literal reading "bits of memory written", reference scratch writes let a full write-log witness through | A6-w, §8.5 | **X2 returns** for every f with a write-heavy natural reference | Counterexample (under the literal reading) |
| Y4 | History-maintained auxiliary state computes what the abstract state cannot | Th-S (s2) | **Th-S is false as stated** (unconditionally with exponential space; under P ≠ PSPACE with polynomial space) | Counterexample |
| Y5 | Restating Th-S relative to `R_S` makes it near-tautological | Th-S, w1, w2 | only genericity (w3) survives as a separator. w1 is excluded by the spec format, not by A. w2's status depends on Y2/Y3 | Informal argument |
| Y6 | A stored order on entities closes the CFI gap | Th-C gap clause; §2.5 | **The gap clause is false** for A^poly, or C-3 must forbid orders that its own witnesses use | Counterexample (relies on Immerman–Vardi, UNVERIFIED (high)) |
| Y7 | Formulas whose meaning depends on the whole domain break the frame property | LT3-1 lemma, §2.3 "scoping redundant", LT3-3, Rq-CTX | **false for the default L (FPC)**: the number sort and unguarded quantifiers range over the global active domain | Counterexample |
| Y8 | Program guards may read foreign vocabularies | §6 core guarantees, LT3-1 theorem | **false as stated** | Counterexample |
| Y9 | Consent laundering: a veto grant to p hands effective veto to anyone p chooses | §6 "no party without K's veto grant can make P_K fail" | **false**. Rq-SCOPE survives only in its literal wording | Counterexample |
| Y10 | Forged and dead `Ident`s in arguments and witnesses | P2 invariant `Alloc ⊇ idents(F)`, LT3-4, X5 "resolved" | **LT3-4's premise is false**. A forged Ident collides with a later mint | Counterexample |
| Y11 | Clients see `Ident` values, and Rq-DET makes allocation deterministic | §3.3 P3.5 "allocation order is unobservable" | **false for clients** | Counterexample |
| Y12 | Transition-constraint freeze passes installation check (ii) | X8 "literal instance blocked" | (ii) is vacuous for constraints of the form `touch ⇒ φ`. This is consistent with C-3's "consented freeze" caveat but narrows the X8 claim | Counterexample (to the scope of the claim) |
| Y13 | The "FO-only" budget is not a cost bound, and veto-holders choose the hints | §2.3 (iii), §9.4 "hints only raise own cost" | DoS of Θ(deg^(k−1)) per commit inside the budget | Counterexample |
| Y14 | Π0 gaps: `NAME` has no rule; grant deletion strands guards (pre-/post-state reading unspecified) | Π0, LT3-2 | under one reading, a revocable veto becomes permanent | Counterexample (reading-dependent) |
| Y15 | C_Δ is either unimplementable or merely the cost of naive evaluation; it is undefined for counting | §9.1, all cost tables | **two readings, both bad** for recursion with negation under deletion | Informal argument + Hypothesis |
| Y16 | Index probes cost log of the *store*, not of n | A6-t at grade 1, Th-K cost part | grade 1 is unreachable in any open store unless indexes are per-head | Informal argument |
| Y17 | A3 treats implementation-freedom nondeterminism as client choice | A3 + A6-w | reasonable structures are **rejected** at every grade | Counterexample |
| Y18 | M-out cannot nest | M-out | `components()` on the directed graph is **rejected** | Counterexample |
| Y19 | A weak reference's `deref` does not factor through `α_bridge` | §2.3 weak references, X17 "mitigated" | **fails A4** as written | Counterexample |
| Y20 | Logic-as-parameter: 𝓛 lacks decidable syntax and scope-locality. Parameter changes are store-wide, X7-style | §2.5, 𝓛1–𝓛5 | `L_all ∈ 𝓛` trivialises "∃L". The "fixed discipline" silently depends on L | Counterexample + Informal argument |
| Y21 | Thin core with stored procedures (C-3δ) gets non-cooperative enforcement without a logic | §11 comparison, H-001 round-3 reading | C-3's distinguishing advantage reduces to **genericity + declarative analysability**, not enforcement or inspection | Informal argument |
| Y22 | Attacks that **failed**: witness chunking across commits; cross-vocabulary stored witnesses; uncheckable advice; store-wide brick via meta heads; R1-X9-style guard stripping | — | C-3 survives (A3's quantification over every reachable state is what saves it) | Informal argument |

**Verdict (§10): not ready to freeze.** There are five definitional blockers (Y1, Y2/Y3, Y7, Y10, and the Th-S/gap retraction Y4–Y6) and a list of non-blocking repairs.

---

## 1. The R1 "resolved" rows, re-examined (Q1)

| R1 | C-3 status | R2 reassessment | Why (this file) |
|---|---|---|---|
| X1 coarse granularity | Resolved | **Relocated, not removed.** Presentation dependence moves into `R_S`. Th-P's "same `R_S`" is ill-typed across presentations with different signatures, and `R_S`'s costs are themselves ill-defined | Y2, §3.4 |
| X2 client τ / rogue transitions | Resolved | **Open.** (a) The owner is a rogue transition source (Y1). (b) Under the literal `wbits_R`, write-log witnesses re-admit any f with a write-heavy reference (Y3) | Y1, Y3 |
| X3 fractional keys | Resolved | Agreed, given that bit counts are well defined (Y2) | — |
| X4 bijective α | Resolved | Agreed, but many-to-one α with history-maintained state is exactly what breaks Th-S. That is not a reason to restore Rq-INJ: the Y4 instance is history-independent anyway | Y4 |
| X5 identity reuse | Resolved | **Partly.** Monotone `Alloc` is right, but nothing stops a program inserting a forged or dead Ident received as an argument or witness | Y10 |
| X6 increment | Resolved | Agreed | — |
| X7 context instability | Resolved by definition + theorem | **Th-K survives only because A3 quantifies over every reachable state.** The supporting guarantees (frame lemma, §6, Rq-CTX) are false as stated | Y7, Y8, Y9, Y16 |
| X8 freeze | Mitigated | Agreed "mitigated". The "literal instance blocked" claim covers state constraints only. Laundering makes consented freezes controllable by unconsented parties | Y9, Y12 |
| X9 meta per head | Resolved | **Mostly.** `NAME` is uncovered, and grant deletion is ambiguous | Y14 |
| X10 sorted map | Resolved relative to Β | Agreed | — |
| X11 re-check cost | Mitigated | **Weaker than claimed.** C_Δ is ambiguous, and grade 1 is blocked by store-wide index cost | Y15, Y16 |
| X12 interpreter in the logic | Accepted and bounded | **Under-stated.** Combined with forgotten order and RAM simulation, it collapses A^polylog toward "generic and RAM-implementable" | Y6, Y21 |
| X13 move-as-copy | Resolved | Agreed (single ι) | — |
| X14 choice | Resolved | Agreed for client-chosen nondeterminism, but this overcorrects (Y17) | Y17 |
| X16 derived ops | Mitigated | Agreed, modulo Y2 | — |
| X17 cascades | Mitigated | **Weak references as written fail A4** | Y19 |
| C5 nondeterminism | Resolved | **Overcorrected**: demonic nondeterminism is rejected | Y17 |
| C8 coarse collections | Resolved | Agreed for state. Nested *outputs* are rejected by M-out | Y18 |

---

## 2. Definitional blockers

### Y1. The owner breaks A2: sovereignty and non-cooperative enforcement are inconsistent [Counterexample]

**Text.**
- A2: "For every admitted commit σ → σ′, **by any principal running any program**, with σ reachable, either α(σ′) = α(σ) or … an S-transition."
- Π0 rule 3: `GUARD` facts "may be deleted … by their installer p". The seal is a `GUARD` installed by `owner(V_K)` (C-3 §5).
- Π0 rule 2: `OP(o, V, prog, p)` may be inserted by the owner of V.
- LT3-2 (sovereignty) is a design goal: the owner can always remove its own constraints.

**Instance.** `S_G`, the grow-only set (R1-X2), with op `add(x)` and observer `contains(x)`. Let K be any C-3 construction: heads `g`, program `add`, `seal({g}, {add})`. From σ₀:
1. The owner p deletes `GUARD(seal)`. This touches only meta heads, so it is admitted by Π0 and no user constraint is evaluated.
2. p inserts `OP(rogue, {g}, del {g(x) | x = arg}, p)`. Admitted by rule 2.
3. p invokes `rogue(a)` on a state containing `g(a)`. Admitted: no seal, and no other constraint applies.

The state after step 3 is reachable, and `α` loses `a`. `S_G` has no transition that removes an element, and the step is not a stutter. **A2 fails.** The same three steps break A2 for every S whose transition relation is not complete (some pair of distinct reachable states is not related by any single op). They also break A1 ("α defined on every reachable host state") whenever the rogue program can create a state outside α's domain, for example a duplicate key in the KV map's FD.

A0 is broken in the same way. The owner can later issue a veto grant, a grantee can install a constraint over `V_K`, and that state is reachable from σ₀. A3 then fails there. So "`Veto_Ctx(K) = ∅` at installation" is not enough. What would be needed is that no reachable state ever has a veto, and only the owner's future restraint can guarantee that.

**Consequence.** Under the literal definition, `A(F, M, Ctx, S, g)` is false for the map, table, tree and graph, so every positive claim in §10 and Th-C fails. This is vacuity in the opposite direction from F-001.

**Repair options [Hypothesis]. Pick one and state it in A:**
- (a) **Trusted owner:** A2/A3 quantify over runs in which K's owner performs only invocations of `P_K`. "Non-cooperative" then means "every principal except the owner".
- (b) **Frozen extensions:** Π0 gains an *irrevocable self-seal*, and A7 requires it. The upgrade gap of C-D1 then returns: K can never be upgraded.
- (c) **Upgrades as S-operations:** meta-operations on `V_K` are allowed only through a program in `P_K`, and S must list `upgrade` as an operation. A2 then covers it.

Each option changes what "enforced" means, so the choice is foundational and must be made before freezing.

### Y2. `time_R`, `wbits_R` and `space_R` are not functions of the abstract state [Counterexample]

C-3 §8.1 defines `time_R(o, s, arg)`, `wbits_R(o, s, arg)` and `space_R(s)` with s an S-state. A RAM reference's cost depends on its **memory**, and its memory depends on the history, not only on s.

**Instances** (all four are reasonable references a challenger could supply):
1. **Self-adjusting reference** (splay tree; Sleator–Tarjan, UNVERIFIED (high)). For a fixed abstract set s of size n, `get(k)` costs anywhere from O(1) to Θ(n) depending on the access history. `time_R(get, s, k)` has no value.
2. **Non-shrinking hash table with tombstones.** Insert M keys, then delete down to n. Taking a sup over histories gives `space_R(s) = ∞` for every s, so A6-s is vacuous, and the next `put` can trigger a Θ(M) rehash, so A6-b is vacuous. A sup-reading therefore re-admits the blob.
3. **Inf over histories.** A reference that caches the last query's answer has `time_R(reachable, s, u, v) = O(1)` for every (s, u, v), since some history leaves that answer cached. An inf-reading makes every observer O(1), which is absurd.
4. **Lazy deletion** (C-3 §10.3's own example). `deleteSubtree` unlinks in O(1). The reference's memory keeps garbage, so `space_R` is history-dependent. If `space_R(s)` is defined from live data only, then eager deletion fails A6-b and lazy deletion fails A6-s: build a subtree of m nodes, delete it, and repeat. Live n = 1, while the garbage is km. Incremental reclamation at O(1) facts per op cannot keep up in the worst case. **The ordered tree is then accommodated by no construction against this reference.** If the history-dependent value is used instead, there is no definition.
5. **Randomised references** (C-3 §10.1's own "hash reference, O(1) expected"). Expected cost is not a per-instance quantity. Rq-DET is silent on references.

**Consequence.** A6 is ill-typed, and every grade in §10 inherits this. The natural repair is to **compare on runs**: execute host and reference on the same operation sequence and bound per-step (or cumulative) host cost by reference cost at the corresponding step [Hypothesis]. Even then, the following must be fixed:
- whether reference scratch writes count (Y3);
- word size: Θ(log n)-bit words with n = |α(σ)| cannot address a reference whose space exceeds poly(n) (see Y4's unconditional variant). Use Θ(log space);
- the unit of n (entities or bits);
- deterministic-only references, or a defined expectation.

### Y3. Literal `wbits_R` re-opens the trace-witness attack [Counterexample under the literal reading]

C-3 §8.5 closes the transcript attack with A6-w: `|w| ≤ c·(|arg| + wbits_R + log n + 1)`. It assumes `wbits_R(apply) = O(log v)`. Under the plain reading "bits of memory written" (§8.1), a reference's **scratch writes count**.

**Instance.** Let f be defined by a dynamic program whose table has T cells, and let the challenger's natural reference fill the table. So `time_R ≈ wbits_R/log ≈ T`.
- Witness w = the DP table. Then `|w| ≈ wbits_R`, which satisfies A6-w.
- Guard: every cell satisfies the recurrence from its neighbours, and the input cells match v. This is an FO local check on a table indexed by Β₀ integers. Work is O(T log T) ≤ c·log·`time_R`, which satisfies A6-t at grade log.
- The program writes `v′ = table[final]`. A6-b holds, A2 holds (the table is unique), and A3 holds (the canonical witness is the table).

Take T = 2^(2^|v|). By the deterministic time hierarchy [Known, UNVERIFIED (high)], some such f has a graph outside NEXP ⊇ NP. So **A^log(S_f) holds for an f whose graph is not NP-checkable**. Every RAM computation can be rewritten so that it writes a log entry every O(1) steps, which makes the attack available against any reference that does so.

**Repair [Hypothesis].** Define `wbits_R` as the number of bits in which the reference's *live persistent memory* differs between the pre- and post-operation states. That needs a notion of live memory, which couples back to Y2. Until this is fixed, "X2 resolved" is not established.

### Y7. The frame lemma is false for the default logic [Counterexample]

LT3-1 lemma: "if heads Δ ∩ scope c = ∅ and c holds at pre, then c holds at post, for state constraints." C-3 §2.3 builds on it ("scoping is semantically redundant for state constraints given installation checking"), and so do LT3-3 (inductiveness), Rq-CTX and Th-K's argument.

In FPC (𝓛5, the minimal member of 𝓛), the number sort ranges over `{0, …, |adom|}`. Under active-domain semantics, first-order quantifiers range over the **whole** active domain. Heads are Idents (P2, reflective), so the active domain grows whenever *anyone* mints anything.

**Instance.** Owner A owns head `Node` and installs its own state constraint (no veto needed):

  `c := Node(r0) → ∀i:Num. i ≤ 1000`, with `scope(c) = {Node}`.

c holds while |adom| ≤ 1000. Unrelated principals mint fresh heads in their own commits. These commits do not touch `Node`, so c is not evaluated, and c becomes false. The lemma fails. A's next commit touching `Node` is then rejected with `violation(c)`, so the verdicts of A's commits change through commits that do not name A's vocabulary. That contradicts Rq-CTX. A parity version (`#x.(x = x)` is even) gives the same result with no constant. Unguarded `∀x` in a *program guard* similarly makes the cost of K's programs grow with other parties' minting, which contradicts the cost half of Rq-CTX.

**Why Th-K survives anyway [Informal argument].** A K using such a constraint is not an accommodation in any open context, because A3 must hold from every reachable state, including those reached by others' minting. So Th-K is protected by A3's universality, not by scoping. The frame lemma, LT3-3 ("every state constraint holds in every reachable state after installation") and the §6 guarantees are false.

**Repair [Hypothesis].** Add 𝓛6, **scope-locality**: `eval(c, F) = eval(c, F|scope(c))`. That means relativised quantifiers, a number sort bounded by `|adom(F|scope)|`, and range-restricted syntax. Require it of constraints and program guards, and make the core check it syntactically.

### Y10. Forged and dead Idents in arguments and witnesses [Counterexample]

LT3-4 assumes "programs that cannot name non-live identities (their queries range over the active domain and fresh minting)". But `I_r` is an L-query over `(pre, args, w, minted)` (C-3 §4), and arguments and witnesses carry Idents (M-in: "entity references map to ι-images"; M-wit: "any values the client chooses").

**Instance.** K installs `tag(x)`: `ins Tag(x)` with no guard. The `Ident` wire representation is a value clients can write.
1. A client invokes `tag(z)` with a forged `z ∉ Alloc`. Now `idents(F) ⊄ Alloc`, which violates P2's invariant.
2. Any later mint picks `z` as fresh (fresh = `∉ Alloc`). The new entity inherits `Tag(z)`.

This is R1-X5's ABA, reintroduced by forgery instead of reuse. With a *dead* `z ∈ Alloc`, the same program resurrects a deleted identity. A5's no-resurrection then becomes a per-program proof obligation, which C-3 does not list.

**Repair [Hypothesis].** Add a core rule: an invocation is rejected (`unauthorized`) if any Ident in `args ∪ w` is `∉ Alloc`. Add an accommodation obligation: Idents inserted from arguments or witnesses are guarded live. Then restate LT3-4 with these premises.

### Y4. Th-S is false: history-maintained state computes what the abstract state cannot [Counterexample]

**Th-S (s2):** A^poly(S) ⇒ "every observer is computable in polynomial time" in |s| (C-3 §8.6; the argument says "L-programs are PTIME").

**Instance S_PS (conditional on P ≠ PSPACE).** Fix a deterministic linear-space TM M deciding a PSPACE-complete language (exists by padding [Known, UNVERIFIED (high)]). M halts within 2^(c·m) steps on inputs of length m.
- **State:** `(x, t)`, with `x ∈ {0,1}^m` and `t ∈ ℕ`.
- **Ops:** `setInput(x′)`, which sets `x := x′, t := 0`, and `tick`, which sets `t := t + 1`.
- **Observer:** `acc()` = "M accepts x within t steps".
- `acc` is not PTIME in |s| = O(m + log t). Querying at `t = 2^(cm)` decides M's language.

**Host K.** Forgotten state (α reads only x and t) holds M's current configuration on x: m tape-cell entities linked by `Next`, plus a head pointer, a control state and an `accepted` flag.
- `tick` is one TM step: a finite transition table, O(1) facts changed, O(log n) work, plus `t := t + 1` (Β₀).
- `setInput` rebuilds the tape in O(m).
- `Q_acc` reads the flag in O(1).

**Reference.** The same algorithm on a RAM: `tick` O(1), `acc` O(1), space O(m).

**Clauses.**
- A2 (modulo Y1) holds: sealed and deterministic.
- A3 holds.
- A4 holds: on every reachable σ the configuration is a function of (x, t), so the flag equals `acc(α σ)`. This needs no Rq-INJ violation, because the host state is history-*independent*.
- A6-b, A6-t and A6-q hold within log factors. A6-s holds: O(m log m) bits against Θ(m) words.

So **A^polylog(S_PS) holds while S_PS ∉ 𝒞_snd**, unless P = PSPACE.

**Unconditional variant.** Use an exponential-time M and bounded halting (EXP-hard). The configuration has 2^O(m) cells, matched by the reference's space. By the time hierarchy [Known, UNVERIFIED (high)], `acc` ∉ P. This variant needs Y2's word-size fix, since words of Θ(log n) bits cannot address 2^O(m) cells.

**Root cause [Informal argument].** A6-t and A6-q bound host work by `c·g(n)·time_R`, not by poly(|s|). The reference may itself maintain auxiliary state across operations. The class A induces is therefore a **dynamic** class relative to the reference, not a static one over |s|.

### Y5. The natural repair of Th-S is near-tautological [Informal argument]

Restate (s1) and (s2) relative to `R_S`: "graphs and observers are decidable in poly(`time_R`) with witnesses of size O(`wbits_R` + …)". A correct `R_S` *is* such a decision procedure: run it. The only non-trivial residues are:
- (s3) **genericity**;
- witness size for **nondeterministic** outcomes that the deterministic reference does not produce (Y17).

The non-vacuity witnesses then fare as follows:
- **w1 (`S_halt`)** has no RAM reference, so it is not a valid spec under §8.1. It is excluded by the *spec format*, not by A. C-3β with the same format excludes it too. The claim "Th-S separates C-3 from F-001 for operations, which C-D2 could not do" compares relations of different shapes. Giving C-D2 or Blob the same spec format and cost clauses removes the difference.
- **w2 (NEXP graph)** is accommodated under the literal `wbits_R` (Y3), and excluded under the net-live reading. It is undecided until Y2/Y3 are fixed.
- **w3 (non-generic `canonicalListing`)** survives. A1's equivariance plus genericity of L force observers to be equivariant on reachable states. **This is C-3's only robust separator.**

### Y6. The CFI gap clause is false: a stored order closes it [Counterexample, relying on Immerman–Vardi, UNVERIFIED (high)]

Th-C's gap clause says "unordered generic structures with CFI-type observers … are not accommodated by FPC". C-3 §2.5 itself describes the escape hatch: store a client-chosen order as witness data. C-3 treats order-invariance as an undecidable *proof obligation* and concludes that the core "does not include a proof checker". But **A is a mathematical relation** (∃K, α, ι …). Whether a proof is checked has no bearing on whether A holds.

**Instance.** Let S_q be the unordered graphs with `addVertex`, `removeVertex`, `addEdge` and `removeEdge`, and a PTIME, isomorphism-invariant Boolean observer q that is not FPC-definable (Cai–Fürer–Immerman, UNVERIFIED (high)).
- K stores a doubly linked insertion order `Ord(prev, next)` on vertices, which α forgets. Maintaining it costs O(1) facts per vertex operation.
- `Q_q` = LFP-define `<` from `Ord`, then run the Immerman–Vardi formula for q on (G, <).
- On every reachable σ, `Q_q(σ) = q(G)`, because q is invariant. A4 holds.
- A1's equivariance holds, since permuting Idents permutes `Ord`.
- Cost is poly, so A^poly holds.

M's "Forbidden: ordering `Ident`s" does not obviously apply. Sibling `Next` (§10.3) and rank witnesses (§9.3) are stored orders that C-3 permits. If M is amended to forbid forgotten orders, C-3 loses its own rank, Euler-tour and position witnesses.

**Consequences.**
- At grade poly, the "logic as parameter" motivation (CFI, Gurevich's question) does not bite for accommodation. FO + LFP plus sealed order-witnesses covers every generic PTIME observer.
- The parameter matters for **cost** and for **third-party ad-hoc queries**, not for accommodation.

---

## 3. The reference-relative cost model (Q2)

### 3.1 Gaming by the challenger [Counterexample / Informal argument]

- **History-dependent references** (Y2.1–Y2.4) flip verdicts. A lazy-deletion reference makes the ordered tree unaccommodable under the abstract-state reading. That is a **reasonable structure rejected by an adversarial-but-legitimate reference**.
- **Word-RAM tricks.** Fusion-tree predecessor (Fredman–Willard, UNVERIFIED (high)) gives O(log n / log w). Bit-parallel set operations on small universes cost O(1) per word against C-3's O(log n) per fact. C-3 is pushed off grade 1 for reasons that say nothing about the foundation. This is bounded by polylog, so it does not affect Th-S or Th-C, but it does make "grade 1" claims hostage to the RAM model.
- **(c5)-style cleverness.** Th-C's change-proportionality condition is relative to `wbits_R`. A challenger's clever reference (lazy reversal, persistence) removes S from 𝒞_ord with no change to S's behaviour.

### 3.2 Gaming by the defender [Informal argument]

- **`R_S` is part of S.** A is ∃K for a *given* S, so "the challenger supplies `R_S`" is a social protocol, not part of the definition. In Th-S and Th-C, `R_S` ranges over **all** references, sloppy ones included. A sloppy, write-heavy reference re-admits computation through Y3.
- **The constant c is existential**, so any finite advice table is free. Asymptotically harmless.
- **No cost bound on installation (A0).** Harmless given A6-s at σ₀ and existential c.
- **The unit of n** (entities or bits) is the defender's to pick while it is unspecified. It changes every `log n` allowance.
- **Grade poly admits Θ(n)-bit rewrites (A6-b with g = n).** The blob's *write* pattern is fine at A^poly. Only the program restriction excludes it, and that collapses to Y5.

### 3.3 C_Δ for recursive constraints with negation under deletion (Y15) [Informal argument + Hypothesis]

C-3 §9.1 charges a denial "only for derivations that use at least one fact of ins", or, with negation, those "whose negated subgoal is falsified by a fact of del". There are two readings.

- **R-found (derivations found).** A non-violating commit is charged **0**.
  - Instance (positive recursion, which C-3 uses): `← Path(x, x)` on a general directed graph under `addEdge`. Every non-cycle-forming insert is charged 0. Meeting that within polylog is incremental cycle detection in polylog per insert, which is not known to exist (UNVERIFIED (medium) as to the best bounds).
  - Instance (negation under deletion): `← Vtx(x), ¬Reach(x)` with `Reach` the LFP from root r, and S's `removeEdge` failing with `disconnect`. A non-disconnecting delete is charged 0. Fully dynamic directed reachability has polynomial conditional lower bounds under the OMv conjecture (Henzinger–Krinninger–Nanongkai–Saranurak 2015, UNVERIFIED (medium)).
  - So under R-found, "an evaluator meets C_Δ within polylog" is **false** (conditionally), and the tree's O(depth) `move` entry is not a C_Δ value at all. C_Δ would charge 0.
- **R-explored (rule instances explored from Δ with the hint).** C_Δ is then the cost of one particular naive algorithm (tabled top-down with SIP). "Implementability" is trivial, and the §9.1 hypothesis has no content. For negation under deletion, the exploration is DRed-like over-deletion plus rederivation: Θ(n + m) per deletion even when nothing changes. A reference with near-linear *total* decremental single-source reachability (UNVERIFIED (medium) as to authors and bounds) is polylog amortised, so the **graph with a rooted-reachability invariant sits at grade ~n/polylog**. A stored-arborescence witness (cf. §10.4's spanning-tree composite) does not help: replacing an arborescence edge needs a cut check costing O(n + m).
- **Counting constraints are not covered.** C3 ("one root per tree": "FO with counting at installation. Afterwards, seeded.") and the consented-freeze examples (`#nodes ≤ 4`) use counting. C_Δ says nothing about counting terms, which are neither monotone nor ordinary negation. `#x.Node(x)` even cannot be decided by derivations seeded from Δ without a maintained count. C_Δ is **undefined** there.
- **Builtins.** C_Δ does not say how a Β call is charged. Unit cost under-reports a PTIME builtin on large atoms.

### 3.4 Index cost scales with the store (Y16) [Informal argument]

§9.1 assumes "all-column indexes … O(log n) per probe". If n is the store size N, then because others can grow N without bound (minting heads is free), **no K is at grade 1** against an O(1) or O(log n_K) reference. A6-t is required at every reachable state, and log N/log n is unbounded. The cost part of Th-K then fails as well. Repair: per-head index partitions, or the hashing evaluator of §10.4 [Eng]. This must be part of C_Δ's definition.

---

## 4. The witness mechanism (Q3)

| Smuggling route | Outcome | Label |
|---|---|---|
| Full trace as witness | Closed by A6-w **only** under a net-live `wbits_R`. Under the literal reading, reopened through scratch and write-logs (Y3) | Counterexample (literal reading) |
| Trace built in chunks by stutter programs across commits | **Fails.** A3 requires `apply` to succeed from *every* reachable σ, including the one just after the previous `apply`, where no chunk exists | Informal argument |
| Trace stored in a foreign, unsealed vocabulary and read by the guard | **Fails** for the same reason (A3). A1 keeps it out of α | Informal argument |
| Uncheckable advice (for example halting bits) deposited into forgotten state through witnesses | **Fails.** A malicious principal can deposit wrong advice through the same program, and A2 must hold from that state | Informal argument |
| Checkable certificates accumulated across ops (rank, colouring) | Bounded per op by A6-b, so the accumulated certificate is a stored structure of size ≤ space bound. **Not** a smuggling channel beyond Y4's dynamic-class point | Informal argument |
| Witness Idents that are forged or dead | **Open hole** (Y10) | Counterexample |
| Witness as covert storage visible to all readers | By design (no Rq-RCONF). Not an attack | — |
| History-maintained auxiliary computation, no witness needed | Accepted, and breaks Th-S (Y4) | Counterexample |

**Lesson [Informal argument].** A3's universal quantification over reachable states, together with sealing, is what blocks the witness-smuggling variants. That is a strength of C-3, and it depends on Y1 being repaired: if the owner may rewrite K, A3 and A2 are vacuous or false.

---

## 5. Sealing, vetoes, installation: authority and liveness (Q4)

### Y8. Program guards reading foreign heads [Counterexample]

C-3 §2.3 says program guards "may read any vocabulary … they cannot block anyone else's commits". The converse is the problem: **others can block them**.

**Instance.** K's `move` has the guard `¬∃x. Maint(x)`, where `Maint` is owned by principal B. B inserts `Maint(1)`, and every `move` now fails. B holds no veto grant over `V_K`. This falsifies §6's "no party without K's veto grant can make any `P_K` invocation fail or cost more", and LT3-1's "the result of each invoke of a program in `P_K`" is unchanged.

As with Y7, such a K fails A3 in open contexts, so Th-K survives. The *core guarantees* must be restated as conditional on "`P_K` reads only `V_K` ∪ immutable data".

### Y9. Consent laundering through intermediaries [Counterexample]

Owner A grants p a veto over `V_A` (any budget that admits FO). p owns head `Flag`, installs program `setFlag` (no authority constraint, so anyone may invoke it), and installs

  `c := (touches(V_A)) → ¬∃x. Flag(x)`, with `scope(c) = V_A ∪ {Flag}`.

Installation rule (i) holds (p owns `Flag` and holds A's grant). Rule (ii) holds (`Flag` is empty). Rule (iii) holds (FO).

**Any principal** can now freeze `V_A` by invoking `setFlag`. A consented to p, not to them. If A's grant is **irrevocable**, the freeze switch is permanently public. A cannot tell from `GRANT` and `GUARD` facts who controls it, because control depends on `Flag`'s dynamics.

Rq-SCOPE ("no constraint can block a commit that touches only vocabularies whose owners did not consent") survives literally, since A did consent to c. The §6 guarantee is **false**.

**Repair [Hypothesis].** Either bind veto grants to a scope that must be owned by A or immutable, or report the *transitive writer set* of a constraint's non-A heads at installation.

### Y12. Installation check (ii) does nothing for transition constraints [Counterexample]

Veto-holders X and Y (both consented by tree owner T) install over all tree heads:
- `cX := touch(V_T) → #post Node > #pre Node` (grow only);
- `cY := touch(V_T) → #post Node < #pre Node` (shrink only).

Each holds on the identity transition, so (ii) passes. Each alone is live. Jointly, every tree-touching commit is rejected. This is R1-X8 in transition form, and C-3's §2.3 claim "R1-X8's literal instance is blocked at installation" does not extend to it. C-3 does call this a "consented freeze" and lists composition liveness as undecidable, so this narrows a claim rather than overturning one.

### Y13. "FO-only" is not a cost budget, and hints belong to the veto-holder [Counterexample]

Under an FO budget, a veto-holder over the tree installs

  `c_k := ← Child(x₁, x₂) ∧ … ∧ Child(x_k, x_{k+1}) ∧ Label(x₁, ℓ) ∧ Label(x_{k+1}, ℓ) ∧ x₁ ≠ x_{k+1}`

with a hint that seeds from the inserted `Child` fact and extends downward. On a complete deg-ary tree, each `insertChild` explores Θ(deg^(k−1)) paths. The cost lands on the owner's commits.

C-3 §9.4's remark that "an adversarial hint can only raise the extension's own cost, never another vocabulary's" is **false for constraints installed under foreign vetoes**, because their hints are the installer's.

**Repair.** The budget must bound width or quantifier count and fix the hint, or the core must ignore hints on foreign-installed constraints.

### Y14. Π0 gaps [Counterexample, reading-dependent]

- **`NAME`** is a meta head owned by ⊥, but rules 1–4 do not mention it. Either no one can write names, so they are useless, or rule 5's per-fact check has no rule and the behaviour is unspecified. Name squatting and re-pointing of another party's vocabulary name is a plausible confusion attack on clients that resolve by name.
- **Grant deletion strands guards.** Sequence: A grants p a *revocable* veto; p installs c; A deletes the `GRANT` fact, intending to revoke. Rule 3 now finds no revocable grant to p, so only p can delete c. **A revocable veto has become permanent.** This contradicts LT3-2 under the reading that Π0 checks against pre-state meta facts. If Π0 reads post-state facts, A can re-insert and delete in one commit. Π0 must state which. It should also either cascade grant deletion to dependent guards or record the grant identity in `GUARD(…)`.

### 5.1 Liveness, starvation, DoS [Informal argument]

- **Starvation of witness-carrying operations.** A3 is serial. Under Rq-CONC, an adversary that keeps editing the graph invalidates a slow client's replacement-edge witness (§10.4) indefinitely. Nothing bounds this. C-3 §13.6 concedes serial A, so this is a known gap made concrete.
- **Unmetered public invocation.** Invocation authority is unrestricted unless an authority constraint is installed, so anyone can invoke K's most expensive guard. This is a core-resource DoS, not a semantic one.
- **Store-wide brick through meta heads:** attack fails. No user constraint can name meta heads (Π0), and meta-only commits evaluate no user constraint.
- **R1-X9-style stripping:** attack fails for `OP`, `GUARD`, `GRANT` and `REL` (per-fact rules). It succeeds only through the `NAME` gap above.

---

## 6. Logic as a parameter (Q5)

### Y20a. 𝓛 has no decidable-syntax clause [Counterexample]

Let `L_all` = FPC plus a Lindström quantifier for every clocked TM that is in fact isomorphism-invariant. It satisfies 𝓛1–𝓛5: it is generic, has PTIME data complexity per formula, is closed under FO, has a computable head set (heads are named syntactically), and contains FPC. Its **syntax is undecidable**, since invariance is undecidable.

- "∃L ∈ 𝓛 sufficient for every generic PTIME structure" is then **trivially true**. Gurevich's open question requires *decidable* syntax.
- A store running `L_all` cannot check whether an installed formula is well-formed. Either it accepts non-invariant code, which is hidden non-generic power, or it rejects valid formulas.

**Repair.** Add 𝓛0: syntax decidable (ideally PTIME), with one evaluator and an explicit polynomial bound per formula.

### Y20b. The "fixed" discipline depends on L [Informal argument]

- **Scoping semantics** needs scope-locality (Y7), which is a property of L that 𝓛 does not list.
- **C_Δ** is defined per construct (positive denial, negation). It has no entry for counting (Y15) or for future constructs (rank operators, choice).
- **Π0** refers to syntactic head sets (𝓛4).

Upgrading L therefore changes the cost semantics, possibly the frame property, and the set of installable constraints. **An L or Β upgrade is a store-wide change of every accommodation's grade with no extension's consent: R1-X7 at the foundation level.** The evaluator cost profile is also a parameter ("affects only the cost grade"), and changing it moves every grade at once. C-3's reading of "without changing the foundation" (only substrate and discipline are fixed) is therefore weaker than stated: the discipline is parameterised by L in ways C-3 does not list.

### Y20c. Β as a closed interpreter [Informal argument]

A closed Β may contain a clocked universal evaluator `run(p, x, 1^t)`, which is total, deterministic and PTIME in its input. A6-b and A6-w keep this from becoming a blob, since the clock is paid in bits. So the attack fails on non-vacuity, but "closed Β" and "open plug-ins" are not distinguished by closure alone. They are distinguished by bit-level cost. If C_Δ charges Β calls at unit cost, A6-t under-reports.

---

## 7. The "no hidden power" schema: accepted-but-shouldn't, rejected-but-should-not (Q6)

**Accepted but should not be (under C-3's own Th-S):**
- **S_PS / S_EXP** (Y4): accepted at polylog, with an observer that is not PTIME in |s|.
- **S_f with a write-heavy reference** (Y3): accepted for f outside NP (literal reading).
- **Unordered CFI-type observers** (Y6): accepted, contrary to the gap clause.
- **Any S at all, *vacuously* rejected** (Y1): all S are excluded as written. The point of this entry is that "accepted" claims depend on repairing Y1.

**Rejected but reasonable:**

### Y17. Demonic nondeterminism [Counterexample]

C-3's A3 requires **every** S-outcome to be reachable by some bounded witness. This is right for *client* choice (X14) and wrong for *implementation freedom*.

**Instance.** `S_tk`, a ticket dispenser. State: the set of issued tickets T ⊂ ℕ. Op `issue()` returns any `v > max T`. The specification leaves the choice to the implementation.
- The reference picks `max T + 1`: `wbits_R = O(log n)`.
- A3 demands that `v = 2^(2^k)` be reachable. That takes a witness of 2^k bits, above A6-w's `c·(log n + wbits_R)`.

So `¬A(S_tk)` at every grade, although `S_tk` has an O(1) implementation and is a standard way to specify identifier allocation. A3 also **hands clients power the spec author did not intend**: clients choose outcomes the spec merely permitted.

**Repair.** Distinguish angelic (client-chosen) from demonic (implementation) nondeterminism in the spec format. For demonic outcomes, require that A2 lands in *some* outcome and that A3 reach *at least one*.

### Y18. M-out cannot nest [Counterexample]

The directed graph's observer `components()` (weakly connected components) returns a set of sets of vertices. A generic L-query can return the equivalence relation `{(u, v) | u ~ v}`. Choosing a representative per class is non-generic. `dec` offers "relations to sets; (position, element) to sequences; sort; projection", and none of these turns an equivalence relation into a set of its classes. **Rejected by M-out**, a decoder limitation. Repair: add a generic `nest`/`quotient` combinator.

### Y19. Weak references fail A4 [Counterexample]

C-3 §2.3 says "`deref(g)` may return `absent`, and α_bridge reads only the bridge's own vocabulary." When the tree deletes n, the bridge's state is unchanged, so α_bridge(σ) = α_bridge(σ′), while `deref(g)` changes from n to `absent`. The observation does not factor through α_bridge (A4), and Obs are functions, so "may" is not available.

Repair: `deref` returns the stored Ident always, and liveness is the tree's own observer. Alternatively, accommodate the composite.

### Y11. Allocation order leaks to clients [Counterexample]

C-3 §3.3 P3.5 says "allocation order is unobservable". Clients receive Ident *values* (M-in, A5). Under Rq-DET the allocator is a deterministic function of history. Any client that knows the allocator (for example sequential numbering, or `H(counter)` for a public H) recovers creation order by comparing or inverting the values it holds. Genericity is a property of L, not of the wire.

Repair: opaque per-session handles (an extra primitive), or concede that genericity holds only inside the core.

---

## 8. The thin-core comparison (Q7)

### Y21. Enforcement does not need a logic: C-3δ [Informal argument]

Define **C-3δ** as C-3β plus *stored procedures*. A region may be written only by invocations of clocked RAM programs registered by the region's owner, which are core-executed and sealed in the C-3 sense. Validation hooks are stored predicate programs run at commit, installable under veto grants.

- **Non-cooperative enforcement (Rq-ENF, Rq-OPSEM):** yes. Writers can only invoke the sealed program, and the program *is* the implementation, so every change is an image of an operation (relative to the program's correctness, which is also C-3's situation with inductive-strengthening obligations, §9.3).
- **Accommodation:** install `R_S` as the region program. A_δ(S, O(1)) holds for every RAM-implementable S, and is non-vacuous against F-001 for the same reason as C-3β (bit-level cost; uncomputable S has no reference).
- **What C-3δ lacks:** genericity (programs see addresses) and *declarative*, syntactically scoped constraints.

So C-3 §11.4's rows "Enforcement vs non-cooperative writers: C-3" and "Cross-structure constraints: C-3" are **not exclusive to inspection by a generic logic**. H-001's round-3 reading ("inspection is forced by enforcement") is true only if "inspection" means "the core runs any code over the state", which makes it near-trivial. If it means "fact set plus generic logic", it is false. H-001 needs a precise notion of "inspect".

### 8.1 C-3's A also collapses toward a property of S alone [Conjecture]

Combine Y5 (Th-S restated is near-tautological), Y6 (stored order closes the CFI gap) and R1-X12 (interpreter in the logic). A C-3 extension can hold a RAM memory as facts `mem(addr, val)`, with a forgotten map `addr(ident, a)` from S-entities to addresses, and run `R_S` step by step as an IFP inside one sealed program.

**[Conj] (RAM-in-L).** For every deterministic, generic S with a word-RAM reference, A(C-3, S, polylog) holds, provided one IFP stage with Β₀ index probes costs polylog under C_Δ. That proviso is C-3's own §9.2 conjecture.

If this holds:
- **A_C3^polylog(S) ⟺ (roughly) S is generic and RAM-implementable**, which is a property of S alone, exactly like A_β.
- C-3 §11.4's "Information carried by A: C-3" advantage reduces to the **genericity filter**.
- The "cost of inspectability" (C-3 Unres 7) is **uniformly polylog**, a property of F, which answers C-3's question in a way that trivialises it as a per-structure research quantity.

**What C-3 still genuinely has [Informal argument]:**
1. **Genericity of everything the core computes.** That is the only robust separator (w3).
2. **Declarative, syntactically scoped constraints.** These make veto scope, consent and frame properties *checkable by the core* (after Y7's repair). Procedural hooks in C-3δ cannot offer this.
3. **A generic ad-hoc query language over all structures.** This is weaker than claimed: with no Rq-RCONF and no G7, third parties query *representations*, not abstract states, and are not robust to representation change.

**Recommendation.** Restate C-3's claimed advantage as "genericity + declarative analysability", and drop "only an inspecting core makes accommodation a property relating F and S". Neither relation does that.

---

## 9. Generic mathematical classes that defeat C-3 (Q8)

Each class is stated abstractly, and none is designed around a named data model.

| Class | Statement | Effect on C-3 | Label |
|---|---|---|---|
| **D1 Dynamic-amortised observers** | S with small abstract state s, a "clock" op, and observers whose value depends on a computation of length ≫ poly(|s|) that can be advanced O(1) per op | accepted, outside 𝒞_snd: Th-S false (Y4) | Counterexample |
| **D2 Demonic unbounded nondeterminism** | ops whose outcome set is infinite or has members of unbounded description size, with the choice left to the implementation | rejected at every grade (Y17) | Counterexample |
| **D3 History-cost references** | S whose natural or best references have history-dependent, amortised or randomised costs | A6 undefined (Y2) | Counterexample |
| **D4 Domain-dependent constraints** | constraints whose truth depends on |adom| or quantifies unguardedly | frame property and LT3-3 false; Rq-CTX false (Y7) | Counterexample |
| **D5 Nested outputs** | observers returning sets of sets, or sequences of sets, with no generic key | rejected by M-out (Y18) | Counterexample |
| **D6 Write-heavy-reference functions** | f with references that write Θ(time) bits | accepted for f outside NP under the literal `wbits_R` (Y3) | Counterexample (literal reading) |
| **D7 Non-complete transition relations** | any S where some reachable state pair is not related by a single op | rejected via owner meta-ops (Y1) | Counterexample |
| **D8 Recursive invariants with deletion and negation** | invariants of the form "every x is LFP-reachable from a root" with edge deletion | grade ~n/polylog, or C_Δ unimplementable (Y15) | Informal argument |
| **D9 Undefinable equivalences (R1 C2)** | "insert if not ≡-equivalent" for ≡ not FPC-definable | **now accommodated at grade poly** through the stored order (Y6): canonical forms are computed by an Immerman–Vardi formula on the ordered representation. Non-equivalence is then PTIME-checkable, so C-3 §12's "Open" status is too pessimistic at grade poly | Informal argument (relies on Immerman–Vardi, UNVERIFIED (high)) |

---

## 10. Verdict

**C-3 is not ready to freeze.** Its architecture survives a large share of the attacks:
- core-executed programs;
- sealing;
- per-fact Π0;
- monotone `Alloc`;
- many-to-one α with factorisation;
- context-indexed A;
- A3's universal quantification over reachable states.

What fails is the definitions. As written, A is either empty (Y1) or ill-typed (Y2). The headline theorem Th-S and the CFI gap clause are false (Y4, Y6).

**Minimal blocking list (each must be resolved in the definitions, not deferred):**

1. **Y1, owner versus A2.** Choose a trust model for the owner's meta-operations: trusted owner, irrevocable self-seal, or upgrades as S-operations. State it in A2, A3 and A0 (A0 currently has to hold "no future vetoes", which only the owner can promise).
2. **Y2 + Y3, reference costs.** Define `time_R`, `wbits_R` and `space_R` on **runs**, not abstract states. Define `wbits_R` as the change to live persistent memory, not scratch writes. Fix the word size (Θ(log space)), the unit of n, and determinism of `R_S`. Until then A6-w does not close X2, and no grade is defined.
3. **Y7 + Y8, scope-locality.** Add 𝓛6 (constraint and guard meaning depends only on facts with heads in scope). Restrict program guards to `V_K` ∪ immutable data, or restate §6, LT3-1, LT3-3 and Rq-CTX conditionally. Without this the frame lemma is false for FPC itself.
4. **Y10, Ident hygiene.** The core rejects `Ident`s ∉ `Alloc` in arguments and witnesses. Liveness guards for argument Idents become an explicit accommodation obligation. Restate LT3-4.
5. **Y4 + Y5 + Y6, retract or restate Th-S and the gap clause.**
   - Th-S as stated is false. Restated relative to `R_S` it reduces to genericity plus a witness-size condition, and should be presented that way.
   - The CFI gap clause is false at grade poly because of stored orders. Either retract it, or forbid forgotten orders in M and accept the loss of C-3's own witness constructions.
   - The §11 comparison and the H-001 round-3 reading must be revised accordingly (Y21).

**Important but non-blocking (fix before Stage 2, or record as known defects):**
- Y9 consent laundering (restate §6 and bind veto scopes);
- Y12 (narrow the X8 claim);
- Y13 (a real cost budget; foreign constraints' hints);
- Y14 (`NAME` rule; grant-deletion semantics; pre- or post-state Π0 reads);
- Y15 (pick a C_Δ reading; define counting and Β charges);
- Y16 (per-head indexes in the cost model);
- Y17 (angelic versus demonic nondeterminism);
- Y18 (`nest` in M-out);
- Y19 (weak-reference spec);
- Y11 (allocation-order leak);
- Y20 (𝓛0 decidable syntax; list L-dependence of the discipline).

**Suggested Lean targets (statements only):**
- **R2-T1 (Y1).** In a model of Π0 + `invoke`, for `S_G` and any K with a seal installed by its owner, there is a reachable 3-commit run by the owner whose last step is neither a stutter nor an `S_G` transition.
- **R2-T2 (Y7).** For an FPC-style semantics with the number sort over `adom(F)`, there exist c, F and Δ with `heads Δ ∩ scope c = ∅`, `c F`, and `¬ c ((F \ del) ∪ ins)`.
- **R2-T3 (Y4).** An abstract "clocked machine" spec S_M, and a host with forgotten configuration, satisfying A2–A4 with O(1) per-op delta. Stated relative to an abstract machine step function. The complexity separation stays a cited (UNVERIFIED) side condition.
- **R2-T4 (Y17).** Under A3 + A6-w with a fixed witness-size function, `S_tk` is not accommodated.
- **R2-T5 (Y10).** Without the `Alloc` check on arguments, there is a run in which a minted "fresh" Ident already occurs in F.

---

## 11. Claim index

| Claim | Label |
|---|---|
| Y1, Y2, Y4 (both variants, with the stated complexity assumptions), Y7, Y8, Y9, Y10, Y11, Y12, Y13, Y17, Y18, Y19, Y20a | Counterexample |
| Y3 (under the literal `wbits_R` reading), Y14 (under the pre-state reading), Y6 (relies on Immerman–Vardi) | Counterexample (conditional on the stated reading or citation) |
| Y5, Y15 (readings and consequences), Y16, Y20b, Y20c, Y21, §4 failed attacks, §5.1, D8, D9 | Informal argument |
| RAM-in-L (§8.1) | Conjecture |
| All proposed repairs (trusted owner and alternatives, run-based reference costs, net-live `wbits_R`, 𝓛0, 𝓛6, the `Alloc` check, angelic/demonic split, `nest`, per-head indexes) | Hypothesis |
| Whether a scope-local, decidable-syntax 𝓛 together with Y1's repair still supports a non-tautological Th-S beyond genericity; whether C_Δ has a reading that is both implementable and non-trivial for recursion with negation | Unresolved |

**Citations** (nothing newly verified here):
- Immerman–Vardi; Cai–Fürer–Immerman; deterministic time hierarchy; PSPACE-completeness of linear-space bounded halting (padding): UNVERIFIED (high), as in the repository.
- Sleator–Tarjan splay trees; Fredman–Willard fusion trees: UNVERIFIED (high).
- Henzinger–Krinninger–Nanongkai–Saranurak 2015 (OMv conditional lower bounds for dynamic reachability): UNVERIFIED (medium).
- Near-linear total-time decremental single-source reachability (attribution to Bernstein, Probst Gutenberg and Wulff-Nilsen, around 2020): UNVERIFIED (medium).
- Bounds for incremental cycle detection: UNVERIFIED (medium).
- Trakhtenbrot: UNVERIFIED (high), as in the repository.
