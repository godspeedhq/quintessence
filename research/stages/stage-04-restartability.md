# Stage 4: Restartability of structural services over the candidate foundation

**Status:** Stage record, version 1 (2026-12-10). Agent role: **Restartability research** (one agent, single context).
**Inputs read:** `README.md`, `research/methodology.md`, `foundations/candidates/C-4.3.md` (FS-0 to FS-15, §5, §6),
`research/stages/stage-01-reduction.md` (conventions only), and `formal/lean/Quintessence/C42/Core.lean`
(the `Step`, `Steps` and `Reachable` definitions only). Sealed material was not read.
Concurrent work by other agents (persistence: `stage-02-persistence.md`, `zfs.md`, `comparative-fdb-zfs.md`;
integrity: `stage-03-integrity.md`; Lean under `Persistence/` and `C43/`) was **not** read or edited. Where this
document needs a property of the core's own durability, it states it as an assumption and defers to those documents.

**What this document is.** It asks what "independently restartable structural services" would mean on top of a
foundation like C-4.3. It separates what the candidate already guarantees as mathematics from what depends on
process isolation, supervision and implementation correctness. It proposes definitions, a service model, and Lean
proof obligations. It does **not** change C-4.3, and nothing here is evidence that any implementation is restartable.

**Independence.** The motivating philosophy ("Failure is normal. Corruption is not."; a small verified core with
restartable services above it) comes from the planned implementation, Quint. Quintessence depends on no
GodspeedOS, MISCIS or Agree component, and nothing below assumes one. Every "Quint" remark is an **[Eng]**
recommendation for that future implementation, not part of the foundation.

## 0. Claim labels

| Tag | Meaning (follows `research/methodology.md` §1) |
|---|---|
| **[Def]** | Definition |
| **[Assum]** | Assumption |
| **[IA]** | Informal argument, not machine-checked |
| **[Conj]** | Conjecture: a precise statement believed true, not proved |
| **[MC]** | Machine-checked in this repository, with file and name. Unless stated, about **Model-C4.2** (F-008), not Model-C4.3 |
| **[CEx-hand]** | Counterexample written by hand, not machine-checked |
| **[Known, VERIFIED-bib]** | Prior art whose bibliographic details (authors, title, venue, year) and abstract-level content were checked in this session against the publisher's or authors' page. The full text was **not** read, so claims about the body of the paper are labelled separately |
| **[Known, UNVERIFIED]** | Prior art from background knowledge, not checked in this session |
| **[Eng]** | Engineering recommendation for Quint |
| **[Unres]** | Open question |

---

## 1. Research question and where services sit

**Question.** Under which definitions, and with which proof obligations, can a higher-level structural service
built on the candidate foundation (a graph service, a relational service, and so on) be killed at any instant and
restarted, without corrupting its own committed structure, any other service's committed structure, or the core,
and without stopping anything else?

### 1.1 The architecture as C-4.3 makes it [Def + IA]

C-4.3 already splits a "structure" between three places. A service, for this document, is the union of the
second and third.

| Layer | What lives there in C-4.3 | Who executes it | Failure mode |
|---|---|---|---|
| **Core** | The state σ = (F, Alloc); meta-operations MO1–MO10; invocation FS-7; the L₀ evaluator with E₀; the allocator (L-17) | The core | Shared by everyone. A core failure is global by construction |
| **Extension K** (inside the core) | Heads `V_K`, sealed programs `P_K`, own constraints `C_K`, grants `G_K`, names, views (FS-10.1) | The core: sealed programs are core-executed L₀ (FS-11.2 "Executed in the core") | Cannot crash: L₀ evaluation is total and terminates (FS-4.3, FS-4.4 𝓛2). It can fail with a label, or be expensive (L-15) |
| **Service process** (outside the core) | The owner principal `p_K`'s client: the witness strategy `W_K` (FS-11.2 M-wit, "any function"), argument construction, decoders, caches, indexes held in memory, orchestration of multi-commit operations, external side effects | An ordinary process | Crashes, hangs, loops, leaks, is buggy, is compromised |

This split is the key structural fact for restartability. In C-4.3 **the part of a service that can mutate
committed structure is core-executed, total, and fixed by `OP` facts**. The part that can crash is client code that
can only *propose* commits. [IA, from FS-5, FS-7 and FS-11.2]

### 1.2 What a crash is, in the model [Def + MC]

In Model-C4.2, `Step L σ σ'` is "one admitted commit, **by any principal**, with an admissible allocator choice",
and `Reachable L σ := Steps L genesis σ` (`formal/lean/Quintessence/C42/Core.lean`, lines 702–713) [MC, definitions].
A principal's behaviour is not constrained at all: every theorem stated over `Reachable` quantifies over every
sequence of commits by every principal.

- **[Def] Crash-stop of service K.** From some point on, `p_K` issues no further commit. Any commit already
  submitted is either admitted (it appears as one `Step`) or not (it does not appear).
- **[Def] Arbitrary failure of service K.** `p_K` issues any sequence of commits whatsoever (a buggy or
  compromised service).
- **[IA] Consequence.** Both are already inside the quantification of every FS-8 invariant. A crash at any
  instant leaves a state that is a finite prefix of a run, hence `Reachable`, hence satisfies every FS-8 invariant
  that is proved for `Reachable` states. Arbitrary (Byzantine) failure of a service is also covered, because
  `Step` admits any principal's commits. The foundation's guarantees are therefore **already crash-agnostic at the
  level of committed state**, *provided the core itself is correct and durable* (assumption A-CORE, §3.4).

This is the single most important observation of the stage. It is a reading of existing definitions, not a new
result, and its strength depends entirely on A-CORE.

---

## 2. Authoritative versus derived state (question 1)

### 2.1 Definitions

Let K be a service with extension heads `V_K`. Let `R ⊆` registered heads be a set of heads it reads (its own
and possibly other services').

- **[Def] Authoritative state of K:** `F|V_K`, the committed user facts in K's heads. Only `P_K` can change it
  (Inv-SEAL), and `C_K` constrains it (Inv-CON, Inv-STATE).
- **[Def] Committed observable state for K:** `F|R`. (Clients can also read meta facts; they never read `Alloc`,
  FS-2.6.)
- **[Def] Derivation.** A *derivation* for K is a pair `(R, d)` where `d` is a total function from finite fact
  sets over `R` to some domain `D` of volatile values.
- **[Def] Derived state.** A volatile value `v` held by K's process is **derived at σ via (R, d)** iff
  `v = d(F_σ|R)`.
- **[Def] Cache.** `v` is a **valid cache** via `(R, d)` iff there is a committed state σ′ on the current run, not
  after the current state, with `v = d(F_{σ′}|R)` and a recorded marker identifying σ′ (§2.4). A valid cache may be
  stale; it is never a value that no committed state produces.
- **[Def] Volatile-only state.** Anything in K's process memory that is neither derived nor a valid cache.
- **[Def] Reconstructibility.** K is **reconstructible** via `(R, d)` iff, at every *quiescent point* (no request
  in flight inside K), the whole of K's operational memory that can influence any later output of K is a valid
  cache via `(R, d)`.

### 2.2 The rule: what a service must never hold exclusively in volatile memory [Def + IA]

A service must never hold, only in volatile memory, any information that some later output depends on and that is
**not a function of committed state**. In C-4.3 this rules out several kinds of information that are easy to hold
by accident, because the candidate deliberately discards them:

1. **History that does not factor through the fact set.** The state is a *set* of facts (FS-2.1), formulas are
   set-extensional (𝓛6′, [MC] `set_extensionality` on Model-C4.2), and a failed commit leaves no trace
   (FS-2.8). So multiplicities, arrival order, "deleted then reinserted", and the number of failed attempts are not
   recoverable from F. **[IA]** Any derived value that depends on them is not reconstructible.
2. **`Alloc`-dependent information.** Clients never read `Alloc` (FS-2.6). Knowledge of "which Idents have been
   minted but are no longer live" exists only in the core.
3. **Ident order.** No formula uses an order on Ident (𝓛1, [MC] `eval_generic`), but clients can see Ident values
   and the allocator is arbitrary (FS-0; L-11). A volatile list "in Ident order" may differ from a list "in arrival
   order", and only the former is reconstructible.
4. **Outcomes of commits whose acknowledgement was lost.** The result of an admitted invocation, including its
   minted Idents `Z` and outputs `outs`, is returned once (FS-7 step 10). It is *not* recorded unless the program
   writes it into a fact. A service that crashes after the commit is admitted but before it records `Z` has lost
   `Z`, unless `Z` is written into committed facts by the program itself.
5. **Pending intent.** A multi-step operation that is "in progress" only in the service's memory (§3).
6. **Clock readings used for decisions.** The candidate has no clock (L-13). A decision based on a clock value read
   inside the service is not reproducible on restart unless the value was passed into a commit and stored.

**[CEx-hand] C4-1 (lost history).** Service K keeps an in-memory list of entities "in the order the clients
created them", fed by acknowledgements of `create` invocations. K's heads store only `Ent(e, label)`. After a
crash, the only reconstructible orders are those definable from F (for example label order, if labels are
distinct, via the `sort` decoder). Arrival order is gone, and so is any observer behaviour that depended on it. The
fix is to make the order authoritative: the program stores a sequence number (an `Int` column, incremented
through Β₀ `+` from a counter head in the same commit). The cost is one more fact per write and a guard.

### 2.3 Is reconstructibility expressible and checkable in the candidate? [IA + Conj]

There are three levels.

| Level | Statement | Expressible in C-4.3? | Checkable? |
|---|---|---|---|
| **R-L₀** | `d` is given by a list of L₀ observer queries `Q_d` with `heads(Q_d) ⊆ R`, composed with library decoders (FS-11.2 M-obs, M-out) | Yes: these are exactly the M-obs/M-out mechanisms | **Yes, syntactically** (FS-4.2 𝓛0). By locality and set-extensionality ([MC] `query_locality`, `set_extensionalityQ`), `d` depends only on `F|R` as a set. By genericity ([MC] `evalQ_generic`), it commutes with Ident renamings, so it cannot depend on allocator choices beyond equivariance |
| **R-fun** | `d` is any computable function of `F|R` (for example a graph-layout or PageRank cache) | Only as an external obligation. The core cannot evaluate `d` | Not by the core. It is a property of the service's code. It can be tested by the "rebuild-and-compare" check of §5.3, which is evidence, not proof |
| **R-obs** | Observational: for every sequence of later requests, K started with `v` and K started with `d(F|R)` give the same responses | No. It quantifies over service behaviour, which the candidate does not model | Provable only in a service model (§7, RS-2) |

**[IA] Recommendation.** Push as much derivation as possible into level R-L₀. A service whose read paths are all
M-obs queries has **no** volatile state that matters for correctness: restart is trivial, because every answer is
recomputed by the core from committed facts. Volatile caches then become a pure performance device, and their
correctness reduces to "cache = query result at a recorded marker".

### 2.4 Markers for caches: the candidate has no commit counter [IA + Def]

A cache is useful only if the service can tell which committed state it reflects. C-4.3 exposes no commit
sequence number, version or change feed to clients (FS-2.6; there is no such fact). So:

- **[Def] Version head.** K registers a head `Ver_K(n : Int)` and installs an own transition constraint on its
  frozen heads, say `c_ver`: "if `V_K \ {Ver_K}` has any inserted or deleted fact, then `Ver_K^post` holds `n+1`
  where `Ver_K` held `n`; otherwise `Ver_K` is unchanged". In L₀ this is a constraint sentence using `h^ins`,
  `h^del`, `Ver_K`, `Ver_K^post` and Β₀ `+`, which FS-4.1 and FS-4.2 allow.
- **[IA]** For a frozen K, `c_ver` is permanent (Inv-FROZEN) and enforced on every commit that touches its scope
  (Inv-CON). Every sealed program of K must then also update `Ver_K`, or it is vetoed. So `Ver_K` is a
  core-enforced epoch for `F|V_K`, and a cache tagged with an epoch is checkable against it.
- **Limitation.** This works only for `R ⊆ V_K` (or for heads whose owners install such a counter too). A service
  deriving from another owner's heads cannot force that owner to maintain an epoch. It can only poll and diff
  (expensive), or ask the other owner to seal a counter-updating program in (FS-9.4). **[Unres]** Whether a
  core-maintained, client-readable per-head epoch should be added to the foundation is left open. Adding one would
  change FS-2.6 and so produce a new candidate under the protocol.

### 2.5 Three kinds of service state [Def]

| Kind | Where | Consistency with sources | Restart behaviour |
|---|---|---|---|
| **A: authoritative** | Facts in `V_K` | Enforced by `C_K` and `P_K` (core) | Nothing to do |
| **M: materialised derived** (for example an index head) | Facts in `V_K`, written by the service | **(M1)** maintained in the same program that changes the source, with a constraint tying them (T2-style): core-enforced, never inconsistent. **(M2)** maintained by later, separate commits: may lag, never wrong if it records the source epoch it reflects | M1: nothing. M2: resume from the recorded epoch, or rebuild |
| **V: volatile derived** | Process memory | A valid cache at a marker (§2.1) | Rebuild by `d(F|R)` |

**[IA]** "Derived indexes maintained by services" (question 4) therefore come in exactly two safe forms: **M1**
(the index is part of the authoritative structure and the core enforces it) or **M2/V** (the index is rebuildable
and carries its epoch). The unsafe form is an index that is neither enforced nor rebuildable: for example M2 without
an epoch, read as if it were current.

---

## 3. Interrupted operations (question 2)

### 3.1 Single-commit operations: nothing to recover [IA, from FS-2.8]

A commit is atomic, and a failed commit leaves the state unchanged, `Alloc` included (FS-2.8). An S-operation
accommodated under M-op is **one** invocation (FS-11.2: "multi-invocation operations" are forbidden in M). So for
every accommodated operation, a crash of the service leaves exactly one of two committed states: before, or after.
There is no partial state. This is the reason to prefer single-commit operations wherever possible.

The one remaining problem is **ambiguity**, not partial state: the service may not know which of the two
happened (the acknowledgement was lost in the crash).

**[CEx-hand] C4-2 (non-idempotent retry).** A program `create(label)` mints one Ident `z` and inserts
`Ent(z, label)`. The service submits it, the commit is admitted, and the service crashes before reading
`ok(Z, outs)`. On restart it retries. The second commit is also admitted, and there are now two entities. No
FS-8 invariant is violated, `C_K` holds, and A2 of FS-14 is satisfied by both commits (each is a valid `create`).
So **accommodation does not protect against duplicated effects**: duplication is semantically wrong but
structurally valid. Retries need an explicit deduplication protocol.

### 3.2 Idempotence keys as committed deduplication facts [Def + IA]

- **[Def] Dedup head.** K registers `Done_K(key : Str, result columns…)` in frozen mode, with an own transition
  constraint "no fact of `Done_K` is ever deleted" (`¬∃x̄. Done_K^del(x̄)`), permanent by Inv-FROZEN.
- **[Def] Keyed program.** Every non-idempotent program `o` of K takes a client-chosen key `$k : Str` as its first
  argument, has the guard `γ_dup := ¬∃ȳ. Done_K($k, ȳ)` (label `"dup"`), and inserts `Done_K($k, r̄)` in the same
  delta, where `r̄` records the result (for example the minted `z_1(…)`), because `z_j` may occur in `In` (FS-5.2(3)).
- **[IA] Exactly-once effect per key.** Take any run containing two admitted invocations of keyed programs of K
  with the same key. After the first, `Done_K(k, …)` is present (it was in Δ⁺) and is never deleted (the
  constraint). At the second, `γ_dup` is false, so the second fails with `fail("dup")` (FS-7 step 5) and the state
  is unchanged. Contradiction. So **at most one** admitted invocation per key. Combined with client retry until
  `ok` or `fail("dup")`, the effect is **exactly once** in the committed state, and the original result is
  recovered by reading `Done_K(k, ·)` with an observer.
- **Why `Str` keys, not Ident keys.** An Ident argument must already be in `Alloc` (FS-7 step 4, `forged`), so a
  client cannot invent a fresh Ident key before the first commit. A `Str` key needs no prior commit. (A minted
  Ident can serve as the operation identity *after* an intent commit, §3.3.)
- **Cost.** One extra fact per operation, which lives forever (§8, F8-5), and one guard. Under FS-12 the guard is
  a single indexed lookup, so the grade is unchanged up to constants [IA]. Note that keyed programs change the
  operation's signature, so a keyed presentation is a different presentation of S under FS-13 [IA].

### 3.3 Multi-commit operations (sagas) [Def + IA]

When one logical operation needs several commits (for example because it spans owners that will not seal a common
program, FS-9.4, L-21; or because it waits for an external event), the intermediate states are committed, visible
to every reader (L-2), and constrained like any other state. The candidate gives no isolation across commits.

- **[Def] Operation record.** K registers `Intent_K(key : Str, op : Ident, stage : Int, params…)`. The first
  commit of a saga, `begin`, is keyed (§3.2), mints `op`, and inserts `Intent_K(key, op, 0, params)`. Each later
  step `s` is a program with guard `Intent_K(·, $op, s−1, ·)` that moves the record to stage `s`, and performs its
  part of the work, *in the same commit*. The final step, or a compensation, deletes the record (or moves it to a
  terminal stage) and inserts `Done_K`.
- **[IA] Step idempotence for free.** Because each step's guard requires the *previous* stage and the step moves the
  record forward atomically with its work, re-submitting a step that was already admitted fails its guard. The
  stage field is the deduplication fact.
- **[Def] Recovery function.** `rec_K(F) := {(op, stage, params) : Intent_K(·, op, stage, params) ∈ F, stage not
  terminal}`. On restart the service evaluates `rec_K` (an L₀ observer, level R-L₀) and, for each record,
  submits the next step or its compensation.
- **[IA] Recoverability.** Every crash point leaves a reachable state (§1.2) in which each in-flight saga is
  described exactly by its `Intent_K` fact. Recovery needs no volatile information, provided every step's inputs
  are either in `params` or are functions of committed state at the time of the step.
- **Compensation.** Following Sagas (§6), a compensating step undoes a step *semantically*, not by restoring an
  earlier state. Compensations are just more keyed programs. Whether compensation is always possible is a property
  of the structure S, not of the foundation.

**[IA] A structural consequence for accommodation.** Under FS-14 A1(ii), the abstraction α must be defined on
every K-reachable state, and intermediate saga states are K-reachable. So **a structure implemented by sagas must
include its pending operations in its specification** Σ_S (for example a "pending transfer" entity), or α must map
intermediate states to some valid S-state. A saga cannot be hidden from the accommodation relation. This matches
M-op's exclusion of multi-invocation operations: the candidate accommodates sagas only as structures with explicit
pending state.

### 3.4 Relation to the candidate's atomic commit [Assum + IA]

| Situation | Who guarantees no partial state | Class |
|---|---|---|
| One invocation | The core (FS-2.8 atomicity) | Def in the spec; implemented correctly only under **A-CORE** |
| One meta-commit (several MO operations) | The core (FS-6 working copy) | Same |
| Cross-owner change, all owners sealed a common program | The core: still one commit (FS-9.4) | Same |
| Several commits | Nobody. The service protocol (§3.3) makes the partial states *described* and *recoverable*, never absent | IA, per protocol |

- **[Assum] A-CORE.** The core implements FS-2.8 under its own crashes: after a core restart, the committed state
  is the result of a prefix of the admitted commit stream, each commit wholly present or wholly absent, and every
  acknowledged commit is present. This is a persistence property. It is the subject of the concurrent persistence
  and integrity stages (stage-02, stage-03), and this document does not argue it.

---

## 4. Isolation between services (question 3)

### 4.1 What is mathematics (in the model) [MC on Model-C4.2 + IA]

Let A and B be services with extensions `K_A`, `K_B` and principals `p_A ≠ p_B`. Model a failure of B as arbitrary
behaviour of `p_B` (§1.2). Then, in the model:

| Guarantee to A | Source | Class |
|---|---|---|
| `F|V_A` changes only by invocations of programs sealed into A's heads. B cannot write A's facts except by invoking A's own programs | Inv-SEAL; `inv_seal` | MC (Model-C4.2) |
| A's state constraints hold in every reachable state, whatever B does | Inv-STATE; `inv_state` | MC (Model-C4.2) |
| If `V_A` is frozen, A's writer set and own constraints never change, even through `p_A` | Inv-FROZEN; `inv_frozen`, `frozen_writer_set_fixed` | MC (Model-C4.2) |
| B can change the outcome or cost of A's programs only through the FS-9.2 channels: changing `F|dep(o)`, seals on `W(o)`, guards meeting `W(o)`, grants of such guards | FS-9.2; `outcome_dependence` | MC (Model-C4.2, with the part-B caveats of C-4.3 §4.0) |
| A constraint by B on A's heads exists only under a grant A issued; at most one per grant; fuel-bounded; revocable in one meta-commit that no constraint can block | Inv-CONSENT, Inv-GPG, Inv-CON, MC-T7; `inv_consent`, `fuel_respected`, `sovereignty` | MC (Model-C4.2), except Inv-GPG (target only) |
| B cannot make the whole store unable to change | `no_store_wide_brick` | MC (Model-C4.2) |
| B's crash or misbehaviour cannot re-mint or resurrect Idents A holds | Inv-NOABA, Inv-NORES; `never_reminted`, `no_resurrection` | MC (Model-C4.2) |

**[IA] Summary.** In the model, **B's failure cannot corrupt A's committed structure**, where "corrupt" means
"leave A's facts in a state that A's programs and constraints do not permit". This holds against arbitrary, not
just crash-stop, failure of B. It does **not** guarantee A's liveness:

- If A *reads* B's heads (`Rd(P_A)` or `scope(C_A)` includes `V_B`), B steers A's outcomes through the first
  FS-9.2 channel. Only a **frozen-closed** A (FS-10.5) has behaviour determined by its own data (L-24).
- If A *granted* B a veto, B can block A's changes within that grant until A revokes it (L-4), when revocable.
- If A's progress needs B to act (a cross-service saga waiting on B's step), B's crash stalls A's saga. It cannot
  corrupt it: the `Intent` record stays and describes the stall.
- Any principal may invoke any program (FS-10.4, "Invoke programs: any"). Unless A's guards test `principal`, B can
  invoke A's programs with legal but unwanted arguments. The result is structurally valid. Access control is A's
  obligation (FS-13 "Principals").

### 4.2 What is not mathematics: the trust boundary [Assum + IA]

The model's guarantees transfer to Quint only if all of the following hold. Together they are the **trust boundary**.

| # | Trusted item | Why the model needs it | Restartable independently? |
|---|---|---|---|
| T1 | **Core correctness**: the implementation refines FS-2 to FS-10 (the evaluator, E₀, Β₀, MO1–MO10, allocator; L-17) | Every row of §4.1 is a theorem *about the model* | No. It is shared; its failure is global |
| T2 | **Core durability and integrity** (A-CORE, §3.4) | Atomicity across core crashes | No (core restart is global; see stage-02/03) |
| T3 | **Principal authentication** (L-13: "external authentication") | Inv-SEAL and sovereignty bind actions to `p`. If B can act as `p_A`, B *is* A in the model, and in owner mode it can reseal A's heads with anything (L-3) | Partly. The authenticator is part of the trusted base |
| T4 | **Process isolation**: no service can write core memory, the core's storage, or another service's memory except through the commit interface | Otherwise the model's `Step` relation does not describe what happened | Provided by the OS/hypervisor, outside Quintessence |
| T5 | **Resource isolation**: CPU, memory, storage and commit-queue fairness | L-1 (serial, no fairness) and L-15 (unmetered public invocation): B can make the core slow for everyone with expensive legal invocations | Not modelled at all |
| T6 | **Service-internal correctness**, *for the service's own semantic goals* | The core enforces only what `P_K` and `C_K` state. A buggy service can still commit structurally valid, semantically wrong data through its own programs | Yes: this is exactly what restart addresses, together with tighter `C_K` |

**[IA] Precise statement of the boundary.** Mathematics covers *every behaviour of every service process*, given
T1–T4. Nothing in the service layer (W_K, caches, orchestration, supervisors) is in the trusted base for
**structural integrity**. The service layer is trusted only for **its own liveness and semantic intent**. Resource
exhaustion (T5) is outside both.

**[IA] Owner mode versus frozen mode for self-corruption.** A service with owner-mode heads that is compromised or
buggy *as its owner principal* can unseal, reseal and remove its own constraints (FS-10.4), so it can corrupt its
own structure in any way, legally. In frozen mode, `P_K` and `C_K` are fixed (Inv-FROZEN), so even the owner's
buggy process can only reach states that `P_K` produces and `C_K` admits. **[Eng]** For Quint, structural services
whose integrity matters should run on frozen extensions, and upgrade by migration to a new frozen extension
(which the candidate supports only as a new installation; L-3 "Frozen mode has no code upgrade"). Separating the
*installer* credential (used once, at `regc`) from the *operator* credential the running service holds would mean
that a compromised running service cannot touch meta-facts. In C-4.3 any principal can invoke a program, so the
operator credential needs no owner rights at all.

---

## 5. Recovery without global interruption (question 4)

### 5.1 Per-service restart [IA]

Restarting service K means: stop K's process; discard its volatile state; start a fresh process that (a) reads
`rec_K(F)` and the derived state `d(F|R)` (or loads a cache and checks its epoch, §2.4), (b) completes or
compensates every pending saga, and (c) resumes serving.

- **No other service is stopped.** The core keeps admitting other principals' commits throughout. The only coupling
  is through the FS-9.2 channels: services that read `V_K` see no changes while K is down (K's heads change only
  via `P_K`, and invocations of `P_K` by others still work, because programs are core-executed).
- **An important consequence of core execution:** because K's *writes* are core-executed sealed programs that any
  principal may invoke, **K's structure stays writable while K's process is down**, by other clients invoking
  `P_K` directly with their own witnesses. Only operations that need `W_K` computed by K's process, or K's
  orchestration, stop. Whether that is desirable is a design choice: it is availability, but it also means "K is
  down" does not freeze K's data. A service that needs to be the only writer must guard on `principal`.
- **Invariants across restart.** Committed invariants (`C_K`, Inv-*) are core-enforced at every commit, so no crash
  point of K's process can leave them violated (§1.2). There is nothing to "repair" in committed state after a
  service crash. Restart repairs only volatile state, which by §2 is reconstructible by definition.

### 5.2 Derived indexes [IA]

- **M1 (enforced index):** survives restart unchanged and is never inconsistent; the cost is paid on every write
  (F-005: guard/constraint duplication about 2× on `move`, L-16).
- **M2 (lagging materialised index):** carries `Ver` of the source; on restart, resume maintenance from its
  recorded epoch. Without a change feed (§2.4), "resume" means diffing or full rebuild.
- **V (volatile index):** rebuild from `d(F|R)`. The rebuild is a stop-the-service cost for K only.

### 5.3 Snapshot reads for rebuild [IA + Unres]

A rebuild that issues several observer queries reads several states unless the implementation provides a
consistent snapshot. Each L₀ query reads one state (FS-11.2 M-obs, "current state"), and its output is one
relation, so a multi-head rebuild cannot generally be expressed as one query. Without a snapshot, the rebuilt value
may equal `d` of **no** committed state. **[Eng]** Quint needs a read-at-epoch (snapshot) interface for services,
or rebuilds must be checked by comparing epochs before and after (retry if changed). **[Unres]** Whether the
foundation itself should specify multi-query snapshot reads (it currently specifies only single observer
evaluations against the current state).

**[Eng] Rebuild-and-compare.** In tests and periodically in production, compute `d(F|R)` from a snapshot and
compare with the live cache at the same epoch. A mismatch is a service bug (non-reconstructible state); it is
detectable without the core understanding `d`.

---

## 6. Supervision semantics (question 5)

### 6.1 What the core can and cannot see [IA]

- **The core sees only admitted commits.** A failed commit leaves no trace (FS-2.8), and a crash in a service's
  process before it submits anything is invisible to the core. So the core **cannot** count failures, crashes or
  retries by itself without changing FS-2.8 (which would be a new candidate).
- **The core has no clock** (L-13). Restart *intensity per time window* (the OTP notion, §6.3) cannot be a core
  rule. Counts can be; rates need a clock value supplied as an argument, which is then an input recorded in a fact.
- **The core does not need to understand the domain** to support supervision. Everything below is expressible as
  ordinary heads, programs and constraints of a generic "supervision" extension, or of the service itself.

### 6.2 Poison operations [Def + IA]

- **[Def] Poison operation.** A request `k` such that every attempt by K's process to handle `k` crashes the
  process before K submits the commit for `k`.
- **[IA] Detection requires recording the attempt first.** K registers `Attempt_K(key : Str, n : Int)` with a
  keyed program `attempt(k)` that inserts `Attempt_K(k, 1)` or replaces `(k, n)` by `(k, n+1)`, with the guard
  `n < N_max`. **Protocol obligation:** K commits `attempt(k)` *before* doing any work on `k` that might crash.
- **[IA] Bound.** In any run, the number of admitted `attempt(k)` commits is at most `N_max`. If K's process
  follows the protocol, the number of crashes while handling `k` is at most `N_max`. After that, `attempt(k)` fails
  with its guard label, and K moves `k` to a quarantine (dead-letter) head with a separate keyed program, and
  skips it. Operators inspect quarantined keys. The core understood nothing about `k`.
- **Where this fails.** If the crash happens while K is *choosing* which request to handle (before the key is
  known), or while reading or rebuilding state (§5.3), no attempt is recorded. Restart then crash-loops without
  bound. This is the case that only an external supervisor's rate limit can stop (§6.3).
- **Poison inside the core does not exist as a crash.** A program is total L₀ evaluation; the worst a request can do
  inside the core is be expensive (L-15) or fail with a label. **[IA]** A "poison commit" for the core is a
  resource attack (T5), not a crash. (A core *implementation* bug triggered by a particular commit is a T1 failure,
  and is global.)

### 6.3 Restart policy and crash loops [Eng]

- A supervisor for Quint services, in the style of OTP (§7), restarts K's process on exit; uses a restart budget
  (at most `MaxR` restarts in `MaxT` seconds, then escalate); and escalates by stopping K's subtree. It needs a
  clock and process control. It is **outside** the verified core, and it is not trusted for structural integrity
  (§4.2). It *is* trusted for liveness.
- Because committed state is always consistent (§1.2), restart is always *safe*. The supervisor's only question is
  whether it is *useful*. Escalation should end in "K is stopped and its pending sagas are reported", never in any
  write to K's facts by the supervisor.
- **[Eng]** The supervisor should record restarts and quarantines in a committed supervision head (by a keyed
  program, with the clock reading passed as an `Int` argument) so that crash history survives a supervisor restart
  too. The supervisor is then restartable by the same rules.

---

## 7. Prior art (question 6)

| Work | What it contributes here | Status |
|---|---|---|
| J. Armstrong, *Making reliable distributed systems in the presence of software errors*, PhD thesis, KTH (Royal Institute of Technology), Stockholm, 2003 (SICS Dissertation Series 34). | Builds reliable systems from programs that may contain errors, structured as isolated communicating processes; "let it crash" with supervision hierarchies | Bibliographic details and abstract: **VERIFIED-bib**. "Let it crash" as the thesis's own phrase, and its exact treatment of supervision trees: **UNVERIFIED** (full text not read) |
| Erlang/OTP `supervisor` behaviour (OTP documentation, Design Principles, "Supervisor Behaviour"; `supervisor` module) | Restart strategies (`one_for_one` default: only the crashed child restarts), restart intensity `MaxR` within period `MaxT` seconds, after which the supervisor terminates its children and itself; the documentation warns that high intensity with a short period can cause endless restart loops | **VERIFIED-bib** (documentation pages located; defaults intensity 1, period 5 as reported for current releases; not checked across all OTP versions) |
| G. Candea, A. Fox, "Crash-Only Software", HotOS IX, Lihue, Hawaii, May 2003 | Crash is the only way to stop, recovery the only way to start; crash safety plus fast recovery | **VERIFIED-bib** |
| G. Candea, S. Kawamoto, Y. Fujiki, G. Friedman, A. Fox, "Microreboot — A Technique for Cheap Recovery", OSDI 2004, pp. 31–44 (arXiv cs/0406005) | Separating process recovery from data recovery enables fine-grained component reboots; evaluated on an Internet auction system on an application server; about an order of magnitude faster recovery and less lost work than full reboots | **VERIFIED-bib** (abstract-level). Mechanism details (e.g. state kept in external stores): **UNVERIFIED** |
| J. N. Herder, H. Bos, B. Gras, P. Homburg, A. S. Tanenbaum, "Failure Resilience for Device Drivers", DSN 2007 (Edinburgh) | MINIX 3's reincarnation server monitors user-mode drivers and replaces a failed one with a fresh copy | **VERIFIED-bib** (via the VU research portal and the authors' talk slides). Periodic-ping heartbeat detail: secondary source only, **UNVERIFIED** |
| G. Klein et al., "seL4: Formal Verification of an OS Kernel", SOSP 2009, pp. 207–220 | Machine-checked (Isabelle/HOL) functional correctness of a small kernel, from abstract specification to C. The authors state that functional correctness alone does not establish every security property | **VERIFIED-bib**. Claims about seL4-based *systems* with restartable user-level components (e.g. CAmkES, Genode): **UNVERIFIED** |
| H. Garcia-Molina, K. Salem, "Sagas", SIGMOD 1987, pp. 249–259 | A long-lived transaction as a sequence of transactions; either all complete or compensating transactions amend a partial execution; compensation is semantic, not state restoration | **VERIFIED-bib** (abstract and secondary summaries) |
| M. Fowler, "Event Sourcing", martinfowler.com/eaaDev/EventSourcing.html (commonly dated 2005) | All changes stored as a sequence of events; state as a function of the event log | Page **VERIFIED-bib**; the 2005 date rests on secondary citations, **UNVERIFIED** |
| G. Young, "CQRS Documents" (2010) | Separate write model and read models; read models are derived | **UNVERIFIED** (only secondary listings found) |
| P. Helland, "Idempotence Is Not a Medical Condition", ACM Queue 2012; "Life beyond Distributed Transactions: an Apostate's Opinion", CIDR 2007 | Retried messages require idempotent processing; scale-out applications without distributed transactions | Existence and venues **VERIFIED-bib**; contents beyond abstracts **UNVERIFIED** |
| Exactly-once delivery to an external system that does not deduplicate is impossible without an atomic commit spanning both (folklore; related to the two-generals problem) | §8, F8-2 | **UNVERIFIED** (folklore; no primary source checked) |

**[IA] How the candidate relates.**

- *Crash-only software* asks for crash safety plus fast recovery. C-4.3 gives crash safety of committed state
  structurally (§1.2, under A-CORE), and makes services' recovery a matter of rebuilding volatile state (§2).
- *Microreboot*'s precondition, separating process recovery from data recovery, is exactly the core/service split of
  §1.1: data lives in the core; services hold only derived state.
- *OTP / MINIX 3* supervision is the model for §6.3. Neither offers structural integrity under arbitrary failure of
  a component's writes. Here that comes from sealing and core-executed programs, which is a stronger separation than
  process isolation alone, and it is the part that is provable.
- *Event sourcing* differs in an important way. C-4.3 stores a **set of facts, not a log** (FS-2.1), and failed
  commits leave no trace. Derived state is a function of the current state, not of history (§2.2). A service that
  needs history must make it authoritative (C4-1).
- *Sagas* are §3.3. The difference is that in the candidate, saga state is ordinary constrained structure visible to
  everyone, and accommodation forces it into the specification (§3.3, last paragraph).
- *seL4* is the precedent for "small verified core; untrusted, restartable components above it". The analogy is
  limited: seL4 verifies an implementation; Quintessence verifies only a model (README, "Mathematical verification").

---

## 8. Proof obligations (question 7)

All statements are **[Conj]** targets. None is proved. "Model" means Model-C4.2 (committed) or Model-C4.3 (in
progress by another agent; not read). Names are proposals.

### 8.1 Obligations about the existing core model

- **RS-0 (prefix closure).** `Reachable L σ → Step L σ σ' → Reachable L σ'`, and every prefix of a run from genesis
  ends in a reachable state. *Trivial from the definitions* [IA]; worth stating so that later service theorems can
  cite it.
- **RS-1 (crash consistency of committed state).** For every service behaviour (any sequence of commits by any
  principals) and every crash point, the committed state σ satisfies `Reachable L σ`, and therefore every FS-8
  invariant proved for reachable states. In Lean: a corollary of RS-0 and the existing `inv_*` theorems.
  *Mostly already established*; it adds no new mathematics, only the reading of §1.2.
- **RS-1′ (no third-party effect of a crash).** For any two runs that differ only in that principal `p_B` stops
  after some prefix, the states agree on every `V_A` with `A` frozen-closed and `p_A ≠ p_B`, up to commits of
  `P_A` that `p_B` would have invoked. Statement needs care; target: a corollary of `inv_seal` and
  `outcome_dependence`.

### 8.2 Obligations about service patterns (need only the core model plus a template)

- **RS-3 (dedup).** For the keyed-program template of §3.2: in every reachable state and every run, at most one
  admitted invocation per key; a re-invocation with a present key fails with label `"dup"` and leaves σ unchanged;
  and `Done_K(k, r̄)` determines the first invocation's result `r̄`. Needs: the no-deletion transition constraint,
  Inv-CON, Inv-FROZEN.
- **RS-4 (saga recoverability).** For the intent template of §3.3: in every reachable state, every saga with a
  committed `begin` is either terminal (`Done_K` present) or described by exactly one `Intent_K` fact; the step for
  stage `s` is admitted at most once per `op`; `rec_K` is an L₀ query.
- **RS-5 (attempt bound).** For the attempt template of §6.2: the number of admitted `attempt(k)` in any run is at
  most `N_max`.
- **RS-6 (epoch).** For `c_ver` of §2.4 on a frozen K: on every admitted commit, `Ver_K` increases by exactly one
  iff `F|(V_K \ {Ver_K})` changes; so `Ver_K` is injective on the sequence of distinct states of `F|V_K` along any
  run.

### 8.3 Obligations needing a service model (new definitions)

- **[Def] Service model.** A service is a tuple `(Vol, init, handle, rebuild)` where `Vol` is its volatile state
  space, `handle : Req × σ × Vol → (Commit option) × Resp × Vol` is a function (deterministic given its inputs,
  including any clock value or nonce, which are explicit inputs), and `rebuild : F → Vol`. A *system run*
  interleaves core `Step`s by any principals, service request handling, commit results (admitted, failed, or lost),
  and `crash` events that set `Vol := ⊥` and drop in-flight requests; `restart` sets `Vol := rebuild(F)`.
- **RS-2 (restart equivalence).** If the service maintains the invariant `vol = rebuild(F|R)` at every quiescent
  point, and `handle` reads only `(req, F|R, vol)`, then for every system run with a crash and restart at a
  quiescent point, the restarted service and the uncrashed service produce the same responses and the same commits
  on every later request sequence (bisimilarity of the two system states, relative to the same core run).
  *This is the "restarting from committed state yields an observationally equivalent service" target.*
- **RS-2′ (non-quiescent crash).** For a crash with requests in flight: every in-flight request whose commits are
  keyed (RS-3) or intent-recorded (RS-4) is, after restart and client retry, completed exactly once in committed
  state, or reported as quarantined (RS-5). Requests without keys may be duplicated (C4-2): the theorem must state
  its keyed-only hypothesis.
- **RS-7 (cross-service isolation under arbitrary failure).** For services A and B as in §4.1, with A
  frozen-closed and `p_B` arbitrary: A's committed structure is the same function of A's own invocations as in a
  run where B never acted, except for invocations of `P_A` *by* `p_B` (which A's guards may forbid). Needs FS-9.2
  in the frozen-closed case.

### 8.4 What none of these can say [IA]

Each RS target is about the model. None says that Quint's core refines the model (T1), that storage is atomic and
durable (T2), that authentication is sound (T3), or that processes are isolated (T4). Those need separate
arguments, in line with the README's rule that a Lean proof is not evidence about an implementation.

---

## 9. Adversarial self-check (question 8)

Ways the restartability guarantee fails. Each says whether the failure is in the model or outside it.

| # | Failure | Mechanism | In model? | Mitigation | Class |
|---|---|---|---|---|---|
| F8-1 | **Non-deterministic derived state** | `d` depends on allocator choices (Ident values or order; L-11), hash iteration order, thread interleaving, or floating point. Rebuild gives a different value than incremental maintenance | No (service code) | Derive with L₀ (genericity, set-extensionality); make orders authoritative (C4-1); rebuild-and-compare (§5.3) | IA |
| F8-2 | **External side effects** (email, payment, call to another system) | The core cannot make an effect outside it atomic with a commit. Recording intent then acting gives at-least-once; acting then recording gives at-most-once | Outside | Outbox: commit `Intent` with key, perform effect with the key passed to the external system, which must dedupe; otherwise accept at-least-once | IA; folklore UNVERIFIED |
| F8-3 | **Clock dependence** | No clock (L-13). Timeouts, leases, TTLs and rate limits read a clock in the service. A restart re-reads a later clock and decides differently | Partly: the decision is outside, the recorded value is inside | Pass clock readings as `Int` arguments and store them in the fact that records the decision; never re-derive a recorded decision on restart | IA |
| F8-4 | **Resource exhaustion of the core** | Unmetered public invocation (L-15); step 9 evaluates every triggered guard (L-41); any service can slow every service | Outside (T5) | Quotas and admission control in the Quint core implementation; not a foundation property | IA |
| F8-5 | **Unbounded dedup/attempt/intent facts** | `Done_K` is never deleted (RS-3's hypothesis). Deleting old keys reopens duplicate risk, and a retention window needs a clock | In model | Bounded key spaces; client-side key retention contracts; or epoch-scoped keys (keys include `Ver`) so that an old key is structurally unusable | IA |
| F8-6 | **Poison before the key is known** | Crash in request selection, decoding, or rebuild (§6.2) | Outside | External supervisor rate limit (§6.3); quarantine the *input source position* if it is committed | IA |
| F8-7 | **Rebuild that is itself a poison** | `rebuild(F)` crashes on some committed state (e.g. an L₀ observer that is legal but too expensive for the service's memory) | Outside | Bound rebuild work by E₀ charges (core-computable); supervisor escalation | IA |
| F8-8 | **Inconsistent rebuild snapshot** | Multi-query rebuild across concurrent commits (§5.3) | Outside the spec (no snapshot interface) | Read-at-epoch interface, or epoch-check-and-retry | IA + Unres |
| F8-9 | **Semantically wrong but structurally valid writes** | A buggy service invokes its own programs with wrong arguments; the core admits them | In model, by design | Stronger `C_K`; frozen mode; separating installer and operator credentials (§4.2). Restart does not undo committed mistakes; compensation does | IA |
| F8-10 | **Owner-mode self-corruption** | A compromised owner process reseals its heads with arbitrary programs (L-3) | In model, by design | Frozen mode for integrity-critical services | IA |
| F8-11 | **Writes continue while the service is down** | Any principal may invoke `P_K` (FS-10.4). A "rebuild at epoch e" can be overtaken before the service resumes | In model | Expected behaviour; caches carry epochs (§2.4); services needing exclusive writes guard on `principal` | IA |
| F8-12 | **Hidden cross-service dependency** | A reads B's owner-mode heads (not frozen-closed): B's misbehaviour legally changes A's outcomes (FS-9.2 first channel; L-24) | In model | Treat `dep(o)` as a declared dependency graph; supervision should restart along it, OTP `rest_for_one` style [Eng] | IA |
| F8-13 | **The core is the single point of global failure** | T1/T2: any core bug or storage fault is global, and "recovery without global interruption" holds for services only | Outside | Minimise core (L-17); integrity and persistence stages | IA |
| F8-14 | **Model gap: lost acknowledgement is not modelled** | The core model returns results directly; there is no "admitted but unacknowledged" state. RS-2′ needs a system model that has one (§8.3) | Model gap | Add it to the service model, not the core | IA |
| F8-15 | **Stale Ident handles across restart** | A cache holds an Ident whose entity was deleted while the service was down. No ABA risk (Inv-NOABA, Inv-NORES), so the handle is merely dangling, never wrong | In model: safe | Revalidate handles against F on use | MC-backed (Model-C4.2) |

**[IA] Net assessment of the guarantee.** "Failure is normal. Corruption is not." splits cleanly:

- *Corruption of committed structure* by any service failure, including Byzantine behaviour, is excluded **in the
  model**, by results that are already machine-checked on Model-C4.2 (sealing, constraints, frozen
  non-interference, consent, sovereignty, no store-wide brick, identity). This transfers to Quint only across the
  trust boundary T1–T4.
- *Corruption of a service's own meaning* (duplicates, lost results, history-dependent caches, wrong but valid
  writes) is **not** excluded by the foundation. It is excluded by service discipline: keys, intents, attempts,
  epochs, L₀-defined derivations. Those disciplines are expressible in the candidate without changing it, and
  their key properties (RS-3 to RS-6) are provable from the core model plus a template.
- *Liveness* (no crash loops, no stalls, no starvation) is not guaranteed by the foundation and cannot be without a
  clock and resource model; it belongs to the supervisor and the core implementation.

---

## 10. Findings, open questions, and criteria for proceeding

### 10.1 Findings (all [IA] unless marked)

1. **S4-1.** In C-4.3, every service failure, crash-stop or arbitrary, is already within the quantification of the
   FS-8 invariants, because `Step` admits commits by any principal ([MC] definition, Model-C4.2). Committed state
   after any service crash is reachable and satisfies every invariant proved for reachable states. The guarantee is
   conditional on A-CORE.
2. **S4-2.** Reconstructibility is checkable syntactically when the derivation is L₀ (level R-L₀) and is otherwise
   a service obligation. The candidate discards history (set state, untraced failures, hidden `Alloc`), so
   history-dependent volatile state is never reconstructible (C4-1).
3. **S4-3.** Single-commit operations have no partial states; their only recovery problem is acknowledgement
   ambiguity, which accommodation does not address (C4-2). Committed dedup facts with a frozen no-deletion
   constraint give exactly-once committed effects per key, without any foundation change.
4. **S4-4.** Multi-commit operations must appear in the structure's specification as pending state, because A1
   requires α on every K-reachable state.
5. **S4-5.** The trust boundary for structural integrity is T1–T4 (core correctness, core durability,
   authentication, process isolation). Supervisors, caches and orchestration are outside it. Resource isolation (T5)
   is outside both the model and the boundary.
6. **S4-6.** Because programs are core-executed and invocable by anyone, a service's structure remains writable
   while its process is down. This is availability, and it is also a design hazard (F8-11).

### 10.2 Open questions [Unres]

- U4-1. Should the foundation expose a per-head epoch or change feed (§2.4)? That changes FS-2.6 and yields a new
  candidate.
- U4-2. Should it specify multi-query snapshot reads (§5.3)?
- U4-3. Is there a useful notion of "service" inside FS-14 (an accommodation grade that includes restart
  equivalence), or should restartability stay a separate layer?
- U4-4. Can the dedup and intent patterns be packaged as *generic*, domain-independent extensions that any
  structure composes with (FS-9.6), with the composition proved once?
- U4-5. How does A-CORE interact with the concurrent persistence and integrity results (stage-02, stage-03)?

### 10.3 Criteria for proceeding

- State RS-0 and RS-1 in Lean over the current core model (cheap; mostly corollaries).
- Prove RS-3 and RS-6 for concrete templates in the core model (they need only existing invariants plus constraint
  evaluation on small formulas).
- Define the service model of §8.3 and prove RS-2 in it, with the keyed-only hypothesis made explicit for RS-2′.
- Have an independent reviewer try to break S4-1 and the trust-boundary table, especially T3 (authentication) and
  F8-11.
