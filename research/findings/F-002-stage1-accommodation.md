# F-002: Stage-1 accommodation `Acc F M Γ S`: definition, non-vacuity, soundness, composition, context

**Classification:** Definitions + machine-checked theorems. Interpretations are labelled **Informal argument**; open items are labelled **Conjecture** or **Unresolved**.
**Date:** 2026-12-10
**Lean:** `formal/lean/Quintessence/Stage1/` (Lean 4.36.0, core only, no Mathlib)
**Build:** `lake build` succeeds. `lake env lean Audit.lean` output is reproduced in §3. No Stage-1 file contains `sorry`, `admit` or a user `axiom`.
**Inputs:** F-001, RESEARCH.md (Stage 1, direction log), R1 (X2, X3, X7, X8, §2.4), stage-01 reduction §4.3–4.4 and §6. Sealed material was not read.

## 0. Summary

**Headline (Informal argument, backed by the theorems in §2):** with any definition of this shape, F-001's vacuity cannot be removed by restricting the *mechanisms* alone. Blob still satisfies the definition (`blob_admitted`). What the definition does achieve is this:

- It makes the vacuity a property of the **foundation's primitive set**, which can be stated exactly. For restricted Blob and the counter, the exact condition is `blobP_counter_iff`.
- It makes the vacuity a property of **one named mechanism**, the data-dependent continuation `read` (R1-X2). Allowing `read` brings it back (`client_read_accommodates`). Forbidding it gives real exclusions (`oblivious_excludes_counter`).
- It makes accommodation **context-indexed**. The condition for adding a guard is exact (`Simulates.extend_iff`), and R1-X7 and R1-X8 instances are machine-checked.
- It **composes vertically** in the empty context, staying within explicit cost bounds (`Acc.comp_bounded`).

## 1. Definitions [Definition]

All of these are in `Stage1/Program.lean` and `Stage1/Accommodation.lean`.

| Name | Meaning |
|---|---|
| Foundation `F : Spec` | `F.Op` are the designated **primitive operations**. `F.Obs` are the **primitive observations**. |
| `Prog F` | Finite program trees with these nodes: `skip`; `abort`; `act p k` (run primitive `p`); `test qs c kt kf` (observe the primitive list `qs` and branch on **one bit** `c : List Out → Bool`); `read qs f` (observe `qs`, then continue with an **arbitrary** program `f outs`, the formal client-side τ of R1-X2). |
| `Prog.exec` | Core-executed, deterministic, **atomic** semantics: any failing primitive or `abort` fails the whole program and commits nothing. |
| `Prog.NoRead`, `depth`, `Width`, `Bounded k` | `NoRead`: the program has no `read` node. `depth`: worst-case number of primitive actions plus tests on any path. `Width`: the maximum number of observations per test. `Bounded k := NoRead ∧ depth ≤ k ∧ Width k`. |
| `Guard F := F.State → F.State → Bool`, `Ctx F := List (Guard F)` | The installed context: guards (transition predicates on pre/post state) placed by *other* extensions. State invariants are the special case that ignores `pre`. |
| `execIn Γ p t` | Run `p` atomically, then commit only if **every** guard in `Γ` accepts `(t, t')`. Guards are checked once per translated source operation, that is, once per commit. |
| `Mech F` | Permitted mechanisms, given as three predicates: `progOK` (programs), `obsOK` (observation lists) and `decOK` (decoders). |
| `Mech.bounded F k` | Programs must be `Bounded k`. At most `k` primitive observations per source observation. Any decoder. |
| `Mech.readFree F` | Any read-free program. Any observation list or decoder. |
| `Mech.client F` | Everything, including `read`. |
| `Translation F S` | `opMap : S.Op → Prog F`, `obsMap : S.Obs → List F.Obs`, `dec : S.Obs → List F.Out → S.Out`. |
| `Admits M tr` | Every `opMap o`, `obsMap q` and `dec q` is permitted by `M`. |
| `Simulates F Γ S tr R` | `Accommodation₀`'s four clauses (init, failure agreement, step preservation, decoded observation agreement), taken against `execIn Γ`. |
| **`Acc F M Γ S`** | `tr`, `R`, `Admits M tr`, `Simulates F Γ S tr R`. This is a structure (data). "S is accommodated" means `Nonempty (Acc F M Γ S)`. |
| `ProgHost F Γ Tag` | The host viewed as a `Spec` whose operations are programs executed by `execIn Γ`. Observations carry an inert tag so that decoders can depend on the source query. |

### Recorded design choices and alternatives

| Choice | Taken | Alternatives considered | Reason / consequence |
|---|---|---|---|
| Where primitives live | In `F` (its `Op` and `Obs`) | A primitive whitelist inside `M` | Equivalent in expressive power: `M.progOK` can restrict primitives. Keeping them in `F` makes "Blob's vacuity is a property of its primitive set" a statement about `F`. |
| Program language | Decision trees with 1-bit tests, plus an optional `read` | Straight-line lists only; tests comparing with constants; full data flow (registers, arithmetic) | Straight-line programs cannot express `delete`-fails-if-absent without a host-side primitive. Full data flow is the R1-X2 hazard. `read` is kept in the syntax so that its effect can be measured (§2.4). |
| Test predicates | Arbitrary `List Out → Bool` | Equality with constants; a decidable or syntactic predicate class | Gives finite branching and a fixed number of bits per test, but a test may decide an *uncomputable* property of the observations. **Open** (§5). |
| Decoders | Arbitrary function, gated by `decOK` | Projections only; decoders definable in a fixed logic | Every instance here uses `decOK := True`. The non-vacuity theorems hold **even with arbitrary decoders**, which makes them stronger. The positive result for Blob uses that freedom. |
| Cost | Path depth plus observation width | Tree size; bit-level locality L (R1 §2.4) | Depth composes additively under `seq` and multiplicatively under `subst`. Size can blow up exponentially under `seq`. Bit-level cost is **not** modelled. |
| Representation | Relation `R` (many-to-many) | Abstraction function `α` | Same as `Accommodation₀`. Lets history-dependent encodings pass (R1-X4). |
| Context | Commit-time transition guards | Per-primitive checking; guards that observe through other extensions' decoders; concurrent writers | Simplest model in which R1-X7 and R1-X8 can be stated. Other extensions' *writes* (interleaving) are **not** modelled. |
| Composition | Vertical, empty contexts | Horizontal (two structures sharing `F`); per-level contexts | See §2.5 and §5. |

## 2. Theorems (all machine-checked unless labelled otherwise)

### 2.1 Required result 1: non-vacuity, and exactly where Blob goes (`Stage1/NonVacuity.lean`)

| Theorem | Statement | What it does **not** establish |
|---|---|---|
| `blob_admitted` | For **every** `S`: `Acc (Blob S.State S.Out S.init) (Mech.bounded _ 1) [] S`. The definition admits the F-001 host even under the tightest cost class. | Says nothing good about Blob. It shows that mechanism restrictions alone cannot exclude it. |
| `counter_needs_orbit` | For any `F`, `M` and `Γ`: if `Nonempty (Acc F M Γ Counter)`, then some program `p` with `M.progOK p` has a total, injective orbit from `F.init` under `execIn Γ`. (`Counter`: `incr`, `get` on `Nat`.) | Covers only the counter. It does not give a general F-independent class. |
| `oblivious_excludes_counter` | Suppose every primitive of `F` is **oblivious**, meaning `F.step t p = some t' → t' = c p`, and `M` permits only read-free programs. Then **no** translation, representation, decoder or context gives `Acc F M Γ Counter`. | Only covers oblivious (constant-write) foundations and one structure. It does not exclude large-atom encodings over foundations that have arithmetic primitives (R1-X3). |
| `constReg_excludes_counter`, `constReg_bounded_excludes_counter` | Instance: the register host `ConstReg` (primitives `set c`) does not accommodate `Counter` under `readFree` or under any `bounded k`, in any context. | — |
| `blobP_counter_iff` | Let `BlobP P` be Blob over `Nat` with primitives restricted to predicate `P` and observations unrestricted. Under `Mech.readFree` with an empty context: `Nonempty (Acc (BlobP P) _ [] Counter) ↔ ∃ p, p.NoRead ∧ InjOrbit [] p`. **This is the precise exclusion condition for Blob on this structure.** | The `←` direction uses Blob's *unrestricted observations*: the decoder reads a classical orbit index (`Classical.choice`). With restricted observations the condition is necessary (`counter_needs_orbit`) but not shown to be sufficient. It covers one structure only. |
| `blobP_const_excluded` | `BlobP ConstFn` (constant functions only) is excluded in every context. | — |
| `blobP_succ_admitted` | If `P` contains the successor function, the counter is admitted. | — |

**Reading [Informal argument].** F-001 is relocated, not refuted. A foundation that includes the target structure's own step functions among its primitives trivially accommodates it. Under `Acc`, the work of a universality claim moves to two places:

- (i) fixing `F`'s primitive set *before* choosing `S`;
- (ii) forbidding `read`-style continuations, or bounding what they can compute.

Both are now explicit hypotheses rather than hidden ones.

### 2.2 R1-X2 formalised (`Stage1/NonVacuity.lean`)

| Theorem | Statement | Does not establish |
|---|---|---|
| `client_read_accommodates` | For **every** `f : Nat → Nat`, computable or not, the constant-write register `ConstReg` accommodates `RegF f` (`v := f v`) under `Mech.client`. | — |
| `client_read_counter` | The case `f = succ`. Compare it with `constReg_excludes_counter`: the same `F`, structure and context, and only `M` differs. | — |

This makes "read-freeness is load-bearing" a theorem. It matches stage-01 §4.3: vacuity is "explicit and opt-out, per operation".

### 2.3 Required result 2: soundness (`Stage1/Accommodation.lean`)

| Theorem | Statement |
|---|---|
| `Acc.toAcc0` | Every `Acc F M Γ S` yields an `Accommodation₀ S (ProgHost F Γ S.Obs)`. |
| `Acc.observe_after_run` | Derived from `Accommodation₀.observe_after_run`. If an `S` run succeeds, the translated programs, each executed as one guarded commit, succeed, and every decoded observation equals the `S`-observation. |
| `Acc.run_fail_iff` | Translated runs fail exactly when source runs fail. |
| `Acc.op_realised` | No hidden power on the operation side. Every successful `S` step from a related state is realised by the permitted program `tr.opMap o`, executed by the core over `F`'s primitives and accepted by all guards in `Γ`. |

Does not establish: invariant transfer (`S.inv` versus `F.inv`), cost preservation along *runs* (only per-operation bounds), or anything about concurrency.

### 2.4 Required result 4: context sensitivity (`Stage1/Context.lean`, `Stage1/KV.lean`)

| Theorem | Statement | Does not establish |
|---|---|---|
| `Simulates.extend_iff` | Assume `Simulates F Γ S tr R`. Then `Simulates F (g :: Γ) S tr R ↔ NoVeto Γ tr R g`, where `NoVeto` says that `g` accepts every commit the simulation performs from a related state for a successful source step. **This is the exact monotonicity condition** for a fixed translation and representation. | `NoVeto` is semantic: it refers to `R` and the translation. No syntactic or footprint criterion (R1's "no veto over `V_K`") is proved sufficient. That remains **Unresolved**. |
| `Acc.extend` | `Acc F M Γ S` and `NoVeto` give `Acc F M (g :: Γ) S`. | — |
| `kv_x7_guard_breaks` | **R1-X7 instance.** `kvTr` simulates `KVMap` on `KVHost` with an empty context (`kv_sim`). After installing `protectKey k0` ("once present, `k0` is never erased"), the *same* translation is a simulation for **no** representation relation `R`. | Does not show that *every* translation fails in that context. A translation could store keys elsewhere and avoid the guard. That is why the result is stated per translation (`kv_x7_no_acc_same_translation`). |
| `rejectAll_destroys` | **R1-X8 shape.** Suppose every commit is rejected by some guard in `Γ`. Then no `S` that has a successful operation from `S.init` is accommodated in `Γ`, by any translation, representation or mechanisms. | — |
| `evenOdd_destroys` | Instance: two guards, each satisfiable on its own, that are jointly unsatisfiable (`b` and `¬b` of one observation in the post-state). | Does not model installation-time checking or guard removal (R1-X8 repairs a–c). |

Not proved: removing a guard can also break accommodation, when the host relied on a guard to produce a failure that `S` requires. **Informal argument**; it is easy to construct but was not formalised.

### 2.5 Required result 3: composition (`Stage1/Composition.lean`)

| Theorem | Statement | Side conditions (explicit) |
|---|---|---|
| `subst_exec` | A program over `S`'s primitives, compiled with `Translation.subst`, simulates the source program from related states (`OptRel`). | `A` must be in the empty context. |
| `Simulates.comp` | If `S` on `F` and `U` on `S` (with `S` used as a foundation) are simulations, the composite translation simulates `U` on `F` with `R := ∃ s, RB u s ∧ RA s t`. | Both are in the empty context. |
| `Acc.comp` | Generic closure. | `hC : Admits MC (A.tr.compose B.tr)`, i.e. the target mechanism class must contain the composite. |
| `Acc.comp_bounded` | `Acc F (bounded ka) [] S` and `Acc S (bounded kb) [] U` give `Acc F (bounded (kb*ka)) [] U`. | `1 ≤ ka` and `1 ≤ kb`. Cost **multiplies**. |

Does not establish:

- **Composition with contexts.** The composite commits once per `U`-operation, whereas `S`-level guards were checked after each `S`-operation. The two semantics differ, so the theorem is stated only for empty contexts. Guards can then be added to the composite with `Acc.extend` under `NoVeto`.
- **Horizontal composition.** Two structures share one `F` and each is the other's context. This is where R1-X7 and R1-X8 interference really lives. **Unresolved.**
- **Preservation of read-freeness or bounds for mechanism classes other than `bounded`.** `readFree` is closed under `subst` by `noRead_subst`, but no `Acc.comp_readFree` wrapper was written.

### 2.6 Required result 5: non-triviality (`Stage1/KV.lean`)

| Theorem | Statement | Does not establish |
|---|---|---|
| `kv_exec` | The translated programs compute exactly `KVMap.step`. | — |
| `kv_sim`, `kv_acc` | `KVMap` (`put`, a `delete` that **fails if the key is absent**, and `get`) is accommodated by `KVHost` (`write`, an `erase` that always succeeds, and `read`) under `Mech.bounded 2` with an empty context. The failure behaviour of `delete` is realised by a core-executed test followed by `abort`. | `KVHost`'s state type equals `KVMap`'s, so this shows that the definition is satisfiable by an honest structure. It does not show that any *interesting* foundation is adequate. The definition is non-empty, nothing more. |

## 3. Axiom audit (`lake env lean Audit.lean`, 2026-12-10)

| Theorem | Axioms |
|---|---|
| `Acc.toAcc0`, `counter_needs_orbit` | none |
| `Prog.exec_seq`, `Acc.observe_after_run`, `Acc.run_fail_iff`, `kv_sim`, `kv_acc`, `blob_admitted`, `client_read_accommodates`, `client_read_counter`, `subst_exec`, `Simulates.comp`, `Acc.comp` | `propext` |
| `execIn_eq_some`, `Acc.op_realised`, `Simulates.extend_iff`, `Acc.extend`, `rejectAll_destroys`, `evenOdd_destroys`, `kv_x7_guard_breaks`, `kv_x7_no_acc_same_translation`, `oblivious_excludes_counter`, `constReg_excludes_counter`, `constReg_bounded_excludes_counter`, `blobP_const_excluded`, `Acc.comp_bounded` | `propext`, `Quot.sound` |
| `blobP_counter_iff`, `blobP_succ_admitted` | `propext`, `Classical.choice`, `Quot.sound`. The source of `Classical.choice` is `orbitIdx`, the classical orbit index used as Blob's (unrestricted) observation in the `←` direction. |

## 4. Claim classification

| Claim | Class |
|---|---|
| `Acc`, `Mech`, `Prog`, `Ctx`, `execIn` as above | Definition |
| All theorems in §2 | Machine-checked theorem |
| "Mechanism restrictions alone cannot exclude Blob; exclusion must come from F's primitive set" | Informal argument. `blob_admitted` is the formal core: it holds for the tightest *defined* class, but not for every conceivable `M`. An `M` that inspected primitives could exclude Blob, which amounts to moving the primitive restriction into `M`. |
| "Read-freeness is load-bearing" | Machine-checked (`client_read_counter` vs `constReg_excludes_counter`) |
| A syntactic footprint condition implies `NoVeto` | Conjecture (expected for footprint-disjoint guards on `KVHost`; not proved) |
| R1 §2.4 clause 1 (`A(F,S) ⇒ S ∈ 𝒞_F` for an F-independent class) | **Unresolved.** Only single-structure witnesses (Counter) exist. |
| R1 §2.4 clause 5 (presentation robustness) and clause L (bit-level cost) | Unresolved, not modelled |

## 5. Open problems

1. **Large-atom loophole (R1-X3).** Over a foundation with arithmetic primitives, for example `add c` on one `Nat` cell, can read-free bounded programs with arbitrary decoders encode a whole map in one atom? **Conjecture:** finite branching blocks data-dependent *writes* but not data-dependent *decoding*, so some encodings survive. Closing this needs bit-level cost (clause L) or restricted decoders.
2. **Hidden power in tests and decoders.** `test` predicates and decoders are arbitrary meta-level functions. They carry finitely many bits, but can decide uncomputable properties. A definable predicate class (for example `L`-definable tests, after C-D1 and C-D2) is the obvious restriction. **Unresolved.**
3. **An F-independent class theorem.** Generalise `oblivious_excludes_counter` and `blobP_counter_iff` from the counter to a class of structures. A candidate is "`S` has an operation whose iterates have unboundedly many observationally distinct results". **Conjecture:** oblivious read-free foundations accommodate exactly the structures whose operations have observationally finite images.
4. **Composition with contexts, and horizontal composition.** Define the combined context when two accommodated structures share `F`, and give a sufficient non-interference condition. This is R1 §2.4 clause 4.
5. **Syntactic NoVeto.** Find a footprint or vocabulary condition, checkable without `R`, that implies `NoVeto`.
6. **Guard removal and installation-time checks** (R1-X8 repairs a–c) are not modelled.
7. **Spec limitations carried over:** determinism, a single output type, an undistinguished failure, no concurrency and no crashes.
