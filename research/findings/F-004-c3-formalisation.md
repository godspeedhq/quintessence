# F-004: Machine-checked formalisation of the C-3 core

**Classification:** Definitions + machine-checked theorems and counterexamples, each about a stated model of a C-3 fragment. Faithfulness arguments are labelled **Informal argument**.
**Date:** 2026-12-10
**Lean:** `formal/lean/Quintessence/C3/` (Lean 4.36.0, core only, no Mathlib). Files: `Core.lean`, `Identity.lean`, `Composition.lean`, `Host.lean`, `Sealing.lean`, `KV.lean`, `Witness.lean`.
**Build:** `lake build` succeeds (48 jobs). `lake env lean Audit.lean` output is summarised in §4.
**Sources:** `foundations/candidates/C-3.md` (C-3), F-002, F-003, `formal/lean/Quintessence/{Stage1,Counterexamples}`. Sealed material was not read.

No file contains `sorry`, `admit` or a user `axiom`.

## 0. Summary

| # | C-3 claim | Status | Main theorem(s) |
|---|---|---|---|
| 1 | Rq-NOABA: an identity is never re-minted (monotone `Alloc`) | **Confirmed** | `never_reminted`, `Steps.alloc_mono` |
| 2 | P2 `Alloc ⊇ idents(F)`; §2.3 "a reference … can never silently resolve to a new entity" | **Refuted as stated** (§4 does not enforce P2). **Confirmed with a one-line repair** | `Forge.forged_reference_resolves_to_new_entity`; `IdInv_reachable`, `minted_not_in_state` |
| 3 | §2.2 / LT3-4 corollary: R1-X5's trace ends with `relabel` failing `absent` | **Confirmed**, for every admissible allocator, every logic and every constraint set | `Tree.R1_T2_blocked` |
| 4 | LT3-5: the seal plus sound programs give A2 | **Confirmed** | `sealed_step`, `LT3_5` |
| 5 | R1-X2 / R1-T3 removed by core execution, sealing and A2 | **Confirmed**: the construction is not an accommodation, and the blocking rules are identified (§2.4) | `Ground.ground_write_rogue`, `Ground.seal_blocks_ground_write`, `Ground.nonowner_cannot_install` |
| 6 | Non-vacuity against arbitrary `f` (Th-S) | **Under-specified**: it rests entirely on `L ∈ 𝓛`. With unrestricted program semantics, every `f` is accommodated | `Exec.core_exec_accommodates_every_f` |
| 7 | §8.5: A6-w blocks the trace-witness attack | **Logical form confirmed.** §8.5's threshold sentence is **under-specified**: padding escapes, which is consistent with Th-S (s1) | `Witness.trace_attack`, `trace_blocked`, `padding_escape` |
| 8 | "No constraint can block its own removal" | **Confirmed** (in every state satisfying `MetaInv`, which holds in every reachable state) | `removal_admitted`, `MetaInv_reachable` |
| 9 | "No store-wide brick" (R1-T1) | **Confirmed** | `no_store_wide_brick`, `fresh_head_unconstrained`, `Inst.R1_T1_replay`, `Inst.R1_T1_unreachable` |
| 10 | Constraints reject only commits touching their scope; installation needs consent | **Confirmed** | `violation_scoped`, `install_requires_consent` |
| 11 | LT3-3: every installed state constraint holds in every reachable state | **Confirmed if constraints are scope-local. Refuted otherwise** (active-domain quantification) | `IndInv_reachable`, `jointly_unsat_never_installed`; `Inst.domain_dependence_breaks_frame` |
| 12 | §6 / Th-K: "no party without K's veto grant can make any `P_K` invocation fail" | **Refuted as stated** (same counterexample as 11). The R1-X7 bridge guard itself is blocked by Π0 | `Inst.domain_dependence_breaks_frame`; `KVInst.kv_foreign_veto_unauthorized` |
| 13 | §5 Sovereignty: the owner can always remove a constraint installed under its revocable veto | **Refuted as stated** (revoking the grant first orphans the constraint) | `Inst.orphaned_veto` |
| 14 | Consented freeze remains possible, confined, and removable | **Confirmed and characterised** | `Inst.consented_freeze` |
| 15 | The KV map is accommodated (Stage-1 `Acc`, C-3 as `F`, M-op as `M`) | **Confirmed** | `KVInst.kv_c3_acc` |

## 1. The model (`Core.lean`) [Definition]

Each definition quotes its C-3 clause in a docstring.

**State and values.**
- `State = (F : List Fact, alloc : List Nat)` (P2).
- Facts: `user r args`, `rel r p` (`REL`), `op o p` (`OP`), `guard c p` (`GUARD`), and `grant owner grantee r right revocable` (`GRANT`).
- Values: `Val = id i | atom n` (P1).
- Meta heads are the identities `0..4`, allocated at genesis.

**Parameters.**
- `Lang`: a logic `L`, given as a type `G` of constraint codes with a Boolean semantics over C-3's check context (`pre, post, del, ins, principal, invoked`) and a syntactic `scope`.
- `Progs`: programs `P`, each with a `run` (guards plus delta queries, giving `fail λ` or `ok del ins`), a size bound, a minting count, and a write set.

**`invoke`** follows §4 steps 1–5 and 7:
1. too-large check;
2. guards, giving `fail λ`;
3. minting with `zs` fresh;
4. write-set check;
5. constraints read from the **pre-state** and evaluated iff the delta touches their scope, in installation order.

**`metaCommit`** is a ground delta of meta facts:
- the Π0 rules 1–4 checked per fact (`insOK`, `delOK`);
- then §4 step 5;
- then step 6, the installation check (ii): a new `GUARD c` must hold on `(F', ∅, F')`.

**`Step`** is one admitted commit of either kind, by any principal. `Reachable` means reachable from `genesis`.

### Simplifications [recorded; Informal argument that none affects the stated results unless noted]
- **S1. `L` is an arbitrary parameter.** Genericity (𝓛1), PTIME (𝓛2) and FPC are not modelled. Universal theorems therefore hold for every logic. Theorems that need a property of `L` take it as a hypothesis (`Local`, `SealSem`).
- **S2. Program semantics are arbitrary functions.** This is why claim 6 is visible at all.
- **S3. Omissions.** `NAME`, grant budgets (§2.3 (iii)), multi-head grants, the map column `m` (KV), and returned outputs are omitted.
- **S4 (also U1). Meta commits are a modelling choice, not C-3 text.** See U1.
- **S5 (also U2). REL deletion is default-deny.** See U2.
- **S6. The write-set check runs at run time.** C-3 does it syntactically at installation. Any program that passes the syntactic check also passes the run-time one.
- **S7. Facts are lists and minting is an input.** `F` and `Alloc` are lists. The core's fresh-identity choice `zs` is an input, admitted iff duplicate-free and disjoint from `Alloc`, so **every theorem quantifies over all admissible allocators**.
- **S8. No concurrency or cost.** Linearizability, concurrency, Rq-BLIND and the cost clauses A6-b/s/t/q and C_Δ are not modelled.
- **S9. The forgery check is a switch.** `Core.noForge` switches on a check that is **not** in C-3 §4 (see claim 2). Every instance says which setting it uses. The KV, `Exec` and `Ground` instances use the literal C-3 setting (`false`). The `Inst` instance uses `true`, to show its results do not depend on the switch.
- **S10. Ownership for inserted facts is checked against the post-state.** A head minted in the same commit therefore counts as owned. Deletions are checked against the pre-state.

## 2. Results

### 2.1 Identity (`Identity.lean`)

**Claim 1 (Rq-NOABA). Confirmed.**
- `Step.alloc_mono` and `Steps.alloc_mono`: `Alloc` only grows.
- `never_reminted`: if `Steps σa σb`, `Step σb σc` and `i ∈ σa.alloc`, then `¬ MintedAt σb σc i`.
- `Step.mint_fresh`: each commit mints a duplicate-free list disjoint from the earlier `Alloc`.

These hold for every logic, every program semantics, every principal and every allocator.

**Claim 2 (P2's invariant). Refuted as stated; repaired.**

C-3 §4 never checks that the identities in inserted facts are allocated, so the arguments and witnesses of a program may carry identities that were never minted. `forged_reference_resolves_to_new_entity` is a 4-commit trace from genesis, with no constraints and literal §4:
1. K registers head 5 and installs `mintP`.
2. K2 registers head 6 and installs `plant`.
3. K2 plants `ref(id 7)`, where `7 ∉ Alloc`. P2 now fails (`¬ IdInv σ3`).
4. K's `mintP` is admitted and mints `7` as "fresh".

K2's pre-planted reference now resolves to K's new entity. This contradicts §2.3 ("a reference … can never silently resolve to a new entity") and the §6 guarantee "identities are never reused" in its intended sense.

**Repair.** Add to §4 step 4: "every identity in `ins` is in `Alloc'`".
- `forgery_check_blocks`: step 3 is then rejected with `forged`.
- `IdInv_reachable`: P2 holds in every reachable state.
- `minted_not_in_state`: no pre-state fact mentions a minted identity.

**Claim 3 (R1-X5 / R1-T2). Confirmed.**

`Tree.R1_T2_blocked` uses the leaf-tree programs `ins` (mints), `del` and `relab`, where `del` and `relab` carry the guard "`x` is a node", label 1 = `absent`. For **any** core with these programs (any `L`, any installed constraints, forgery check on or off), any start state where `relab` is installed, and **any** admissible minting choices:

> if `insertChild a; deleteSubtree n; insertChild b` are admitted, then `relabel(n, c)` returns `fail 1`.

Compare F-003 `D1Reuse.R1_T2`, where C-D1's "∉ adom" allocation made it succeed. The proof uses only monotone `Alloc` (the new identity differs from `n` because `n ∈ Alloc`). It does not need P2.

**Identity under a many-to-one α.**
- `R1_T2_blocked` is universal over allocators, so the outcome of a stale handle does not depend on which admissible identity the core picks. C-D1's defect (F-003 `renaming_but_distinguishable`) does not arise.
- In `kv_c3_acc` the representation relation is many-to-one: fact order and history are forgotten, and observations factor through it (`lookup_rep`).
- `resurrection_is_explicit` is the core part of LT3-4: a dead identity can reappear only through an explicit delta, never through minting.

The program-level half of LT3-4 (programs that cannot name non-live identities) is not formalised in general. It holds for the tree programs, whose guards check liveness.

### 2.2 Core execution and sealing (`Sealing.lean`)

**Claim 4 (LT3-5). Confirmed.**
- `sealed_step` takes `MetaInv σ` and an installed `seal(V, Ps)` with the semantics of §5 (`SealSem`). Then **every** admitted commit either leaves all `V`-headed facts unchanged or is an invocation of a program in `Ps`. This covers every principal, every program, and meta commits.
- `LT3_5` adds two hypotheses: α reads only `V` (A1), and every `Ps` program is sound from σ. Then every admitted commit is a stutter or an S-transition (A2).

**Claim 5 (R1-T3 is not an accommodation).** In C-3, the R1-T3 construction (the client computes `f(v)` and commits a ground delta) is the ground-write program `setW`: argument `k`, witness `w`, which deletes `kv(k,·)` and inserts `kv(k,w)`. C-3 §2.1 admits such a program into the core. Three rules stop it from serving as an accommodation:
- **If `setW ∈ P_K`, A2 fails.** `ground_write_rogue`: for **every** `f` there is `w ∉ {0, f 0}` such that a non-owner's `setW` from the reachable `σW` (`{0 ↦ 0}`) is admitted and yields `{0 ↦ w}`. That is neither an `S_f` step nor a stutter. The rule that blocks the construction is **A2** (non-cooperative soundness over *all* admitted commits). It is achievable only because of **A7**.
- **If `setW ∉ P_K`, the seal rejects it.** `seal_blocks_ground_write`: any principal's `setW` returns `violation(seal)` (§4 step 5). `setW` then cannot realise `apply`, so A3 fails.
- **Non-owners cannot install it.** `nonowner_cannot_install`: a principal that neither owns `V_K` nor holds a write grant cannot install a program writing `V_K` (Π0 rule 2).

At the mechanism level, `C3Mech` allows exactly one `act call skip` per operation and no `read`, so the client's computed value cannot depend on the state (M-op). F-002 showed that `read` is what restores vacuity (`client_read_accommodates`).

**Claim 6 (non-vacuity). Under-specified: conditional on 𝓛.** `core_exec_accommodates_every_f` holds for **every** `f : ℕ → ℕ`, computable or not:

> `Stage1.Acc (C3Host (C f) σ0 …) (C3Mech … [applyF, initR]) [] (RegF f)`

The program `applyF` is core-executed and sealed, takes no witness, and is one invocation per operation. Its semantics compute `f`. `σ0` is reachable from genesis (`Exec.σ0_reachable`).

So everything C-3 removes from the *client* channel (R1-X2) comes back through the *program semantics* unless `L` is restricted. C-3's Th-S argument correctly puts the restriction in 𝓛1/𝓛2. **Neither C-3 nor this model proves that any concrete `L` meets 𝓛2.** The model leaves 𝓛 as a hypothesis, as C-3 does.

This is the C-3 analogue of F-002's `blob_admitted`: vacuity is relocated to a named parameter, not removed. Formalising 𝓛2 needs a cost or complexity model, which in turn needs a machine model. With core Lean and no Mathlib that would be a large, separate development.

### 2.3 The witness bound (`Witness.lean`, LT3-7)

This is a register-level reading with an abstract transcript system (`valid`, `out`, soundness, completeness).

**Results.**
- `trace_attack`: without a bound, A2 and A3 hold for every `f` that has a transcript system. This is §8.5's attack.
- `trace_blocked`: under the bound `|w| ≤ B v`, if at some `v` every valid transcript exceeds `B v`, then A3 fails.
- `padding_escape`: A6-w's bound is `c·(|arg| + wbits_R + log n + 1)`. A specification whose argument (or output) is as long as a transcript passes A2, A3 and A6-w with `c = 1`, for every `f` with a transcript system.

**Status.**
- The logical form of §8.5 is **confirmed**.
- The sentence "the transcript does not fit once `T_f` is super-logarithmic" is **under-specified**. It holds only when `|arg| + wbits_R = O(log v)`. Padded specifications escape, which is consistent with Th-S (s1), since (s1) is stated relative to `|arg| + wbits_R`.

**Informal argument.** The real threshold is "not computable in time polynomial in `|σ| + |arg| + |w|`". The guard is PTIME, so `f` with polynomial running time needs no transcript at all. "Super-logarithmic `T_f`" is therefore not the boundary. C-3 should restate §8.5 as: "A6-w confines admitted operations to graphs checkable in PTIME from witnesses of size `O(|arg| + wbits_R + log n)`, i.e. Th-S (s1)".

These theorems are near-tautological. Their value is that they pin down exactly which quantity the bound is relative to.

### 2.4 Composition (`Composition.lean`)

**`MetaInv`** says three things:
- the meta heads are allocated;
- every owned head is allocated and non-meta;
- every installed constraint names only allocated non-meta heads.

`MetaInv_reachable` proves it in every reachable state, for every `L` and program semantics. Consequence: no one ever owns a meta head, and no user constraint names one. This is the formal content of "`⊥` never acts and never grants".

**Claim 8 (removal). Confirmed.** `removal_admitted` holds in every state satisfying `MetaInv`, whatever the logic, programs and installed constraints, even jointly unsatisfiable ones. Principal `p`'s meta commit deleting any list of `GUARD` facts that `p` installed is admitted.

The proof uses only `meta_untouched`: no installed constraint is evaluated on a meta-only delta. Only Π0 decides removals.

**Claim 9 (no store-wide brick). Confirmed.**
- `no_store_wide_brick`: in every `MetaInv` state, every principal has an admitted, state-changing commit (registering a fresh head).
- `fresh_head_unconstrained`: no installed constraint names an unallocated head.

So R1-T1's conclusion (F-003 `R1_T1_brick`: *every* commit is rejected forever) is impossible in C-3. On the instance:
- `R1_T1_replay`: installing `← post r(…)` and then `← ¬post r(5,5)` is rejected at installation, in either order and also when both are installed together. Removing the first is admitted.
- `R1_T1_unreachable`: in no reachable state are both installed.

**Claim 10 (scoping and consent). Confirmed.**
- `violation_scoped`: an invocation rejected with `violation c` was rejected by a pre-state constraint whose scope meets the heads the program wrote.
- `install_requires_consent`: an admitted `GUARD(c, q)` insertion has `q` equal to the committer. Every scope head is non-meta and either owned by `q` or under a veto grant to `q`.

**Claim 11 (LT3-3). Conditional.**
- Define `Local c`: `c`'s truth depends only on the post-state facts whose heads are in `scope(c)`.
- `IndInv_reachable`: every installed *local* constraint holds in every reachable state.
- `jointly_unsat_never_installed`: two jointly unsatisfiable local constraints are never both installed.

**Without locality LT3-3 is false.** `domain_dependence_breaks_frame` uses `allIds 5`, i.e. "every identity in the active domain is a `5`-node", which is `∀x ∈ adom. r(x)` and is not `Local`. In a state reachable from genesis, with no veto grants:
1. `allIds 5` holds.
2. Principal 2's invocation of its own `mint 6` on its own head 6 is admitted. The constraint is out of scope, so it is not evaluated.
3. The installed constraint is now false.
4. Owner 1's `put 5 [atom 3]`, admitted before step 2, is now rejected with `violation(allIds 5)`.

This refutes three things as stated:
- LT3-3;
- §2.3 "scoping is semantically redundant for *state* constraints … (the frame property)";
- **claim 12**: §6 "no party without K's veto grant can make any `P_K` invocation fail", and Th-K.

FO and FPC over a finite structure quantify over the active domain. C-3 fixes neither the universe of the structure (`adom(F)`? `Alloc`?) nor any restriction to domain-independent formulas.

**Repair.** Require constraints to be scope-local: quantifiers relativised to scope heads, or a safe (range-restricted) fragment. 𝓛4 (computable head set) is not enough.

**Claim 13 (sovereignty). Refuted as stated.** `orphaned_veto` works in the reachable state `σV`: owner 1 granted principal 2 a *revocable* veto on head 5, and 2 installed `noPost 5`.
- Removing the guard from `σV`, alone or together with the grant, is admitted. Sovereignty holds *while the grant exists*.
- If the owner first deletes the grant (admitted), the result `σV'` is reachable (`σV'_reachable`). There:
  - the owner's removal of the guard is `unauthorized`;
  - the guard still rejects the owner's own `put 5`;
  - only the grantee can remove it.

Cause: Π0 rule 3 conditions owner-removal on a grant that is *present*, and `GUARD` facts do not record the grant they were installed under.

**Repair** (any one of):
- record the grant in the `GUARD` fact;
- make grant deletion cascade to the dependent guards;
- forbid deleting a grant while guards depend on it.

**Claim 14 (consented freeze). Characterised.** `consented_freeze`:
- `#5 ≤ 1` and `#5 ≥ 1` both install, since each holds at installation.
- After that, every insertion into head 5, by the owner or by anyone else, is rejected.
- A fresh head registered by another principal works normally.
- The owner removes both constraints in one admitted commit.

General characterisation (from claims 8–10 and 13):
- a freeze can reject only commits touching heads named by the freezing constraints;
- every such head was, at installation, owned by the installer or under a veto grant to it;
- a freeze by the owner's own constraints is always removable by the owner;
- a freeze by a grantee's constraints is removable by the owner only while the revocable grant is still present (claim 13);
- a freeze under an irrevocable grant is permanent unless the grantee removes it. That is the "deliberate surrender" of §2.3.

Deciding whether a constraint set still admits a non-trivial transition is not attempted. C-3 calls it undecidable (Trakhtenbrot), UNVERIFIED here.

### 2.5 C-3 as a Stage-1 foundation (`Host.lean`, `KV.lean`)

**The foundation and mechanism class.**
- `C3Host C σ0 Q Out ev` is a `Spec`: primitive operations are invocations, primitive observations are queries `ev`, and `init = σ0` is the post-installation state (A0).
- `C3Mech … Ps` is C-3's M-op: exactly one `act call skip` with `call.o ∈ Ps`, one query per observation, and any decoder (M-out's structural decoders are not modelled).

**Claim 15. Confirmed.** `kv_c3_acc : Acc H (C3Mech … [put, rem]) [] (KVMap Nat Nat)`:
- The extension (head 5, `put`, `rem`, `seal(5, [put, rem])`, FD) is installed by one meta commit from genesis (`σ0_reachable`).
- Every source operation is one core-executed invocation, checked by the seal and the FD at commit (§4 step 5).
- `delete`'s failure on an absent key is the *program guard* `absent`, not a client test.
- The representation `Rep` is many-to-one.

**R1-X7 contrast.** `kv_foreign_veto_unauthorized`: the bridge guard `protectKey` cannot be installed on head 5 by principal 2, who holds no veto. F-002's `kv_x7_guard_breaks` showed that this same guard destroys the Stage-1 KV accommodation once installed. In C-3 it is excluded by Π0 rather than by a side condition on `Acc`. As claim 12 shows, Th-K still needs the locality repair.

## 3. Under-specifications found (U-list)

- **U1. Meta commits are unspecified.** P5 makes every write a program invocation, and Π0 rule 2 requires an `OP` installer to own its write set. But `⊥` owns the meta heads and never grants, so no installable program can write `REL/OP/GUARD/GRANT`. C-3 must name built-in install and remove commits. This model's `metaCommit` is one reading.
- **U2. No Π0 rule covers deleting `REL` (or `NAME`) facts.** This model takes default-deny. Under default-allow, anyone could delete anyone's ownership.
- **U3. P2 is not enforced by §4** (claim 2). Repair: the forgery check.
- **U4. The universe of quantification and the locality of constraints are unspecified** (claims 11 and 12). Repair: scope-local constraints.
- **U5. Grant–guard dependence is unspecified** (claim 13).
- **U6. §8.5's threshold sentence** (claim 7).
- **U7. Non-vacuity depends on 𝓛2, which no concrete `L` has been shown to satisfy within C-3's cost semantics** (claim 6).

## 4. Axiom audit (`lake env lean Audit.lean`, 2026-12-10)

| Theorem | Axioms |
|---|---|
| `fresh_head_unconstrained`, `Witness.trace_blocked` | none |
| `Witness.trace_attack` | `propext` |
| `Witness.padding_escape` | `propext`, `Quot.sound` |
| All other C-3 theorems listed in `Audit.lean` (34) | `propext`, `Classical.choice`, `Quot.sound` |

**Source of `Classical.choice`.** It enters through core Lean's `Decidable (x ∈ l)` instance for lists (`List.instDecidableMemOfLawfulBEq`), whose correctness proof uses classical lemmas.
- Checked: `decide ((1:Nat) ∉ [2,3])` already depends on `Classical.choice`. `decide ([1,2].Nodup)` and derived `DecidableEq Fact` depend on no axioms.
- The model's `invoke` and `metaCommit` are computable (all concrete instances are evaluated by `decide` or `rfl`). Choice appears only inside proofs of decidability, never as a computational step.

## 5. Not formalised

- Cost: A6-b/s/t/q, C_Δ, LT3-6 (blob cost), and the cost half of Rq-CTX.
- Th-S as a class theorem, and Th-C.
- 𝓛 itself (genericity and PTIME).
- Concurrency and Rq-BLIND (LT3-12).
- LT3-8 with "even/odd" counts: the R1-T1 pair was used instead. `consented_freeze` shows count constraints.
- LT3-9, LT3-10 (inductive strengthening, `count` witness), LT3-11, LT3-13.
- A3's "every nondeterministic outcome reachable" and A5's single-ι across nondeterministic runs: only deterministic instances were built.
- The program-level half of LT3-4 in general.
