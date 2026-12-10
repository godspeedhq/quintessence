# F-003: Machine-checked counterexamples from R1 and the Stage-1 reduction

**Classification:** Machine-checked theorems (each about a stated model of a candidate fragment). Faithfulness arguments are labelled **Informal argument**.
**Date:** 2026-12-10
**Lean:** `formal/lean/Quintessence/Counterexamples/` (Lean 4.36.0, core only, no Mathlib)
**Build:** `lake build` succeeds. The axiom audit (`lake env lean Audit.lean`) is reproduced per item below.
**Sources:** `research/counterexamples/R1-adversarial-review.md` (R1), `research/stages/stage-01-reduction.md` (stage-01), `foundations/candidates/C-D1-observational.md` (D1), `foundations/candidates/C-D2-constructive.md` (D2). Sealed material was not read.

No file contains `sorry`, `admit` or a user `axiom`. The only axioms used anywhere are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`), and many results use none. Where `Classical.choice` appears, the cause is given.

## Summary

| Item | Status | Main theorem |
|---|---|---|
| R1-T1 (X8, D2 brick) | **Confirmed** | `D2.R1_T1_brick` (Brick.lean) |
| R1-T2 (X5, D1 Id reuse) | **Partially confirmed**: true only under an unstated assumption, now isolated | `D1Reuse.R1_T2` (IdReuse.lean) |
| R1-T3 (X2, D2 operation-clause vacuity) | **Confirmed** | `D2.OpVacuity.R1_T3` (OperationVacuity.lean) |
| Stage-01 §2.20 / LT-1 (single-fact commits cannot move) | **LT-1 confirmed as stated. The irreducibility conclusion is refuted as stated** (it needs an extensional-encoding assumption) | `SingleFact.LT1_no_move`, `SingleFact.versioned_move` (SingleFactMove.lean) |
| LT-2 (state invariants cannot enforce transition constraints) | **Confirmed**, with a minor correction to the informal wording | `LT2.LT2` (TransitionInvariant.lean) |

## Shared model of C-D2: `D2Model.lean`

**Definition.** The model quotes D2 §2.2 P2, §2.3 P3/P5, §2.4 P6 and the bootstrap guard. Its parts:
- **State.** `σ = (F, next)`, with facts `user r a b | rel r o | grant p r k | guard g`, and `Meta = {REL, GUARD, GRANT, NAME}`.
- **Delta.** `Δ = (nu, Del, Ins(fresh))`.
- **Post-state.** `F' = (F \ Del) ∪ Ins[fresh]`.
- **Commit.** An inductive relation with D2's three branches: Conflict if a read assertion fails; else Violation if the bootstrap guard or any guard read from the **pre-state** fails; else Ok.
- **Supporting theorems.** `Commit.det`: the relation is functional (no axioms). `Commit.total`: it is total (classical).

**Simplifications (Informal argument: none weakens the results).**
- **`F` is a predicate, not a finite set.** Universal theorems therefore cover a superset of D2's states. The existential witnesses (genesis and the trace) are finite.
- **Guard language `L` is a parameter.** It is any type `G` with any semantics `holds : G → Ctx → Prop`, where `Ctx` = pre, post, del, ins, principal. Concrete fragments use only three denials of plain Datalog: `← post r(x,y)`, `← ¬post r(a,b)`, and the §4.1 FD guard.
- **Read assertions are arbitrary predicates on `(p, σ)`.** This is a superset of "`q_i` returns `expected_i` on `vis_p(σ)`".
- **Fixed arity and allocator.** User facts are binary. `Alloc` is a counter, which is one admissible "identity in `I \ Alloc`" policy.
- **Not modelled.** Linearizable concurrency, `Unknown`, error payloads and `NAME` are absent. All results are about serial executions.

## R1-T1 (X8): two individually satisfiable guards brick a D2 store. **Confirmed**

**Informal claim (R1 §4 X8, §8).** There exist guards `g1`, `g2` over a fresh relation `r`, and a reachable `σ` with `σ ⊭ g1 ∧ g2`, such that every later commit errs. Guard removal is included.

**Formal statements (Brick.lean).**
- `frozen` (generic in `L`). If `∀ c, ¬(holds g1 c ∧ holds g2 c)` and both `GUARD` facts are in `σ`, then `∀ p R Δ σ', ¬ Commit σ p R Δ (.ok σ')`.
- `frozen_err`. Any outcome is `conflict` or `violation`.
- `guard_removal_rejected`. The commit deleting both guards is rejected.
- `frozen_forever`. Every `Steps`-successor of `σ` equals `σ`.
- `R1_T1_brick`. Take `g1 = ← post r(x,y)` and `g2 = ← ¬post r(5,5)`, each satisfiable (`noPost_satisfiable`, `mustPost_satisfiable`). From a genesis state where principal 7 holds write on `REL`, `GRANT` and `GUARD`, two accepted commits reach `σ2`:
  1. register a fresh `r := ν` owned by 7, with `GRANT(7, r, veto)`;
  2. install `g1` and `g2`.

  In `σ2`, no commit by any principal, with any read set or delta, is accepted, and `σ2` never changes.
- `R1_T1_every_commit_errs`. Every commit in `σ2` has an outcome, and it is an error.

**Axiom audit.**
- `frozen`, `frozen_forever`, `guard_removal_rejected`: none.
- `R1_T1_brick`: `propext`, `Quot.sound` (from `simp`).
- `R1_T1_every_commit_errs`: adds `Classical.choice`, only through `Commit.total`.

**Faithfulness (Informal argument).**
- The brick uses exactly two clauses that D2 states explicitly. First, every installed guard is checked on every commit ("∃g ∈ guards(σ). ¬g(σ, Δ, σ', p) → Violation"). Second, guards are read from the pre-state, so a new guard is not checked at installation and a deleting commit is still checked by the guard it deletes.
- `frozen` is independent of what `L` is: any guard language containing two jointly unsatisfiable denials suffices.
- The authority needed is the minimum the bootstrap guard demands of any extension installer: write on the `Meta` heads it touches, plus veto on the relation its guards mention. No authority over other principals' relations is used. The brick is global: commits touching only unrelated relations are rejected too.

**Note.** Repairs (a) to (c) from R1 X8 are not formalised here.

## R1-T2 (X5): identity reuse in D1. **Partially confirmed (depends on an unstated assumption)**

**Informal claim (R1 §3 X5).** Under "fresh ∉ adom", some trace of D1's tree spec makes the representation's `relabel` succeed where the spec's fails. A stale handle then hits a new entity.

**Model (IdReuse.lean).** A fragment of the D1 §4.3 tree, closed under the operations used:
- the root (Id 0) and leaf children `(id, label)`;
- `insertChild(root, 1, l)`, `deleteSubtree(leaf)` and `relabel` (fail = `absent`);
- E (the D1 representation) allocates with any oracle satisfying `alloc ids ∉ ids` (P4: "not in the active domain");
- S allocates new entities from a counter.

The S reading is an **assumption**: referential identity means a newly inserted node is a new entity. R1's claim needs it.

**Formal statements.**
- `maxPlusOne_admissible`. "1 + max adom" is a P4-admissible allocator.
- `E_trace`, `S_trace`, `R1_T2`. On the trace `insertChild a; deleteSubtree n; insertChild b; relabel n c`:
  - E re-issues the deleted Id (`hm = h`);
  - E's `relabel h c` succeeds and relabels the new node;
  - S's `relabel n c` fails with `absent` (`n ≠ m`).
- `g5_holds`. G5 ("never reused **while present**") holds on the trace. `ι_bijective_on_live` shows each per-state `ι_s` is a bijection. A6 imposes nothing, because no entity persists across a step that changes its Id.
- `A3_fails_global_translation`. Suppose the input translation is one map `tr` on entities consistent with `ι` where live, so `tr n = h`. Then A3's error clause fails at the reachable `s3`.
- `no_injective_global_translation`. No injective ("equality-preserving") global translation agrees with `ι` at both states.
- `per_state_translation_escapes`. **Hidden assumption isolated.** With a per-state translation `in ↦ in^_s`, A3 survives this trace: map the dead entity `n` to a dead Id. That translation depends on S's history and cannot be computed from the handle a client holds.
- `renaming_but_distinguishable`. Two admissible allocators give post-states that are equal up to a renaming fixing `adom(s)`, which is D1 §2.2's own notion of "the same result". Yet `relabel h c` succeeds on one and fails on the other. D1's state equality is not a congruence once clients retain Ids across operations.
- `monotone_fix`. A monotone allocator (D2's `Alloc`) removes the counterexample.

**Axiom audit.**
- `R1_T2`: `propext`, `Quot.sound` (from `decide`/`simp`).
- `no_injective_global_translation`, `per_state_translation_escapes`, `renaming_but_distinguishable`, `monotone_fix`: none.

**Precise status.**
- R1 named "A3/G3". G5 and A6 are **not** violated, and A1's per-state bijections hold.
- A3 is violated **iff** the input translation is read as a single history-independent map (clients pass the Ids they received as handles). Under a per-state reading A3 can hold, but then no client can implement the translation.
- So X5 is correct under the assumption "handles outlive the operation that returned them". D1's own §4.3 interface (`relabel(n, l)` with `n` a node) presupposes that assumption, while D1 P1 says Ids are "not printable as data". Either repair works: monotone freshness, or an explicit statement that A3's translation is per-state (which concedes that the tree interface cannot be used through handles).

## R1-T3 (X2): D2's accommodation clauses accept every function on values. **Confirmed**

**Informal claim (R1 §1 X2).** For every `f : ℕ → ℕ`, the client-computed-delta construction satisfies D2's accommodation clauses for `S_f` (map with `apply(k): v := f(v)`). This is the F-001 vacuity restricted to the operation dimension.

**Formal statements (OperationVacuity.lean).** `S_f` is relational. The map is `K → V → Prop`, `Inv` is functionality, `apply` fails with `absent` on an unbound key, and `≈` is pointwise `↔`. The construction is relation `kv`, guard `fd kv`, and client `τ_apply`: read `q(k) = {v}`, commit `R = {q(k) = {v}}`, `Δ = (Del kv(k,v); Ins kv(k, f v))`. `R1_T3 f kv` proves, for an **arbitrary** `f`:
- **A1.** From any `σ` "in isolation" (the FD guard is the only installed guard, and the client principal holds `GRANT(p, kv, write)`) with `α σ` functional, and any `k`:
  - a run of `τ_apply` exists;
  - every run matches the spec: exactly one commit, which is accepted and gives `α σ' ≈ upd (α σ) k (f v)`; or no commit and `absent`, with `σ` unchanged.
- **A2.** Every accepted commit by any principal, with any delta, keeps `α` functional.
- **A6.** `|Del| + |Ins| = 2 ≤ 2·(‖s,s'‖+1)` for every change measure.
- **A7.** `G_K` mentions only `kv`.

`A5` holds with `c1 = c2 = 1`: each fact is incident to at most one entry, each entry to at most one fact, and content is read off the fact.

`rogue_commit_admitted`: any write-holding principal can replace `v` by an arbitrary `w` with one accepted commit and no read set. A2 holds, but `S_f` has no such transition when `w ≠ f v`. Enforcement covers only `Inv`.

**Axiom audit.**
- `R1_T3`: `propext`, `Classical.choice`, `Quot.sound`. `Classical.choice` enters only through the *existence* of a client run, which case-splits on whether `σ.F (kv k v)` holds for some `v`. That is decidable for D2's finite states, and is undecidable here only because `F` is a predicate in the model.
- `A5`: `propext`.
- `rogue_commit_admitted`: `propext`, `Quot.sound`.

**Faithfulness (Informal argument).**
- D2 §2.5 places all extension logic outside the foundation, and A1 constrains only the number of commits, the return value and `α` of the result. The model's client is therefore an arbitrary relation that observes, computes and commits, which is exactly D2's "client procedure".
- No property of `f` is used. It may even be non-computable as a Lean function, so the clauses impose **no** constraint on the transition function.
- A3 is vacuous (`Ids = ∅`, D2 §4.1).
- A4 concerns observations and is not formalised, because there is no query syntax. `get(k)` is the conjunctive query of D2 §4.1.
- A8 is not formalised.
- Consequence: R1's repair A2⁺ (operation closure) or an explicit concession is required.

## Stage-01 §2.20 and LT-1: single-fact commits and tree move. **LT-1 confirmed. The irreducibility conclusion is refuted as stated**

**Informal claim (stage-01 §2.20).** With single-fact commits, an enforced tree invariant and identity-preserving `move`, the move is impossible. Hence atomic multi-fact commit is irreducible relative to {Rq-ENF, Rq-REF, tree move}. LT-1: `TreeInv_N E → |E ∆ E₁| = 1 → ¬TreeInv_N E₁`.

**Formal statements (SingleFactMove.lean).**
- `TreeInv E`: a parentless root from which every other node has a parent; unique parents; acyclicity witnessed by a rank function. `E` is the stored child relation over a fixed node type, so identities are fixed.
- `no_single_fact_step` (LT-1, lemma form). `TreeInv E → Diff1 E E₁ → ¬TreeInv E₁`. The proof uses only the root and unique-parent clauses, so it holds for every stronger invariant.
- `LT1_no_move`. If `E p c` and `p ≠ p'`, no `EnforcedPath` (single-fact steps with `TreeInv` at every state) leads from `E` to `moveRel E c p p'`.
- `LT1_instance`. On a concrete 4-node tree, both endpoints of a move are trees and no enforced path exists.
- `versioned_move` (**refutation of the general conclusion**). Store the parent relation as versioned facts `PA(c, p, v)`, and enforce `RawInv`:
  - the **derived** view "parent = the `p` with the largest version" is a tree;
  - `(c, v) → p` is functional.

  Then for any valid move, two single-fact commits (insert `PA(c, p', 1)`, then delete `PA(c, p, 0)`) form a path on which `RawInv` holds at every state. Node `c` keeps its identity. The derived tree is the moved tree at **both** later states, so a reader of the view sees one atomic switch.
- `versioned_instance`. The concrete case of the above.

**Axiom audit.**
- `no_single_fact_step`, `LT1_no_move`: none.
- `LT1_instance`, `versioned_move`, `versioned_instance`: `propext`, `Classical.choice`, `Quot.sound` (from `simp`/`omega`/`decide` lemmas). No step needs choice in an essential way.

**Precise status.**
- LT-1 is true as stated, for the extensional encoding (one stored fact per child edge, invariant over the stored edges).
- The informal step from LT-1 to "irreducible relative to {Rq-ENF, Rq-REF, tree move}" is **false** without an extra assumption. The candidates are:
  1. the invariant is stated over stored facts, with no derived "current" view;
  2. Rq-ATOM as defined, if "all readers" includes readers of raw facts, who do see `c` with two `PA` facts between the commits.

  Stage-01's alternative "or to {Rq-ATOM}" survives.
- The versioned encoding needs an ordered storable sort and `max`. D2's `L` has these (Int atoms with order, aggregation). C-D1⁻ does not, because `Num` is not storable (Informal argument).
- It has bounded overhead: at most 2 facts per node between commits, and 2 single-fact commits per move.

**Recommendation.** Restate U9's irreducibility as relative to {Rq-ENF, Rq-REF, tree move, *invariants over stored facts only*} or to {Rq-ATOM for raw readers}. Record the versioned encoding as the cost of removing U9: a version sort, `max` in guards, and a garbage-collection commit.

## LT-2: state invariants cannot enforce transition constraints. **Confirmed**

**Formal statement (TransitionInvariant.lean).** `LT2`: `∃ (S : Spec) (T : S.State → S.State → Prop), ¬∃ I, ∀ s s', S.inv s → (I s' ↔ T s s')`. The witness is a `Nat` register with `T = (≤)`. `stateOnly_admits_reverse` says that any post-state-only admission rule accepting every increasing transition also accepts `2 → 1`.

**Axiom audit.** None (both theorems).

**Correction (minor).** Stage-01 says that admitting `1 → 2` forces admitting `2 → 1`. Admitting `1 → 2` constrains only `I 2`. What forces `2 → 1` is admitting some transition *into* `1` (for example `0 → 1`). The conclusion is unchanged.

## Not attempted

LT-3 to LT-15 were not attempted, apart from LT-1 and LT-2. LT-4, LT-5, LT-8 and LT-15 need a K0 model, which `D2Model.lean` could be extended into. LT-10 (finite acyclicity iff ranking) needs finiteness machinery that is heavy without Mathlib, but `TreeInv` already uses the rank form.
