# F-007: Machine-checking C-4.1's freeze theorems (§8′)

**Status:** Finding. Lean 4.36 core, no Mathlib, no `sorry`, `admit` or custom `axiom`.
**Code:** `formal/lean/Quintessence/C41/` (13 files, about 5,200 lines), imported from
`formal/lean/Quintessence.lean`. Axioms are audited in `formal/lean/Audit.lean` (41 new lines).
**Subject:** `foundations/candidates/C-4.1.md`, FS-0 to FS-15 and §8′ (Model-C4.1, M1–M14).
**Record:** `formal/lean/Quintessence/C4/` is unchanged. It is the record for F-006.

**Verdict.** The core invariants that failed in F-006 now hold in C-4.1 with no repair switch:

- Inv-ID and Inv-NORES, including meta-operations (MC-T2);
- Inv-STATE (MC-T5);
- the F-006 attack runs, each of which is now rejected or gives the same result in both states.

Every other blocking core invariant is re-proved: T1 (Inv-META), T3, T4, T7, T8′, T9′, T10a′, T14′(a–c) and T21.

**MC-T6′ (FS-9.2) is false as literally stated.** It claims its conclusion for "any states (not necessarily reachable)". Two Lean pairs of states have the same *set* of facts but different labels. One pair has a sequence-number tie; the other has two GRANT facts for one Ident.

FS-9.2 is **proved** with these extra hypotheses:

- three hypotheses that hold in every reachable state: Inv-ORDER on `𝒢_W`, one `OP` per Ident, and one `GRANT` per Ident;
- FS-5.2 well-formedness of `code`;
- (e) read as equality of row lists.

The proved statement is therefore weaker than §8′. Minimal repairs are given in §3.

Not attempted (blocking):

- T2b(a, c) and T2c;
- T10b, T10c and T11;
- the accommodation targets T12′, T13, T20, T23 and T24;
- the cost targets T16 and T22;
- T15′.

There is a paper finding on MC-T16 (§3, U-c): with constant-*byte* keys, the claim is false.

## 1. Status table (§8′)

Lean names are in namespace `Quintessence.C41` (files under `C41/`). "Blocking" is §8′'s "yes".

| MC-T | Blocking | Status | Lean names |
|---|---|---|---|
| T1 Inv-META, Inv-TYPE | yes | **Partially.** Inv-META proved for every logic. Inv-TYPE not attempted | `MetaInv_reachable`, `good_reachable` (Preservation) |
| T2 Inv-ID, Inv-ENT, Inv-FRESH, Inv-NOABA, Inv-NORES (`Alloc \ Gen`, incl. meta-ops); F-006 runs fail | yes | **Proved.** Inv-ENT is proved in state form (U-e). All three F-006 runs fail at the marked op | `inv_id`, `inv_ent`, `minted_not_in_state`, `never_reminted`, `no_resurrection` (Identity); `Cex.inv_id_attack_blocked`, `Cex.nores_attack_blocked`, `Cex.nores_code_constant_blocked` (Checks) |
| T2b (a) mint-renaming determinism, (b) Inv-ORDER, (c) history independence | yes | **Partially.** (b) proved; (a) and (c) not attempted | `inv_order` (Identity) |
| T2c core equivariance, every state | yes | **Not attempted in Lean. False as stated "for every state"** in the set reading (U-a, §3). Likely true for states satisfying Inv-ORDER | (supporting: `Cex.tie_same_facts_different_label`) |
| T3 Inv-SEAL, Inv-FROZEN, R2-T1 corollary | yes | **Proved** | `inv_seal`, `inv_frozen`, `frozen_seals_steps`, `frozen_writer_set_fixed` (Sealing) |
| T4 locality (eval, evalQ, E₀) | yes | **Proved** (E₀ is the M11-deviating charge, D-E0) | `locality`, `query_locality` (LogicProps) |
| T5 (a) frame, (b) Inv-STATE, (c) F-004/F-006 runs | yes | **Proved.** (a) needs no `Local` hypothesis, so the F-004 analogue cannot be built. (c) The F-006 run is rejected with `violation(9)` | `frame`, `inv_state` (Frame); `Cex.inv_state_attack_blocked` |
| T6′ FS-9.2 exactly as stated; `dep_false` pair agrees | yes | **Refuted as stated** ("any states"). **Proved** under the extra hypotheses (a⁺), (c⁺), (o), (wf) and with (e) in row-list form, so it is **weaker than §8′** (§2.2). The `dep_false` pair agrees (`dead(12)` in both) | `outcome_dependence`, `DepHyp`, `ResEquiv`, `guardStep_congr`, `checkGuards_congr` (Dependence); `Cex.tie_same_facts_different_label`, `Cex.fuel_same_facts_different_label` (DependenceCex); `Cex.dep_pair_agrees` (Checks) |
| T6b Th-K | should | Not attempted | — |
| T7 sovereignty in every state; no orphaned veto | yes | **Proved** (every state; also nothing else is removed) | `sovereignty`, `no_orphaned_veto` (Sovereignty) |
| T8′ (a) Inv-CONSENT, (b) verdict dependence, (c) Inv-COSCOPE, (d) co-scope writers, (e) Z5 | yes | **Proved** | `inv_consent`, `foreign_verdict_dependence` (Sovereignty); `inv_coscope`, `coscope_writers_fixed` (Sealing); `Cex.z5_blocked` |
| T9′ removal admitted (except own guards on frozen heads); no brick | yes | **Proved** | `removal_admitted`, `no_store_wide_brick` (Sovereignty) |
| T10a′ L₀ genericity for injective renamings that move constants (eval, evalQ, E₀) | yes | **Proved** | `eval_generic`, `evalQ_generic` (LogicProps) |
| T10b Th-G; T10c `S_cl` | yes | Not attempted (they need T2c, and M14 is not modelled) | — |
| T11 Th-NV | yes | Not attempted | — |
| T14′ (a) E₀ local and generic; (b) fuel respected; (c) exhaustion ⇒ `budget(c)`; (d) allocator independence | yes | **Partially.** (a), (b) and (c) proved; (d) not attempted (it needs T2b(a)). (c) is stated with "every other failing guard has larger `n`", which Inv-ORDER gives in reachable states | `locality`, `eval_generic`, `fuel_respected`, `fuel_exhaustion`, `guardStep_none` |
| T15′ T-UPG | yes | Not attempted | — |
| T21 (a) state grants need state constraints; (b) Z4; (c) joint satisfiability | yes | **Proved.** (a) holds when every `GRANT(g, …)` has `kind = state` (always true under grant uniqueness); (c) via `inv_state` | `state_grant_requires_stateC`, `Cex.z4_blocked`, `inv_state` |
| T12′ KV, T13 tickets, T20 graph, T23 table, T24 tree | yes | Not attempted (FS-14 accommodation, M14, is not modelled) | — |
| T16 cost non-vacuity (negative) | yes | **Not attempted in Lean.** False under one reading of "constant-size" (U-c, §3) | — |
| T22 cost (positive) | yes | Not attempted | — |
| T17, T18, T19 | should | Not attempted | — |

Totals:

- **Proved:** T2, T3, T4, T5, T7, T8′, T9′, T10a′ and T21.
- **Partially proved:** T1 (Inv-TYPE missing), T2b ((b) only) and T14′ ((d) missing).
- **Refuted as stated, proved restricted:** T6′.
- **Not attempted (blocking):** T2c, T10b, T10c, T11, T12′, T13, T15′, T16, T20, T22, T23 and T24.

## 2. Faithfulness notes

### 2.1 Model (Model-C4.1, M1–M14)

- **Applied:** M1 (`Asig`, `β ∈ ℕ³`, `malformed`, `tooLarge` with `cells₆₄`), M2 (`W ⊆ Rd`, sort checks), M3 (`live_Rd`), M4 (sequence numbers; step 9 picks the least `n`), M6 (H1/H2 always on; MO5/MO7/MO10 as in C-4.1), M7 (R-DOM only), M8 (`⊥`), M9 (`D_Num = {0..|D|^a}`), M10 (byte length), M12 (the minted list is returned) and M13 (`inadmissible` is not a core label; the allocator is a function `zf`).
- **M5, deviation.** `sealed(H)` and `dead(I)` carry duplicate-free lists in fact order, not canonically sorted lists. MC-T6′ therefore compares them as sets (`ResEquiv`). With sorted lists, `ResEquiv` would be equality on these labels.
- **M11 not applied (D-E0).** E₀ is F-006's total-binding charge, independent of `u`. T4, T10a′ and T14′ hold for that charge. They are not proved for the FS-12.7 table.
- **M12 batch placeholders (C12).** Batch placeholders are not core syntax. A batch names minted Idents directly. Admissibility is checked first (M13).
- **M14 not applied.** There are no templates, installation scripts, `Runs_τ` or relation `A`. This is why T10b, T10c, T11, T12′–T24 and T16/T22 were not attempted.
- **Forced choices.**
  - C11: ties in step 9 are broken by list order (U-a).
  - `fuel` reads the first `GRANT(g, …)` in list order (U-b).
  - `findOp` reads the first `OP(o, …)` (U-b).

### 2.2 Where proved statements differ from §8′

- **MC-T6′.** `outcome_dependence` assumes `DepHyp`, which is (a)–(g) plus the following:
  - (a⁺) `findOp` returns `code` in both states;
  - (c⁺) at most one `GRANT` per Ident in each state;
  - (o) two guards in `𝒢_W(σ₁)` with the same `n` are equal;
  - (wf) `W ⊆ Rd` and the `Dl`/`In` keys are in `W`;
  - (e) `F₁|h = F₂|h` as row lists. C-4.1 states (e) as sets.

  The logic is any logic that is local in the sense of FS-4.4 (`Local`); `local_L0` proves it for L₀.

  The conclusion has two parts:
  - The labels are equal, with `sealed` and `dead` payloads compared as sets. On success, `Z` and `outs` are equal, and `Δ⁻`, `Δ⁺` are equal as sets.
  - `F|Rd` structures are equal, so every program-side E₀ charge is literally equal. Guard charges are equal by `guardStep_congr`, inside the proof; they are not exported as a separate conjunct.

  (a⁺), (c⁺) and (o) hold in reachable states (`op_unique`, `grant_unique`, `inv_order`). (wf) holds for installed code by MO2's `codeOK`, but no Lean corollary for reachable states was written.

  The row-list form of (e) is strictly stronger than the set form. Closing the gap needs L₀ evaluation to be invariant under permutation and duplication of rows. That is plausible: atoms use membership and domains are deduplicated. It is **not proved**.
- **Inv-ENT (U-e).** FS-8's "minted by an invocation" depends on the history. The proved state form is: every value Ident of a user fact is a registered head, or it is a non-genesis Ident that is not the Ident of any `OP`, `GUARD` or `GRANT` fact.
- **MC-T21(a)** is stated per working state, with the hypothesis that every `GRANT(g, …)` has `kind = state`.
- **MC-T14′(c)** is stated with "every other failing guard has larger `n`", not "every earlier guard passes".

## 3. Under-specifications and refutations (for the C-4.1 editor)

| # | Issue | Evidence | Minimal repair |
|---|---|---|---|
| U-a | FS-7 step 9 "first such result in `n` order" is undefined when two failing guards share `n`. FS-9.2 ("any states") and MC-T2c ("every state") are false for set-valued states that violate Inv-ORDER | `Cex.tie_same_facts_different_label`: same facts, same Alloc; `violation(9)` versus `violation(10)`. For T2c, swap the Idents of two identical-code guards: π fixes σ, but the label must move | Restrict FS-9.2 and MC-T2c to states that satisfy Inv-ORDER, or break ties in step 9 by the least guard Ident |
| U-b | FS-7 step 1 "fix code" is ambiguous with several `OP(o, …)` facts. "fuel from `GRANT(g, …) ∈ F`" is ambiguous with several `GRANT(g, …)` facts | `Cex.fuel_same_facts_different_label`: `budget(9)` versus `violation(9)` | Add "at most one `OP`/`GUARD`/`GRANT` per Ident" to FS-9.2's hypotheses (it holds in reachable states, `op_unique`, `grant_unique`), or make it a state well-formedness condition |
| U-f | FS-9.2 takes `code` from an arbitrary state, where FS-5.2 (`W ⊆ Rd`, delta heads in `W`) need not hold. Without it, `Δ⁻` can touch heads outside `dep` | (proof needs `wf`) | Say "`code` passes FS-5.2", or restrict to reachable states |
| U-d | FS-9.2(e) "`F₁|dep = F₂|dep`" (sets) needs L₀ to be invariant under permutation of rows (for `outs` and for the order of query results) | proved only in row-list form | Prove permutation invariance of L₀, or define `outs` as sets |
| U-e | Inv-ENT "minted by an invocation" depends on the history | `inv_ent` (state form) | State Inv-ENT in state form, as above |
| U-c | MC-T16 "constant-size keys and values": if constant in bytes, a blob of `n` entries costs about `n/log n` cells with `w_H = Θ(log n)`, so `g = n/log n = o(n)` satisfies `wbits`. If constant in 64-bit cells, the key space is finite and the map is bounded, so the claim is vacuous (`g ≡ 1` works) | paper argument | State key and value sizes as `Θ(w_H)` bits (constant in `w_H`-cells) and `n` unbounded |
| — | MC-T2c and FS-9.2 for reachable states are likely true. MC-T6′'s list-model proof is the template | — | — |

## 4. Axiom audit

`lake build` succeeds (94 jobs). `lake env lean Audit.lean` prints, for all 41 new C41 names, only `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx` and no custom axiom. `grep` finds no `sorry` or `admit` under `C41/`.

## 5. Files (`formal/lean/Quintessence/C41/`)

| File | Contents |
|---|---|
| Logic, LogicProps | L₀ under M7–M10, with `⊥` semantics; locality (T4); renaming genericity (T10a′) |
| Core | Model-C4.1: facts with sequence numbers, MO1–MO10, H1/H2, `metaCommit`, `invoke` steps 1–10, `L0` |
| Checks | the F-006 runs (T2, T5(c), T6′), and Z4/Z5 (T21(b), T8′(e)), by `rfl` |
| Inversion | `invoke_ok`, `metaCommit_ok`, `applyOps_induct`, `pickMin` lemmas |
| Invariants, Preservation | the bundled invariant `Good` (Inv-META, ID, ENT, ORDER, CONSENT, COSCOPE, uniqueness, no orphan); preservation; `MetaInv_reachable` |
| Identity | T2 and T2b(b) |
| Sealing | T3 and T8′(c, d) |
| Frame | T5 |
| Dependence, DependenceCex | T6′, and the two "any states" counterexamples |
| Sovereignty | T7, T8′(a, b), T9′, T14′ and T21(a) |
