# F-006: Machine-checking C-4's freeze theorems (§8, MC-T1–MC-T15)

**Status:** Finding. Lean 4.36 core, no Mathlib, no `sorry`, `admit` or custom `axiom`.
**Code:** `formal/lean/Quintessence/C4/` (10 files, about 4,000 lines). Imported from
`formal/lean/Quintessence.lean`. Axioms are audited in `formal/lean/Audit.lean`.
**Subject:** `foundations/candidates/C-4.md`, §7 (FS-0 to FS-15) and §8.

**Verdict.** C-4 is **not ready to freeze as written**.

- Five §8 targets are false for the literal FS text. Each has a concrete reachable run of the literal model `F4`, checked by kernel evaluation:
  - MC-T2: Inv-ID, Inv-FRESH and Inv-NORES;
  - MC-T5: Inv-STATE;
  - MC-T6: FS-9.2.
- Two small repairs, R-ID and R-DOM (§2), restore every refuted invariant except FS-9.2. With them, MC-T1, T2, T3, T4, T5, T7, T8, T9, T10(a) and T14 are proved.
- FS-9.2 needs a statement change (R-DEP).
- MC-T15's justification ("near-trivial") is wrong as stated. T6 (Th-K), T10(b,c), T11, T12 and T13 were not attempted.

## 1. Table of §8 targets

| MC-T | Target (§8) | Status | Lean names (namespace `Quintessence.C4`) |
|---|---|---|---|
| T1 | `MetaInv_reachable` (Inv-META) | **Proved** (any logic, any core; no repair needed) | `MetaInv_reachable`, `good_reachable` (Invariants.lean) |
| T2 | Inv-ID, Inv-NORES, `minted_not_in_state` unconditionally; T2b determinism | **Refuted as written**; **proved after R-ID** (+ NORES restated); T2b **not attempted** | Refutations: `Cex.inv_id_false`, `Cex.minted_in_state`, `Cex.nores_meta_false`, `Cex.nores_false`. Repair check: `Cex.nores_repaired_blocks`. Proofs: `inv_id`, `minted_not_in_state`, `never_reminted`, `no_resurrection` (Identity.lean) |
| T3 | Inv-SEAL, Inv-FROZEN; R2-T1 corollary | **Proved** (no repair needed) | `inv_seal`, `inv_frozen`, `frozen_seals_steps`, `frozen_writer_set_fixed` (Sealing.lean) |
| T4 | Locality of L₀ | **Proved** (both domain readings), plus cost locality | `locality`, `cost_locality`, `query_locality` (LogicProps.lean) |
| T5 | FS-9.1 Frame and Inv-STATE, no `Local` hypothesis; `domain_dependence_breaks_frame` false | Frame **proved** (both readings); Inv-STATE **refuted** under the literal domain and **proved after R-DOM** (and for constraints mentioning neither `principal` nor `invoked`) | `frame`, `eval_params`, `inv_state` (Frame.lean); `Cex.inv_state_false`, `Cex.inv_state_repaired_blocks` |
| T6 | FS-9.2 outcome dependence; Th-K for A0–A5 | FS-9.2 **Refuted**; Th-K **not attempted** | `Cex.dep_false` |
| T7 | Sovereignty; `orphaned_veto` false | **Proved**, and stronger than §8: holds in *every* state, not only K-reachable ones | `sovereignty`, `no_orphaned_veto` (Sovereignty.lean) |
| T8 | Inv-CONSENT + verdict dependence on `F|(H_g ∪ C_g)` | **Proved** | `inv_consent`, `foreign_verdict_dependence` |
| T9 | `removal_admitted`, `no_store_wide_brick` | **Proved** | `removal_admitted`, `no_store_wide_brick` |
| T10 | (a) L₀ equivariance; (b) Th-G; (c) `canonicalListing` not accommodated | (a) **Proved**, for injective renamings fixing constants, eval, cost and queries; (b, c) **not attempted** | `eval_generic`, `cost_generic`, `evalQ_generic` (LogicProps.lean) |
| T11 | Th-NV (diagonal) | **Not attempted** | — |
| T12 | KV map `A^{frozen,transparent,strict}` | **Not attempted** | — |
| T13 | Ticket dispenser `S_tk` | **Not attempted** | — |
| T14 | Fuel bound; exhaustion ⇒ `budget(c)` deterministically | **Proved** | `fuel_respected`, `fuel_exhaustion`, `guardStep_none` |
| T15 | T-UPG: a conservative upgrade preserves correctness, with E₀ × c | **Not proved. §8's argument is wrong as stated** (§3.4). No Lean counterexample was built | (the key step is `fuel_exhaustion`) |

Totals:

- **Proved:** T1, T3, T4, T7, T8, T9 and T14 in full; T2 after R-ID.
- **Proved in part:** T5 (Frame in full; Inv-STATE after R-DOM) and T10 (part a).
- **Refuted as written:** T2, T5 (Inv-STATE, literal domain) and T6 (FS-9.2).
- **Not attempted:** T2b, T6 (Th-K), T10(b, c), T11, T12, T13 and T15.

## 2. Repairs (each is a switch in the model; both have a Lean check that it blocks the attack)

- **R-ID** (`Core.metaDead`, model simplification C9). Every Ident that a meta-commit inserts must already be live, be minted in that commit, or be a genesis Ident. This covers:
  - MO7's co-scope `C`;
  - constants in MO2 and MO5 code;
  - grant head sets.

  FS-6 MO7 says "`C` is any set of heads". That lets an unallocated Ident enter `live(F)`:
  - `inv_id_false`: Inv-ID fails.
  - `minted_in_state`: the Ident is later minted while the pre-state names it, so Inv-FRESH fails.
  - `nores_false`: a dead Ident is resurrected.

  `nores_repaired_blocks` shows that the repaired core rejects the resurrecting commit.
- **R-NORES restatement.** Inv-NORES must exclude the distinguished Idents. As written, "heads included" makes meta heads count, and they never die (`nores_meta_false`). The proved form (`no_resurrection`) assumes `i ∈ Alloc` and `i ∉ genesisIds`.
- **R-DOM** (`L0 false`, Logic L7). The local domain's parameter part `vals(π̄)` must contain only the parameter values that the formula *mentions*. The literal FS-4.3 puts *all* of them in it, including `invoked`.

  `inv_state_false` is a run where this breaks Inv-STATE:
  1. A state constraint `∃x.¬N(x) ∨ ¬∃y.N(y)` is installed.
  2. An invocation is admitted because its `invoked` value is a witness for `∃x.¬N(x)` at commit time.
  3. The resulting reachable state violates the constraint.

  `inv_state_repaired_blocks` shows that the repaired core rejects the same commit.

  Inv-STATE also needs state constraints that mention neither `principal` nor `invoked` (`StateC` in Frame.lean). Otherwise "holds in a state" has no single meaning (U-6).
- **R-DEP (statement change, not built).** FS-9.2 fails because FS-7 step 7 (`dead`) tests `i ∈ live(F)`, which is a *global* property of `F`.

  `dep_false` is a counterexample. Two reachable states agree on:
  - `F|dep(o)` (here empty);
  - the guards meeting `W(o)`;
  - every OP, SEAL and REL fact;
  - `Alloc`.

  The states differ only in a head outside `dep(o)`, which a third party changed through its own sealed program. The same invocation returns `ok` in one state and `dead(12)` in the other.

  Fix options:
  - add `live(F) ∩ idents(args, w)` to `dep(o)`;
  - or restrict step 7 to `Rd(o) ∪ W(o)`.

  `dep(o)` also omits `W(o)` itself (delta formulas read `h^pre` of written heads only through `Rd`, but the effective delta and the dead check read `F|W(o)`), the program's own OP and SEAL facts, and `Alloc`.

## 3. Faithfulness notes

### 3.1 Model shape
- **Parameterisation.** `Core` is parameterised by a `Logic` record. MC-T1, T2, T3, T7, T8 (Inv-CONSENT), T9 and T14 are proved for *every* logic, as F-004 did.

  Everything that §8's closing note says must be about L₀ uses the deep embedding `L0 lit`:
  - T4, T5, T10a and the verdict half of T8;
  - the deep embedding has a `Formula` AST with `rel`, `wit`, `xrel`, `eq`, `lt`, `invk`, `neg`, `conj`, `disj`, `ex`, `all`, `ifp`, `tc`, `count` and `sum`;
  - it has the local-domain semantics and the E₀ step cost.
- **Literal and repaired cores.** `F4 = ⟨L0 true, metaDead := false⟩` is the literal FS text. `F4r = ⟨L0 false, true⟩` is the repaired core. Every counterexample runs `F4`.
- **Doc comments.** Each definition in `Core.lean` cites its FS clause: MO1–MO9, FS-7 steps 1–9 and FS-8.

### 3.2 Simplifications

These are documented in the files.

**Logic (L1–L7):**
- L1: sorts are dynamic.
- L2: minted terms take variable tuples.
- L3: undefined terms (U-L1).
- L4: string length is measured in characters.
- L5: IFP and TC are computed with fuel, using the domain size as the bound.
- L6: E₀ is charged under total bindings. This is an upper bound on FS-12.7, and it is deterministic and compositional.
- L7: the local domain has two readings.

**Core (C1–C9):**
- C1: lists stand for sets.
- C2: the allocator's choice is an explicit input.
- C3: typing is reduced to arity.
- C4: `|args|` is counted in values.
- C5: FS-6's "constraints in scope are evaluated (none are)" is not executed.
- C6: `unname` is always authorised.
- C7: `removeGuard` deletes exactly the fact it found.
- C8: a guard whose grant is missing gets fuel 0. This case is unreachable (`no_orphaned_veto`).
- C9: the R-ID switch.

### 3.3 Where theorems differ from §8's wording
- **T7.** Proved for *all* states, not only K-reachable ones. This is stronger than §8.
- **T9.** `removal_admitted` assumes the guard is the one the core's lookup finds for its Ident. Own guards that name a frozen head are excluded: that is Inv-FROZEN, so §8 should say so.
- **T10(a).** Proved for injective renamings that fix the constants in the formula, which covers permutations. Equivariance covers `eval`, `cost` and query answers.
- **T14.** Stated per guard:
  - (a) an evaluated foreign constraint was charged ≤ `b₀ + b₁·|Δ|scope|` and held;
  - (b) if every earlier guard passes, an over-fuel touched foreign guard yields exactly `budget(c)`.

  Determinism is structural: E₀ is a function, and by `cost_generic` it is invariant under the allocator's choice of Idents that the constraint does not name.

### 3.4 MC-T15 (T-UPG)
§8 calls T15 "near-trivial, because every clause of A refers to formulas only through their semantics and their E-cost". That is false in C-4:

- Fuel is denominated in E₀-steps, and the cutoff `fuel < cost` is checked at commit time (FS-7 step 8; see `fuel_exhaustion`).
- A conservative upgrade that multiplies E-charges by `c > 1` can therefore turn an admitted commit into `budget(c)`. This happens whenever `cost ≤ b₀ + b₁·k < c·cost`.
- That changes the outcome relation, so the correctness relation is not preserved.

T-UPG needs one of the following:
- fuel rescaled by `c`;
- fuel stated in L-independent units;
- a hypothesis of "no fueled foreign guards".

## 4. Axiom audit
`lake env lean Audit.lean` reports exactly `[propext, Classical.choice, Quot.sound]` for all 31 audited C-4 names: every headline theorem and counterexample in the table. That is the standard core set, and no custom axioms appear. The helper lemmas `cost_generic`, `query_locality`, `frozen_seals_steps` and `guardStep_none` are not listed separately. They are dependencies of audited theorems or are built from the same lemmas.

- `grep` finds no `sorry` or `admit` under `Quintessence/C4/`.
- `lake build` completes (68 jobs).
- Kernel checks of concrete runs use `rfl` and `decide`.

## 5. Under-specifications found (for the C-4 editor)
1. **U-1 (MO7, MO2, MO5).** No liveness or allocation condition on co-scope heads or on constants in code. This is the cause of the T2 refutations, and R-ID fixes it.
2. **U-2 (Inv-NORES).** "Heads included" contradicts the permanent liveness of meta heads. The invariant also omits `i ∈ Alloc`.
3. **U-3 (FS-4.3).** `vals(π̄)` covers all parameter values, including `invoked` and `principal`. This is the cause of the Inv-STATE refutation, and R-DOM fixes it.
4. **U-4 (FS-9.2).** `dep(o)` omits the global `live(F)` read by step 7, and also `W(o)`, the OP and SEAL facts, and `Alloc`.
5. **U-5 (FS-6).** "Constraints in scope are evaluated (none are)" is ambiguous on meta-commits. MO5's installation check is the only evaluation that the model runs.
6. **U-6.** "A constraint holds in a state" is undefined for constraints that mention `principal`, `invoked` or the `pre`, `ins` and `del` heads. The model uses the identity transition, with `principal` set to the installer and `invoked = ⊥`.
7. **U-7 (`unname`).** No authorisation condition is given.
8. **U-8 (`regc`).** "After `regc(h)`" is not defined for heads registered in owner mode and later frozen, if that is allowed. The model freezes only at registration.
9. **U-9.** The arity of `args` is undeclared per program, and FS-2.2 sorts are not tied to the arity that FS-1 declares.
10. **U-L1.** The value of undefined terms (`$i` out of range; a minted term with no mint) is not specified.
11. **U-L2.** FS-12.7's binding-based E₀ charge is under-specified for `¬`, `∨` and nested quantifiers.
12. **U-10 (T14 and T15).** Fuel units interact with conservative upgrades (§3.4).
13. **U-11 (T14).** The statement is close to definitional once FS-7 step 8 is formalised. Its content is the determinism of E₀ and its independence from the allocator.

## 6. Files
- `Logic.lean`: the L₀ deep embedding, the local domain and E₀.
- `LogicProps.lean`: locality and genericity (T4, T10a).
- `Core.lean`: FS-1 to FS-8 (meta-operations MO1–MO9, `invoke` steps 1–9, `Step`, `Reachable`, `F4`, `F4r`).
- `Inversion.lean`: what an admitted commit did.
- `Invariants.lean`: the `Good` invariant (T1, no-orphan, consent).
- `Identity.lean`: T2.
- `Sealing.lean`: T3.
- `Frame.lean`: T5.
- `Sovereignty.lean`: T7, T8, T9 and T14.
- `Counterexamples.lean`: the refutations.
