# C-5.2/C-5.3 RECHECK status (Lean, phases 1 and 2)

Spec: written against `foundations/candidates/C-5.2.md` (draft 3), §3.3 RC-1..RC-37; now
tracked against **`C-5.3.md` (draft 4)**, which per the coordinator leaves L₅, Β₅, E₅, FS-7,
M-in and WF_T unchanged. Module docstrings still cite C-5.2 section numbers (Δ…).

### Impact of C-5.3 on these definitions

* **E-13(a)** (each `δ_o` and `WF_T` is its own guard-list member, never conjoined): no
  definition changes. `Run.code8` already has `WF_Seq` as a separate member `(lShape, wfSeq)`
  of `G`; `firstFail` evaluates each member alone. `e7_alone`/`e7_conj` are a machine-checked
  witness that the rule is necessary (conjoining changes the active domain).
* **W-4** (`T_R` = max over presentations of Σ time, for Set/Map runs): not affected — `w_ρ`
  and `T_R` are not modelled here (RC-26 open). Any later port must follow W-4: for a presentation
  `P`, `T_R^{(w)}(ρ, P) := Σ_t time_R^{(w)}(ρ_P, t)` and **`T_R^{(w)}(ρ) := max_P T_R^{(w)}(ρ, P)`**, the
  only definition (not the sum of FS-12.5's per-step maxima). Phase 2 defines only the host-side
  run charges that E₅ needs: `Cost5.inAllow` (`‖ā‖_u = cells_u(in(ā))`, the measure of FS-12.9's
  additive input allowance) and `Cost5.obsH` (FS-12.6 `obs_H`, decoder charge a parameter).
* **Collisions gone; `H : String → String`.** No collision notion is modelled (`AdmH` only
  fixes a 32-byte output length and is assumed by no theorem; it could be deleted). `H` stays
  `Str → Str` = `List UInt8 → List UInt8` because FS-1 `Str` is a byte string in the model;
  see spec issue 1. All theorems are for every `H`, so nothing depends on the choice. Lean 4.36 core, no
`sorry`/`admit`/`axiom`/`native_decide`. Axiom audit: `C5/Axioms.lean` (all phase-1 and phase-2 key
theorems use only `propext`, `Classical.choice`, `Quot.sound`; checked 2026-12-14).

Status legend: **done** = machine-checked here, in the form stated; **partial** = some halves
machine-checked, the rest open; **open** = not ported (definitions may exist).

## Modules (watchdog peak memory)

| Module | Content | Peak MB |
|---|---|---|
| `C5/Values.lean` | Β₅(H): `·`, `++`, `ser`, `H`, `=`, Fix 61 total order | 311 |
| `C5/L5.lean` | L₅ syntax + evaluator (`ARG_i`, LET-Σ, LET-CAT, new terms) | 304 |
| `C5/Conservative.lean` | L₅ conservative over L0E | 321 |
| `C5/Generic.lean` | Ident-genericity of `eval`, `evalQ` | 355 |
| `C5/MIn.lean` | M-in `in`, injectivity, NO-1, NO-2 | 308 |
| `C5/Core.lean` | FS-2..FS-7 machine with `Rel` arguments, `L5` instance | 318 |
| `C5/Run.lean` | concrete run (Seq arg, `++`, CAT, shape guard), E-7 | 306 |
| `C5/CatOrder.lean` | **phase 2.** RC-4 / spec issue 4: CAT and LET-Σ order-independence | 252 |
| `C5/GenericSet.lean` | **phase 2.** Set-form genericity, set-extensionality, locality (evaluation) | 295 |
| `C5/ObsGen.lean` | **phase 2.** G1b observer half at the observer level (RC-20 partial) | 260 |
| `C5/InvokeUp.lean` | **phase 2.** Invoke-level conservativity: C-5 `invoke` embeds C-4.12's (L0E) | 340 |
| `C5/Cost5.lean` | **phase 2.** E₅ (Δ10 rows, `hc_u`, Fix 55), conservativity over E₀, `obs_H`, allowance | 325 |
| `C5/Axioms.lean` | `#print axioms` (phases 1 and 2) | 111 |

## Results outside the RC table

| Claim | Lean name | Status |
|---|---|---|
| Fix 61 order on Bool/Int/Str/Prin is a total order | `leVal_refl`, `leVal_total`, `leVal_antisymm`, `ltVal_trans`, `leVal_trans` | done |
| New ops ⊥ on Ident/Prin; invariant under every renaming; `=` reads Ident equality only | `build_bot_of_identPrin`, `ops_ren_invariant`, `mulV_ren`, `catV_ren`, `serV_ren`, `hashV_ren`, `eqV_ren_iff` | done |
| Conservativity: an L0E formula/query, embedded in L₅, evaluates as in L0E (args all atoms), every `H` | `eval_up`, `evalQ_up`, `eval_up_L0E`, `evalQ_up_L0E`, `eval_atomArgs`, `evalQ_atomArgs` | done (evaluation level; invoke-level conservativity open) |
| M-in injective per argument type (Fix 48) | `inC_inj`, `inArgs_inj`, `seqRel_inj`, `mapRel_inj` | done |
| Honest `in(a)` passes FS-7 step 2 | `inC_matches` | done |
| Concrete run: install template with `Seq(Str)` arg and `++`, invoke, observe | `run_commitA`, `run_commitB`, `run_invoke`, `run_observe`, `run_reachable` | done (stand-in `H`, zero cost) |
| **RC-4 core / spec issue 4: CAT reads its pairs as a set.** Two lists of generated (key, piece) pairs with the same members (any order, any multiplicity) give the same CAT value, `⊥` included; LET-CAT depends only on the set of candidate bindings; LET-Σ only on the candidate list up to permutation | `catAgg_setEq`, `catAgg_perm`, `catOf_setEq`, `sumOf_perm`; order lemmas `sortByKey_sorted`, `sortByKey_perm`, `eq_of_perm_sorted`, `key_tri_of_ok` | done |
| Fix 61's `<_val` equals FS-1.3's `<` on keys that pass Fix 52 (both `Int` or both `Str`), so reading CAT's key order as either gives the same CAT | `ltVal_eq_ltV_key` | done |
| The two strictness clauses are **necessary**: without "keys of one sort" or "distinct pairs, distinct keys", insertion sort gives different strings on the two enumerations of one two-element set; with them both instances are `⊥` | `mixed_sorts_order_dependent`, `equal_keys_order_dependent`, `strict_instances_bot` | done (concrete) |
| **Set-form genericity** (the C-4.12 form of MC-T10a′): `D′` any permutation of π·`D`, `S′(π·r)` set-equal to π·`S(r)`, `Rel` arguments, witnesses, minted triples as sets (`PRelS`); every `H` | `evalD_rel`, `letEnv_rel`, `dom_relS`, `eval_generic_set`, `evalQ_generic_set` | done |
| 𝓛6/𝓛6′ evaluation halves: locality, set-extensionality (relations and `Rel` arguments as sets) | `eval_congr5`, `evalQ_congr5`, `set_extensionality5`, `set_extensionalityQ5`, `locality5`, `query_locality5` | done (cost halves open) |
| G1b observer half **at the observer level**: on states whose user rows are related by π as sets (`RowsRel`), observer answers are equivariant; with M-in arguments (NO-1) and a D1 domain (NO-2), `arg ∈ Dom ⇒ π·arg ∈ Dom` and the answer on `π·arg` is π·(answer) | `progS_rel`, `observe_generic`, `observe_generic_in`, `g1b_observer`, `observe_setext` | done; reachability under renaming (RC-11) and the accommodation bookkeeping not ported |
| **Invoke-level conservativity.** For any embedding `Emb L L′` (injective on formulas/queries, preserving `eval`, `cost`, `evalQ`, `refs`, `idents` on atom-only parameters), C-5's `invoke` on the embedded state with atom arguments is the embedding of C-4.12's `invoke`: same label, post-state, `Z`, outputs, every allocator choice; an invocation step embeds | `Emb.invoke_up`, `Emb.step_up`; L0E instance `embL0E`, `invoke_up_L0E` (with `hcost`), `invoke_up_L0E5` (`cost₅ := E₅`, **no hypothesis**) | done (invocations; meta-commits not covered) |
| FS-7 step 3 left-hand side unchanged on atom arguments (§3.1(d) "steps 2–4 already charged `‖args‖`") | `argCells_up`, `Emb.tooBig_up`, `Emb.wellShaped_up` | done |
| **E₅ ported** (Δ10): new term costs (Fix 53, per-block `hc_u` Fix 54), `ARG_i` row (A1), LET-Σ, LET-CAT with Fix 55's per-key-cell sort charge; let variables in a separate bound set (Fix 56) | `Cost5.costE5`, `costU5`, `cost5`, `costQU5`, `tcost5`, `hcU`, `catCharge` | definitions |
| **E₅ conservative over E₀** (L0E's corrected `costEC`) on every C-4.12 formula, every `u`, `H` | `costE5_up`, `costU5_up`, `cost5_up`, `costQU5_up` | done |
| `hc_u` non-increasing in `u` | `hc_antitone`, `ceilDiv_anti` | done |
| Domain guard separate (E-7): malformed / gapped `Rel` pass step 2 and fail the shape guard; conjoining a domain sentence changes its meaning | `run_dup_shape`, `run_gap_shape`, `run_sort_malformed`, `e7_alone`, `e7_conj` | done (concrete) |

## RC table

| RC | Item | Status | Lean names / note |
|---|---|---|---|
| RC-1 | 𝓛0 well-formedness decidable, linear | open | `Formula.progOK`, `sigOK` (Core) are decidable `Bool` checks; the linear-time claim and the argument-context test are not stated |
| RC-2 | 𝓛1 genericity of `eval`, `evalQ`, E₀ | partial | Evaluation half **done in the C-4.12 (set) form**: `eval_generic_set`, `evalQ_generic_set` (GenericSet; phase 1's exact-list `eval_generic`/`evalQ_generic` kept). E₅ is now defined (`Cost5`) but its renaming invariance is **not** proved |
| RC-3 | 𝓛6 locality | partial | Evaluation half: `locality5`, `query_locality5`, `eval_congr5`. C-4.12's `locality` also states the cost half; E₅ locality open |
| RC-4 | 𝓛6′ set-extensionality (CAT over a set) | partial | **The moderate (CAT) part is done**: `catAgg_setEq` (CatOrder) and `set_extensionality5`, `set_extensionalityQ5` (relations and `Rel` arguments as sets). C-4.12's `set_extensionalityQ` also states the cost half; E₅ set-extensionality open (it is RC-6's) |
| RC-5 | 𝓛2 polynomial data complexity | open | [IA] only by spec |
| RC-6 | E₀ properties | open | E₅ **defined** (`Cost5.costE5`) and conservative over E₀ (`costE5_up`); `hc_u` antitone (`hc_antitone`). Locality, set-extensionality, renaming invariance and antitonicity of E₅ itself are **not** proved. `Logic5.cost` stays a parameter of `L5`; `cost5 H` instantiates it |
| RC-7 | FS-12.7 row lemmas | open | rows defined (`costE5`); old rows equal C-4.12's on C-4.12 formulas (`costE5_up`); no row lemmas for the new rows |
| RC-8 | Evaluator totality / termination; `decide` on concrete runs | done | `evalT`, `evalD`, `eval`, `evalQ` (L5) are total structural definitions with `H` a parameter; let bound to ⊥ by `setE`; concrete runs by `rfl` in `Run.lean` (kernel, ~4 s) |
| RC-9 | Hyp-E | open | [IA] only |
| RC-10 | Determinism / mint renaming | open | |
| RC-11 | Invocation set-ext. and equivariance; reachability under renaming | open | `inC_ren`/`inArgs_ren` give the argument half; `evalD_rel`/`eval_generic_set`/`evalQ_generic_set` give every evaluator call of FS-7 in set form. The step-by-step `invoke` equivariance is not stated |
| RC-12 | Response guarantees MC-T28 | open | |
| RC-13 | FS-8 invariants | open | |
| RC-14 | FS-9.1 frame | open | |
| RC-15 | FS-9.2 outcome dependence | open | |
| RC-16 | Foreign verdict dependence | open | `conParams` gives constraints no arguments (definition only) |
| RC-17 | Permanence, revocation | open | FS-6 copied unchanged into `C5/Core.lean`; not re-proved |
| RC-18 | Fuel | open | |
| RC-19 | Th-NV | open | |
| RC-20 | Th-G over domains; NO-1; NO-2; non-vacuity | partial | NO-1: `inC_ren`, `inArgs_ren`. NO-2 (domain closure): `d1_equivariant`. **G1b observer half at the observer level**: `g1b_observer` (ObsGen), for any two states with `RowsRel π`, with set-form arguments (`observe_generic`). Open: reachability of π·σ (needs RC-11), the accommodation bookkeeping (`AccKE`, `KFix`, `instantiateL`), non-vacuity |
| RC-21 | G1b′ | open | |
| RC-22 | Cost teeth | open | |
| RC-23 | Four visible accommodations | open | |
| RC-24 | Persistence | open | |
| RC-25 | Syntactic predicates through lets; M10-3 `safe` for `δ_o` | open | `refs`, `usesInvk`, `stateC`, `argRels` etc. recurse through lets by definition (L5/Core); no transfer lemma |
| RC-26 | `w_ρ` existence | open | |
| RC-27 | MC-T21 | open | `Formula.stateC` recurses through lets (definition) |
| RC-28 | MC-T25 sanity | open | Fix 46 is `argAtom`/`argRel` by definition; no MC-T25 checks re-run |
| RC-29 | MC-T8′(f), (g)(i) | open | |
| RC-30 | MC-T28(c) | open | |
| RC-31 | MC-T9′ | open | |
| RC-32 | MC-T14′(c) | open | E₅ now available (`cost5`); not attempted |
| RC-33 | Template / run-class lemmas | open | |
| RC-34 | Invocation lemmas incl. C-4.1-CTX-O | open | |
| RC-35 | Invocation vectors on the new `invoke` | open | |
| RC-36 | E-Alloc | open | `litsI` includes Idents in `Rel` tuples (definition) |
| RC-37 | MC-T16 / G1c truth | open | |

**Counts: done 1 (RC-8), partial 4 (RC-2, RC-3, RC-4, RC-20), open 32.** (Phase 1: 1 / 2 / 34.)
Outside the table, phase 2 adds as done: CAT/LET-Σ order-independence, set-form genericity,
invoke-level conservativity over L0E (with E₅, no hypothesis), E₅ conservativity over E₀.

## Spec issues found while formalising

1. **`H`'s type.** FS-1 `Str` is a byte string; C-5.3 writes `H : String → String`. The model
   uses `Str → Str` on bytes (`List UInt8`); the spec should say whether `String` means FS-1
   `Str` (bytes) or text. Fix 54's cost condition on `H` cannot be stated without a word-RAM
   model; `AdmH` (32-byte output) is defined but assumed by no theorem.
2. **Let variables re-bound inside `ψ`.** Δ9 does not say what happens if a quantifier inside
   `ψ` binds the let variable `y` again. The model shadows (`setE` overrides); the spec should
   forbid it or state shadowing.
3. **"Let bound to ⊥" (Fix 56)** has semantic content only through outputs (dropped by
   `noBot`) and cost; it conflicts in wording with C-4.12's `unboundV` convention (cf. RC-8).
4. **CAT and the key order — SETTLED (phase 2), true as written.** Under C-5.3 Δ9 (P a set;
   `⊥` on keys of two sorts and on two distinct pairs with equal keys; else pieces in increasing
   FS-1.3 `<` order) CAT depends only on the **set** of generated pairs (`catAgg_setEq`), so
   LET-CAT depends only on the set of bindings (`catOf_setEq`), and genericity and
   set-extensionality hold in the set form (`eval_generic_set`, `set_extensionality5`). Both
   strictness clauses are **load-bearing**: `mixed_sorts_order_dependent` and
   `equal_keys_order_dependent` show order-dependence without either. Recommendation for R15
   (wording only): state the lemma ("CAT is a function of `P`") next to Fix 52, since its proof
   uses the one-sort clause, which reads like a sort check rather than an order condition.
   (The coordinator's phrase "Fix 61 order on the key tuple" does not match Δ9: a CAT key is
   one term `k`, ordered by FS-1.3's `<`; Fix 61 is cost-side. On admissible keys the two orders
   coincide, `ltVal_eq_ltV_key`, so nothing depends on the reading. If tuple keys were intended,
   the spec would need Fix 61-style lexicographic order and a per-component one-sort test.)
5. **Query let prefix.** Δ9 "the answer is the assignments satisfying the body" was read as
   satisfying the whole let-formula, with output terms evaluated under the let bindings; the
   output-sort test (FS-5.2(5)) must then see let sorts (`Formula.letSorts`). The spec should
   say so explicitly.
6. **LET-Σ / LET-CAT range.** The binders range over tuples of the active domain (as Σ in
   C-4.12); for `ARG_i` values this is fine because `mvals` now includes every value in an
   argument tuple (Δ2). The spec does not say whether Σ counts a *set* of bindings or a
   multiset of `(key, piece)` pairs; the model uses the set of bindings for Σ and the
   deduplicated set of pairs for CAT (Fix 52's "two distinct pairs with equal keys").
7. **`Rel` values as sets.** Arguments are lists read as sets (`AVal.sem`); FS-1.4
   `cells(R)` is computed over `dedup R`. The spec's `in(Map)` concatenates key and value
   tuples; injectivity needs the key arity fixed by the type (`mapRel_inj` uses it).
8. **Active-domain quantifiers in domain sentences (E-7).** `e7_conj` shows that a
   domain sentence `δ` is not compositional: `δ ∧ φ` may fail where `δ` and `φ` hold, because
   constants of `φ` enter the domain. Δ5's "domain guard is its own guard" is therefore
   necessary, not stylistic; FS-14 / A2–A4 statements that quantify over `δ_o` must use the
   separate-guard reading.
9. **D1 test.** NO-2 needs only "no head reference, no `invoked`, no Ident constant"; Δ6's
   D1 also forbids `WIT_j`, `z_j`, `principal`, which is not needed for equivariance (only for
   the argument context).
10. **LET-CAT cost row wording (phase 2).** Δ10 writes (LET-CAT) as "otherwise as (LET-Σ), with
    `tc(u) + tc(k) + cells(u) + cells(k)` per generated binding". It is not explicit whether
    LET-Σ's `1 +` per generated binding is kept. `Cost5.costE5` keeps it
    (`1 + tc(u) + tc(k) + cells(u) + cells(k)`). The row should be written out in full. No
    theorem here depends on the choice (conservativity concerns C-4.12 formulas only).
11. **Let variables in `B` and the ground test (phase 2).** Δ10 puts a let variable in `B`
    whatever its value; C-4.12's E₀ encodes `B` by "value ≠ ⊥" (`unboundV`, `groundT`), which
    cannot express a `⊥`-valued bound variable. `Cost5` carries the let part of `B` as a separate
    list and treats a let variable as ground in rows (A1)–(A3) (so `y = t` with `y ↦ ⊥` costs
    `1 + tc + tc + cmp` with `cmp = 0`, not the "bare unbound variable" charge). This is the
    reading Δ10 implies but does not spell out for (A2). Quantifiers that rebind a let variable
    remove it from the bound set (shadowing; cf. issue 2). On C-4.12 formulas the bound set is
    always empty and E₅ is E₀ (`costE5_up`).
12. **Invocation conservativity needs no new hypothesis (phase 2, observation).** With atom
    arguments, C-5's FS-7 steps 2–10 coincide with C-4.12's for every allocator choice
    (`invoke_up_L0E5`); in particular step 2's length-and-`zip` test equals C-4.12's
    `sortsMatch` and step 3's `‖args‖` equals `cellsT 64 args` (`sorts_zip`, `argCells_up`). This
    confirms §3.1(d)'s claim that, for atom-only templates, the left-hand sides do not change.
    Meta-commits (FS-6) are not covered (`MetaOpP` carries `Code` with `ASrt`; the embedding of
    `codeOK`'s `asrtOK`/`progOK` tests is not stated).
