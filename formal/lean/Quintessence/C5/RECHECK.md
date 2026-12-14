# C-5.2 RECHECK status (Lean, phase 1)

Spec: written against `foundations/candidates/C-5.2.md` (draft 3), §3.3 RC-1..RC-37; now
tracked against **`C-5.3.md` (draft 4)**, which per the coordinator leaves L₅, Β₅, E₅, FS-7,
M-in and WF_T unchanged. Module docstrings still cite C-5.2 section numbers (Δ…).

### Impact of C-5.3 on these definitions

* **E-13(a)** (each `δ_o` and `WF_T` is its own guard-list member, never conjoined): no
  definition changes. `Run.code8` already has `WF_Seq` as a separate member `(lShape, wfSeq)`
  of `G`; `firstFail` evaluates each member alone. `e7_alone`/`e7_conj` are a machine-checked
  witness that the rule is necessary (conjoining changes the active domain).
* **W-4** (`T_R` = max over presentations of Σ time, for Set/Map runs): not affected — `w_ρ`
  and `T_R` are not modelled here (RC-26 open). Any later port must follow W-4.
* **Collisions gone; `H : String → String`.** No collision notion is modelled (`AdmH` only
  fixes a 32-byte output length and is assumed by no theorem; it could be deleted). `H` stays
  `Str → Str` = `List UInt8 → List UInt8` because FS-1 `Str` is a byte string in the model;
  see spec issue 1. All theorems are for every `H`, so nothing depends on the choice. Lean 4.36 core, no
`sorry`/`admit`/`axiom`/`native_decide`. Axiom audit: `C5/Axioms.lean` (all key theorems use
only `propext`, `Classical.choice`, `Quot.sound`).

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
| `C5/Axioms.lean` | `#print axioms` | 244 |

## Results outside the RC table

| Claim | Lean name | Status |
|---|---|---|
| Fix 61 order on Bool/Int/Str/Prin is a total order | `leVal_refl`, `leVal_total`, `leVal_antisymm`, `ltVal_trans`, `leVal_trans` | done |
| New ops ⊥ on Ident/Prin; invariant under every renaming; `=` reads Ident equality only | `build_bot_of_identPrin`, `ops_ren_invariant`, `mulV_ren`, `catV_ren`, `serV_ren`, `hashV_ren`, `eqV_ren_iff` | done |
| Conservativity: an L0E formula/query, embedded in L₅, evaluates as in L0E (args all atoms), every `H` | `eval_up`, `evalQ_up`, `eval_up_L0E`, `evalQ_up_L0E`, `eval_atomArgs`, `evalQ_atomArgs` | done (evaluation level; invoke-level conservativity open) |
| M-in injective per argument type (Fix 48) | `inC_inj`, `inArgs_inj`, `seqRel_inj`, `mapRel_inj` | done |
| Honest `in(a)` passes FS-7 step 2 | `inC_matches` | done |
| Concrete run: install template with `Seq(Str)` arg and `++`, invoke, observe | `run_commitA`, `run_commitB`, `run_invoke`, `run_observe`, `run_reachable` | done (stand-in `H`, zero cost) |
| Domain guard separate (E-7): malformed / gapped `Rel` pass step 2 and fail the shape guard; conjoining a domain sentence changes its meaning | `run_dup_shape`, `run_gap_shape`, `run_sort_malformed`, `e7_alone`, `e7_conj` | done (concrete) |

## RC table

| RC | Item | Status | Lean names / note |
|---|---|---|---|
| RC-1 | 𝓛0 well-formedness decidable, linear | open | `Formula.progOK`, `sigOK` (Core) are decidable `Bool` checks; the linear-time claim and the argument-context test are not stated |
| RC-2 | 𝓛1 genericity of `eval`, `evalQ`, E₀ | partial | `eval_generic`, `evalQ_generic` (Generic) cover `ARG_i`, new terms, lets, ⊥-valued lets, in the exact form `D' = D.map π`, `S'(π r) = π(S r)`. E₀/E₅ half open (cost not ported) |
| RC-3 | 𝓛6 locality | open | |
| RC-4 | 𝓛6′ set-extensionality (CAT over a set) | open | needs CAT order-independence (`sortByKey` permutation lemma) |
| RC-5 | 𝓛2 polynomial data complexity | open | [IA] only by spec |
| RC-6 | E₀ properties | open | E₅ not ported (`Logic5.cost` is a parameter) |
| RC-7 | FS-12.7 row lemmas | open | |
| RC-8 | Evaluator totality / termination; `decide` on concrete runs | done | `evalT`, `evalD`, `eval`, `evalQ` (L5) are total structural definitions with `H` a parameter; let bound to ⊥ by `setE`; concrete runs by `rfl` in `Run.lean` (kernel, ~4 s) |
| RC-9 | Hyp-E | open | [IA] only |
| RC-10 | Determinism / mint renaming | open | |
| RC-11 | Invocation set-ext. and equivariance; reachability under renaming | open | `inC_ren`/`inArgs_ren` give the argument half only |
| RC-12 | Response guarantees MC-T28 | open | |
| RC-13 | FS-8 invariants | open | |
| RC-14 | FS-9.1 frame | open | |
| RC-15 | FS-9.2 outcome dependence | open | |
| RC-16 | Foreign verdict dependence | open | `conParams` gives constraints no arguments (definition only) |
| RC-17 | Permanence, revocation | open | FS-6 copied unchanged into `C5/Core.lean`; not re-proved |
| RC-18 | Fuel | open | |
| RC-19 | Th-NV | open | |
| RC-20 | Th-G over domains; NO-1; NO-2; non-vacuity | partial | NO-1: `inC_ren`, `inArgs_ren`. NO-2 (domain closure): `d1_equivariant` (D1 sentence = no head ref, no `invoked`, no Ident constant). Th-G itself and non-vacuity open |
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
| RC-32 | MC-T14′(c) | open | needs E₅ |
| RC-33 | Template / run-class lemmas | open | |
| RC-34 | Invocation lemmas incl. C-4.1-CTX-O | open | |
| RC-35 | Invocation vectors on the new `invoke` | open | |
| RC-36 | E-Alloc | open | `litsI` includes Idents in `Rel` tuples (definition) |
| RC-37 | MC-T16 / G1c truth | open | |

**Counts: done 1 (RC-8), partial 2 (RC-2, RC-20), open 34.**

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
4. **CAT and the key order.** LET-CAT's result depends on sorting keys by `<`; correctness
   relies on `<` being total and strict on the key sort (proved here for Int/Str as part of Fix 61),
   but the spec does not state that CAT is independent of enumeration order. Without that lemma
   genericity is only provable in the exact (`D.map π`) form, and RC-4 is not mechanical.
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
