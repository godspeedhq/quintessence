# V17: verification-only check of candidate C-5.5 (intended freeze text)

Reviewer: V17 (verification only, the role V16 played for C-5.4). This is **not** an adversarial round. It compares C-5.5's text with V16's findings, with Lean spec issues 13 to 37, and with the Lean source. Its main job is the faithfulness table §1.0F.

Scope:
1. V16 items V-1 to V-8: is each fixed in C-5.5's **normative** text?
2. Lean spec issues 13 to 37 (C-5.5 §1.0L2; `RECHECK.md`): is each resolution sound, and stated normatively where it needs to be? Three judgement calls get closer scrutiny: issues 24, 34 and 36.
3. Faithfulness table §1.0F (66 rows). Sample at least 20 rows, including every EXACT row in the requested areas, and look for normative clauses the model formalises that the table leaves out.
4. [MC-C5] names: do they exist, and do 10 or more statements support the sentences that cite them?
5. Labelling: is anything presented as machine-checked that is not?

Inputs:
- **Read in full:** `foundations/candidates/C-5.5.md` §§0 to 1.0F, 1.0M2, Δ0, Δ2, Δ4, Δ5, Δ8 to Δ10, Δ13, §3.3 and §3.5 to §3.6, plus the L-106, L-108 and L-112 rows; `research/counterexamples/V16-verification-C54.md`; `RECHECK.md` spec issues 13 to 37; `research/methodology.md` §1.
- **Lean source, read only, at `6337c8b`/`4befc34`:**
  - `C5/Values.lean`, from the start through `eqV_reads_ident`;
  - `C5/L5.lean`, the evaluator, `catAgg`, `sumOf`, `catOf`, `letEnv`, `mvals`, `dom`, `evalQ`, `argAtom`, `argRel`, `AVal`;
  - `C5/Cost5.lean` lines 80 to 300, which hold all of E₅, `costQU5`, `obsH` and `inAllow`;
  - `C5/Core.lean`, `guardAuth`, `applyOp` (MO5), `metaCommit`, `guardIdx`, `MetaOpP`, `resolveOne`, `metaCommitP`, `invoke`, `observe`, `sigOK`, `Term.sortOf`, `outSorts`, `binders`, `letOK`, `progOK` and the `L5` instance;
  - `C5/Safe5.lean`, `safe5`, `startOK5` and `safe5_let_start`;
  - `C5/MIn.lean`, `CTy`, `CVal`, `hasType`, `seqRel`, `mapRel`, `inC` and `asigOf`;
  - `C5/ThGOp.lean`, `TmplOp5` and `A0_5` to `T1_5`, plus the hypotheses of `thG_op5_L5E`;
  - the `C5/Persist5.lean` docstring and `tsys5`;
  - the statements of the theorems listed in §4;
  - in `C43/Logic.lean`: `cellsV`, `toInt`, `noBot`, `atomIn`, `env0` and `domOK`.
- **Frozen C-4.12, searched only:** line 817 (𝓛0), line 978 (MO5) and line 1330 (query cost `costQ^u`).

Constraints observed:
- **No Lean, `lake` or build was run.** Every Lean statement here comes from reading source, tagged **[Src]**.
- `quintessence-sealed` was not read, listed or hashed.
- Only this file was created. Nothing was committed or pushed.
- **Concurrency note.** While this check was running, the other agent committed `1bdcd41` ("C-5 Lean phase 12": `KMap5`, `KMapAcc5`, `KMapNV5`, plus RECHECK and `Axioms` updates). Core, L5, Cost5 and Slot5 are unchanged. Everything below is checked against the state C-5.5 cites (`4befc34`, Axioms 351 names). Where phase 12 affects C-5.5, that is noted as a freeze-time refresh.

Classes are R15's and V16's:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim, overstatements included.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Area | Result |
|---|---|
| V16 V-1 to V-8 (and the two nits) | **All 10 fixed in normative text** (§2) |
| Lean issues 13 to 37 | All 25 resolutions are sound. 24 have their reading where they need it. Issue 20's [Def] sits in §1.0L2 and §3.1(i) only (V17-6). Judgement calls (a) to (c) are acceptable (§3) |
| §1.0F: 31 rows checked against source | 29 classifications confirmed. **1 misclassification (F-35, with F-21 and F-24 notes)**, from V17-2. One EXACT row (F-31) matches a defective spec text (V17-1). Four omissions (V17-4) |
| [MC-C5] names | Every [MC-C5] theorem cited exists in committed C5 files. The list of 13 names that `Axioms.lean` does not print is exact, and the count of 351 is right |
| Statement spot-checks (16) | 13 support their sentence. 3 are slightly loose (V17-3, V17-5) |
| Labelling | Nothing unchecked is presented as [MC-C5]. G1b for collections is [IA] (Δ13, NO-15) |

**New findings:**

| Id | Finding | Class |
|---|---|---|
| **V17-1** | Query cost charges output terms under the answer assignment `b ∪ a`, **without** the let-prefix values (C-4.12 line 1330 carried "as before"; Lean `costQU5` the same). A Β₅ operation applied to a prefix variable in an output term is costed on `⊥`. `y·y` with `y := Σ…` costs 2, but the evaluator does Θ(k²) work for a k-cell `y`. Hyp-E's multiplication row then fails, by a ratio that is unbounded in the data | **Non-core** (cost layer) |
| **V17-2** | The model's MO5 (`guardAuth`) checks `cvocab` but not C-5's new 𝓛0 let test (`letOK`). So on the model an ill-formed constraint, one that rebinds a let variable, can be installed and evaluated with shadowing. F-35 (MO5) is not EXACT, and the claims "never arises" (F-21, `letOK_noShadow`) and "identity on well-formed formulas" (F-24, `dropB_self`) hold for program formulas only | **Non-core** (faithfulness misclassification; the deviation is safe for every cited theorem) |
| V17-3 | Δ13's evidence paragraph says "A template may map those atom arguments to `Rel` machine arguments". Read normatively, this contradicts Fix 48: M-in is fixed, and an atom maps to the equal atom. It describes the model, where `TmplOp5.inp` is a free field and the Th-G theorems carry its equivariance as hypothesis `hin` (also `hτ`). §1.0F has no row or note for this | Editorial |
| V17-4 | The table leaves out clauses the model formalises: the FS-4.1 contexts table and constraint vocabulary (`L5.cvocab`, `progOK`'s `!usesInvk`, `argctx_*`); π's action on syntax and states (`Formula.ren`, `renL5E`, `Val.ren`, `AVal.ren`), which G1b's statement depends on; FS-4.4/4.6 (the `Logic5` interface); and the FS-15 statement forms (G1a, G1b, G1b′), whose Lean hypotheses (`hτ`, `hin`, `KFix5`, `hΓ`) are nowhere mapped to FS-15's hypotheses column | Editorial (FT completeness) |
| V17-5 | Three citations are slightly loose. (i) F-24's "identity on well-formed formulas (`dropB_self`)": `dropB_self` is a list lemma, and its composition with `letOK` along `costE5` is [IA]. (ii) Δ9 cites `safe5_let_start` for "removes `y` from the safe context". That is a two-formula concrete instance; the removal holds by definition. (iii) F-52(b)'s "every spec on which an [MC-C5] theorem is instantiated has no failure outcome" stops being true after phase 12 (`SKV`'s `remove` fails with `absentL`), although the singleton form still agrees there | Editorial |
| V17-6 | Stale or misplaced bookkeeping. (i) §3.5's "Label now" column still says [IA] for NO-1 and NO-6, while §3.6 says done (model) and partial. (ii) Issue 20's [Def] of FS-9.2 (f) is stated only in §1.0L2 and in §3.1(i), a risk table, and not in a Δ. (iii) §3.6, L-108 and the counts need refreshing to phase 12 (RC-23 is partial, with K_map done; RC-20 has a stateful non-vacuity witness; Axioms count) | Editorial |

**Counts:** core **0**; non-core **2** (V17-1, V17-2); editorial **4** (V17-3 to V17-6).

---

## 2. V16 items against C-5.5's normative text (scope 1)

| V16 | Verdict | Where, in normative text [Text] |
|---|---|---|
| **V-1** | **Fixed** | Δ6, "What L-112 costs", second bullet: hypothesis **(BS)** stated as a named hypothesis, with "where (BS) fails, no barrier is claimed" and V16's construction. L-112 is scoped to (BS) twice. (BS) is what V16 §5.2 asks for: one state, of size independent of the argument, admitting every graph. Its σ₀ remark for value labels is correct (`idents(arg) = ∅`) [IA] |
| **V-2** | **Fixed** | §3.1(d) now lists exactly: `Emb.invoke_up`, `invoke_up_L0E5` and `sorts_zip` (outcome); `argCells_up` (step 3 at `u = 64`); `costE5_up` and `costQU5_up`; NO-13. It labels the FS-12.6 composition [IA] and says FS-12.6 is not modelled (F-64). §0.2 item 5 carries the [IA] label. §1.0L row 12 gets a note above the table |
| V-3 | Fixed | Δ0 ("no definition, assumption or guarantee … this sentence … are disclaimers"), L-106, §0.2 item 4, Δ11 "What FS-14 is" and FS-14.1's bullet. All of them include FS-0 |
| V-4 | Fixed | Three bracketed supersession notes in §4: the lead item (1), the P-A5 row and the net bullet |
| V-5 | Fixed | Δ8 has the disclosure paragraph. Δ11 option (a), guidance item 3 and option (b)(2) now name `H_dep`. Nit, not counted: the rejected alternative "SHA-512/256 on long inputs" is not total on `Str` either (it has its own length limit); the choice it supports is unaffected |
| V-6 | Fixed | Δ7 and Fix 62: pieces of at most `⌊w/2⌋` bits, three when `w` is odd, at most 9 products. Every partial product fits in `2⌊w/2⌋ ≤ w` bits [IA] |
| V-7 | Fixed | Δ10 "Bindings", second bullet: "with **`t` ground**", and C-4.12's row text quoted |
| V-8 | Fixed | §0.1's tag row is scoped to printed names. §1.0F lists 13 unprinted names. I re-checked them against `4befc34`'s `Axioms.lean` [Src]: none of the 13 is printed, and 45 other names cited in new text are all printed. The count is 351 |
| nits | Fixed | §4 C6 row; Δ7 reason |

---

## 3. Lean spec issues 13 to 37 (scope 2)

Every "Matches" claim in §1.0L2 that I checked is true of the source [Src]: 13 (`Query.progOK` runs `letOK (q.xs)`), 14 (`binders` omits `X`), 16 (`costE5_anti` needs `1 ≤ u`), 18, 20 (`argIdents`), 21 (`Commit5.subst` through `AVal.ren`), 30 (`stateC`), 31 and 32 (`guardIdx`, `installOpS`/`installGuardS`, `resolveOne`), 34 (`unsetG`) and 36. The kinds are right. Placement is normative for 13, 14, 16, 21, 24, 30 and 34 (Δ1, Δ4, Δ9, Δ10, Δ13), and for 18 and 37 (§3.3 RC rows, which restate theorem hypotheses). The exception is issue 20 (V17-6(ii)).

**(a) Issue 24: Th-G kept for collection spec arguments, with NO-15 open.** [Text; IA]
- **Labelling is compliant.** `methodology.md` §1 requires an unproved claim to carry Informal argument or Conjecture. Δ13 says "For collection-typed specification arguments, G1b is **[IA]**". NO-15 is labelled "[IA] (Δ13); the atom case is [MC-C5]". RC-20 is "done, **for atom-typed specification arguments**". L-108 lists NO-15 as open. Nowhere is the collection case presented as machine-checked.
- So a frozen text that states G1b for collections with a split label is acceptable under the rules. C-4.12 itself froze with an open conjecture (MC-T16).
- **Soundness of the [IA]:**
  - The new [Def] readings in Δ13 match `CVal.hasType`, including the functional-graph condition on `Map`.
  - The Lean Th-G proofs read arguments only through `sortsMatch`, `filterMap Val.ident?` and the hypothesis `hin` (`ThGOp.A3_5`, `thG_op5_L5E`).
  - Replacing these with `CVal.hasType`, `CVal` Idents and `inArgs_ren` needs `hasType (π·a) ↔ hasType a`. That holds because π maps Idents to Idents and is injective [IA].
  - So RECHECK's "go through unchanged" is plausible and M-9 is mechanical.
- **Recommendation, not required by the rules:** discharge NO-15 before the freeze if it is cheap. G1b on collections is the guarantee R-ARG exists for. Otherwise FS-15's hypotheses column should carry the split label explicitly.

**(b) Issue 34: a let variable is not a safe TC start.** Sound.
- `safe` is used only to bridge the corrected and uncorrected TC readings (M10-3).
- A let value need not lie in `D`, so a TC from it can differ between the two readings. Excluding it is the minimal rule that makes `evalD_eq_of_safe5` hold.
- Δ9's list (quantifier, IFP, `#`, `Σ`, the let's `x̄`, `$j`) matches `safe5`/`startOK5` exactly: TC bodies are TC-free, and query outputs never reach `safe5`, which is applied to sentences.
- It narrows only what counts as safe, so no admitted formula changes meaning.

**(c) Issue 36: an unresolved slot stands for itself; C-4.12 fails the step.** Sound as recorded.
- FS-11.1 is unchanged, and C-4.12's "ill-defined placeholder … is a failure of the script" is in force [Text, Δ4].
- The model's class of syntactic templates is a superset of C-4.12's. That strengthens universally quantified results (G1b′ `not_acc_cl_syn5`, and Th-G over `STmpl5`).
- The risk is only to positive accommodations. Phase 12's `KMapS` binds all four slots it uses (`kslots5` = 2000 to 2003, each to `#(0, j)`) [Src, `KMapAcc5.lean` lines 90 to 133], so it does not rely on an unresolved slot.
- Keep M-12 optional, but the freeze text should require that every positive RC-23 accommodation uses only resolved slots. One sentence in F-47 would do.

---

## 4. Faithfulness table §1.0F (scope 3)

### 4.1 Rows checked against source

All of these are [Src].

| Row | Claimed | Verdict | Evidence |
|---|---|---|---|
| F-3 `=`, `<` | EXACT | **confirmed** | `evalD` `eq` is false on `⊥`; `ltV` |
| F-5 `·`, `++`, `ser`, `leb` | EXACT | **confirmed** | `mulV`, `catV` and `serV` match Δ8. `lebAux` with fuel `n+1` gives minimal LEB128 for every `n` (stops at `< 128`), not only on examples |
| F-6 `H` | DEV | confirmed | `hashV`; `AdmH` assumed nowhere |
| F-9 `cells_u` | DEV | confirmed | `cellsV` `Str`: `1 + 8|s|/u`; `cellsA` over `dedup` |
| F-12 query, prefix, sorts | EXACT | **confirmed** | `letEnv` follows leading lets only; `outSorts` uses `xs ++ letSorts`; `query_prefix_distinct` |
| F-13 signature test | EXACT | **confirmed** | `sigOK` |
| F-14 let test | EXACT | confirmed **for programs and queries** | `letOK`, `binders`. It is called from `Formula.progOK` and `Query.progOK` only. See F-35 |
| F-16 parameters, `ARG_i`, `$i` | EXACT | **confirmed** | `argAtom` is `⊥` on `Rel`; `argRel` is `[]` on an atom or out of range |
| F-17 `mvals`, `dom` | EXACT | **confirmed** | `ars.flatMap (argRel P i).flatten`; `domOK` drops `⊥` |
| F-19 LET-Σ | EXACT | **confirmed** | `sumOf` with `toInt` (non-`Int` and `⊥` count 0) |
| F-20 LET-CAT | EXACT | **confirmed** | `catOK` (both strictness clauses on the list), `dedup`, distinct-key test, `sortByKey` under `ltV`, `""` on `∅` |
| F-21 `⊥` lets | EXACT | confirmed for the evaluator. **The note is wrong for constraints** (V17-2) | `setE` |
| F-22 query answer | EXACT | **confirmed** | `evalQ`: filter, `letEnv`, `noBot` |
| F-23 predicates, `stateC`, `safe5` | EXACT | **confirmed** | `let_transfer5`, `letCat_transfer5`, `safe5` |
| F-24 bindings and ground | EXACT | confirmed as a definition; note loose (V17-2, V17-5(i)) | `ground5`, `unb5`, `Bl`, `dropB` |
| F-25 term costs, `hc_u` | EXACT | **confirmed** | `hcU u s = 1 + ⌈(|s|+9)/64⌉·⌈32/u⌉` is Fix 54. `hash` charges `hcU` on `Str` only. `mul`, `cat` and `ser` rows are verbatim |
| F-26 row (A1) | EXACT | **confirmed** | `atomCost5`: a ground `⊥` gives 0 matches |
| F-29 LET-Σ cost | EXACT | **confirmed** | `2 + E(φ) + Σ_gen(1 + tc + cells) + E(ψ, y ↦ v)`, `U` over `φ` and `u` minus `x̄` |
| F-30 LET-CAT cost, Fix 55 | EXACT | **confirmed** | `catCharge = (|P_a| + Σcells κ)·clog2(|P_a|+1) + cells v`, with `P_a` `dedup`'d |
| F-31 query cost | EXACT | **confirmed against the literal text**, but the text is defective (V17-1) | `costQU5` charges `tcost5 u H P a t` with `a` lacking the prefix values |
| F-32 `E₅^u` | DEV | confirmed | `u = 0` |
| F-35 MO1 to MO10 | EXACT | **misclassified: DEV** (V17-2) | `guardAuth`'s `vocabOK := L.cvocab code && …`. MO5 has no `letOK`, but FS-6 MO5 needs "a constraint sentence (FS-4.2)" and Δ9 makes the let test part of FS-4.2 well-formedness |
| F-36 `install(I)` | EXACT | **confirmed** | `guardIdx (installFails …) 0 ops` |
| F-37 placeholders and item 37 | EXACT | **confirmed** | `installOpS`/`installGuardS`, `resSub5`, `Code.subst`; slot keys excluded from `litIdents`; a failed resolution gives `unauthorized i` |
| F-38 admissible choice, `lits` | EXACT | **confirmed** | `fresh (alloc ++ live ++ litsI)`; `AVal.idents` flattens `Rel` tuples |
| F-40 FS-7 | EXACT | **confirmed** | Steps 2 to 4 order and content match Δ4 (0-based `Wsig` index). Step 9 uses `conParams` |
| F-41 observer | EXACT | confirmed | `observe`, `p₀ = .prin 0` |
| F-43 M-in | EXACT | **confirmed** | `inC`; `seqRel` 1-based `Int`; `mapRel` keys first; `asigOf` |
| F-44 FS-13 types | DEV | confirmed | Empty component lists are allowed |
| F-49 A0, A1(i)(iii)(iv), A5, T1 | EXACT | **confirmed** as copies, but see V17-3: `TmplOp5.inp` is not tied to `MIn.inC` | `A0_5`, `A1_5`, `A5_5`, `T1_5` |
| F-52 A3 | DEV | confirmed | The failure clause is in membership form. Note refresh needed (V17-5(iii)) |
| F-61 persistence | EXACT | confirmed | `tsys5` over `invoke`/`metaCommitP`, `Valid := Reachable`; generic layer reused |

**F-39 (allocator class `Adm5`)** is DEV and is not contested. FS-0's history allocators are RC-36's open half.

**Counts after correction:** EXACT 42, DEV 18, ABSENT 6. The table also needs F-31's note (V17-1) and the omitted rows (V17-4).

### 4.2 V17-1 in detail (Non-core) [Src; CEx-hand; IA]

**What the text and the model say.**
- Frozen C-4.12 line 1330: `costQ^u({ū : φ}) := 1 + E(φ, ∅) + Σ_{b ∈ gen(φ, ∅)} Σ_{a} (1 + Σᵢ tc(uᵢ, b ∪ a))`.
- C-5.5 Δ10 keeps "the output terms are charged by `tc` as before, and let variables cost 0".
- Δ9, however, reads `val(ū)` under `b` **extended by the prefix values**.
- `b` binds only `x̄`. So in the cost, a prefix variable `y` is unbound and denotes `⊥` (C-4.12 line 817: "Free variables … denote ⊥").
- Lean is the same: `costQU5` evaluates `tcost5 u H P a t`, and `a` comes from `enumE … env0`, without `letEnv`.

**Instance.**
- Query `{y · y : [y := Σ_{x:Int}[x : R(x)]] (0 = 0)}`, with `R = {(c)}` and `c` of k cells. It passes `Query.progOK`.
- E₅ charges O(k): the let row's `cells(val x)`, plus 2 for the output, since `tcost5 (mul y y) = 1 + 0 + 0 + cellsV ⊥ · cellsV ⊥`.
- The evaluator multiplies two k-cell integers: Θ(k²) by Hyp-E's own "schoolbook" row, and superlinear for any known word-RAM algorithm.
- The ratio is unbounded in the data for a fixed template.
- Nested products such as `(y·y)·(y·y)` widen the gap further.

**Which charges are affected.**
- `H`, `ser` and `++` on prefix variables are covered up to a constant by the LET-CAT or LET-Σ output charges, and `·` is not.
- Invocation outcomes are unaffected, because fuel costs sentences, not queries.
- Affected: FS-12.6's `work_H` (steps 6, 7 and 10) and `obs_H`, so the graded relation (RC-9 [IA], RC-22). No cited theorem is affected, because `costQU5_up` covers let-free C-4.12 queries only, and `obsH` is used by no theorem.

**Fix (local).**
- Text: in Δ10 "Query cost", charge `tc(uᵢ, b⁺ ∪ a)`, where `b⁺` is `b` extended by the prefix values (Δ9).
- Model: use `letEnv` in `costQU5`, a new M-item. Then re-check `costQU5_up` (unchanged on let-free queries), `costQU5_generic` and `cost_setext5`'s query forms.

### 4.3 V17-2 in detail (Non-core) [Src; IA]

**The gap.**
- `applyOp .installGuard` calls `guardAuth`, whose only syntactic test is `L.cvocab code`. For L5 that means no `$i`, `ARG_i`, `z_j` or `WIT_j`.
- `letOK` is reached only through `codeOK`, that is, MO2 programs.
- C-5.5 Δ9: a formula that rebinds a let variable "is ill-formed (FS-4.2's well-formedness)". C-4.12 MO5 (line 978) requires "a constraint sentence (FS-4.2)".

**Consequences.**
- The model's reachable states are a superset of the specification's: extra states with ill-formed constraints, evaluated with `setE` shadowing and `dropB` costs.
- **Direction.** Universal results transfer, because every specification-reachable state is model-reachable. Results over all templates get stronger. The positive witnesses (`Kid`, and phase 12's `T_KV`) have let-free constraints. So no cited theorem is wrong.
- But F-35 is DEV, not EXACT. The sentences "That case is ill-formed under F-14, and `letOK_noShadow` shows it never arises" (F-21) and "it is the identity on well-formed formulas" (F-24) are false for installed constraints on the model.

**Fix.** Either add `letOK []` to `guardAuth`'s `vocabOK` and re-check the MO5 lemmas (C-6-MO5, `metaOK_L0E`), or mark F-35 as DEV with this note.

### 4.4 Omissions (V17-4) [Text; Src]

- FS-4.1 contexts table, Δ2 (the `cvocab`, `progOK` and `argctx_*` rows).
- π's action: `Formula.ren`, `Query.ren`, `renL5E`, `Val.ren`, `AVal.ren`. Without a row, "π·σ" in G1b and MC-T2c is not mapped.
- FS-4.4/4.6, Δ12: `Logic5`.
- FS-15 statement forms. The table maps definitions, not statements. `thG_op5_L5E` assumes `hτ : τ(π·θ)(o) = π(τ(θ)(o))`, `hin` (M-in equivariance), `KFix5` and `hΓ`. Each should be traced to FS-15's hypotheses or discharged: `KFix5` by `STmpl5.kfix`, and `hin` by `inArgs_ren` when `inp` is M-in (V17-3).

---

## 5. [MC-C5] names and statements (scopes 4 and 5)

**Existence [Src, script].**
- I extracted every backticked identifier in C-5.5 and compared its last component with the declarations in the committed `C5/*.lean`.
- Every unmatched name is one of: a C-4.12 evidence name in §3.3's middle column (`wRep_spec`, `RHash7_antitone`, `not_accHR_cl5`, `resp_idents_alloc` and others), a constructor (`installOpS`, `letSum`, `invkBot`), a C43 definition, or FS notation.
- **No [MC-C5] name is missing.**
- The scan finds no `sorry`, `native_decide` or `axiom`. The only `admit` match is the English word "admit" in a docstring (`MetaUp.lean:22`).

**Statements (16 checked) [Src]:**

| Name | Citing sentence | Supports? |
|---|---|---|
| `costE5_anti` | antitone for `1 ≤ u` | yes |
| `cost_setext5` | set-extensionality | yes (`costU5` under `SetEq` structures and `PRelS id`) |
| `cost5_generic`, `costU5_generic` | renaming invariance | yes, for injective π |
| `stateLogic_L5E` | Inv-STATE's form over `stateC` | yes |
| `safe5_let_start` | `safe5` removes `y` | concrete instance only; the removal is by definition (V17-5(ii)) |
| `letOK_noShadow` | shadowing never arises | for formulas passing `letOK`, that is, programs; not installed constraints (V17-2) |
| `dropB_self` | identity on well-formed formulas | list lemma; the composition is [IA] (V17-5(i)) |
| `query_prefix_distinct` | prefix distinct from `x̄` | yes |
| `reachable_ren_L5E` | issue 17's stronger form | yes (injective, fixes `Gen`) |
| `metaCommitR_up_L0E5` | NO-13, no hypothesis | yes |
| `not_acc_cl_syn5` | G1b′ over syntactic templates | yes (any `up`, frozen, strict, genesis) |
| `thG_op5_L5E` | Th-G operation half, atoms | yes, with hypotheses `hτ`, `hin`, `KFix5` and `hΓ` that Δ13 does not mention (V17-3, V17-4) |
| `install_label_choice_indep5` | issue 31 superseded | yes (`install [0]` for both choices) |
| `meta_setext5`, `setext5_L5E` | issue 37 | yes |
| `TR5_antitone` | NO-8 antitone clause | yes (`1 ≤ w`, abstract presentations) |
| `argCells_up`, `costQU5_up`, `typed_reachable_L5E` | §3.1(d), RC-13 | yes |

**Labelling.**
- Nothing is presented as machine-checked that is not: §3.1(d), Δ10's Properties, Δ13, NO-15 and L-108 all separate [MC-C5] from [IA].
- The V-2 class of overclaim does not recur.

---

## 6. Verdict

**C-5.5 is fit to freeze after local edits. No new draft is needed.** There are no core findings. Both non-core items are local:

1. **V17-1:** one sentence in Δ10's "Query cost" (`tc(uᵢ, b⁺ ∪ a)`), plus a `costQU5` model change or a DEV note on F-31.
2. **V17-2:** set F-35 to DEV and correct the F-21 and F-24 notes. Optionally, add `letOK` to the model's MO5.
3. **Editorial:** V17-3 to V17-6. Reword Δ13's `Rel`-mapping sentence. Add the omitted FT rows. Fix the three citations. Refresh §3.5, §3.6 and L-108 to phase 12 (`1bdcd41`).

**Open Lean items: what must be discharged before freeze, and what may be carried.**

| Must be discharged before freeze | Why |
|---|---|
| **FT**: M-15 (mechanical name check) and the §1.0F corrections above | The table is the only bridge from [MC-C5] to C-5.5 |
| **V17-1's** text fix | The cost model is wrong as written |
| **RC-37 freeze rule** | C-5.5 asks for it. State "conjecture, unchanged" as an acceptable ending |

| May be carried as labelled open obligations | Condition |
|---|---|
| NO-15 | Already labelled [IA]. Discharging it first is recommended (M-9 is mechanical, and it covers the guarantee R-ARG exists for) |
| RC-22, RC-37 | MC-T22(c) and MC-T16 relabelled [IA]/Conj. FS-12.6 and FS-12.9 are ABSENT in the model |
| RC-23's K_TB, K_GR, K_TR | K_map is done in phase 12 |
| RC-36 history half | — |
| RC-1 and NO-14 linear-time bounds | — |
| NO-6 (`⊥` agreement), NO-7, NO-8, NO-9 (path order), NO-10 | NO-10 is small and protects Δ5's normative "Use" rule, so it is worth doing first |
