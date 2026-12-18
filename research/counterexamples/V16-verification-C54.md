# V16: verification-only check of candidate C-5.4 (draft 5)

Reviewer: V16 (verification only, as R15 §7 prescribes). This is **not** an adversarial round: it compares C-5.4's text with R15's findings, with the Lean spec issues and with the Lean source, and looks for regressions in the paragraphs C-5.4 changed. It does not re-review C-5.4.

Scope:
1. R15's findings X-1 to X-4 and E-17 to E-21: is each fixed in C-5.4's **normative** text, not only in §1.0?
2. The twelve Lean spec issues (`formal/lean/Quintessence/C5/RECHECK.md`; C-5.4 §1.0L): is the chosen reading stated in normative text, and is each "matches the model" or "model must change" claim true of the Lean source?
3. Every theorem cited with [MC-C5]: does the name exist in `formal/lean/Quintessence/C5/`, and does its Lean statement support the sentence that cites it?
4. Regressions in the paragraphs marked [C-5.4], against `foundations/candidates/C-5.3.md`.
5. The freeze list §3.6: does it carry all 37 RECHECK items with RECHECK.md's statuses, plus NO-1, NO-2, NO-5 to NO-10, NO-13, NO-14 and FT?

Inputs:
- **Read in full:** `foundations/candidates/C-5.4.md`, `research/counterexamples/R15-adversarial-review-C53.md`, `formal/lean/Quintessence/C5/RECHECK.md`.
- **Diffed:** `foundations/candidates/C-5.3.md` against C-5.4, using the removed and changed lines of a line diff. Unchanged C-5.3 text was not re-read.
- **Lean source, read only:** `C5/L5.lean` and `C5/Cost5.lean` in full. The relevant parts of `C5/CatOrder.lean`, `C5/MIn.lean`, `C5/Core.lean` (`letSorts`, `sigOK`, `Query.outSorts`, `progOK`, `cellsA`), `C5/Values.lean` (`hashV`, `AdmH`), `C5/Run.lean` (`wfSeq`, `code8`, `e7_*`), `C5/InvokeUp.lean` (namespace `Emb`, FS-7 step lemmas, `invoke_up`) and `C5/Axioms.lean`. In C-4.12's model: `C43/Logic.lean` (`Str`, `setE`, `bindL`, `tuples`, `domS`, `cmpC`) and `C43/Core.lean` (`firstFail`).
- **Frozen C-4.12, searched only:** lines 1309 and 1316 to 1317 (FS-12.7 `cmp` and rows (A2) and (A3)), and the "state constraint" occurrences (lines 890, 978 and 1706).
- **Not read:** the challenge texts, FIPS 180-4, C-5.2 and earlier, R14 and earlier.

Constraints observed:
- **No Lean, `lake` or build was run.** Every Lean statement below comes from reading source.
- `quintessence-sealed` was not read, listed or hashed.
- Only this file was created. Nothing was committed or pushed.

Tags:
- **[Text]**: an argument from C-5.4's text or a cited text.
- **[Src]**: a reading of Lean source. Nothing here was compiled or run.
- **[IA]**: my informal argument.
- **[CEx-hand]**: a hand-checked instance.
- **[Known, UNVERIFIED (confidence)]**: a literature fact cited from memory.

Classes are R15's:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim. Overstatements count here.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

**R15 findings, in C-5.4 §1.0's 12 rows:**

| Verdict | Count | Rows |
|---|---|---|
| Verified | 7 | X-2, X-4, E-18, E-20(a), E-20(b), E-20(c), E-20(d) |
| Verified with residue | 5 | X-1 (V-1), X-3 (V-4), E-17 (V-3), E-19 (V-6), E-21 (V-5) |
| Not fixed | 0 | — |

**Lean spec issues 1 to 12:**
- All 12 have their reading stated in normative text (Δ1, Δ6, Δ8, Δ9, Δ10, Δ13, Fix 52, Fix 56, NO-2, NO-13, NO-14).
- All 12 "matches" or "must change" claims are true of the source [Src].
- Issue 2 is confirmed: the model currently allows shadowing.
- Issue 11 is confirmed: `C43.cmpC` charges 0 when an operand is `⊥`. C-4.12's own row text says the same (line 1309).
- One citation that leans on issue 12 overclaims (V-2).

**[MC-C5] citations:**
- All 49 cited names exist.
- One overclaim (V-2, §3.1(d)).
- No other sentence claims more than the Lean statement gives.

**Freeze list §3.6:**
- Complete: 37 RC rows with statuses identical to RECHECK.md (done 1, partial 4, open 32).
- NO-1, NO-2, NO-5 to NO-10, NO-13, NO-14 and FT are all present.

**New findings:**

| Id | Finding | Class |
|---|---|---|
| **V-1** | X-1's conditional ("no template … unless NP = coNP") needs an explicit hypothesis. Some K-reachable state whose size does not depend on the argument must admit every graph argument. Without it, a template can use L-107 state growth to enlarge FS-7's witness cap. Then it certifies non-3-colourability with an exponential certificate, unconditionally | Non-core (limitation [IA] overstated in a corner) |
| **V-2** | §3.1(d): "The left-hand-side half of this argument is machine-checked for invocations". The Lean proves that the invocation outcome is identical and that per-formula E₅ equals E₀. FS-12.6's host charges (`work_H`, with `‖args‖_{w_H}`) are not modelled, and `argCells_up` is at `u = 64` only | Non-core (evidence overclaim) |
| V-3 | E-17 residue: Δ0's FS-0 text ("No FS statement concerns collisions of `H`") and L-106 ("no clause of F₅.₃ concerns collisions") keep the literally false wording. The list of clauses that mention collisions (§0.2 item 4, Δ11) omits FS-0 itself | Editorial |
| V-4 | X-3 residue: three carried ⟦C-5.3⟧ sentences in §4 still describe the CR obligations as "external", "about deployments", with no supersession note. They are the P-A5 row's "It is an external claim about deployments", §4's lead item (1), and the net bullet "Their CR obligations are not stated in the foundation" | Editorial |
| V-5 | E-21 residue: `H_dep` has trivial collisions (any two inputs of 2^61 bytes or more), and this is not disclosed. Δ11 option (a), guidance item 3 ("about 2^128 evaluations for SHA-256") and option (b)(2) ("the deployment instance, SHA-256, is unkeyed") still describe SHA-256, not `H_dep` | Editorial |
| V-6 | E-19 residue: "four products of `⌈w/2⌉`-bit halves" overflows modulo `2^w` for odd `w`. The constant-factor claim survives with `⌊w/2⌋`-bit pieces | Editorial |
| V-7 | Δ10's example "`y = t` with `y ↦ ⊥` costs `1 + tc(y) + tc(t)`" holds only when `t` is ground. Also, the hedge "C-4.12's row text was not re-read" can be dropped, because C-4.12 line 1309 states `cmp = 0` on `⊥` | Editorial |
| V-8 | The [MC-C5] tag row cites RECHECK's axiom audit. 16 of the cited names are not themselves in `Axioms.lean`'s `#print axioms` list. A source scan finds no `sorry`, `admit`, `axiom` or `native_decide` in `C5/`, so this is a wording matter | Editorial |

**Counts:** core **0**; non-core **2** (V-1, V-2); editorial **6** (V-3 to V-8).

---

## 2. R15 findings against C-5.4's normative text (scope 1)

| R15 id | Verdict | Where it is fixed in normative text; residue |
|---|---|---|
| **X-1** | **Verified with residue** | The fix is in the normative text: Δ6 "What L-112 costs", second bullet. "A witness cannot help" is deleted, the certificate route is stated, and the barrier is now "unless NP = coNP", with "NP ≠ coNP is not known to follow from P ≠ NP" [Known, UNVERIFIED (high)]. L-112 is restated the same way. "Why D2 is dropped" correctly keeps P = NP, because it concerns a D1 **sentence**, which has no witness. The conditional is sound under its intended reading [IA]. **Residue V-1:** that reading needs a hypothesis the text only gestures at ("at a K-reachable state of bounded size (for example the initial one)"). See §5.2 |
| X-2 | **Verified** | §4's C6 row carries the caveat: a preorder in general; total only in a collision-explicit S or under an external analysis; `ser`-only names are injective but can be exponentially long. Nit, not counted: "total on contents" reads best as "on the contents S stores" |
| X-3 | **Verified with residue** | Both obligations are quoted. (a) P-A1: the §4 row, the ledger row Δ11, A-ALG-6, Δ11 (L1) and U-8 all quote it. (b) P-A5: the §4 row and U-8. The I3 discharge without CR is recorded [IA] with R15's argument. P-A5's reduction is stated as not provided (U-8). R15's alternative `verify_inclusion` is recorded and not adopted, as R15 allowed. §3.2 states the exception for I3. **Residue V-4:** three carried ⟦C-5.3⟧ sentences in §4 keep the old description |
| X-4 | **Verified** | Δ7: the sixth changed claim is listed with its bound `2 + \|ρ\|_bits + max_P T_R^{(w)}(ρ, P) ≤ 2^w`. The antitonicity sentence is scoped to annotated references, and other members get `w_ρ` from Fix 39's own condition. NO-8 and RC-26 are scoped the same way. U-10 is added, and M-7 records the port. See §5.3 for the acceptance |
| E-17 | **Verified with residue** | The fix is in §0.2 item 4, Δ11 "What FS-14 is" and FS-14.1's third bullet. Δ6's genericity paragraph labels the claim [IA] and the advice [Eng, non-normative]. **Residue V-3:** Δ0's FS-0 text and L-106 keep the same literally false form |
| E-18 | **Verified** | Δ6, in the escape bullet and the paragraph after it, states exactly R15 §3.4's reading: A3(b) applies only where `o(s, arg) = {fail ℓ}`; A3(a) applies only to the honest witness; with several failures and no success, A3 constrains no label |
| E-19 | **Verified with residue** | Δ7's FS-12.1 bullet and Fix 62 state the scope (memory, control, `alloc`/`free`, random draws), the "one way" claim for positive grade claims only, the multiply-shift premise for negative claims [Known, UNVERIFIED (medium)], and multiplication's high half. **Residue V-6** (odd `w`) |
| E-20(a) | **Verified** | §0.2 item 0 names R12 Y-3, R13 and R14 |
| E-20(b) | **Verified** | The note under §1.0.1 points to the first bullet of "What was lost by removing `[cf]`", which does contain "idealised digest map" [Text] |
| E-20(c) | **Verified** | §4 PB2-1 names `Wt` as a template head. The route is a state constraint (a key on `Wt`'s first column), or α with `Inv_S` in reading (i), and T2 is not relied on. State constraints installed by a template's script are an existing C-4.12 mechanism: MO5 (line 978), and the `S_TB` example at line 1706 [Text]. In reading (ii), S must itself keep weights functional, or the constraint vetoes honest invocations. S does this implicitly by declaring "each letter's weight" [IA] |
| E-20(d) | **Verified** | §3.2 |
| E-21 | **Verified with residue** | `H_dep` is defined in Δ8 (FS-1.3), Δ0, Fix 50 and NO-5. It is total, computable and outputs 32 bytes, and both cost cases are argued (§5.1). **Residue V-5** (disclosure of its trivial long-input collisions) |

R15's re-gradings of C-5.3's table are recorded under §1.0.1, as C-5.4 says.

---

## 3. Lean spec issues 1 to 12 (scope 2)

"Normative" means the reading appears outside §1.0L, in FS text, a Fix or an NO row. "Claim" is §1.0L's "Lean model" or "Lean impact" column.

| # | Normative text | Claim true? | Evidence [Src] |
|---|---|---|---|
| 1 | Δ8 FS-1.3 (`Str` is FS-1's byte strings; read `Str` for `String`); Δ0 | **Yes** | `C43/Logic.lean:54`: `abbrev Str := List UInt8`. `hashV (H : Str → Str)`. `AdmH` has only `len32` and is used by no theorem (Values docstring) |
| 2 | Δ9 FS-4.2 (no rebinding; 𝓛0); the query prefix's distinctness in FS-4.2 Queries; RC-1; NO-14 | **Yes. The model allows shadowing today, as claimed** | Evidence of shadowing, details below the table |
| 3 | Δ9 FS-4.3 (Fix 56 paragraph), Fix 56 | **Yes** | `Cost5.costE5` carries `Bl`. `ground5` and `unb5` treat a variable in `Bl` as ground and never enumerate it. The evaluator binds `y` by `setE`, `⊥` included (`L5.evalD`, `letSum` and `letCat` cases) |
| 4 | Δ9 (the paragraph after CAT), Fix 52 | **Yes** | `catAgg`: `catOK` (sort clauses) on the list, then `dedup`, then the distinct-key test, then `sortByKey` under `ltV`. See §4 for the theorems |
| 5 | Δ9 FS-4.2 Queries (maximal prefix; outputs read prefix variables only; output sorts) | **Yes** | `evalQ` filters by `evalD … q.φ` (the whole body) and reads outputs under `letEnv`. `letEnv` follows leading lets only (`\| _, env, _ => env`). `Query.outSorts` uses `Term.sortOf (q.xs ++ q.φ.letSorts)`, so a deeper let variable has no sort and the query is rejected |
| 6 | Δ9 LET-Σ (each distinct binding once); CAT's `P` a set (Fix 52) | **Yes** | `sumOf` maps over `tuples D N …`, where `D = dom …` is `dedup`'d. `tuples` is a Cartesian product of `domS` filters, so it has no duplicates when `D` has none [IA; no Lean lemma states this]. `catAgg` takes `dedup ps` |
| 7 | Δ1 FS-1.2 (a `Rel` value is a set; `cells` counts each member once); Fix 48 (key columns first) | **Yes** | `AVal.sem` is `SetEq` on `rel`. `cellsA (.rel R) = 1 + ((dedup R).map (cellsT u)).sum`. `mapRel_inj` takes `tupleOf ks` for every key, so it uses the key arity. That the type fixes the key arity is implicit in `Map(c̄; c̄′)` rather than said in Δ5 (not counted) |
| 8 | Δ13 (after A2), Δ5 "Use", NO-10 | **Yes** | `Run.code8.G = [(lShape, wfSeq)]`, a member of its own. `C43.firstFail` evaluates each member alone (`G.findSome?`). `e7_alone` and `e7_conj` hold by `rfl` (§4) |
| 9 | Δ6 (D1 paragraph), NO-2 restated | **Yes** | `isD1 δ := δ.refs.isEmpty && !δ.usesInvk && δ.consts.all (ident? = none)`. This is weaker than D1, so `d1_equivariant` covers every D1 sentence |
| 10 | Δ10 (LET-CAT) written out in full | **Yes** | `costE5`'s `letCat` case charges `1 + tcost5 w + tcost5 k + cellsV w + cellsV k` per generated binding, plus `catCharge` and `E(ψ)` |
| 11 | Δ10 "Bindings", second bullet; Fix 56 | **Yes, both in the model and in C-4.12's text** | `costE5`'s `eq` case: if both sides are `ground5` (true for a let variable in `Bl`), the charge is `1 + tc + tc + cmpC`. `C43/Logic.lean:528–529` gives `cmpC u v v' := if v.isBot \|\| v'.isBot then 0 else min …`. `atomCost5` sets `M := ∅` when a ground position is `⊥` (`if gp.any … isBot then 0`). Frozen C-4.12 line 1309 says "It is 0 if either side is `⊥`" (V-7) |
| 12 | §3.1(d) [C-5.4], §3.5 NO-13 | **Observation true; the citing sentence overclaims (V-2)** | `Emb.invoke_up` (InvokeUp:427, namespace `Emb`) and `invoke_up_L0E5` (Cost5:408) state equality of `invoke` results on embedded states with atom arguments, for every allocator function `zf`. Meta-commits are not covered |

**Issue 2 in detail [Src].** The model shadows in three places:
- **Evaluator.** `L5.evalD` binds `ex`, `all`, `letSum` and `letCat` by `C43.setE`, which overrides (`fun y => if y = x then v else env y`), and `bindL` folds `setE`.
- **Cost function.** `Cost5.dropB` removes a rebound variable from `Bl`.
- **Queries.** `Term.sortOf` takes the last entry (`xs.reverse.find?`), so a let variable named like an output variable wins. `Query.outSorts` tests only `(q.xs.map Prod.fst).Nodup`.

**The new test does not break the existing examples [CEx-hand].** Each of these binds no let variable again:
- Δ5's `WF_Seq`, whose `ψ` re-binds `p, x̄`, the let's own `x̄`, which is allowed, and not `n`;
- `Run.wfSeq`, with let variable 2 and inner binders 0, 1 and 3;
- `Run.qLog`;
- PB2-1's prefix-sum guard and witnessed guards;
- P-A1's id query.

**Counts:** 12 of 12 stated normatively. 11 need no model change, and issue 2 needs M-1. All "matches" claims are confirmed.

---

## 4. [MC-C5] citations (scope 3)

**Names.** Every name was checked by `grep` for a `theorem` declaration in `C5/*.lean`. None is missing:
- `catAgg_setEq`, `catAgg_perm`, `catOf_setEq`, `sumOf_perm`, `mixed_sorts_order_dependent`, `equal_keys_order_dependent`, `strict_instances_bot`, `ltVal_eq_ltV_key` (CatOrder);
- `mapRel_inj`, `seqRel_inj`, `inC_inj`, `inArgs_inj`, `inC_ren`, `inArgs_ren`, `inC_matches`, `d1_equivariant` (MIn);
- `e7_alone`, `e7_conj`, `run_dup_shape`, `run_gap_shape`, `run_sort_malformed`, `run_reachable` (Run);
- `Emb.invoke_up`, `sorts_zip`, `argCells_up`, `Emb.tooBig_up`, `Emb.wellShaped_up` (InvokeUp; `sorts_zip` and `argCells_up` lie inside namespace `Emb`);
- `invoke_up_L0E5`, `costE5_up`, `costU5_up`, `cost5_up`, `costQU5_up`, `hc_antitone` (Cost5);
- `leVal_refl`, `leVal_total`, `leVal_antisymm`, `leVal_trans`, `ltVal_trans` (Values);
- `eval_generic_set`, `evalQ_generic_set`, `locality5`, `query_locality5`, `eval_congr5`, `evalQ_congr5`, `set_extensionality5`, `set_extensionalityQ5` (GenericSet);
- `g1b_observer`, `observe_generic`, `progS_rel` (ObsGen).

**Statements against the citing sentences.**

| Citing text | Lean statement | Supports? |
|---|---|---|
| Δ9, Fix 52, §1.0L-4: "CAT is a function of `P` … LET-CAT depends only on the set of generated bindings … LET-Σ only on the candidate list up to permutation" | `catAgg_setEq : SetEq ps qs → catAgg ps = catAgg qs`; `catOf_setEq` (candidate lists `SetEq`, then filtered by `sat`); `sumOf_perm` (`Perm`) | Yes. The proof of `catAgg_setEq` uses `key_tri_of_ok hc hv`, which needs both clauses |
| "each [strictness clause] is necessary: … insertion sort gives different strings … (concrete)" | The two `…_order_dependent` theorems are `≠` by `decide` on `sortByKey` of two enumerations. `strict_instances_bot`: `catAgg` is `⊥` on both | Yes, as worded: the text names insertion sort and says "concrete". It shows necessity for `<`-ordered concatenation, not for every conceivable definition, and the text does not claim more |
| "on keys that pass the sort clause this agrees with Fix 61's `≤_val`" | `ltVal_eq_ltV_key` (`goodKey` on both, same `keySort`) gives `ltVal a b = ltV a b` | Yes |
| §1.0L-7: "`mapRel_inj` uses the key arity" | Hypotheses `∀ e ∈ m, tupleOf ks e.1` | Yes |
| Δ13, §1.0L-8: "`δ ∧ φ` may fail where `δ` and `φ` both hold, because `φ`'s constants enter the domain" | `e7_alone`: `eval δ7 = true ∧ eval φ7 = true`; `e7_conj`: `eval (conj δ7 φ7) = false`, where `φ7` is `7 = 7` (docstring) | Yes (concrete) |
| NO-2, §1.0L-9: "every sentence … with no head reference, no `invoked` and no Ident constant defines an equivariant set" | `d1_equivariant`: for `isD1 δ` and injective π, `inDom H δ (as.map (CVal.ren π)) = inDom H δ as`, for every `H` | Yes. The theorem is for injective maps, which include permutations |
| §3.6 NO-1 "done (model)" | `inC_inj` (iff on `AVal.sem`/`CVal.sem`, under `hasType`); `inC_ren` for every π | Yes (injective up to set equality, per type) |
| §3.6 NO-9 partial (`≤_val` total order) | `leVal_total` needs `nonEnt` on both sides | Yes. `≤_val` is defined on non-entity values |
| **§3.1(d):** "The left-hand-side half of this argument is machine-checked **for invocations**: C-5's `invoke` … with the same label, post-state, outputs and allocator choices, and with E₅ as cost needs no hypothesis (`Emb.invoke_up`, `invoke_up_L0E5`, `argCells_up`, `sorts_zip`)" | `invoke_up`: result equality. `argCells_up`: `argCells (args.map atom) = cellsT 64 args`, that is, step 3's cap at `u = 64`. `costE5_up` (not cited here): formula costs equal at every `u` | **Overclaim (V-2).** The left-hand sides are FS-12.6's host charges, which no C5 definition models (no `work_H`; `Cost5` defines only `inAllow` and `obsH`) |

**Axiom audit (V-8).** `Axioms.lean` prints axioms for 44 theorems. Of the names C-5.4 cites, these 16 are not printed:

`catAgg_perm`, `strict_instances_bot`, `mapRel_inj`, `seqRel_inj`, `inArgs_ren`, `e7_alone`, `run_gap_shape`, `run_sort_malformed`, `argCells_up`, `sorts_zip`, `Emb.tooBig_up`, `Emb.wellShaped_up`, `leVal_refl`, `leVal_trans`, `costU5_up`, `progS_rel`.

Several of them are used inside printed theorems. A text scan of `C5/*.lean` finds no `sorry`, `admit`, `axiom` or `native_decide` [Src]. So the tag row's audit sentence is accurate only for RECHECK's "key theorems". It should say so.

---

## 5. Regressions in [C-5.4] paragraphs (scope 4)

**What the diff removed.** It removed no content beyond the paragraphs C-5.4 marks:
- the status block, version and role lines;
- §0.2 item 0's round list and item 4;
- the Δ11 ledger row;
- Δ0, Δ6 (second and fourth bullets, the genericity paragraph), Δ7 (Fix 62 bullet, "Why this one"), Δ8 (`H` bullet, the SHA-256 paragraph), Δ9 (Fix 56 and LET-Σ items), Δ10 (LET-CAT row) and Δ11 ("What FS-14 is", the FS-14.1 third bullet, L1);
- A-ALG-6, §3.1(d), §3.2, RC-1, RC-26, the size paragraph, NO-2, NO-5 and NO-8;
- the P-A1, P-A5, PB2-1 and C6 rows;
- Fix 50, 52, 56 and 62, L-108, L-112 and U-8.

C-5.3's R14 response table survives verbatim as §1.0.1, and its "Effect on the Lean machine model" survives as history. No Δ, RC row or NO row disappeared.

### 5.1 `H_dep` (E-21) [IA; Text]

- **Total, computable, 32-byte outputs:** yes. The case split is decidable from `|v|`, and the second branch is constant.
- **Threshold:** `|v| < 2^61` bytes is exactly `8|v| < 2^64` bits, SHA-256's domain [Known, UNVERIFIED (high)].
- **`hc_u` on the SHA-256 branch:** unchanged from C-5.3, and correct. `(8|v| + 65)/512 = (|v| + 8.125)/64 ≤ (|v| + 9)/64`.
- **`hc_u` on the constant branch:**
  - The scan bound is `cells_u(v) = 1 + ⌊8|v|/u⌋ ≤ 16·hc_u(v)`. This holds because `16·hc_u(v) ≥ 16 + 16·((|v| + 9)/64)·(32/u) = 16 + 8(|v| + 9)/u`.
  - The length-field route costs `⌈64/u⌉ ≤ 2⌈32/u⌉ ≤ 2·hc_u(v)`.
  - Output: `1 + 8⌈32/u⌉ ≤ 9·hc_u(v)`.
  - So one constant `c′_H` serves both branches for every `u ≥ 1`. **NO-5's re-argument is sound** [IA], to the same standard as C-5.3's SHA-256 argument. Its word-RAM addressing assumptions are not re-examined here, being pre-existing and outside scope.
- **E₅ consistency.** Δ10 charges `H(t)` as `1 + tc + hc_u` whatever `H` is, so the E₅ charge does not depend on the extension.
- **Nothing normative depends on the constant.** FS-14, Β₅'s rules and the theorems are for every admissible `H`.
- **Residue V-5.** `H_dep` is a weaker deployment object than SHA-256 for external collision analyses. Any two inputs of 2^61 bytes or more collide, at a cost of about 2^62 bytes of writing rather than about 2^128 evaluations. No FS clause is affected: such an execution has `bits(ε) ≥ 2^64`, and guidance item 3 already asks an analysis to state its execution-size range. But:
  - Δ8's sentence "no claim is made about collisions of `H_dep`" should say that collisions are trivial on that branch;
  - guidance item 3, option (a) and option (b)(2) still name SHA-256 as the deployed function.

  A collision-preserving extension (for example, tree hashing of 2^60-byte chunks) is possible, but it needs domain separation from the short branch, which would change `H_dep` on short inputs [IA]. So disclosure is the proportionate fix. Editorial.

### 5.2 X-1's conditional and its bounded-state assumption (V-1) [IA]

The coNP ⊆ NP argument needs a K-reachable state at which:
- every graph (member or not) is an admissible argument, `idents(arg) ⊆ Alloc(σ)`; and
- FS-7's cap `β₀ + β₁‖args‖ + β₂‖F|Rd‖` is polynomial in the graph.

**When it holds.** With value-labelled vertices (`Int` or `Str`), the initial state is such a state. A3 applies there to every argument, and the argument goes through. In that case C-5.4's claim is correct [IA].

**When it fails.** Take entity vertices, and an S whose only way to allocate vertices is one per commit (for example `newVertex()`). Then every state with `n` allocated vertices follows at least `n` commits. Suppose K stores, on every commit, a template-only `Str` read by the colouring operation (in `Rd`) and squares its size. L-107 says that stored sizes can grow exponentially in the number of commits. Then `‖F|Rd‖ ≥ 4^n` at every relevant state.

**The construction [IA].**
- The witness is a complete refutation tree over a vertex order: each internal node at depth `i` has children for the three colours of vertex `i + 1`, and each leaf names a monochromatic edge on its path. It has `O(n·3^n)` cells, which fits the cap.
- It is checkable by a fixed L₅ guard, using TC over the parent relation to read a vertex's colour on a path, in time polynomial in `D`.
- The template is sound under every witness and complete under the honest one. This holds for the correctness relation; the graded relation fails it on cost.

So "no template of this kind exists unless NP = coNP" is false for this S/K pair, unconditionally.

**Fix (one sentence in Δ6, and in L-112's clause).** Add: "provided some K-reachable state, of size independent of the argument, admits every graph argument (always so when vertex labels are values, for example at `init`); otherwise a template may exploit state growth (L-107) to enlarge the witness cap [IA]". L-112's "in general not accommodated" stands for value-labelled graphs.

### 5.3 X-4: Fix 39's narrowing and U-10 [Text; IA]

The acceptance is coherent. Its scope is right: only non-annotated, non-antitone members, on runs with several presentations.
- For a member antitone in `w` for every presentation, the largest of the per-presentation thresholds satisfies the max-bound, so the member is not excluded.
- With one presentation, the bound is C-4.12's.

**Is this a regression?** No. The narrowing was already implied by C-5.3's single `T_R^{(w)}`, and C-5.4 only discloses it.

**On the [Eng] reason.** "A per-presentation word size would give one run several `w_ρ`" is slightly incomplete. `max_P w_ρ^P` is a single number. It fails because, for a non-antitone member, it need not satisfy every presentation's bound, and so it does not bound addresses on every actual execution [IA]. The conclusion stands, and the wording is not counted.

U-10 is correctly [Unres] and is listed as not settled by a freeze.

### 5.4 Other changed paragraphs [Text]

- **Δ9's no-rebinding test** is consistent with C-5.3's rule and invalidates no example (§3).
- **The issue 5 "maximal prefix" rule** only resolves an ambiguity in the direction the model already implements.
- **Fix 56 and Δ10's let-ground bullet** agree with each other and with C-4.12's `cmp` rule.
- **NO-2's restatement** weakens its hypothesis and keeps D1's own definition.
- **§3.6's RC-26 and NO-8 scoping** matches Δ7.

No [C-5.4] edit changes L₅'s evaluation, Β₅, E₅'s rows, FS-7, M-in or `WF_T`. §1.0M's "no existing [MC-C5] theorem is invalidated" holds [IA]: M-1 adds a test, and M-4, M-5 and M-7 add definitions.

---

## 6. Freeze list §3.6 (scope 5) [Text]

**RECHECK rows.** All 37 RC rows are present, RC-1 to RC-37. The status of each equals RECHECK.md's RC table:
- **done:** RC-8;
- **partial:** RC-2, RC-3, RC-4, RC-20;
- **open:** the other 32.

The totals match (1 / 4 / 32). C-5.4's notes add names but never upgrade a status. Additions:
- `evalQ_congr5` in RC-3 and `catOf_setEq` in RC-4, both proved in the source;
- RC-1's let-variable test;
- RC-26's M-7 pointer;
- RC-34's `Emb.invoke_up` caveat.

**New obligations.** All are present: NO-1, NO-2, NO-5 to NO-10, NO-13 and NO-14, plus FT.
- **Derived statuses.** RECHECK.md keeps no NO status table, so the NO statuses are C-5.4's reading of its "Results" table. Each derived status checked: NO-1 and NO-2 are done (model), NO-6 and NO-9 are partial, the rest are open, and NO-5 is "argued [IA]".
- **NO-5 sign-off.** §3.6 makes NO-5 a paper obligation "discharged by a verifier's sign-off of Δ8's two-case argument". **I sign it off** (§5.1), subject to V-5's disclosure, which does not affect admissibility.
- **Consistency elsewhere.** §1.0M M-3 and L-108 agree with §3.6.

---

## 7. Verdict

**C-5.4 is fit to be the paper basis for a C-5 freeze**, conditional on the Lean obligations listed in §3.6:
- 37 RECHECK items;
- NO-1, NO-2, NO-6 to NO-10, NO-13 and NO-14;
- FT;
- and M-1 (with RC-1), M-3, M-4 and M-5.

**Why it is fit:**
- No core finding.
- All twelve R15 rows are fixed in normative text; five carry residues.
- All twelve Lean-issue readings are normative, and their model claims are true.
- No regression was found in L₅, Β₅, E₅, FS-7, M-in, `WF_T`, FS-13 or FS-14.

**A draft 6 in the sense of a new reviewed draft is not needed.** Two non-core items should be corrected in the text that is frozen. They are local, one or two sentences each, touch no definition, and need no further review round:
1. **V-1:** add the hypothesis in §5.2 to Δ6's second bullet and to L-112.
2. **V-2:** in §3.1(d), replace "The left-hand-side half … is machine-checked for invocations" with: the invocation outcome (`Emb.invoke_up`, `invoke_up_L0E5`) and per-formula E₅ = E₀ at every `u` (`costE5_up`, `costQU5_up`) are machine-checked on the C5 model; the composition into FS-12.6's host charges is [IA], because FS-12.6 is not modelled.

**Recommended in the same pass (editorial):**
- V-3: Δ0 and L-106 wording, and add FS-0 to the list of clauses that mention collisions;
- V-4: supersession notes on the three carried §4 sentences;
- V-5: `H_dep`'s trivial long-input collisions, and update Δ11 to name `H_dep` in option (a), guidance item 3 and option (b)(2);
- V-6: `⌊w/2⌋`-bit pieces;
- V-7: "with `t` ground", and cite C-4.12 line 1309;
- V-8: scope the axiom-audit sentence to the printed theorems.

**Caveats that remain, as R15 §7 said:**
- U-3, U-8 and U-10 are not settled by a freeze.
- FS-12.12's Fix 57 to 61 remain checked by review only (L-96).
- This verification read the Lean source but ran nothing. Every [Src] statement above is a reading, not a compilation.
