# V18: verification of C-5.6's [C-5.6] edits

**Date:** 2026-12-18. **Kind:** a narrow, verification-only check. **Object:** the paragraphs tagged [C-5.6] in `foundations/candidates/C-5.6.md` (committed at `21ff082`), checked against `research/counterexamples/V17-verification-C55.md` and `foundations/candidates/C-5.5.md`.

**Scope.** This check covers four items:
1. Δ10's new query cost (V17-1, M-16).
2. Δ15, MO5's let test (V17-2, M-17).
3. §3.7 and rule R-CU.
4. The FT rows F-68 to F-71, and the reclassification of F-31 and F-35.

Nothing else in C-5.6 was checked.

**Inputs read:**
- C-5.6, the [C-5.6] paragraphs and the rows they cite (§0.1, §1.0V2, §1.0F, §1.0M2, Δ9 and Δ10, Δ15, §3.3, §3.5 to §3.7, L-108);
- V17 §4.2, §4.3 and §6;
- frozen C-4.12, **searched only**: line 978 (MO5) and line 1330 (query cost);
- committed C5 Lean source at HEAD, read only:
  - `L5.lean`: `letEnv`, `evalQ`;
  - `Cost5.lean`: `tcost5`, `costE5`'s LET rows, `costQU5`, `obsH`;
  - `Core.lean`: `Logic5`'s fields, `resolveOne`, and the `L5` instance;
  - `Reach.lean`: `Formula.letOK_ren5`;
  - `git grep` for every use of `costQU5`, `obsH`, `letEnv` and `letOK`.

**Isolation:**
- No Lean, `lake` or build was run.
- The untracked `C5/Coop5.lean` was not read.
- `quintessence-sealed` was not read, listed or hashed.
- Only this file was written. Nothing was committed.

**Labels:**
- [Src]: a reading of Lean source.
- [CEx-hand]: a worked example, checked by hand.
- [IA]: an informal argument.

## 1. Δ10's query cost (V17-1)

The new formula is

`costQ^u({ū : φ}) = 1 + E(φ, ∅) + Σ_b Σ_a (1 + Σᵢ tc(uᵢ, (b ∪ a)⁺))`.

**(a) Is the prefix computation charged? Yes, inside `E(φ, ∅)`.** [CEx-hand] The example is `{y·y : [y := Σ_{x:Int}[x : R(x)]] (0 = 0)}`, with `R = {(c)}` and `c` of k cells. The query has no output variables.

At `B = ∅`, the LET-Σ row has `U = ∅`, because `x` is the aggregate's own variable. It charges:
- `2`;
- `E(R(x), ∅) = O(|R|)`;
- for the single generated binding, `(1 + tc(x) + cells_u(c)) = 1 + 0 + k`;
- `E(0 = 0, {y ↦ c}) = O(1)`.

So the Σ is charged **Θ(k)**. The output sum has one `b` and one `a`. It charges `1 + tc(y·y, {y ↦ c}) = 1 + (1 + 0 + 0 + k·k)`, which is **Θ(k²)**. The total is Θ(k²). C-5.6's example text and C-5.5's figure ("= 2", for `tc` alone) are both right.

"Not charged again" therefore means "charged once, by the LET rows". It does not mean "charged nowhere". The text's claim that those rows enumerate the output variables free in `Aⱼ` is right [IA]:
- At the prefix, `B = ∅`, so every output variable free in `Aⱼ` is unbound and is in that row's `U`.
- Earlier prefix variables are in `B` (Fix 56), so they are not enumerated.
- `Enum(U)` ranges over the same `D`, so it covers every assignment that the output sum uses.

When `U = ∅`, the prefix is charged once even though there are many answers. That is sound for Hyp-E, because an evaluator can compute the prefix once and reuse it.

**(b) A `⊥` prefix value is well defined.** By Δ9 (issue 13) and `query_prefix_distinct`, the `yⱼ` are distinct from each other and from `x̄`. So `c⁺` is a function. A let variable may be bound to `⊥` (Δ10, Bindings). Every term row is defined on `⊥`:
- `cells_u(⊥) = 1` (FS-1.4);
- `H` uses its non-`Str` branch on `⊥`;
- `cmp` is 0 on `⊥`.

The prefix values are FS-4.3's values by definition, so NO-6's remaining agreement clause is not widened.

**(c) The formula reduces to C-4.12's.** With `m = 0`, `c⁺ = c`. The formula is then character for character C-4.12's line 1330, `tc(uᵢ, b ∪ a)`. ✓

**(d) The formula matches the evaluator.** [Src]
- `evalQ` reads the outputs as `evalT H P (letEnv H D N S P q.φ (bindL env0 xs a) ρ0)`.
- `letEnv` follows only the leading `letSum`/`letCat` chain, and each value is computed under the environment so far. That is exactly the `c⁺` of the text.
- M-16's replacement, `tcost5 u H P (letEnv H D N S P q.φ a ρ0) t`, uses `costQU5`'s own `D = dom q.φ q.out S P` and `N`. These are the same as `evalQ`'s. ✓
- F-31's "Direction" is right: on a prefix variable, `tcost5` charges `⊥` at `cellsV = 1` or `hc = 0`, which is never more than the true charge.

**(e) The properties are expected to survive M-16.** The `letEnv` counterparts that M-16 marks [IA] **already exist** as [MC-C5]. They are not printed in `Axioms.lean`, but they are used by printed `evalQ` theorems:
- renaming: `letEnv_ren` (`Generic.lean:407`) and `letEnv_rel` (`GenericSet.lean:262`), with `tcost5_rel`;
- set-extensionality and locality: `letEnv_rel` with `π = id` (its hypothesis is over `φ.refs` only);
- antitonicity: `letEnv` takes no `u`, and `tcost5_anti` (`Anti5.lean:71`) holds for any environment;
- conservativity: `letEnv_up` (`Conservative.lean:143`).

The theorems to re-check after M-16 are `costQU5_up`, `costQU5_anti`, `costQU5_rel`, `costQU5_generic`, `costQU5_congr` and `costQ_locality5`. `obsH` changes by definition, but no theorem uses it.

**Over-listing.** `outcome_dependence_L5E` (`SetExt.lean`) has **no query-cost part**. `SetExt.lean` reads only `L.cost`, the sentence cost. `Logic5` has no query-cost field, and the machine never reads `costQU5`. Listing it is harmless, but inaccurate (E-2).

Hyp-E's rows hold for outputs [IA]. Hyp-E is ABSENT in the model.

**Verdict on item 1: correct.** No core or non-core defect.

## 2. Δ15 and M-17

**The decision is sound.** C-4.12 line 978 requires "`code_c` is a constraint sentence (FS-4.2)". Δ9 puts the let test in FS-4.2. So Δ15 is [Text], as claimed. An empty scope is right, because a constraint is a sentence. The claim that reachable states are unchanged follows.

**Item 37 resolution order: no interaction.** [Src]
- `resolveOne`'s `installGuardS` case produces `.installGuard c (L.renF (substF5 rs) code) g'`.
- For `L5`, `renF = Formula.ren`.
- `Formula.letOK_ren5` (`Reach.lean:720`) proves `(Formula.ren π φ).letOK sc = φ.letOK sc` [MC-C5].

So it makes no difference whether the test runs before or after resolution. Δ15's "[IA]: binds no variable" can cite that lemma (E-4).

If M-17 is made in `cvocab`, the test is applied in `guardAuth` to the resolved `installGuard`, so the slot path is covered automatically. `metaOK_L0E` and `slotOK_L0E` are supported by `Formula.letOK_up`. M-17's re-check list is adequate. After M-17, F-68's last sentence ("not part of `cvocab`") becomes stale. C3 covers that.

## 3. §3.7 and R-CU: the labelling rules

R-CU's conditions (i) to (iii) are sound. Scoping it to C-4.12 **conjectures** (RC-37, and MC-T10b′(ii)), with theorems carried as [IA], keeps [MC] evidence about C-4.12's machine apart from C-5.

Spot-checks:

| # | Sentence | Result |
|---|---|---|
| 1 | §3.3 RC-22: "MC-T22(a-coop) and (c) are **[IA]** for F₅.₆ … [MC] on C-4.12's machine only" | ✓ |
| 2 | §3.6 RC-37 and §3.7 B: "[Conj, unchanged] (R-CU)". No sentence cites MC-T16 or G1c as evidence (condition iii; checked by grep) | ✓ |
| 3 | §3.7 B NO-10 "[IA]" against §3.6 "open; necessity only: `e7_alone`, `e7_conj`" | ✓ |
| 4 | Status block item 5: "RC-37 … is relabelled under it, **and so is the C-5 status of MC-T22(c) (RC-22)**" | ✗ Contradicts §3.7 ("[IA] (not R-CU)") and §1.0V2 (E-1) |
| 5 | §3.7 A lists "the done parts of NO-8 (the antitone clause)" as **discharged**, but §3.6 says NO-8 is "open (RECHECK)", L-108 says "NO-8 … open", and the clause is proved on WRho5's **abstract** model (F-62 DEV) | ✗ Unqualified (E-5) |

RC-36's history half, RC-1/NO-14's linear time, NO-6 to NO-9 rest, and RC-23 rest are all [IA], with no MC wording. ✓

None of the carried items is presented as machine-checked.

## 4. The FT rows

**F-31 and F-35 to DEV: correct,** with V17's notes. Apart from E-2, the notes are accurate.

**F-68 to F-71: accurate** as read [Src]:
- F-68: the `cvocab` text matches `L5`.
- F-70: `Logic5`'s fields are as listed. FS-4.4's properties are separate interfaces.
- F-71: the hypotheses are traced honestly. `hτ`'s non-equivalence is disclosed, and NO-15's split label is stated.

**Counts re-derived by script: 70 rows, 43 EXACT, 21 DEV, 6 ABSENT.** ✓ (F-62's status cell parses only after unescaping `\|`.) After M-16 and M-17 the expected counts are 45, 19 and 6. ✓

## 5. Issues

- **Core:** none.
- **Non-core:** none.
- **Editorial:**
  - **E-1.** Status block item 5: replace "and so is the C-5 status of MC-T22(c) (RC-22)" with "MC-T22(c)'s C-5 status (RC-22) is stated as [IA] (not R-CU)".
  - **E-2.** Remove "the query(-cost) parts of `outcome_dependence_L5E`" from M-16, F-31, the §3.6 RC-15 row and §3.7 A. Its proof reads no query cost.
  - **E-3.** In M-16, replace "[IA]" for the `letEnv` counterparts with [MC-C5] `letEnv_ren`, `letEnv_rel` and `letEnv_up`, and cite `tcost5_anti` and `tcost5_rel`.
  - **E-4.** In Δ15's last sentence, cite [MC-C5] `Formula.letOK_ren5`. Resolution is `L.renF (substF5 rs)`.
  - **E-5.** In §3.7 A, qualify NO-8's antitone clause: "on WRho5's abstract model (F-62 DEV); NO-8 stays open".

## 6. Verdict

**Fit to freeze after M-16 and M-17 (C1 to C3).** E-1 to E-5 are one-line edits. None blocks the freeze. They can be made with C1 and C2 and need no new draft. M-16 is expected to be mechanical, because the `letEnv` lemmas already exist.
