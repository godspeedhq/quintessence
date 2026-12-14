# R14: adversarial review of candidate C-5.2 (draft 3), narrow

Reviewer: R14 (adversarial; aim: break C-5.2; no stake in it). Narrow scope, as R13 §7 recommended:
1. the CX statements of Δ11 (FS-14.1, FS-14.2);
2. the removal of `[cf]`;
3. the FS-12 residues (Fix 58, Fix 60, Fix 61, Fix 62) and the cost table for shape and domain guards;
4. the response table to R13 (§1.0);
5. new text in draft 3: D2 dropped (L-112), NO-7 to NO-12, and the E-7 and E-8 edits.

Inputs:
- **Read in full:** `foundations/candidates/C-5.2.md` and `research/counterexamples/R13-adversarial-review-C51.md`.
- **Read as source only:** `formal/lean/Quintessence/C52/CfRemoved.lean`. It was **not** run.
- **Read in frozen C-4.12 v1:** FS-12.0 to FS-12.7 (including every E₀ row), FS-12.9 (the χ paragraphs and "events with no induced step"), FS-14 A3 and A4, and FS-1.2's storable sorts.
- **Searched, not read in full:** `C-5.1.md`, for residual `[cf]` text and the origin of Fix 57's wording.
- **Not re-read:** R12, C-5.0, F-027, and the regression case texts. Where I rely on them, I rely on C-5.2's or R13's account.

Constraints observed:
- **No Lean was run.** Another agent is building the machine model, and RAM is limited. This is a paper review.
- `quintessence-sealed` was not read, listed or hashed.
- Nothing was committed, and no existing file was modified.

Tags:
- **[CEx-hand]** is a hand-checked instance.
- **[Text]** is an argument from the candidate's text.
- **[IA]** is my informal argument.
- **[Known, UNVERIFIED]** is a literature fact cited from memory and not re-checked.

Classes are used as in R10 to R13:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption or an outcome claim. Overstatements are counted here.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Blocks the Lean machine model? |
|---|---|---|---|
| **W-1** | **CX statements are vacuous as defined, and NO-11 is false as stated.** (a) A deterministic, `H`-uniform, constant-memory rho walk finds a collision of **every** admissible `H` within about 2^260 steps, whatever its input. With the explicit constant `c_X = 2^262`, **every** pair `(S, P)` has a CX statement, `P = false` included. NO-11's proof assumes `2^256 > B + 2`, which fails for such `c_X`. (b) The extractor model is a RAM with fixed 64-bit words, so it cannot address an execution ε of more than 2^64 words. With a small `c_X`, the CX statements that §4 expects for P-A1 and P-A5 are then false on such ε. With a large `c_X`, they are vacuous. (c) NO-11's quantifier order is ambiguous, and its "∀H ∃ε" reading is false | **Core** (FS-14.1 text). It lies outside FS-14's relation and outside the machine | **No.** Fix before any CX claim is made or frozen |
| W-2 | **An S can supply its own collision.** If S(H)'s `init` or outcomes contain a collision of `H`, every P has a CX statement with a trivial linear extractor, even with a small `c_X`. NO-11 does not exclude this case. The FA-H reading catches it only informally. This matters because the designer writes the collision-explicit S (U-8) | Non-core (**overstatement** of non-vacuity) | No |
| W-3 | **PB2-1's witnessed prefix-sum guard is unsound** when a letter of the word has no `Wt` entry. An illegal word is admitted under a crafted witness, which violates A2 and A3(b) [CEx-hand] | Non-core (§4 example) | No |
| W-4 | **`T_R^{(w)}` has two definitions.** FS-12.3 keeps C-4.12's `Σ_t time_R(ρ, t)`, which under Fix 57 is a sum of per-step maxima. FS-12.5 defines it as `max_P Σ_t`. They differ, and `w_ρ̂` (and with it every host charge) depends on which one is used. The defect dates from C-5.1, and R13 missed it | Non-core (cost layer) | No (FS-12 driver) |
| W-5 | **Minimality and limitations.** (a) CX is FS text ([Def] in FS-14.1), but no FS clause uses it. After W-1, its content is a concrete-security convention. (b) L-112 does not say that an S with a witness-decidable domain that has no D1 form (such as 3-colourability) is then generally **not accommodated** | Non-core (minimality) | No |
| E-11 | BI-2: Δ5 says §4 uses BI-2's `Int` labels, but §4's BI-2 row keeps the TC domain and argues that no guard runs | Editorial | No |
| E-12 | The label-closure row covers `edges` but not `refs`. Node-label uniqueness must be part of **S's domain**: the guard does not make honest input unique | Editorial | No |
| E-13 | Two wording problems. (a) The "guard of its own" gloss names only head references, but conjoining `δ_o` with `WIT_j`, `z_j` or `principal` also widens `mvals`. (b) Line 497 says the **graded** relation is C-4.12's plus domains, but Δ7 changes FS-12.9 | Editorial | Yes for (a) (one sentence); no for (b) |
| E-14 | Small slips. (a) NO-12 takes "the step A3(b) provides" for every failed honest invocation, but some honest events have no induced step (C-4.12 Fix 42, vetoes). (b) P-A1's row says "`c_X` is linear" (`c_X` is a constant). (c) P-A1's extractor needs `Inv_S` ("id = `H`(content)") on `init`. (d) Δ6's "injective `H*`" with 32-byte outputs does not exist. (e) The budget is "linear" in a serial form that repeats every state | Editorial | No |
| E-15 | Fix 62 **restricts** R's instruction set (no division or remainder), so it changes 𝓡(S). It does not only "name" the operations, and it should say so | Editorial | No |
| E-16 | The toys are weaker than the text suggests. `acc_indep_hin` is `Iff.rfl`. `fixed_pair_not_uniform` separates the pair with an `H : String → Bool`, which is not admissible. They are honest as toy shapes, but they carry almost no evidential weight | Editorial | No |

**Counts:**
- core **1** (W-1);
- non-core **4** (W-2 to W-5; W-2 is an overstatement);
- editorial **6** (E-11 to E-16).

**R13 verification tally (15 rows: 11 ids with N-7 in three rows, plus 2 residue rows):**
- **13 verified**;
- **Z-1: closed for FS-14, but the replacement is defective.** `[cf]` is gone and FS-14 is unqualified, but the CX mechanism that replaces it is vacuous as defined (W-1). The re-run claim (c), "a CX statement for P = false is false", is false;
- **N-10: partially closed.** Every missing obligation is now listed, but NO-11 is false as stated (W-1(a), (c)).

No row is newly broken by its own fix.

---

## 2. Verification of the response table (§1.0)

| R13 id | Verdict | Notes |
|---|---|---|
| Z-1 | **Closed for FS-14; replacement defective** | **Re-run against FS-14 [Text; IA].** `K_triv`: the honest `put` at `init` is admitted with `F\|V_K` unchanged, so A1 and A2 force `α(σ′) = α(σ₀) ≠ s′`, a contradiction. With the guard negated, A3(a) fails. `K_slow`: A6 holds on every relevant host run (C-4.12 FS-12.9 χ), so its Θ(\|Key\|²) guard breaks grade 1. Fresh hashing excludes nothing. The grep is clean: every remaining `[cf]`, `Hin` and `Happ` occurrence is history or a withdrawal note. **Defect:** CX statements are vacuous as defined (W-1), so "a CX statement for P = false is false" is false |
| N-7(a) | **Verified** | `n ≤ n^H` holds whatever `n^R` is, and `n^H` is presentation-free. This matches C-4.12 FS-12.2, where R resolves demonic choices itself, so `abs_R` sizes really can differ by presentation. The maximum is a defensible [Eng] |
| N-7(b) | **Verified** | The false claim has been removed: it is gone from Δ7 FS-12.12 and from §6 item 58 (grep: no "do not depend on the bijection" remains). The quantifier "for every bijection" carries the dependence |
| N-7(c) | **Verified [IA]** | The non-entity storable sorts are exactly `Bool`, `Int`, `Str` and `Prin` (C-4.12 FS-1.2; `Num` is not storable). `≤_val` is a sum of total orders and therefore total. Tuples, steps and equal-length paths are ordered lexicographically, so their order is total too. Member steps exclude entity components, and index steps are numbers, so the order is **Ident-free**. The `Prin` injection is cost-side only. R13's instance resolves to `[(false)]` |
| N-8 | **Verified, with residues** | Checked against C-4.12's E₀ rows. **`WF_Map`/`WF_Seq` in `¬∃` form:** (N) at the top level has `U = ∅`. In (C), the first `ARG_i` atom costs `1 + m`. Each key-ground probe has `\|M\| = 1` on functional input. The total is Θ(‖ARG_i‖). **No repeated entity:** Θ(m). **General TC acyclicity:** `x` occurs on both sides, so it is not free and is enumerated, and case (i) applies. On a path this gives Σ min(i, V−i) = Θ(V²). That is correct. **BI-2's single-source sentence:** `TC(r, x)` generates every reachable `x`, then case (i) runs per `x`, which is still Θ(V²) on a path. **The draft is right and R13's remark was wrong.** **Rank witness:** sound under every witness (ranks increase strictly around any cycle) and linear. Under A3(b), a failure with a bad witness on an in-domain argument is unconstrained when S succeeds, so its label does not matter. **Residues:** W-3 (PB2-1), E-11, E-12 |
| N-9 | **Verified (moot)** | `Hin` no longer exists. CX ranges over S-executions from `π·init`. See E-14(c) |
| N-10 | **Partially closed** | NO-7 to NO-12 are present and NO-3 and NO-4 are withdrawn. NO-7: the decoding argument checks [IA]. NO-10: checks, given that `refs(δ_o) = ∅` and the parameters agree. **NO-11 is false as stated** (W-1). NO-12: see E-14(a) |
| N-11 | **Verified** | D2 is gone everywhere except in history and withdrawal notes. L-112 records the loss, but see W-5(b) |
| O-3 | **Verified** | The R12 table is kept as history and re-graded. §0.2 item 4 is rewritten. Rogaway is now cited for an explicit-reduction form, which fits [Known, UNVERIFIED (high): Rogaway, "Formalizing human ignorance", VIETCRYPT 2006]. The new non-vacuity wording overstates, but that is a new finding (W-1, W-2) |
| E-7 | **Verified** | Δ5 "Use", Δ13 and NO-10 now require a guard of its own. See E-13(a) |
| E-8 | **Verified** | `invoked = ⊥` is excepted in both Δ9 and Fix 56 |
| E-9 | **Verified** | LET-CAT's `U` includes `k` |
| E-10 | **Verified (moot)** | D2 is dropped |
| N-1 residue | **Verified** | Fix 62 names shifts and masks. Rotations are built from two shifts and an OR. See E-15 |
| N-4 residue | **Verified** | §3.4 states that L-96's risk grows, and names Fix 57 to Fix 61 |

---

## 3. Core defect

### W-1. CX statements are vacuous as defined [Text; IA; CEx-hand]

**Text (FS-14.1).**
- An extractor is "one deterministic program for a word RAM with 64-bit words", with oracle access to `H`.
- `c_X` is "an explicit constant, a number written in the statement".
- The statement reads: "for every admissible `H` and every S-execution ε, if `P(H, ε)` is false, then `X^H(ε)` halts within `c_X·(1 + bits(ε))` steps … and outputs `(c, c′)` with `c ≠ c′` and `H(c) = H(c′)`".
- NO-11's proof fixes ε, takes `B := c_X·(1 + bits(ε))`, and uses "there are `2^256 > B + 2` values".

**(a) A generic extractor makes every (S, P) CX-true.** Let `X_ρ` ignore ε and do the following:
1. Let `x₀` be 33 zero bytes, and `x_{i+1} := H(x_i)`. For `i ≥ 1`, `x_i` lies in the set of 32-byte strings, which has 2^256 elements.
2. Let `(i, j)` be the least pair with `i < j` and `x_i = x_j`. Then `i ≥ 1`, because `x₀` has 33 bytes. Also `j ≤ 2^256 + 1`.
3. By minimality, `x_{i−1} ≠ x_{j−1}`, while `H(x_{i−1}) = H(x_{j−1})`.
4. Floyd's or Brent's cycle finding gives `λ = j − i` with O(j) evaluations and O(1) memory. A lockstep walk from `x₀` and `x_λ` then stops at the first `k` with `x_{k+1} = x_{k+1+λ}`. That `k` is `i − 1`, and the walk outputs `(x_{i−1}, x_{j−1})`.
5. Every query is on a string of at most 33 bytes, so it costs `hc₆₄ = 2`. Each step uses O(1) 64-bit words.

The total is below 2^262 steps for **every** admissible `H` [IA; the rho/Floyd argument is standard, Known, UNVERIFIED (high)].

`X_ρ` is one program for every `H`, reaches `H` only by queries, and is deterministic. So for every `(S, P)`, the pair `(X_ρ, c_X = 2^262)` is a CX statement, because the budget `c_X·(1 + bits(ε)) ≥ 2^262` is met for every ε. Three consequences:
- **NO-11 is false as stated.** Its proof is valid only when `B + 2 < 2^256`.
- **§1.0's re-run (c)** ("a CX statement for P = false is false") is false.
- **The non-vacuity claims are overstated:** §0.2 item 4 ("it has a non-vacuity obligation … does not make it true"), A-ALG-6, and §3.2 ("the smallest checkable form … that is not vacuous").

The "Concrete, not asymptotic" paragraph saw the pigeonhole bound only for long executions. It missed that the extractor need not read ε at all. This is the CX-side counterpart of R13 Z-1(b).

**(b) Fixed 64-bit words.** A RAM whose words are 64 bits addresses at most 2^64 words, but S-executions are unbounded. Take any admissible `H`. For P-A1's P, there are S-executions in which the only `collision` step lies beyond address 2^64, because collisions exist for every `H`. With a small `c_X`, `X` cannot read that step, and the budget `c_X·(1 + bits(ε))` is far below the rho cost for every ε between 2^70 and about 2^250 bits. So the CX statement that §4 expects for P-A1 is **false** with a small `c_X`. The same holds for P-A5. With a large `c_X`, by (a), it is vacuous. FS-12.3 solved the same problem for R with `w_ρ`; FS-14.1 needs the same device.

**(c) Quantifier order.** NO-11 reads "if some ε is an S-execution of S(H) and has `P(H, ε)` false, for every admissible `H`". The proof needs **∃ε ∀H**. The reading **∀H ∃ε** is false. Instance [CEx-hand]:
- S is a log of client strings, and P is "no two logged strings collide".
- For every `H`, some ε logs a collision, so P fails on it.
- Yet `(S, P)` has a CX statement: hash every logged string, radix-sort the 32-byte values, and scan for a duplicate. That is linear.

**Fix (all three parts are needed before any CX claim is frozen):**
1. Run X with word size `w_ε := max(64, ⌈log₂(2 + bits(ε))⌉)`, charging oracle queries `hc_{w_ε}`, as FS-12.3 does for R.
2. Make the constant part of the statement: write "CX statement **with constant c**". Restate NO-11 as follows: if **∃ε ∀H** (ε is an S-execution and `P(H, ε)` is false), then there is no CX statement with `c·(1 + bits(ε)) + 2 < 2^256`. Correct the proof's bound to match.
3. Record a limitation: "has a CX statement" with unbounded `c` is trivial (W-1(a)). Under FA-H, a CX statement is informative only when `c·(1 + bits(ε))` is far below the generic collision-search cost of the deployment `H`. For SHA-256 that cost is about 2^128 evaluations [Known, UNVERIFIED (high)]. §4's P-A1 and P-A5 rows must then state `c_X` as a number.
4. Correct §1.0's re-run (c), §0.2 item 4, A-ALG-6 and §3.2 to match.

**Not affected:** the decision to remove `[cf]` from FS-14. FS-14's relation does not use CX. "Why removal, not repair" (1) still stands, but it should not contrast "vacuous repair" with "non-vacuous CX" without the concrete bound.

---

## 4. Non-core findings

### W-2. An S can supply its own collision [IA; CEx-hand]

FS-13 lets S be any mathematical object, even an uncomputable one (G1a's `RegF f`). Δ6 lets S apply `H`. Let `S′(H)` be any S whose `init` also holds a fact `Coll(c₁, c₂)`, where `(c₁, c₂)` is the least collision of `H` (computable by search, and it exists for every admissible `H`). Then:
- for **every** P, the extractor "read `Coll` from `s₀` and output it" meets the CX statement with a small `c_X`;
- NO-11 does not apply, because the violating ε depends on `H`;
- `S′(H)` is accommodated whenever `S` is, by a K whose script writes the pair. That K depends on `H`, which FS-14's `∃K` for a fixed `H` allows.

So a CX statement of soundness can hold for an **unsound** `S′`, for example a P-A5 log whose `verify` accepts everything.

Under the FA-H reading the collision is known (it sits in `σ₀`), so nothing follows about real runs. But the formal predicate "has a CX statement" does not see this. The designer writes the collision-explicit presentation (U-8), so this is the designer's channel.

**Fix (one of):**
- require `init` to be independent of `H`, and S's outcomes to be defined uniformly from an `H` oracle with no outcome that stores or returns a value chosen by search over `H`; or
- require X's output to consist of strings that S applies `H` to at a step of ε that violates P.

Either way, state the hygiene condition beside U-8.

### W-3. PB2-1's witnessed guard is unsound when a letter has no weight [CEx-hand]

The guard pair in §4 checks position `p` only when `ARG_2(p, a) ∧ Wt(a, d)` binds. Take the word `[x, b]`, where `x` has no `Wt` entry and `Wt(b, −5)`.
- **C-5.1's `∀k` form:** the prefix sums are 0 and then −5, so it **rejects**.
- **Witnessed form with `WIT_1 = {(1, 10), (2, 5)}`:** position 1 is unchecked. At position 2, `1 < 2`, `WIT_1(1, 10)` holds and `5 = 10 + (−5) ≥ 0`, so it **passes**.

The invocation is admitted although S fails, which violates A2 and A3(b).

The "by induction on `p`" claim needs a hypothesis: every letter of the word has exactly one `Wt` entry. **Fix:** add the guard `¬∃p a. ARG_2(p, a) ∧ ¬∃d. Wt(a, d)` (with `Wt` functional by `Inv_S`), or put "letters in the alphabet" in S's domain and say so. The cost stays linear.

A side note: C-5.1's form costs Θ((m + |D_Int|)·m), not Θ(m²), because `D_Int` includes `Wt`'s weights. This is editorial.

### W-4. `T_R^{(w)}` is defined twice [Text]

- FS-12.3 (C-4.12) defines `T_R^{(w)}(ρ) := Σ_t time_R^{(w)}(ρ, t)`. Fix 57 makes each `time_R` a per-step maximum over presentations.
- FS-12.5 (Fix 57) defines the total as `max_P Σ_t`.
- Δ7 only **adds** the sentence "`T_R` is the maximum over presentations". It does not replace FS-12.3's formula.

The two totals differ whenever different steps are maximised by different presentations, and L-109 concedes exactly that case. `w_ρ̂` depends on `T_R`, and through it every host charge. Both readings are antitone, so `w_ρ` exists either way. **Fix:** replace FS-12.3's formula explicitly. This text dates from C-5.1.

### W-5. Minimality and limitations [Text]

- **(a)** CX is labelled [Def] in FS text, but no FS clause depends on it (§3.2 says so). After W-1 it is a concrete-security convention for stating S's obligations. **Fix:** keep it, but label its forcing as "evidence convention" in §0.3, or move it beside the methodology.
- **(b)** L-112 says that S "must then define outcomes on the whole of `Arg_o`". It does not say that, for a domain such as 3-colourability, the template must then decide non-membership exactly in order to give S's failure. With only witness-checking guards, that is not possible in L₅ [IA], so such an S is generally **not accommodated**. **Fix:** state this.

---

## 5. Editorial

- **E-11.** Δ5 (line 293) says that §4 uses BI-2's `Int` labels. §4's BI-2 row keeps "acyclic from the root (TC)" and relies on `sat` being an observer, so no guard runs (A4 constrains only domain arguments). That reasoning is correct. Delete the line-293 sentence, or align it.
- **E-12.** The label-closure sentence omits `refs` (`ARG_4`). "The uniqueness conjunct makes [uniqueness] true of honest input" reverses the logic: honest input is unique only if uniqueness is part of S's domain (a presentation change, U-3). Otherwise the guard rejects honest input, and A3(a) fails.
- **E-13.** (a) Δ5 "Use" should say "not conjoined with **any** other formula". Conjoining with `WIT_j`, `z_j` or `principal` also changes `mvals` under R-DOM, and NO-10 already assumes a separate guard. (b) Line 497: "correctness relation … C-4.12's with Δ13's domains; graded relation via Δ7's FS-12.9".
- **E-14.** (a) NO-12 should say "where A3 or A4 provides an induced step". (b) P-A1's row says "`c_X` is linear". It should say "the extractor runs in linear time, `c_X = …`". (c) P-A1's extractor is correct only if every `Obj(id, c)` reachable from `init` has `id = H(c)`. State it as an `Inv_S`. (d) Δ6: "an injective `H*`" with 32-byte outputs does not exist. Say "an idealised digest map". (e) `bits(ε)` serialises every intermediate state, so "linear in the execution" is linear in Σ_t |s_t|. Say so.
- **E-15.** Fix 62 omits division and remainder, so it narrows 𝓡(S). That is a definitional choice, not a naming. State it as one, and note that X (FS-14.1) uses the same instruction set.
- **E-16.** `acc_indep_hin` is `Iff.rfl`, and `fixed_pair_not_uniform` uses a 1-bit `H`. Both are honest as toy shapes. The text should not imply that they test admissible `H` or budgeted extractors.

---

## 6. Attacks that did not break the draft

- **Residual `[cf]`:** I found none in force. Every occurrence is history, a withdrawal or a "not recommended" note.
- **FS-14 relation:** the correctness clauses are C-4.12's plus Δ13's domains, A3 and A4 are restricted to `Dom`, and no collision exemption remains.
- **R13's tricks:**
  - a fixed colliding pair fails both against FS-14 and as a CX extractor (non-adaptive case);
  - `K_slow` fails grade 1;
  - a finite H-independent table cannot meet the unrestricted FS-14 for `RegF f` (G1a, RC-19).

  The only residual table-style trick is W-1(a), and it acts on CX, not on FS-14.
- **Idealised S smuggled back:** none into the relation. Idealisation now sits in U-8, and that is disclosed.
- **Fix 60:** `n ≤ n^H` always holds, and antitonicity per presentation carries over to the maximum.
- **Fix 61:** total and Ident-free (§2).
- **Fix 58:** the withdrawal is complete.
- **`WF_T` in `¬∃` form:** equivalent to the `∀` forms, the decoding is exact, and the cost is linear (§2).
- **Rank-witness acyclicity:** sound under every witness, and linear.
- **TC acyclicity:** Θ(V²) on a path, also from a single root. The draft is right here, and R13's remark was wrong.
- **NO-10 and E-8:** they check.
- **D1 equivariance:** unchanged from R13's analysis.

---

## 7. Gate verdict

**The Lean machine model does not need to stop.**
- Every finding lies outside the machine: in FS-14.1 (CX, which no FS clause uses), in the FS-12 cost driver (W-4, which C-4.12 never encoded, L-96), or in §4 examples.
- I found nothing in L₅, Β₅, E₅, FS-7, M-in or `WF_T` that the model would freeze wrongly.
- The one machine-adjacent edit is E-13(a), a single sentence on the separate domain guard. The model can adopt it directly: the guard is a separate member of the guard list.

**Before any freeze, fix:**
- **W-1**, all four steps: the word size `w_ε`; NO-11 stated with ∃ε∀H and the bound `B + 2 < 2^256`; CX statements carrying their constant, with §4 stating `c_X`; and the corrected non-vacuity claims.
- **W-2**, the S-side hygiene condition, or an explicit caveat beside U-8.
- **W-3**, the missing-weight guard in PB2-1.
- **W-4**, one definition of `T_R`.
- **W-5(b)** and **E-11 to E-16.**

**Another paper round is needed, but a small one.** I recommend a draft 4 with a verification-only check of FS-14.1 (CX) and the W-3 and W-4 edits. It can run in parallel with the machine model. Do not state any CX claim (P-A1, P-A5, R-ORD canonicity) as evidence until W-1 is fixed.
