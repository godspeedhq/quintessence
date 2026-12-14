# R15: adversarial review of candidate C-5.3 (draft 4), narrow

Reviewer: R15 (adversarial; aim: break C-5.3; no stake in it). Narrow scope, as R14 §7 recommended:
1. the response table to R14 (§1.0), row by row, and any residual collision, CX, FA-H or `[cf]` text that still carries normative weight;
2. the consequences of removing CX and FA-H (P-A1, P-A5, "no guarantee changes");
3. W-4: the single `T_R^{(w)}`;
4. W-3: the PB2-1 guard G0 and the hand re-check;
5. W-5(b): the escape case, against C-4.12 FS-14 A3's quantifiers;
6. Fix 62 (no unit-cost division) against the rest of FS-12.

Inputs:
- **Read in full:** `foundations/candidates/C-5.3.md` and `research/counterexamples/R14-adversarial-review-C52.md`.
- **Read in frozen C-4.12 v1** (`foundations/frozen/C-4.12-v1/C-4.12.md`): the template definition and FS-14 A0 to A5 (lines 1441 to 1484); FS-12.1's RAM bullet (line 1212); the annotated-reference bullet (line 1225); FS-12.3's `w_ρ` (line 1241); Fix 39 (line 642); "events with no induced step" (line 1359); `R_hash`'s obligation (line 1845). Search excerpts only for the rest.
- **Read as challenge text:** `validation/disclosed/withheld/challenges-v2-persistence.md`, A1 (lines 40 to 80) and A5 (lines 228 to 262). These are disclosed regression texts; C-5.3 says it did not re-read them.
- **Not re-read:** C-5.2, R13, R12, F-027 and the round results. Where I rely on them, I rely on C-5.3's or R14's account.

Constraints observed:
- **No Lean was run**, and `formal/lean/Quintessence/C5/` was not touched (a machine-model agent is running and RAM is limited). This is a paper review.
- `quintessence-sealed` was not read, listed or hashed.
- Nothing was committed, and no existing file was modified.

Tags:
- **[CEx-hand]** is a hand-checked instance.
- **[Text]** is an argument from the candidate's text, or from a cited text.
- **[IA]** is my informal argument.
- **[Known, UNVERIFIED (confidence)]** is a literature fact cited from memory and not re-checked.

Classes are used as in R10 to R14:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim. Overstatements are counted here.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Blocks the Lean machine model? |
|---|---|---|---|
| **X-1** | **W-5(b)'s hardness reason is wrong.** The escape case is correct. But the second bullet of Δ6 "What L-112 costs", L-112 and the §1.0 row say that "a witness cannot help", and that no L₅ guard decides non-membership "unless P = NP". A3(a) uses the **honest** witness, so a certificate of non-membership would help. The real barrier is that non-3-colourability has no certificate within FS-7's witness cap, which holds if NP ≠ coNP. "Unless P = NP" claims the impossibility under a weaker assumption than the argument supports | Non-core (limitation [IA] mis-argued) | No |
| X-2 | **C6 still relies on `H` being collision-free.** §4's C6 row says `H` and `ser` give "a canonical **value order**" on acyclic content. With collisions, content ordered by `H`-names is only a preorder. §5's R-ORD row has the caveat, but the C6 row does not | Non-core (overstatement in a [Hyp] row) | No |
| X-3 | **The CR obligations of P-A1 and P-A5 are mis-described.** The ledger (Δ11 row) and §4 call them "statements about deployments", which no regression case forces into the foundation. The challenge text says otherwise. (a) P-A1's CR is **execution-relative**, and its I3 "must be PROVEN from CR". (b) P-A5 says "T3 must be reduced to CR explicitly". Disclosure through U-8 is there, but the rows should quote the obligations. For P-A1, I3 in fact holds without CR in the collision-explicit S [IA] | Non-core (disclosure, outcome claim) | No |
| X-4 | **W-4's list of changed claims omits Fix 39.** C-4.12 Fix 39 admits a RAM program to 𝓡(S) only if "on every run, some `w` satisfies the bound", and Fix 39 lets members of 𝓡(S) be non-antitone. With `T_R = max_P`, that condition changes for such members. The antitonicity argument for `w_ρ` holds only for annotated references | Non-core (cost layer) | No (FS-12 driver) |
| E-17 | Some self-descriptions are literally false: "none of its clauses mentions collisions" and "No FS clause … concerns collisions". Several FS clauses mention collisions as disclaimers. One of them (FS-13, line 368) contains an unlabelled claim and normative-sounding advice | Editorial | No |
| E-18 | W-5(b) text: "A3 constrains failures under non-honest witnesses only where S fails" should read "only where `o(s, arg) = {fail ℓ}`" | Editorial | No |
| E-19 | Fix 62's "exactly" covers word operations, but it does not say that memory access, control, allocator calls and **random draws** keep C-4.12's charging, and `R_hash`'s realisability needs random draws. "Points one way" holds for positive grade claims only. Multiplication modulo `2^w` needs half-word splitting for Hyp-E's schoolbook row | Editorial | No |
| E-20 | Small slips: (a) §0.2 says "three rounds", then names two; (b) the E-14(d) row cites "L1 in Δ11", but the text is elsewhere; (c) "`Wt` functional is an `Inv_S`", but `Wt` is a template head; (d) "the cost to minimality is now negative" | Editorial | No |
| E-21 | **Pre-existing, outside the narrow scope.** SHA-256 is not total on `Str`, because its message length is below 2^64 bits. So the deployment instance is not an admissible `H` as FS-1.3 defines one, and NO-5's "for every `u`" argument ignores the limit | Editorial (deployment [Eng]) | No |

**Counts:**
- core **0**;
- non-core **4** (X-1 to X-4; X-2 is an overstatement);
- editorial **5** (E-17 to E-21; E-21 is pre-existing).

**R14 verification tally (18 rows):**
- **15 verified as stated**, including all seven "FIXED (moot)" rows. Every moot claim is honest: the clause it refers to is gone, and no FS clause used it;
- **2 verified with a residue:** W-4 (X-4) and E-15 (E-19);
- **1 partially closed:** W-5(b). The escape case is correct, but the reason given for the other re-presentations is wrong (X-1).

No row is newly broken by its own fix in a way that touches FS-14, L₅, Β₅, E₅, FS-7, M-in or `WF_T`.

---

## 2. Verification of the response table (§1.0)

| R14 id | Verdict | Notes |
|---|---|---|
| W-1 | **Verified (by removal)** | C-5.2's FS-14.1 (CX), FS-14.2(i) (FA-H), NO-11 and NO-12 are gone. A grep for `collision`, `CX`, `FA-H` and `[cf]` past line 186 finds only five kinds of occurrence: (i) history and withdrawal notes; (ii) the non-normative guidance in Δ11; (iii) disclaimers in FS text (FS-1.3, FS-14.1, FS-16.5); (iv) the FS-13 genericity paragraph; (v) the §4 P-A1 and P-A5 rows, which state that CR is external. None defines anything or carries a guarantee. §0.2 item 4, A-ALG-6, §3.2, §3.1(n), L-106, U-9 and the re-run (c) are all corrected. Residue: wording only (E-17) |
| W-2 | **Verified (moot)** | No CX predicate remains. FS-14 is unaffected: an S′ whose `init` holds a collision is simply another S. The hygiene condition is recorded as guidance item 5 |
| W-3 | **Verified** | See §3.3. G0 closes the hole, and the hand re-check of `[x, b]` is correct [CEx-hand]. The side note is adopted. Residue: E-20(c) |
| W-4 | **Verified, with one omission** | One definition, stated as a replacement. FS-12.5, Fix 57, NO-8, L-109 and RC-26 agree. Fix 39's 𝓡(S) membership condition is not listed (X-4) |
| W-5(a) | **Verified (moot)** | — |
| W-5(b) | **Partially closed** | The escape case is correct against A3's quantifiers (§3.4). The second bullet's reason is wrong (X-1). The disagreement with R14 is fair: R14 wrote "generally", and the escape is a real exception |
| E-11 | **Verified** | Δ5's BI-2 paragraph and §4 agree. The observer argument is sound, because A4 constrains only `Dom_q` and nothing makes an observer reject |
| E-12 | **Verified** | The `refs` closure has been added. Uniqueness is part of S's domain, and the logic now runs the right way |
| E-13(a) | **Verified** | Δ5 "Use", Δ13's consequence paragraph and NO-10 all say "conjoined with no other formula". The reason names `refs`, `mvals` and `consts`. The PB2-4 domain, a conjunction stated by S as one `δ_o`, is consistent with this |
| E-13(b) | **Verified** | Line 548 |
| E-14(a) | **Verified (moot)** | Guidance item 7 names the induced-step condition |
| E-14(b) | **Verified (moot)** | — |
| E-14(c) | **Verified (moot)** | The template stores `Obj(H(y), y)`, and its guard compares encodings. Neither needs `id = H(c)` as an invariant [IA] |
| E-14(d) | **Verified** | Line 368 and line 592 say "idealised digest map". The row cites "L1 in Δ11", but L1 does not contain the phrase (E-20(b)) |
| E-14(e) | **Verified (moot)** | Guidance item 1 |
| E-15 | **Verified, with a residue** | The text is stated as a restriction of 𝓡(S). See E-19 for its scope |
| E-16 | **Verified** | The status block, §1.0.1 and Δ11 all state the toys' weight. No claim in force cites `Quintessence.C52.*` |
| Residues (Z-1, N-10) | **Verified (moot)** | — |

---

## 3. Checks by scope item

### 3.1 Residual collision text (scope 1) [Text]

These parts are clean: the NO list (NO-11 and NO-12 are withdrawn, and L-108 lists NO-1, NO-2 and NO-5 to NO-10 as open), the limitations (L-106 is restated), the RECHECK list (no CX item, and still 37 items), §3.1(n) and §2.3.

What remains is in E-17 (wording) and X-2 (C6).

### 3.2 Consequences of the removal (scope 2) [Text; IA]

- **"No guarantee changes" is true.** No FS clause in C-5.2 used CX or FA-H (R14 W-5(a)). FS-14's relation is C-5.2's, and R14 §6 verified that it has no exemption. Δ0's "every `H`" reading is unchanged.
- **P-A1 now expects** accommodation (informal) of the collision-explicit S, with "no step fails with `collision`" left external, conditional on U-8. That is honest as far as it goes, but see X-3.
- **P-A5 now expects** accommodation (informal) of an S whose `verify_*` is defined by recomputation, with T3 external, conditional on U-8. That is honest about FS-14, but it understates what the challenge asks for (X-3(b)).
- **Reliance on CR elsewhere.** Only the C6 row relies on `H` being collision-free (X-2). P-A1's "re-putting after `gc` gives the same id" needs no CR. CAT's strictness argument needs none. The "What was lost" guard-cost bullet needs none.

### 3.3 W-3: PB2-1 (scope 4) [CEx-hand; IA]

**R14's word `[x, b]`.** G0 has the binding `p = 1, a = x`. Then `∃d:Int. Wt(x, d)` is false, so G0 fails. G0 reads no witness, so it fails under every witness. The re-check is correct.

**Further adversarial words.** All checked by hand; G0 to G2 behaved correctly on each:
1. `[c]`, `Wt(c, −1)`, witness `{(0, 1), (1, 0)}`. This tries to seed the recurrence from position 0. G2 at `p = 1` needs `y = d = −1` and `y ≥ 0`. The branch `1 < p` is false, so `WIT_1(0, 1)` is never read. **Rejected**, as S requires.
2. `[b, x]`, `Wt(b, 5)`, where `x` has no weight, witness `{(1, 5), (2, 5)}`. G0 fails at `p = 2`. **Rejected.** Under reading (ii), S must also give `unknown_letter` (the label of a letter with no weight) precedence over prefix legality, and the draft states that precedence.
3. `[c, a]`, `Wt(c, −2)`, `Wt(a, 2)`, witness `{(1, 0), (2, 0)}`. G2 at `p = 1` needs `y = −2`. **Rejected** under every witness.
4. A weight of the wrong sort, `Wt(a, "5")`. G0's `∃d:Int` is false, so it is **rejected**. S excludes this case anyway if its weights are `Int`.

**Sketch of soundness.** Positions are `{1, …, m}` by `WF_Seq`. Each has exactly one weight, by G0 and the functionality of `Wt`. G1 makes the witness functional. So, by induction, the witness entry at `p` is the prefix sum. The claim holds, **provided** `Wt` is functional at every K-reachable state.

That fact is about the template's head, not about S. It follows from α together with S's `Inv_S`, or from T2 when κ is transparent, or from a constraint of K's own. The text should say which (E-20(c)).

**Costs.** G0 is Θ(m), G1 is Θ(‖w‖) and G2 is Θ(m + ‖w‖). These check.

### 3.4 W-5(b): the escape case against A3 (scope 5) [Text; IA]

C-4.12 A3 (line 1473) has three parts:
- (a) if `o(s, arg)` **contains** a success, the invocation with the **honest** witness `W_K(θ, F, arg)` returns `ok`;
- (b) if `o(s, arg) = {fail ℓ}`, **every** invocation fails with a label in `λ_o(ℓ) ∪ Λ_w`, and the honest one fails with a label in `λ_o(ℓ)`;
- (c) concerns vetoes.

Nothing constrains a **non-honest** witness at a point where S has a success. C-5.3's Δ13 restricts A3 to `Dom_o`, and in the escape case `Dom_o = Arg_o`.

**The escape case.** S fails with `ℓ_D` exactly on non-members, and every other failure of S takes precedence over `ℓ_D`. So on a non-member that meets no other failure condition, `o(s, arg) = {fail ℓ_D}`. Each part checks:
- **Non-member, no other failure.** Earlier guards pass, and the colouring guard fails under every witness with a label in `λ_o(ℓ_D)`. This meets (b), for the honest witness too.
- **Member or non-member with another failure `ℓ_X`.** Then `o = {fail ℓ_X}`. The earlier guards fire, with labels in `λ_o(ℓ_X)`. This meets (b).
- **Member where S succeeds.** The honest witness is a colouring, so it passes, which meets (a). A bad colouring fails with `λ_o(ℓ_D)`, and no clause constrains that.
- **A2.** Every admitted invocation carries a valid colouring, so its argument is a member and S succeeds.
- **Precedence is necessary** [CEx-hand]. Suppose `ℓ_D` took precedence over some `ℓ_X` that members can also have. Then at a member with `ℓ_X` and a bad colouring, the colouring guard fails with `λ_o(ℓ_D)`, but (b) demands `λ_o(ℓ_X) ∪ Λ_w`. Putting the guard's label in `Λ_w` instead breaks the honest witness at non-members, which (b) requires to fail in `λ_o(ℓ_D)`.

So the escape is **correct**, and the precedence condition is necessary. The A3 gloss should name the single-failure condition (E-18).

### 3.5 W-4: the single `T_R` (scope 3) [Text; IA]

The definition is well-defined. A finite run has finitely many presentations, and each `T_R^{(w)}(ρ, P)` is a finite sum. Every actual execution follows one presentation, so the maximum over `P` is the right bound for addresses and counters.

For annotated references, each per-presentation total is antitone (Fix 60). A maximum of finitely many antitone functions is antitone, so `w_ρ` exists. That argument is correct.

The list of changed claims names five, and each checks in the text:
- C-4.12's FS-12.3 formula (line 402);
- C-5.2's added sentence;
- Fix 57 (line 902);
- NO-8 (line 833);
- L-109 (line 924).

The list misses one (X-4).

### 3.6 Fix 62 (scope 6) [Text; IA]

Fix 62 is consistent with the rest of FS-12:
- **Hyp-E's rows** (Δ10): schoolbook `·`, concatenation, `ser`'s LEB128, `H` per block and CAT by merge sort. None needs division. LEB128 needs shifts by 7 and masks, which are allowed.
- **`R_hash`'s realisability** (C-4.12 line 1845): it needs universal hashing over `w`-bit words, which multiply-shift provides without division. Whether multiply-shift meets the expected-charge obligation is [Known, UNVERIFIED (medium)], as the draft says.
- **`w_ρ` and FS-12.3:** no RAM operation is involved.

The scope problems are in E-19.

---

## 4. Non-core findings

### X-1. W-5(b): a witness can help, and the barrier is NP ≠ coNP [IA]

**Text.**
- Δ6 "What L-112 costs", second bullet: "A witness cannot help there: A2 and A3(b) quantify over every witness, and a non-honest client chooses it. For 3-colourability, no L₅ guard decides non-membership unless P = NP."
- The §1.0 W-5(b) row and L-112 repeat this.

**Why it fails.** A2 and A3(b) quantify over every witness, but they are **soundness** conditions. A3(a), completeness, uses only the honest witness `W_K(θ, F, arg)`. That is any function of the fact set and the argument, so it may be an exponential-time search.

Take the first re-presentation: S succeeds on non-members with outcome Y, and on members with outcome X. A template with two guard paths works:
- with a valid colouring witness, admit as X;
- with a valid **certificate of non-3-colourability**, admit as Y;
- otherwise, fail.

This is sound under every witness, and complete under the honest one. So it fails exactly when no such certificate exists that:
- fits FS-7's witness cap `β₀ + β₁‖args‖ + β₂‖F|Rd‖` (linear); and
- is checkable by an L₅ guard (polynomial, 𝓛2, [IA, RC-5]).

Such certificates for a coNP-complete language would put coNP ⊆ NP, so NP = coNP [Known, UNVERIFIED (high)]. The impossibility therefore follows from **NP ≠ coNP**. That is a stronger assumption than P ≠ NP, and it is not known to follow from it [Known, UNVERIFIED (high)].

The same holds for the second re-presentation, where `ℓ_D` takes precedence over `ℓ_X`. The template fails in `λ_o(ℓ_D)` under a valid non-membership certificate, runs the other guards under a valid colouring, and fails in `Λ_w` otherwise.

The first bullet ("as stated, not an FS-13 specification") and "no L₅ **sentence** defines 3-colourability unless P = NP" (Δ6, "Why D2 is dropped") are unaffected. A D1 sentence has no witness.

**Fix.**
1. Delete "A witness cannot help there", and replace it with "the template would need a certificate of non-membership within FS-7's witness cap, checkable in L₅".
2. Replace "unless P = NP" with "unless NP = coNP" in the second bullet, in L-112 and in the §1.0 row.

L-112's conclusion, "in general not accommodated", stands under the corrected assumption.

### X-2. C6 still relies on `H` being collision-free [IA]

**Text.**
- §4 C6 row: "`H` and `ser` give content-derived `Str` names, and so a canonical **value** order, for acyclic content (C6) [IA]".
- §5 R-ORD has a matching sentence.

**Problem.** If two distinct contents have equal `H`-names, the order induced on contents is a preorder, and a "canonical choice" between them is undefined. Collisions exist for every admissible `H` (Δ11). Without `H`, `ser` and CAT give an injective name, but on shared DAGs (C6's ROBDDs) the full encoding can be exponentially larger than the DAG [IA].

§5's R-ORD row already says that an S relying on distinct names must be collision-explicit, and that distinctness on a deployment is external. The C6 row does not.

**Fix.** Add the same caveat to the C6 row: the order is canonical only in a collision-explicit S, or under an external analysis. Alternatively, name the size cost of `ser`-only names.

### X-3. P-A1 and P-A5: what the challenges actually ask [Text; IA]

**Text.**
- The Δ11 ledger row says that P-A1's and P-A5's CR obligations "are statements about deployments, which the foundation leaves to external analysis", and that no regression case forces a collision definition.
- §4 calls T3 "an external claim about deployments".
- C-5.3 says it did not re-read the challenge texts.

**What the challenge says** (`validation/disclosed/withheld/challenges-v2-persistence.md`):
- **A1** (line 47): "Declared assumption permitted: `CR` (H is injective on every set of encodings that ever occurs in an execution)". Line 66: "I3 Acyclicity of the parent relation (must be PROVEN from CR and the construction order, not assumed)".
- **A5** (line 231): CR is "the adversary/environment cannot exhibit two distinct inputs with equal H outputs". Line 259: "T1-T4 as theorems; **T3 must be reduced to CR explicitly**".

**(a) P-A1.** Its CR is a predicate on **executions**, not on deployments. In the collision-explicit S, it is exactly "no step of this execution fails with `collision`", an S-level statement that needs no collision vocabulary.

I3 holds in the collision-explicit S **without** CR [IA]:
- A new `put` either finds its id already stored (same encoding: no change; different encoding: `collision`, no change), or inserts a fresh id whose parents are already in `dom(O)`, and so differ from it.
- Edges therefore point from newer to older ids.
- After `gc`, a re-inserted id is referenced by nothing, because I1 holds and the id was absent.

So §4 can record that I3 is discharged inside the S presentation. The obligation is not merely moot.

**(b) P-A5.** The challenge makes a reduction of T3 to CR an explicit **proof obligation**. F₅.₃ cannot state it. So "Accommodated (informal)" covers FS-14's relation and not the case's obligations; whether the case counts is U-8. U-8 does ask "whether a challenge's CR obligations can be met by an external analysis", so this is disclosed. But the §4 row and the ledger should quote the obligation, and the ledger should not say that no regression case asks for it.

**A suggestion, not a requirement [IA].** `verify_*` are operations of the log, so they read the state. A collision-explicit P-A5 S could fail `verify_inclusion` with `collision` when the recomputation reaches a root of this log but `d ≠ D[i]`. T3 would then hold inside S for heads of this log, as I3 does for P-A1. Foreign roots stay external.

**Fix.**
1. Quote both obligations in the P-A1 and P-A5 rows.
2. Record I3's internal discharge.
3. Restate the Δ11 ledger row: "P-A5 asks for a reduction to CR, which F₅.₃ leaves external (U-8)".

### X-4. W-4: Fix 39's membership condition [Text; IA]

**Text.** C-4.12 Fix 39 (line 642): "A RAM program is in 𝓡(S) only if it implements S at every `w ≥ 1` and, on every run, some `w` satisfies the bound … Antitonicity is required of annotated references only".

**Problem.** Under C-5.3, the bound reads `2 + |ρ|_bits + max_P T_R^{(w)}(ρ, P) ≤ 2^w`. A member whose time is not antitone in `w` (C-4.12 allows it; R7 T8) can satisfy the bound for presentation `P₁` only at `w = a`, and for `P₂` only at `w = b ≠ a`. Then no `w` satisfies it for the maximum, and the program leaves 𝓡(S). This is contrived, but allowed.

C-5.3 lists five changed claims for W-4, and this sixth is missing. Also, "so `w_ρ` is defined, as in C-4.12" and NO-8's antitonicity hold for annotated references. For other members, `w_ρ` exists by the membership condition itself.

**Fix.** Add Fix 39 to W-4's list, with one sentence. Scope the antitonicity sentence in Δ7 and NO-8 to annotated references.

---

## 5. Editorial

- **E-17.** Line 555 says "none of its clauses mentions collisions", and line 548 says "No FS clause, definition or claim of F₅.₃ concerns collisions of `H`". Both are literally false. FS-1.3 (line 459), FS-13's genericity paragraph (line 368), FS-14.1's third bullet, FS-16.5 (line 557) and FS-4.3's CAT rationale (line 498) all mention collisions, as disclaimers.
  - Line 368 also carries an unlabelled claim, "which generally fails once `H` has a collision that the S distinguishes", and advice, "The intended presentation is **collision-explicit**".
  - Fix: say "no definition, assumption or guarantee of F₅.₃ is about collisions; the clauses that mention them are disclaimers". Label line 368's claim [IA], and its advice [Eng, non-normative].
- **E-18.** The W-5(b) gloss "A3 constrains failures under non-honest witnesses only where S fails" should read "only where `o(s, arg) = {fail ℓ}` (A3(b))". Where S has several failures and no success, A3 constrains no label.
- **E-19.** Three problems with Fix 62:
  - **Scope.** Its "exactly" list covers word operations. C-4.12 FS-12.1 (line 1212) also gives R memory access, an allocator, and randomisation ("It may be randomised"). `R_hash`'s realisability (line 1845) needs random draws, both for universal hashing and for the random allocation step. Fix: state that memory access, control, `alloc`/`free` and random-word draws keep C-4.12's charging.
  - **"One way".** "Its effect on grades points one way" holds for positive claims. Negative claims (MC-T22(c), MC-T16) are against `R_hash`, an annotated reference. They are unaffected only through the multiply-shift premise, so say so.
  - **Multiplication.** Hyp-E's schoolbook `·` needs the high half of word products. With multiplication modulo `2^w`, half-word splitting gives it at a constant factor [IA]. State this.
- **E-20.**
  - (a) §0.2 item 0 says "Three rounds in a row … `[cf]` in R13, CX in R14". Add R12 Y-3, as Δ11 does.
  - (b) The E-14(d) row cites "L1 in Δ11". The reworded text is in "What was lost by removing `[cf]`" (line 592).
  - (c) PB2-1: "`Wt` functional is an `Inv_S` of PB2-1's S". The guard needs `Wt` (a template head) to be functional at K-reachable states. Name the route: α and `Inv_S`, T2, or a template constraint.
  - (d) §3.2: "The cost to minimality is now negative" should say "C-5.3 removes FS text; it adds only FA-H-impl".
- **E-21** (pre-existing; outside the narrow scope). FS-1.3 requires `H` to be "any total, computable function `Str → Str`". SHA-256 is defined only for messages shorter than 2^64 bits [Known, UNVERIFIED (high): FIPS 180-4]. So Δ0's deployment instance `H = SHA-256` is not admissible as written, and NO-5's argument "for every `u ≥ 1`" ignores the limit. Fix: fix a total extension (for example, any fixed rule for inputs of 2^61 bytes or more), or record the instance as SHA-256 on inputs under 2^61 bytes, plus a stated extension.

---

## 6. Attacks that did not break the draft

- **E-13(a) is consistent everywhere.** Δ5, Δ13 and NO-10 agree. PB2-4's three-sentence `δ_o` is one sentence of S, so it is one guard. Its `mvals` in guard context equals its `mvals` in argument context.
- **The W-3 repair.** The four words in §3.3 behave as S requires.
- **The escape case.** It is correct, and its precedence condition is necessary (§3.4).
- **Single `T_R`.** It is well-defined, and it agrees with FS-12.5, Fix 57, NO-8, L-109 and RC-26. Atom-only runs keep C-4.12's value, so C-12.3-W and `R_hash` are unaffected.
- **"No guarantee changes".** True: no FS clause used CX or FA-H.
- **Hidden CR reliance in P-A1.** I found none. Ids are values, CAT is strict, and the guard compares encodings.
- **Fix 62 against Hyp-E and `R_hash`.** I found no use of division.
- **NO and limitation hygiene.** NO-3, NO-4, NO-11 and NO-12 are withdrawn and are listed as such in L-108. L-106 makes no collision claim.
- **The guidance is non-normative.** Δ11 says so, and no clause cites it. Its item 4 (∃ε ∀H) rarely applies to an S that applies `H`, because its executions contain `H`-values. That is harmless, because the guidance is not FS text.

---

## 7. Gate verdict

**No core finding.** C-5.3's FS text (L₅, Β₅, E₅, FS-7, M-in, `WF_T`, FS-13 domains and the FS-14 relation) survived this round as far as checked on paper. The removal of CX and FA-H is honest and complete as to normative content.

**Before a freeze, make these textual edits:**
- X-1: correct the W-5(b) reason (NO-certificate / NP ≠ coNP);
- X-2: the C6 caveat;
- X-3: quote the P-A1 and P-A5 obligations, and record I3's internal discharge;
- X-4: add Fix 39 to W-4's list;
- E-17 to E-20 (E-21 optional; it is pre-existing).

All are local, and none touches the machine model or a RECHECK item.

**Another adversarial paper round is not needed.** C-5.3, amended as above, can be the paper basis for a freeze **once the Lean RECHECK items (37), NO-1, NO-2 and NO-5 to NO-10, and the faithfulness table that L-108 requires are discharged**. A verification-only check of the edits above, comparing the text and not re-reviewing it, is enough. It can be done by whoever prepares the freeze.

Two caveats:
- L-96's growing risk (§3.4) means that FS-12.12's new clauses (Fix 57 to Fix 61) remain checked by review only until a model encodes FS-12.12.
- U-8 and U-3 (whether collision-explicit and failure-label presentations are faithful) are PROTOCOL questions that a freeze does not settle.
