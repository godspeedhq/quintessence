# R13: adversarial review of candidate C-5.1 (draft 2)

Reviewer: R13 (adversarial; aim: break C-5.1; no stake in it).

Scope:
- Read in full: `foundations/candidates/C-5.1.md`; `research/counterexamples/R12-adversarial-review-C50.md`.
- Read in frozen C-4.12 v1 (`foundations/frozen/C-4.12-v1/C-4.12.md`): FS-4.3 (including R-DOM and the query and `⊥` rules), FS-7, FS-12.0 to FS-12.12, FS-13, FS-14, FS-15, §4 (preamble, §4.1, §4.2), §4.3.1, §4.3.2 and §4.3.3.
- Lean read: `formal/lean/Quintessence/C51/DomainEquivariant.lean` (the draft's toy). I checked that it states what the draft says it states. It is a toy, and its hypothesis `heq` (template equivariance) carries the real content, as the draft says.
- Lean run: one new file, `formal/lean/Quintessence/R13/CfVacuity.lean`, checked alone with `scripts/leancheck.ps1` (errors=0). The script does report errors: the file's first version had 2 errors (a `decide` on a goal with free variables), which it reported before I fixed them.
- Not re-read: C-5.0, the regression result files and the challenge texts. Where I rely on C-5.0, I rely on R12's account of it.
- Not read, listed or hashed: `quintessence-sealed`. Nothing committed. No existing file modified.

Tags: **[MC-toy]** is a machine-checked theorem about a toy that isolates the logical shape of a defect, and is **not** a theorem about any C-5.1 or C-4.12 machine. **[CEx-hand]** is a hand-checked instance. **[Text]** is an argument from the candidate's text. **[IA]** is my informal argument.

Classes are used as in R10 to R12:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus (RECHECK, NO), an assumption, or a claim about outcomes. Overstatements are counted here and marked.
- **Editorial:** wording, notation or an example that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Before the Lean model of the machine? |
|---|---|---|---|
| **Z-1** | **`[cf]` is vacuous.** (a) For every admissible `H`, a template that hashes a fixed colliding pair in every guard and observer query has no collision-free honest event, so `A[cf]` holds at the strongest grade for **every** S, including `RegF f` with an uncomputable orbit. (b) Without knowing any collision, a template that hashes every stored string limits every cf run to at most 2^256 distinct hashed strings, for every `H`. Any overhead polynomial in their number is then a constant, so graded `A[cf]` cannot detect it. Toy shapes are machine-checked | **Core** | No for the machine. **Yes** before Δ11 is encoded or any "under `[cf]`" claim is made |
| N-7 | N-2 is only partly closed. (a) Fix 57 covers `time_R`, `wlive_R`, `space_R` and `T_R`, but not `n^R` (FS-12.4), R's demonic choices, "R implements S" or the annotated-reference definition (FS-12.1). (b) Fix 58's claim that "the host's charges do not depend on" the fresh-numbering bijection is false: `w_H = c_w·w_ρ̂`, and `T_R(ρ̂)` can depend on the bijection. (c) Fix 59's "lexicographically least path" compares by `<`, which is not total on `Bool`, `Prin` or mixed sorts | Non-core (cost layer) | No (FS-12 driver; L-96 territory) |
| N-8 | **Domain and shape guards cost more than claimed.** `WF_T` as written uses `∀`, which E₅ costs by enumerating every variable over `D`: `WF_Seq(Str)` on an m-element argument costs at least m³ steps. A-ARG-5 claims O(\|ARG_i\|). A DAG domain guard costs Θ(\|D\|·\|E\|). Domain guards are **mandatory** (A2, Δ13), and the additive allowance is linear | Non-core (cost; **overstatement**) | No |
| N-9 | The worked example's "`c ∈ Hin(ρ)`" fails when the committed string was hashed by the installation script or lies in Γ. `Hin(ρ)` covers only runs from σ₀. A K that re-hashes stored content in every guard avoids the problem, so the relation is not false, but the example's argument is incomplete | Non-core | No |
| N-10 | NO list incomplete. Missing: the `WF_T` decoding claim (Δ5); Fix 57's well-definedness, including `n^R`; a total order for Fix 59; the equivalence of a standalone `δ_o` guard with argument context; non-vacuity of `A[cf]` (Z-1); M10-3's reading of `δ_o` (RC-25). NO-3's choice-independence needs `Gen ⊆ Alloc`, as FS-7's own note says | Non-core | Partly (the machine-level items) |
| N-11 | Minimality: D2 is forced by no regression case. Every domain the draft cites is D1, and D2 admits only domains that the draft itself says may make S unaccommodatable | Non-core (minimality) | No |
| O-3 | The response table's "17 FIXED" and §0.2 item 4. N-2 is partial (N-7). Y-3 is closed as R12 stated it, but the repaired mechanism is vacuous (Z-1). FS-14.2 cites Rogaway's human-ignorance framework for a relation that states no reduction (Z-1(c)) | Non-core (**overstatement**) | Reword with Z-1 |
| E-7 | Δ5 "Use" and Δ13: `δ_o` must be a guard **of its own**. R-DOM makes `D` depend on `refs`, so conjoining `δ_o` with a head atom changes its quantifier range | Editorial | Yes (one sentence) |
| E-8 | Fix 56's "every atom with a `⊥` component is false", read literally, makes C-4.12's atom `invoked = ⊥` always false | Editorial | Yes (one sentence) |
| E-9 | The LET-CAT cost row ("As (LET-Σ)") does not add `k`'s unbound variables to `U` | Editorial | Yes |
| E-10 | D2's obligation is "recorded as FS-14 T2's obligations are", but T2 obligations belong to the template and D2's belongs to S | Editorial | No |

**Counts:** core **1** (Z-1); non-core **6** (N-7 to N-11, O-3; overstatements in N-8 and O-3); editorial **4** (E-7 to E-10).

**FIXED verification tally (17 R12 ids):** **15 verified**, **1 partially closed** (N-2 → N-7), **1 closed as stated but not effective** (Y-3: the repaired `[cf]` is vacuous, Z-1; the vacuity was already present in C-5.0, and R12 missed it). None is newly broken by its own fix, and none is "not closed".

---

## 2. Verification of the response table (§1.0)

R12's counterexamples were re-run against the C-5.1 text.

| R12 id | Verdict | Notes |
|---|---|---|
| Y-1 | **Verified** | Δ1 and Δ8 scope the `⊥` rule to `+ − · len ++ ser H`, and `=` and `<` keep C-4.12's meaning. Re-run: `principal = $1` is true when the principal is the argument [CEx-hand]. CAT and Σ cannot read Idents either: CAT is `⊥` on Ident keys or pieces, and Σ counts Ident summands as 0 |
| Y-2 | **Verified** | Δ6 requires closure under every permutation, and Δ13 restricts A2–A4 and G1b to domains. Re-run: R12's ≺-sorted domain is not closed (`C51.sortedB_not_closed`) and has no D1 form. **D1 soundness [IA]:** a D1 sentence has no head reference, no Ident constant and no `principal` or `invoked`. `<` is false on Ident. No Β₅ operation, CAT key or CAT piece accepts an Ident. Positions in `Seq` are client data, and are permuted together with the argument. So `in(π·arg) ⊨ δ ⇔ in(arg) ⊨ δ` follows from L₅ genericity (RC-2). I found no channel by which `<` on `Int` or `Str` combined with `ser`, `H` or CAT reaches an Ident order: every Ident→`Str`/`Int` route is `⊥`, and an Ident-dependent count is permutation-invariant. D1 is a syntactic test. Its one gap is E-7 (context) |
| Y-3 | **Closed as stated; not effective** | (a) `Happ` is declarative and finite, and depends only on `(φ, S, π̄)` [IA; agreed]. (b) The A3(b) exemption is now per invocation, and the worked example meets A3(b) when the content was hashed inside ρ. But see Z-1 (the template chooses `Hin`) and N-9 (strings hashed before σ₀) |
| N-1 | **Verified [IA]** | Re-run of R12's instance: `|v| = 2^20` bytes. At `u = 64`, `hc = 1 + 16 385 = 16 386`. At `u = 1024`, `hc` is the same. The work is about 16 385 blocks × 64 rounds at both, so the ratio is a constant independent of `u`. The padding bound `⌈(8|v|+65)/512⌉ ≤ ⌈(|v|+9)/64⌉` holds. The input bound `cells_u ≤ 16·hc_u` holds at `u = 1` (`1 + 8|v| ≤ 16 + 8|v| + 72`) and for larger `u`. The argument assumes that shifts and masks are unit-cost word operations, which FS-12.1's "unit-cost word operations" leaves implicit. Fix 55's merge-sort charge is right once `G` is de-duplicated into `P` by hashing, as C-4.12's query row already assumes |
| N-2 | **Partially closed** | The order of set inputs is now a function of the run. Residues are in N-7 |
| N-2 (U-4) | PARTIAL, as the draft says | Fix 59 adds N-7(c) |
| N-3 | **Verified** | Re-run: `ser(child)` with an entity `child` makes the whole CAT `⊥` [CEx-hand]. A let variable is bound for E₅ (Fix 56). Residue: E-8 |
| N-4 | **Verified** | I checked every one of the 30 rows of C-4.12 §4.3.1 against §3.4: all are mapped, and RC-27 to RC-37 cover every item R12 named. The "28 mech." count is right. Small residue in N-10 (M10-3 for `δ_o`). Items carried in §4.3.2 (MC-T22(a-nc), (b), (c-nc), MC-T13, MC-T15′) have no evidence to re-check. But Fix 57, Fix 58 and Fix 59 edit FS-12.12 clauses whose Part-A rows are ABSENT under L-96 (C-12.12-RET, -TR), so L-96's risk grows. §3.4 should say so |
| N-5 | **Verified as worded** | (a) and (b) are done. (c): restricting `Hin` to `H`'s inputs is harmless in itself. But R12's rejected suggestion, an **S-side** set, is the repair Z-1 needs (§3) |
| N-6 | **Verified** | (a) Re-run: a host doing Θ(n·\|ā\|) work on an O(1) reference fails grade `n` under `c·n + c·|ā|`. (b) `ser` is on `Str` only |
| O-1 | **Verified** | The C4 row is relabelled, and C4 is not counted toward R-ALG's forcing |
| O-2 | **Verified** | §0.2 item 5 covers positive claims only. Its [IA] holds: `obs_H` gains `‖in(ā)‖` on the left and the allowance on the right. The §4 net is 3 + 4 + 2 |
| E-1 to E-6 | **Verified** | E-3's PB2-1, PB2-4 and P-A1 examples parse as L₅ |

---

## 3. Core defect

### Z-1. `[cf]` is vacuous [Text; CEx-hand; MC-toy]

**Text.**
- FS-14.1 defines `Hin(e)` as the strings that `H` is applied to by the formulas **the template's** programs and queries evaluate at `e`.
- A3(a) and A4 are required only if the **honest** extension `ρ·κ_W` (or `ρ·(q, arg)`) is cf. A3(b) is required only for invocations κ with `ρ·κ` cf. A2 is required only for admitted κ with `ρ·κ` cf. A6 is required only on cf host runs.
- The relation is `∃K` for a fixed `H`. For every admissible `H`, collisions exist (`ℓ_H = 32`, and `Str` is unbounded), as the draft itself notes.

**(a) Non-constructive trivialisation, for every S.** Fix `H` and a colliding pair `c1 ≠ c2`. Let `K_triv` be the following template:
- every program's first guard is `H("c1") = H("c2")`, which is true and so passes;
- every program has empty delta queries;
- every observer query is `{ū : φ ∧ H("c1") = H("c2")}`;
- the script writes a presentation of `init` into `V_K`, and α decodes it.

Then:
- Every honest invocation passes steps 1–4. Its witness is empty and its arguments are `in(arg)`, which are sort-correct and allocated. So it executes step 5. Every observer call evaluates its query. So `{c1, c2} ⊆ Hin(e)`, and every such event is **not cf**.
- Invocations that fail at steps 2–4 have `Hin = ∅`. Their labels (`malformed`, `tooLarge`, `forged`) can be put in `Λ_w`, which meets A3(b).
- So no cf run contains a K event. The cf-reachable states all have `F|V_K = σ₀|V_K`, and α is constant on them.
- Clause by clause:
  - A0 and A5 hold.
  - A1 holds, with α structural.
  - A2 holds: others' commits stutter, and K's commits are never cf.
  - A3(a), the second half of A3(b), and A4 are exempt.
  - T1 holds, because the state never changes on a cf run.
  - T2 holds, by installing each `η(I)` as a state constraint. `init` satisfies Inv_S.
  - A6 is vacuous, because there is no cf host run containing an honest event.

So **`A^{frozen, strictly-transparent, strict}_{1, wc, nc}[cf](F₅.₁(H), M, σ_g, S)` holds for every S and every admissible `H`** [CEx-hand]. That includes `RegF f` with an uncomputable orbit, so G1a fails for `A[cf]`. It also includes `S_cl^≺`.

The toy shape is `Quintessence.R13.trivial_template_accommodates` [MC-toy]. The same `K_triv`, with the guard negated so that every invocation fails with a label in `Λ_w`, also trivialises C-5.0's `[cf]` [IA]. So the defect predates C-5.1, and R12 missed it.

**(b) Constructive degeneration of grades, with no knowledge of a collision.** Take `S_KV`. Let `K_slow` be `K_map` with two guards added to every program:
- `¬∃k v. KV(k, v) ∧ ¬(H(k) = H(k))`, which is true. By `Happ`'s declarative reading, it puts every `Str` of `D` into `Hin`. That includes every stored key.
- `[y := Σ_{x,x′}[1 : Key(x) ∧ Key(x′)]] ⊤`, which costs Θ(|Key|²) E₅ steps, independent of value lengths.

Then:
- A cf host run hashes at most 2^256 distinct strings, for **every** `H` (pigeonhole). So every cf state has |Key| ≤ 2^256, and the extra work is at most about 2^512.
- An existential `c` absorbs that. So `K_slow` meets grade 1 under `A[cf]`.
- Under unqualified A it does not: against `R_hash` its work exceeds `c·(time_R + 1)` once |Key|² > c·O(cells).

The toy shape (range `Bool`, bound 2) is `Quintessence.R13.cf_len_le_two` and `overhead_bounded_on_cf` [MC-toy]. In the same way, a K that hashes a fresh string at each step (`s := s ++ "a"`) makes every run with more than 2^256 + 1 steps non-cf, for every `H`. That reduces correctness to a finite prefix, which a finite (non-constructible) table can meet, so G1a fails again [IA].

**(c) Consequences.**
- §4's "accommodated under `[cf]`" (P-A1, P-A5) and any graded `[cf]` claim carry no information as the relation stands.
- FS-14.2's FA-H reading ("runs produced by clients and implementations that are not given one") does not repair this, because `∃K` is a mathematical quantifier. Rogaway's human-ignorance framework, as I recall it [UNVERIFIED], states explicit reductions in the theorem. FS-14.1 states none.
- NO-4 (`A ⇒ A[cf]`) stays true, but trivially.

**Fix (any draft 3 needs all three):**
1. **Make the cf set independent of K.** Define it on the S side: the strings that S's idealised property ranges over, read from the induced S-run (R12 N-5(c)'s rejected suggestion). Then K_triv's constants and K_slow's extra hashes cannot exempt anything.
2. **Do not restrict A6 to cf runs.** K's cost does not depend on whether `H` collides. Require A6 on every host run, as in FS-14. That removes (b) for grades. With a fixed `ℓ_H`, an S-side set still bounds cf S-runs to 2^256 idealised strings, so asymptotic grades under a cf restriction stay meaningless.
3. **State the relation as `∃K ∀H`, or require an exhibited K that is generic in `H`, for any `[cf]` claim.** Add a non-vacuity obligation: a template with empty programs does not satisfy `A[cf]` for some S with an operation that changes state.

---

## 4. Non-core findings

### N-7. Presentations and fresh numbering: what Fix 57–59 leave open [Text; CEx-hand]

- **(a)** FS-12.4's `n^R_t̂ := max size(abs_R(m_t′))` and FS-12.1's "R implements S" and "annotated reference" are still defined per S-run, not per presentation. R's demonic resolution, and so `abs_R`'s sizes, may differ between presentations. Then `n = min(n^H, n^R)` is not a function of the run. Fix: take `n^R` as a maximum (or minimum) over presentations, and say that R implements S on every presentation.
- **(b)** Fix 58 says the host's charges "do not depend on" the bijection [IA: renaming invariance]. But host charges are in `u = w_H = c_w·w_ρ̂` cells, and `w_ρ̂` depends on `T_R(ρ̂)`. An instance [CEx-hand]:
  - step 1 passes `{fresh, fresh}` in one `Set(E)`, and step 2 passes one of them back in a `Seq(E)`;
  - an R that keeps handles in address order and scans for the step-2 entity takes 1 or 2 steps, depending on the bijection;
  - at a threshold of FS-12.3's inequality, this moves `w_ρ̂` by one, and with it every host charge.

  "Every FS-12.9 claim must hold for every bijection" stays well-defined, so this is a false justification, not an undefined term. Fix: drop the [IA], or define `w` as a maximum over bijections.
- **(c)** Fix 59 orders `v̄`-steps "componentwise by FS-1.3's `<`", which is false on `Bool`, `Prin` and mixed sorts. Instance: the `Set(Bool, E)` value `{(true, e), (false, e)}` puts `e` at the paths `[(true)]` and `[(false)]`, which have equal length and are incomparable. Fix: a fixed cost-side order on `Bool` and `Prin`, invisible to the core.

### N-8. Shape and domain guards are not linear in E₅ [Text: FS-12.7 (F), (N), (TC)]

- `∀x̄.φ` is costed as `¬∃x̄.¬φ`. The inner `¬` enumerates `Enum(U_φ(b))`, that is every variable of x̄ over `D`.
- `WF_Seq(Str)`'s third conjunct `∀p x x′. ARG(p,x) ∧ ARG(p,x′) → x = x′` therefore costs at least `|D_Int|·|D_Str|²`. On a sequence of m distinct strings that is ≥ m³ [CEx-hand].
- `WF_Map` is the same. A-ARG-5's "one guard of O(|ARG_i|) E₅ steps" is false as written. The equivalent `¬∃p x x′. ARG(p,x) ∧ ARG(p,x′) ∧ ¬(x = x′)` is linear for honest input (row (C) with index lookups).
- The DAG domain `¬∃x. [TC_{a,b} ARG_i(a,b)](x, x)`: `x` occurs on both sides, so it is not free. The row enumerates `x` over `D` and explores from each, for Θ(|D|·|E|).
- Domain guards are **mandatory**: Δ13's A2 forbids admitting an off-domain argument in `in`'s image. They are charged at honest events, against an allowance `c·‖ā‖` that is only linear. A reference R that receives the argument uncharged may run in O(1).
- So a general "labels form a DAG" domain costs grade Ω(|V|) on such operations. The §4 grade expectations should say which domains are linear under E₅. BI-2's "acyclic from the root" is single-source, so it is linear. PB2-4's label-closure domain is linear when written with `¬∃`.

### N-9. Strings hashed before σ₀ [Text; CEx-hand]

`Hin(ρ)` ranges over runs in `Runs_τ(σ₀, A)`. Strings hashed by the installation script, or present in Γ, are not in it.
- Take the worked example with `init` containing a commitment `Dig(H(c₀), c₀)` written by the script, and the empty run ρ.
- The invocation `open(H(c₀), c′)` with `c′ ≠ c₀` and `H(c′) = H(c₀)` has `Hin = {c′}`, so it is cf. A3(b) therefore requires it to fail.
- The guard `H($2) = $1 ∧ Dig($1, ·)` admits it. Such a `c′` exists for every `H`, so this K fails `A[cf]` for every `H`.

A K that also hashes the stored `y` (`… ∧ H(y) = x`) repairs it. The relation is therefore satisfiable, but the worked example's "`c ∈ Hin(ρ)`" needs this condition. Fix: include the script's events in `Hin`, or state the condition. With Z-1's S-side set this becomes moot if S's idealised set includes `init`'s strings.

### N-10. NO-1 to NO-6 are incomplete [Text]

Missing obligations:
- `WF_T(ARG_i) ⇔ ARG_i ∈ in(T)`. It is true [IA; the counting argument checks]. But it is an unlabelled [IA] that A-ARG-5 and every template rely on.
- Fix 57's well-definedness, including N-7(a).
- A total order for Fix 59 (N-7(c)).
- A standalone `δ_o` guard evaluates as in argument context. This is true by R-DOM when `refs(δ_o) = ∅` (E-7).
- Non-vacuity of `A[cf]` (Z-1).
- M10-3's `safe` reading extended to the domain sentences that A2–A4 now quantify over. RC-25 names only `*_inv_safe`.

NO-3's "`Hin(e)` does not depend on the admissible choice" needs `Gen ⊆ Alloc`. FS-7's choice-independence note makes no claim in other states. The host run fixes the choice in any case, so NO-3's second clause is not needed.

### N-11. Minimality: D2 [Text]

Δ6's justification cites only domains that are D1 ("positions consistent", "labels form a DAG", "no repeated entity"). D2 adds nothing a regression case needs. Δ13's consequence paragraph says that a D2 domain no guard decides makes S unaccommodatable. A D2 domain that some guard does decide was not shown to lie outside D1 [IA]. Recommend dropping D2, or labelling it [Eng] with no forcing case. A-ARG-8's "every permutation" choice and Fix 57's maximum (against R12's alternative of a fixed order) are defensible, and I record them as not findings.

### O-3. Overstatements [Text]

- §1.0's "17 FIXED, nothing REJECTED": N-2 is partial (N-7), and Y-3's repaired mechanism is vacuous (Z-1).
- §0.2 item 4, "`[cf]` restricts runs to those on which `H` is injective on the strings the core actually hashes": true, but the template chooses those strings.
- FS-14.2's appeal to Rogaway: see Z-1(c).
- Fix 58's [IA]: see N-7(b).
- A-ARG-5's O(|ARG_i|): see N-8.

---

## 5. Editorial

- **E-7.** Δ5 "Use" and Δ13 say a template "puts … `δ_o` in a guard", and that honest arguments "satisfy `δ_o` by construction". By R-DOM, `D(φ) = vals(S, refs(φ)) ∪ consts ∪ mvals`. A guard `Key(k) ∧ δ_o` therefore quantifies over the state's values.
  - Instance: `f(s : Set(Str), a : Str)` with `δ := ∀x:Str. ARG_1(x) ∧ $2 = $2`, which in argument context says `a ∈ s`. Conjoined with a head atom, it becomes false whenever the state holds a string outside `s`. So the template rejects in-domain arguments, and A3(a) fails.
  - As a separate guard (`refs = ∅`) it is exact. Say "as a guard of its own".
- **E-8.** Fix 56's sentence should read "every atom with a `⊥`-valued term component is false, except C-4.12's `invoked = ⊥`".
- **E-9.** In the LET-CAT row, `U` should include the unbound variables of `k`.
- **E-10.** D2's obligation is S's, not K's. Say who records and discharges it.

---

## 6. Attacks that did not break the draft

- **D1 order leaks** via `<` on `Int`/`Str` with `ser`, `H`, CAT or `Seq` positions: none found (§2, Y-2 row).
- **`Happ` well-definedness:** IFP stages, TC binders, query output lists and let variables are each covered. It is finite.
- **Strict CAT:** it is set-extensional, Ident-blind (Ident keys or pieces give `⊥`), and its duplicate-key rule is decidable after de-duplication.
- **Additive allowance:** it is the minimal change for A-ARG-6, and R12's N-6(a) instance now fails as it should. Positive C-4.12 grades survive.
- **Presentation maximum:** it does not touch Hyp-E or core determinism, which are host-side and set-extensional. `T_R` stays antitone (a maximum of antitone functions).
- **SHA-256 per-block charge:** it is consistent with Hyp-E for every `u ≥ 1` [IA].
- **RECHECK completeness:** every §4.3.1 row is mapped (N-4 row).

---

## 7. Gate verdict

**The Lean model of C-5.1's machine may start now.** The machine is L₅ syntax and semantics with `Rel` arguments and lets, Β₅ with `H` as a parameter, E₅, FS-7 `invoke`, M-in and `WF_T`. I found no core defect in Δ0–Δ10, Δ12 or the machine parts of Δ13.

Fix these first, because they are one-sentence edits that the encoding would otherwise freeze in:
- E-7: a standalone `δ_o` guard;
- E-8: `invoked = ⊥`;
- E-9: `k`'s variables in the LET-CAT row;
- N-7(c): a total order for Fix 59.

Also write `WF_T` in `¬∃` form (N-8).

**Do not encode Δ11 (FS-14.1 and FS-14.2), and do not state any "accommodated under `[cf]`" claim, until Z-1 is fixed.** Use an S-side cf set, A6 on every host run, and an H-uniform or exhibited K, together with a non-vacuity obligation.

**A further paper round is needed:** a short draft 3, covering Z-1, N-7, N-8 and N-10, with a narrow review (R14) of Δ11 and the FS-12 residues only. It can run in parallel with the machine model, because Δ11 is not part of the machine. RC-33 (the FS-14 lemma families) should wait for draft 3.
