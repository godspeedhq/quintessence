# R12: adversarial review of candidate C-5.0 (draft 1)

Reviewer: R12 (adversarial; aim: break C-5.0; no stake in it).

Scope:
- Read in full: `foundations/candidates/C-5.0.md` (draft 1, 2026-12-14).
- Read in frozen C-4.12 v1 (`foundations/frozen/C-4.12-v1/C-4.12.md`), the clauses C-5.0 changes or relies on: FS-0 to FS-4.6, FS-7, FS-11, FS-12.1 to FS-12.12, FS-13, FS-14, FS-15 (G1a to G1c), §3.5 (`S_cl^≺`), §4.1, §4.2, §4.3.1, §4.3.2, and §5 (L-2, L-11, L-12, L-47, L-70, L-94, L-97, L-100).
- Also read: `research/findings/F-027-stage-e-failure-analysis.md`; R10 and R11 for the review standard; `validation/disclosed/withheld/challenges-v2-persistence.md` §0.3 and the A1 and A5 definitions (disclosed regression material, which the draft also cites).
- Lean read (not run): `C43/Logic.lean` (`Term`, `Formula`, `evalD`, `Val.toInt`, `unboundV`). Spot-checked that the draft's cited names exist: `evalT_str` (`Validation/PA5/Log.lean`), `evalQC_mag` and `no_product_output` (`Validation/BI3/Magnitude.lean`), `reput_new_id` (`Validation/PA1/Refs.lean`), `inpQ_equiv_of_structural`, `C412.CostE.kmap_grade_coop_allE` and `slowfail_grade_falseE`. All exist; none is a fabricated citation.
- Lean run: one new file, `formal/lean/Quintessence/R12/DomainPredThG.lean`, checked with `scripts/leancheck.ps1` alone (errors=0). I confirmed that the script reports errors, using a deliberately false one-line file that I then deleted.
- Not read, listed or hashed: `quintessence-sealed`. Nothing committed. No existing file modified.

Tags:
- **[MC-toy]**: a machine-checked theorem about a toy model that isolates the logical shape of a defect. It is **not** a theorem about any C-5.0 or C-4.12 machine.
- **[CEx-hand]**: a hand-checked instance.
- **[Text]**: an argument from the candidate's own text.
- **[IA]**: my informal argument.
- **[Lean reading]**: a Lean definition read and compared with the text.

Classes, used as in R10 and R11:
- **Core defect**: a defect in FS text, so that a definition is contradictory or ill-defined, or a stated guarantee is false as written.
- **Non-core defect**: a defect in the cost-layer clauses, the evidence apparatus (RECHECK), an assumption, or a claim about outcomes.
- **Editorial**: wording, notation or an example that misleads but changes no requirement.

Overstatements are counted inside non-core, and marked.

---

## 1. Scoreboard

| Id | Finding | Class | Required before draft 2? |
|---|---|---|---|
| **Y-1** | Δ1 and Δ8 make **every** Β₅ operation `⊥` on `Ident` and `Prin`, and Δ8 lists `=` and `<` as Β₅ operations. Read literally, Ident and Prin equality are gone | **Core** | Yes (one-line fix) |
| **Y-2** | Δ6's **domain predicate** need not be closed under Ident permutations. Th-G (G1b, MC-T10b) is then false as stated. Toy counterexample machine-checked | **Core** | Yes |
| **Y-3** | Δ11's `[cf]` qualifier is **not a function of the run**: `Hin` depends on which H-applications "the evaluator" performs. Its A3 exemption is also keyed to `W_K`'s witness only, while A3(b) quantifies over every witness | **Core** | Yes |
| **N-1** | FS-1.3's condition on `H` (time `O(cells_u(v) + 1)` on a u-bit RAM) is **not met by SHA-256**, the deployment instance, once `u` is large. Hyp-E's `H` row is then off by a factor of Θ(u). The E₅ charge for `H` is u-scaled the wrong way | Non-core (cost layer) | Yes |
| **N-2** | `Set` and `Map` arguments make the reference's input **order** unspecified. FS-12.1 says "a finite set (any order)", and the new bullet feeds that to R as input, so `time_R(ρ̂, t̂)` is not a function of the run. FS-12.12's "`fresh(k)` numbered by first occurrence" is undefined inside a set | Non-core (cost layer) | Yes |
| **N-3** | The aggregate let can bind `y` to `⊥` (LET-CAT), which neither FS-4.3 nor FS-12.7 defines. LET-CAT also drops `⊥` pieces silently, which defeats the injectivity `ser` was added for | Non-core | Yes (definition) |
| **N-4** | **The RECHECK list is incomplete.** It omits MC-T21(a)–(c), MC-T25, MC-T8′(f) and (g)(i), MC-T28(c), MC-T9′, MC-T14′(c), the "for every L" lemma families (including C-4.1-CTX-O, whose context table Δ2 rewrites), four invocation vectors, and the E-Alloc lemmas other than `accHRE_iff_accRCW` | Non-core | Yes |
| **N-5** | FA-H as worded falls to the draft's own objection to "CR in the core" (A-ALG-6(a)): for a fixed unkeyed `H`, a feasible client that hard-codes a collision exists. The trust placed in the evaluator's `H` implementation is not listed. `Hin` is over-inclusive | Non-core | Recommended |
| **N-6** | Minimality: (a) the input allowance is **multiplied by g(n)**, although an additive allowance removes the artefact A-ARG-6 cites; (b) `ser` on `Int` and `Bool` is forced by no regression case | Non-core | Recommended |
| **O-1** | C4's expectation says "`·` gives GF(p) arithmetic for rank via IFP". Β₅ has no remainder, and computed values never enter `D`, so IFP cannot iterate over computed matrix entries. Whatever makes rank definable (Immerman–Vardi on the ordered `Int` labels) does not need `·` | Non-core (**overstatement**) | Yes (relabel) |
| **O-2** | §0.2 item 5, "every C-4.12 grade claim stays true", covers negative claims that RC-22 itself says must be re-shown. §4's "R-ARG converts 6 to 8 of the 9" counts conditional cases, and P-A1, which also needs R-ALG | Non-core (**overstatement**) | Yes (reword) |
| E-1 | `F₅.₀(H) := F[L₅, Β₅(H), E₅]` misuses FS-4.6's notation: FS-4.6 fixes everything except `(L, Β, E)`, and C-5.0 also changes FS-7, FS-12, FS-13 and FS-14 | Editorial | — |
| E-2 | LET-CAT's `⊥` sentence is garbled ("not `Int`, or not `Str`, uniformly across `P`"). [Fix] 52 states the intent | Editorial | — |
| E-3 | §4 examples are not L₅ syntax: PB2-1's `Σ_{p ≤ k}[δ(a_p) : ARG(p, a_p)]` (δ is not a term; the subscript is not a binder list); PB2-4's `ARG_2(l, ·)` | Editorial | — |
| E-4 | RC-21 and U-6 misplace the G1b′ risk. `S_cl^≺` has no arguments, so R-ARG cannot touch MC-T10c's route; the residual risk is RC-20 and the model rebuild | Editorial (understated confidence) | — |
| E-5 | FS-12.2 never says that a collection position of `ā_t` holds a collection. FS-12.3's `c(X)`, FS-12.6's `‖in(ā)‖_{w_H}` and FS-12.9's `cells_{w_H}(ā_t)` measure three slightly different objects | Editorial | — |
| E-6 | §4 P-A5: A5 lists `verify_*` among its **operations**, so the "if they must be observers" branch, and L-105's use of it as motivation, are moot for this case | Editorial | — |

**Counts:** core **3** (Y-1, Y-2, Y-3); non-core **8** (N-1 to N-6, plus overstatements O-1 and O-2); editorial **6** (E-1 to E-6).

---

## 2. Core defects

### Y-1. Β₅ is `⊥` on Ident and Prin, `=` included [Text; CEx-hand]

**Text.**
- Δ1 adds to FS-1.1: "Every Β₅ operation (FS-1.3) yields `⊥` when any argument is an `Ident` or a `Prin`."
- Δ8's new FS-1.3 begins: "Every operation yields `⊥` … In particular it yields `⊥` on every `Ident` and every `Prin`." It then lists "`v = v′`, `v < v′`, `v + v′`, `v − v′` and `len(v)`: unchanged from C-4.12 FS-1.3" as members of Β₅.
- C-4.12's FS-1.3 defines `=` as an operation ("`v = v′` holds iff …"). FS-4.3 separately says "`t = t′` holds iff both sides denote the same value".

The new text therefore gives `=` on Idents two meanings, and under the literal one `x = y` on Idents is `⊥`, so the atom is false.

**Instance [CEx-hand].** Take any guard that compares principals, such as `principal = $1` with `$1 : Prin`. Under Δ8 read literally it is false for every invocation, so every access-controlled template fails A3(a). Any query that joins entities with `x = y`, rather than by sharing a variable, returns `∅`. The §4 row "the 14 others accommodated … Unchanged" depends on the non-literal reading.

**Fix.** Restrict the `⊥` rule to the value-building operations `+`, `−`, `·`, `len`, `++`, `ser` and `H`. State that `=` keeps C-4.12's meaning on every sort and `<` stays false on Ident and Prin. Then restate Δ1's bullet as "No Β₅ operation other than `=` reads an Ident or a Prin, and `=` reads equality only".

### Y-2. Non-generic domain predicates falsify Th-G [Text; MC-toy]

**Text.**
- C-4.12 FS-13 deliberately lets entity positions of `Arg_o` "range over **all of Ident**". That is what makes Th-G's conclusion `q(π·s, π·arg) = π·q(s, arg)` well-typed: `π·arg ∈ Arg_q` whenever `arg ∈ Arg_q`.
- Δ6 adds: "`Arg_o` may be restricted by a **domain predicate** that S states … An S-run uses only arguments in the domain." FS-13 still lets S "use any mathematical function, including a fixed order on Ident".
- A4 is then required only on the domain.

**Counterexample.**
- Let ≺ be a fixed order on Ident. Take an observer `pick(l : Seq(E))` with domain predicate "`l` is strictly ≺-increasing". Its value is `l` on the domain, and anything at all (say, `reverse(l)`) off it.
- The template `Q = {(p, x) : ARG_1(p, x)}` with decoder `seq(pos)` is generic, and it meets A4 on the domain.
- Take `π` to be the transposition of two elements of an in-domain `l`. Then `π·l` is off the domain, and `q(π·s, π·l) = reverse(π·l) ≠ π·l = π·q(s, l)`.
- So the observer half of G1b (MC-T10b, [MC] on L0E for C-4.12) is **false as stated** for C-5.0. Under the other reading, where `q` is undefined off the domain, the statement is ill-typed.

**Machine check [MC-toy].** `Quintessence.R12.a4_on_domain`, `tmpl_equivariant` and `thG_conclusion_fails` in `formal/lean/Quintessence/R12/DomainPredThG.lean` (errors=0). This is a toy model of the shape of the defect, not the C-5.0 machine.

**Consequence.**
- RC-20 cannot be re-proved as listed.
- Any FS-15 claim derived from Th-G inherits the gap.
- The draft's own examples ("positions consistent", "labels form a DAG") are permutation-closed, so the fix costs nothing for them.

**Fix.** In Δ6, require every domain predicate to be closed under every permutation of Ident that fixes `Gen` (equivalently, `π·arg` is in the domain whenever `arg` is). Add a sentence that A2 against non-honest clients is the template's obligation, so a predicate that no L₅ guard can test makes S unaccommodatable by construction. Add the closure lemma to RC-20.

### Y-3. `[cf]` is not well-defined, and its A3 exemption has the wrong quantifier [Text; IA]

**(a) `Hin` depends on an evaluation strategy.**
- `Hin(ρ_H)` includes "the set of `Str` values to which **the core's evaluator** applies `H` in evaluating every formula".
- FS-4.3 is declarative: `∃x:Str. P(x) ∧ H(x) = c` has a meaning, not a trace.
- There are two readings. A semantic reading puts every `H(x)` with `x ∈ D_Str` into `Hin`. A short-circuit reading includes only the `x` with `P(x)`, as FS-12.7 row (C) evaluates the right conjunct only on `gen`, and step 5 stops at the first false guard.
- The two readings give different `Hin`, so they give different classes of collision-free runs and two different relations `A[cf]`. The relation is therefore a function of an unnamed implementation.

**(b) The A3 exemption is keyed to one witness.**
- FS-14.1 requires "A3 and A4 … only when the run …, extended by the invocation … on `in(arg)` **with `W_K`'s witness**, is still H-collision-free".
- A3(b) requires that **every** invocation of `τ(o)[θ]` on `in(arg)` fail with a label in `λ_o(ℓ) ∪ Λ_w`, with every witness.
- Take a template whose guard accepts a witness value `w` by checking `H(w)` against a stored or argument digest (a preimage or opening check). Collisions of `H` exist for **every** admissible `H`, by pigeonhole: `Str` is unbounded and `ℓ_H = 32`.
- So an invocation that carries a colliding `w′ ≠ w` is admitted where S (idealised) says `fail`. Its own extended run is not collision-free, but `[cf]` never examines that run; it examines only `W_K`'s.
- A2 is exempted for that commit, because it enters a run that is not collision-free. A3(b) is not exempted.
- For such templates `A[cf]` is **false for every `H`**, so FA-H cannot rescue it.
- I did not find a regression template of this exact shape. The bottom-up Merkle checks the draft describes for P-A5 force every witness value through `H`, so `W_K`'s run already contains the relevant inputs. The defect is in the definition.

**Fix.**
- Define `Hin` semantically: every `v` such that some `H`-term occurrence of a formula evaluated in an event denotes `H(v)` under some assignment into the relevant local domain, together with the stored, argument, witness and response strings.
- Restrict A3(b)'s and A3(c)'s "every invocation" to invocations whose own extension is H-collision-free.

---

## 3. Non-core defects

### N-1. SHA-256 does not meet FS-1.3's condition on `H` [IA; CEx-hand arithmetic]

**Text.**
- FS-1.3 (Δ8) requires `H`'s "running time on a RAM with `u`-bit words" to be `O(cells_u(v) + 1)`, with `cells_u(s) = 1 + ⌊8|s|/u⌋`.
- [Fix] 50 sets the deployment instance to `H = SHA-256`.
- Δ10 charges `c_H·(cells_u(val t) + 1)`.
- Hyp-E needs RAM time `O(E₅^{w_H})` with a constant independent of `u`.
- `w_H = c_w·w_ρ` grows with the run, and `c_w` is the accommodator's to choose.

**Why SHA-256 fails.**
- SHA-256 processes `|s|/64` blocks. Each block takes 64 rounds, each a constant number of 32-bit operations, and each round depends on the previous one.
- No algorithm is known that computes it in `o(|s|)` word-RAM steps as `u` grows. Wider words do not shorten the dependency chain [IA; I claim no lower-bound theorem].
- Instance: `|v| = 2^20` bytes at `u = 64`. The charge is `cells = 131 073` steps. The work is at least `16 384 · 64 = 1 048 576` dependent rounds, a ratio of 8 or more.
- At `u = 1024` the charge is 8 193 steps against the same 2^20 rounds, a ratio of 128 or more. The ratio grows as `u/8`.

**Consequence.**
- Either the deployment instance is not a legal parameter, or Hyp-E's `H` row (Δ10) is false by a factor of Θ(u).
- The same u-scaling question arises for LET-CAT with `Str` keys, whose sorting charge counts comparisons but not key length. Word-RAM string sorting probably repairs that row, but the draft does not argue it.

**Fix.** Charge `H` per block: `c_H·(1 + ⌈|v|/64⌉·⌈32/u⌉)`, which is non-increasing in `u` as MC-T14′ requires. Restate FS-1.3's condition in the same unit.

### N-2. The input order of `Set` arguments is unspecified [Text; IA]

**Text.**
- The new FS-12.1 bullet has R receive `ā_t` "in canonical serial form".
- FS-12.1's canonical form for "a finite set (any order)" was designed for outputs.

**Instance.**
- Let R insert a `Set(Int)` argument of size `m` into a sorted linked list, in input order, scanning from the head.
- In ascending order, each scan runs to the end: Θ(m²). In descending order, each element goes at the head: Θ(m).
- So `time_R(ρ̂, t̂)`, and with it FS-12.9's right-hand side, is not a function of the run.

**A second gap.** FS-12.12 numbers `fresh(k)` "by first occurrence", which is undefined for two unreturned entities inside one `Set(E)`. Fixing a numbering there amounts to fixing an order on Idents on the cost side.

**Fix.** Quantify FS-12.9 over every presentation order of each set and map argument (worst case), or fix an order on serial forms. Number `fresh` entities inside a set by an arbitrary but universally quantified bijection. U-4 (`ret` paths through sets) belongs in the same edit. It now affects the §4 grade expectations for PB2-4 and BI-6, which do not mention it.

### N-3. A let bound to `⊥`, and silent dropping in LET-CAT [Text; Lean reading]

**Binding to `⊥`.**
- LET-CAT can yield `v = ⊥`, for example on duplicate keys.
- FS-4.3 defines `ψ` "under `b ∪ {y ↦ v}`", but an assignment maps variables to values, and `⊥` is not a value (FS-1.2).
- FS-12.7 defines a binding as a partial map to values, and `U_φ(b) := fv(φ) \ B` counts declared variables outside `B`. So it is unclear whether a `⊥`-bound `y` is unbound, and is then enumerated over `D_Str` by `Enum`, or bound.
- In the existing Lean, a variable whose environment value is `.bot` is treated as unbound (`unboundV` in `C43/Logic.lean`). A direct port would therefore make `y` enumerated, so cost and semantics would disagree.

**Silent dropping.**
- `P` keeps only pairs with "neither component `⊥`", so a `⊥` piece vanishes.
- Example: `ser(name) ++ ser(child)` with an entity-valued `child` gives `ser(child) = ⊥`, so the whole piece is `⊥` and is dropped.
- Two trees that differ only in such entries then get the same `CAT`, and hence the same id, with **no** hash collision. That defeats the injectivity argument for which `ser` was added (A-ALG-3).

**Fix.** Say that `y` denotes `⊥` (as an unassigned variable does) and is bound for E₅. Make LET-CAT `⊥` whenever any generated piece or key is `⊥` or of the wrong sort, as Fix 52 already does for wrong sorts.

### N-4. The RECHECK list is incomplete [Text: C-4.12 §4.3.1 against C-5.0 §3.3]

The following items are done on L0E in C-4.12 §4.3.1, are affected by C-5.0, and are named in no RC row:

| Missing item | Why C-5.0 affects it |
|---|---|
| **MC-T21(a)–(c)** (MO5 rejects non-state constraints under a state grant; R3 Z4's `c₁`; `holds(c, F)` for installed state constraints) | The "state constraint" predicate must now recurse through lets (Δ9, FS-3/FS-4.5). RC-25 names the predicate but not this theorem |
| **MC-T25** (P9 sanity: totality on ill-sorted input; sort-mismatch atoms false; `len(5) = ⊥`, …) | New terms, `$i` on a `Rel` value giving `⊥`, `ARG_i` on a non-`Rel` value giving `∅` (Fix 46) |
| **MC-T8′(f)**, its corollary on L0E, and **MC-T8′(g)(i)** | RC-16 lists only (b), (g)(ii) and (g)(iii); (a) is in RC-13 |
| **MC-T28(c)** | RC-12 lists (a) and (b) only |
| **MC-T9′(a)–(c)** (guard and grant removal) | §3.3's "Not affected" says the model rebuild is still needed, but names only RC-13 and RC-17 |
| **MC-T14′(c)** | RC-6 covers (a), RC-18 covers (b) and (d), and RC-7 covers (e) |
| **"Template and run-class lemmas for every L"** (C-14-RUNS, -KR, -A2 to -A5, C-11.1-INST, `utv_sigma0_no_granted_guardL`) and **"Invocation lemmas for every L"** (C-0-ADM-INV, **C-4.1-CTX-O**, C-6-IC, C-6-MO5, C-7-7S, C-7-8, C-7-10) | They are generic in L but not in the argument type or the FS-14 relation, and C-5.0 changes both. C-4.1-CTX-O's context table is rewritten by Δ2 |
| Invocation vectors B-T5c, B-T6-chk, B-T8e, B-T8g-neg | New `invoke` |
| E-Alloc: `C412.admAllocE_iff`, `C413.HistE.acc_alloc_historyE`, `accH_accE` | `lits(κ)` now ranges over `Rel` arguments (Δ0), so the admissible-choice class changes. RC-23 names only `accHRE_iff_accRCW` |
| Th-G non-vacuity `C413.ThGE.thG_kv_nonvacuousE` | It follows RC-20 and should be named there |

**Also:** RC-20 must include Y-2's closure lemma. MC-T16 and G1c (open, L-96) should be re-examined for **truth**, not only proof: R-ALG lets a template build strings in the core without a witness, and A6-w was what excluded the blob. A pure blob still cannot be decoded (no substring), so I expect G1c to survive [IA], but the draft should say so.

### N-5. FA-H, trust in `H`, and the size of `Hin` [Text; IA]

- **(a)** A-ALG-6(a) rejects core CR because "CR of a fixed function is not a mathematical statement". FS-14.2's FA-H ("every host run produced by feasible clients … is H-collision-free, except with negligible probability") is the same statement for the fixed SHA-256: a constant-size client that writes a hard-coded colliding pair is feasible, since one exists. FA-H is never used in a proof, so nothing core breaks. It should be stated as a human-ignorance assumption (no one *knows* a collision), or over a keyed family, with the reading made explicit.
- **(b)** The trusted base gains "the deployment evaluator computes exactly the `H` of the model". This is an implementation-conformance assumption distinct from FA-H, and the Lean model will use a stand-in `H` (L-108). It should be listed beside FA-H.
- **(c)** `Hin` includes **every** `Str` in every state, argument and response, not just `H`'s inputs. So `[cf]` restricts even templates that never use `H`. This is harmless under FA-H, but it makes `A[cf]` for a degenerate `H` almost vacuous, and it adds no strength. Restricting `Hin` to `H`'s inputs, plus the strings S's idealised property ranges over, is enough.

### N-6. Minimality [Text; IA]

- **(a) The allowance.** Δ7 puts `cells_{w_H}(ā_t)` **inside** `c·g(n)·(…)`. A-ARG-6's artefact is removed by the additive form `c·g(n)·(time_R + 1) + c·cells_{w_H}(ā_t)`. With the multiplicative form, a host doing Θ(n·|ā|) work on an operation whose reference is O(1) still meets grade `n`. The weaker change suffices. (The artefact also pre-dates R-ARG: a long atomic `Str` argument triggers it in C-4.12.)
- **(b) `ser` on `Int` and `Bool`.** P-A1's `enc` serialises names, kinds, ids and meta, all byte strings, and P-A5 uses no `ser`. `ser` restricted to `Str` gives a self-delimiting, injective encoding of every P-A1 object, since the kind is a fixed `Str` constant. A-ALG-3 argues for `ser` over `bytes`, not for `Int` and `Bool` codes. Either drop them or record them as convenience [Eng].
- **Not a finding:** `H` together with `++` goes beyond F-027's "either … or", but P-A5's `MTH = H(0x01 ‖ l ‖ r)` needs both, so the ledger is right on that point. U-2, that the forcing comes from P-A1 and P-A5 alone, remains the real minimality risk, and challenge §0.3 G1 ("no structure-specific primitive") makes it sharper.

---

## 4. Overstatements

- **O-1 (C4).** "`·` gives GF(p) arithmetic for rank via IFP on the ordered `Int` vertex labels [IA]."
  - Β₅ excludes remainder (Δ8, "Not in Β₅"). `x mod p` is not definable either: `∃q. x = q·p + r` quantifies `q` over `D_Int`, and computed values never enter `D` (Δ9).
  - IFP stages range over `D`, so Gaussian elimination cannot store computed entries.
  - Rank over GF(p) on an ordered domain is available through Immerman–Vardi, by encoding numbers as tuples of domain elements [Known, UNVERIFIED (high), as in C-4.12]. That route needs no `·`.
  - The mechanism is wrong. The fixed-`d` expectation may still hold, but for a reason unrelated to R-ALG, so it should not count toward R-ALG's forcing (§0.3 Δ8a cites C3, C7 and BI-3, not C4: consistent; §4 is not).
- **O-2.**
  - §0.2 item 5 says "Every C-4.12 grade claim stays true [IA]", but RC-22 says "(c) must re-show the violation with the allowance". Negative grade claims are not preserved by enlarging the right-hand side. MC-T22(c)'s slow-fail template has O(1) arguments, so I expect it to survive [IA], but the blanket claim is too broad.
  - §4's "R-ARG converts 6 to 8 of the 9" counts:
    - BI-2 (conditional on U-3);
    - PB2-6 (per fixed `n`, "[Hyp, weak]");
    - P-A1 (which also needs R-ALG and `[cf]`);
    - P-A3 (possibly "unacceptable").
  - The cases expected without a condition are BI-5, PB2-1 and PB2-4 (U-3 "mildly"). The status block's "[Hyp]" framing is honest. The count is not.

---

## 5. Attacks that did not break the draft (recorded so they need not be repeated)

- **Termination and decidability.** Computed values never enter `D` (Δ9, last item), and lets do not iterate, so the IFP and TC stage bounds are unchanged. `H` is total and computable. No counterexample [IA].
- **TC-freeness and constraints.** Constraints get no arguments (`π̄_c` unchanged), and the syntactic predicates are required to recurse into lets (Δ9). A let around a TC is correctly not TC-free.
- **Ident genericity through `Seq`, `ser`, `H` and CAT.** No Β₅ operation other than `=` takes an Ident under the intended reading (Y-1). CAT keys must be `Int` or `Str`, and pieces must be `Str`. A `Seq(E)` order is the client's and is permuted with the argument. I found no channel from the allocator's choices or from Ident order into a formula. `forged` stays a one-bit-per-commit channel on `Alloc`, as in C-4.12.
- **G1b′ with ordered entity lists.** `S_cl^≺` (§3.5) has no arguments, and MC-T10c's route (A3(a) on `addVertex()`, then MC-T10b on `list()`) uses none. So R-ARG cannot reach it (E-4). Domain predicates cannot reach it either, because the subject is fixed.
- **Set-extensionality and determinism of the aggregate let.** Σ sums over assignments into `D` (a set). CAT reads `P` as a set and is `⊥` on key clashes. Both are set-extensional [IA], modulo N-3.
- **L₀ properties and polynomial bounds.** For a fixed φ, value sizes grow by at most a factor of `2^{depth}` through `·` and lets, so 𝓛2 survives [IA]. Growth across commits is real (L-107), but `n` measures it.
- **Shape formulas.** `WF_Seq` is correct: functional positions, all in `[1, n]` with `n` the tuple count, are exactly `{1, …, n}`. `WF_Map` is correct. `in` is injective per fixed type, and equivariant.
- **`ser` unique decodability.** Every code is a tag, then an explicit length, then the payload; minimal two's complement and minimal LEB128 are canonical. No counterexample.
- **Old-row conservativity (FS-4.6 clause (ii)).** It holds for L₀ formulas: `$i` and `D` are unchanged on atomic arguments, and the Lean `Val.toInt` agrees with Fix 51.

---

## 6. Gate verdict

**C-5.0 may proceed to draft 2, after the required fixes. It is not near a freeze, and the draft does not claim to be.**

Required before draft 2:
1. **Y-1:** scope the `⊥` rule to the value-building operations.
2. **Y-2:** require domain predicates to be closed under Ident permutations, and add the lemma to RC-20.
3. **Y-3:** define `Hin` semantically, and restrict A3(b)'s "every invocation" to collision-free extensions.
4. **N-1:** re-unit `H`'s charge and condition so that SHA-256 qualifies.
5. **N-2:** fix or quantify the presentation order of set and map inputs, and the `fresh` numbering inside sets.
6. **N-3:** define a let bound to `⊥`, and make CAT strict on `⊥` pieces.
7. **N-4:** complete the RECHECK list.
8. **O-1 and O-2:** relabel C4's mechanism and reword the two counts.

Recommended: N-5, N-6 and the editorial items.

None of the three core defects is deep: each is a one- or two-sentence change to a new clause. But Y-2 falsifies a theorem C-4.12 proved, and Y-1 changes the meaning of every Ident and Prin comparison as written. A draft 2 should be reviewed again (R13) before any Lean model of C-5.0 is started, because the RECHECK work is planned against these definitions.
