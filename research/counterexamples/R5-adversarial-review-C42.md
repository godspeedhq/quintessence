# R5: Adversarial review of candidate C-4.2

**Role:** adversarial review agent (round 5), and designated reviewer of the §4.0 faithfulness table. **Date:** 2026-12-10.
**Target:** `foundations/candidates/C-4.2.md`: the §1 change log, FS″ (FS-0 to FS-15), §3 (theorem subjects), §4 (§8″, including the §4.0 table), §5 (§9″). "FS-7 step 9" and similar refer to that file.
**Also read:** `research/counterexamples/R4-adversarial-review-C41.md` (R4, Q1–Q10), `research/findings/F-007-c41-freeze-theorems.md` (F-007), the scoreboard and Z11 of `research/counterexamples/R3-adversarial-review-C4.md` (R3).
**Not read:** `quintessence-sealed`; `formal/lean/Quintessence/C42/` (being written by another agent; nothing here depends on it). The faithfulness table is judged as a contract, without the final Lean.
**Isolation:** the only named data models are the visible set (KV map, table, rooted ordered labelled tree, directed labelled graph) and the auxiliary subjects that C-4.2 §3 itself defines. Every other instance is a toy built for the attack.
**Aim:** to invalidate C-4.2. Where an attack fails, this file says so (§7).

**Labels** (`research/methodology.md` §1): **Counterexample**; **Counterexample (under-specification)** (the clause does not fix a value, so a model or construction must choose); **Informal argument**; **Hypothesis**; **Unresolved**. No new citation is relied on.

---

## 0. Scoreboard

| # | Attack | Target | Result | Label | Severity |
|---|---|---|---|---|---|
| **P1** | Restated blob target: `wbits` can never exclude `K_blob` below `n/log n`, whatever the key sizes, because `n` is counted in 64-bit cells | §4 MC-T16(b2), FS-15 G1c | (b2) and G1c are **false**: `g(n) = n/log₂(n+2)` satisfies the `wbits` inequality on every run. R4 Q4 is **reintroduced** by F-007 U-c's repair | Counterexample | **Blocking** (restate) |
| **P2** | `K_blob` is not a template: `α`, `W_K`, `rz`, observers are unstated | §3.6 `K_blob`, MC-T16 | MC-T16's truth depends on them: `α ≡ ∅` makes (b2) true vacuously (`n = 0`); `W_K ≡ ∅` makes (b1) false (`wit_H = 0`) | Counterexample (under-specification) | **Blocking** (part of P1's edit) |
| **P3** | `K_map`'s delete query scans `Map` before filtering | §3.6 `K_map`, MC-T22(a), MC-T22(b, coop) | `put` and `remove` cost `Θ(m)` E₀-steps against `R_hash`'s `O(1)`. MC-T22(a) and the coop half of MC-T22(b) are **false** | Counterexample | **Blocking** (one-line fix) |
| **P4** | `K_map` has no own constraint, so it is not transparent | §3.6, FS-14 T2, MC-T12′ | `Inv_KV` is enforced by no constraint in `C_K = ∅`. MC-T12′ (strictly transparent, via `K_map`) is **false** | Counterexample | **Blocking** (one-line fix) |
| **P5** | `Inv_TR` contains `∃x. Root(x)`, which is false on the empty heads at `regc` | MC-T24, FS-6 installation check, Inv-FROZEN | No frozen K can install it as a state constraint. MC-T24 ("enforced by state constraints") is **false** as stated | Counterexample | **Blocking** (one-word fix) |
| **P6** | `K_slowfail`'s named run never grows the domain | MC-T22(c) | After one `put`, `|D_Str| ≤ 3`, so the failing guard costs a constant. The named run satisfies grade 1. MC-T22(c) is **false** as stated | Counterexample | **Blocking** (restate the run) |
| **P7** | Mint-renaming determinism "for every state" | MC-T2b(a), FS-7 "Determinism" | In a state with `live(F) ⊄ Alloc`, an admissible mint can collide with a live Ident. **False** as stated | Counterexample | **Blocking** (add hypothesis) |
| **P8** | TC row of E₀: "bare" includes bound variables | FS-12.7 TC, MC-T14′(e), F10 | Cases overlap (a bound single variable is "ground" and "bare"), or, under the other reading, partially bound tuples fall in no case. A fuel verdict differs between readings | Counterexample (under-specification) | **Blocking** (core verdict; one sentence) |
| **P9** | Ill-sorted code in arbitrary states has no semantics | FS-4.3, FS-7 step 1, claims "for every state" (FS-9.2, MC-T2b, MC-T2c, MC-T6′), F9 | FS″ evaluates `OP[o]`'s code in any state but defines no value for `len(5)`, `$1 < true`, arity-mismatched atoms. A model must choose; F9's "or prove without the check" alternative is not checkable | Counterexample (under-specification) | **Blocking** for the faithfulness table (one [Fix]) |
| P10 | Graded relation when `𝓡(S) = ∅` | FS-14 graded A, FS-12.10, "Order of strength" | `RegF f` with uncomputable orbit has no RAM implementation, so it is graded-accommodated at grade 1 vacuously, while the correctness relation fails (Th-NV) | Counterexample | Important |
| P11 | Unbounded guards per grant | MO5 under grant, FS-10.2(6), L-41 | A grantee installs `N` guards under one grant; each commit on `H` pays `N·fuel`. "Fuel" does not bound what the grantor is exposed to | Counterexample (to FS-10.2(6)'s intent) | Important |
| P12 | Vetoed honest invocations in induced runs (`ν = up-to-veto`); return of a non-`τ` induced step | FS-12.12 | The host state is unchanged but R applies a successful S-step, so later charges compare divergent runs. Entity paths into non-`τ` steps are undefined | Counterexample (under-specification) | Important |
| P13 | Th-NV route | MC-T11 | Only the orbit of 0 under f is reachable; an uncomputable f with `f(0) = 0` is accommodated. The theorem survives with "orbit uncomputable" | Counterexample (to the route) | Important (prose) |
| P14 | §3 subjects: residual well-formedness | §3.2–3.5 | `Σ_S` is unstated for TB, GR, TR (FS-13 needs entity columns ⊆ `ents`); `ents` unstated for `S_tk`, `S_cl`; `RegF`'s `Inv` is not an L₀ sentence list; MC-T22/T16 fix no `τ, κ, ν`, no `c_w`; `R_hash` gives bounds only, so `T_R` and `w_ρ` are undefined | Counterexample (under-specification) | Important |
| P15 | Faithfulness table as a contract | §4.0 | 11 of 23 rows need sharpening; F21/F22 are not contracts ("for example"); about 20 FS″ clauses have no row; there is no theorem-statement column (F-007's extra hypotheses would pass) | Informal argument | Important (freeze precondition) |
| P16 | Minor residues | header; FS-7 step 9 bullets; FS-6 installation check; `Runs_owner`; MC-T9′; witness length; coop `ρ̂ = ρ` | Two status blocks again (Q9.7 reintroduced); see §5 | Counterexample (under-specification) | Minor |
| — | "Undefine" attack (duplicate a defining fact to disable another principal's op/guard/grant) | FS-2.4, Inv-UNIQ | **Fails** in every reachable state (§2.3) | Informal argument | — |
| — | Information leakage through `veto(B, V)` | FS-7 step 9 | **Fails** (§2.2) | Informal argument | — |
| — | Q1 (owner vetoes its own frozen heads) in every form I could build | FS-6, FS-7 step 9 | **Closed** (§1.1) | Informal argument | — |

**Verdict (§8): not freezable as-is; freezable after the minimal edits of §8.2.** Every blocking item is a local edit to a theorem statement, a template, or one sentence of FS-12.7/FS-4.3. None touches the architecture. The co-scope and sequence-number removals survive attack.

---

## 1. Re-attempting earlier attacks (task 1)

### 1.1 R4 Q1–Q10

| Q | Re-attempt against FS″ | Status |
|---|---|---|
| **Q1** | Every route for `p_K` (or an accomplice) to obtain a veto on frozen `V_K` after `regc`: (i) own guard: MO5 requires `h ∈ regc_ws` for frozen h; (ii) accomplice `a` grants `p_K` some `H_a`: MO5 needs `scope ⊆ H_a`, owned by `a`, so the guard never names `Map` and is never triggered by K's programs (`W ⊆ V_K`); (iii) `p_K` grants `H ∋ Map` to an accomplice: MO7 requires `Map ∈ regc_ws`, so only inside the script, and A0(v) (strict) forbids it; (iv) a seal of a new program into `Map`: MO3 requires `regc`. Other FS-9.2 channels (`tooLarge`, `dead`, `forged`) read only `F|Rd ⊆ F|V_K` or the arguments | **Closed** |
| **Q2** | R4's formula `¬∃u ∃l. [TC Edge^post(x,l,y)](u,u)`: step 1 enumerates `l`; step 2 enumerates `u` (it occurs on both sides). Defined. `costQ` now enumerates `x̄ \ fv φ` | **Closed**, but a new TC gap (P8) |
| **Q3** | Host runs are attempted events; failed honest steps are charged; coop includes failures | **Closed in the definitions.** The target that is meant to exhibit it, MC-T22(c), names a run that does not (P6) |
| **Q4** | MC-T16(b2) restated with `Θ(w_H)`-bit keys | **Reintroduced** (P1): no key regime makes `wbits` exclude `g = n/log n` |
| **Q5** | Co-scope removed; a granted guard reads only `H`. A variant (grantor's writer program for `h ∈ H` reads a grantee-controlled head) is the grantor's own sealed choice (N1/L-24), not laundering | **Closed** (moot) |
| **Q6** | Correctness `∃K ∀A`; graded `∀R ∃K_R ∀A` | **Closed**, with a new vacuity (P10) |
| **Q7** | Observers total, priorities fixed, `lookup` typed, entity arguments over all Ident | **Mostly closed.** Residues: `Σ_S`, `ents`, `RegF` invariants (P14) |
| **Q8** | β₂ rationale corrected (`wlive_R` not bounded by arguments); empty witness size 0 | **Closed** (§2.6) |
| **Q9.1–9.6** | Driver commit; M-op retry deleted; `|ρ|_bits` fixed; `V_S := η(τ_S)`, `(E, j_E)`; `n` by induced step; path order; `β = (0,0,0)` | **Closed.** Q9.5 residue: coop says "the induced run is ρ" but translation canonicalises paths and renumbers `fresh`, which changes `|ρ|_bits` and so `w_ρ` (P16.7) |
| **Q9.7** | "There is one status block" | **Reintroduced:** lines 1 and 3 of C-4.2 are two status blockquotes with different freeze conditions (the first omits "R5 finds no new blocking issue") |
| **Q10** | Route via A2 + A3(a) + A4 | **Relocated** (P13): the route shows only that the orbit of 0 is computable |

### 1.2 R3 Z1–Z17

| Z | Status under FS″ |
|---|---|
| Z1 (bounded values) | Closed (no argument cap; `cells₆₄` per value) |
| Z2 (absent entities) | Closed (A3 per state; arguments over all Ident; MC-T20 checks K's head Idents) |
| Z3 (non-formula checks in `dep`) | Closed. I re-derived FS-9.2 for arbitrary states with the step-7 filter and unique-or-undefined: step 1 (a); 3 (`Rd ⊆ dep`); 4 (f); 5–6 (`F|Rd`, g); 7 (`heads(Δ) ⊆ W ∩ Rd`, d); 8 (`live_Rd`); 9 (`𝒢 ⊆ 𝒢_W`, b, c; `GRANT[g]`'s definedness is fixed by (c)); 10. No counterexample, **provided P9's semantics is fixed** (otherwise the theorem is about an unspecified evaluator) |
| Z4 | Closed (MO5 state-kind rule; MC-T21) |
| Z5 | Closed (co-scope removed) |
| Z6 | Closed (H1/H2) |
| Z7 | Closed (∃K ∀A; scripts without inputs; `p_K` in `Runs_frozen`) |
| Z8 | Closed more strongly than before: no order of any kind remains in the core |
| Z9 | Closed except P8 |
| Z10 | Closed (FS-4.6(ii)) |
| Z11a | Closed (`n = min`) |
| Z11b | Closed for `τ` invocations. Residue: the "return" of an induced step produced by `rz` on a non-`τ` invocation is undefined (P12) |
| Z11c | Closed (canonical form; decoder charges) |
| Z11d | Recorded (L-14). P14 adds that `T_R` is undefined for annotated references |
| Z11e | Closed by nc; MC-T22(b) is the check, but its coop half is false through P3 |
| Z12–Z16 | Recorded (G4 narrowed, L-24, FS-9.3, L-28, L-12) |
| Z17 | Partly: §4 is much stronger, but five blocking targets are false as stated (P1, P3–P7), and the table lacks a statement column (P15) |

### 1.3 F-006 / F-007 counterexamples

| Item | Status |
|---|---|
| F-006 `inv_id_false`, `minted_in_state`, `nores_false`, `nores_meta_false`, `inv_state_false`, `dep_false` | Closed (H1/H2, Gen excluded, R-DOM, per-Rd `dead`) |
| F-007 `tie_same_facts_different_label` | Closed: both states return `veto(∅, {9, 10})` |
| F-007 `fuel_same_facts_different_label` | Closed: `GRANT[12]` undefined in both, fuel 0, `veto({9}, ∅)` in both |
| U-a, U-b, U-d, U-e | Closed (sets; unique-or-undefined; MC-T4(d); state-form Inv-ENT) |
| U-f | Closed for delta keys and references outside `Rd`; **sorts are not covered** (P9) |
| U-c | **Repair is wrong** (P1) |
| M11, M14 | Correctly made blocking rows (F10, F21, F22) |

---

## 2. Attacks on what changed (task 2)

### 2.1 Removal of grant co-scope (L-40)

I checked every stated requirement that could need a constraint reading the grantee's own heads: FS-15 G1–G8, every §4 target, FS-9.4 (cross-owner composites use seals, not constraints), FS-9.6 (vertical composition: `K₁ ∪ K₂` is an extension only under one owner, FS-10.1, so own constraints suffice), MC-T19 (cascade and weak references: programs). **None needs co-scope** [Informal argument]. L-40 states the loss accurately. MC-T8′(f) is true as stated: a guard with `h ∈ scope` is either own (MO5 own branch needs `owner(h) = q` and, for frozen h, `regc`) or under a grant with `h ∈ H_g`, and such a grant can be minted only in `regc(h)` (MO7). Attack fails.

### 2.2 Evaluate-all guards and `veto(B, V)`

- **Leakage: fails.** `B ∪ V` is a function of `F`, the call and `Z` (FS-7). Guards cannot read `Alloc`; fresh `z` equals no constant or stored value (Inv-FRESH), so verdicts are invariant under the choice of `Z` (genericity). Guard Idents and code are readable anyway (L-2). Nothing an invoker learns from `veto(B, V)` is not computable from readable facts.
- **Cost.** L-41 is accurate. Under `ν = strict` the only guards on frozen `V_K` are K's own, so the honest cost is K's own choice.
- **New-ish DoS (P11).** MO5 under a grant places no limit on the number of guards per grant. Instance: `a` grants `b` `H = {h_a}`, `kind = transition`, `b₀ = 100`, `b₁ = 0`, `rev = false`. `b` commits one meta-commit with `10⁶` `installGuard(c_i, g)`, each `c_i := ∀x̄. h_a^post(x̄) → h_a^post(x̄)` (cost ≤ 100 for small `h_a`, always true). Every later commit touching `h_a`, by anyone, evaluates `10⁶` guards (`≈ 10⁸` E₀-steps), permanently (irrevocable). Each guard is "within its fuel", so FS-10.2(6) ("its cost per commit is at most its fuel") is literally true and misleading: the grantor cannot bound its exposure from the grant's parameters. This existed in C-4.1 on success paths; evaluate-all extends it to failure paths. **Edit:** MO5 under a grant additionally requires that no `GUARD(·, ·, g, ·)` is in `F_ws` [Fix: one guard per grant; the grantee conjoins], or make fuel a per-grant total.

### 2.3 Unique-or-undefined: the "undefine" attack

To disable another principal's `OP`, `GUARD`, `GRANT` or `REL`, an attacker needs a second defining fact with the same subject. In every reachable state that is impossible: the only operations that insert defining facts are MO1, MO2, MO5 and MO7, each with a subject minted in that operation (admissible: pairwise distinct, not in `Alloc`), and Inv-ID gives `live(F) ⊆ Alloc`, so the subject is fresh. Facts are a set, so an identical copy is the same fact. **Attack fails** [Informal argument; it is Inv-UNIQ, MC-T2]. Two notes:
- Inv-UNIQ is stated "across all four forms", but the cited Lean names (`op_unique`, `grant_unique`, `Good.relU`, `Good.guardU`) are per-form. Cross-form uniqueness needs its own lemma (F6 row).
- In arbitrary states the rule makes behaviour well-defined, but it also makes `GUARD[c]` undefined while step 9 still evaluates both `GUARD(c, …)` facts: such a guard is evaluated and cannot be removed by MO6. That is harmless (unreachable) but means MC-T9′ ("removal admitted") must be stated for reachable states (P16.5).

### 2.4 Delta entries outside `W ∩ Rd`; references outside `Rd`

For code that passed FS-5.2 the filter is the identity. In arbitrary states it guarantees `heads(Δ) ⊆ W ∩ Rd`. Attack fails. But U-f's real content was "code from an arbitrary state need not be well-formed", and sorts are part of well-formedness (P9).

### 2.5 Total E₀ (P8)

FS-12.7 defines "bare" as "its term is a single variable" (no mention of binding). The TC row's cases are "both ground", "`s̄` ground, `t̄` bare", "`s̄` bare, `t̄` ground", "both bare", with no precedence.

**Instance.** A granted guard on a graph head (S_GR's shape):
`κ := ¬∃s ∃t. (Vtx^post(s, "a") ∧ Vtx^post(t, "b") ∧ [TC_{x,y} ∃l. Edge^post(x, l, y)](s, t))`.
By (C), `s` and `t` are bound when the TC atom is costed. Each side is a single bound variable, so it is both ground and bare, and all four cases apply. On a 26-vertex path `a → b → … → z`, with `fx = bx ≈ 4` per vertex: "both ground" gives `1 + 2·min(Fwd_until, Bwd_until) ≈ 9`; "`s̄` ground, `t̄` bare" gives `1 + Fwd_all(a) ≈ 104`. With fuel `b₀ = 50, b₁ = 0` the commit is admitted under one reading and `veto({c}, ∅)` under the other. If "bare" is read as "bare and unbound", then `s̄ = (s₁, s₂)` with `s₁` bound and `s₂` unbound (distinct, not in `t̄`) is skipped by step 2 and matches no case. **Edit:** step 2 enumerates the unbound variables of `s̄` unless `s̄` is ground or is a tuple of distinct variables **all unbound** under `b₁` and not occurring in `t̄` (same for `t̄`); in step 3 "bare" means such a tuple. The four cases are then exclusive and exhaustive.

### 2.6 β₂ and empty-witness size 0

The corrected rationale holds: a DAG relabelling witness is bounded by `wlive_R`, not by the arguments, and `‖F|Rd‖` is within `dep`. A6-w still has no `g` factor, so no smuggling (R4 Q8 re-checked). `β = (0,0,0)` admits exactly witnesses with no tuples. Residue (P16.6): a witness may be a list of arbitrarily many **empty** relations (step 2 rejects only tuples in `j > |Wsig|`), of core size 0, so its length is never charged or capped. Fix: `malformed` unless the witness has exactly `|Wsig|` relations.

### 2.7 Charging failed honest steps; induced runs (P12)

Under `ν = up-to-veto`, an honest invocation that S says succeeds may fail with a grant veto. FS-12.12 puts `(o, ā)` for "each failed honest invocation" into ρ̂. R then performs a successful step; the host does not. **Instance (S_TB, up-to-veto):** honest `insert("k", 1)` is vetoed; R inserts row `r_R`; later honest `lookup("k")` costs the host `O(1)` (empty) and R `O(1)`, but honest `insert("k", 2)` succeeds on the host and fails with `dup` on R. From then on every charge compares the host against a different S-run, and `n^R ≠ n^H`. FS-12.9 says such invocations are "excluded from the inequalities"; it does not say they are excluded from ρ̂. **Edit:** an honest invocation that fails with a label outside `⋃_ℓ λ_o(ℓ) ∪ Λ_w` contributes nothing to ρ̂. Also define the return of an induced step produced by `rz` on an invocation that is not of some `τ(o)[θ]` as "no return" (so no `ret` path points into it).

### 2.8 `∀R ∃K_R ∀A` (P10)

If `𝓡(S) = ∅`, the graded relation holds vacuously at every grade. `RegF f` for f with an uncomputable orbit has no RAM implementation (a RAM's `get` after `t` steps would compute `f^t(0)`). So `A^{frozen, strictly-transparent, strict}_{1, wc, nc}(RegF f)` holds while `A^{…}(RegF f)` fails (MC-T11). This contradicts FS-14 "Order of strength" (the graded strongest relation does not imply the ungraded one) and makes CoI `1/1` for it. **Edit:** graded relation := correctness relation `∧ ∀R ∃K_R ∀A (…)`, or require `𝓡(S) ≠ ∅`.

### 2.9 Restated MC-T16 (P1, P2)

**(b2) is false for every key-size regime.** Take `α` = deserialise (the only sensible choice). For the map at induced step t, with `m` entries: the blob has `L = Σ(8 + |k| + |v|)` bytes, and `8L ≤ 64·Σ(1 + cells₆₄(k) + cells₆₄(v)) ≤ 64·n_t`, because `n` (FS-12.4) counts values in **64-bit cells**. Every map byte arrived in an argument, so `|ρ|_bits ≥ n_t` and `w_H ≥ w_ρ ≥ log₂ n_t`. Hence

`wbits_H(t) = 1 + 1 + ⌊8L/w_H⌋ + 2·2 ≤ 6 + 64·n_t / log₂ n_t ≤ c·g(n_t)·(wlive_R + 1)`

with `g(n) := ⌈n/log₂(n+2)⌉ + 1 = o(n)` and `c = 100`, on **every** run. F-007 U-c's repair (`Θ(w_H)`-bit keys) does not help: it inflates `n` by the same `Θ(w_H/64)` factor that it inflates the blob. The true statement is R4's second alternative: `wbits` fails for every `g` with `g(n)·log n / n → 0` (instance: keys of `⌈log₂ m⌉ + 8` bits, distinct; then `wbits_H = Θ(n/log n)`).

**(b1) is true only once `K_blob` is a template.** §3.6 gives `K_blob`'s head, `Wsig`, `β`, `Dl`, `In`, and says "correctness is not required", but no `α`, `W_K`, `rz`, observers or decoders.
- `W_K ≡ ∅` (allowed: M-wit is any function) gives `wit_H = 0`, so (b1) is false.
- `α ≡ ∅` gives `n^H = 0`, so `n_t = min(n^H, n^R) = 0`, and any `g` with `g(0) = 0` makes every inequality fail trivially: (b2) becomes vacuously true.
**Edit:** `W_K(θ, σ, (k, v)) := ({ser(put(deser(blob), k, v))})`; `α(θ, σ) := deser` of the unique `Blob` fact (`∅` if none); `Q_get`/`Q_keys` unspecified (only `put` runs are used). Quantify (b1) over every `c` **and every `c_w`**, and delete (b2) or replace it with the `g·log n/n → 0` form.

---

## 3. Theorem subjects (task 3)

### 3.1 Templates: three blocking targets are false as written

**P3 — `K_map`'s `Dl` query.** `Dl_Map = {(k, v) : Map(k, v) ∧ k = $1}`. By (C), `E(Map(k, v), ∅)`: both positions bare and unbound, `P = ∅`, `M = Map`, cost `1 + m`; then `k = $1` is costed `m` times. So every `put` and every successful `remove` costs `Θ(m)` E₀-steps (and the `costQ` of the delete query is charged in `work_H`, FS-12.6 step 7). `R_hash` gives `time_R = O(1 + cells(k) + cells(v))`. With `N` puts of distinct 1-byte-value, `⌈log₂ N⌉`-bit keys, `work_H / (time_R + 1) = Θ(N)`. **MC-T22(a) is false** (grade 1). `K_junk` = `K_map` plus `Junk`, so **MC-T22(b)'s coop half is false** too. **Edit:** `Dl_Map := {($1, v) : Map($1, v)}` (one ground position, `|M| ≤ 1`). Correctness targets are unaffected.

**P4 — `K_map` is not transparent.** FS-14 T2 requires every `I ∈ Inv_S` to be enforced by a constraint in `C_K`. `K_map` installs none. **MC-T12′ (strictly transparent via `K_map`) is false.** A state constraint `∀k v v′. Map^post(k,v) ∧ Map^post(k,v′) → v = v′` costs `Θ(m)` per `put` and would re-break MC-T22(a). **Edit:** `K_map` installs during `regc` the transition constraint `T := ∀k v v′. (Map^ins(k, v) ∧ Map^post(k, v′)) → v = v′` (cost `O(1 + |Δ|)`), with the T2 obligation `Inv_KV(pre) ∧ T ⇒ Inv_KV(post)`, which is valid over all pairs of finite states. State which `κ` MC-T22 uses.

**P5 — `S_TR` and state constraints.** `Inv_TR (2)` requires `∃x. Root(x)`. Own guards on frozen heads can be installed only in `regc` (MO5), a meta-commit changes no user fact, and the installation check evaluates the guard at the final `F_ws`, where `Root` is empty. So `(2)` cannot be a state constraint of any frozen K. **MC-T24 is false as stated.** **Edit:** "with `Inv_TR` enforced by state or transition constraints (T2)"; `(2)` is then enforced by `T := (∃x. Root(x)) → ∀x. (Root^post(x) ↔ Root(x))`, which passes installation (vacuous on empty) and discharges `I(pre) ∧ T ⇒ I(post)`.

**P6 — `K_slowfail`'s run.** MC-T22(c) names "`put(k₀, v₀)` followed by `N` `remove`s of absent keys". `D_Str` for `γ` is the values of `Map` plus `$1`: at most 3 strings. `E(¬ψ) ≈ 3⁶·O(cells)`, a constant, matched by `R_hash`'s `c₀(1 + cells(k))`. **Grade 1 holds on the named run**, so the target as stated is false. **Edit:** the run is `N` `put`s with distinct keys, then one `remove` of an absent key; that step costs `≥ (2N)⁶` against `O(1)`.

### 3.2 Visible-set specifications

| Subject | Well-formed? | Matches the intuitive structure? | Vacuity |
|---|---|---|---|
| `S_KV` | Yes | Yes | None |
| `S_TB` | **`Σ_TB` unstated** (only `S_KV` says "relations satisfying Inv") | Yes; key unique, row identity by entity | None |
| `S_GR` | **`Σ_GR` unstated**; FS-13 requires every Ident in an entity column to be in `ents(s)`, which only `Inv_GR (2)` gives | Yes (multigraph by label; `addEdge` idempotent) | None |
| `S_TR` | **`Σ_TR` unstated** (same FS-13 condition: `Child` columns ⊆ `ents`); invariants (1)–(8) do characterise ordered rooted trees with positions `0..deg−1` ((6) unique parent + (8) reach root ⇒ acyclic) | Yes; `move` priorities and `deg_{s₁}` after detach are right | P5 |
| `S_tk` | **`ents` unstated** | Yes | Trivial by design (a positive sanity target) |
| `S_cl` | **`ents` unstated**; `≺` is fixed only "under `Ident = ℕ`" while FS-1.1 makes `ℕ` optional | Yes | Not vacuous: an insertion-order version is accommodated; the separation really comes from allocator order (MC-T2c route). Note FS-11.2 forbids "ordering Idents" while M-wit allows any `W_K`; the MC-T10c route does not need `W_K` to be generic, so this is harmless |
| `RegF f` | **`Inv` is prose**, FS-13 needs L₀ sentences | Yes | **Route vacuity** (P13): uncomputable f with `f(0) = 0` is trivially accommodated (only the orbit of 0 is reachable) |
| `K_blob` | **Not a template** (P2) | — | (b2) vacuous under `α ≡ ∅` |
| `K_junk` | Yes | — | Inherits P3 |
| `K_slowfail` | Yes | — | P6 |
| `R_hash` | Bounds only; `T_R(ρ)`, hence `w_ρ` and `w_H`, are **undefined**; (b2)'s "keys in `[w_H/2, w_H]` for that run's `w_H`" therefore has no meaning. For the remaining targets upper bounds suffice (they appear on the right of `≤`) | Yes | — |

**Edits:** "`Σ_S` := finite `τ_S`-structures satisfying `Inv_S`" for every §3 subject; `ents := {v : Tk(v)}`, `{v : V(v)}`; `Inv_RegF := [∃v. Reg(v), ∀v v′. Reg(v) ∧ Reg(v′) → v = v′, ∀v. Reg(v) → ¬(v < 0)]`; `S_cl`'s `≺` := "any fixed total order of Ident" (the theorem should hold for each); `R_hash` is an *annotated* reference: either fix `T_R := Σ_t` of the stated bounds, or state that every theorem holds for every RAM program meeting them.

---

## 4. Faithfulness table (task 4)

### 4.1 Structural defects of §4.0 as a contract

1. **Coverage.** "Every FS″ clause listed below" lets unlisted clauses deviate silently. No row covers: FS-1.3 (Β₀, `Str` order, `len`, `Σ`); FS-2.2 typing; FS-2.6/FS-4.1 context restrictions; FS-2.8; FS-4.5 (`holds`, state constraint); FS-4.6 (admissible, conservative upgrade: needed by MC-T15′); FS-6 working copy, `regc_ws`, H1, H2, MO1, MO2, MO3, MO6, MO8, MO9; FS-7 step 10; FS-8 statements; FS-12.7 index charges (`2^arity`, IFP `2^k`); FS-13 (totality, deterministic failure, priorities, demonic outcomes); §3.6 templates and `R_hash`.
2. **No theorem-statement column.** F-007's MC-T6′ was proved under extra hypotheses (`DepHyp`). A row per §4 target must name the Lean theorem and record "statement matches §4 exactly" (hypotheses and quantifiers), or list every extra hypothesis.
3. **F21 and F22 are not contracts.** "Create, for example, `Template`, `Script`, …" names no clause-to-definition mapping. FS-11 and FS-14 contain at least 20 separately checkable clauses (A0(i)–(v), A1(i)–(iv), A2, A3(a)–(c), A4, A5, A6, T1, T2, `Runs_τ` both modes, both quantifier orders, script placeholders, M-in, M-obs `heads ⊆ V_K`, decoder library and charges).

### 4.2 Per-row verdict

| # | Verdict | Reason / required sharpening |
|---|---|---|
| F1 | **adequate** | Order-freedom is checked by MC-T2c |
| F2 | **needs sharpening** | If the restriction alternative is taken, the row must also pin `<` = bytewise order of the UTF-8 encoding, `len` = byte count, and `cells` from byte length, and list which theorems carry the restriction |
| F3 | **needs sharpening** | Must include `cells_u` for every `u ≥ 1` (FS-12 uses `w_H`), `bitlen(0) = 0`, and the fact rule `cells(h(v̄)) = cells(v̄)` |
| F4 | **adequate** | Obligations named |
| F5 | **adequate** | — |
| F6 | **needs sharpening** | Must require one Lean function for "the unique defining fact or none", a lemma "returns `some f` iff exactly one fact", a list of **every** reader (H2, FS-2.2 typing, MO3, MO5 both branches, MO6, MO7 owner/mode, MO8, MO9, step 1, step 9 fuel), a statement that no other `find?`/`any` over these kinds exists outside 𝒢 and MO8, and a cross-form Inv-UNIQ lemma |
| F7 | **adequate** | — |
| F8 | **needs sharpening** | Add the P9 [Fix] (ill-sorted terms and atoms), `⊥` summands count 0, comparisons on Β₀ values outside `D` |
| F9 | **needs sharpening** | The "prove every core theorem without the check" alternative is uncheckable while FS″ gives ill-sorted code no semantics (P9). After the P9 [Fix], either alternative is checkable |
| F10 | **needs sharpening** | P8 edit; plus require row-by-row lemmas (one per table row) as the MC-T14′(e) evidence |
| F11 | **adequate** | — |
| F12 | **adequate** | — |
| F13 | **adequate** | — |
| F14 | **adequate** | — |
| F15 | **needs sharpening** | Which guards: "installed in this commit **and present in the final `F_ws`**" (a guard installed then removed by MO6, or revoked by MO8, in the same commit is otherwise ambiguous); "no fuel limit" |
| F16 | **adequate** | — |
| F17 | **adequate** | — |
| F18 | **needs sharpening** | FS-7 step 9's bullet "otherwise, if eval is false, c ∈ V" reads as the `g = self` branch only; the trailing sentence says it also covers granted guards within fuel. The row must state the three-way rule (`g ≠ self ∧ E₀ > fuel → B`; else `¬eval → V`) and that 𝒢 ranges over facts of `F` |
| F19 | **adequate** | Include `Z` (a set of triples) in `ResEquiv` |
| F20 | **adequate** | — |
| F21 | **needs sharpening** | Split as in §4.1(3); record `Runs_owner`'s MO6/MO8 reading (P16.4) |
| F22 | **needs sharpening** | Split: S-runs and references; `|ρ|_bits`; `w_ρ`, `w_H` with `c_w`; `size`, `n = min`; `wlive_R`; host charges per executed step including failures; decoder charges; FS-12.9 with A6-w; coop driver commit; nc; induced-run translation order; up-to-veto exclusion (P12). "Annotated reference model" (MC-T16(a)) is an **accepted encoding** of FS-12.1's RAM programs and needs its obligation (or `R_hash`'s `T_R` fixed) |
| F23 | **needs sharpening** | Add `Σ_S`, `ents`, invariants as L₀ sentences, priorities, totality proofs; add rows for `K_map`, `K_blob`, `K_junk`, `K_slowfail`, `R_hash` as edited in §3 |

Adequate: F1, F4, F5, F7, F11, F12, F13, F14, F16, F17, F19, F20 (12). Needs sharpening: F2, F3, F6, F8, F9, F10, F15, F18, F21, F22, F23 (11).

---

## 5. Internal consistency and remaining free choices (task 5)

| # | Clauses | Issue | Fix |
|---|---|---|---|
| P7 | MC-T2b(a), FS-7 "Determinism" vs FS-0 admissibility | **Counterexample.** `σ = (F, Alloc)` with `F ⊇ {REL(h, p, owner, [Ident]), OP(o, p, code), SEAL(h, o), h(z₁)}`, `Alloc = Gen ∪ {h, o}` (so `z₁ ∈ live(F) \ Alloc`). `code`: `W = Rd = {h}`, `N = [{() : ∃x. h(x)}]`, `In_h = {(z_1()) : ∃x. h(x)}`, `Out = [{(x) : h(x)}]`. Choices `[z₁]` and `[z₂]`, both admissible, related by `ζ = (z₁ z₂)`. Run 1: `Δ = ∅`, `outs = [{z₁}]`. Run 2: `Δ⁺ = {h(z₂)}`, `outs = [{z₁, z₂}]`. `ζ·outs₁ = [{z₂}] ≠ outs₂` | Restrict (a) to states with `live(F) ⊆ Alloc` (Inv-ID), which covers every use (MC-T14′(d) is about reachable states) |
| P16.1 | Header | Two status blocks (Q9.7) | Delete the first |
| P16.2 | FS-7 step 9 | Bullet ambiguity (F18) | Rewrite as a three-way rule |
| P16.3 | FS-6 installation check | Guards installed and removed in one commit (F15) | "present in the final `F_ws`" |
| P16.4 | FS-14 `Runs_owner` "no MO3–MO8 naming a head of `V_K`" | MO6 `removeGuard(c)` and MO8 `revoke(g)` name `c`, `g`, not heads, so `p_K` may literally remove its own constraints on `V_K` in owner mode | "…no MO3–MO8 that concerns `V_K` (MO6: `scope(c) ∩ V_K ≠ ∅`; MO8: `H_g ∩ V_K ≠ ∅`)" |
| P16.5 | MC-T9′ | No state quantifier; false in arbitrary states with duplicate `GUARD(c, …)` | "for every reachable state" |
| P16.6 | FS-7 step 2 | Unbounded lists of empty witness relations, size 0 | `malformed` unless exactly `|Wsig|` relations |
| P16.7 | FS-12.9 coop "the induced run is ρ" | Canonical translation renumbers `fresh` and re-chooses paths, changing `|ρ|_bits` | "ρ is taken in canonical form" |
| P14 | MC-T22, MC-T16 | No `τ, κ, ν`; no `∀c_w`; `T_R` of `R_hash` undefined | State them |

No other contradictions found between: FS-2.4 and FS-8 (Inv-UNIQ); MO5/MO7 and Inv-CONSENT/Inv-FROZEN/MC-T8′(f); FS-4.5, MO5 and Inv-STATE; FS-7's step order and FS-9.2; FS-10.4 and MO3–MO8.

**Free choices a validation-time construction could exploit**, after the edits: none in core verdicts that I could find. Before the edits: P8 (fuel verdicts), P9 (evaluation of ill-sorted code in states reached through `Runs_τ` cannot occur, so constructions cannot exploit it; models can), P2 (a construction could choose `K_blob`'s missing parts), P12 (an up-to-veto construction could argue either induced-run reading).

---

## 6. Vacuity check on the visible set

| Structure | Rejected but should be accepted (as written) | Accepted but should be rejected (as written) |
|---|---|---|
| KV map | MC-T12′ transparent (P4); MC-T22(a) grade 1 (P3) | `K_blob` passes `wbits` at `n/log n` (P1; still rejected by A6-w once `W_K` is fixed) |
| Table | — | — |
| Tree | MC-T24 with state constraints (P5) | — |
| Graph | — | — |

Frozen mode is non-vacuous (Q1 closed). The remaining rejections are template or statement errors, not semantic ones.

---

## 7. Attacks that failed (C-4.2 survives)

| Attack | Why it fails | Label |
|---|---|---|
| Undefine via duplicate defining facts | Subjects of defining facts are always freshly minted; Inv-ID, Inv-FRESH | Informal argument |
| Leakage via `veto(B, V)` | Function of readable facts; verdicts invariant under `Z` | Informal argument |
| Q1 variants (own guard, accomplice grant, `p_K` grant after `regc`, seal after `regc`, `tooLarge`/`dead`/`forged` steering) | MO3/MO5/MO7 `regc` rules; `scope ⊆ H`; `Rd ⊆ V_K` | Informal argument |
| Z5 via grantor's writer programs | Grantor's own sealed choice (L-24) | Informal argument |
| FS-9.2 for arbitrary states | Step-by-step derivation (§1.2 Z3), modulo P9 | Informal argument |
| MC-T2c with set-valued labels | Every payload is a set of Idents; no order used | Informal argument |
| MC-T8′(f) | MO5 own branch and MO7 both require `regc` for frozen heads | Informal argument |
| β₂ smuggling | A6-w unchanged | Informal argument |
| R4 Q2 instance | Defined under the new TC step 1 | Informal argument |
| MC-T10c vacuity | Insertion-order listing is accommodated; separation uses allocator order | Informal argument |

---

## 8. Verdict

### 8.1 Verdict

**Not freezable as-is. Freezable after the minimal edits of §8.2**, followed by the §4 proofs on a model whose faithfulness table is sharpened as in §4.2. The two removals (co-scope, sequence numbers) and the unique-or-undefined rule withstand attack. The blocking defects are in theorem statements and templates (P1–P7) and in two one-sentence gaps of the core semantics (P8, P9). P1–P6 would be caught by an honest Lean attempt (the targets are unprovable); P7 would be caught; **P8 and P9 would not** — the model would simply choose.

### 8.2 Minimal edits, clause by clause

**Blocking.**

| Id | Clause | Exact edit |
|---|---|---|
| E-P1 | §4 MC-T16(b2); FS-15 G1c; §1.1 Q4 row | Delete (b2), or replace with "for every `g` with `g(n)·log₂ n / n → 0`, some run of `put`s with pairwise-distinct keys violates `wbits`". G1c: "violates A6-w at every `c` (and `wbits` at every `g = o(n/log n)`)". Record that U-c's `Θ(w_H)`-bit repair is withdrawn because `n` counts 64-bit cells |
| E-P2 | §3.6 `K_blob`; MC-T16(b1) | Add `W_K(θ, σ, (k, v)) := ({ser(put(deser(b), k, v))})` where `b` is the stored blob (empty map if none); `α := deser`; quantify (b1) over every `c` and every `c_w ≥ 1` |
| E-P3 | §3.6 `K_map` (`put`, `remove`) | `Dl_Map := {($1, v) : Map($1, v)}` |
| E-P4 | §3.6 `K_map` | Install during `regc` the transition constraint `∀k v v′. (Map^ins(k, v) ∧ Map^post(k, v′)) → v = v′`, with T2 obligation recorded. MC-T22 states its `τ, κ, ν` |
| E-P5 | §4 MC-T24 | "enforced by state **or transition** constraints (T2)" |
| E-P6 | §4 MC-T22(c) | Run: `N` `put`s with pairwise-distinct keys, then one `remove` of an absent key |
| E-P7 | §4 MC-T2b(a); FS-7 Determinism | "For every state with `live(F) ⊆ Alloc`, …" |
| E-P8 | FS-12.7 TC row, step 2 and step 3 | "…unless `s̄` is ground or is a tuple of distinct variables, **all unbound under `b₁`**, not occurring in `t̄`… In step 3, *bare* means such a tuple." |
| E-P9 | FS-4.3 Undefined terms [Fix, new §1.7 item] | "A Β₀ application whose arguments have the wrong sorts denotes `⊥`. A relational atom whose arity or argument sorts do not match its relation is false. A comparison between different sorts is false." E₀ rows are unchanged (ground terms; `cmp` 0 on `⊥`) |

**Important (in the frozen text, or recorded as limitations).**

| Id | Clause | Edit |
|---|---|---|
| E-P10 | FS-14 graded relation; FS-12.10 | Graded := correctness relation `∧ ∀R ∃K_R ∀A (…)` |
| E-P11 | FS-6 MO5 (under grant) | Add "no `GUARD(·, ·, g, ·) ∈ F_ws`" [Fix], or make fuel per grant; amend FS-10.2(6) and L-41 |
| E-P12 | FS-12.12 | Honest invocations failing with a label outside `⋃λ_o(ℓ) ∪ Λ_w` are not in ρ̂; an `rz`-induced step on a non-`τ` invocation has no return |
| E-P13 | §4 MC-T11 | "Take f whose orbit `t ↦ f^t(0)` is uncomputable"; the route shows the orbit is computable |
| E-P14 | §3; MC-T16; MC-T22 | `Σ_S := ` structures satisfying `Inv_S`; `ents` for `S_tk`, `S_cl`; `Inv_RegF` as L₀ sentences; `≺` any fixed total order; `R_hash`'s `T_R` fixed or annotated references made an accepted encoding |
| E-P15 | §4.0 | Sharpen rows F2, F3, F6, F8, F9, F10, F15, F18, F21, F22, F23 as in §4.2; add rows for every clause in §4.1(1); add a theorem-statement column for every §4 target |

**Minor.** P16.1–P16.7 as in §5.

### 8.3 Faithfulness-table verdict per row

F1 adequate · F2 needs sharpening · F3 needs sharpening · F4 adequate · F5 adequate · F6 needs sharpening · F7 adequate · F8 needs sharpening · F9 needs sharpening · F10 needs sharpening · F11 adequate · F12 adequate · F13 adequate · F14 adequate · F15 needs sharpening · F16 adequate · F17 adequate · F18 needs sharpening · F19 adequate · F20 adequate · F21 needs sharpening · F22 needs sharpening · F23 needs sharpening. **The table as a whole is not signable**: it is incomplete (§4.1(1)) and has no theorem-statement column (§4.1(2)). I will sign a revised table that applies E-P15, once each row reports "matches" against the edited text.

---

## 9. Claim index

| Claim | Label |
|---|---|
| P1 (MC-T16(b2), G1c false), P3 (MC-T22(a), (b)-coop false), P4 (MC-T12′ false), P5 (MC-T24 false as stated), P6 (MC-T22(c) false as stated), P7 (MC-T2b(a) false), P10 (graded vacuous at `𝓡 = ∅`), P11 (fuel does not bound grantee exposure), P13 (Th-NV route) | Counterexample |
| P2, P8, P9, P12, P14, P16 | Counterexample (under-specification) |
| P15, §2.1–2.4, §2.6, §7, the per-row table verdicts | Informal argument |
| No new citation | — |
