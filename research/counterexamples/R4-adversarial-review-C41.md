# R4: Adversarial review of candidate C-4.1

**Role:** adversarial review agent (round 4). **Date:** 2026-12-10.
**Target:** `foundations/candidates/C-4.1.md`: the §1 change log, FS′ (FS-0 to FS-15), §8′, §9′. "FS-7 step 9" and similar refer to that file.
**Also read:** `research/counterexamples/R3-adversarial-review-C4.md` (R3, Z1–Z17, B1–B9, I1–I6, N1–N4), `research/findings/F-006-c4-freeze-theorems.md` (F-006), R2 §Y3/§Y7/§Y10, `validation/PROTOCOL.md` (frozen-core rules). I also read the header of `formal/lean/Quintessence/C41/Logic.lean`, read-only, because another agent is writing it right now (§6.3).
**Not read:** `quintessence-sealed`.
**Isolation:** the only named data models are the visible set: KV map, relation/table, rooted ordered labelled tree, directed labelled graph. Everything else is a toy instance built for the attack.
**Aim:** to invalidate C-4.1. Where an attack fails, this file says so (§7).

**Labels** (`research/methodology.md` §1):
- **Counterexample:** a concrete instance that refutes a clause or a target as written.
- **Counterexample (under-specification):** the clause does not fix a value, so a model has to choose one.
- **Informal argument**, **Hypothesis**, **Unresolved:** as in the methodology.

Citations that are not VERIFIED in `research/prior-art/` are marked UNVERIFIED, with a confidence.

---

## 0. Scoreboard

| # | Attack | Target | Result | Label | Severity |
|---|---|---|---|---|---|
| **Q1** | Co-scope back door: the owner vetoes its own frozen heads after `regc` | FS-6 MO5/MO7 (new I1 text), FS-7 step 9, FS-10.2(2,6), FS-10.4, FS-14 A0(v)/A3 | **No S with a state-changing operation is accommodated in frozen mode**, at any κ, ν or Γ. MC-T12′, T13, T20, T22, T23 and T24 are false. The hole was introduced by the I1 edit | Counterexample | **Blocking** |
| **Q2** | E₀ is still not total: TC over a formula with other unbound free variables; queries whose output variables are not free in φ | FS-12.7 (TC row, `costQ`) | A fuel verdict (`budget(c)`) is undefined for, e.g., `∃l. [TC_{x,y} Edge^post(x,l,y)](u,u)` | Counterexample (under-specification) | **Blocking** (TC part); Important (`costQ`) |
| **Q3** | Failed honest steps are never charged | FS-12.9 (χ = coop and nc), FS-12.12 | A failing branch may cost `|D|^k`, and grade 1 still holds. The coop definition contradicts S-runs that contain failures | Counterexample | **Blocking** for the cost model |
| **Q4** | The blob target is false as stated, because `w_H ≥ log₂ n` | §8′ MC-T16(b), FS-15 G1c | `K_blob` meets the `wbits` inequality at `g(n) = n/log n`, which is `o(n)` | Counterexample (to a blocking target) | **Blocking** (restate) |
| Q5 | Z5 laundering comes back through the owner-mode read sets of frozen co-scope writers | MO7, FS-10.2(6), Inv-COSCOPE rationale | The consent is to fixed code, and that code still dispatches on data the grantee writes | Counterexample (to the I1 rationale) | Important |
| Q6 | The quantifier order of graded A is self-contradictory | FS-14 Definition vs A6 vs FS-12.10 | "∃K … A6: for every R, the K chosen for R". ∃K∀R and ∀R∃K both fit the text | Counterexample (under-specification) | Important |
| Q7 | The visible-set theorem subjects are not well-formed S under FS-13 | §8′ MC-T12′, T20, T23, T24 | `get` returns "value or none" (no option type; `single` gives `⊥_dec`). `label`, `parent` and `children` are partial on absent nodes, the root, or K's head Idents. Failure priority is unstated | Counterexample (under-specification) | Important |
| Q8 | The read-state witness term `β₂·‖F|Rd‖` (R2-Y3 smuggling) | FS-5.1, FS-7 step 3, B1 rationale, G4 | **No smuggling** (A6-w is unchanged). But B1's stated reason for β₂ does not hold: the `move` cycle check needs no witness, and a path witness breaks A6-w at every grade | Informal argument | Non-blocking |
| Q9 | Remaining free choices | FS-12.2 (`fresh` on the host side in coop), M-op "retry", FS-12.3 "[Fix: any linear-size encoding]", T1's `V_S`/`E`, `n_{t̂}` indexing, `β = (0,0,0)` | Each is a choice a model or construction makes for itself | Counterexample (under-specification) | Minor |
| Q10 | Th-NV proof route | §8′ MC-T11 "templates … encodable as naturals" | False: α, `rz` and `W_K` are arbitrary functions. The theorem survives by another route (§3.10) | Informal argument | Non-blocking |
| Z1–Z17, F-006 | Re-attempted | §1 | All closed except Z5, which is relocated (Q5). The I1 fix opens Q1 | — | — |

**Verdict (§8): not freezable as-is.** It is **freezable after the minimal edits in §8.2**: four blocking edits and three important ones, followed by the §8′ proofs, which are still outstanding. §8′ by itself does not justify the freeze. It would catch Q1 and Q4, because those targets would be unprovable. It would not catch Q2, Q3, Q6 or Q7, because the model would simply have to choose (§6).

---

## 1. Change-log verification (task 1)

"Fixed" means that the stated clause change removes the attack under FS′ as written. "Relocated" means that the same harm returns through another clause.

### 1.1 B1–B9

| Id | Applied where claimed? | Attack fixed? | Notes |
|---|---|---|---|
| B1 | Yes: FS-1.4, FS-5.1, FS-7 steps 2–3; no `w` in core semantics | **Fixed.** Z1(a): arguments are uncapped. Z1(b): `cells₆₄` is a function of the value | The rationale for β₂ is weak (Q8). The trap `‖()‖ = 1` means `β = (0,0,0)` rejects every invocation (Q9). Harmless but unstated |
| B2 | Yes: FS-13, FS-14 A1(iv), A3, L-29 | **Fixed.** `removeVertex(x)` with x allocated and absent reaches the guard. With x unallocated, the argument is outside A | MC-T20's "including K's own head Idents" check is the right test |
| B3 | Yes: FS-5.2(1), FS-7 step 8, FS-9.2(a)–(g) | **Fixed.** I re-derived FS-9.2 step by step (§3.11) and found no further channel | — |
| B4 | Yes: FS-4.5, MO5 | **Fixed.** Z4's `c₁` contains `invoked`, so it is not a state constraint | Q1 also works with a *state*-kind grant, so B4 does not help there |
| B5 | Yes: FS-2.3, H1/H2 | **Fixed.** F-006's `inv_id_false` (C ∋ 99 unregistered) fails H2. `nores_false` fails H1 | — |
| B6 | Yes: FS-6 placeholders, FS-11.1, FS-14 ∃K∀A | **Fixed** (§3.12): Z7's ranking step cannot be scripted, and a ranking program fails A2/A4, because `p_K` is adversarial in `Runs_frozen` | That argument needs `p_K`'s commits to be in the run class. They are, and they are also what Q1 exploits |
| B7 | Yes: FS-3 `GUARD(…, n, …)`, MO5, FS-7; `sealed`/`dead` carry sets | **Fixed.** `n` is in F, so Z8's two histories reach different `F` | `n` is reused after the top guard is removed. That is harmless (Inv-ORDER holds) |
| B8 | Mostly: FS-4.3, FS-12.6, FS-12.7 | Z9 items (1)–(7) are each fixed | **Not total** (Q2): TC with other free variables, and `costQ` with output-only variables |
| B9 | Yes: FS-12.1, 12.2, 12.5, M-out | **Fixed** for naming and output form | Host-side `fresh(k)` in coop runs is unspecified (Q9) |

### 1.2 I1–I6, N1–N4

| Id | Fixed? | Notes |
|---|---|---|
| **I1** | **Z5 relocated (Q5), and a new blocking hole (Q1).** MO7 now *requires* co-scope heads to be frozen, owned by the grantee, and outside `regc`. Those are exactly the conditions that let the owner of a frozen extension attach vetoes to it after `regc`. C-4's rule (owner-mode, or registered in this commit) blocked that | See §3.1 and §3.5 |
| I2 | Fixed. Z10's `E′ = 2·E₀` is not a conservative upgrade | — |
| I3 | Fixed. Z11a's self-inflation is bounded by `n^R` | — |
| I4 | Fixed as a limitation (L-14) | Q4 is a consequence of it |
| I5 | Fixed for the K_junk instance | Q3: failures are outside both run classes |
| I6 | Fixed (G4 narrowed) | Every G4 row is "frozen, strict", so Q1 empties G4 until Q1 is repaired |
| N1–N4 | Fixed as prose and limitations | N1 is the channel Q5 uses |

### 1.3 F-006 items

| Item | Under FS′ | Status |
|---|---|---|
| `inv_id_false`, `minted_in_state`, `nores_false` | The meta-commit fails H2 (an unregistered C member) or H1 (a dead Ident) | Fixed |
| `nores_meta_false` | Inv-NORES excludes `Gen` | Fixed |
| `inv_state_false` | R-DOM: `invoked` is not in D unless it is mentioned, and a state constraint cannot mention it | Fixed |
| `dep_false` | `dead` is per-Rd. Tag's `Rd = ∅` means the insert of `i` fails `dead` in both states | Fixed. Both states now give `dead({12})` |
| T15 argument | `E′ = E₀` on L₀ | Fixed |
| U-1 … U-11, U-L1, U-L2 | Each one is mapped in §1.5 of C-4.1. I checked U-5 (meta-commits evaluate nothing but installation checks), U-7 and U-8 | Fixed. U-L2 is fixed except for Q2 |

---

## 2. Re-attempting Z1–Z17 (task 1, continued)

| Z | Re-attempt under FS′ | Outcome |
|---|---|---|
| Z1 | `put(k, v)` with `‖v‖ = 10⁶`: there is no cap on arguments. Witness `∅`: `‖()‖ = 1 ≤ β₀` if `β₀ ≥ 1` | Closed |
| Z2 | `removeVertex(x)` for x = K's `Vtx` head Ident, a program Ident, or a grant Ident. All of them are in `Alloc`, so the call passes `forged`, and the guard `Vtx($1)` fails → `fail(absent)` | Closed |
| Z3.1 | Tag with `Rd = ∅`: an argument insert always fails `dead`, independently of `Pin` | Closed (and the construction is rejected outright, see L-34) |
| Z3.2 | `W ⊆ Rd` makes `Log` part of `dep` | Closed |
| Z3.3 | Foreign `SEAL(Log, o)` is in FS-9.2(d) and in the corollary | Closed (listed) |
| Z3.4 | `Alloc ∩ idents` is in FS-9.2(f) | Closed (listed) |
| Z4 | `c₁` is not a state constraint, so MO5 rejects it under a state grant | Closed. But see Q1 for a state-kind route to the same freeze |
| Z5 | R3's run: MO7 rejects owner-mode `Flag` | Closed literally. **Relocated** (Q5) |
| Z6 | `installOp` with a constant that is dead or unallocated fails H1 | Closed |
| Z7 | The ranking cannot be scripted. A ranking program accepts a reversed ranking from `p_K`, which is adversarial, and A4 then fails | Closed |
| Z8 | `n` is stored in F | Closed |
| Z9 | Items 1–7 are addressed | **Residual gaps** (Q2) |
| Z10 | Excluded by FS-4.6(ii) | Closed |
| Z11a–e | `n_t = min`; references; canonical form; L-14; nc | Closed. Q3 and Q4 are residues |
| Z12 | G4 narrowed | Closed (but G4 is empty under Q1) |
| Z13–Z16 | Prose and limitations | Closed |
| Z17 | §8′ added targets | Partly. See §6 |

---

## 3. Attacks on the new mechanisms (tasks 2 and 3)

### Q1. Co-scope back door: frozen mode is vacuous [Counterexample, blocking]

**Text.**
- MO7 `grant(b, H, C, …)` by p is authorised iff:
  - `b ≠ p`;
  - every `h ∈ H` is owned by p (owner-mode, or in `regc_ws`);
  - **every `h ∈ C` has `owner(h) = b`, `mode(h) = frozen` and `h ∉ regc_ws`**.

  No condition requires `H ≠ ∅`.
- MO5 under a grant: `GRANT(g, a, p, H, C, …) ∈ F_ws`, and `scope(c) ⊆ H ∪ C`.
- FS-7 step 9: *every* present guard whose scope meets the effective delta is evaluated.
- `Runs_frozen` contains every admitted commit by every principal, `p_K` included.
- A0(v) and A3(c) look only at grants whose **H** meets `V_K`.

**Instance (S_KV, any frozen K; the shape is the same for every S).** Let `K_map` be MC-T12′'s template, with frozen `V_K = {Map}`, owner `p_K`. Let `a ≠ p_K` be any principal: a second key the owner holds, or any accomplice. From `σ₀`:
1. `a` commits `[grant(b := p_K, H := ∅, C := {Map}, kind := transition, b₀ := 10, b₁ := 0, rev := false)]`.
   - `b ≠ a`.
   - H is empty.
   - `Map` is owned by `p_K`, is frozen, and was registered by the script, so it is not in this commit's `regc_ws`.
   - H2 holds.

   The commit is admitted and mints `g`.
2. `p_K` commits `[installGuard(c := ¬∃k:Str ∃v:Str. Map^ins(k, v), g)]`.
   - `scope(c) = {Map} ⊆ H ∪ C`.
   - The installation check uses `Map^ins ↦ ∅`, so c holds. The commit is admitted.
3. An honest `put("a", "1")` on a state where `"a"` is unmapped has `Δ⁺ = {Map("a","1")}`, which meets `scope(c)`.
   - `fuel = 10`.
   - `E₀^{64}(c) = 1 (¬) + 1 (∃k) + 1 (∃v) + (1 + |M|) = 5 ≤ 10`, where the atom has no ground positions and `M` is the one inserted tuple.
   - `eval(c) = false`, so the result is `violation(c)`.

`put` always succeeds in S_KV, so **A3(a) fails** at a K-reachable state. A3(c) does not save it, even with `ν = up-to-veto`, because it admits vetoes only "for c under a grant whose **H** meets `V_K`", and here `H = ∅`.

**Generalisation.** For any template K and any S, let
`c_all := ⋀_{h ∈ V_K} (¬∃x̄. h^ins(x̄) ∧ ¬∃x̄. h^del(x̄))`.
- By A1(i), every S-step that changes the abstract state changes `F|V_K`, so `c_all` vetoes it.
- A state-kind variant also works: install `#x̄.h^post(x̄) ≤ N₀` with `N₀` the current count. That is a state constraint (FS-4.5), so B4 does not block it.

So, for every S that has a K-reachable success outcome with `s′ ≠ s`, `¬A^{frozen, κ, ν}(F₄.₁, M, Γ, S)` holds for every κ, ν and Γ. This refutes, as written:
- MC-T12′, T13, T20, T22(a), T23 and T24 (all frozen);
- every G4 row;
- FS-10.2(2) ("P_K … fixed forever against every principal including `p_K`", read as fixing behaviour on `V_K`'s own data);
- FS-10.2(6) ("a foreign constraint on `V_K` exists only under a grant K issued");
- the FS-10.4 cell "Owner (frozen) / Constraints on `V_K`: —".

Inv-CONSENT and Inv-COSCOPE remain *literally* true. That is why the core targets (MC-T8′) cannot detect this, while every accommodation target would be unprovable.

**Owner mode is unaffected:**
- MO7 rejects owner-mode C heads;
- `Runs_owner` forbids `p_K`'s MO5 naming `V_K`.

So the hole removes exactly the strongest trust mode.

**Cause.** C-4 required co-scope heads to be owner-mode, or registered in the same commit. Z5 showed that this leaks consent. I1 inverted it to "frozen and registered earlier", which is exactly the condition that lets the owner of a frozen extension acquire new vetoes on it.

**Minimal edit (E-Q1).**
- **FS-7 step 9.** Replace the definition of 𝒢 with
  `𝒢 := {GUARD(c, q, self, n, κ) : scope(c) ∩ heads(Δ) ≠ ∅} ∪ {GUARD(c, q, g, n, κ) : g ≠ self, GRANT(g, ·, ·, H, …) ∈ F, scope(c) ∩ H ∩ heads(Δ) ≠ ∅}`.

  Co-scope heads are read-only context. They never trigger a granted guard. Set `δ_c := |(Δ⁻ ∪ Δ⁺)|(scope(c) ∩ H_g)|`.
- **MO5 (under grant).** Add `scope(c) ∩ H ≠ ∅`. Also add "if `kind = state`, then `scope(c) ⊆ H`". Without that, a state constraint that reads `C^post` could be falsified by an unchecked change to C, and Inv-STATE / MC-T21(c) would become false.
- **FS-9.2.** It may keep its current, larger 𝒢_W: the theorem's hypothesis only becomes stronger than needed, so it stays true.
- **FS-10.2(6), FS-10.4.** Add: "a granted guard is evaluated only on commits whose delta meets its grant's H".
- **§8′.** Add **MC-T8′(f)**: for frozen `h` after `regc(h)`, every guard that step 9 evaluates on a commit whose delta is contained in `F|{h}`'s heads either is an own guard fixed at `regc(h)`, or is under a grant g with `h ∈ H_g`. Add the concrete check that Q1's three-step run admits step 3.

### Q2. E₀ is not total: TC with extra free variables, and query output variables [Counterexample (under-specification); TC part blocking]

**TC.**
- FS-12.7's TC row enumerates the unbound variables of `s̄` and `t̄` only. It then defines `fx(ā) := 1 + E(φ, b ∪ {x̄ := ā})` and the path lengths `lev` and `d⁺` over "the" edge relation `φ(ā, ā′)`.
- If φ has a free variable `z ∉ x̄ ∪ ȳ` that is unbound in b, that relation is not determined. It differs for each value of z, and `Reach⁺` is undefined.
- Rule (E) does not enumerate: `E(∃z.ψ, b) = 1 + E(ψ, b)`, with z unbound in ψ. So z is unbound exactly in the commonest labelled-graph idiom.

*Instance.* A grantee's constraint on the visible graph, "no single-label cycle":

  `c := ¬∃u:Ident ∃l:Str. [TC_{x,y} Edge^post(x, l, y)](u, u)`.

Trace the binding down to the TC atom:
- `¬` enumerates `U_φ(∅) = ∅`;
- the two applications of (E) leave both u and l unbound;
- the TC row enumerates `s̄ = t̄ = (u)`, because u occurs on both sides, so u becomes bound;
- l is still unbound. The value of `E₀^{64}(c)`, and therefore whether the commit returns `budget(c)` (a core verdict), is not defined.

The IFP row says "enumerate the unbound free variables of φ other than x̄". The TC row lacks the same sentence. The in-progress Lean model (`C41/Logic.lean`) sidesteps the question by charging every TC as `|D|^{2k}` total-binding enumeration. That is exactly the kind of de facto choice R3 §6 warns about.

**`costQ`.** A query `(x̄, ū, φ)` requires only `fv(φ) ⊆ x̄`. If `x ∈ x̄ \ fv(φ)`, the semantics enumerates x over `D_s`, but `costQ = 1 + E(φ, ∅) + Σ_{b ∈ gen(φ, ∅)} (1 + Σ tc(uᵢ, b))` neither enumerates it nor defines `tc` on the unbound output term.
- *Instance:* `{(x) : $1 = $1}` returns all of `D_s`, of size up to `|D|`, at an undefined or O(1) charge.
- This affects `work_H` and `obs_H` (the grades), but not fuel, because fuel is charged only on sentences.

**Minimal edit (E-Q2).**
- TC row: prefix "Enumerate the unbound free variables of φ other than x̄, ȳ: `Σ_a(…)`", as the IFP row does.
- `costQ`: sum over `b ∈ gen(φ, ∅)` and `a ∈ Enum(x̄ \ fv(φ))`.
- Add MC-T14′(e): `E₀^u` is a total function on every well-formed formula and binding, defined by structural recursion that matches the FS-12.7 table. This needs M11 to be applied (§6.3).

### Q3. Failed honest steps are never charged [Counterexample, blocking for the cost model]

**Text.**
- FS-12.12: "A host run is a sequence of **admitted** commits."
- `Runs_τ`: sequences of admitted commits.
- FS-12.9, coop: "the host runs that consist only of honest steps of an S-run ρ … Then `t̂ = t`."
- An S-run may contain steps that fail in S (FS-12.2 restricts the arguments in no way). A3(b) makes the honest invocation fail, so it is not admitted.

Under the text, then, there are two possibilities:
- (i) an S-run with a failing step has **no** coop host run, so it is vacuously satisfied; or
- (ii) failing steps are silently dropped.

Either way, a failing step's `work_H`, `obs_H` and `wit_H` are never charged, in either mode. The same holds for honest observer calls, which are not commits but appear in the induced run.

**Instance (K_slowfail for S_KV).** Take `K_map` and change `remove(k)`'s single guard to

  `γ := ¬(¬∃v. Map($1, v) ∧ ¬ψ)`, with `ψ := ∃x₁…x₆:Str. (x₁ = x₁ ∧ … ∧ x₆ = x₆ ∧ x₁ < x₁)`, which is false.

- If the key is present, `¬∃v.Map($1,v)` is false, so by (C) ψ is never charged. The guard costs O(1) and passes.
- If the key is absent, (C) charges `E(¬ψ)`, which is at least `|D_Str|⁶`. The guard is then false, and the result is `fail(absent)`.

A0–A5 hold. Under both χ = nc and χ = coop, `K_slowfail` meets MC-T22(a)'s grade 1, even though one S-operation costs `Θ(n⁶)`. R3 counted Z2's absent-entity operations as reasonable S behaviour, and **failure paths are where tree `move`'s cycle check, the table's `dup` check and the graph's `absent` checks run**. So grade claims say nothing about them.

**Minimal edit (E-Q3).**
- FS-12.12: a host run is a sequence of *attempted* commits. A failed commit leaves the state unchanged.
- An honest step may fail. Its charges are those of FS-12.6, up to the failing check (`work_H` counts the evaluated guards and constraints; `wbits_H = 0`).
- The induced S-run includes `(o, arg)` for every honest failed invocation of `τ(o)[θ]`. R runs it and pays its own failure cost.
- Coop: "the honest steps of ρ, admitted or failed".
- Add MC-T22(c): K_slowfail fails grade 1 for both χ.

### Q4. MC-T16(b) and G1c are false as stated [Counterexample to a blocking target]

**Text.** MC-T16(b): for `K_blob` (one `Str` column holding a serialisation of the map, rewritten on every `put`) and `R_hash` (`wlive = O(1 + cells(v))`), "for every c and every g with `g(n)/n → 0`, some run of `put`s … violates the `wbits` inequality".

**Computation.** Take runs of N `put`s with constant-size k and v, and let `m ≤ N` be the number of entries.
- `n = Θ(m)` on both sides (FS-12.4, with 64-bit cells per value).
- The blob has `L = Θ(m)` bytes.
- `wbits_H = cells_{w_H}(blob) + 2·2 = 1 + ⌊8L/w_H⌋ + 4`.

By FS-12.3, `w_H = c_w·⌈log₂(2 + |ρ|_bits + T_R)⌉ ≥ log₂ N ≥ log₂ m`. So `wbits_H ≤ C·m/log₂ m ≤ c·g(n)·(wlive_R + 1)` with `g(n) := n/log₂(n + 2)`, which is `o(n)`, on **every** run.

The target is false, so it would be unprovable, and G1c ("fails `wbits` at every `g = o(n)`") is false.

**What is true [Informal argument].**
- **A6-w kills `K_blob` at every grade.** Β₀ cannot build a new `Str` (L-12, Z16), so the rewritten blob must arrive as a witness. Then `wit_H ≈ m/log m`, while A6-w allows only `c·(cells(ā) + wlive_R + 1) = O(1)`, with no `g` factor.
- The `wbits` failure holds for `g = o(n/log n)`.

**Minimal edit (E-Q4).** Restate MC-T16(b) and G1c either as "A6-w fails at every c", or as "`wbits` fails for every g with `g(n)·log n / n → 0`".

### Q5. Z5 relocated: the co-scope writers' behaviour is steered through their owner-mode read sets [Counterexample to the I1 rationale, important]

I1's rationale: "its writer set is final (Inv-FROZEN) when the grantor issues the grant", so consent is to fixed code. N1 says that frozen code does not mean frozen behaviour.

**Instance.** The grantee b registers frozen `Flag` and owner-mode `Ctrl`. During `Flag`'s `regc`, b seals `setFlag` into `Flag`:
- `Rd = {Flag, Ctrl}`, `W = {Flag}`;
- guard `∃x. Ctrl(x)`;
- `In_Flag = {(1)}`.

b also seals a `setCtrl` program into `Ctrl`, guarded by `principal = b`.

Later, A grants b `H = V_A`, `C = {Flag}`, irrevocable. A inspects `setFlag`, sees that `Ctrl` is empty, and concludes that nobody can set `Flag`.

b installs `c := (∃x.Flag(x)) → ¬∃x̄. Node^ins(x̄)`. This passes, and with E-Q1 it is triggered only through H. Later b runs `setCtrl`, then `setFlag`. Now `V_A` is permanently closed to insertions.

FS-10.2(6) ("steered only by the invokers of the writer programs of `H_g ∪ C_g`") is literally true, because b invokes `setFlag`. But A could not have known *who would be able to* invoke it successfully. That is R3 Z5's harm, through N1's channel.

**Minimal edit (E-Q5)**, either of:
- (a) MO7: every `h ∈ C` must be **co-closed** at grant time. Define `CC := {h frozen : ∀o. SEAL(h, o) ∈ F ⇒ Rd(o) ⊆ CC, and every own guard on h has scope ⊆ CC}`, taking the greatest fixpoint. This is decidable at grant time, and it is permanent, because frozen seals, own guards and `Rd` are all immutable.
- (b) Prose only: FS-10.2(6) adds "and by whoever writes `Rd` of those writer programs". Add an L-row.

Option (a) is cheaper than it looks, and it is what I1's rationale assumes.

### Q6. The quantifier order of graded A is self-contradictory [Counterexample (under-specification), important]

- FS-14 Definition: "there exists a template K … such that for every allocator A … A0–A6 hold".
- A6: "For every `R ∈ 𝓡(S)`, **the K chosen for R** meets FS-12.9".
- FS-12.10: "∀R ∃K_R".

The Definition fixes one K before R. A6 speaks as though K depends on R. A Lean model has to pick one of:
- `∃K ∀R` (much stronger: one construction against every reference);
- `∀R ∃K ∀A` (C-4's stated intent).

§8′ does not settle it. MC-T22(a) and MC-T16 each fix a single R, so both readings agree on them.

**Edit (E-Q6).** Write graded A as: `A_{g,μ,χ}` iff `∀R ∈ 𝓡(S) ∃K_R` (template) `∀` allocator A: the script succeeds, A0–A5 hold, and FS-12.9 holds against R. Keep the correctness relation as `∃K ∀A`.

### Q7. The theorem subjects are not well-formed specifications [Counterexample (under-specification), important]

FS-13 requires that:
- observers are **total** functions into `Out`, which is built from entities, values, tuples, sets, sequences and maps (it has **no** option or sum type);
- failure is deterministic, with one label;
- λ_o maps labels to disjoint sets.

A4 and A3 quantify over **every** allocated argument, including K's own head Idents (B2).

- **MC-T12′:** `get(k)` returns "value or none". "None" is not in `Out`. With `Out = Str`, the `single` decoder gives `⊥_dec` on an empty result, and `⊥_dec` "equals no S-output". So A4 fails for unmapped keys unless `get` returns a set of at most one element.
- **MC-T20:** `label(v)` for `v ∉ V` (for example, v = the `Vtx` head Ident) is undefined.
- **MC-T24:** `parent(root)`, and `parent`, `label` and `children` of an absent x, are undefined.
- **MC-T24:** `move(x, p, i)` with x the root and p absent: is the label `isRoot` or `absent`? Likewise `insertChild` with p absent and i out of range, and `deleteLeaf` of an absent x.
- **MC-T23:** `lookup(key)`'s return type is not stated (a row, a value, or a set).

Each of these forces the Lean author to choose, and the choice decides which guards K needs.

**Edit (E-Q7):**
- every observer returns a set (or the empty sequence) for absent or root arguments;
- `get`, `label`, `parent` and `lookup` return sets of size at most 1;
- fixed priorities: `move`: `absent > isRoot > cycle > badPos`; `insertChild`: `absent > badPos`; `deleteLeaf`: `absent > isRoot > notLeaf`.

### Q8. The read-state witness term: no smuggling, but a weak rationale [Informal argument, non-blocking]

- **R2-Y3 under grades.** A6-w (`wit_H ≤ c·(cells(ā) + wlive_R + 1)`, with no `g` factor) is unchanged. A DP-table witness of size T needs `wlive_R = Ω(T)`, and the R★ that frees its table has none. The β₂ term never enters a graded inequality. **The attack fails.**
- **Under χ = nc.** Adversarial witnesses of size up to `β₂·‖F|Rd‖` can be stored by a K that copies them, and `F|V_K` can grow geometrically. That is K_junk's mechanism, and nc charges its effect on honest steps (MC-T22(b)). The attack fails.
- **Correctness-only relation.** `W_K` is an arbitrary function, and L₀ deltas already grow state polynomially per step (R2 Y4, conceded as G2). β₂ adds no new admitted S [Informal argument].
- **B1's rationale.**
  - `move`'s cycle check is witness-free: `¬[TC_{a,b} Parent(a,b)](p, x) ∧ p ≠ x` costs `O(depth)` (TC both-ground row).
  - A path witness of `depth` Idents violates A6-w at every grade against a pointer reference with `wlive = O(1)`, and against `ref-ETT` with `wlive = O(log n)`.

  So β₂ is needed only by correctness-only constructions that choose to use path witnesses. Its cost is a new core verdict (`tooLarge`) that depends on `‖F|Rd‖`, which is listed in `dep`, so FS-9.2 holds.

  G4's "tree `move` at `depth/log n` against `ref-ETT`" is an [Exp] transfer from C-3. If that construction used a path witness, it fails A6-w under FS-12.9 [Hypothesis: C-3's `move` used one; not checked here].
- **Recommendation.** Keep β₂ (harmless), and correct B1's justification. Add to L-27: "path witnesses violate A6-w".

### Q9. Remaining free choices (frozen-core rule) [Counterexample (under-specification), minor]

1. **Coop `fresh(k)` on the host side.** FS-12.12 defines it for induced runs only. For a given coop ρ, the host must pick an Ident. If it is unallocated, the step is `forged` and outside A. If it is allocated, which one? A head Ident, a program Ident, and so on. Fix: the host resolves `fresh(k)` to an Ident minted for the run driver by a dedicated driver commit, charged to nobody.
2. **M-op's "retry on labels that the specification maps to retry".** No such map exists in FS-13 or FS-14. Delete the clause, or define it.
3. **FS-12.3 "[Fix: any linear-size encoding]".** This is not a fixed choice. It is harmless up to constants, but under §0.1 it should be either a [Fix] or a parameter.
4. **T1's `V_S` and the entity head `E`.** For entity-free S_KV, is `E` an extra empty head, and is it in `V_S`? That matters for "strictly transparent: `V_K = V_S`".
5. **`n_{t̂}` under nc** mixes host-step and induced-step indices. **"at some path"** in FS-12.12 does not say which path. The FS-12.12 order of rules (`ret` before `init`) is implicit.
6. **`β = (0,0,0)`** makes every invocation `tooLarge`, because `‖()‖ = 1`. State it, or define `‖w‖` without the tuple header.
7. **Two "Status" blockquotes** at the top of C-4.1 give different freeze conditions. Keep the second.

### Q10. Th-NV proof route [Informal argument, non-blocking]

MC-T11's route, "templates, Γ and decoders are encodable as naturals", does not work: α, `rz` and `W_K` are arbitrary functions, so there are uncountably many Ks.

The theorem still holds [Informal argument]:
- By A4, `get` decodes v from `F|V_K` through a finite query and decoder.
- By A2 (against `p_K` and any witness), the guard of `τ(step)` must reject every witness that would store a value other than `f(v)`.
- By A3(a), some witness is accepted.

So `{(v, f(v))}` is the projection of a decidable relation, hence r.e., and f is computable. Any uncomputable f is therefore not accommodated. **Edit:** restate the route accordingly.

### 3.11 FS-9.2 re-derivation (attack failed)

I walked FS-7 steps 1–10 under hypotheses (a)–(g):
- step 1 uses (a);
- step 2 is syntactic;
- step 3 uses `Rd ⊆ dep`;
- step 4 uses (f);
- steps 5–6 use `F|Rd` and (g);
- step 7 uses `del`/`ins ⊆ facts of W ⊆ Rd` and (d);
- step 8 uses `live_Rd`;
- step 9 uses `heads(Δ) ⊆ W ⇒ 𝒢 ⊆ 𝒢_W`, (b), (c), and `refs(code_c) ⊆ scope ⊆ dep`;
- step 10 uses `F′|Rd`.

E₀ depends only on `(φ, S|refs, mvals)`. **I found no counterexample to MC-T6′.** It still holds after E-Q1, because the hypothesis then quantifies over a superset.

### 3.12 Templates, ∃K∀A, and core equivariance (attack failed)

- The script has no inputs, so any adaptivity must live in `W_K`, `α` or `rz`. Those are constrained by A2 and A4 on every K-reachable state, and `p_K`'s arbitrary invocations are in the run class.
- Core equivariance (MC-T2c) needs every core rule to be order-free. Sequence numbers are in ℕ but are not Idents. Set-valued labels are renaming-invariant. `Str` and `Int` orders act on values only. I found no rule that uses the order of Idents.
- Γ-provided ordered pools defeat Th-G only for bounded-entity S, which FS-15 G1b states.

### 3.13 Index charge and storage (attack failed, with a note)

The actual maintenance cost is `Σ_{P ⊆ cols} (1 + cells(f|P)) ≈ 2^a + 2^{a−1}·cells(f)`. The charge is `2^a + cells(f)`. The ratio is at most `2^{a−1}`, which is constant per head, so it is absorbed into Hyp-E's constant, and likewise for `space_H`.

A head of arity 40 costs `2^40` per fact by definition (L-26). That is honest, but it makes the cost of every wide relation in a validation challenge prohibitive. [Informal argument]: record in L-26 that relations of arity above about 8 must be split into binary heads.

### 3.14 nc default (attack partly succeeded: Q3)

Under nc, the adversary cannot add guards on frozen strict `V_K` (except through Q1), cannot shrink `Rd` except through K's programs, and its own commits are uncharged by design (L-37). The defects are Q3 (failures) and Q9.1/Q9.5.

---

## 4. Internal consistency (task 3)

| # | Clauses | Contradiction | Fixed by |
|---|---|---|---|
| C1 | FS-10.4 "Owner (frozen): Constraints on `V_K`: —" and FS-10.2(6) vs MO7 + MO5 | The owner *can* add constraints on frozen `V_K` after `regc` (Q1) | E-Q1 |
| C2 | FS-14 Definition (∃K … A6) vs A6 ("the K chosen for R") vs FS-12.10 | Quantifier order (Q6) | E-Q6 |
| C3 | FS-12.9 coop ("honest steps of an S-run", `t̂ = t`) vs FS-12.12 (admitted commits only) vs FS-12.2 (S-runs include failing ops) | Failing steps (Q3) | E-Q3 |
| C4 | FS-13 (total observers, `Out` without option) vs MC-T12′/T20/T24 statements | Q7 | E-Q7 |
| C5 | MC-T16(b), G1c vs FS-12.3 word size | Q4 | E-Q4 |
| C6 | B1 rationale ("admits `move` path witnesses") vs A6-w | Q8 | prose |
| C7 | MC-T11 route vs FS-14 (α, `rz` and `W_K` arbitrary) | Q10 | prose |
| C8 | Two status blocks | cosmetic | delete one |

No other contradictions were found:
- between FS-2.3, H1 and Inv-NORES;
- between FS-4.5, MO5 and Inv-STATE (with E-Q1's `kind = state ⇒ scope ⊆ H`);
- between FS-7's step order and FS-9.2.

---

## 5. Vacuity in both directions, on the visible set (task 4)

| Structure | Rejected but should be accepted | Accepted but should be rejected |
|---|---|---|
| KV map (MC-T12′, T16, T22) | **All frozen accommodations** (Q1). `get` on an unmapped key has no decodable "none" (Q7) | A `remove` whose failure path costs `|D|⁶` at "grade 1" (Q3). `K_blob` passes the `wbits` clause at `g = n/log n` (Q4; still rejected by A6-w) |
| Relation/table (MC-T23) | All frozen (Q1). `lookup` is untyped (Q7) | A `dup` check costed for free on failing `insert` (Q3) |
| Ordered tree (MC-T24) | All frozen (Q1). `parent(root)` and failure priorities (Q7) | A `cycle` check on a failing `move` is free (Q3). A path-witness `move` is accepted in the correctness relation but fails A6-w at every grade (Q8), so the correctness relation and the G4 row diverge |
| Directed graph (MC-T20) | All frozen (Q1). `label(v)` for `v ∉ V` (Q7). A single-label-cycle constraint has undefined fuel (Q2) | `addEdge` with an absent endpoint is costed for free (Q3) |

In owner mode the reject column has only the Q7 rows. Owner mode is the "trusted owner" grade (L-3), so after Q1 **the only non-vacuous trust mode is the one that trusts the owner**, until E-Q1 is applied.

---

## 6. Would §8′, fully proved, justify a freeze? (task 5)

### 6.1 What §8′ would catch
- **Q1:** MC-T12′, T13, T20, T23 and T24 are unprovable on a *faithful* model. A prover would find the run once A3(a) is attempted against `p_K`.
- **Q4:** MC-T16(b) is unprovable.

So, provided the model encodes MO7's C rule, the empty-H case, and `Runs_frozen` including `p_K`, §8′ would stop a freeze with these holes. That is to §8′'s credit.

### 6.2 What §8′ would not catch
- **Q2:** no target requires E₀ to be the FS-12.7 table. MC-T14′ is stated for whatever `E₀^u` the model defines. Every core theorem is proved for an arbitrary `Logic` record.
- **Q3:** MC-T22 tests only successful `put`s.
- **Q6:** every cost target fixes one R.
- **Q7:** the Lean author silently picks observer totalisations and failure priorities.
- **Q5:** Inv-COSCOPE is literally true.
- **Faithfulness itself.** Nothing in §8′ checks that Model-C4.1 "encodes this text", apart from review. A model that, for example, requires `H ≠ ∅` in MO7, or omits `p_K` from `Runs_frozen`, would prove the accommodation targets and hide Q1.

### 6.3 Observation on the in-progress model (UNVERIFIED as to its final state)

At the time of this review, the header of `formal/lean/Quintessence/C41/Logic.lean` says: "**M11 (E₀ table) — NOT applied.** `costD` below is F-006's total-binding upper bound … FS-12.7's binding-based table is **not** modelled (recorded in F-007 §3 as deviation D-E0)." If that stands, §8′.0's blocking prerequisite (M11) is unmet. Fuel verdicts in Model-C4.1 would then be F-006's upper bound, not FS-12.7, and no §8′ result would be evidence about FS-12.7.

### 6.4 Conclusion [Informal argument]

A fully proved §8′ is **necessary but not sufficient**. Add:
- MC-T8′(f) (frozen non-interference, Q1);
- MC-T14′(e) (E₀ is the total FS-12.7 table, Q2);
- MC-T22(c) (failure charging, Q3);
- a restated MC-T16(b) (Q4);
- well-formed theorem subjects (Q7);
- a **faithfulness table**, mapping each FS′ clause to its Lean definition, reviewed by R5. It must specifically include MO7's C rule with `H = ∅` allowed, `Runs_frozen ∋ p_K`, and FS-12.7's TC row.

---

## 7. Attacks that failed (C-4.1 survives)

| Attack | Why it fails | Label |
|---|---|---|
| R2-Y3 trace smuggling through `β₂·‖F|Rd‖` | A6-w is per step, with no `g`; the correctness relation already admits Y4's dynamic class | Informal argument |
| Inserting meta Idents (`REL`, `self`) or program, guard or grant Idents as values | They pass `forged` (they are in `Alloc`), but fail `dead`: they are never in `live_Rd` (Inv-ENT by induction) | Informal argument |
| Pinned code constants re-inserted by a third-party program | Constants are not in `live_Rd` (values only), so the insert fails `dead` | Informal argument |
| Sequence-number reuse after removing the top guard | Inv-ORDER is only about present guards. `n` is in F | Informal argument |
| `tooLarge` toggled by a third party | `Rd ⊆ dep`; listed channel | Informal argument |
| Z7 ranking via `W_K` or an initialiser program | A2/A4 with `p_K` adversarial in the run class | Informal argument |
| A state-kind grant used to make the current state violate | The installation check plus MO5's state-constraint rule; Inv-STATE (with E-Q1's `scope ⊆ H` for state kind) | Informal argument |
| Inflating `n` with junk witnesses | `n = min(n^H, n^R)`, and α forgets the junk | Informal argument |
| FS-9.2 / MC-T6′ | §3.11 | Informal argument |
| Index-charge blow-up | Constant per head (§3.13) | Informal argument |

---

## 8. Verdict

### 8.1 Verdict

**Not freezable as-is. It is freezable after the minimal edits listed in §8.2,** and after the §8′ proofs (amended as in §6.4) are completed on a Model-C4.1 that applies M11.

None of the edits changes the architecture. One of them reverses an R3-requested change in part. I1's frozen-co-scope rule is kept, but co-scope heads become read-only context that never triggers a granted guard. Without that change, Q1 makes the frozen trust mode (the strongest grade, and the subject of every visible-set target) vacuous for every S that changes state.

### 8.2 Minimal edits, clause by clause

**Blocking: must be in the frozen text.**

| Id | Clause | Exact edit | Fixes |
|---|---|---|---|
| E-Q1 | FS-7 step 9; MO5; FS-10.2(6); FS-10.4; §8′ MC-T8′ | 𝒢 := own guards with `scope ∩ heads(Δ) ≠ ∅`, ∪ granted guards with `scope ∩ H_g ∩ heads(Δ) ≠ ∅`. `δ_c := |Δ|(scope(c) ∩ H_g)|`. MO5 under grant adds `scope(c) ∩ H ≠ ∅`, and `kind = state ⇒ scope(c) ⊆ H`. Prose: "a granted guard is evaluated only on commits whose delta meets its grant's H". Add MC-T8′(f) (frozen non-interference) and Q1's run as a concrete check | Q1, C1 |
| E-Q2 | FS-12.7 TC row; `costQ`; §8′ MC-T14′ | TC: "Enumerate the unbound free variables of φ other than x̄, ȳ: `Σ_a(…)`" before the endpoint rule. `costQ := 1 + E(φ, ∅) + Σ_{b ∈ gen(φ,∅)} Σ_{a ∈ Enum(x̄ \ fv φ)} (1 + Σ tc(uᵢ, b ∪ a))`. Add MC-T14′(e): E₀ is total and equals the table | Q2 |
| E-Q3 | FS-12.9 (coop, nc); FS-12.12; FS-12.6; §8′ MC-T22 | A host run is a sequence of attempted commits. Honest failed invocations are charged (`work_H` up to the failing check, `wbits_H = 0`, `wit_H` as usual) and appear in the induced S-run as `(o, arg)`. Coop: "honest steps of ρ, admitted or failed". Add MC-T22(c): K_slowfail fails grade 1 under both χ | Q3, C3 |
| E-Q4 | §8′ MC-T16(b); FS-15 G1c | Replace "every g with `g(n)/n → 0` … violates the `wbits` inequality" with "for every c, some run violates A6-w", or "every g with `g(n)·log n/n → 0` … `wbits`" | Q4, C5 |

**Important: in the frozen text, or recorded as named limitations.**

| Id | Clause | Edit | Fixes |
|---|---|---|---|
| E-Q5 | MO7 (or FS-10.2(6) + a new L-40) | C ⊆ co-closed frozen heads (greatest fixpoint: writer programs' `Rd` and own-guard scopes inside the set). Otherwise, the prose "also steered by whoever writes `Rd` of those writer programs" | Q5 |
| E-Q6 | FS-14 Definition, A6, FS-12.10 | Graded: `∀R ∃K_R ∀A` (script ok ∧ A0–A5 ∧ FS-12.9 against R). Correctness: `∃K ∀A` (A0–A5). Delete "the K chosen for R" | Q6, C2 |
| E-Q7 | §8′ MC-T12′, T20, T23, T24 | Total observers: sets of at most one element for `get`, `label`, `parent` and `lookup`; `∅` or the empty sequence for absent or root arguments. Fixed failure priorities: `move`: absent > isRoot > cycle > badPos; `insertChild`: absent > badPos; `deleteLeaf`: absent > isRoot > notLeaf. `lookup` returns `{(row, val)}` | Q7, C4 |

**Non-blocking.**

| Id | Clause | Edit |
|---|---|---|
| N-Q8 | §1.1 B1 note; L-27 | Correct the rationale for β₂ (the cycle check is witness-free; path witnesses fail A6-w at every grade). State the behaviour of `β = (0,0,0)` |
| N-Q9 | FS-12.2/12.12, M-op, FS-12.3, T1 | Host-side `fresh(k)` via a driver-minted Ident. Delete M-op's "retry" (or define a retry label class in FS-13). Fix the run encoding. Define `V_S := η(τ_S) ∪ {E}`. Index `n` by induced step. "At the first path in lexicographic order". Remove the duplicate status block |
| N-Q10 | §8′ MC-T11 | Route via A2 + A3 + A4 (decidable acceptance ⇒ r.e. graph ⇒ f computable), not countability |
| N-L26 | L-26 | Note that wide relations must be split into narrow heads |

**§8′ amendments:** MC-T8′(f), MC-T14′(e), MC-T22(c), the restated MC-T16(b), the well-formed subjects (E-Q7), and a faithfulness table reviewed by R5 that explicitly covers MO7 with `H = ∅`, `Runs_frozen ∋ p_K`, and FS-12.7's TC row. M11 must actually be applied in Model-C4.1 (§6.3).

After these edits, an R5 pass should be limited to (i) E-Q1–E-Q7 being applied consistently, and (ii) the faithfulness table.

---

## 9. Claim index

| Claim | Label |
|---|---|
| Q1 (frozen mode vacuous; MC-T12′/T13/T20/T22a/T23/T24 false as written), Q3 (failures uncharged; K_slowfail), Q4 (MC-T16(b) and G1c false), Q5 (Z5 relocated) | Counterexample |
| Q2, Q6, Q7, Q9 | Counterexample (under-specification) |
| Q8, Q10, §3.11–3.14, §6, §7 | Informal argument |
| Whether C-3's `move` (G4's `ref-ETT` row) used a path witness | Hypothesis (not checked) |
| State of `C41/Logic.lean` (M11 not applied) | Observation of a file in progress, UNVERIFIED as to its final state |

**Citations** (nothing newly verified here):
- Holm, de Lichtenberg and Thorup (polylog dynamic connectivity), via R3: UNVERIFIED (high).
- Immerman–Vardi, Cai–Fürer–Immerman, Trakhtenbrot: UNVERIFIED (high), as recorded in the repository.
- No new citation is relied on.

---

## 10. Final verdict

**Freezable after the minimal edits listed in §8.2, clause by clause.** Not freezable as-is.

- **Blocking:**
  - E-Q1: FS-7 step 9 and MO5. Granted guards are triggered only through H. Under a grant, `scope ∩ H ≠ ∅`, and `kind = state ⇒ scope ⊆ H`.
  - E-Q2: FS-12.7. Make the TC row and `costQ` total.
  - E-Q3: FS-12.9 and FS-12.12. Charge failed honest steps.
  - E-Q4: restate MC-T16(b) and G1c.
- **Important:**
  - E-Q5: MO7 co-closed co-scope.
  - E-Q6: graded A is `∀R ∃K_R ∀A`.
  - E-Q7: well-formed theorem subjects.
- **Then:** the amended §8′ must be machine-checked on a Model-C4.1 that applies M11. An R5 pass then reviews the edits and a clause-to-Lean faithfulness table.
