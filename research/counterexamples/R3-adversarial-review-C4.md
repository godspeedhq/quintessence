# R3: Adversarial review of candidate C-4

**Role:** adversarial review agent (round 3). **Date:** 2026-12-10.
**Target:** `foundations/candidates/C-4.md` (version 1), especially the freeze-ready specification §7 (FS-0 to FS-15) and the theorem list §8. "FS-7 step 6" and so on refer to that file.
**Also read:** `research/counterexamples/R2-adversarial-review-C3.md` (R2), `foundations/candidates/C-3.md`, `research/findings/F-004-c3-formalisation.md`, `research/findings/F-005-cost-evaluation.md` (and `experiments/cost-model/refs.py` for which references 𝓡_v contains), `validation/PROTOCOL.md` (Stage C freeze criteria, frozen-core rules).
**Not read:** `quintessence-sealed`. `formal/lean/Quintessence/C4/` did not exist when this review was written, so nothing here depends on it.
**Isolation:** the only named data models are the visible set: KV map, relation/table, rooted ordered labelled tree, directed labelled graph. Everything else is a generic class or a toy instance built for the attack.
**Aim:** to invalidate C-4. Where an attack fails, this file says so (§7).

**Labels** (`research/methodology.md` §1): **Counterexample** (a concrete instance refuting a stated clause or claim under the reading given; "reading-dependent" means the clause has more than one reading and the instance refutes at least one of them), **Informal argument**, **Hypothesis**, **Unresolved**. Citations not marked VERIFIED in `research/prior-art/` are marked UNVERIFIED with a confidence.

---

## 0. Scoreboard

| # | Attack | Target | Result | Label | Severity |
|---|---|---|---|---|---|
| Z1 | `bound ∈ ℕ` is a fixed word count. Values are unbounded, and the word size is not known to the core | FS-5.1, FS-7 step 2, FS-14 (correctness relation), FS-1.4 | **No visible structure with `Str` or `Int` values is accommodated.** Also, a core verdict depends on a cost-model quantity (w_ρ) | Counterexample | Blocking |
| Z2 | Arguments naming entities never seen in the run. A3 is per state, ι is per run | FS-13, FS-14 A3/A5, FS-7 step 3, M-in | Graph `removeVertex`/`addEdge`, tree `move`, and table `delete(row)` with an absent entity **fail A3(b)** under the per-run reading. The relation is under-specified under the other | Counterexample (reading-dependent) | Blocking |
| Z3 | Core checks that are not formulas: global `live(F)`, effective delta on `W \ Rd`, `SEAL` on foreign write heads, `Alloc` | FS-9.2 / MC-T6, FS-10.2(5), §1.3 third-party row | **MC-T6 is false as stated.** Y8 is moved into the core checks, not removed | Counterexample | Blocking |
| Z4 | A `kind = state` grant admits constraints that mention `principal` / `invoked` | FS-6 MO5, §6 Y12 row, FS-8 Inv-STATE | the installation check passes jointly unsatisfiable "state" constraints, and permanent freezes pass under a "state-only" grant. "State constraint" is not defined in FS | Counterexample | Blocking |
| Z5 | Co-scope heads must be **owner-mode** heads of the grantee, so the grantee controls their writers after the grant | FS-6 MO5/MO7, §6 Y9 row | **R2 Y9 consent laundering returns unchanged** | Counterexample | Important |
| Z6 | Meta-operations have no Ident hygiene: constants in code, co-scope `C` | FS-6, FS-2.3, Inv-ID, Inv-NORES | under the natural reading of `live`, `installOp` resurrects dead Idents and inserts unallocated ones. §4.1's rule is not in FS | Counterexample (reading-dependent) | Blocking |
| Z7 | Installation may adapt to allocator output. A pre-minted pool plus a stored order beats Th-G | FS-14 A0/A1, FS-15 G1b, MC-T10 | **Th-G is false** for a bounded-entity S under the adaptive reading. The order of quantifiers (∃K ∀allocator?) is unstated, and π̂ is undefined | Counterexample (reading-dependent) | Blocking |
| Z8 | Guard installation order is not part of the state `(F, Alloc)` | FS-2.1, FS-7 step 8, MC-T2b | identical states give different failure labels, so `invoke` is not a function of the state | Counterexample | Blocking (small fix) |
| Z9 | E₀ is not total; `Num` is too small for tuple counting | FS-12.7, FS-4.3 | fuel verdicts (`budget(c)`, part of core semantics) depend on unstated implementation choices. `#x̄.φ` with \|x̄\| ≥ 2 is undefined | Counterexample (under-specification) | Blocking |
| Z10 | Under a conservative upgrade with c > 1, fuel verdicts flip | §5.4 (ii), MC-T15, FS-12.7 | §5.4's claim that a conservative upgrade is "not a store-wide, unconsented change" is false | Counterexample | Important |
| Z11 | Cost model residues: n measured on the host's own demonic choices; runs cannot name returned entities; how references output observer results is undefined; decoder cost undefined; w_ρ is set by R's total time; grades hold only on cooperative runs | FS-12.2–12.6, FS-12.9, FS-1.4 | grade n can be met by a host doing exponential work per step. Graph and tree costs are undefined. Grades say nothing against non-cooperating principals | Counterexample + Informal argument | Important (two items blocking: (b), (c)) |
| Z12 | Visible-set grade claims under E₀ as defined | FS-15 G4 | tree `children(x)`, graph `dist`, and `components()` (via `nest`) are not grade 1, and probably not polylog for `components()` | Informal argument | Important |
| Z13 | Frozen mode fixes code, not behaviour | §1.2(c), L-3, FS-10.2(2) | arbitrary post-registration behaviour changes through data that the owner writes | Counterexample (to a prose claim) | Non-blocking |
| Z14 | Th-K: it is not stated where Γ′'s commits occur | FS-9.3 | either already implied by A's quantification over runs, or ill-posed | Informal argument | Non-blocking |
| Z15 | The transparent class depends on the presentation | FS-13 `Inv_S`, FS-14 T1/T2, CoI | CoI is a property of a presentation, not of a structure. `Inv_S` need not even hold | Informal argument | Non-blocking |
| Z16 | Β₀ is closed: string append and multiplication by an argument | FS-1.3, L-12 | KV `append` is rejected (witness-free case). L-12 understates its scope | Counterexample (witness-free) + Hypothesis | Non-blocking |
| Z17 | Adequacy of the §8 theorem list | §8 | Th-NV is computability only. No cost theorem is required. No entity-bearing visible structure is proved. MC-T6 and MC-T10(c) are false or fragile as stated | Informal argument | Blocking for the freeze *procedure* |

**Verdict (§8): not freezable as-is.** It is **freezable after the edits listed in §8.2**. None of them changes the architecture, but the nine blocking ones (B1–B9) change core semantics and must be in the frozen text, and the §8 targets have to be re-stated to match.

---

## 1. Disposition of the R2 blocking list

| R2 blocker | C-4 claim | R3 assessment | Where |
|---|---|---|---|
| **Y1** owner vs A2 | resolved by core-level sealing plus trust grade | **Resolved for writes.** The three-step owner run is blocked (MO3/MO4 need owner mode, or the run must be at `regc`), and A2 is stated against a run class. **Residue:** "frozen" fixes code, not behaviour (Z13). Owner-mode data that a frozen K's programs or own constraints read remains a channel the owner controls. A3's universality keeps that out of *accommodations*, but the prose guarantees (FS-10.2(2), §1.2(c)) overstate | §7, Z13 |
| **Y2 + Y3** reference costs | run-based, live memory, ∀R∃K | **Y3 is closed** (§7 confirms the argument, which needs L₀'s inability to range over values outside D). **Y2 is moved, not removed:** n_t is measured on the host's own demonic choices; runs cannot refer to entities returned earlier; how a reference outputs observer results and how decoders are charged are undefined; w_ρ is set by R's own total time (Z11). The core also reuses w in a semantic check (Z1) | Z1, Z11 |
| **Y7 + Y8** locality | local-domain semantics; read sets | **Y7 is resolved for formulas** (the locality lemma is true by construction, §7). **Y8 is moved into the core's non-formula checks:** `dead` consults the global `live(F)`, `sealed` and the effective delta consult `W(o) \ Rd(o)` and foreign `SEAL` facts, and `forged` consults `Alloc`. MC-T6 is false as stated (Z3) | Z3 |
| **Y10** forged/dead Idents | `forged` + `dead` rules | **Resolved for invocations; open for meta-operations** (Z6). The new rules also **reject reasonable specifications** (Z2) | Z2, Z6 |
| **Y4–Y6, Y20** Th-S, CFI, logic | retracted; Th-G, Th-NV, 𝓛0–𝓛7, conservative upgrade | Retractions are correct. **Th-G is reading-dependent and false under the adaptive-installation reading** (Z7). Th-NV is true but says only "L₀ is computable" (Z17). 𝓛0 fixes Y20a. **Y20b is only partly fixed:** E₀ is incomplete (Z9), and conservative upgrades still change verdicts store-wide (Z10) | Z7, Z9, Z10, Z17 |

---

## 2. Completeness and consistency of FS-0 to FS-15

### Z1. A fixed `bound` rejects unbounded values, and the core cannot compute it [Counterexample]

**Text.**
- FS-5.1: "`bound ∈ ℕ` bounds `|args| + |w|` in words."
- FS-7 step 2: `tooLarge` if `|args| + |w| > bound`.
- FS-1.4: a `Str` `s` occupies `⌈|s|/w⌉ + 1` words.
- FS-12.3: `w_ρ = ⌈log₂(2 + |ρ|_bits + T_R(ρ))⌉`, and the host's word size is `c_w·w_ρ`.
- FS-14: the correctness-only relation is "A0–A5 together with `|w| ≤ bound(τ(o))`".

**(a) Rejection.** Take the visible KV map with `Str` values, op `put(k, v)`. Let K be any construction, with `τ(put)` declaring some fixed `bound = B`. Take the one-step run `ρ = put(k, v)` with `|v| = L` bytes. Then `|ρ|_bits ≈ 8L`. For any reference doing linear work, `w_ρ = Θ(log L)`, so `v` alone occupies about `8L / (c_w·log L)` words. That exceeds B for large L.
- `invoke` returns `tooLarge`. That is not `ok`, and it is not `λ(ℓ)` for any S failure (put does not fail).
- So **A3(a) fails**.
- M-in maps atoms to equal atoms, so K cannot split `v` into chunks. Moving `v` into the witness does not help, because `bound` covers `|args| + |w|`.

The same applies to every `Str` or `Int` value of the visible set (tree and graph labels, table cells), and to every witness that grows with n (tree `move` path witnesses). **Under the text as written, no visible structure with unbounded atoms is accommodated, at any grade.**

**(b) The core cannot evaluate it.** `|args|` in words depends on w. w is defined only relative to a run and a reference, including the reference's *total* time on the *whole* run. The core sees neither, and in the correctness-only relation (no R) w is not defined at all. So FS-7 step 2 is **not a function of the core state and the invocation**. A cost-model parameter has leaked into transition semantics.

**Why MC-T12 would not catch it.** F-004's KV instance uses `Nat` atoms counted as one unit (F-004 §1, S3 "the map column m omitted"). A Lean model that copies that layout proves KV accommodation for a structure whose values never grow.

**Minimal edit (B1).**
- FS-5.1: replace `bound ∈ ℕ` with `bound = (β₀, β₁)`, meaning `|w|_bits ≤ β₀ + β₁·|args|_bits`.
- FS-7 step 2: `tooLarge` iff `w` does not match `Wsig` or `|w|_bits > β₀ + β₁·|args|_bits`. Arguments are unbounded.
- FS-1.4 word counts are used **only** in FS-12.
- FS-14 correctness relation: `|w|_bits ≤ bound(|in(arg)|_bits)`.

### Z2. Entity arguments that are not (yet) in the run [Counterexample, reading-dependent]

**Text.**
- FS-13: `Arg_o` is a fixed domain. An operation's outcome relation gives every `(s, arg)` an outcome, and failure is deterministic.
- M-in maps "entities to their ι-images (Idents, so `forged` applies to fabricated ones)".
- A5: "ι is a single injective map **per run**."
- A3 quantifies "for every K-reachable σ, every o and every `arg ∈ Arg_o`". A3(b): if `o(s, arg) = {fail ℓ}`, every invocation fails with `λ(ℓ)` or a label in `Λ_w`, **and the canonical empty witness yields `λ(ℓ)`**.

**Instance.** The visible directed graph has `removeVertex(v)`, which fails `absent` if `v ∉ V`. Consider a run whose steps are `removeVertex(v₁), …, removeVertex(v_k)` for k distinct entities, none of them ever created.
- Every step fails, so nothing is minted.
- Under the per-run reading, each `vᵢ` must get a distinct `ι(vᵢ)`.
- If `ι(vᵢ) ∉ Alloc`, step 3 returns `forged`. That is not `λ(absent)`, which a guard failure `fail(λ_absent)` produces for a known-but-deleted vertex. λ is a function, and `forged` arises before any witness is read, so A3(b) fails.
- If `ι(vᵢ) ∈ Alloc`, injectivity needs k distinct allocated Idents outside ι's existing image. Alloc does not grow during the run, so for `k > |Alloc(σ₀)|` some `vᵢ` must be forged.

**A3(b) fails.** The same holds for:
- graph `addEdge(u, v)` with an absent endpoint;
- tree `move(x, p′, i)` with an absent node;
- the table's `delete(row)` with an unknown row identity (F-005's table has row identity).

**Other reading.** If A3's "for every K-reachable σ" lets ι be chosen afresh per instance, the attack fails, because ι(v) can be any allocated non-image Ident. That includes **K's own head Idents**, which is an odd use of an S-entity image. Then A3 and A5 quantify over different things (states and runs), and the clause does not say which ι A3 uses.

**Frozen-core relevance.** A validation construction could pick whichever reading suits it, and the per-state reading lets it treat head Idents as entities.

**Minimal edit (B2).**
- FS-14: restate A2–A5 **per run prefix** `(ρ_{<t}, σ_t, ι_t)`.
- A3 and A4 quantify only over arguments whose entities lie in `dom(ι_t)`. That is the entities that have occurred in the run, including deleted ones.
- FS-13: an S operation's failure on an entity outside every reachable state is not part of A. Alternatively, M-in maps such entities to a forged Ident, and `forged` counts as `λ(ℓ)` for a declared "unknown-entity" label class. Pick one.
- `ι_t`'s range must be disjoint from heads, programs, guards and grants.

### Z3. Outcome dependence is not confined to `dep(o)`, so MC-T6 is false [Counterexample]

**Text.**
- FS-9.2: "An invocation's outcome and E-cost are functions of `F|dep(o)`, the parameters, and the set of `GUARD` facts whose scope meets `W(o)`", where `dep(o) = Rd(o) ∪ ⋃ scopes`.
- FS-10.2(5): "a commit that touches neither `V_K` nor `dep(P_K)` cannot change any `P_K` outcome."
- §1.3 third-party row: a third party cannot make an invocation "fail or cost more, except by changing facts in the program's declared read set".

There are four independent instances. In each, two states agree on `F|dep(o)`, on the parameters, and on the relevant `GUARD` facts, but give different outcomes.

1. **Global liveness (`dead`).**
   - K's `tag(x)`: `Rd = ∅`, `W = {Tag}`, `In_Tag = {($1)}`. K seals it into `Tag`.
   - Principal B owns head `Pin` and holds `Pin(i)`, and nothing else mentions `i`.
   - `tag(i)` succeeds. After B deletes `Pin(i)`, which touches neither `V_K` nor `dep(tag) = ∅`, `tag(i)` fails `dead(i)`.
   - `live(F)` in FS-7 step 7 is a store-wide quantity.
2. **Write heads outside the read set (effective delta).**
   - FS-5.2 does not require `W ⊆ Rd`. Let o have `W = {h, Log}`, `Rd = ∅`, and insert `h(1), Log(1)`. K seals o into h (h ∈ V_K), and B, the owner of `Log`, does not seal it.
   - If `Log(1) ∈ F` already, the effective delta on `Log` is empty and o succeeds. If it is absent, o fails `sealed(Log)`.
   - B toggles this by writing `Log`, which is not in `dep(o)`. Which constraints are evaluated (FS-7 step 8) also depends on the effective delta, and so on `F|W(o)`.
3. **Foreign `SEAL` facts.**
   - Same o, but B *has* sealed o into `Log` (owner mode). B later runs `unseal(Log, o)`, a meta-commit that touches no user head.
   - Every o that changes `Log` now fails `sealed(Log)`.
   - `SEAL` facts appear nowhere in FS-9.2's list. FS-9.3's condition (i) covers only configuration changes on `V_K`.
4. **`Alloc` (`forged`).**
   - An argument Ident x ∉ Alloc gives `forged`. After any third party's unrelated mint happens to choose x, which is admissible for the allocator, the same invocation proceeds to the guards.

**Assessment.** These do not break *accommodation*: each such K fails A3 in some K-reachable state, which is again A3's universality, as R2 Y7/Y8 observed. They do falsify:
- the must-prove target **MC-T6**;
- the core guarantee FS-10.2(5);
- the §1.3 third-party row;
- §0.3's claim that Y8 is "resolved by semantics".

Y8 has moved from guards into the core's non-formula checks.

**Minimal edit (B3).**
- FS-5.2: require `W ⊆ Rd`.
- FS-7 step 7: `dead(i)` iff `i ∉ live(F|Rd(o)) ∪ minted`. This is strictly stronger than today's rule, so Inv-NORES is preserved, and it makes liveness per read set.
- FS-9.2: outcome and E-cost are functions of:
  - `F|dep(o)`;
  - the parameters;
  - `Alloc ∩ idents(args ∪ w)`;
  - `{SEAL(h, o) : h ∈ W(o)}`;
  - the `GUARD` facts meeting `W(o)`, *with their order* (Z8).
- FS-10.2(5) and §1.3: add "or changes the sealing of a head in `W(P_K) \ V_K`".
- MC-T6: re-state accordingly.

### Z4. "State-only" grants admit transition freezes and jointly unsatisfiable constraints [Counterexample]

**Text.**
- §6 (Y12 row): "a grant of kind `state` admits only constraints that mention nothing but `post`."
- FS-6 MO5: "if `kind = state`, `c` mentions only `h^post` **heads**".
- The installation check evaluates c with `principal = p` and `invoked = ⊥`.
- §6 also claims that F-004's `jointly_unsat_never_installed` is "now unconditional".

FS-6 restricts heads only. `principal = t` and `invoked = o` are atoms (FS-4.2) and are not heads.

**Instances.** B holds a `kind = state` grant on the tree's `Node`.
1. B installs `c₁ := invoked = ⊥ ∨ #x.Node^post(x) ≥ 5`.
2. B (or a second grantee) installs `c₂ := invoked = ⊥ ∨ #x.Node^post(x) ≤ 3`.

Both pass MO5, since `invoked = ⊥` holds at the installation check, and both mention only `Node^post`. Jointly they reject every invocation that touches `Node`. A single `c := invoked = ⊥ ∨ ¬∃x. Node^post(x)` freezes every invocation that leaves `Node` non-empty. Under an irrevocable grant, that freeze is permanent: a "state-only veto" that is in fact a transition freeze.

**Also:**
- "state constraint" is used in FS-8 (Inv-STATE) and FS-9.1 but defined only in prose (§3.3). With `principal` in it, "holds in a state" is ill-typed.
- The §6 text and the FS-6 text disagree. That is a contradiction inside the document that is meant to be frozen.

**Minimal edit (B4).**
- FS-4.1/FS-8: define a *state constraint* as a sentence whose atoms are `h^post` atoms, Β₀ atoms and equalities only, with no `principal`, `invoked`, `h`, `h^ins` or `h^del`.
- MO5: `kind = state` ⇒ c is a state constraint.
- Inv-STATE and the installation-check claim then refer to that definition.

### Z5. The co-scope rule re-opens consent laundering (R2 Y9) [Counterexample]

**Text.**
- MO5 (under grant): "every head in `C ∩ scope(c)` is owned by p and is **owner-mode** or registered in this commit."
- MO7: "C is any set of heads."
- §6: "R2's `Flag` attack then needs `Flag ∈ C_g`, which means the owner consented explicitly to dependence on `Flag`'s writers."

**Instance.** This is R2's attack with one extra step.
1. A grants p a veto with `H = V_A`, `C = {Flag}`, irrevocable. `Flag` is p's owner-mode head, with no programs sealed at grant time, so A sees "no writers".
2. p installs `c := (∃x. Flag(x)) → ¬(touches V_A)` (a transition constraint).
3. *Later*, p (owner mode) installs an unguarded `setFlag` and seals it into `Flag`.
4. Any principal now freezes `V_A` permanently.

The set of `Flag`'s writers that A "consented to" did not exist at grant time and is chosen by p afterwards. **MO5 *requires* the co-scope to be owner-mode**, which is exactly the mode whose writer set can change. It forbids the safe alternative: a frozen co-scope head with a fixed writer set, unless that head is registered in the same commit as the guard. FS-10.2(6) ("depends only on `H_g ∪ C_g`") is literally true, and it does not stop the attack.

**Variant with `C_g = ∅` [Informal argument].** §6 says that with `C_g = ∅` only "the owner's sealed programs" affect the verdict. But the *invokers* of those programs are anyone, unless the owner guards on `principal`.

Example: `c := (∃x. Mark(x)) → ¬touches(Node)`, with `Mark ∈ H_g`. It hands control of the freeze to whoever can invoke the owner's public `mark()`. This is the owner's own exposure, but §6's sentence should say "invokers", not "the owner's programs".

**Minimal edit (I1).**
- MO7: every head in `C` must be registered and **frozen** at grant time. Record its writer set in the `GRANT` fact, so consent is to fixed code.
- MO5: drop "owner-mode" for co-scope heads.
- §6: replace "writers" with "invokers of the writer programs".

### Z6. Meta-operations lack Ident hygiene [Counterexample, reading-dependent]

**Text.**
- §4.1: "Meta-operations insert only freshly minted Idents or Idents already present (FS-6)."
- FS-6's table has no such check. MO2 is authorised iff `code` passes FS-5.2, and FS-5.2 does not check Ident constants. MO5 checks well-formedness and heads. MO7's `C` is "any set of heads".
- FS-2.3: `live(F)` is the Idents occurring "in any fact of F, heads included". It does not say whether Idents inside `code`, `H` or `C` occur in the fact.

**Reading R-in (they occur; the natural reading of "occurring").**
- **Inv-NORES fails.** K deletes entity d, so d is dead. Any principal runs `installOp(code)` with a guard mentioning the constant d. `OP(o, p, code)` is immutable and never deleted (FS-6), so d is live forever. Any program that inserts argument Idents can then put d back into a user head.
- **Inv-ID fails.** The same `installOp` with a constant `x ∉ Alloc` makes `x ∈ live(F) \ Alloc`, and step 7's `dead` check now *passes* for x. A later mint may choose x, which is F-004's `forged_reference_resolves_to_new_entity` again.

**Reading R-out (they do not occur).**
- Inv-ID holds. But a grantee's constraint `c := ¬Node^post(x₀)` with an unallocated constant `x₀` *pre-targets* a future mint. Whether K's next `addNode` is vetoed depends on the allocator.
- MO7's `C` can still contain a dead non-head Ident if "heads" is not enforced, which brings it back to life under either reading.

**Minimal edit (B5).**
- FS-2.3: `live(F)` includes every Ident in every component of every fact, including the Ident constants of `code` and the members of `H` and `C`.
- FS-6: add a general rule. Every Ident occurring in a meta-operation's arguments must be in `live(F_working)` or minted earlier in the same batch, or else `unauthorized(i)`. `H` and `C` must consist of registered heads.
- Move §4.1's sentence into FS-6.

### Z7. Th-G is defeated by an installation that adapts to the allocator [Counterexample, reading-dependent]

**Text.**
- A0: "K's commits are admitted from Γ, reaching σ₀." Installation can be several commits.
- FS-7 step 5: "Every guarantee holds for every admissible choice" of fresh Idents.
- A: "there exist K, α, ι". The order of `∃K` and `∀allocator` is **not stated**.
- Th-G: π fixes "the constants of K's code and Γ's Idents", and then "every observer q satisfies `q(π̂·s) = π̂·q(s)` on S-reachable s."
- FS-6 does not say how a later operation in a batch, or a later commit, refers to an Ident minted earlier (`installOp` must name heads minted by `register`). So installation is **at least partly adaptive to allocator output**, and nothing confines that adaptivity to placeholders.

**Instance S₂ (bounded entities, non-generic observer).**
- The entity sort is `Ident`, so A1's π̂ is π.
- `init = ∅`.
- `addVertex()`: if `|V| < 2`, any `v ∉ V` is added and returned (demonic). Otherwise it fails `full`.
- `removeVertex(v)`.
- Observer `list()`: V sorted by a fixed well-order ≺ on `Ident`, supplied by the challenger.

The observer is not equivariant: swapping two elements reverses the list.

**Construction K.**
1. Commit 1 mints a pool `{x₁, x₂}` into a frozen head `Pool`.
2. The installer reads the allocated values and determines which is ≺-smaller. Commit 2 stores `Rank(x_min, 1), Rank(x_max, 2)` through a sealed initialiser.
3. `addVertex` activates the lowest-`Rank` pool element not in `Vtx`. It mints nothing, and `dead` passes because the element is in `Pool`.
4. `removeVertex` deletes `Vtx(v)`. S's "`v ∉ V`" is relative to the current V, so recycling a deleted element is a legal demonic outcome.
5. `Q_list = {(r, x) : Vtx(x) ∧ Rank(x, r)}`, decoded with `sort(col r)` and `proj`.

**Checking the clauses.**
- A1: α reads `Vtx` and is equivariant.
- A2 and A3: demonic choice is resolved by the host.
- A4: holds on every K-reachable state, because only pool elements ever appear.
- A5: holds.
- Cost is O(1).

The pool Idents are data, not code constants, so Th-G's π may move them. The conclusion "q is equivariant on S-reachable s" is false: `{x₁, x₂}` is S-reachable. **Th-G is false under the adaptive reading.** MC-T10(c) ("canonicalListing on a 2-vertex edgeless graph is not accommodated") is false for S₂-like specifications and true only if S forces unboundedly many fresh entities *and* K is allocator-uniform.

**Minimal edit (B6).**
- FS-6: batch placeholders. An argument may refer to "the j-th Ident minted by operation i of this batch", and commits may refer to results of earlier commits only through such references.
- A0: K is an **allocator-uniform strategy**, quantified as `∃K ∀allocator`, and code constants are restricted to Γ's Idents and K's own heads and programs.
- A1 / Th-G: state that S-entities are Idents, so π̂ is induced by π. State Th-G on α-images of K-reachable states.
- MC-T10(c): use an S whose reachable states need unboundedly many entities.

### Z8. Hidden state: the order in which guards were installed [Counterexample]

**Text.**
- FS-2.1: the state is `σ = (F, Alloc)`.
- FS-7 step 8: guards are evaluated "in the order the guards were installed", and the first failure returns `violation(c)` or `budget(c)`.
- `GUARD(c, p, g, code)` carries no sequence number, and Idents have equality only.

**Instance.**
- History H₁: p installs `code₁` (minted as `i₁`), then `code₂` (minted as `i₂`).
- History H₂: p installs `code₂` first, and the allocator picks `i₂`. Then `code₁`, and the allocator picks `i₁`.
- Both histories reach identical `(F, Alloc)`.
- An invocation that violates both guards returns `violation(i₁)` after H₁ and `violation(i₂)` after H₂.

So `invoke` is not a function of the state, which contradicts FS-2.1 and the determinism target MC-T2b. A3(b) depends on exact labels whenever K reports an S failure through its own constraints, which is what transparent T2 enforcement does.

**Minimal edit (B7).** Either add a core-assigned `Int` sequence number to `GUARD` and order by it, or make the failure label the *set* of violated and exhausted constraints.

### Z9. E₀ is not total, and `Num` is too small for tuple counting [Counterexample of under-specification]

E₀ decides `budget(c)`, a commit verdict. So every gap in E₀ is a gap in transition semantics that an implementation, or a validation construction, would fill by choice. Gaps in FS-12.7:

1. **`¬φ` with free variables not yet bound.** For example, `¬R(x) ∧ S(x)` evaluated left to right. Only "closed under the current binding" is defined.
2. **Equality atoms as binders** (`y = $1 + 1`, `x = t`). Atom costs are defined only for `R(t̄)`.
3. **`∀x.φ`.** "As for conjunction" if "an atom in φ binds x", but "binds" is undefined under negation and disjunction (`∀x. ¬R(x) ∨ ψ`).
4. **TC with both endpoints bound: `2·min(forward, backward)`.** It is not said whether "forward" is the full one-endpoint cost or the cost until the target is reached.
5. **IFP relation variables.** Atoms `X(t̄)` assume an index on X, which is not stated. Naive stage cost re-scans `X_i` each stage.
6. **Index count versus charge.** Indexes are kept "on every subset of columns used by an installed formula" (up to `2^arity` per head), but FS-12.6 charges `(1 + arity)` per fact. Other principals create new indexes on `h` simply by installing programs that read `h`, and nobody is charged for the build.
7. **`Num = {0, …, |D|}`** (FS-4.3), but `#x̄.φ` with `|x̄| = k` can be as large as `|D|^k`. The value of `t = #(x, y).φ` when the count exceeds `|D|` is undefined. That includes the graph's `#(u, v).Edge(u, v)` (edge count) whenever there are more edges than local values.

**Minimal edit (B8).**
- FS-12.7: give E₀ as a total function over (construct × binding pattern). Unbound positions are charged by `|D_sort|` enumeration. `t = t′` with one side unbound costs 1. `∀` is charged as `¬∃¬`. "Forward" means the cost until termination at the target or exhaustion. Relation variables are hash-indexed on bound positions.
- FS-4.3: `Num = {0, …, |D|^a}`, where a is the largest counted-tuple arity in φ, or restrict counting to unary.
- FS-12.6: charge index maintenance as `(#indexes on h)` per fact.

### Z10. Conservative upgrades change verdicts [Counterexample]

§5.4 says that a conservative upgrade "cannot move any existing grade by more than a constant, so it is not a store-wide, unconsented change."

**Instance.**
- A grant has fuel `b₀ = 10, b₁ = 0`, and the grantee's constraint costs exactly 10 E₀ steps on some commit.
- The upgrade sets `E′ = 2·E₀` on L₀ formulas. That is conservative (clause (ii) with c = 2).
- The commit, which used to pass, now fails `budget(c)`.

That is a change to the set of admitted commits, across the store, which neither the grantor nor the owner consented to. MC-T15 (correctness preserved) still holds for ν = up-to-veto, because budget failures are allowed there. But FS-10.2(6), and the owner's grant decision, were made under E₀.

**Minimal edit (I2).** §5.4 (ii): fuel is always counted in E₀ steps for L₀ formulas, and E′ applies only to new constructs. Alternatively require `E′ = E₀` on L₀ formulas.

### Z11. Residues in the cost model [Counterexample + Informal argument]

**(a) The host chooses its own n on demonic runs [Counterexample].**
- FS-12.4: `n_t = max size(α(σ_{t′}))`, which is the **host's** abstract state. FS-12.2 says host and reference resolve demonic choices independently.
- Take S_tk (tickets) at grade `g(n) = n`. A6-b allows `wbits_H ≤ c·n_t·(wlive_R + 1)`. So the host may issue a ticket of about `c·n_t` words, which raises `n_{t+1}` to about `(1 + c)·n_t`. Then `n_t` grows exponentially in t, and the allowed work per step, `c·n_t·(time_R + 1)`, grows exponentially as well. At grade poly it is doubly exponential.
- **Grades of demonic S are self-inflatable.**
- *Edit (I3):* measure `n_t` on the reference's abstract trajectory, or on the minimum of the two.

**(b) Runs cannot name returned entities [Counterexample of under-specification].**
- FS-12.2: "`ρ = (o₁, a₁) …` fixed in advance". The graph, tree and table create entities by minting, and later arguments must refer to them. FS-12 gives no syntax for that.
- Without it, every cost claim for an entity-bearing visible structure (G4's tree, graph and table) is undefined.
- *Edit (B9):* arguments may contain output references `(t, j)` ("the j-th entity returned at step t"), resolved by each side through its own map.

**(c) How references output observer results, and how decoders are charged [Counterexample of under-specification].**
- `time_R(q, ρ, t)` does not fix an output form. A reference that "returns" a set as a pointer to its internal list has `time_R(q) = O(1)`, which makes every set-valued observer (`keys()`, `outNeighbours(u)`, `children(x)`) impossible at any grade below output size.
- On the host side, `obs_H` includes "the decoder's word operations", but M-out gives only the upper bound `O(|R| log |R|)`, not a charge.
- *Edit (B9):* references write observer outputs in a fixed canonical serial form. Each decoder combinator has a fixed charge, for example `|R|` for `set`, `proj` and `single`, and `|R|·⌈log₂(|R| + 1)⌉` for `seq` and `sort`.

**(d) w_ρ depends on the reference's total time [Informal argument].**
- R can pad its first step with an idle loop to enlarge w_ρ. It pays for this only at that step, and then gets wider words, which unit-cost word operations exploit.
- More basically, w_ρ grows with run length, not with n. For runs much longer than n, references can use words of `w ≥ n` bits. L-14's bound on word tricks ("polylog") is therefore **not established** [Hypothesis].
- FS-1.4's `w` does not say whether it is the host's or the reference's word size.
- *Edit (I4):* define `w` in FS-1.4 as the host's word size. Restate L-14 as unbounded pending analysis, or define `w_ρ` from `|ρ|_bits` and space only.

**(e) Grades are measured on cooperative runs only [Counterexample to the non-cooperative reading].**
- KV map construction K_junk: frozen heads `Map` and `Junk`.
- `put(k, v, w)` with `Wsig = {J(s : Str)}` does three things:
  - it replaces `Map(k, ·)`;
  - it inserts `Junk(j)` for each `j ∈ J`;
  - its guard is `∀j. Junk(j) → len(j) ≥ 0`, which costs `|Junk|` E-steps.
- A0–A5 hold, since `Junk` is forgotten. With the canonical empty witness, A6 holds at grade 1, because A6 measures only the accommodator's own witnesses on S-runs.
- Any principal, with no grant, can call `put` with junk witnesses and make every later honest `put` cost Θ(|Junk|). FS-10.2(5) is not violated, because `Junk ∈ V_K`. The grade is nonetheless "1 (frozen, strict)".
- *Edit (I5):* either quantify A6 over host runs that interleave ρ's invocations with arbitrary admitted commits, charging host cost at ρ's steps against R on ρ, or add a limitation L-24 stating that grades are cooperative-run grades.

### Z12. G4's visible-set grades under E₀ as defined [Informal argument]

G4 claims "map, table and graph at grade 1 (wc) … tree at grade 1 against pointer references". F-005 measured **operations**. No observer cost was measured (F-005 §3). Under E₀ as written (naive IFP, Num without successor, the fixed decoder library):

- **Tree `children(x)`.** C-3 §9.2's encoding uses `First` and `Next`. The library has no decoder that follows `Next`, so positions must be computed:
  - as `#y. TC_Next(y, z)` per child: O(deg²); or
  - with IFP over Num: each stage needs `j < i ∧ ¬∃k (j < k < i)`, where an unbound `∃k : Num` costs `|D|` and D is the **whole** `First`/`Next` local domain, about n. That gives about deg·n.

  A pointer reference walks the list in O(deg). If positions are stored as `Int`s instead, the `seq(pos)` decoder sorts, giving O(deg log deg), and positional insert renumbers (F-005: O(i)). **Not grade 1. With `Next`, not even polylog.**
- **Graph `dist(u, v)`** (C-3 §9.2's own row). This is BFS by IFP with a stage counter. Naive stage cost `Σ_i E(φ over X_i)` gives about `(#stages)·(n + m)`, against a BFS reference at O(n + m). That is grade ~n.
- **Graph `components()` with the new `nest`.**
  - The generic query returns the equivalence relation, which has `Σ|class|²` tuples: Θ(n²) on a path with `m = n − 1`.
  - Storing component ids instead (forgotten `Comp(v, c)`) needs split detection on `removeEdge`. Alternating add and remove of one bridge between two halves costs Θ(n) per operation, through bidirectional search to exhaustion and relabelling.
  - A fully dynamic connectivity reference is polylog amortised (Holm–de Lichtenberg–Thorup, UNVERIFIED (high)), so the grade is ≥ n/polylog.
  - 𝓡_v (`refs.py`: "doubly linked adjacency, DFS cycle check, Pearce–Kelly order") contains no connectivity reference. But §2.3 says any `R ∈ 𝓡(S)` refutes a claim "against 𝓡_v".

Whether G4's specifications include these observers is UNVERIFIED (C-3 lists `children(n)` and `dist` among the R1 instances). If they do, G4 is false as stated. **Edit (I6):** restrict G4 to the operations and observers F-005 actually measured, and list `children`, `dist` and `components` as open rows.

---

## 3. Attacks on the new mechanisms (summary of §2 plus smaller items)

| Mechanism | Attack | Outcome |
|---|---|---|
| Frozen vs owner heads | Owner's three-step rogue run (R2-T1) | **Blocked** (MO3/MO4) |
| | Frozen K reads owner-mode data, or K's own constraints read it | The owner keeps a behavioural channel. Accommodation is protected by A3, but the prose is overstated (Z13) |
| | Version dispatch | Unbounded, not "a finite set fixed at registration" (Z13) |
| Run-defined references | Splay, tombstone, inf-over-histories, lazy deletion (R2 Y2) | **Blocked** by run-based charges |
| | Demonic n inflation; naming returned entities; observer output form | Open (Z11) |
| Transparent vs opaque | Presentation dependence; `Inv_S` need not be true | Z15 |
| Locality and read sets | Domain-dependent constraint (R2 Y7); parity variant | **Blocked** (§7) |
| | Non-formula checks | Open (Z3) |
| `forged` / `dead` | Forged argument (R2 Y10) | **Blocked** |
| | Meta-op constants; never-seen entity arguments | Z6, Z2 |
| Th-NV / Th-G | Pool + adaptive installation | Th-G false under that reading (Z7). Th-NV true but weak (Z17) |
| Logic family 𝓛0 | `L_all` (R2 Y20a) | **Blocked** by 𝓛0 |
| Conservative upgrades | Fuel flip | Z10 |
| Grant cascades | Orphaned veto (F-004) | **Blocked** by MO8 cascade. MC-T7 is the right target |
| Step fuel | Hint DoS (R2 Y13) | **Bounded** by fuel. Fuel semantics are incomplete (Z9) |
| Angelic choice as argument | S_tk (R2 Y17) | **Accommodated**, as intended (MC-T13). Demonic n inflation is a separate defect (Z11a) |
| `nest` | `components()` | Correct; cost grade ≥ n/polylog (Z12) |

### Z13. Frozen mode fixes code, not behaviour [Counterexample to a prose claim]

§1.2(c): version dispatch "allows upgrades among a finite set of behaviours fixed at registration. **Arbitrary code upgrade needs owner mode**."

**Instance.**
- A frozen register K has heads `Reg(v)` and `Tbl(a, b)`, both frozen and in `V_K`.
- `apply()` sets `v := b` where `Tbl(v, b)`.
- `setTbl(a, b)` has the guard `principal = owner` and replaces the row.

After registration, the owner can install any finite function: infinitely many behaviours, chosen later. With an L₀ interpreter for stored rule sets, which is plausible given IFP and counting [Informal argument], the owner can install arbitrary code. This is not an A failure: A2 requires S to list `setTbl` as an operation. But **Inv-FROZEN does not imply fixed behaviour**, and a third party who reads `mode = frozen` in `REL` learns less than §1.3 suggests.

The same applies to FS-10.2(2). K's own constraints on frozen heads may read **owner-mode** heads (MO5 allows own scopes that mix "owner-mode or registered in this commit"). So the owner keeps a switch, `Lock ∈ k`, that freezes or unfreezes the frozen head's writers through a constraint that can never be removed.

*Edit (N1):* restate §1.2(c) and L-3. Optionally define **frozen-closed**: `Rd(P_K) ∪ scope(C_K) ⊆ V_K`, all frozen.

### Z14. Th-K (FS-9.3) is ill-posed [Informal argument]

- If Γ′'s extra commits come **before** K's installation, condition (i) is vacuous, because `V_K` does not yet exist. The statement then also depends on how K's installation adapts to a different `Alloc` (Z7).
- If they come **after** σ₀, A's run class `Runs_τ(σ₀)` already contains them, and A3's universality gives the conclusion directly.

*Edit (N2):* state that Γ′ precedes installation and that K is allocator-uniform (B6).

### Z15. The transparent class depends on the presentation [Informal argument]

- `Inv_S` is optional (FS-13). Only declared invariants trigger T2. A presentation of the ordered tree that does not declare acyclicity (it is implied by reachability) has a transparent grade equal to "opaque plus projection heads".
- T1 projects `τ_S` literally, so a presentation with `Int` sibling positions forces O(deg) renumbering. One with `Next` does not.
- So **CoI(S) is a property of a presentation.** That is R1-X1/R2's presentation dependence, moved into the transparent class.
- FS-13 also does not require `Inv_S` to hold on S-reachable states. A false declared invariant makes transparency impossible for no reason.

*Edit (N3):* require `Inv_S` to hold on every S-reachable state. Define CoI per presentation and say so.

### Z16. Β₀'s closure excludes reasonable value operations on the visible set [Counterexample (witness-free) + Hypothesis]

**Instance.** A KV map with `append(k, s)`, which sets `v := v ++ s`, and observer `get(k)`.
- Every `Str` value in any query output is a code constant, an argument or witness string, or a stored one. No Β₀ operation produces a `Str`.
- After `put(k, "a"); append(k, "b")`, `get(k)` must return `"ab"`, so it must arrive as a witness, and A2 requires the guard to reject a wrong witness.
- With D = {"a", "b", w}, the structures for `w = "ab"` and `w = "aa"` agree on `=`, lexicographic `<`, and `len` (lengths 1, 1, 2; and `"a" < w < "b"` in both). Every L₀ guard over that local domain therefore accepts both, or rejects both.

So no K accommodates witness-free append. With extra witness strings, the question is open: is concatenation verifiable from `<`, `len` and `=` within A6-w? [Hypothesis: no.] Integer multiplication by an argument (`v := v·k`) is analogous [Hypothesis].

L-12 lists only "hashes, collations, floats". *Edit (N4):* add concatenation and multiplication to L-12.

---

## 4. Vacuity in both directions

**Accepted but should not be (hidden power).**
- **Non-generic observers on bounded-entity S** (Z7) under the adaptive reading.
- **Exponential per-step host work at grade n** for demonic S (Z11a).
- **Grade-1 claims that any principal can defeat** (Z11e). This is power to *degrade*, not to compute, but it makes "grade" silent about non-cooperation, which was C-4's central premise.
- **Y4's dynamic class** remains accepted. C-4 concedes it (G2), and this is not counted against it.

**Rejected but reasonable.**
- **Every visible structure with unbounded `Str` or `Int` values** (Z1). This one is decisive on its own.
- **Graph, tree and table operations on absent entities** (Z2), under the per-run reading.
- **KV `append`** (Z16), and multiplication by an argument [Hypothesis].
- **At grade 1:** tree `children`, graph `dist` and `components` (Z12).

---

## 5. Would the 15 §8 theorems justify freezing? (Z17) [Informal argument]

| Target | Stands for | Gap |
|---|---|---|
| MC-T2 (Inv-ID, Inv-NORES) | core identity hygiene | True only under reading R-out and with `C` restricted to heads. False under R-in (Z6). The model must fix the reading, and the frozen text must match it |
| MC-T3 (Inv-SEAL, Inv-FROZEN) | "frozen means the owner cannot change K" | Proves code fixity, not behavioural fixity (Z13) |
| MC-T4/T5 (locality, frame) | context independence | True of formulas. Context independence also needs the non-formula checks (Z3) |
| **MC-T6** | FS-9.2 dependence | **False as stated** (Z3, four instances) |
| MC-T8 (consent) | Y9 closed | `H_g ∪ C_g` confinement is true and does not prevent laundering (Z5) |
| **MC-T10(b,c)** (Th-G) | the robust separator | **False or vacuous** depending on unstated quantifier order (Z7) |
| MC-T11 (Th-NV) | PROTOCOL non-vacuity: "rules out the unrestricted host of F-001" | Meets the letter. It shows only that accommodated `RegF f` are computable, which any foundation with a computable language (for example R2's C-3δ) also satisfies. The burden of separation falls on Th-G, and Th-G is fragile |
| MC-T12 (KV correctness) | Y1 resolved; A non-empty | Unless values are unbounded, it misses Z1. KV has no entities, so it misses Z2 |
| MC-T13 (S_tk) | Y17 | Fine for correctness. Silent on Z11a |
| MC-T14 (fuel) | Y13 | Needs a total E₀. The Lean deep embedding will *choose* the missing cases of Z9, and those choices become de facto frozen semantics without appearing in FS |
| MC-T15 (T-UPG) | Y20b | Correctness part fine. Verdict changes (Z10) not covered |
| *(none)* | Y2/Y3 (R2 blocker #2) | **No cost theorem is required.** MC-T16 is "should". FS-12, about a third of FS and the replacement for a former blocker, would be frozen with no machine-checked definition and no instance |
| *(none)* | A for an entity-bearing visible structure | No graph, tree or table target. Each of these would have exposed Z1/Z2 |

**Conclusion [Informal argument].** Proved as stated, the §8 list would show that the *core* is well-behaved. It would not show that the relation is satisfiable for the visible set (Z1, Z2), that the guarantees advertised to extensions hold (Z3, Z5), or that the main separator holds (Z7). *Edit (B-§8):*
- re-state MC-T2, MC-T6 and MC-T10 per B3, B5 and B6;
- add **MC-T12′**: a KV map with unbounded `Str` values;
- add **MC-T20**: directed graph correctness relation, including `removeVertex` on an absent vertex and `addEdge` with an absent endpoint;
- add **MC-T21**: a state-kind grant cannot install a constraint mentioning `principal`/`invoked` (B4);
- promote MC-T16 to *must*, at least as Lean definitions of runs, `wlive_R` and output references for one reference.

---

## 6. Frozen-core relevance

Under `validation/PROTOCOL.md` ("must not … use hidden capabilities; … hide functionality in opaque encodings"), every under-specification above is a choice that a Stage-D construction could make in its own favour:

- pick the per-state ι and map entities to head Idents (Z2);
- install adaptively against the allocator (Z7);
- choose E₀ charges for unbound negation, or the meaning of "forward" in TC, to stay inside fuel or inside a grade (Z9);
- choose decoder charges and reference output forms (Z11c);
- choose whether code constants are live (Z6);
- choose how runs name entities (Z11b).

Each would be a dispute at validation time about what the frozen text "means". That is the failure mode a freeze exists to prevent.

---

## 7. Attacks that failed (C-4 survives)

| Attack | Why it fails | Label |
|---|---|---|
| R2-T1 owner rogue run against a frozen head | MO3 needs owner mode or `regc`. MO4 needs owner mode. `SEAL` facts on frozen heads are never deleted | Informal argument |
| `domain_dependence_breaks_frame` and its parity variant | D is computed from `F|heads(φ)` only, and quantifiers, Num and IFP range over it. Locality is by construction | Informal argument (MC-T4 target) |
| Y3 DP-table witness under ∀R∃K | Against R★, which frees its table, A6-w caps the witness and A6-s caps stored state. L₀ quantifiers and IFP tuples range over D, so one invocation cannot run a T-step computation when `|D| ≪ T`. Β₀ terms create values only in query outputs | Informal argument |
| Forged argument ABA (R2 Y10) | Step 3 | Informal argument |
| Orphaned veto (F-004) | MO8 cascades; MO6's owner branch | Informal argument |
| Store-wide brick through meta heads | No formula names a meta head (FS-5.2, MO5) | Informal argument |
| `NAME` squatting (R2 Y14) | Per-principal namespaces; only the owner of `r` | Informal argument |
| Hint DoS (R2 Y13) | Fuel is per grant and enforced by the core, provided E₀ is completed (Z9) | Informal argument |
| `L_all` (R2 Y20a) | 𝓛0 | Informal argument |
| S_tk rejection (R2 Y17) | Demonic outcomes need only one reachable success | Informal argument |
| Witness smuggling through chunks, foreign storage, or uncheckable advice (R2 Y22) | A3's universality and sealing, unchanged from C-3 | Informal argument |

---

## 8. Verdict

### 8.1 Verdict

**Not freezable as-is.** The defects are definitional and local. **C-4 is freezable after the minimal edits in §8.2**, followed by re-targeting §8 and proving it. None of them touches the architecture: core sealing, trust grades, local-domain semantics, read sets, `forged`/`dead`, run-based costs with ∀R∃K, and the transparent/opaque split all stay.

Without B1 and B2, the accommodation relation is unsatisfiable for every visible structure with unbounded values (Z1), and for the graph, tree and table under the per-run reading (Z2). That is the same kind of vacuity R2 found in C-3 (Y1), in the opposite direction from F-001.

### 8.2 Minimal edits, clause by clause

**Blocking: must be in the frozen text.**

| Id | Clause | Edit | Fixes |
|---|---|---|---|
| B1 | FS-5.1, FS-7 step 2, FS-14 (correctness relation), FS-1.4 | `bound := (β₀, β₁)`, with `|w|_bits ≤ β₀ + β₁·|args|_bits`. No cap on args. `tooLarge` iff Wsig mismatch or the witness exceeds the bound. Word counts (FS-1.4) are used only in FS-12 | Z1 |
| B2 | FS-14 A2–A5, FS-13, M-in | State A per run prefix `(ρ_{<t}, σ_t, ι_t)`. A3/A4 quantify over arguments whose entities are in `dom(ι_t)`. `ι_t`'s range excludes head, program, guard and grant Idents. Pick and state one treatment of entities outside `dom(ι_t)` | Z2 |
| B3 | FS-5.2, FS-7 step 7, FS-9.2, FS-10.2(5), §1.3 | Require `W ⊆ Rd`. `dead(i)` iff `i ∉ live(F|Rd(o)) ∪ minted`. The FS-9.2 dependence list adds `Alloc ∩ idents(args ∪ w)`, `{SEAL(h, o) : h ∈ W(o)}`, and guard order. FS-10.2(5) adds "or changes the sealing of a head in `W(P_K) \ V_K`". Re-state MC-T6 | Z3 |
| B4 | FS-4.1/FS-8 (new definition), FS-6 MO5, §6 Y12 row | A *state constraint* is a sentence with only `h^post`, Β₀ and equality atoms (no `principal`, `invoked`, pre, ins or del). `kind = state` requires one. Inv-STATE and the installation-check claim refer to it | Z4 |
| B5 | FS-2.3, FS-6 (new general rule), §4.1 → FS-6 | `live(F)` counts Idents in every component of every fact, including code constants, `H` and `C`. Every Ident in a meta-operation's arguments must be in `live(F_working)` or minted earlier in the batch, or else `unauthorized`. `H` and `C` are registered heads | Z6 |
| B6 | FS-6 (batch placeholders), FS-14 A0/A1, FS-15 G1b, §5.3, MC-T10 | Placeholders for Idents minted earlier in the batch, and for results of earlier installation commits. A0: `∃K ∀allocator`, with K an allocator-uniform strategy and code constants ⊆ Γ's Idents ∪ K's heads and programs. A1: S-entities are Idents, so π̂ = π. Th-G is stated on α-images of K-reachable states. MC-T10(c) uses an S with unbounded entity creation | Z7 |
| B7 | FS-3 `GUARD`, FS-7 step 8 | Add a core-assigned sequence number to `GUARD`, or return the set of failing constraints | Z8 |
| B8 | FS-12.7, FS-4.3, FS-12.6 | A total E₀ table (construct × binding pattern; equality binders; `∀` as `¬∃¬`; "forward" is the cost until the target is reached or the search is exhausted; relation-variable indexes). `Num = {0, …, |D|^a}`. Index maintenance is charged per index | Z9 |
| B9 | FS-12.2, FS-12.5, FS-12.6, FS-11 M-out | Output references `(t, j)` in run arguments. References write observer outputs in a canonical serial form. Fixed per-combinator decoder charges | Z11(b, c) |

**Important: should be in the frozen text, or recorded as named limitations if not.**

| Id | Clause | Edit | Fixes |
|---|---|---|---|
| I1 | FS-6 MO5/MO7, §6 Y9 row | Co-scope heads must be frozen at grant time, with their writer set recorded in `GRANT`. Drop "owner-mode" from MO5's co-scope condition. "Writers" becomes "invokers of writer programs" | Z5 |
| I2 | §5.4 (ii), FS-12.7 | Fuel is counted in E₀ steps forever for L₀ formulas (or `E′ = E₀` on L₀) | Z10 |
| I3 | FS-12.4 | `n_t` is measured on the reference's abstract trajectory (or `min(host, reference)`) | Z11a |
| I4 | FS-1.4, FS-12.3, L-14 | `w` in FS-1.4 is the host's word size. Either define `w_ρ` without `T_R`, or restate L-14 ("polylog") as unestablished | Z11d |
| I5 | FS-14 A6, or a new L-24 | Either measure A6 on host runs that interleave arbitrary admitted commits, or state that grades are cooperative-run grades | Z11e |
| I6 | FS-15 G4 | Restrict G4 to the operations measured. Add open rows for tree `children`, graph `dist`, and `components()` (grade ≥ n/polylog against dynamic connectivity, UNVERIFIED (high)) | Z12 |

**Non-blocking: prose.**

| Id | Clause | Edit | Fixes |
|---|---|---|---|
| N1 | §1.2(c), L-3, FS-10.2(2) | "Frozen fixes code, not behaviour." Optionally define *frozen-closed* | Z13 |
| N2 | FS-9.3 | Γ′ precedes installation; K is allocator-uniform | Z14 |
| N3 | FS-13, CoI | `Inv_S` must hold on S-reachable states. CoI is per presentation | Z15 |
| N4 | L-12 | Add string concatenation and integer multiplication | Z16 |

**§8 (theorem list).**
- Re-state MC-T2, MC-T6 and MC-T10 (B3, B5, B6).
- Add MC-T12′ (KV map with unbounded `Str` values), MC-T20 (directed graph with absent-entity arguments), MC-T21 (the state-kind installation check).
- Promote MC-T16 to *must*, at minimum as Lean definitions of runs, `wlive_R` and output references, with one reference instance.

After these edits, an R4 pass should be limited to checking that B1–B9 are applied consistently in FS, and that the Lean Model-C4 encodes the same choices.

---

## 9. Claim index

| Claim | Label |
|---|---|
| Z1, Z3, Z4, Z5, Z8, Z10, Z11a, Z11e, Z13 (against §1.2(c)), Z16 (witness-free instance) | Counterexample |
| Z2, Z6, Z7 | Counterexample (reading-dependent: per-run ι; R-in `live`; adaptive installation) |
| Z9, Z11b, Z11c | Counterexample of under-specification (the clause does not determine a value) |
| Z11d, Z12, Z14, Z15, Z17, §6, §7 | Informal argument |
| L-14's polylog bound not established; concatenation and multiplication not verifiable within A6-w | Hypothesis |
| Whether a fact-encoded Euler-tour certificate with a *local* check exists (bears on L-6 and Z15) | Unresolved (inherited from C-3 §9.4) |

**Citations** (nothing newly verified here):
- Holm, de Lichtenberg and Thorup, fully dynamic connectivity in polylog amortised time: UNVERIFIED (high).
- Immerman–Vardi, Cai–Fürer–Immerman, Trakhtenbrot: UNVERIFIED (high), as recorded in the repository.
- Pătraşcu–Demaine: VERIFIED (repository status), used only by reference to F-005.
