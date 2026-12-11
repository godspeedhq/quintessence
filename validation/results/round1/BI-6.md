# BI-6: Closure-Generated Concept Store CC (blind invention B6) against C-4.12 v1

| Item | Value |
|---|---|
| Frozen version | C-4.12 v1, `foundations/frozen/C-4.12-v1/C-4.12.md`, tag `freeze/C-4.12-v1` (commit 3b97afc) |
| Challenge | B6 of `validation/disclosed/blind-invention/inventions-v1.md` (no family parameter) |
| Lean | `Quintessence.Validation.BI6.Fragment` (`formal/lean/Quintessence/Validation/BI6/Fragment.lean`): a **fragment** only (bounded handles), concrete run on L0E. Checked with `scripts/leancheck.ps1`: errors 0, not killed, peak 486 MB (7 s); no `sorry`/`admit`/`axiom`/`native_decide` |
| **Outcome** | **Not accommodated (inherent).** B6's handles, and the arguments `Y`/`X` of `addObject`/`addAttribute`, are finite sets of unbounded size. FS-13 admits only tuples of atoms as arguments, and an observer query receives arguments only as `$i` atoms. So five of B6's six observers (`deref`, `leq`, `meet`, `join`, `implies`) cannot be stated in FS-13. Packed into one atom, they cannot be decoded by L₀ over the closed Β₀ [IA, §4]. `stemBase()` is a second, independent obstacle (§5; conditional on a cited result). The **identity semantics itself is not the obstacle**: handle re-anchoring is machine-checked on a bounded-handle fragment (§3) |

Isolation caveat (PROTOCOL Stage A): the sealed file was outside the repository and its hash was committed before the freeze. That does not prove the file was never read, and it does not remove the model's prior knowledge of formal concept analysis.

## 1. B6 as an FS-13 subject, and where the statement fails

**Choices that do not cause the failure.**
- `Obj` and `Att` are **value universes** (`Str`), not entities. B6's objects and attributes are named by the client (`addObject(g, Y)` fails with `Exists` if `g ∈ O`), so they are not minted. (BI-1 §1 records why client-chosen *Ident* handles cannot work on C-4.12 at all: Inv-ENT and step 8, `dead`.)
- `τ_CC = {Obj(g : Str), Att(m : Str), Inc(g : Str, m : Str)}`. `ents(s) = ∅`. `Inv_CC = [(C1) ∀g m. Inc(g,m) → Obj(g) ∧ Att(m)]`. (C2) is a theorem and (C3) concerns materialised concepts, which this presentation does not store (B6 flags both).
- **Concepts are values, not entities.** A concept is an observer output, the pair `(X, Y)` of finite sets. FS-13's `Out` has tuples and finite sets. A pair of sets returned by one query is presented as the tagged set `{("E", g) : g ∈ X} ∪ {("I", m) : m ∈ Y}` (one relation, decoder `set`). This loses nothing (the tag separates the two sides), but it is a presentation choice for the codomain.
- `removeObject`/`removeAttribute` of an absent element: B6 gives no failure, so it is a no-op.

**The step that fails.** FS-13: *"Each operation `o` has an argument domain `Arg_o`: tuples whose entity positions range over all of Ident, and whose value positions range over storable sorts"*, and *"`Arg_q` is built like `Arg_o`"*. A handle `η` is a tagged **finite set** `η ⊆ Att` (or `⊆ Obj`) of unbounded size. The arguments of `addObject(g, Y)`, `addAttribute(m, X)` and `implies(Y₁, Y₂)` are finite sets. None of these is a tuple of atoms. So, as written, **FS-13 cannot state B6's interface.**

| B6 item | Argument | Statable in FS-13? |
|---|---|---|
| `addObject(g, Y)`, `addAttribute(m, X)` | atom + finite set | no (set position) |
| `setIncidence(g, m, bit)`, `removeObject(g)`, `removeAttribute(m)` | atoms | yes |
| `deref(η)`, `leq(η₁, η₂)`, `meet(η₁, η₂)`, `join(η₁, η₂)` | handles (tagged finite sets) | no |
| `implies(Y₁, Y₂)` | two finite sets | no |
| `stemBase()` | none | yes (but see §5) |

**What the spec says about structured arguments.** FS-11.2 M-in mentions *"sequences to (position `Int`, element) relations; sets to relations"*. That presupposes set-valued arguments, which FS-13 does not admit, and §5 L-70 records that this part of M-in is not encoded. Even under the most generous reading of M-in, a relation has only one carrier into a program: the witness. `W_K(θ, F, arg)` may be any function of `arg` (M-wit), so it can copy `Y` into `WIT_1`. **An observer has no carrier.** FS-4.1 gives observer context the parameters `$i` only, and M-obs maps each observer to one query. So no reading of the frozen text gets a handle into `Q_deref`. This is an inconsistency, or at least a gap, between M-in and FS-13/FS-4.1. It is reported in §7 and not repaired here (frozen-core rules).

Restricting handles to a bounded size `k` (passing `k` atoms) **changes the invention**: B6 handles are arbitrary finite generator sets. §3 uses that restriction only to machine-check the identity semantics, and does not count it as accommodation.

## 2. Template construction for the parts that do go through (generous reading)

`K_CC` (τ = frozen, ν = strict). The script is one meta-commit: `register([[Str],[Str],[Str,Str]], frozen)`, three programs, five seals. Mint list `[Obj, Att, Inc, addObject, addAttribute, setIncidence]`.

- `addObject` (`Asig = [Str]`, `Wsig = [[Str]]`, `β = (2, 0, 1)`): guards `Exists := ¬Obj($1)`, then `Unknown := ∀m. WIT_1(m) → Att(m)`. Inserts `Obj($1)` and `{Inc($1, m) : WIT_1(m)}`. `W_K(θ, F, (g, Y)) := Y` if `Y ⊆ A`, and otherwise `{m₀}` for one `m₀ ∈ Y∖A`. This keeps the honest witness within the cap: `‖Y‖ ≤ ‖F|Att‖` when `Y ⊆ A`, and size 1 otherwise, so the honest failure is `Unknown` and never `tooLarge` (A3(b)). `Λ_w = {malformed, tooLarge}`. `addAttribute` is the dual.
- `setIncidence(g, m, bit)`: guard `Unknown := Obj($1) ∧ Att($2)`; `Dl = {($1,$2) : $3 = false}`, `In = {($1,$2) : $3 = true}`.
- `removeObject`/`removeAttribute`: delete the element and its `Inc` tuples (not in the Lean fragment).
- (C1) is enforced by construction. It also holds as the state constraint `∀g m. Inc^post(g,m) → Obj^post(g) ∧ Att^post(m)` (T2 trivially, installable on empty heads).
- **Observers, if a handle could be passed** (written for a handle given as a relation `H`):
  - intent-anchored: `inY₀(m) := Att(m) ∧ H(m)`, `inX(g) := Obj(g) ∧ ∀m. inY₀(m) → Inc(g,m)`, `inY(m) := Att(m) ∧ ∀g. inX(g) → Inc(g,m)`;
  - extent-anchored: the dual;
  - `meet`, `join`, `leq` and `implies` are FO over these;
  - all are evaluated on the **current** state, because an observer query reads the current state and nothing else (FS-4.1, M-obs).

  So obligation 1 ("never cached across mutations") and obligation 2 ("anchoring honoured") hold **by construction**, and obligation 3 holds by the closure definitions. The missing piece is only the channel for `H`.

## 3. Machine-checked fragment (bounded handles)

`Quintessence.Validation.BI6.Fragment`, kernel-checked closed computations on the L0E machine (`invoke L0E`, `metaCommitRL L0E`). It is not a proof over all reachable states.

| Lean name | Content |
|---|---|
| `install_ok` | the script meta-commit is admitted with mint list `[7..12]` |
| `run_ok`, `σ5_reachable` | `addAttribute m1`, `addAttribute m2`, `addObject(g1, {m1})`, `addObject(g2, {m1, m2})` (sets via `W_K`), `setIncidence(g1, m1, false)` are admitted; the final state is `ReachableL L0E` |
| `failures` | `Exists` takes priority over `Unknown`; `Y ⊄ A` gives `Unknown`; `setIncidence` on an unknown object gives `Unknown` |
| `run_reanchor` | **B6's own example.** Before the mutation, intent handle `{m1}` and extent handle `{g1, g2}` both denote `({g1,g2},{m1})`. After `setIncidence(g1, m1, 0)`, `{m1}` denotes `({g2},{m1,m2})` and `{g1,g2}` denotes `({g1,g2}, ∅)` |

Handles of size ≤ 2 are passed as two atoms (`qDerefI`, `qDerefE`); a singleton repeats its element.

## 4. Why packing a handle into one atom does not help [IA]

The only way to put an unbounded set into an FS-13 argument is to encode it in one `Str` (or `Int`). Β₀ has `=`, `<`, `len`, `+`, `−` and nothing else (FS-1.3, L-12): no substring, no division. L₀ evaluation over the local domain `D` depends on the argument `s` only through its **type** over `D`: its order position among the `Str` values of `D`, the comparisons of `len(s)` with the finitely many terms of the query, and equalities.

- For a fixed query `Q` with quantifier rank and term depth bounded by `Q`, the number of types realisable at a state is bounded by a polynomial `p_Q(|D|)`.
- Take the contranominal scale: `N` objects, `N` attributes, `Inc = ≠`. Every subset of `A` is an intent. The `2^N` intent handles therefore denote `2^N` pairwise distinct concepts, while `size(α) = O(N²)`.
- A correct `Q_deref` therefore needs `p_Q(|D|) ≥ 2^N`, so `F|V_K` must hold exponentially many distinct values.
  - (i) L₀ programs build no strings: new `Str` values enter only through arguments and witnesses.
  - (ii) A program cannot check that a witness string encodes a given set, since that needs decoding. Under the run class `Runs_τ`, which admits any principal's invocations, a forged association is admitted whenever the honest one is: swap an order-adjacent string of equal length, and the evaluation structure is isomorphic, so the verdicts of steps 5 and 9 are equal. A4 then fails on the forged state.
  - (iii) Even if a template could keep such a table, `space_H` would be exponential in `n` against a polynomial-space reference. That is not within any polynomial grade.

The argument is informal. Its weakest step is (ii), which needs a "genericity of L₀ under order- and length-preserving bijections of `Str` values fixing the constants" lemma. That lemma is not stated in FS-4.4 (𝓛1 is for Idents only) and is not machine-checked.

## 5. `stemBase()`: a second obstacle (conditional)

The Duquenne–Guigues basis is a set of implications `P → P″`, one per pseudo-intent `P`.

- A query returns a set of tuples of fixed arity `k` over `D`, so it has at most `|D|^k` tuples. `nest_set`/`nest_map` then give at most `|D|^k` groups.
- The number of pseudo-intents can be exponential in the size of the context [Known: S. O. Kuznetsov, "On the intractability of computing the Duquenne–Guigues base", J. UCS 2004; **UNVERIFIED (medium)**, recalled, not re-checked].
- So on such contexts no observer template over a polynomial-size `F|V_K` can return the stem base. A store that keeps it materialised meets (ii) and (iii) of §4.
- Separately, whether pseudo-intents can be enumerated in output-polynomial time is, to the author's knowledge, open [UNVERIFIED]. So even for contexts with a small stem base, PTIME definability in L₀ (𝓛2) is not established.
- This obstacle does not depend on §1. It would remain even if FS-13 admitted set arguments.

## 6. FS-14 clauses and the ten evaluation dimensions

Read on the generous-reading template of §2, restricted to what can be stated. The outcome is fixed by §1 and §4 regardless.

| Dimension / clause | Status |
|---|---|
| A0 installation | MC on the fragment (`install_ok`) |
| A1 abstraction (`α := F|{Obj, Att, Inc}`, identity) | informal; immediate |
| A2 soundness (ops) | informal for the five operations; MC instance (`run_ok`) |
| A3 completeness, failure priorities | informal; MC instance (`failures`) |
| A4 observations | **open / impossible** for `deref`, `leq`, `meet`, `join`, `implies` (no channel); **impossible** for `stemBase` on large stem bases (§5, conditional) |
| A5 identity | trivial (`ents = ∅`) |
| T1/T2 | `V_K = V_S`; (C1) as a state constraint. Informal |
| 1 information preservation | yes for the context; no for handle arguments |
| 2 identity preservation | concept identity is generator- and state-relative, and L₀ recomputes it per state. MC on the example (`run_reanchor`) |
| 3 relationship preservation | `Inc` stored as is |
| 4 operational completeness | **fails**: the interface cannot be stated (§1) |
| 5 semantic correctness | holds where statable (fragment MC) |
| 6 invariant preservation | (C1) by construction / constraint |
| 7 composability | not assessed (no accommodation to compose) |
| 8, 9 computation / storage | fragment: `deref` costs `O(|O|·|A|)` E₀-steps (two nested ∀), which matches a direct reference; ops `O(|Y|)`. Not graded. χ = nc unvalidated (L-96) |
| 10 failure semantics | `Exists` > `Unknown`, atomic (MC instance) |

## 7. Findings for Stage E (not repairs)

1. **Structured arguments are out of FS-13's reach** (missing expressiveness of the specification format). FS-13's `Arg` admits only atom tuples. M-in names a set/sequence translation that has no carrier for observers and no FS-13 counterpart (L-70). Any structure whose queries take a set, a sequence or a structured key fails at the statement stage.
2. **No `Str`/`Int` decoding in Β₀** (L-12) closes the packing workaround [IA, §4].
3. **Identity by generator closure is not the obstacle.** Generator-relative identity is exactly what an L₀ query computes: a fresh closure over the current state. This is evidence that FS-13's "identity = persistence of an Ident" (FS-13 *Identity*) is harmless for derived identities that are never stored as entities: such identities are simply not entities.
4. **Output-size bound of observers** (§5): a query's answer has at most `|D|^k` tuples, so any observer whose answer can be super-polynomial in the state is excluded.

## 8. Limitations cited

- L-12 (Β₀ closed).
- L-70 (M-in sets/sequences unencoded).
- L-96 (nc costs unvalidated).
- L-23 (visible-set bias: every visible structure takes atom arguments only).
- The genericity lemma for `Str` values needed by §4(ii) is not in FS-4.4 and not machine-checked.
