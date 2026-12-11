# BI-4: Matroid-Independent Store MI(M, w) (blind invention B4) against C-4.12 v1

| Item | Value |
|---|---|
| Frozen version | C-4.12 v1, `foundations/frozen/C-4.12-v1/C-4.12.md`, tag `freeze/C-4.12-v1` (commit 3b97afc) |
| Challenge | B4 of `validation/disclosed/blind-invention/inventions-v1.md`; family parameters: a matroid `M` on a **finite** ground set `E`, and an injective priority `w : E → ℕ` |
| Lean | `Quintessence.Validation.BI4.Run` (`formal/lean/Quintessence/Validation/BI4/Run.lean`): template `K_MI` (uniform in `(M, w)`), concrete runs on L0E for two instances. Checked with `scripts/leancheck.ps1`: errors 0, not killed, peak 3165 MB (289 s); no `sorry`/`admit`/`axiom`/`native_decide`. Kernel checks use `decide`/`decide +kernel` on closed terms |
| **Outcome** | **Accommodated (informal)** for **every finite matroid `M` and every injective `w`**: τ = frozen, κ = transparent (not strictly: `V_K ⊋ V_S`), ν = strict. The general obligations A1–A5 and T2 are argued informally. They are machine-checked only as **instances** (two matroids, two runs, all observers at selected states). Cost: χ = coop only, informal, and **vacuous per instance** (§6). Infinite `E` is excluded by B4 itself |

Isolation caveat (PROTOCOL Stage A): the sealed file was outside the repository and its hash was committed before the freeze. That does not prove the file was never read, and it does not remove the model's prior knowledge of matroid theory.

## 1. B4 as an FS-13 subject `S_MI(M, w)`

**Presentation choices** (each one is needed by the format, not by convenience):
- **Elements of `E` are atoms**, coded injectively into `Int` (any fixed coding). B4: "Elements of E have stable identity". Stable value identity is exactly what an atom has. They are **not** entities: they are not created by the store, and FS-13 entities must be allocated Idents (BI-1 §1 explains why client-chosen Idents fail). `ents(s) = ∅`.
- `τ_MI = {In(e : Int)}`. The state `S ⊆ E` is `In`.
- `Inv_MI` (L₀ sentences; the parameter enters as constants):
  - `(I_E)`: `∀x. In(x) → ⋁_{e∈E} x = e`;
  - `(I_Ind)`: `⋀_{C ∈ 𝒞(M)} ¬⋀_{c∈C} In(c)`, where `𝒞(M)` is the finite circuit list. "No circuit in S" is equivalent to `S ∈ ℐ`.
- `init`: `In = ∅` (B4: `S₀ = ∅`).
- **Totality over all of `Int` (FS-13), convention X.** B4's operations are stated for `e ∈ E`, but FS-13 argument positions range over the whole sort.
  - `insert(e ∉ E)` needs **no** convention: `S + e ⊄ E`, so `S + e ∉ ℐ`, and B4's own text gives `Dependent`.
  - `exchange(e ∉ E)`: `C(S, e)` is undefined in B4. **Convention X:** values outside `E` behave as **loops** (the extension of `M` by loops, which leaves `ℐ` unchanged). So `exchange(e ∉ E)` fails with `Loop`, `spans(x ∉ E) = true` and `circuit(e ∉ E) = {e}`. No new failure label is introduced.
- **`rank(A)` for arbitrary `A ⊆ E`.** FS-13 arguments are atom tuples, and a set is not one. Because `E` is **finite and fixed**, `A` is passed as its **characteristic vector**: `|E|` `Bool` arguments, in a fixed enumeration of `E`. This is faithful (a bijection between `2^E` and `Bool^{|E|}`). It works **only** because B4 requires finite `E` (contrast BI-6, where the sets are unbounded).
- Returns.
  - `exchange` returns "no eviction" or `f`. Presented as a set of `Int`: `∅` means no eviction, `{f}` means `f` was evicted.
  - `circuit(e)` returns `C(S, e)` or `⊥`. Presented as a set of `Int`: `∅` means `⊥` (no circuit is empty, so this is unambiguous).

| Op | Arg | Ret | Fail (priority) | Outcome |
|---|---|---|---|---|
| `insert` | `(e : Int)` | `()` | `Present` > `Dependent` | `S + e` |
| `delete` | `(e : Int)` | `()` | `Absent` | `S − e` |
| `exchange` | `(e : Int)` | set of `Int` | `Present` > `Loop` | as B4 (deterministic `w`-argmin eviction) |

| Observer | Arg | Out |
|---|---|---|
| `rank` | `Bool^{|E|}` (characteristic vector of `A`) | `Int` |
| `spans` | `(x : Int)` | `Bool` |
| `isBasis` | `()` | `Bool` |
| `circuit` | `(e : Int)` | set of `Int` |

## 2. Template `K_MI` (τ = frozen; transparent; ν = strict)

**Script.** `κ₁` is one meta-commit:

`[register([[Int],[Int],[Int,Int],[Int,Int],[Int]], frozen), installOp(load), installOp(insert), installOp(delete), installOp(exchange), seal ×7, installGuard(cInd), installGuard(cE)]`

- Mint list `[In, Elem, Circ, Prio, Evict, load, insert, delete, exchange, c_Ind, c_E]`.
- `κ₂` is the invocation of `load` (script placeholder `⟨1, 6⟩`).
- `V_K = {In, Elem, Circ, Prio, Evict}`, `V_S = {In}`, `η(In) = In`.

**Parameter as data, not as code.** The codes of `insert`, `delete`, `exchange` and of the observers `spans`, `isBasis` and `circuit` are **the same for every `(M, w)`**. The parameter enters at three points:
- `load`'s three constant queries. They insert `Elem = E`, `Circ = {(cid, x)}` (the circuit list) and `Prio = {(x, w(x))}`. `load` is sealed on these three frozen heads and nothing else is. Re-invoking it by any principal gives `Δ = ∅`, so it is a stutter (`GL_reload_noop`). The data heads are therefore constant after σ₀.
- The two T2 constraints. A T2 obligation must be valid **over all finite fact sets**, so it cannot rely on the contents of `Circ`; the constraints name the circuits as constants.
- `rank`'s arity `|E|` and its formula `inA` (size `O(|E|)`).

**Programs (core-executed logic: FO + IFP over the data heads).**
- `insert`: guards `Present := ¬In($1)`, `Dependent := Elem($1) ∧ ¬∃c. dep(c)`, where `dep(c) := Circ(c,$1) ∧ ∀x. Circ(c,x) → In(x) ∨ x = $1` (circuit `c` lies inside `S + e`). Inserts `In($1)`.
- `delete`: guard `Absent := In($1)`; deletes `In($1)`.
- `exchange`: guards `Present`, then `Loop := Elem($1) ∧ ¬isLoop($1)`. With `evict(f) := ∃c. dep(c) ∧ Circ(c,f) ∧ f ≠ $1 ∧ ∀g. (Circ(c,g) ∧ g ≠ $1 ∧ g ≠ f) → ∃p. Prio(f,p) ∧ ∀q. Prio(g,q) → p < q`:
  - `Dl = {In : evict}`, `In = {In($1)}`;
  - `Evict` is overwritten with `evict` (`Dl` = all of `Evict`, `In` = `evict`);
  - `Out = {f : Evict(f)}`, decoded with `set`.
  - On a reachable state `S ∈ ℐ`, so Lemma 3 gives a unique `C(S, e)` and `evict` has at most one element: the `w`-argmin.
- **Construction detail: the `Evict` register.** FS-7 step 10 evaluates `Out` on the **post**-state, where `f` is no longer in `In`. It cannot be recovered from `S′` alone: other outside elements can have a fundamental circuit through `e`. So the evicted element is also written to the auxiliary head `Evict`, and `Out` reads it. The cost is O(1) per `exchange`. The first Lean run caught this: `Out` read the post-state and returned `∅`. **Finding:** any operation that returns deleted data needs a return register in `V_K`.

**Own state constraints (T2).** `cInd := (∀x. In^post(x) → In^post(x)) ∧ ⋀_C ¬⋀_{c∈C} In^post(c)` and `cE := ∀x. In^post(x) → ⋁_{e∈E} x = e`. These are `η(I_Ind)^post` and `η(I_E)^post`, so the obligation `c ⇒ η(I)^post` is trivial. The first conjunct of `cInd` only keeps `scope ≠ ∅` (MO5) for a matroid with no circuits. Both hold on empty heads, so they pass installation.

**Observers** (`heads ⊆ V_K`):
- `spans := In($1) ∨ ¬Elem($1) ∨ ∃c. Circ(c,$1) ∧ ∀z. Circ(c,z) → z = $1 ∨ In(z)` (`x ∈ cl(S)` iff `x ∈ S`, or some circuit lies in `S + x` and contains `x`).
- `isBasis := ¬∃x. Elem(x) ∧ ¬In(x) ∧ ¬∃c. (circuit through x inside S + x)`: `S` is maximal independent, equivalently `|S| = rank(E)`.
- `circuit := {x : ¬In($1) ∧ ((¬Elem($1) ∧ x = $1) ∨ ∃c. dep(c) ∧ Circ(c,x))}`.
- `rank(A)`: **greedy basis as an IFP** over `(x : Int, b : Bool)`. `x` is decided once every smaller element of `E` (in `Int` order) is decided, and `b = true` iff `x ∈ A` and no circuit lies in `{chosen z < x} + x`. Then `rank = Σ_x[1 : X_∞(x, true)]`, an `Int`.
  - The output value must lie in the local domain, so the query names the constants `0..|E|`.
  - Greedy in any order yields a basis of `A`, and all bases of `A` have size `rank(A)`.
  - The order used is a fixed order on atoms, which FS-13 allows.
- Decoders: `bool` for `spans`/`isBasis`, `set` for `circuit`, `single` for `rank`.

`in` is the identity (atoms; `A` as its `Bool` vector). `W_K ≡ ∅`. `α(θ, σ) := {e : In(e) ∈ F}`. `rz` maps an admitted invocation of `insert`/`delete`/`exchange` to that operation and argument, and anything else (including `load`) to `stutter`. `λ_o(ℓ) := {fail(ℓ)}`. `Λ_w := {malformed}`.

## 3. Proof obligations

| Obligation | Argument | Status |
|---|---|---|
| A0 (i)–(v) | Script admitted; `α(σ₀) = ∅`; heads minted frozen by the script; seals only by script programs; no grants | **MC instances** (`U24_install`, `U24_load`, `U24_σ0_alpha`, `GL_install`, `GL_load`); general: informal |
| A1 (i) | `α` reads `F|In` | by definition |
| A1 (ii) | total | by definition |
| A1 (iii) | no Idents in `α` | trivial |
| A1 (iv) | `ents = ∅` | trivial |
| Run invariant | `V_K` frozen. `Elem`/`Circ`/`Prio` change only through `load` (Δ = ∅ after σ₀). `In` changes only through the three programs. `cInd`, `cE` hold (Inv-STATE, `C413.inv_stateE`). Foreign guards cannot exist (frozen, no grants at σ₀, Inv-FROZEN). So every K-reachable state has `S ∈ ℐ` | informal, from machine-checked core invariants |
| A2 | Each admitted invocation realises B4's outcome. Two nontrivial points: `evict` is the `w`-argmin of the unique circuit, and the `Evict` register returns it; `cInd` never vetoes an honest commit, because B4's preservation proof shows `S + e − f ∈ ℐ` | informal; **MC instances**: `run_U24_agrees`, `run_GL_agrees` compare every step (label or `α(σ′)` and the return) with a brute-force reference (`specOp`: subset enumeration, no shared code with the template) |
| A3 (a), (b) | Guards in priority order are exactly B4's failure conditions. Success is never vetoed (previous row) | informal; MC instances (same runs, which cover `Present`, `Dependent`, `Absent`, `Loop`, `e ∉ E` for both `insert` and `exchange`) |
| A4 | `spans`, `isBasis`, `circuit`: FO characterisations above. `rank`: greedy is correct for matroids | informal; **MC instances**: `spans`, `circuit` (for `x ∈ {1,2,3,4,9}`) and `isBasis` at states `GL_obs_0/6/7/9`, `U24_obs_2/7` (states pinned by `GL_states`, `U24_states`); `rank` against subset enumeration: `GL_rank_0` (`{1,2,3}`), `GL_rank_E`, `GL_rank_loop`, `GL_rank_34`, `GL_rank_empty`, `U24_rank_E`, `U24_rank_1` |
| A5 | `ents = ∅` | trivial |
| T1 | `R^α = F|In` | by definition |
| T2 | `cInd`, `cE` are `η(I)^post` | trivial; installation MC (`*_install`) |
| Reachability | every state of both runs is `ReachableL L0E` | **MC** (`U24_final_reachable`, `GL_final_reachable`) |

**B4's own obligations.**
1. Agreement with the oracle on every reachable state: A2/A4, informal; MC instances.
2. Fundamental circuits: `dep`/`circuit`. MC instances include `exchange 4` in `U24`, where `C = {1,3,4}`.
3. Eviction exactly by `w`: `evict`. `U24_exchange_example` is B4's own example, where `exchange(3)` on `{1,2}` evicts `2` because `w(2) < w(1)`.
4. `rank(A)` for arbitrary `A`, not only the current `S`: `rank` reads only `Elem` and `Circ`, and is checked against subset enumeration for several `A`, including sets with the loop.

## 4. The ten evaluation dimensions

1. **Information**: `S` is stored as is, and `M` and `w` are stored as data.
2. **Identity**: elements are atoms; value identity is stable.
3. **Relationships**: membership, dependence through `Circ`.
4. **Operational completeness**: all three operations and four observers, under convention X and the characteristic-vector presentation of `A`.
5. **Semantic correctness**: §3.
6. **Invariants**: `I_Ind` and `I_E` are enforced by own state constraints (T2) and never fire on honest commits.
7. **Composability**: a frozen-closed K (`Rd ∪ scope ⊆ V_K`), so FS-10.2's guarantees apply unconditionally. Not exercised in composition.
8. **Computation**, in E₀-steps, informal. Let `n_E = |E|` and `n_C` be the total circuit size.
   - `insert`, `exchange`: `O(n_C · n_E)` for `dep`, times `O(n_E²)` for the argmin in `exchange`.
   - `rank`: `O(n_E)` IFP stages, each `O(n_E · n_C)`.
   - None of these depends on anything but the parameter, because `|S| ≤ n_E`.
9. **Storage**: `O(n_E + n_C)` data facts plus `|S|`.
10. **Failure semantics**: deterministic labels in B4's priority order, atomic (FS-2.8). MC instances cover every label.

## 5. Interpretation choices (recorded, not hidden)

- **(X)** Non-`E` values are loops, needed for `exchange`, `spans` and `circuit` on `e ∉ E`. `insert(e ∉ E) = Dependent` is B4's literal text.
- `A ⊆ E` is passed as a `Bool` vector. This is possible because `E` is finite.
- `circuit`'s `⊥` is `∅`, and "no eviction" is `∅`.
- `exchange` returns the evicted element through the auxiliary register `Evict` (FS-7 step 10).

## 6. Costs (FS-12) and why they say little here

- **Per instance the grade is vacuous.** With `E` finite and fixed, `size(α) ≤ n_E` on every reachable state. Every per-step charge of `K_MI` is bounded by a constant `c(M, w)`, and so is every reference's charge. FS-12.9's `c` is existential **per claim**, so `K_MI` meets grade `g = 1` (wc, coop) against every `R ∈ 𝓡(S)` trivially. It would do so even with a far worse template, for example one that bakes in the whole `2^{n_E}`-state transition table. [IA]
- **Uniformity across the family is not expressible.** FS-12 grades are per subject `S`. "`K_MI` costs `poly(n_E, n_C)` per operation, against an oracle-based reference costing `O(n_E)` oracle calls" is the meaningful claim for B4 as a family, and FS-12 has no form for it. **Finding (FS-12 limitation):** for families with finite parameters, FS-12 cannot distinguish good from bad templates.
- χ = nc: not claimed (L-96, unvalidated).
- A6-w: `W_K ≡ ∅`, so `wit_H = 0`.

## 7. Limitations cited

- L-96 (nc unvalidated).
- L-7 (E₀ is syntax-order dependent: `evict`'s nested `∀g ∃p ∀q` is an upper bound).
- L-70 (set arguments; avoided here only because `E` is finite).
- L-103 does not apply (no history-dependent allocator is used; script mints are placeholders).
- The general A2–A4 proofs over all reachable states are **not** machine-checked. Only the instance runs above are.
- Resource note: one check of the whole module peaks at about 3.2 GB. A single `rank` observer check (an IFP over `Int × Bool`) costs about 0.7 GB of kernel memory, so the observer checks are split per state and per `A`, and states are not enumerated exhaustively.
