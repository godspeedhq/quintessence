# BI-5: Trace-Identity Event Store TR(Σ, D) (blind invention B5) against C-4.12 v1

| Item | Value |
|---|---|
| Frozen version | C-4.12 v1, `foundations/frozen/C-4.12-v1/C-4.12.md`, tag `freeze/C-4.12-v1` (commit 3b97afc) |
| Challenge | B5 of `validation/disclosed/blind-invention/inventions-v1.md`; family parameters: a finite alphabet `Σ` and a reflexive, symmetric `D ⊆ Σ × Σ` |
| Lean | `Quintessence.Validation.BI5.Run` (`formal/lean/Quintessence/Validation/BI5/Run.lean`): template `K_TR`, concrete runs on L0E for `Σ = {a,b,c}`, `D = id ∪ {(a,c),(c,a)}` (B5's example). Checked with `scripts/leancheck.ps1`: errors 0, not killed, peak 2261 MB (167 s); no `sorry`/`admit`/`axiom`/`native_decide` |
| **Outcome** | **Not accommodated (inherent)**, on the literal reading of B5's observation `eq(t, t′)` as a query that takes a second trace `t′` from the client (§1, reading R-b). FS-13 has no argument type for a trace, and a trace packed into one `Str`/`Int` cannot be decoded by L₀ over the closed Β₀ [IA, §4]. **Everything else in B5 is accommodated (informal) for every finite `(Σ, D)`**: `append`, `undo`, `undoEvent`, `before`, `proj_A`, `foata`, `count`, and B5's identity semantics, with **canonical storage** (trace-equivalent histories give identical fact sets, MC instances). On the alternative reading R-a (`eq` is the state-identity predicate, not a client query) the outcome would be **Accommodated (informal)**: frozen, opaque, strict. The orchestrator should adjudicate the reading (§1) |

Isolation caveat (PROTOCOL Stage A): the sealed file was outside the repository and its hash was committed before the freeze. That does not prove the file was never read, and it does not remove the model's prior knowledge of Mazurkiewicz traces and Foata normal forms.

## 1. B5 as an FS-13 subject `S_TR(Σ, D)`, and the reading of `eq`

**The identity crux.** B5's state is a trace class, and its events are named by `(kind, occurrence index)`, derived from the structure, not from a stored key. FS-13's identity notion ("an entity persists iff the same Ident is in `ents` of both states") is about Idents.
- **Events are not made entities.** If `append` minted an Ident per event, `ab` and `ba` (independent) would reach states that differ by which Ident names which event. FS-13 does not quotient by renaming, so the abstract state would be **finer** than the trace class, violating B5's "state identity is a trace class".
- Instead, **event identity is a value pair** `(a : Str, k : Int)`. It is canonical: every representative word gives the same `(a, k)` for the same event. `ents(s) = ∅`. With this choice FS-13's Ident model is simply not used, and B5's derived identity becomes **value equality**.

**Subject.**
- `τ_TR = {Ev(a : Str, k : Int), Le(a : Str, i : Int, b : Str, j : Int)}`. This is B5's dependency poset `dep(t)`; letters are `Str`.
- `Σ_S := {dep(t) : t ∈ 𝕄(Σ, I)}`. Since `t ↦ dep(t)` is injective (a trace is determined by its labelled dependency order [Known]), **structure equality is trace equality**.
- `Inv_TR`:
  - (T1) dependent-labelled events are `Le`-comparable;
  - (T2) `Le((a,i),(a,j)) ↔ i ≤ j`;
  - (T3) `Le` is a partial order on `Ev`;
  - contiguity: `Ev(a,k) → k ≥ 1 ∧ (k = 1 ∨ Ev(a,k−1))`.

  `dep` is written with constants (`D` is finite). The generating condition, that `Le` is the reflexive-transitive closure of its dependent pairs, also holds on every `dep(t)` and is TC-expressible. It is not needed as an `Inv_S` entry.
- `init`: the empty trace.

| Op | Arg | Ret | Fail (priority) | Outcome |
|---|---|---|---|---|
| `append` | `(a : Str)` | `()` | `Unknown` (a ∉ Σ; **presentation label**, forced by FS-13 totality over `Str`) | `t·a` |
| `undo` | `(a : Str)` | `()` | `NotLast` | `u` with `t = u·a` |
| `undoEvent` | `(a : Str, k : Int)` | `()` | `NotMaximal` | as `undo`, when `k = |t|_a` and `(a,k)` is maximal |

For `a ∉ Σ`, `undo` and `undoEvent` fail with their own labels, since `a` has no events, so no further label is needed.

| Observer | Arg | Out (presentation) |
|---|---|---|
| `before` | `(a, i, b, j)` | set of `Str`, size ≤ 1: `{"<"}`, `{">"}`, `{"co"}`, or `∅` for ⊥. B5 leaves `before(x, x)` unspecified; it is fixed as `∅` (interpretation) |
| `proj_A` | `Bool^{|Σ|}` (characteristic vector of `A ⊆ Σ`, possible because Σ is finite) | the projected trace as its **dependence relation** `{(a,i,b,j) : a,b ∈ A, (a,b) ∈ D, (a,i) ≤ (b,j)}`. This is canonical for a trace over `(A, I∩A²)`; for a D-clique `A` it is a total order, i.e. the word |
| `foata` | `()` | **map** `h ↦ step_h` (set of letters). B5 says "sequence of steps". The decoder library has no "sequence of sets" (`seq` needs one tuple per position), so the sequence `(S₁..S_m)` is presented as the map `{1..m} → sets` (same information; codomain re-presented) |
| `count` | `(a : Str)` | `Int` |
| `eq` | see below | `Bool` |

**Two readings of `eq(t, t′)`.**
- **R-b (literal; adopted for the outcome).** B5 lists `eq` among the Observations, which are "queries that do not change the state". The store's state is `t`, so `t′` is a client argument.
  - FS-13's `Arg` admits only atom tuples, so `t′` can only be passed packed into one atom (a word as a `Str`, or a Gödel number). §4 argues that no template can then decide `[w′] = t`.
  - **Not accommodated (inherent).**
- **R-a.** `eq` is B5's identity predicate: "eq identifies exactly the ≡_I classes … neither coarser … nor finer" (obligation 1).
  - Under FS-13 this is discharged by `Σ_S` being the set of traces with structure equality, together with A2 forcing `α` onto the right class.
  - `K_TR` meets it in the strongest form: equal host fact sets (§3).
  - **Accommodated (informal).**

R-b is adopted because it is the text's literal classification and the stricter reading, and because the protocol forbids bending the invention towards an easier one. If the orchestrator prefers R-a, the result reads *Accommodated (informal)* with everything in §2–§6 unchanged.

## 2. Template `K_TR(Σ, D)` (τ = frozen; κ = opaque; ν = strict)

**Representation: vector clocks and Foata levels, every value a trace invariant.**
- `Ev(a, k, h)`: event `(a,k)` lies in Foata step `h` (its height in `dep(t)`).
- `Clk(a, k, b, c)`: the down-set of `(a,k)` contains exactly `c ≥ 1` events labelled `b ≠ a`. The own-letter count is implicit (it is `k`), and zero counts are not stored.
- `Last(a, n)`: `|t|_a = n ≥ 1`.

Order is read from the clocks: `(a,i) ≤ (b,j)` iff `a = b ∧ i ≤ j`, or `a ≠ b ∧ ∃c. Clk(b,j,a,c) ∧ i ≤ c`.

**Script.** One meta-commit `[register([[Str,Int,Int],[Str,Int,Str,Int],[Str,Int]], frozen), installOp(append), installOp(undo), installOp(undoEvent), seal ×9]`. `V_K = {Ev, Clk, Last}`.

**`append(a)`.** Guard `Unknown := ⋁_{x∈Σ} $1 = x`. Let `n := |t|_a`, read from `Last` (0 if absent). The new event `(a, n+1)` gets:
- `h = 1 + max{level(last_d) : d D a}`, or 1 if there is none;
- `c_b = max{c_b(last_d) : d D a}` for each `b ≠ a`.

Correctness: the down-set of the new event is `{x} ∪ ⋃_{d D a} ↓last_d`, because each letter's events form a chain. `Last(a)` is replaced by `n+1`. All maxima are FO (`∃ … ∧ ¬∃ larger`), and `n+1`, `h+1` are Β₀ output terms.

**`undo(a)`.** Guard `NotLast := ∃n. Last(a,n) ∧ ¬∃b m c. Last(b,m) ∧ b ≠ a ∧ Clk(b,m,a,c) ∧ c ≥ n`. Since clocks are monotone along each letter's chain, `(a,n)` is maximal iff no **last** event of another letter is above it. It deletes the event's `Ev`, `Clk` and `Last` facts and writes `Last(a, n−1)` if `n ≥ 2`. Other events' facts are unchanged, because a maximal event is in no other down-set.

**`undoEvent(a, k)`.** The same, with guard `NotMaximal := Last(a,k) ∧ maximal`.

**Observers** (FO over `V_K`):
- `before`: three tagged disjuncts over the clock order.
- `count`: `{n : Last($1,n) ∨ (n = 0 ∧ ¬∃m. Last($1,m))}`.
- `foata`: `{(h, a) : ∃k. Ev(a,k,h)}`, decoded with `nest_map(1)`.
- `proj_A`: the dependent `≤`-pairs between `A`-events. This equals the projection's dependence relation: dependent pairs are ordered the same way in every representative, hence also in the projection.

`α(θ, σ) := (Ev = {(a,k) : Ev(a,k,·)}, Le = clock order)`, a function of `F|V_K` (A1(i)). `W_K ≡ ∅`. `in` is the identity (atoms; `A` as a `Bool` vector). `rz` maps an admitted invocation of a program to its operation and argument. `λ_o(ℓ) := {fail(ℓ)}`. `Λ_w := {malformed}`.

**Why opaque.** T1 requires `Le` to be stored literally. A transparent variant `K_TR^tr` that stores `Le` must insert the new event's whole down-set on every `append`, which is `Θ(n)` facts. A vector-clock reference does it in `O(|Σ|²)` = O(1) for fixed Σ. So the transparent variant loses a factor `n` in `wbits_H` (wc, coop) [IA]. This is a per-presentation **cost of inspectability** `CoI ≥ n` (FS-14; L-28).

## 3. Proof obligations

| Obligation | Status |
|---|---|
| A0 installation | **MC instance** (`P3_install`, `P3_σ0_reachable`); general: informal |
| A1 (i)–(iv) | by definition (`α` reads `F|V_K`; `ents = ∅`) |
| Run invariant (the facts encode `dep(t)` with exact clocks and Foata levels) | informal: induction over `append`/`undo` as in §2; frozen `V_K` with only the three sealed programs (Inv-SEAL, Inv-FROZEN) |
| A2 (every admitted commit realises B5's outcome, by any principal) | informal; **MC instance**: `run3_agrees` checks 16 steps covering every label, `a ∉ Σ`, undo to empty and beyond. At every step it compares success/failure, the label, and `α(σ′)` (events and full order) against a reference that keeps a **representative word** and computes `dep` by brute-force closure (no shared code with the template) |
| A3 (a), (b) | informal; MC instances in the same run (`Unknown`, `NotLast`, `NotMaximal`) |
| A4 | informal; **MC instances** at the states reached by `abc`, `abca`, `bcacb`: `before_s1/s2/s3` (`before` on all 36 pairs of 6 event names, including absent events and `x = y`), `count_s1/s3`, `foata_s1/s2/s3`, `proj_s1/s3` (`proj_A` for 5 sets `A`), and `example_abc` (B5's own example: `a < c`, `b` concurrent with both) |
| A5 | trivial (`ents = ∅`) |
| **Canonical storage** (B5 obligations 1, 3, 4) | **MC instances**: `canonical_ab_ba` (`ab` and `ba` give **equal fact sets and Alloc**); `canonical_abc` (`abc`, `bac`, `acb` equal; `abc` ≠ `cab`; **`abc` ≠ `bca`**, see §7.5); `distinct_ac_ca`; `cancel_ab_undo_a` (right cancellation). General: informal (every stored value is a trace invariant) |
| B5 obligation 2 (`undo` accepts exactly the maximal events) | informal; MC instances in `run3_agrees` |
| `eq` under R-b | **impossible** [IA, §4] |
| Reachability of every run state | **MC** (`run3_reachable`) |

## 4. Why `eq(t, t′)` with a client trace cannot be accommodated [IA]

- FS-13 offers no trace-valued argument. A trace of unbounded length can be passed only packed into one `Str` (letters as bytes) or one `Int`.
- Β₀ has `=`, `<`, `len`, `+`, `−` only (FS-1.3, L-12). L₀ builds no new strings, and an IFP ranges over the fixed local domain. So a query's answer depends on the argument `s` only through its type over `D` (order position among `D`'s strings, finitely many `len`-comparisons, equalities). There are at most `p_Q(|D|)` such types.
- Take `Σ = {a, b, c}` with `a I b` and `c` dependent on both, and `t = [(ab)^m c]`. Its representatives are the `binom(2m, m)` shuffles of `a^m b^m`, followed by `c`. Within the `Str`s of length `2m+1`, the lexicographic intervals between representatives contain non-representatives (for example `c` placed earlier).
  - A correct `Q_eq` must therefore separate `≥ binom(2m,m)` maximal intervals, so `p_Q(|D|) ≥ 2^{Ω(m)}` while `size(α) = O(m²)`.
  - The extra `D`-values would have to be stored `Str`s. They can enter only through arguments or witnesses, which programs cannot check: checking would need decoding.
  - Under `Runs_τ` (any principal may invoke), a forged witness string of equal length, order-adjacent to an honest one and with no `D`-value between, gives an isomorphic evaluation structure. So it is admitted whenever the honest one is, and A4 then fails.
  - Storing exponentially many strings would also exceed any polynomial `space_H`.
- The `Int` packing fails in the same way: there is no division, and only finitely many `+`-terms per query.
- The weakest step is again the unstated genericity of L₀ under order- and length-preserving bijections of `Str` values fixing the constants. FS-4.4's 𝓛1 covers Idents only, and the lemma is not machine-checked. This is the same gap as BI-6 §4.

## 5. The ten evaluation dimensions

1. **Information**: the trace, losslessly (Foata levels plus clocks determine `dep(t)`).
2. **Identity**: state identity = trace class, as equal host fact sets (MC instances). Event identity `(a,k)` is stable under `append`, and under `undo` for every event except the one removed (MC instance via `run3_agrees`'s α comparisons).
3. **Relationships**: the order, through clocks.
4. **Operational completeness**: every operation and observer, **except `eq` under R-b**.
5. **Semantic correctness**: §3.
6. **Invariants**: `Inv_TR` holds of `α` by construction (opaque, so T2 is not required); no own constraints.
7. **Composability**: frozen-closed K. Not exercised.
8. **Computation** (E₀-steps, χ = coop, informal): `append`/`undo` cost `O(|Σ|^4)`-bounded FO work per step with the clock layout. Each maximum is "bind through a `Last`/`Clk` atom first, then compare", so it is independent of `n` given hash indexes (FS-12.7 (A1)). `before`/`count` cost O(1); `foata` and `proj_A` cost `O(output)` up to `|Σ|`-factors. The grade claim **g = 1 (wc, coop)** against a vector-clock annotated reference is [Conj/IA]: no FS-12 inequality was checked. χ = nc is unvalidated (L-96).
9. **Storage**: `O(|Σ|)` facts per event, against `O(|Σ|)` words per event in the reference.
10. **Failure semantics**: `Unknown`, `NotLast`, `NotMaximal`, deterministic and atomic (MC instances).

## 6. Interpretation choices

- `eq`: readings R-a and R-b (§1); R-b is adopted.
- Letters are `Str`; `append(a ∉ Σ)` fails with the presentation label `Unknown`.
- `before(x, x) = ⊥` (∅).
- `foata` is a map `step index ↦ set`, not a sequence: the library has no sequence-of-sets decoder.
- `proj_A` returns the projected trace as its dependence relation, with `A` given as a `Bool` vector.

## 7. Findings for Stage E

1. **No structured arguments** (same root as BI-6 §7.1). FS-13 `Arg` admits atom tuples only, and M-in's sequence translation has no carrier for observers (L-70).
2. **Derived identity works when it is canonical.** Value-named events plus invariant-only storage give FS-13 state equality = trace equality, with no use of Idents. Minted event Idents would have broken it. This is evidence that FS-13's Ident-based identity is safe to bypass, but not to use, for structural identities.
3. **Decoder gap:** there is no sequence of sets (or of groups) in the decoder library.
4. **CoI**: the transparent presentation of a poset store costs a factor `n` against clocks.
5. **A slip in the invention text, found by the machine check.** B5's satisfiability example says "`[abc] = [bac] = [bca]` has `a < c`". `bca` places `c` before `a`, and `(a, c) ∈ D`, so `[bca] = [cab] ≠ [abc]`; the intended word is presumably `acb`. `canonical_abc` shows that the template (and the independent reference) separate `abc` from `bca`. This slip is in the illustrative example only. It does not affect B5's definitions, which are used as stated.

## 8. Limitations cited

L-12, L-70, L-28 (CoI per presentation), L-96, L-7. The general A2–A4 proofs are informal; Lean checks instances only.
