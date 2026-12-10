# F-005: Cost evaluation of C-3: a precise cost model, a measured prototype, and the cost of inspectability

**Classification:** each claim below is tagged **[Def]** (Definition), **[Exp]** (Experimental result: measured operation counts from the prototype), **[IA]** (Informal argument), **[Hyp]** (Hypothesis), **[Known]** (cited, with the verification status recorded in `research/prior-art/`).
**Date:** 2026-12-10
**Prototype:** `experiments/cost-model/` (Python 3, standard library only, fixed seed 20261210).
**Inputs:** `foundations/candidates/C-3.md` (§2.4, §8, §9, §10, §11, §13.1, §15), `research/counterexamples/R1-adversarial-review.md` (X3, X10, X11, X12), H-002, H-009, H-010, H-012, `research/prior-art/mathematical-foundations.md` (§7.3 Pippenger, §12 cell-probe), `research/prior-art/foundationdb.md` (§4, §11–13). Sealed material was not read.

**Possibility, feasibility and practicality are kept apart.** "Mathematically possible" means "a construction exists under C-3's definitions". "Computationally feasible" means "within a stated asymptotic grade of a reference". "Engineering practical" means constant factors and implementation effort, which only the measurements speak to, and only for this prototype.

## Summary

| # | Result | Class |
|---|---|---|
| 1 | **Machine model and charges** (§1.1–1.3). Word RAM, `w ≥ log N`, expected cost over internal coins, worst case over inputs. Charged: words written (logical/physical), cell probes, guard work, delta work, client work (always reported, never hidden), witness size, space. Overhead: per-op worst-case multiplicative grade with additive slack, or amortised iff the reference is amortised. | Def |
| 2 | **No dominant reference exists** (Proposition 1, via the VERIFIED Pătraşcu–Demaine bound). Measured on the visible set: `ref-linked` and `ref-ETT` are incomparable for tree `move` (≈5 words and O(depth) probes, against ≈250–400 words and O(log n) probes). | IA from Known; Exp |
| 3 | **Proposed canonical rule: the frontier-supremum grade** `sup_R inf_K`, approximated by a versioned, append-only reference set. Neither side can game it. | Def |
| 4 | **Under that rule, C-3's cost grade collapses to an interpreter overhead.** A sealed simulation of any RAM reference inside L (Proposition 2) gives this, conditional on Hyp-F5-1. Cost then cannot separate C-3 from the thin core. "Inspectability" has to be a property of the *construction*. | IA, conditional on Hyp |
| 5 | **Map, table, graph (C-3 §10.1, 10.2, 10.4):** grade 1 with hashed indexes, flat in n from 10² to 10⁵. Read amplification ≈2–4× (map/table) and ≈7–10× (graph mutations) against the reference. Physical write amplification 0.7–7× (a value update rewrites a fact: 7 words against 1). Storage 0.4–0.9× logical, 0.8–1.9× physical. | Exp |
| 6 | **Tree (C-3 §10.3).** The asymptotic claims are confirmed: path build is O(1) per insert with the C-3 hint (D1-style LFP grows as n^1.98 per insert, i.e. Θ(n³) total, which confirms R1-X11); positional insert is O(i); `move` is O(depth). **Constant-factor mismatches** (not in C-3): the guard and C5 both walk the ancestor path (2×), and C7 walks once per inserted `Next` fact (2×). **A fixed upward hint turns path build into Θ(n²)**. The hint-free bidirectional search matches the best hint everywhere it was measured. | Exp |
| 7 | **Cost of inspectability (C-3 / thin core, probes):** ≈0.6–3.7× for map and table, ≈1.5–6.7× for graph, ≈6× for positional insert against `ref-linked`, ≈3500× against `ref-OST` at degree 10⁵ (the deg/log deg grade). For `move` on deep trees: 2.9× against `ref-linked` but **131× against `ref-ETT` at n = 10⁵**, growing as depth/log n. | Exp |
| 8 | **Stored witnesses.** The rank witness for tree `move` fails A6-b, as C-3 conjectured (6.8×10³ words per move against 5 at n = 10⁵). It also fails **A6-w**, which C-3 did not note (2×10⁴ witness words). A topological-rank witness for DAG edges (Pearce–Kelly computed by the client) is grade 1: 5.6× probes against the Pearce–Kelly reference, flat to 10⁵. Its witness of ≈9 words is under the reference's ≈15 words written, so A6-w holds. | Exp |
| 9 | **Scoping (Rq-CTX).** For Δ-seeded constraints, unscoped dispatch costs only +1 probe per constraint. For full re-check constraints it costs Θ(n) on unrelated commits. A seal written without its trigger, combined with unscoped dispatch, bricks every other extension (measured). | Exp |


---

## 1. The cost model, made precise

### 1.1 Machine model [Def]

- **M1 (word RAM).** Both the reference `R_S` and the host (C-3 core plus construction K, or C-3β plus library) are programs on a word RAM with word size `w ≥ ⌈log₂ N⌉`, where `N` bounds the number of identities ever minted (`|Alloc|`), the number of memory cells in use, and every stored value. That is the trans-dichotomous assumption, so an `Ident`, an address, a counter and a label each fit in one word. A value of `b` bits takes `⌈b/w⌉` words.
- **M2 (unit cost).** Reading or writing one word, and word arithmetic and comparison, each cost 1.
- **M3 (randomisation).** Both sides may use internal coins (hashing). Costs are **expected over the implementation's own coins** and **worst case over states, arguments and operation sequences**. Both sides get the same allowance. If the host gets hashing and the reference does not (or the reverse), grades shift by Θ(log n), which is exactly the factor between C-3 §10's "O(log n) per probe" and the measured O(1) per probe below.
- **M4 (the host is a RAM program too).** C-3's C_Δ (§9.1) is an *abstract charge*, not a machine. To compare against `R_S`, the host's cost is the RAM cost of a concrete evaluator `E` running the commit. C_Δ is then a **specification of E's cost**. That E meets it is C-3's hypothesis (§9.1 "Implementability"), and the prototype does not test it (§2.1).

### 1.2 What is charged [Def]

For one operation `op` on a reachable state `s` with `n = |α(s)|`:

| Symbol | Quantity | Host side | Reference side |
|---|---|---|---|
| `W(op)` | **words written**: cells whose content changes. Bits written `= w·W` | split into `W_log` (fact words: an inserted fact of arity a = a words, a deleted fact = 1 word) and `W_phys` (`W_log` + index entries + the private `Alloc` mark) | field writes |
| `P(op)` | **cell probes**: words read | one per index lookup, plus one per fact returned, plus one per membership test | one per field or pointer read |
| `G(op)` | **guard work**: the part of `P` spent in program guards and in-scope constraints | measured separately | not defined (the reference's own checks are part of its code) |
| `D(op)` | **delta work**: the part of `P` spent computing the delta (position walks, etc.) | measured | n/a |
| `C(op)` | **client work**: witness search outside the trusted core | measured, **not** charged to A6-t, but always reported | n/a |
| `|w|` | **witness size** in words | measured | n/a |
| `Sp(s)` | **space**: words in use | `Sp_log` = Σ arity over facts; `Sp_phys` adds index entries | live words |

`T(op)` (RAM time) is `≥ P + W` and within a constant of it for every implementation here. The prototype reports `P` and `W`, not wall time.

**Why `C(op)` must be reported [IA].** R1-X11 showed that "TC is forced" moved work from the delta into the evaluator, where A did not count it. Witnesses move work from the evaluator to the client. If client work goes unreported, stored-witness constructions look cheaper than they are, for the same reason.

### 1.3 Overhead notions [Def]

Let `X ∈ {W_log, W_phys, P, Sp}`, `H` the host and `R` the reference.

- **Worst-case multiplicative grade with additive slack.** `H` has grade `(g, a)` against `R` on `X` iff there is a constant `c` such that, for every reachable `s`, every `op` and every `arg`: `X_H ≤ c·g(n)·(X_R + 1) + c·a(n)`. C-3's A6-b is the case `a(n) = log n` bits, which is 1 word under M1. A6-t and A6-q are the case `a = 0`.
- **Amortised grade.** For every operation sequence `op₁ … op_k` from `init`, with `n` the largest abstract size along it: `Σ X_H ≤ c·g(n)·Σ (X_R + 1) + c·k·a(n)`. **Rule:** if `R`'s bound is amortised (hash-table doubling, link-cut trees, splay trees), then `H` is compared amortised. If `R`'s bound is worst case, then `H` must be compared worst case. Comparing an amortised host against a worst-case reference silently relaxes the clause.
- **Observed grade.** In the experiments, for each `n`: `ratio_X(n) = mean X_H / mean X_R` over a fixed workload. The **fitted exponent** of `ratio(n)` over `n ∈ {10², …, 10⁵}` is reported where it is informative. An exponent near 0 is consistent with grade 1. A positive exponent is a lower bound on the grade *for that workload*, not a proof.
- **Amplification [Def].** *Read amplification* = `P_H / P_R`. *Write amplification* = `W_H / W_R`, given both logical and physical. *Storage amplification* = `Sp_H / Sp_R`. All are per operation (or at end of workload for space) against the same reference.

### 1.4 How the reference is fixed

**Proposition 1 (no dominant reference) [IA from Known].** There is a specification `S` for which no implementation is within a constant factor of every other implementation on every operation. So "the best reference" is not a well-defined single implementation.

*Argument.* Take `S` = dynamic partial sums over `n` cells (`update(i, δ)`, `prefix(i)`). Two references are `R₁`, a plain array (`update` O(1), `prefix` O(n)), and `R₂`, a prefix-sum array (`update` O(n), `prefix` O(1)). An `R*` within a constant of both on every operation would have `update` and `prefix` both O(1). That contradicts the Ω(log n) cell-probe lower bound on `max(t_u, t_q)` for partial sums (Pătraşcu–Demaine 2006 [Known, VERIFIED in `mathematical-foundations.md` §12.1]), since RAM time is at least the number of cell probes. ∎

**Visible-set instance [Exp].** The prototype measures two incomparable references for the tree's `move` (E3c):
- `ref-linked` (parent pointers and linked siblings) writes ≈5 words and probes O(depth);
- `ref-ETT` (Euler tour in a treap) probes O(log n) but writes ≈150–250 words.

Neither dominates. Positional `insertChild` (E3b) shows the same with `ref-array` against `ref-OST`.

**Consequences [IA].**
1. A rule "use the best known reference" names a *set* (a Pareto frontier), not an implementation.
2. With a single challenger-chosen `R`, accommodation is a three-place relation `A(F, S, R)`. C-3 §13.1 already notes that the verdict moves with `R`.
3. The rules that are easy to state are each gameable or ill-defined:
   - "Simplest reference" relaxes the clause, because naive references are slow. It also depends on the description language.
   - "Accommodator's reference" is gameable (C-3 §2.4).
   - "Optimal reference" does not exist (Proposition 1).

**Proposed canonical rule: frontier-supremum grade [Def].** Let `𝓡(S)` be the set of all word-RAM implementations of `S` under M1–M3. Define

  `grade_X(F, S) := sup_{R ∈ 𝓡(S)} inf_{K} overhead_X(K, R)`,

where `K` ranges over constructions admitted by F's permitted mechanisms and `overhead_X` is the least `g` of §1.3.

- **Not gameable by the challenger.** A sloppy `R` only lowers the inner overhead, and `sup` ignores it.
- **Not gameable by the accommodator,** who does not choose `R`.
- **The accommodator may use a different construction per reference** (`∀R ∃K`). This is what Proposition 1 forces. A single `K` within `g` of every `R` would itself be a near-dominant implementation, and Proposition 1 rules that out in general.
- **Claims under this rule are universal statements** ("for every RAM implementation R …"). They are refuted by exhibiting a single `R`.

**Practical, checkable approximation [Def].** Keep a versioned, **append-only** reference set `𝓡_v(S)` per specification in the repository. Each entry records its code, its cost bounds, and whether they are amortised or worst case. Grade claims are stated as `sup` over `𝓡_v`, with the version recorded. Appending a reference can only *raise* a grade, so claims are monotone and never silently improve. The remaining discretion is completeness of `𝓡_v`, and every claim is optimistic exactly to that extent. The prototype's `refs.py` is a seed for `𝓡_v` of the four visible structures. It is a research artefact, not a frozen set.

**Proposition 2 (the frontier-supremum grade of C-3 is bounded by an interpreter overhead) [IA; conditional, see Hyp-F5-1].** Suppose L can simulate T steps of a fixed RAM program within a single program invocation at C_Δ cost O(T·π(n)). Here π is the per-step probe overhead: O(1) with hashed indexes, O(log n) with ordered ones. Then for every `S` with a RAM reference `R`, C-3 admits a construction `K_R` with grade O(π(n)) against `R` on time and O(1) on words written.

*Construction.* R's memory is held as facts `Mem(a, x)` in a sealed vocabulary. Each S-operation is one program whose delta query simulates R's code. Entities get minted `Ident`s, related to addresses by facts `Ent(i, a)`. Invariants of S are enforced *by sealing alone*: only R's code writes `Mem`, and R is correct. Correctness of R is the off-core obligation, as in C-3 §9.3.

*Why A holds.*
- A2 by sealing and correctness of R.
- A1 and A4 by decoding through `Ent`.
- A5 by `Ent`.
- A6-b because `W_K = O(W_R)` facts.
- A6-w trivially: there is no witness.
- A6-t by the hypothesis.

**C-3 already accepts interpreters in L (R1-X12, C-3 §12 "Accepted and bounded").** What is new here is the **cost** consequence.

**Consequence [IA].** C-3 §11.2 showed that C-3β's accommodation relation collapses to "S is RAM-implementable". Under the frontier-supremum rule, and assuming Hyp-F5-1, **C-3's cost grade collapses in the same way**, up to π(n). So the cost clause cannot be what distinguishes C-3 from C-3β. The measured "cost of inspectability" (§4) is then the price of **transparent constructions**: representations whose relations mean something to third parties, and whose invariants are declared as constraints over those relations, as in C-3 §10. The core does not impose that price. **"Inspectability" must be defined as a property of the construction** (for example, α is a projection, and S's invariants appear as installed constraints) **if the cost of inspectability is to be a non-trivial quantity.** This sharpens C-3 §11.4(c) and §15 Q7.

**Hyp-F5-1 [Hyp].** There is a member of 𝓛 and an evaluator meeting C_Δ in which a deterministic T-step RAM simulation (with "latest write to address a before step t" resolved by an ordered index probe) costs O(T·log T) rule instances. **Status:** untested. The prototype cannot test it, because its programs are Python plans, not L formulas (§2.1). If it is false, Proposition 2 fails and the gap measured in §4 may be partly intrinsic to C-3.

---

## 2. The prototype [Def]

### 2.1 What it is, and what it is not

`experiments/cost-model/`:

| File | Content |
|---|---|
| `meter.py` | Probe and word counters, split by phase (`guard`, `delta`, `constraint`, `apply`, `client`, `obs`, `ref`) |
| `core.py` | C-3-style core:<br>• fact store with per-column hash indexes and a private monotone `Alloc`<br>• `invoke` = C-3 §4 steps 2–7: guards on the pre-state; delta; mint; constraints evaluated on a pre/post overlay **only when the delta touches their scope**; apply<br>• seals as O(1) constraints using `invoked(o)`<br>• generic, structure-agnostic recursive checks: seeded reachability, hint-free bidirectional search, full re-check (Kahn), and D1-style semi-naive LFP materialisation |
| `structs.py` | C-3 §10 constructions:<br>• KV map with `count` witness<br>• table (columnar with row identity, candidate key, NOT NULL, `Sum` witness)<br>• ordered tree (`Node`, `Root`, `Label`, `Child`, `First`, `Next`, constraints C1–C7, optional `Rank` witness)<br>• directed multigraph, with optional DAG constraint: seeded / bidirectional / naive, or a stored topological-rank witness `TRank` whose new ranks are computed by the client with Pearce–Kelly |
| `refs.py` | Metered references:<br>• chained hash table with doubling<br>• table with hash key index and running sum<br>• tree: linked, array, order-statistic treap (`OST`), Euler tour in an implicit treap (`ETT`)<br>• graph: doubly linked adjacency, DFS cycle check, Pearce–Kelly order |
| `run.py` | Workloads E1–E5. Writes `results/results.md` and `results/results.json` |

**Limits.** These bound every conclusion drawn from the measurements.
1. **Guards, constraints and deltas are hand-compiled goal-directed plans, not L formulas.** The measured host cost is what C_Δ *charges* for a given plan or hint. It is not what a generic L evaluator achieves. C-3's implementability hypothesis (§9.1) is untouched.
2. **Correctness checks performed:**
   - every reference/host pair runs the same operation sequence, and accept/reject counts are asserted equal;
   - map, table and graph results are compared (`get`, `size`, `SUM`, `reachable`);
   - the tree is cross-checked node by node against `ref-linked` after 300 inserts and 500 positional moves (E3, "PASS").
3. **Π0, grants and the installation check** (C-3 §2.3) are not modelled. Extensions are installed directly. Only per-commit costs are measured.
4. **Concurrency is not modelled.** All runs are serial.
5. **References are textbook structures metered by hand-placed counters.** A counting slip would change constants, not exponents.

### 2.2 Reproduction [Def]

```
cd <repo root>
python experiments/cost-model/run.py           # full run, n ∈ {10², 10³, 10⁴, 10⁵}; writes experiments/cost-model/results/results.{md,json}
python experiments/cost-model/run.py --quick   # n ∈ {10², 10³}; about 30 s; writes results-quick.{md,json}
```

- **Environment:** Python 3.15.2, standard library only.
- **Determinism:** all randomness comes from `random.Random(20261210 + f(n))`. The outputs are operation counts, and CPython's `hash` on `int` and `tuple` is unsalted, so the counts are identical across runs and machines. Two full runs gave identical tables.
- **Run time:** the full run takes about 11 minutes, of which the deep-tree `move` and capped naive variants take most. Wall time is not a reported metric.
- **Caps:** expensive variants are capped (marked "skipped (cap)") so the full run finishes in minutes. Caps are listed in `run.py`.

---

## 3. Measurements against C-3's claimed bounds [Exp unless tagged]

Numbers are per-operation means at the largest measured `n`. The full tables are in Appendix A. "Ratio" means C-3 divided by the named reference.

### 3.1 Key-value map (E1) and table (E2)

| C-3 §10 claim | Measured | Verdict |
|---|---|---|
| `put`/`remove`: ≤ 2 (+1 count) Δ facts; O(\|k\|+\|v\|+log n) bits; O(log n) work; grade 1 against a BST and log n against a hash reference | ≤ 4 logical words, 7 probes, **flat from 10² to 10⁵**. Against the chained-hash reference: probes 2.1–3.6×; physical words 0.7× (new key) or **7×** (value update: delete and insert a fact against an in-place word write) | **Consistent.** Grade 1 even against the hash reference, because the prototype's indexes are hashed. C-3's "log n" grade is an artefact of its O(log n)-per-probe C_Δ assumption [IA; M3] |
| `get`/`next` O(log n) | 2 probes (0.86× of the reference) | consistent (hashed) |
| `size` O(1) with witness; O(n) without | 1 probe; 0.75·n probes (75 000 at n = 10⁵) | consistent |
| Table `insert` O(arity·log n); key check seeded | 21 probes, 9 logical words; ratio 3.7× probes and 1.3× words | consistent, grade 1 |
| Rejected duplicate-key insert | 19 probes against 2.4 (8×). The delta is computed before the constraint rejects it | **not in C-3:** rejection is the most read-amplified operation. A guard-first plan (key check as a program guard) would reduce it |
| `update`/`delete` where key = c | 16 and 20 probes; 3–3.7× the reference; physical words 3.75–5.5× | consistent, grade 1 |
| `SUM` O(1) with witness / O(n) | 1 / 0.75·n | consistent |

### 3.2 Tree (E3a–E3c)

| C-3 claim (§9.2, §10.3) | Measured | Verdict |
|---|---|---|
| Path build by `insertChild`: O(n) total under C_Δ (against Θ(n³) for C-D1) | `hint` and `bidir`: guard work 24 per insert, flat to 10⁵ (total 2.4×10⁶). `lfp` (D1-style): per insert ~n^1.98, so Θ(n³) total (9×10⁶ guard probes at n = 300). `naive` (Kahn): ~n^0.96 per insert | **Confirmed, both directions.** R1-X11 reproduced. |
| Hint "upward from parent or downward from a fresh child" | A **fixed** upward hint (`up`) gives ~n^0.95 per insert, so **Θ(n²) total**. That is the right hint for `move` and the wrong one for `insertChild` | **Mismatch in emphasis.** C-3 §9.4 says grades "depend on hint quality". The measured penalty is a full factor n. Hints must be per seed or per program, **or** the evaluator must use the hint-free bidirectional search, which matched the best hint in every measurement (E3a, E3c) [Exp]. [IA] Bidirectional alternation costs at most about 2·min of the two one-sided searches |
| `insertChild` at position i: O(i) walk + O(1) C5 + O(i) C7 seed | delta (position walk) 102 885 probes at deg 10⁵ (2 probes per `Next` step × mean i ≈ deg/2). Constraints ≈ 2× the walk (205 811), because **C7 walks back once per inserted `Next` fact (two of them)** | Asymptotically consistent. **Constant ≈3× the walk, not stated in C-3.** Ratio against `ref-linked` is 6.0, flat |
| Grade against an order-statistic reference: deg / log deg | C-3 308 696 probes against `ref-OST` 86.9 at deg 10⁵ (**3 550×**). At deg 10³: 2 934 against 54 (54×) | **Confirmed** (the deg/log deg growth is visible) |
| `move`: O(depth(p′)) for C5 + O(i) | broom (deep) tree: 32 843 probes at 10⁵ against `ref-linked` 11 263 (**2.9×**). **The program guard `cycle` and constraint C5 both perform the upward walk**: the guard+constraint work is ≈2× the reference's single walk, plus local checks | Asymptotically consistent. **The 2× duplication is not in C-3.** A guard that implies a constraint cannot be recognised by the core |
| `move` against link-cut / Euler-tour references: grade depth / log n | C-3 against `ref-ETT`: 2.6× (10³), 9.4× (10⁴), **131× (10⁵)** on the broom. On random trees (depth O(log n)) C-3 is *cheaper* than `ref-ETT` (0.31×) | **Confirmed.** The gap is exactly C-3's "O(depth / log n)" |
| Rank witness: "`move` may re-rank a whole subtree: fails A6-b" [Conj] | broom n = 10⁵: **6 813 logical words per move** against 5.3 for `ref-linked`; witness 20 748 words (mean); rank values stayed ≤ 18 bits (no X3-style growth of atom size on this workload) | **Confirmed. New: it also fails A6-w** (the witness exceeds `c·(|arg| + wbits_R + log n)` for every constant c, because it grows with n). On random trees it is grade 1 with constant ≈4–7× in words |
| Euler-tour witness: `move` in O(log n) bits [Conj] | Not constructible on the core here (the "one segment move" check is §9.4 [Unres]). The `ref-ETT` *reference* writes 150–400 words per move (treap split/merge), growing like log n | **Partial evidence about bits only.** If a fact-encoded Euler tour writes what the reference writes, then against `ref-linked` (≈5 words) it is at grade log n with a constant ≈70 on bits written. So no single construction is at grade 1 against both references (Proposition 1 in practice) |

### 3.3 Graph (E4a, E4b)

| C-3 claim (§10.4) | Measured | Verdict |
|---|---|---|
| `addNode`/`addEdge`: ≤ 4 facts, O(log n); reference O(1); grade log n | 7 logical words (4 facts), **20 probes flat**, against 2 probes and 11 words for the doubly-linked reference | **Grade 1 with hashing, but read amplification 10×.** Every new fact is seeded through FD, existence and seal checks |
| `removeNode` cascade, degree d: O(d log n) | 44 probes, 16 logical words at mean degree ≈4; 7.6× probes and 2.2× physical words | consistent |
| `reachable`: O((n+m) log n) | 1.5–2.3× BFS on the reference, flat | consistent, grade 1 (hashed) |
| *(not in C-3)* DAG-guarded `addEdge`, generic seeded search | `seeded` 86 and `bidir` 58 probes against `ref-dfs` 32.5 at n = 10⁴ (2.7× and 1.8×). `naive` (Kahn): Θ(n) per attempt (6 755 at 10³) | Grade 1 against the DFS reference on this workload |
| *(not in C-3)* DAG with stored topological rank (client Pearce–Kelly) | core 167 probes against `ref-pk` 28.7 at 10⁵ (5.8×), flat from 10³. Physical words 3.2×. **Witness 9.6 words < 15 words written by the reference, so A6-w holds.** Client search adds 66 probes (not core work) | **Grade 1. A stored witness that passes all of A6.** The stored-witness pattern (§9.3) works when the witness changes in proportion to the reference's own writes |

### 3.4 Context (E5)

| C-3 claim | Measured | Verdict |
|---|---|---|
| Rq-CTX (cost half) needs scoping; scoping is semantically redundant for state constraints (§2.3) | KV `put` with an n-node tree installed. Scoped: 5 guard probes regardless of n. Unscoped with Δ-seeded tree constraints: 6. **Unscoped with full re-check tree constraints: 468 / 4 467 / 13 512 at n = 10² / 10³ / 3·10³** | **Confirmed, refined.** Scoping is load-bearing for cost only when constraints are not Δ-seeded. Seeding alone already gives O(#constraints) per unrelated commit |
| Seal = `(∃ head ∈ V touched) → invoked ∈ P` | Ablation: a seal written as `invoked ∈ P` (dropping the trigger) under unscoped dispatch rejects the first commit of an unrelated extension with `violation(seal)` | **Consistent, and it shows why the trigger matters.** C-3 says scoping matters semantically for transition constraints. **Authority constraints are a second case:** scoping is what supplies their trigger |

---

## 4. The cost of inspectability, quantified [Exp]

Thin core (C-3β) = the reference plus 1 probe per operation, plus 1 word per writing commit (§2.1). By construction it has grade 1 against its own reference; C-3 §11.2 argued this, and here it holds by definition. Ratios are C-3 / thin at the largest n measured.

| Structure, op | probes C-3 / thin | words(phys) C-3 / thin | words(log) C-3 / thin | n |
|---|---|---|---|---|
| map `put` (new key) | 1.8 | 0.71 | 0.36 | 10⁵ |
| map `put` (update) | 2.1 | 3.5 | 1.5 | 10⁵ |
| map `remove` | 2.4 | 2.3 | 1.0 | 10⁵ |
| map `get` | 0.60 | n/a | n/a | 10⁵ |
| table `insert` | 3.2 | 1.25 | 0.59 | 10⁵ |
| table `update` | 3.0 | 3.7 | 1.7 | 10⁵ |
| table `delete` | 2.6 | 3.0 | 1.2 | 10⁵ |
| graph `addEdge` | 6.7 | 1.25 | 0.58 | 10⁵ |
| graph `removeNode` | 6.5 | 2.1 | 0.77 | 10⁵ |
| graph `reachable` | 1.5 | n/a | n/a | 10⁵ |
| DAG `addEdge` (rank witness vs Pearce–Kelly) | 5.6 | 3.0 | 1.3 | 10⁵ |
| tree positional insert vs `ref-linked` | 6.0 | 2.0 | 0.91 | deg 10⁵ |
| tree positional insert vs `ref-OST` | 3 512 | 0.11 | 0.05 | deg 10⁵ |
| tree `move`, random tree, vs `ref-linked` | 4.7 | 2.9 | 1.2 | 10⁵ |
| tree `move`, random tree, vs `ref-ETT` | 0.31 | 0.05 | 0.02 | 10⁵ |
| tree `move`, deep tree, vs `ref-linked` | 2.9 | 3.0 | 1.3 | 10⁵ |
| tree `move`, deep tree, vs `ref-ETT` | **131** (9.4 at 10⁴; 2.6 at 10³) | 0.05 | 0.02 | 10⁵ |

**Reading the table.**
- **[Exp]** For maps, tables and graphs, the cost of inspectability is a **constant** factor of about 2–7 on probes and 1–4 on physical words, flat in n over three decades. Most of it is the per-fact FD, existence and seal checks, and the per-column index entries.
- **[Exp]** For trees, the cost depends on which reference is chosen. It is constant against pointer references and polynomial against the best references: deg/log deg for positional insert, depth/log n for `move`. The worst observed ratio is 3 512.
- **[IA]** Under the frontier-supremum rule (§1.4), the measured grade for C-3's *transparent §10 constructions* is therefore ≥ depth/log n for `move` and ≥ deg/log deg for positional insert. Proposition 2 says this is not a lower bound for C-3 itself: an interpreter construction may close it, conditional on Hyp-F5-1. It *is* the price of keeping the representation transparent with declared, generic constraints, which is what C-3 §11.4(c) asked to be measured.
- **[IA] Feasibility against practicality.** All C-3 constructions measured are *computationally feasible* (polynomial; grade 1 for three of the four structures). Their *engineering practicality* at constant factors of 2–7× in reads is comparable to layered systems over an ordered KV store, which also pay index and constraint maintenance in extra reads and writes (`foundationdb.md` §11–13 [IA]: derived structures as redundant data maintained per transaction). No FoundationDB figures are claimed.

---

## 5. Read, write and storage amplification per construction [Exp]

Against the reference named; n = 10⁵ unless stated. "log/phys" = logical/physical words.

| Construction | Read amp (probes) | Write amp log / phys | Storage amp log / phys | Main source |
|---|---|---|---|---|
| Map (`kv` + `count`) | 2.1–3.6 (mutations); 0.86 (`get`) | 0.39 / 0.78 (new key); 3.0 / 7.0 (update); 1.5 / 3.5 (remove) | **0.42 / 0.84** | update = delete fact + insert fact; 2 index entries per fact; count fact rewritten |
| Table (columnar, key, `Sum`) | 3.0–3.7; 8 (rejected insert) | 0.63 / 1.33 (insert); 2.5 / 5.5 (update); 1.5 / 3.75 (delete) | **0.90 / 1.81** | one fact per cell + row fact; key, NOT NULL and orphan checks per cell |
| Tree vs `ref-linked` | 6.0 (positional insert); 2.9–5 (`move`) | 1.0 / 2.2 (insert); 1.4–1.5 / 3.4–3.5 (`move`) | **1.40 / 2.80** (7 fact words per node against 5) | C7 per-seed walk; guard/C5 duplicate walk; 6 fact kinds per node |
| Tree vs `ref-ETT` / `ref-OST` | 131 (deep `move`); 3 550 (positional insert) | 0.02 / 0.05; 0.05 / 0.11 | 0.41 / 0.82 vs `ref-ETT` (17 words per node) | O(depth) and O(i) walks against O(log n) |
| Tree with `Rank` witness | 7.9 vs `ref-linked` (deep, `move`) | **1 276 / 2 977** (deep, `move`) | 1.80 / 3.60 (one extra `Rank` fact per node) | whole-subtree re-rank |
| Graph (`Vtx`, `Edge`, `Src`, `Tgt`, `ELab`) | 10 (`addEdge`); 7.6 (`removeNode`); 1.5 (`reachable`) | 0.64 / 1.36 (`addEdge`); 0.81 / 2.19 (`removeNode`) | **0.88 / 1.76** | 4 facts per edge against one 7-field record |
| DAG with `TRank` witness vs `ref-pk` | 5.8 | 1.4 / 3.2 | one `TRank` fact per vertex (not separately tabulated) | re-ranked vertices × incident-edge checks |

**[IA] General pattern.**
- Logical storage is *at or below* the references. Facts carry no pointers, and the references pay for next/prev pointers and hash buckets.
- Physical storage is 0.8–1.9×. That is the price of all-column indexes: one entry per field.
- Write amplification is worst for in-place value updates (3–7×), because a fact is immutable and is replaced, not edited.

---

## 6. Effect on hypotheses and open items

| Item | Effect of this finding |
|---|---|
| **H-002** (bit-level reference-relative locality) | The weakness "how the reference is chosen is not defined" is now specified: Proposition 1 shows a single reference is ill-defined in general, and the frontier-supremum rule replaces it (§1.4). Clause (a) (blob excluded) was not re-tested here. **Status unchanged (Active); evidence on the reference issue added.** |
| **H-009** (builtins as cost primitives) | Measured: hashed (non-comparison) index probes remove C-3's log n factors on map, table and graph. Which probe model Β/E grants changes grades by log n (M3). **Supports the "cost primitive" reading; not a test of definability.** |
| **H-010** (polylog needs specialised TCB code) | [Exp] Generic, structure-agnostic seeded and bidirectional searches give O(depth) for `move` (131× the Euler-tour reference at n = 10⁵), not polylog. **Consistent with H-010 for constraint-based enforcement.** [IA] Proposition 2 indicates a route around it: put the dynamic-forest code in a *sealed extension* (untrusted, interpreted by L), not in the TCB. That route depends on Hyp-F5-1 and gives up transparent declared invariants. **H-010 should be restated as "… unless invariants are enforced by sealing instead of constraints."** |
| **H-012** (history-independence cost) | Not tested. Observation: both cheap witnesses here (`count`/`Sum`, `TRank`) are history-dependent. That is consistent with C-3's decision to drop Rq-INJ. |
| C-3 §9.4 [Unres] hint robustness | Measured penalty for a wrong fixed hint: factor n (E3a). The hint-free bidirectional search removed the dependence in every measured case. **[Hyp-F5-2]** For positive recursive denials over a binary relation with an FD in one direction, hint-free bidirectional seeded search is within a factor 2 of the best one-directional hint. |
| C-3 §13.1 / §15 Q1 (canonical reference) | Answered negatively for "single best reference" (Proposition 1). Positively by the frontier-supremum definition and its versioned approximation. |
| C-3 §15 Q7 (uniform bound on the cost of inspectability) | Conditional answer: bounded by the interpreter overhead π(n) for *some* construction (Proposition 2, Hyp-F5-1). Unbounded (polynomial) for the transparent §10 tree constructions against the best references (Exp). |
| New: guard/constraint duplication | The core cannot see that a program guard implies a constraint. **[Hyp-F5-3]** Letting an extension owner mark a constraint as "discharged by guard γ of program o", with a one-time off-core proof obligation in the style of §9.3, removes the 2× on `move` without weakening Rq-ENF against other programs, because sealing restricts writers to the owner's programs. |

**Discriminating experiments not done here.**
1. An L evaluator (semi-naive, tabled, with magic sets) running the same constraints as formulas, to test C_Δ implementability rather than assume it.
2. A fact-encoded Euler-tour witness with an attempted FO local check (C-3 §9.4).
3. The sealed-RAM-simulation construction of Proposition 2 in an actual Datalog/IFP engine, measuring rule instances per simulated step.

Reference space figures for the tree (`5n`, `17n`, and so on) are computed from the record layouts in `refs.py`, not counted cell by cell. That is the one place where a reference cost is modelled rather than metered [Def].

---

## Appendix A. Raw tables (verbatim `experiments/cost-model/results/results.md`, full run)

Machine-readable copy: `experiments/cost-model/results/results.json`. Two full runs produced identical counts; the second added only the E3c storage table.

### F-005 raw results (generated by experiments/cost-model/run.py; seed 20261210)

Units: probes = cell probes (index lookups + records consumed); words = w-bit words written.
C3 words(log) = fact words (A6-b view); words(phys) adds per-column index entries and the Alloc mark.
thin = reference + 1 probe + 1 word per commit (C-3beta). read amp = C3 probes / ref probes; write amp = C3 phys words / ref words.

### E1. Key-value map (C-3 sec. 10.1) vs chained-hash reference


#### E1 per-operation means

| n | op | C3 probes | C3 guard+constr | C3 words(log) | C3 words(phys) | ref probes | ref words | thin probes | thin words | read amp | write amp(phys) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 100 | put-new | 7.00 | 5.00 | 4.00 | 8.00 | 2.90 | 9.88 | 3.90 | 10.9 | 2.41 | 0.81 |
| 100 | put-upd | 7.00 | 5.00 | 3.00 | 7.00 | 2.38 | 1.00 | 3.38 | 2.00 | 2.94 | 7.00 |
| 100 | get | 2.00 | 0.00 | 0.00 | 0.00 | 2.44 | 0.00 | 3.44 | 0.00 | 0.82 | - |
| 100 | remove | 8.00 | 5.00 | 3.00 | 7.00 | 2.60 | 2.00 | 3.60 | 3.00 | 3.08 | 3.50 |
| 100 | size(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 100 | size(count) | 75.0 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 75.0 | - |
| 1000 | put-new | 7.00 | 5.00 | 4.00 | 8.00 | 2.73 | 9.08 | 3.73 | 10.1 | 2.57 | 0.88 |
| 1000 | put-upd | 7.00 | 5.00 | 3.00 | 7.00 | 2.46 | 1.00 | 3.46 | 2.00 | 2.85 | 7.00 |
| 1000 | get | 2.00 | 0.00 | 0.00 | 0.00 | 2.41 | 0.00 | 3.41 | 0.00 | 0.83 | - |
| 1000 | remove | 8.00 | 5.00 | 3.00 | 7.00 | 2.37 | 2.00 | 3.37 | 3.00 | 3.38 | 3.50 |
| 1000 | size(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 1000 | size(count) | 750 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 750 | - |
| 10000 | put-new | 7.00 | 5.00 | 4.00 | 8.00 | 3.31 | 11.6 | 4.31 | 12.6 | 2.12 | 0.69 |
| 10000 | put-upd | 7.00 | 5.00 | 3.00 | 7.00 | 2.25 | 1.00 | 3.25 | 2.00 | 3.10 | 7.00 |
| 10000 | get | 2.00 | 0.00 | 0.00 | 0.00 | 2.26 | 0.00 | 3.26 | 0.00 | 0.89 | - |
| 10000 | remove | 8.00 | 5.00 | 3.00 | 7.00 | 2.25 | 2.00 | 3.25 | 3.00 | 3.56 | 3.50 |
| 10000 | size(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 10000 | size(count) | 7500 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 7500 | - |
| 100000 | put-new | 7.00 | 5.00 | 4.00 | 8.00 | 2.97 | 10.2 | 3.97 | 11.2 | 2.35 | 0.78 |
| 100000 | put-upd | 7.00 | 5.00 | 3.00 | 7.00 | 2.34 | 1.00 | 3.34 | 2.00 | 2.99 | 7.00 |
| 100000 | get | 2.00 | 0.00 | 0.00 | 0.00 | 2.34 | 0.00 | 3.34 | 0.00 | 0.86 | - |
| 100000 | remove | 8.00 | 5.00 | 3.00 | 7.00 | 2.30 | 2.00 | 3.30 | 3.00 | 3.49 | 3.50 |
| 100000 | size(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 100000 | size(count) | 75000 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 75000 | - |

#### E1 storage at end

| n | C3 words(log) | C3 words(phys) | ref words | amp(log) | amp(phys) |
|---|---|---|---|---|---|
| 100 | 151 | 302 | 354 | 0.43 | 0.85 |
| 1000 | 1501 | 3002 | 3275 | 0.46 | 0.92 |
| 10000 | 15001 | 30002 | 38885 | 0.39 | 0.77 |
| 100000 | 150001 | 300002 | 356073 | 0.42 | 0.84 |

### E2. Relation/table with candidate key and SUM (C-3 sec. 10.2)


#### E2 per-operation means

| n | op | C3 probes | C3 guard+constr | C3 words(log) | C3 words(phys) | ref probes | ref words | thin probes | thin words | read amp | write amp(phys) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 100 | insert | 21.0 | 20.0 | 9.00 | 19.0 | 5.70 | 13.9 | 6.70 | 14.9 | 3.68 | 1.37 |
| 100 | insert-dupkey(rejected) | 19.0 | 18.0 | 0.00 | 1.00 | 2.44 | 0.00 | 3.44 | 1.00 | 7.79 | - |
| 100 | update | 16.0 | 11.0 | 5.00 | 11.0 | 4.60 | 2.00 | 5.60 | 3.00 | 3.48 | 5.50 |
| 100 | delete | 20.0 | 11.0 | 6.00 | 15.0 | 6.56 | 4.00 | 7.56 | 5.00 | 3.05 | 3.75 |
| 100 | SUM(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 100 | SUM(scan) | 75.0 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 75.0 | - |
| 1000 | insert | 21.0 | 20.0 | 9.00 | 19.0 | 5.45 | 13.1 | 6.45 | 14.1 | 3.86 | 1.45 |
| 1000 | insert-dupkey(rejected) | 19.0 | 18.0 | 0.00 | 1.00 | 2.42 | 0.00 | 3.42 | 1.00 | 7.85 | - |
| 1000 | update | 16.0 | 11.0 | 5.00 | 11.0 | 4.44 | 2.00 | 5.44 | 3.00 | 3.60 | 5.50 |
| 1000 | delete | 20.0 | 11.0 | 6.00 | 15.0 | 6.51 | 4.00 | 7.51 | 5.00 | 3.07 | 3.75 |
| 1000 | SUM(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 1000 | SUM(scan) | 750 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 750 | - |
| 10000 | insert | 21.0 | 20.0 | 9.00 | 19.0 | 5.99 | 15.6 | 6.99 | 16.6 | 3.51 | 1.22 |
| 10000 | insert-dupkey(rejected) | 19.0 | 18.0 | 0.00 | 1.00 | 2.24 | 0.00 | 3.24 | 1.00 | 8.48 | - |
| 10000 | update | 16.0 | 11.0 | 5.00 | 11.0 | 4.26 | 2.00 | 5.26 | 3.00 | 3.76 | 5.50 |
| 10000 | delete | 20.0 | 11.0 | 6.00 | 15.0 | 6.45 | 4.00 | 7.45 | 5.00 | 3.10 | 3.75 |
| 10000 | SUM(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 10000 | SUM(scan) | 7500 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 7500 | - |
| 100000 | insert | 21.0 | 20.0 | 9.00 | 19.0 | 5.64 | 14.2 | 6.64 | 15.2 | 3.73 | 1.33 |
| 100000 | insert-dupkey(rejected) | 19.0 | 18.0 | 0.00 | 1.00 | 2.36 | 0.00 | 3.36 | 1.00 | 8.05 | - |
| 100000 | update | 16.0 | 11.0 | 4.99 | 11.0 | 4.33 | 2.00 | 5.33 | 3.00 | 3.69 | 5.49 |
| 100000 | delete | 20.0 | 11.0 | 6.00 | 15.0 | 6.57 | 4.00 | 7.57 | 5.00 | 3.04 | 3.75 |
| 100000 | SUM(witness) | 1.00 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 1.00 | - |
| 100000 | SUM(scan) | 75000 | 0.00 | 0.00 | 0.00 | 1.00 | 0.00 | 2.00 | 0.00 | 75000 | - |

#### E2 storage at end

| n | C3 words(log) | C3 words(phys) | ref words | amp(log) | amp(phys) |
|---|---|---|---|---|---|
| 100 | 526 | 1052 | 580 | 0.91 | 1.81 |
| 1000 | 5251 | 10502 | 5526 | 0.95 | 1.90 |
| 10000 | 52501 | 105002 | 61386 | 0.86 | 1.71 |
| 100000 | 525001 | 1050002 | 581074 | 0.90 | 1.81 |

E3 correctness cross-check (300 nodes, 500 positional moves, C-3/bidir vs ref-linked): PASS

### E3a. Build an n-node path by insertChild: acyclicity (C5) maintenance strategies


#### E3a per-insert means (path build)

| n | strategy | probes/op | guard+constr/op | total guard work | words(log)/op | words(phys)/op |
|---|---|---|---|---|---|---|
| 100 | lfp | 3442 | 3440 | 340527 | 7.00 | 15.0 |
| 100 | naive | 175 | 173 | 17127 | 7.00 | 15.0 |
| 100 | up | 124 | 122 | 12078 | 7.00 | 15.0 |
| 100 | hint | 26.0 | 24.0 | 2376 | 7.00 | 15.0 |
| 100 | bidir | 26.0 | 24.0 | 2376 | 7.00 | 15.0 |
| 100 | rank | 36.0 | 34.0 | 3366 | 9.00 | 19.0 |
| 100 | ref-linked | 1.00 | 0.00 | 0.00 | 9.00 | 9.00 |
| 300 | lfp | 30275 | 30273 | 9051627 | 7.00 | 15.0 |
| 300 | naive | 475 | 473 | 141427 | 7.00 | 15.0 |
| 300 | up | 324 | 322 | 96278 | 7.00 | 15.0 |
| 300 | hint | 26.0 | 24.0 | 7176 | 7.00 | 15.0 |
| 300 | bidir | 26.0 | 24.0 | 7176 | 7.00 | 15.0 |
| 300 | rank | 36.0 | 34.0 | 10166 | 9.00 | 19.0 |
| 300 | ref-linked | 1.00 | 0.00 | 0.00 | 9.00 | 9.00 |
| 1000 | lfp | skipped (cap) |  |  |  |  |
| 1000 | naive | 1525 | 1523 | 1521477 | 7.00 | 15.0 |
| 1000 | up | 1024 | 1022 | 1020978 | 7.00 | 15.0 |
| 1000 | hint | 26.0 | 24.0 | 23976 | 7.00 | 15.0 |
| 1000 | bidir | 26.0 | 24.0 | 23976 | 7.00 | 15.0 |
| 1000 | rank | 36.0 | 34.0 | 33966 | 9.00 | 19.0 |
| 1000 | ref-linked | 1.00 | 0.00 | 0.00 | 9.00 | 9.00 |
| 3000 | lfp | skipped (cap) |  |  |  |  |
| 3000 | naive | 4525 | 4523 | 13564477 | 7.00 | 15.0 |
| 3000 | up | 3024 | 3022 | 9062978 | 7.00 | 15.0 |
| 3000 | hint | 26.0 | 24.0 | 71976 | 7.00 | 15.0 |
| 3000 | bidir | 26.0 | 24.0 | 71976 | 7.00 | 15.0 |
| 3000 | rank | 36.0 | 34.0 | 101966 | 9.00 | 19.0 |
| 3000 | ref-linked | 1.00 | 0.00 | 0.00 | 9.00 | 9.00 |
| 10000 | lfp | skipped (cap) |  |  |  |  |
| 10000 | naive | skipped (cap) |  |  |  |  |
| 10000 | up | skipped (cap) |  |  |  |  |
| 10000 | hint | 26.0 | 24.0 | 239976 | 7.00 | 15.0 |
| 10000 | bidir | 26.0 | 24.0 | 239976 | 7.00 | 15.0 |
| 10000 | rank | 36.0 | 34.0 | 339966 | 9.00 | 19.0 |
| 10000 | ref-linked | 1.00 | 0.00 | 0.00 | 9.00 | 9.00 |
| 100000 | lfp | skipped (cap) |  |  |  |  |
| 100000 | naive | skipped (cap) |  |  |  |  |
| 100000 | up | skipped (cap) |  |  |  |  |
| 100000 | hint | 26.0 | 24.0 | 2399976 | 7.00 | 15.0 |
| 100000 | bidir | 26.0 | 24.0 | 2399976 | 7.00 | 15.0 |
| 100000 | rank | 36.0 | 34.0 | 3399966 | 9.00 | 19.0 |
| 100000 | ref-linked | 1.00 | 0.00 | 0.00 | 9.00 | 9.00 |

Fitted exponent of guard+constraint work per insert vs n (total = per-op x n):
- lfp: per-op ~ n^1.98
- naive: per-op ~ n^0.96
- up: per-op ~ n^0.95
- hint: per-op ~ n^0.00
- bidir: per-op ~ n^0.00
- rank: per-op ~ n^0.00

### E3b. Positional insertChild(p, i, l) into a star of degree n (i uniform in [0, deg])


#### E3b per-op means

| n (degree) | impl | probes | delta (position walk) | guard+constr | words(log) | words(phys) |
|---|---|---|---|---|---|---|
| 100 | C-3/hint | 341 | 99.9 | 241 | 10.0 | 22.0 |
| 100 | C-3/bidir | 505 | 99.9 | 405 | 10.0 | 22.0 |
| 100 | ref-linked | 50.0 | 0.00 | 0.00 | 10.0 | 10.0 |
| 100 | ref-array | 151 | 0.00 | 0.00 | 157 | 157 |
| 100 | ref-OST | 33.9 | 0.00 | 0.00 | 82.0 | 82.0 |
| 1000 | C-3/hint | 2934 | 964 | 1969 | 10.0 | 22.0 |
| 1000 | C-3/bidir | 3339 | 964 | 2374 | 10.0 | 22.0 |
| 1000 | ref-linked | 482 | 0.00 | 0.00 | 10.0 | 10.0 |
| 1000 | ref-array | 623 | 0.00 | 0.00 | 629 | 629 |
| 1000 | ref-OST | 53.9 | 0.00 | 0.00 | 125 | 125 |
| 10000 | C-3/hint | 30098 | 10019 | 20079 | 10.0 | 22.0 |
| 10000 | C-3/bidir | 30056 | 10019 | 20037 | 10.0 | 22.0 |
| 10000 | ref-linked | 5010 | 0.00 | 0.00 | 10.0 | 10.0 |
| 10000 | ref-array | 5090 | 0.00 | 0.00 | 5096 | 5096 |
| 10000 | ref-OST | 66.0 | 0.00 | 0.00 | 149 | 149 |
| 100000 | C-3/hint | 308696 | 102885 | 205811 | 10.0 | 22.0 |
| 100000 | C-3/bidir | 291847 | 102885 | 188962 | 10.0 | 22.0 |
| 100000 | ref-linked | 51442 | 0.00 | 0.00 | 10.0 | 10.0 |
| 100000 | ref-array | 48582 | 0.00 | 0.00 | 48588 | 48588 |
| 100000 | ref-OST | 86.9 | 0.00 | 0.00 | 193 | 193 |

### E3c. move(n, p', 0): identity-preserving subtree move with cycle guard


#### E3c storage after the move workload (words; refs have no index layer so log = phys)

| shape | n | impl | words(log) | words(phys) |
|---|---|---|---|---|
| random | 100 | C-3/hint | 697 | 1394 |
| random | 100 | C-3/rank | 897 | 1794 |
| random | 100 | ref-linked | 500 | 500 |
| random | 100 | ref-ETT | 1700 | 1700 |
| random | 1000 | C-3/hint | 6997 | 13994 |
| random | 1000 | C-3/rank | 8997 | 17994 |
| random | 1000 | ref-linked | 5000 | 5000 |
| random | 1000 | ref-ETT | 17000 | 17000 |
| random | 10000 | C-3/hint | 69997 | 139994 |
| random | 10000 | C-3/rank | 89997 | 179994 |
| random | 10000 | ref-linked | 50000 | 50000 |
| random | 10000 | ref-ETT | 170000 | 170000 |
| random | 100000 | C-3/hint | 699997 | 1399994 |
| random | 100000 | C-3/rank | 899997 | 1799994 |
| random | 100000 | ref-linked | 500000 | 500000 |
| random | 100000 | ref-ETT | 1700000 | 1700000 |
| broom | 100 | C-3/hint | 697 | 1394 |
| broom | 100 | C-3/rank | 897 | 1794 |
| broom | 100 | ref-linked | 500 | 500 |
| broom | 100 | ref-ETT | 1700 | 1700 |
| broom | 1000 | C-3/hint | 6997 | 13994 |
| broom | 1000 | C-3/rank | 8997 | 17994 |
| broom | 1000 | ref-linked | 5000 | 5000 |
| broom | 1000 | ref-ETT | 17000 | 17000 |
| broom | 10000 | C-3/hint | 69997 | 139994 |
| broom | 10000 | C-3/rank | 89997 | 179994 |
| broom | 10000 | ref-linked | 50000 | 50000 |
| broom | 10000 | ref-ETT | 170000 | 170000 |
| broom | 100000 | C-3/hint | 699997 | 1399994 |
| broom | 100000 | C-3/rank | 899997 | 1799994 |
| broom | 100000 | ref-linked | 500000 | 500000 |
| broom | 100000 | ref-ETT | 1700000 | 1700000 |

#### E3c per-move means (K moves; same (n,p') sequence for every impl)

| shape | n | impl | probes | max probes | guard+constr | words(log) | words(phys) | witness words (mean) | max rank bits | accepted |
|---|---|---|---|---|---|---|---|---|---|---|
| random | 100 | C-3/up | 70.8 | 136 | 63.6 | 8.16 | 19.0 | 0.00 | 0.00 | 179 |
| random | 100 | C-3/hint | 66.9 | 138 | 59.7 | 8.16 | 19.0 | 0.00 | 0.00 | 179 |
| random | 100 | C-3/bidir | 65.0 | 140 | 57.8 | 8.16 | 19.0 | 0.00 | 0.00 | 179 |
| random | 100 | C-3/rank | 111 | 934 | 103 | 17.5 | 40.8 | 14.4 | 10.0 | 179 |
| random | 100 | C-3/naive | 404 | 520 | 396 | 8.16 | 19.0 | 0.00 | 0.00 | 179 |
| random | 100 | ref-linked | 12.2 | 26.0 | 0.00 | 5.43 | 5.43 | 0.00 | 0.00 | 179 |
| random | 100 | ref-ETT | 98.3 | 158 | 0.00 | 151 | 151 | 0.00 | 0.00 | 179 |
| random | 1000 | C-3/up | 80.7 | 155 | 72.9 | 8.82 | 20.6 | 0.00 | 0.00 | 196 |
| random | 1000 | C-3/hint | 73.0 | 157 | 65.2 | 8.82 | 20.6 | 0.00 | 0.00 | 196 |
| random | 1000 | C-3/bidir | 70.7 | 147 | 62.9 | 8.82 | 20.6 | 0.00 | 0.00 | 196 |
| random | 1000 | C-3/rank | 148 | 4608 | 140 | 29.9 | 69.7 | 21.4 | 5.00 | 196 |
| random | 1000 | C-3/naive | 4218 | 4561 | 4210 | 8.82 | 20.6 | 0.00 | 0.00 | 196 |
| random | 1000 | ref-linked | 13.9 | 31.0 | 0.00 | 5.88 | 5.88 | 0.00 | 0.00 | 196 |
| random | 1000 | ref-ETT | 159 | 250 | 0.00 | 247 | 247 | 0.00 | 0.00 | 196 |
| random | 10000 | C-3/up | 84.1 | 127 | 76.1 | 9.15 | 21.4 | 0.00 | 0.00 | 200 |
| random | 10000 | C-3/hint | 76.5 | 125 | 68.5 | 9.15 | 21.4 | 0.00 | 0.00 | 200 |
| random | 10000 | C-3/bidir | 74.1 | 125 | 66.1 | 9.15 | 21.4 | 0.00 | 0.00 | 200 |
| random | 10000 | C-3/rank | 147 | 12578 | 139 | 39.6 | 92.3 | 20.3 | 5.00 | 200 |
| random | 10000 | C-3/naive | 43000 | 45029 | 42992 | 9.15 | 21.4 | 0.00 | 0.00 | 200 |
| random | 10000 | ref-linked | 14.3 | 22.0 | 0.00 | 6.05 | 6.05 | 0.00 | 0.00 | 200 |
| random | 10000 | ref-ETT | 205 | 281 | 0.00 | 320 | 320 | 0.00 | 0.00 | 200 |
| random | 100000 | C-3/naive | skipped (cap) |  |  |  |  |  |  |
| random | 100000 | C-3/up | 88.7 | 129 | 81.0 | 8.49 | 19.8 | 0.00 | 0.00 | 100 |
| random | 100000 | C-3/hint | 79.8 | 132 | 72.1 | 8.49 | 19.8 | 0.00 | 0.00 | 100 |
| random | 100000 | C-3/bidir | 76.2 | 136 | 68.4 | 8.49 | 19.8 | 0.00 | 0.00 | 100 |
| random | 100000 | C-3/rank | 157 | 8257 | 149 | 42.1 | 98.3 | 22.4 | 5.00 | 100 |
| random | 100000 | ref-linked | 15.9 | 26.0 | 0.00 | 5.83 | 5.83 | 0.00 | 0.00 | 100 |
| random | 100000 | ref-ETT | 257 | 349 | 0.00 | 398 | 398 | 0.00 | 0.00 | 100 |
| broom | 100 | C-3/up | 78.4 | 200 | 72.0 | 7.25 | 16.9 | 0.00 | 0.00 | 162 |
| broom | 100 | C-3/hint | 71.3 | 204 | 64.8 | 7.25 | 16.9 | 0.00 | 0.00 | 162 |
| broom | 100 | C-3/bidir | 67.3 | 204 | 60.8 | 7.25 | 16.9 | 0.00 | 0.00 | 162 |
| broom | 100 | C-3/rank | 168 | 1002 | 160 | 16.8 | 39.3 | 29.5 | 10.0 | 162 |
| broom | 100 | C-3/naive | 368 | 522 | 361 | 7.25 | 16.9 | 0.00 | 0.00 | 162 |
| broom | 100 | ref-linked | 15.5 | 46.0 | 0.00 | 4.87 | 4.87 | 0.00 | 0.00 | 162 |
| broom | 100 | ref-ETT | 96.6 | 186 | 0.00 | 146 | 146 | 0.00 | 0.00 | 162 |
| broom | 1000 | C-3/up | 431 | 1983 | 424 | 7.84 | 18.3 | 0.00 | 0.00 | 176 |
| broom | 1000 | C-3/hint | 365 | 1553 | 358 | 7.84 | 18.3 | 0.00 | 0.00 | 176 |
| broom | 1000 | C-3/bidir | 340 | 1553 | 333 | 7.84 | 18.3 | 0.00 | 0.00 | 176 |
| broom | 1000 | C-3/rank | 798 | 9163 | 790 | 45.1 | 105 | 182 | 12.0 | 176 |
| broom | 1000 | C-3/naive | 3723 | 5135 | 3716 | 7.84 | 18.3 | 0.00 | 0.00 | 176 |
| broom | 1000 | ref-linked | 107 | 491 | 0.00 | 5.25 | 5.25 | 0.00 | 0.00 | 176 |
| broom | 1000 | ref-ETT | 140 | 224 | 0.00 | 213 | 213 | 0.00 | 0.00 | 176 |
| broom | 10000 | C-3/up | 2504 | 14702 | 2497 | 8.23 | 19.2 | 0.00 | 0.00 | 187 |
| broom | 10000 | C-3/hint | 2038 | 14706 | 2030 | 8.23 | 19.2 | 0.00 | 0.00 | 187 |
| broom | 10000 | C-3/bidir | 1912 | 14706 | 1905 | 8.23 | 19.2 | 0.00 | 0.00 | 187 |
| broom | 10000 | C-3/rank | 5190 | 92893 | 5182 | 470 | 1098 | 1250 | 16.0 | 187 |
| broom | 10000 | C-3/naive | 38191 | 48647 | 38184 | 8.23 | 19.2 | 0.00 | 0.00 | 187 |
| broom | 10000 | ref-linked | 646 | 3670 | 0.00 | 5.55 | 5.55 | 0.00 | 0.00 | 187 |
| broom | 10000 | ref-ETT | 216 | 331 | 0.00 | 332 | 332 | 0.00 | 0.00 | 187 |
| broom | 100000 | C-3/naive | skipped (cap) |  |  |  |  |  |  |
| broom | 100000 | C-3/up | 42949 | 133248 | 42942 | 8.01 | 18.7 | 0.00 | 0.00 | 89.0 |
| broom | 100000 | C-3/hint | 32843 | 115039 | 32836 | 8.01 | 18.7 | 0.00 | 0.00 | 89.0 |
| broom | 100000 | C-3/bidir | 32061 | 115039 | 32054 | 8.01 | 18.7 | 0.00 | 0.00 | 89.0 |
| broom | 100000 | C-3/rank | 89120 | 924760 | 89112 | 6813 | 15897 | 20748 | 18.0 | 89.0 |
| broom | 100000 | ref-linked | 11263 | 33304 | 0.00 | 5.34 | 5.34 | 0.00 | 0.00 | 89.0 |
| broom | 100000 | ref-ETT | 249 | 353 | 0.00 | 378 | 378 | 0.00 | 0.00 | 89.0 |

### E4a. Directed labelled multigraph (no DAG constraint)


#### E4a per-operation means

| n | op | C3 probes | C3 guard+constr | C3 words(log) | C3 words(phys) | ref probes | ref words | thin probes | thin words | read amp | write amp(phys) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 100 | addNode | 1.00 | 1.00 | 1.00 | 3.00 | 0.00 | 3.00 | 1.00 | 4.00 | - | 1.00 |
| 100 | addEdge | 20.0 | 20.0 | 7.00 | 15.0 | 2.00 | 11.0 | 3.00 | 12.0 | 10.0 | 1.36 |
| 100 | removeNode(cascade) | 39.0 | 13.9 | 14.2 | 38.3 | 5.30 | 17.5 | 6.30 | 18.5 | 7.36 | 2.19 |
| 100 | reachable | 180 | 0.00 | 0.00 | 0.00 | 87.8 | 0.00 | 88.8 | 0.00 | 2.05 | - |
| 1000 | addNode | 1.00 | 1.00 | 1.00 | 3.00 | 0.00 | 3.00 | 1.00 | 4.00 | - | 1.00 |
| 1000 | addEdge | 20.0 | 20.0 | 7.00 | 15.0 | 2.00 | 11.0 | 3.00 | 12.0 | 10.0 | 1.36 |
| 1000 | removeNode(cascade) | 46.1 | 16.0 | 17.0 | 46.1 | 6.01 | 21.1 | 7.01 | 22.1 | 7.67 | 2.19 |
| 1000 | reachable | 1306 | 0.00 | 0.00 | 0.00 | 777 | 0.00 | 778 | 0.00 | 1.68 | - |
| 10000 | addNode | 1.00 | 1.00 | 1.00 | 3.00 | 0.00 | 3.00 | 1.00 | 4.00 | - | 1.00 |
| 10000 | addEdge | 20.0 | 20.0 | 7.00 | 15.0 | 2.00 | 11.0 | 3.00 | 12.0 | 10.0 | 1.36 |
| 10000 | removeNode(cascade) | 44.0 | 15.4 | 16.2 | 43.8 | 5.80 | 20.0 | 6.80 | 21.0 | 7.59 | 2.19 |
| 10000 | reachable | 17198 | 0.00 | 0.00 | 0.00 | 7611 | 0.00 | 7612 | 0.00 | 2.26 | - |
| 100000 | addNode | 1.00 | 1.00 | 1.00 | 3.00 | 0.00 | 3.00 | 1.00 | 4.00 | - | 1.00 |
| 100000 | addEdge | 20.0 | 20.0 | 7.00 | 15.0 | 2.00 | 11.0 | 3.00 | 12.0 | 10.0 | 1.36 |
| 100000 | removeNode(cascade) | 44.0 | 15.4 | 16.2 | 43.8 | 5.80 | 20.0 | 6.80 | 21.0 | 7.59 | 2.19 |
| 100000 | reachable | 128332 | 0.00 | 0.00 | 0.00 | 85749 | 0.00 | 85750 | 0.00 | 1.50 | - |

#### E4a storage after 2n edges

| n | C3 words(log) | C3 words(phys) | ref words | amp(log) | amp(phys) |
|---|---|---|---|---|---|
| 100 | 1500 | 3000 | 1700 | 0.88 | 1.76 |
| 1000 | 15000 | 30000 | 17000 | 0.88 | 1.76 |
| 10000 | 150000 | 300000 | 170000 | 0.88 | 1.76 |
| 100000 | 1500000 | 3000000 | 1700000 | 0.88 | 1.76 |

### E4b. Acyclicity-guarded addEdge (DAG), local-edge workload (2n attempts, 15% backward)


#### E4b per-attempt means

| n | impl | probes | max probes | guard+constr | client (witness search) | words(log) | words(phys) | witness words | accepted |
|---|---|---|---|---|---|---|---|---|---|
| 100 | naive | 646 | 1231 | 646 | 0.00 | 6.41 | 13.8 | 0.00 | 173/189 |
| 100 | seeded | 32.5 | 131 | 32.5 | 0.00 | 6.41 | 13.8 | 0.00 | 173/189 |
| 100 | bidir | 30.2 | 93.0 | 30.2 | 0.00 | 6.41 | 13.8 | 0.00 | 173/189 |
| 100 | rank | 60.7 | 740 | 60.7 | 20.8 | 11.0 | 24.6 | 3.09 | 173/189 |
| 100 | ref-dfs | 8.01 | 55.0 | 0.00 | 0.00 | 10.1 | 10.1 | 0.00 | 173/189 |
| 100 | ref-pk | 10.8 | 109 | 0.00 | 0.00 | 11.6 | 11.6 | 0.00 | 173/189 |
| 1000 | naive | 6755 | 13110 | 6755 | 0.00 | 6.56 | 14.1 | 0.00 | 1870/1995 |
| 1000 | seeded | 109 | 3337 | 109 | 0.00 | 6.56 | 14.1 | 0.00 | 1870/1995 |
| 1000 | bidir | 69.3 | 3048 | 69.3 | 0.00 | 6.56 | 14.1 | 0.00 | 1870/1995 |
| 1000 | rank | 221 | 16793 | 221 | 89.1 | 25.9 | 59.3 | 12.9 | 1870/1995 |
| 1000 | ref-dfs | 43.9 | 1547 | 0.00 | 0.00 | 10.3 | 10.3 | 0.00 | 1870/1995 |
| 1000 | ref-pk | 37.7 | 2511 | 0.00 | 0.00 | 16.8 | 16.8 | 0.00 | 1870/1995 |
| 10000 | naive | skipped (cap) |  |  |  |  |  |  |  |
| 10000 | seeded | 86.3 | 2463 | 86.3 | 0.00 | 6.59 | 14.2 | 0.00 | 18817/19992 |
| 10000 | bidir | 58.0 | 2277 | 58.0 | 0.00 | 6.59 | 14.2 | 0.00 | 18817/19992 |
| 10000 | rank | 155 | 12490 | 155 | 61.4 | 20.0 | 45.4 | 8.92 | 18817/19992 |
| 10000 | ref-dfs | 32.5 | 1061 | 0.00 | 0.00 | 10.4 | 10.4 | 0.00 | 18817/19992 |
| 10000 | ref-pk | 26.8 | 1935 | 0.00 | 0.00 | 14.8 | 14.8 | 0.00 | 18817/19992 |
| 100000 | naive | skipped (cap) |  |  |  |  |  |  |  |
| 100000 | seeded | skipped (cap) |  |  |  |  |  |  |  |
| 100000 | bidir | skipped (cap) |  |  |  |  |  |  |  |
| 100000 | rank | 167 | 22198 | 167 | 66.1 | 21.0 | 47.8 | 9.61 | 187924/199991 |
| 100000 | ref-dfs | skipped (cap) |  |  |  |  |  |  |  |
| 100000 | ref-pk | 28.7 | 3275 | 0.00 | 0.00 | 15.1 | 15.1 | 0.00 | 187924/199991 |

### E5. Context cost (Rq-CTX): KV put cost with an unrelated n-node tree extension installed

E5 ablation: unscoped dispatch + seal written without its trigger ("invoked in P_tree"): first commit of an unrelated KV extension -> violation(seal) (store-wide brick by a seal).

#### E5 KV put per-op means

| tree size n | constraint dispatch | tree C5/C7 strategy | probes | guard+constr |
|---|---|---|---|---|
| 100 | scoped | hint | 7.00 | 5.00 |
| 100 | scoped | naive | 7.00 | 5.00 |
| 100 | unscoped | hint | 8.00 | 6.00 |
| 100 | unscoped | naive | 470 | 468 |
| 1000 | scoped | hint | 7.00 | 5.00 |
| 1000 | scoped | naive | 7.00 | 5.00 |
| 1000 | unscoped | hint | 8.00 | 6.00 |
| 1000 | unscoped | naive | 4469 | 4467 |
| 3000 | scoped | hint | 7.00 | 5.00 |
| 3000 | scoped | naive | 7.00 | 5.00 |
| 3000 | unscoped | hint | 8.00 | 6.00 |
| 3000 | unscoped | naive | 13514 | 13512 |

(elapsed 613 s wall; wall time is not a reported metric)


## Independent reproduction check (orchestrator, 2026-12-10)

`python experiments/cost-model/run.py --quick` was re-run independently. All
135 measurement rows in the previously saved `results-quick.json` were
reproduced exactly. The current code emits 7 additional rows (variants added
after the earlier quick file was saved), and the regenerated quick results are
committed. The full run (`results.json`, about 11 minutes) was **not** re-run
by the orchestrator.
