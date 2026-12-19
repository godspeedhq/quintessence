# Experiment X-ORD: is an ordered/range index row (K4) forced? Result on frozen C-5.6 v1

- **Date:** 2026-12-19.
- **Defined by:** `research/findings/F-029-C6-requirements.md` §3.2 (gate for K4, §1.1; disagreement D1, §2).
- **Foundation:** frozen `foundations/frozen/C-5.6-v1/C-5.6.md` (FS-12 carried from frozen C-4.12 FS¹¹: FS-12.6 charges, FS-12.7 rows incl. (TC)(i)–(iv), FS-12.9 incl. A6-w, FS-12.10; C-5.6 Δ7, Δ9 LET-Σ, Δ10). **No foundation file was changed.** No result file was edited.
- **Targets (F-029 §3.2):** V3-I1 `sum_bounds`; V3-I6; V3-C5 `get` with range tombstones; TP B9 `range` (with `LIMIT`) and B10 paths (a), (b), (c). F-029 does **not** list V3-I5 or V3-C3 as K4 cases (V3-C3 appears only under K1, the semi-naive IFP row; V3-I5 not at all), so they were not rebuilt here.
- **Status of the evidence.** These are **regression-like re-constructions**, not independent validation and **not regrades**. Every target case and both reference structures (SQLite, Redis) are disclosed, and the constructions below were designed knowing the earlier results. The cost claims are program-level (PROTOCOL G-2) plus `#eval` figures on tiny instances. **Nothing here is kernel-checked.**
- **Isolation.** The sealed repository was not read, listed or hashed. Nothing was committed or pushed.

**Labels** (`research/methodology.md` §1): [Def] Definition · [IA] Informal argument · [Prog] written at program level here (heads, guards, witness shape, cost row), not encoded · [Eval] computed by Lean's `#eval` of the stated definition on the C-5 model (`Quintessence.C5.evalQ`, `costQU5`), **not a proof** · [Text] read from a cited file · [Hyp] Hypothesis · [Unres] Unresolved.

---

## 0. Answer

| Case | Bound the case missed | Met on frozen C-5.6 by template-maintained order? | How | Evidence |
|---|---|---|---|---|
| V3-I1 `sum_bounds(t1, t2)` | O(log n + k) | **Yes** (observer); writes within grade at **μ = am** | B+-tree over `(t, id)` with leaf-adjacency link; observer = key-constrained TC descent + bounded leaf walk (row (TC)(ii)) + two LET-Σ. Writes witness-free (node ids minted), append am O(1) | [Prog] §2.1; [Eval] `I1Sum.lean`: tree cost 99 / 109 / 137 on 4 / 6 / 8 entries (depth 2, 2, 3), **137** again with 12 entries (same depth, more out-of-range entries); naive 62 / 84 / 106 / **150** |
| V3-I6 insert/remove/replace; `admissible_insert`; `admissible_remove` | O(\|C\| log m); O(\|C\| log m); O(\|C\|·distinct·log m) | **Yes** | Weighted order-statistic B+-tree (`Off` offsets, key intervals); rank `#{y < v}` of **any** value by one LET-Σ over the descent path + one over the leaf; per-contract breach test = 2 ranks + Δ8 `·`. No `Pos` head needed | [Prog] §2.2; [Eval] `I6Rank.lean`: rank cost 101 / 121 / 171 (depth 2, 2, 3), **171** again with 4 more distinct values out of range; naive 18 / 27 / 33 / **45**; breach test answers correct (`[]`, `[0]`) |
| V3-C5 `get(k)` (range-tombstone part) | O(#RT) as encoded, against R's per-run search | **Yes, per run**; pointwise in `MB` for the memtable | Fragmented tombstones per run (built by the witnessed flush/compaction), fragment tree + per-fragment descending seq chain; observer = descent + chain walk stopping at `seq ≤ p` | [Prog] §2.3; [Eval] `C5Get.lean`: 72 / 83 / 109 on 3 / 5 / 6 tombstones (depth 2, 2, 3), **109** again with 8 tombstones; naive 78 / 102 / 114 / **138** |
| TP B9 `range(…, limit)` | O(log N + k) | **Yes** | Per prefix group B+-tree + row-level `Succ` chain; first row by descent; walk over `(row, count)` pairs stopping at `hi` and at `limit`; counters in `D` through a global `Pos(i)`, `0 ≤ i < N` (K6 pattern) | [Prog] §2.4; [Eval] `TPRange.lean`: 183 / 194 / 225 on 4 / 6 / 8 rows for `limit 2` over a range holding every row; +20 per extra output row (216 / 236 / 256 for limit 1 / 2 / 3); naive (rank-counted LIMIT) 209 / 415 / 693 |
| TP B10 (a) delete a district's maximal order(s) | O((‖B‖ + \|Del\|)·log N) | **Yes** | Per-district order chain; new `MaxO` by a TC down the predecessor link whose edge leaves **deleted** rows only | [Prog] §2.5; [Eval] `TPRange.lean` `newMax`: **27, 27, 27** on 4 / 6 / 8 rows with one deletion; 27 / 39 / 51 for 1 / 2 / 3 deleted maxima; naive 102 / 224 / 394 |
| TP B10 (b) delete a customer's last order | same | **Yes** | Same construction on the per-customer order chain (`LastO`) | [Prog] §2.5 (same query shape as (a); not separately evaluated) |
| TP B10 (c) insert/delete/rename a customer (moves `Med`) | same | **Yes** | `Med` is dropped. Per last-name group chain sorted by `(first, c)`, O(1) witnessed splice per changed customer; `order_status`/`payment` by name walk ⌈n/2⌉ steps (O(g), within B5's and B3's own `g` term) | [Prog] §2.5 |

**K4 verdict [IA].** Under F-029 §3.2's decision rule, **K4 is not forced by any target case**: in each, the bound the case missed is met on frozen C-5.6 by a template-maintained order structure whose maintenance fits the operation's grade, A6-w and `wbits_H`. Record K4 in the minimality ledger as **"considered; not forced"**. The open forcing case stays **composition across owners** [Hyp], which no target exercises.

Four qualifications, each detailed in §3:
1. **I1 append is met only at μ = am** (worst case O(log n) on split cascades). K4 would not change this: any balanced ordered index also pays O(log n) worst case per insert [IA].
2. **New finding: I1 PO6 conflicts with a history-dependent tree.** V3-I1.md discharges PO6's fact level "by construction" because every fact is a function of `S`. A B+-tree's layout depends on history, so that argument fails for this template. A history-independent alternative exists only under an idealised hash or with a weaker log bound (§3.2). **This is the one place where K4 (a hidden index, not facts) has an advantage that is not convenience** [IA]. It is not a bound miss, so the decision rule does not fire; it is recorded as a second candidate forcing argument [Hyp].
3. **V3-C5 is met pointwise in the memtable budget `MB`.** Family-uniformity in `MB` is open, and **K4 would not settle it**: a range tombstone lookup is a stabbing query (`lo ≤ k < hi` over two columns), not K4's one-column range row (§3.3).
4. **Everything is program-level plus `#eval`** (§4). No write program was encoded, and A0–A6 are informal, as in every earlier case.

---

## 1. Method

For each target (PROTOCOL G-2: graded on what is built):
- heads, guards, witness shape and cost rows at program level [Prog];
- the read-side query, and for B10 one write-side delta query, encoded in L₅ on the C-5 model and costed with `costQU5` (E₅) by `#eval` on 3–4 growing tiny instances, against the encoding the original result used ("naive");
- the write side checked against FS-12.9: `work_H` and `wbits_H` (μ stated), **A6-w per step** (`wit_H ≤ c·(‖ā‖ + wlive_R + 1)`, per step even under μ = am), `space_H`.

**What the `#eval` figures show and do not show.** They show the **shape**: the tree observers' cost is unchanged when entries are added **outside** the range at fixed depth, and grows by a constant per extra level, per extra fanout and per output row, while the naive encodings grow with the group. They do **not** show asymptotics. On these instances the tree observers' constants are larger than the naive scans, except on the largest instance of each family (I1: 137 < 150; C5: 109 < 138; TP: 225 < 693; I6's rank stays above its naive count at 12 distinct values, 171 vs 45, though the naive cost grows with every added value and the tree cost does not). The asymptotic claim is the row reading [IA].

**Encoding choices (declared).**
- **Narrow heads** (one value column each, as TP §3.1 uses for L-26). A first version of `I1Sum.lean` with wide heads (`Ent(n, t, lo, hi)`, `Child(p, y, a, b)`) was stopped by me after about 9 minutes (time, not memory; peak about 300 MB). The C-5 cost function computes `gen` by enumerating `D^|U|` for each conjunct, so a conjunct with three unbound variables costs `|D|³` evaluator steps. The narrow-head version ran in 48 s (80 s with one more instance). The E₅ rows charged are the same kind of probe (each atom is one hash probe with `|M|` as before) [IA].
- **Cost order and evaluator order.** As in `Validation/Real/Redis/RunRange.lean`, the cost is computed on the cost-order formula, and answers on long queries are taken from an evaluator-order formula with the same conjuncts permuted (`sumTreeE`, `rangeTreeE`); equivalent by commutativity of `∧`, with no variable capture [IA].
- **I1 key.** The template's tree key is `κ = t·B + n` (ties in `t` broken by id; `B` a template constant). On the instances every `t` is distinct (`t = n`), so the key column is `t` itself [declared simplification].
- **I6 values** are scaled down (`v` stands for `10·v` of I6's example) to keep `D` small.

---

## 2. Constructions

Common pattern (SQLite `scanTC`, Redis `zrank`/`zrange`): an order structure kept **as facts** by the template's own programs; observers read it with a **TC with a ground start**, so FS-12.7 row (TC)(ii) charges `1 + Fwd_all(start)`, the reachable set only; and every walk carries its **stop condition in the edge**, so the reachable set is the path plus the output [Text, FS-12.7 (TC)].

### 2.1 V3-I1 `sum_bounds` (bound O(log n + k); I1 also states `append` O(1))

**Heads [Prog].** V3-I1.md §2's heads (`Clk`, `Nx`, `Cnt`, `Ent`, `Blk`, `Nxt`, `Head`, `Last`, `Fr`), plus a B+-tree over live entries keyed by `κ = t·B + n`: `Child(x, y)`, `NLo(x, a)`, `NHi(x, b)` (node `x` owns `[a, b)` of the key line; the leaves partition it), `LeafOf(pg, n)`, `NLeaf(pg, pg′)` (leaf adjacency), `LCnt(pg, j)` (members per node), `RSpine(x)` (the right spine). Node ids are **minted Idents** (`z_j`), so no node id is supplied by a witness.

**Observer [Prog; encoded].** `sum_bounds(t1, t2) = [y₁ := Σ_{n,lo}[lo : φ]] [y₂ := Σ_{n,hi}[hi : φ′]] (y₁, y₂)`, where φ is: descend from the root along `Child` with `a ≤ t1·B < b` (TC, ground start); from the reached leaf `f`, take `f` or walk `NLeaf` while the next leaf's lower end is `< (t2+1)·B` (TC, ground start); then `LeafOf(p, n) ∧ EntT(n, t) ∧ t1 ≤ t ≤ t2 ∧ EntLo(n, lo)`.
- **Cost** [IA from the rows]: descent O(d·c), walk O(leaves meeting the range) = O(1 + k/c_min) (each reached leaf except the first and last holds only in-range entries), entry reads O(c) per reached leaf, LET-Σ summands O(k). Total **O(log n + k)** at fixed fanout. LET-Σ binds its own variables (the let prefix has no free output variable; RZ N-R3-2 does not bite).
- **[Eval]** (`I1Sum.lean`, `sumLoTree` = the first let alone, the costed form; the second let is the same row again): 99 / 109 / 137 on T4 / T6 / T8 (depth 2, depth 2 with fanout 3, depth 3) and **137 on T12** (T8's tree with 4 more entries in the out-of-range leaves); naive 62 / 84 / 106 / 150 (+11 per entry). Growing the range on T8: 137 (2 entries), 143 (entries 3–4, one leaf), 198 (entries 3–6, two leaves). Answers: `(3, 7)` for `sum_bounds(1, 2)` on every tree, `(3, 11)` for `(3, 6)` on T8, equal to the naive query.

**Writes [Prog].**
- `append(v)`: the new key is the largest (`t = c` is the maximum time, `n = nx` the maximum id). Insert into the rightmost leaf (found by `RSpine`, O(1)). If it is full, a **split cascade** up the right spine: a TC up `RSpine` with ground start whose edge continues only through full nodes (reach = the cascade height `h` + 1). Each split mints one node, sets its `NLo`/`NHi`, moves no entries (right-end insertion starts a new node), and updates `NLeaf`. No witness. Cost O(1 + h·c); `h ≥ j` happens at most once per `c^j/2` appends, so **amortised O(1)**, worst case O(log n). The guard "rightmost leaf not full" short-circuits the cascade query: FS-12.7 row (C) charges ψ only over `gen(φ)`.
- `tick(k)`: expired entries are a prefix of the key order (V3-I1 §2, G5). Delete them from the left end: each deletion is O(1) (`LeafOf` probe); an emptied left-spine node is unlinked (O(c)). The **left spine is allowed to be underfull** (only its nodes), which keeps depth O(log n) while the root has two children; a root with one child is collapsed [IA]. Crossings change `lo`/`hi` only, not the key. So tick = V3-I1's O(K + #expunged + #crossings) + O(1) per emptied node, **amortised O(1) per append** as before.
- `expire_now(n)`: delete from its leaf (O(1) via `LeafOf`); on underflow, merge or borrow with the adjacent sibling (deterministic: no witness), O(c) per level, amortised O(1) for (a, b)-trees with `b ≥ 2a` [IA, standard amortisation]. I1 states no bound for `expire_now`.
- **A6-w:** trivially met (no write uses a witness beyond V3-I1's floor witnesses). **`wbits_H`:** O(1) amortised per append against an O(1)-`wlive` reference, so **met at μ = am**; at μ = wc a cascade step writes O(log n) facts, which fails `wbits_H ≤ c·(wlive_R + 1)` against an array-like reference. V3-I1.md already grades `tick` at μ = am, so the case as a whole is graded am [IA].

**Verdict:** bound met [Prog + Eval shape]. Qualifications: μ = am for `append`; PO6 (§3.2).

### 2.2 V3-I6 (bounds O(|C| log m) for mutations and `admissible_insert`; O(|C|·distinct·log m) for `admissible_remove`)

**Design choice found here.** Maintaining each contract's counts `L_c = #{y < lo_c}` and `U_c = #{y ≤ hi_c}` as heads would make the breach test O(1) per contract. But every insert then writes |C| facts, and `wbits_H ≤ c·g(n)·(wlive_R + 1)` fails at `g ≡ 1` against an order-statistic-tree reference that writes O(log m) words per insert, whenever |C| ≫ log m [IA]. So the template **recomputes** the counts by rank queries instead, which is what the reference does.

**Heads [Prog].** `Mult(x, c)`; `CQ(id, n, d)`, `CR(id, lo, hi)`, `NC(k)` (V3-I6 §2); a B+-tree over distinct values weighted by multiplicity: `Child(p, y)`, `Off(p, y, o)` (total multiplicity under the earlier siblings of `y`; RZ's `Off`), `NLo`/`NHi` (key intervals), `LeafOf(pg, x)`, `Tot(m)`. Node ids minted.

**Rank of an arbitrary value [Prog; encoded].** `#{y < v} = Σ_{y,o}[o : descend(v) reaches y ∧ Child(p, y) ∧ Off(p, y, o)] + Σ_{x,c}[c : x in the reached leaf ∧ x < v ∧ Mult(x, c)]`. The descent is key-constrained (row (TC)(ii)). **No TC tuple carries a computed value**: every summed value is a stored `Off` or multiplicity. So, unlike Redis's rank descent, no `Pos` head is needed, and F-029 K6 does not bite [Eval below; IA]. Cost O(d·c).

**Breach test of `insert(x)` [Prog; encoded as `breachTree`].** For each contract: `L′ = rank(lo) + [x < lo]`, `U′ = rank(hi + 1) + [x ≤ hi]`, breached iff not `L′·d < n·(m+1) ≤ U′·d` (V3-I6 choice 2, Δ8's `·`). The two rank lets sit under the `CQ`/`CR` binders, so their bound variables (`lo`, `hi`) are bound by `gen` (row (C)), and Δ10's `Enum(U)` is a singleton. Cost **O(|C|·d·c) = O(|C| log m)**. `remove` and `replace` adjust by the same indicators.
- `admissible_insert`: per contract, two ranks and the closed form of V3-I6 choice 5, O(|C| log m). The **intersection's finite ends** need the largest admissible lower end and the smallest admissible upper end over contracts. A `¬∃`-maximum over contracts is O(|C|²·log m), which misses the bound when |C| > log m. Fix [Prog]: a template-maintained chain of contracts sorted by `lo` (and one by `hi`), spliced by `sign` with an O(1) neighbour witness (guard: `lo_pred ≤ lo < lo_succ` and `Nxt(pred, succ)`) and unlinked by `release`. The observer walks the chain from the top with an edge that continues only through contracts whose lower end is `−∞`, so it stops at the first contract with a finite lower end (row (TC)(ii); the edge computes that contract's rank, O(log m) per step). Cost O(|C| log m) [IA]. This is the same "stop condition in the edge" pattern; it is also a **K5 (MIN/MAX) case**, not a K4 case.
- `admissible_remove`: per distinct value `x` and contract, the ranks computed once per contract (lets outside the `x` quantifier) and O(1) indicator arithmetic per pair: O(|C|·log m + |C|·distinct), within the bound.
- `sign`: two ranks for the new contract (O(log m)) plus the chain splice (O(1) witness). `release`: O(1).
- `quantile`: I6 states no bound. A rank descent (Redis's `zrange` by index) would need computed bases in `D`, that is a `Pos(i)` head for `0 ≤ i < m`. Here **`m` counts multiplicities**, so `Pos` costs O(m) facts against a reference whose space is O(distinct): `space_H` fails for heavily repeated values. Without `Pos`, a descent choosing at each level the child whose base satisfies `base·d < n·m ≤ (base + w)·d`, with `base` recomputed by a nested LET-Σ, costs O(d²·c) = O(log² m) [IA, not encoded]. Unbounded by I6, so no miss; recorded as a **K6 / Δ9 local-domain rank** limitation.

**Writes [Prog].** An insert of a present value updates `Mult`, and `Off(p, y′, o) := o + 1` for the later siblings `y′` of each path node (a TC up the path with ground start; ≤ c per level; the new values are computed terms written into new facts, never quantified: Δ9). A new value is inserted into its leaf, splitting if full (minted node id, O(c) moved facts), with `Off` updates as above. Remove is symmetric with merges. **O(log m) work and written facts per mutation; no witness** (A6-w trivial); `wbits_H` O(log m) against the OS-tree reference's O(log m) `wlive` [IA].

**[Eval]** (`I6Rank.lean`). Ranks on Q2 (`{1, 2, 3}`): `rank(2) = 1`, `rank(3) = 2`, `rank(9) = 3`; on Q4 (8 distinct values, multiplicities 1, 1, 1, 2, 2, 2, 2, 2): `rank(5) = 5`, `rank(8) = 11`; on Q4w `rank(2) = 1`. Rank cost 101 / 121 / 171 on Q2 / Q3 / Q4 (depth 2, depth 2 with fanout 3, depth 3) and **171 on Q4w** (Q4's tree with 4 more distinct values out of range); naive LET-Σ count 18 / 27 / 33 / 45. Breach test: `insert(4)` on Q2 → `[]`, `insert(1)` → `[0]` (tree and naive agree). Breach cost (one contract) 313 / 372 / 490, naive 112 / 140 / 158. **A first run returned `rank(9) = 0` on Q2**: the "+∞" sentinel was 9, and no node's interval `[a, 9)` holds 9. The sentinel was raised to 99 and the file re-run; the figures above are from the second run (the costs at `v = 2` did not change).

**Verdict:** every I6 bound met [Prog + Eval shape]; `admissible_insert`'s intersection needs a chain walk (a K5-shaped detail, met without K5).

### 2.3 V3-C5 `get(k)` with range tombstones

V3-C5.md §4: the encoded `get` scans `RT` for covering tombstones, O(#RT), "unacceptable as encoded"; the fix was argued, not encoded.

**Design [Prog].** The tombstones of each **run** (memtable, each L0 file, each level: the template's layout heads; V3-C5 §1) are kept **fragmented**: non-overlapping fragments `[a, b)` partitioning the key line, each with the descending chain of the seqs of the tombstones covering it.
- **Heads:** `FChild(r, x, y)`, `FLo`, `FHi` (a tree whose leaves are fragments), `FTop(r, f, s)`, `FNext(r, f, s, s′)`.
- **Built by `flush` and `compact`**, which are already witnessed operations with O(block) witnesses (V3-C5 §4). The witness also lists the fragments and their seq chains. Guards check locally that consecutive fragments abut, and that each fragment's chain equals the seqs of the block's tombstones covering it after the collapse rule (≤ one seq per snapshot stripe: V3-C5's collapse guard). That is O(t·(#pins + 1)) for t tombstones in the block, within the compaction's own O(block) grade when `#pins` is a template constant [IA]. A6-w: O(block) witness against R's O(block) `wlive` (R writes the new run), as V3-C5 §4 already argues for compaction.
- **`get(k)` at snapshot `p`, per run [encoded as `rtTree`]:** descend to the fragment holding `k` (row (TC)(ii)), then walk its chain from `FTop` while `seq > p` (row (ii), the stop in the edge). Cost O(d + #(seqs > p in the fragment)) ≤ O(log #frag + #pins + 1). The full `get` combines this over the `#L0 + L` runs (template parameters) with the point versions of `k` by hash probe, then takes the newest base: a `¬∃`-maximum over at most `#L0 + L + versions(k)` candidates, as V3-C5 §2 already does.

**[Eval]** (`C5Get.lean`). Answers for `k = 1`: `p = 9` → 5, `p = 4` → 3, `p = 2` → none; `k = 5` on F4 → 7; equal to the naive scan. Cost at `(k, p) = (1, 4)`: **72 / 83 / 109** on F2 / F3 / F4 (3 / 5 / 6 tombstones; depth 2, depth 2 with fanout 3, depth 3) and **109 on F4w** (8 tombstones; F4's tree, more tombstones out of range); naive 78 / 102 / 114 / 138. Walk length: 99 / 109 / 108 at `p` = 9 / 4 / 2 (0 / 1 / 2 chain steps; the last also fails the final `≤ p` test).

**The memtable [Prog].** `delete_range` into the memtable must re-fragment: it splits at most two fragments and appends its seq to each of the `j` fragments it covers, O(log + j). `j` is bounded by the memtable's tombstone count, which `MB` bounds, so this is O(1) **per template** (V3-C5's template is one per parameter tuple: G-5 pointwise). Whether a bound **uniform in `MB`** holds is open [Unres]: copying a seq into `j` fragments is Θ(j) writes, against a skiplist reference's O(log) per `delete_range`. A segment-tree-style structure with max-seq augmentation answers current reads in O(log) with O(log) writes, but snapshot reads (`seq ≤ p`) make it a 3-sided query [IA, not built].

**Verdict:** the per-run `get` bound is met [Prog + Eval shape]; memtable pointwise in `MB`. **K4 would not help the residual:** "covering `k`" is `lo ≤ k ∧ k < hi` over two columns, and K4's row (`R(ḡ, y, z̄) ∧ lo ≤ y < hi` for one ordered column `y`) returns every tombstone with `lo ≤ k`, which is not output-bounded [IA]. The V3-C5 **iterator** is RK's NL-R2 / F-029 K7 (multi-run merge), outside X-ORD's targets, and unchanged.

### 2.4 TP B9 `range(T, prefix, lo, hi, dir, limit)` (bound O(log N + k), k the output length)

**Heads [Prog].** For each range-able table and prefix group: a B+-tree over the last key column (`Child`, `NLo`, `NHi`, `LeafOf`, `NLeaf`; minted node ids) and a row-level doubly linked chain `Succ(g, x, x′)` (predecessor by the hash index on the third column). One global `Pos(i)`, `0 ≤ i < N` (N the row count), maintained by every insert and delete (O(1)): it puts walk counters into `D` (Δ9; RZ N-R3-1; F-029 K6). Space O(N), within B11.

**Observer [Prog; encoded as `rangeTree`, `asc`].** Descend to the leaf holding `lo`; `x₀` = the row `≥ lo` in that leaf or the first row of the next leaf, whose predecessor is `< lo` or absent (O(c)); then a TC over `(row, count)` pairs from `(x₀, 1)` along `Succ`, edge `y < hi ∧ i′ = i + 1 ∧ i′ ≤ limit ∧ Pos(i′)`. Row (TC)(ii) charges the reached pairs: at most `k = min(limit, |range|)`. Output `(x, i)`, so the client reads the order (RZ's presentation). `desc` is the same walk along the predecessor index from the last row `< hi` [IA, not encoded]. **O(d·c + k)**. `LIMIT` needs neither a witness (L-105) nor a truncating decoder: the counter in the edge is enough, given `Pos`.

**[Eval]** (`TPRange.lean`). `range(1, 9, limit 2)` = `{(1, 1), (2, 2)}` on T4 and T8, `range(3, 9, limit 3)` = rows 3, 4, 5, `range(2, 4, limit 5)` = rows 2, 3 (stops at `hi`); the naive query agrees. Cost for `limit 2` over a range that holds every row: **183 / 194 / 225** on 4 / 6 / 8 rows (the increments are fanout and one more level; the rows beyond the limit are not charged); on T8 with limit 1 / 2 / 3: 216 / 236 / 256 (+20 per output row). The naive query (TP §3.5: filter, then a rank count per candidate) costs **209 / 415 / 693**.

**Writes [Prog].** Each row insert or delete in a range-able table updates its group's tree (descent O(d·c), split or merge with minted ids, no witness) and splices `Succ` (O(1)). O(log N) per row: within B1 (O(L·log N)), B2/B4 (only non-key columns change, or rows appended at the maximum / deleted at the minimum: NEW_ORDER, ORDER, ORDER_LINE are appended at the max end, Delivery deletes the min) and B10 (O(‖B‖·log N)). A6-w: no witness. `wbits_H` O(log N) per row against `R_tpcc`'s B-tree [IA].

### 2.5 TP B10 (a), (b), (c)

- **(a) A district's maximal order(s) deleted, or `next_o` lowered.** Per-district order chain (`Succ` by `o`; TP §4's "witness-certified doubly linked chains", here without witness for New-Order's appends at the max end, and with an O(1) neighbour witness for `dml` inserts at arbitrary `o`: guard `pred < o < succ ∧ Succ(pred, succ)`). New `MaxO` [encoded as `newMax`]: from the old maximum, a TC down the predecessor link whose **edge leaves deleted rows only** (`ARG_del(x) ∧ Succ(y, x)`), then the reached row not deleted. Row (TC)(ii) charges the deleted run at the top plus one: **O(1 + |Del|)**. [Eval]: answers 7, 6, 5, 8 for deleting `{8}`, `{7, 8}`, `{6, 7, 8}`, `{3}` on T8; cost **27 / 27 / 27** on T4 / T6 / T8 with one deletion and **27 / 39 / 51** for 1 / 2 / 3 deleted maxima on T8 (+12 per deleted row), against the naive `¬∃`-maximum over survivors 102 / 224 / 394.
- **(b) A customer's last order deleted.** The same construction on a per-customer order chain, maintaining `LastO`. O(1 + |Del|) [Prog; same query shape as (a)].
- **(c) Customers inserted, deleted or renamed in a last-name group.** `Med` is **dropped**. TP §3.1 introduced it so that `order_status` by name would be O(1 + L). But B5 is O(log N + g + L) and B3 is O(log N + g), so a walk of ⌈n/2⌉ steps along a per-group chain sorted by `(first, c)`, with a counter (`Pos`) and a maintained group count `GCnt(w, d, last, n)`, meets both [IA]: O(g + L). The chain is spliced in O(1) per changed customer (neighbour witness from `dml`, O(‖B‖) in total; guard `(first, c)` strictly between the neighbours, which are linked). A batch of several inserts into one gap supplies the inserted rows in order with their gap's pre-neighbours; each new link is checked locally, and a deleted run is spliced by the same deleted-only TC as in (a). O(‖B‖ + |Del|) in all [IA]. N-R3 ("observers need a maintained head for medians") no longer binds TP, because B5 itself allows O(g).
- **A6-w:** neighbour witnesses are O(1) per argument row, so `wit_H ≤ c·‖ā‖` [IA]. **`wbits_H`:** O(1) facts per changed row plus the tree's O(log N) [IA].

**Verdict:** B9 and B10 (a)–(c) met [Prog; B9 and (a) with Eval shape]. TP §4 had argued this fix; it is now built at program level, which PROTOCOL G-2 requires for it to count.

---

## 3. Where the order-link designs strain, and why

### 3.1 Write-side grades

| Case | Write-side cost of the order structure | A6-w | `wbits_H` | Mode |
|---|---|---|---|---|
| I1 | append O(1) am, O(log n) wc; tick O(1) per expunged entry; expire_now O(1) am | no witness | O(1) am | **am** (wc fails `wbits` on cascades against an O(1)-`wlive` reference) |
| I6 | O(log m) per mutation (`Off` along the path) | no witness | O(log m) vs OS-tree O(log m) | wc |
| C5 | in flush/compaction: O(t·(#pins + 1)); memtable `delete_range` O(log + j) | O(block) witness, as V3-C5 already | O(block) | wc, pointwise in `MB` and `#pins` |
| TP | O(log N) per row; O(1) chain splice; O(1 + \|Del\|) new extreme | O(1) per argument row | O(log N) per row | wc |

**Witness-free tree maintenance.** Every split, merge and borrow here is determined by the state, and new node ids are **minted** (`z_j`, FS-7 invention). No witness is therefore needed, and A6-w is trivial. This matters because **A6-w is per step even under μ = am** (FS-12.9): a witnessed split cascade (O(d) words) on an append whose reference writes O(1) words would fail A6-w on the cascade step. SQLite and Redis used witnessed layouts at program level, against references with O(log N) `wlive`, where that was allowed [Text, SQ §2.2, RZ §4 item 5].

**What K4 would and would not change [IA].** Under K4, `wbits_H` would still charge the hidden ordered index (Hyp-E's index updates are part of `Σ 2^{arity}` per fact). Any balanced ordered index has O(log n) worst-case inserts. So K4 does not give I1 a worst-case O(1) append either. K4's write-side gain is **design effort** (no tree programs), not grade.

### 3.2 New finding: I1 PO6 and history-dependent layouts [IA]

V3-I1.md obligation 6 (no residue) discharges the **fact level** "by construction: every fact of `F|V_K` is a function of S". A B+-tree's node set and leaf boundaries depend on the order of appends, expiries and merges, so two histories reaching the same `S` can leave different facts. With this template, PO6's fact-level argument **fails** (the device level was already "not expressible", V3-I1 §3).

Ways out, none of them built:
- **(i) A canonical structure over the id space.** The implicit binary tree over ids `[0, 2^h)` keeps only nodes that cover live ids, with per-node maximum `t` (`t` is non-decreasing in id, G5). It is a function of `S`, and children are computed keys `(j − 1, 2q)` / `(j − 1, 2q + 1)` that are in `D` because the node facts exist. But its depth is log(max − min live id), not log n: an adversary that `expire_now`s most of a long run leaves n small and the depth large. So **O(log n + k) is missed under adversarial `expire_now`**, and met when live ids are dense.
- **(ii) A treap or skip list with hash-derived priorities.** History-independent, and expected O(log n) under an idealised hash (PROTOCOL G-3: external, undischarged). But on C-5.6 the priority of an `Int` id needs `H` of an `Int`, and Β₅ has no `Int → Str` (L-12; F-029 A2 `iser`). A witnessed arithmetic priority (`a·n mod p`, by the floor-witness pattern of `append`) is canonical but not random, so its balance is not guaranteed.
- **(iii) K4.** A hidden index is representation-layer, so the fact set stays a function of `S`.

**Status.** This is not a missed **bound**, so F-029 §3.2's decision rule does not fire. It is the only target where an order-link design trades against another obligation, and K4, A2 (`iser`, giving (ii) under G-3) or a declared weakening (i) resolves it. **Recorded as a second candidate forcing argument for K4 [Hyp]**, weaker than composition: it needs an invention with a no-residue or history-independence obligation **and** an ordered bound. None of the other targets has such an obligation (TP, C5 and I6 do not require same-`S` ⇒ same facts; C5 puts layout outside identity, V3-C5 §1).

### 3.3 Cases where no built design meets a bound

**None among the X-ORD targets.** The residuals, with their causes:

| Residual | Cause | Would K4 fix it? |
|---|---|---|
| I1 `append` wc O(1) | split cascades | No (balanced indexes are O(log n) worst case) [IA] |
| I1 PO6 fact level (§3.2) | layout depends on history | Yes, or A2 + G-3, or a weaker bound |
| V3-C5 memtable, uniform in `MB` | a range tombstone written into Θ(j) fragments; snapshot reads are 3-sided | No (stabbing ≠ one-column range) [IA] |
| I6 `quantile` (no stated bound) | Δ9: computed ranks not in `D`; `Pos` over `m` (with multiplicity) breaks `space_H` | No: K4's row gives no rank. F-029 K6's limit text applies |
| V3-C5 iterator, RK W5 (not X-ORD targets) | NL-R2 multi-run merge (F-029 K7) | No: K4 gives O(R·log n) per seek, not the cross-call heap (F-029 K7) |

**A6-w witness size** was never the obstacle: every design is witness-free or uses O(1) witnesses per argument row, except compaction's O(block) (§3.1).

### 3.4 K6 (ranks in `D`) in practice

Three of the five targets need a `Pos`-style head: TP's `LIMIT` walk, TP (c)'s median walk, and I6's `quantile`. For TP it is one global `Pos(i)` with `i < N`, at O(N) space, which B11 allows. For I6 it would be O(m) with multiplicity, which `space_H` does not allow against an O(distinct) reference. **I6's rank of arbitrary values needs no `Pos`**, because it sums stored offsets rather than carrying a base through a TC. This supports F-029 K6 as limit text plus pattern, and adds one caveat to that pattern: **`Pos` over a weighted size is not free** [IA].

---

## 4. Lean files

All under `formal/lean/Quintessence/Experiments/XOrd/`. Each was checked alone with a copy of `scripts/leancheck.ps1` (same watchdog, 20 GB cap, same `lake env lean -j2` call; the copy only prints the full output, so that `#eval` results are visible), under the `formal/lean/.leanlock` lock, which I took with `mkdir` and released after the last run. No `sorry`, `admit`, added axiom or `native_decide`; no `lake build`; **no kernel theorem**: every figure is `#eval`. Each file also `#eval`s `Query.progOK` (well-formedness incl. Δ9's let test) of its queries: all `true`.

| File | Contents | Last run |
|---|---|---|
| `I1Sum.lean` | `sumTree`/`sumTreeE`/`sumLoTree` (tree), `sumNaive`/`sumLoNaive`; T4, T6, T8, T12 | errors 0, peak 299 MB, 80 s |
| `I6Rank.lean` | `rankTree`, `rankNaive`, `breachTree`, `breachNaive`; Q2, Q3, Q4, Q4w | errors 0, peak 302 MB, 199 s |
| `C5Get.lean` | `rtTree`, `rtNaive`; F2, F3, F4, F4w | errors 0, peak 298 MB, 5 s |
| `TPRange.lean` | `rangeTree`/`rangeTreeE`, `rangeNaive`, `newMax`, `newMaxNaive`; T4, T6, T8 | errors 0, peak 301 MB, 12 s |

**Killed or stopped.** Nothing was killed by the watchdog. Two runs were **stopped by me** (time, not memory; peaks about 300 MB):
- the first, wide-head `I1Sum.lean`, after about 9 minutes;
- a timing probe of the same wide-head queries (`I1Probe.lean`, since deleted), after about 3 minutes on its T6/T8 instance.

Its T4 part had finished in 7 s (`sumLoTree` cost 89 on the wide-head encoding). The cause and the fix (narrow heads) are in §1. Two runs failed to elaborate and were fixed: `TPRange.lean` (an `Int`/`Nat` coercion; missing `open` of `setGL`, `Γ0`, `env0`, `ρ0`). `I6Rank.lean`'s first run gave the wrong `rank(9)` (sentinel; §2.2) and was re-run. The other agent's untracked files in `formal/lean/Quintessence/C5/` (`EvalIx*.lean`) were not touched.

---

## 5. Conclusion for F-029

1. **K4: not forced** by V3-I1, V3-I6, V3-C5 `get`, or TP B9/B10 (a)–(c) on frozen C-5.6 [IA; program-level constructions with `#eval` cost shapes]. Ledger entry: "considered; not forced". The open forcing arguments are (1) **composition across owners** (F-029's, untested) [Hyp] and (2) **history-independence obligations combined with ordered bounds** (new, §3.2) [Hyp]. The v4 commission (F-029 §6.2 item 2) could include one case of each.
2. **The rebuilt constructions become C-6 regression constructions** (F-029 §3.2, last bullet). In order of what they exercise:
   - TP `range` with `LIMIT` (`Pos` + counter walk);
   - B10 (a) (deleted-only TC);
   - I6's per-contract rank lets (ranks of arbitrary values without `Pos`);
   - C5's fragment walk;
   - I1's witness-free right-end tree.
3. **Consequences for other F-029 rows** [IA]:
   - **K5:** I6's `admissible_insert` and C5's `get` combination both need an extreme over a set. Each was met by a chain walk or a constant-size `¬∃`, but K5 would remove that design work.
   - **K6:** add the weighted-`Pos` caveat (§3.4).
   - **K9** is not exercised: no read-only witnessed operation was needed.
   - **K0:** unaffected (no cost row changed).
4. **What this does not show:** any asymptotic bound as a theorem; A0–A6 of any template; the write programs as encoded L₅; behaviour under χ = nc (K3), where foreign commits could break order links that only the template's own programs maintain; the `desc` direction and B10 (b)/(c) as encoded queries.
