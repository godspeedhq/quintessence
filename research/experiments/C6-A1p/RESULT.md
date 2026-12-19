# C6-A1′: the lazy-`delete_range` RocksDB template on **frozen C-5.6**, with the carry walk in place of `div`/`mod`, graded against W1, W2, W4

- **Date:** 2026-12-19.
- **Defined by:** freeze item **C6-A1′** of `foundations/candidates/C-6.6.md` (§0.7; Δ-A1 "The weaker alternative"; U-29, U-30). Wording graded: "a validator grades the lazy template **on frozen C-5.6**, replacing `div`/`mod` with the carry walk (Δ-A1 below): W2 met, W1 and W4 not worse." Re-entry rule (§0.7): "If it is missed for a reason the carry walk causes, Δ-A1 returns as **forced**."
- **Foundation:** frozen `foundations/frozen/C-5.6-v1/C-5.6.md`, read with frozen C-4.12 for the clauses C-5.6 keeps (FS-4.3's TC clause, FS-12.7's row (TC)). Model: `formal/lean/Quintessence/C5/` (`L5`, `Cost5` = E₅, `EvalIx`, `Safe5`, `Core`). **No C-6 symbol is used, and only C5 is imported.**
- **Specification:** `validation/real-structures/rocksdb/SPEC.md` §7 tier T-W, rows W1, W2, W4 (and W7/W8 for the chain upkeep), worst case. Grades to compare with: C6-A1 (`research/experiments/C6-A1/RESULT.md` §0) and RK (`validation/real-structures/rocksdb/RESULT.md` §4.1).
- **Who built it.** I am a validator. The carry walk is the C-6 designer's sketch (C-6.6 A1 3). I built it, and corrected it in two small ways (§2.4). This is **regression-like evidence**: I had read C6-A1, C-6.6 and the designer's sketch before building.
- **Isolation.** The sealed repository was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened. No existing file and nothing under `foundations/` was changed. Nothing was committed or pushed.

**Labels** (as in C6-A1):
- [Def] definition.
- [Text] read from a cited file; quoted where it matters.
- [Prog] written at program level (heads, guards, witness shape, programs, cost rows), not encoded.
- [Eval] computed by Lean `#eval` on the C5 model: `Ix.evalQIx` for answers, `costQU5 64` for E₅ costs. **Not a proof.**
- [MC] kernel-checked Lean, in general.
- [MC-bounded] kernel-checked on a stated finite instance.
- [IA] informal argument.
- [as reported] another result's claim, cited, not re-run.

---

## 0. Answer

**U-30: yes** [Text, §1]. A (TC) edge may mention a let-bound integer. Row (TC)'s step 1 enumerates only `U_φ(b) \ (x̄ ∪ ȳ)`, and a let variable is never in any `U_φ(b)`. Issue 34 restricts only TC **start** terms. The path ranges over `D`, as FS-4.3 requires, and the chain's integers are stored values, so they lie in `D`.

**The construction is admissible and built** (§2): the count chain, its upkeep in every write, flush, compaction and crash, and a `get` whose encode step is the carry walk plus eight byte lets. The encode step is **encoded in L₅** and evaluated on the C5 model. It gives the right answer on six instances with carry `q = 0, 1, 3, 6`, `N` up to `7·2⁶⁴ − 7`, including SPEC §11's wrap [Eval]. On the smallest instances, the answer and cost are also [MC-bounded].

| SPEC bound | C6-A1 (lazy, on C-6, `div`/`mod`) | C6-A1′ (lazy, on frozen C-5.6, carry walk) | Evidence for C6-A1′ |
|---|---|---|---|
| **W1** `put`/`delete`/`single_delete`/`merge`: O(log M + cells(k, v)) | **Met** [Prog/IA] | **Met** [Prog/IA]. The writes are C6-A1's plus one chain append: probe `Len(L)`, then replace it and insert `CSucc(L, L+1)`. That costs O(1 + cells(L)), and `cells(L) ≤ cells(last_seq)`, which the write already pays for `LastSeq := s` | §2.2, §3.1 |
| **W2** `delete_range`: O(log T_m + cells(b, e)) | **Met** [Prog/IA]: O(1 + cells(b, e)) | **Met** [Prog/IA]: unchanged. A range tombstone is not a point entry and does not touch the chain | §2.2 |
| **W4** `get`, current state | **Met** [Prog; components Eval] | **Met** [Prog; encode step Eval; whole `get` composed, IA]. The encode adds O(1 + q)·O(cells) with q ≤ ops(k), plus a constant | §2.3, §3.2 |
| **W4** `get`, at a snapshot | **Met** [Prog; components Eval] | **Met**: same as current. q is bounded by the snapshot's own ops(k), and the chain covers every entry a snapshot can see | §2.3, §3.2 |
| (chain upkeep) W7 `flush` O(M log M + T_m log T_m); W8 `compact` O(I·log R_in + S) | not graded (C6-A1 §5) | **Within both** [Prog/IA]: x ≤ M (flush) and x ≤ I (compaction) links are removed by a bounded backward walk, O(1 + x) | §2.2, §3.3 |

**C6-A1′ verdict: met.** W2 is met; W1 and W4 (current and snapshot) keep C6-A1's grade "met". So they are not worse than C6-A1, and not worse than the original eager grades either. The carry walk causes no miss. **Consequence:** Δ-A1's re-entry condition ("returns as forced if the carry walk misses a graded bound") is **not triggered**. Δ-A1 stays in the ledger as "considered, not forced". RK W2 is a construction gain on frozen C-5.6, as C-6.6 §4.9 row 1 predicts.

**What the encode costs** [Eval], against C6-A1's `div`/`mod` encode on C-6 (E₆ 246 to 255):
- the carry walk is **+40 to +41 E₅ per unit of carry**, with the entries held fixed (81 / 204 / 324 at q = 0 / 3 / 6). It is **flat in the chain length** (106 / 106 / 106 at L = 2 / 6 / 12);
- the eight byte lets plus the CAT cost about **1.2·10⁵ to 2.2·10⁵ E₅**. That figure depends on the digit values (≤ 255 per level) and on `cells(N)`, not on q (§3.2, controls);
- about 1000× C6-A1's `div`/`mod` encode, but O(1). It is about a third of `EncodeC5.lean`'s nested chain (≈ 6·10⁵), because each digit is kept in a let instead of being re-derived for every byte.

---

## 1. U-30, answered from the frozen text

**Question** (C-6.6 §8): "does FS-12.7's (TC)(ii) row admit an edge that mentions a let-bound integer (needed by the carry walk)?"

**Answer: yes.** Four clauses settle it [Text]:

1. **Row (TC), frozen C-4.12 FS-12.7** (C-5.6 keeps it: §1.0F F-28, "Old rows (C), (N), (F), (IFP), (TC) … EXACT"):
   > "**Step 1:** enumerate `U₁ := U_φ(b) \ (x̄ ∪ ȳ)` … **Step 3:** … the edge relation `φ(ā, ā′)` is now fixed … (ii) `s̄` ground: `1 + Fwd_all(s̄)`"

   Only the edge's **unbound** free variables are enumerated.
2. **C-5.6 Δ10, Bindings:**
   > "**A let variable is in `B` from its let onward, whatever its value**, so it is never in any `U_φ(b)` and is never enumerated [Fix 56]."

   and
   > "**Let variables are ground** [Def]. Wherever a row asks whether a variable is bound or a term is ground (rows (A1) to (A3) included), a let variable in `B` counts as bound and ground whatever its value, and its value enters the row as any ground value does."

   So `N` in the edge `CSucc(x, y) ∧ y·2⁶⁴ ≤ N` adds nothing to `U₁`, and the comparison is charged as a ground comparison at each step.
3. **Scope, C-5.6 Δ9 (FS-4.2):**
   > "`y` is a new variable, the **let variable** … It is bound in `ψ` only."

   The carry let `Q` is inside the `ψ` of `N`'s let, so `N` is in scope in `Q`'s body, including inside the TC edge. The 𝓛0 test only forbids rebinding `N`: "No binder inside `φ`, `u`, `k` or `ψ` … binds `y`." The TC binds `x, y`, which are distinct from `N`.
4. **What issue 34 restricts, and what it does not** (C-5.6 Δ9):
   > "**A let variable is not a safe TC start** [Def]. Under M10-3's `safe` reading (RC-25), each start term of a TC atom must be one of: a variable bound at its sort by a quantifier, an IFP, a `#` or `Σ` aggregate, or the `x̄` of an aggregate let; a parameter `$j` of that sort."

   This restricts **start terms** only. The model agrees: `Formula.safe5`'s TC case is `φ.tcFree5 && startOK5 argS Γ xs ss`, so it checks the edge only for nested TC [Text, `C5/Safe5.lean`]. Note that a **constant** is not a safe start either, since `termOK5` accepts only `.var` and `.arg`. So the walk cannot start at the literal `0`. It starts at `z` with `∃z. CZero(z)` (§2.4).

**The path condition.** FS-4.3 (frozen C-4.12) says: "there is a sequence `ā₀ = val(s̄), …, ā_k = val(t̄)` with `k ≥ 1`, every `āᵢ ∈ D_{s̄}`". C-5.6 Δ9 adds: "every TC path range[s] over `D` only". The walk's nodes are `0, …, q`, which are values of the stored head `CSucc`, so they are in `D(φ, S, π̄) ⊇ vals(S, refs(φ))`. `N` itself is computed and need not be in `D`, but it appears only inside a comparison term, as Δ9 allows.

**The model agrees** [MC + Eval]. `Cost5.costE5`'s TC case enumerates `unb5 Bl Γ env (φ.fv \ (xv ∪ yv))`, and `unb5` removes let variables (`Bl`). Two theorems are proved by `decide`: `Carry.carryQ_safe5` (`safe5 = true`) and `Carry.carryQ_letOK` (the 𝓛0 let test). The same pair holds for the whole encode query (`Encode.encQ_safe5`, `encQ_letOK`). The second half of U-30 ("If not, is there an equivalent with the bound passed as a stored value?") therefore does not arise.

---

## 2. The template `K_lazy′` (program level, on frozen C-5.6)

`K_lazy′` is C6-A1's `K_lazy` (C6-A1 §2) with three changes: the count chain (§2.1), its upkeep (§2.2), and the encode step of `get` (§2.3). Everything else is C6-A1's, unchanged: runs, per-run trees, the memtable tombstone chain, SST fragment trees, the operand fold, `probed`, `hasBase`, the stripe-collapse witness in compaction, and crash/recovery. None of these uses `div`/`mod`; C6-A1 used them only in the encode step (C6-A1 §2.3; C-6.6 Δ-A1 F1(i)).

### 2.1 New heads [Def]

- `CSucc(i, i+1)` for `0 ≤ i < L`, and `Len(L)` (one row). **Invariant:** `L` = the number of stored point entries, over every memtable and live file, all families (one chain per store).
- `CZero(0)`: one constant row. It makes the walk's start a quantifier-bound variable (issue 34).
- Kept from C6-A1: `Byte(j, s)` (256 rows). Added as a template constant: `ByteK(j)` (the 256 keys, as `EncodeC5.lean`).

### 2.2 Programs: chain upkeep, with cost

| Program | Chain change | Cost of the change | Bound |
|---|---|---|---|
| `put`, `delete`, `single_delete`, `merge` (each adds one entry) | read `Len(L)` (one probe); delete `Len(L)`; insert `Len(L+1)` and `CSucc(L, L+1)` | O(1 + cells(L)). Since `L ≤ last_seq`, `cells(L) ≤ cells(last_seq)`, which the write already pays for `LastSeq := s` and `ESeq` | **W1** O(log M + cells(k, v)): met as C6-A1 grades it (same reading of the seq's cells as C6-A1 and RK) |
| `write` of m operations | one `Len` read, m links `CSucc(L+i, L+i+1)` | O(m + Σ cells) | W3 = Σ W1 |
| `delete_range` | **none** (a range tombstone is not a point entry, and the carry counts point operands only) | 0 | **W2** unchanged: O(1 + cells(b, e)) |
| `flush(c)` (M entries in, M′ ≤ M out) | `x := M − M′` links removed (below) | O(1 + x) ≤ O(M) | **W7** O(M log M + T_m log T_m): within |
| `compact(c, ℓ, In, Out)` (I entries in, I′ ≤ I out) | `x := I − I′` links removed | O(1 + x) ≤ O(I) | **W8** O(I·log R_in + S): within |
| `crash(app)`, `crash(power, sel)` | the memtable entries lost (m) take their links with them, as RK's crash already deletes memtable-derived index facts (RK RESULT §2.2) | O(1 + m) | crash has no SPEC bound (RK records Θ(memtable·R·log n) already) |
| `open()` replay | one append per replayed entry, as in a client write | O(1) per record | **W9**: within |

**Link removal** [Prog]. The program reads `Len(l)` and computes `L′ := l − x`, where `x` is counted inside the step's own O(M) or O(I) work. It deletes the facts of the query

```
{ (i, j) : ∃l. Len(l) ∧ (j = l ∨ TC_{a,b}[CSucc(a, b) ∧ L′ < a](j, l)) ∧ CSucc(i, j) }
```

then replaces `Len(l)` by `Len(L′)`. Row (TC) case (iii) applies (`t̄ = l` ground, `s̄ = j` free): `1 + Bwd_all(l)`. Each backward step probes `CSucc(·, b)` on its second column, where every column subset is indexed. The walk stops at `a = L′`, so it visits `x` nodes, and each `CSucc(i, j)` with `j` ground is one probe. Cost O(1 + x) [IA, from the rows]. A plain `{(i, j) : CSucc(i, j) ∧ j > L′}` would cost Θ(L) under row (A1) and is **not** used.

**Space** [IA]: O(stored entries), which is within W10. Not graded.

### 2.3 The observer `get(c, k, x)`

This is C6-A1's `Get.getQ` with the encode step replaced. `SUM`, `CNT`, `NB` and `PB` are C6-A1's four LET-Σ over `Run(r) ∧ … ∧ probed(r) ∧ inRun(r, c)`, unchanged [Def].

```
[SUM][CNT][NB][PB]                                         -- C6-A1, unchanged
[N  := Σ_{r,c,n}[n : Run(r) ∧ (EOp(c,n) ∨ EPut(c,n)) ∧ probed(r) ∧ inRun(r,c)]]     -- = NB + SUM
[Q  := Σ_q[q : ∃z. CZero(z) ∧ (q = z ∨ TC_{x,y}[CSucc(x,y) ∧ y·2⁶⁴ ≤ N](z, q))
                 ∧ q·2⁶⁴ ≤ N ∧ N < (q+1)·2⁶⁴ ∧ ∃w. CSucc(q, w)]]
[B₇ := Σ_x[x : ByteK(x) ∧ A₇ + x·256⁷ ≤ N ∧ N < A₇ + (x+1)·256⁷]]   …   [B₀ := …]
[Y := CAT_{i,s; key i}[s : (0 < CNT ∧ ⋁_{j<8} (i = j ∧ Byte(B_j, s)))
                         ∨ (CNT = 0 ∧ i = 0 ∧ ∃r c n. Run(r) ∧ EVal(c,s) ∧ EPut(c,n) ∧ probed(r) ∧ inRun(r,c))]]
0 < CNT + PB.     output (Y)
```

with `A_j := Q·2⁶⁴ + Σ_{t=j+1}^{7} B_t·256ᵗ`.

**Correctness** [IA, with MC parts]:
1. `N = NB + SUM` is the decoded base plus the operands' sum.
2. At most one `Put` is in the selection, since probing stops at the first run with a base. So `NB < 2⁶⁴` and `SUM ≤ CNT·(2⁶⁴ − 1)`, hence `N < (CNT + 1)·2⁶⁴` and **`q := ⌊N/2⁶⁴⌋ ≤ CNT = ops(k)`**.
3. If `CNT + PB ≥ 1`, then `q ≤ CNT + PB − 1 < L`, because those `CNT + PB` entries are stored. So `0 → 1 → … → q` lies on the chain and `CSucc(q, q+1)` exists.
4. The TC reaches exactly `{1, …, q}`: an edge `(y−1, y)` holds iff `y·2⁶⁴ ≤ N`. The disjunct `q = z` covers `q = 0`, because TC paths have length ≥ 1. The two comparisons pick out the one true `q`, so the Σ over a single binding gives `Q = q`.
5. Each byte let has exactly one satisfying `x`, the digit `b_j` of `N − q·2⁶⁴`, so `B_j = b_j`. The CAT orders the pieces by `i`, which gives the little-endian `PutFixed64`.
6. If `CNT + PB = 0`, then `N = 0`, and the `∃w` guard may make `Q`'s Σ empty, giving 0, which is still correct. The output is ⊥ in that case anyway.
7. That C6-A1's fold equals SPEC §3.1's read function is C6-A1's [MC] (`Fold.walk_eq_lazy`, `Fold.walk_runs`) [as reported]. Its `digits_eq_enc` concerns the `div`/`mod` digits, so for this encode the byte step's correctness is items 4 and 5 plus the [Eval] below.

**No witness, no state.** `get` is an observer. Every quantified value is stored: chain integers, byte keys, codes. `N`, `Q`, `B_j` and `A_j` appear only inside terms and comparisons. No TC starts at a let variable or at a constant (`safe5`, machine-checked for the encoded part).

### 2.4 Two corrections to the designer's sketch

C-6.6's sketch is `TC[CSucc(x, y) ∧ y·2⁶⁴ ≤ N](0, q)` with `¬((q+1)·2⁶⁴ ≤ N)`. As written it is not quite right:
- **q = 0.** TC paths have length ≥ 1 (FS-4.3), so `TC(0, 0)` is false when no cycle exists. The carry `q = 0` (every `N < 2⁶⁴`) needs the disjunct `q = z`.
- **The start `0`.** A constant is not a safe start under issue 34 (`termOK5` accepts `.var`/`.arg` only). The start is `∃z. CZero(z)`.

Neither correction changes the cost order. Separately, C-6.6 Δ-A1 names "W6/W7" for compaction, but in SPEC §7, W6 is snapshots/iterators, W7 is `flush` and **W8 is `compact`**. I graded against W7 and W8.

---

## 3. Grades

### 3.1 W1 and W2

**W1 met** [Prog/IA]: C6-A1's write programs (no read of other entries, byte witness, memtable path witness, O(log M + cells)) plus the O(1 + cells(L)) chain append. **W2 met** [Prog/IA]: unchanged, O(1 + cells(b, e)), uniform in `T_m` and in the number of covered keys. As in C6-A1 and RK, the write programs are written at program level and not encoded.

The cells reading, stated so it can be checked: `cells(L)` grows like `log L / 64`, which is not bounded by `log M`. It is bounded by `cells(last_seq)`, which every graded write already pays (RK and C6-A1 both store `ESeq = LastSeq + 1`). I grade it as they did. On a reading that charged `cells(last_seq)` against W1, RK and C6-A1 would miss too, so it cannot make C6-A1′ worse than either.

### 3.2 W4

Cost by FS-12.7's rows [IA], with [Eval] figures from `costQU5` (u = 64):

| Component | Row | Cost | [Eval] |
|---|---|---|---|
| `SUM`, `CNT`, `NB`, `PB`, and the new `N` (same shape) | LET-Σ over `probed ∧ inRun` | O(T_m + Σ_probed (log n_run + log F_run) + ops(k)) each | C6-A1's components [Eval on C-6, as reported]. They contain no `div`/`mod`, and E₆ = E₅ on L₅ formulas (C6-1 conservativity) [as reported]. Not re-run on C5 |
| carry `Q` | LET-Σ; (D) row with `q = z` at 1; (TC) case (ii), `1 + Fwd_all(z)`, `Exp(0) = {0, …, q}`; each `fx` is one ground `CSucc` probe plus one comparison costing O(cells(y)) | **O((1 + q)·cells)**, q ≤ ops(k) | `Carry.lean`. Entries fixed (base + 7 operands, L = 8), **q = 0 / 3 / 6: 81 / 204 / 324** (+41, +40 per unit of q: linear). q fixed at 1, **L = 2 / 6 / 12: 106 / 106 / 106** (flat in the chain). Entries and q growing together, q = 0 / 1 / 3 / 6: 63 / 106 / 193 / 322 |
| bytes `B₇ … B₀` | eight LET-Σ: (A1) on `ByteK` (257), then the comparisons for each of the 256 keys, and the `lt` test only for `x ≤ digit` | O(1)·cells(N): 8 × 256 levels, independent of q, L and the data size | see the next table |
| `Y` | LET-CAT with `U = ∅`; (D) row over 8 disjuncts; one ground `Byte` probe each | O(1) | included below |

**Whole encode step** (query `encQ` = `N`, `Q`, the eight byte lets and the CAT) [Eval, `Encode.lean`]. The split is by subtracting `costQU5` of the carry-only query on the same structure:

| Instance | N | q | digits (little-endian) | `encQ` total | carry part | bytes + CAT |
|---|---|---|---|---|---|---|
| E0: base 5, op 3, L = 2 | 8 | 0 | `[8,0,…,0]` | 117 854 | 63 | 117 791 |
| E1: base 7, op 2⁶⁴−1, L = 2 (SPEC §11 wrap) | 2⁶⁴ + 6 | 1 | `[6,0,…,0]` | 140 427 | 106 | 140 321 |
| E3: base `0x0102030405060708`, 3 ops 2⁶⁴−1, L = 6 | 3·2⁶⁴ + `0x…0705` | 3 | `[5,7,6,5,4,3,2,1]` | 141 548 | 192 | 141 356 |
| E6: base and 6 ops, all 2⁶⁴−1, L = 9 | 7·2⁶⁴ − 7 | 6 | `[0xF9, 0xFF × 7]` | 218 898 | 322 | 218 576 |
| F6 (control): base 0, 6 ops 2⁶⁴−1 and 7, L = 8 | 6·2⁶⁴ + 1 | 6 | `[1,0,…,0]` | 140 360 | 324 | 140 036 |
| G0 (control): base 2⁶⁴−1, op 0, L = 2 | 2⁶⁴ − 1 | 0 | `[0xFF × 8]` | 212 464 | 67 | 212 397 |

All six answers equal `(N, ⌊N/2⁶⁴⌋, PutFixed64(N mod 2⁶⁴))` [Eval]. For example, E3 gives `[5, 7, 6, 5, 4, 3, 2, 1]`, and E1 gives `[6, 0, …, 0]` (the wrap).

**Reading** [IA, from the rows and the controls]: the bytes-and-CAT part does **not** grow with q. F6 (q = 6, digits `[1,0,…]`) costs 140 036, against E1's 140 321 (q = 1, digits `[6,0,…]`). G0 (q = 0, all digits `0xFF`) costs 212 397, against E6's 218 576 (q = 6, digits `0xF9, 0xFF…`). What moves it is (a) the digit values: at each level the `lt` test is charged only for the `x ≤ digit` that pass `le`, at most 256; and (b) `cells(N)`, through the comparison and term charges: E0 (N one cell) against E1 (two cells), and G0 against E6. Both are bounded: (a) by a constant (all digits `0xFF`, about 2.1·10⁵ to 2.2·10⁵ here), and (b) by O(cells(N)) = O(1 + cells(ops(k))), the same cells reading as the carry step. The carry part is linear in q (63 → 322) and is about 0.15 % of the encode at q = 6

**Composition** [IA], as in C6-A1 §3.2:
- `get` = C6-A1's four lets + `N` (same order) + the carry O((1 + ops(k))·cells) + the bytes and CAT O(1)·cells.
- Total: **O(T_m + Σ_probed (log n_run + log F_run) + ops(k))**, inside W4's `O(T_m log T_m + Σ_probed (log n_run + log F_run) + ops(k))`, for the current state and every snapshot alike.
- The chain's length never enters: the walk stops at q, and every other probe is ground ([Eval]: flat in L).
- Versions of `k` newer than the snapshot are not walked (C6-A1's descent), and they do not raise q, because q ≤ the snapshot's ops(k). So W4's "in particular" clause holds.
- The cells factor per carry step, O(cells(y)) for y ≤ q, has the same form as C6-A1's per-operand `ESeq(y) > ts` comparison, which costs O(cells(seq)). So it adds nothing beyond the reading under which C6-A1's walk is graded "O(ops(k))".

**W4 grade: met**, current and snapshot. This is C6-A1's grade, and its two stated readings carry over (SST seq search against `log F_run`; L0 files not containing `k`).

### 3.3 Compaction and flush (the chain upkeep)

As §2.2: O(1 + x) with x ≤ I (compaction, **W8**) or x ≤ M (flush, **W7**), inside both bounds [Prog/IA]. This is the only new work in either step. C6-A1's own changes to flush and compaction (the arithmetic stripe-collapse witness, the fragment sweep) are as C6-A1 left them, which was not graded (C6-A1 §5.3).

### 3.4 Comparison with C6-A1

| | C6-A1 (C-6, `div`/`mod`) | C6-A1′ (C-5.6, carry walk) |
|---|---|---|
| W1 / W2 / W4 cur. / W4 snap. | met / met / met / met | met / met / met / met |
| encode step | O(1), E₆ 246 to 255 | O((1 + ops(k))·cells) + O(1); E₅ ≈ 1.2·10⁵ to 2.2·10⁵ + 41·q |
| extra heads | none | `CSucc`, `Len`, `CZero`, `ByteK` |
| extra write work | none | O(1 + cells(L)) per entry written; O(x) per flush/compaction/crash |
| encode correctness | [MC] in general (`digits_eq_enc`) | [Eval] on 6 instances; [MC-bounded] on the carry (§5); [IA] in general |

---

## 4. What is not shown, and side effects

1. **Regression-like and designer-sourced.** The construction is the designer's sketch, which I corrected (§2.4) and built. A validator who had not read C-6.6 would give stronger evidence.
2. **The whole `get` is composed, not evaluated** [IA], as in C6-A1. The encode step is encoded and evaluated. The operand and base selection is a stub: heads `EOp`/`EPut` stand for C6-A1's `Run ∧ probed ∧ inRun` selection. C6-A1's fold components were costed on the C-6 model; that they carry over to E₅ is C6-1 conservativity [as reported], not re-run here.
3. **Write programs are not encoded** (program level, as in RK and C6-A1).
4. **χ = nc untested** (U-31; L-96). Only μ = wc.
5. **Iterators and pinned versions (new, [IA/Unres]; W5, W6, W10 not graded).**
   - C6-A1 notes that iterators (W5) must also fold operands, so they need the encode too.
   - An iterator reads a **pinned** version. If compaction removes links as soon as it drops entries, and a pinned superseded file still holds many operands of `k`, the iterator's carry can exceed the current `L`. The walk then runs off the chain and gives a **wrong value**.
   - The correct placement is to remove the links only when the pinned files are freed. In this template that happens at `release_iterator`, which costs O(freed entries) against W6's O(R), unless it is deferred to a background purge step that SPEC §4.7 does not list.
   - A high-water-mark chain (never shrink) avoids both problems, but its space is O(peak entries), which can exceed W10's O(n).
   - Either way this is a cost the carry walk adds and `div`/`mod` would not. It lies outside C6-A1′'s rows (W1, W2, W4), and W5/W6 were not graded by C6-A1 either, so it does not change the verdict. It should be checked before any claim about W5 or W6.
6. **`drop_cf`**: the dropped family's entries leave the chain when its files are deleted, at O(their count). SPEC has no T-W row for `drop_cf`, so this is recorded, not graded.
7. **U-29.** With a fixed 56-bit sequence width, `q < 2⁵⁶` and C6-A1 §4's depth-7 chain needs no walk. This result does not depend on U-29: the walk handles `last_seq ∈ ℕ` as SPEC §2 states it.
8. **Absolute cost.** The byte encode is a large constant, about 10³ times C-6's `div`/`mod` encode. Under FS-12.9 both are O(1), and C6-A1′ asks for grades.

---

## 5. Lean files

All files are under `formal/lean/Quintessence/Experiments/C6A1p/` and import **only** `Quintessence.C5.*` (`Cost5`, `EvalIx`, `Safe5`).

**How they were checked:**
- one file per run, under the `formal/lean/.leanlock` lock, released after each run;
- with a scratchpad copy of `scripts/leancheck.ps1`: the same watchdog, `-CapMB 3000`, all output printed, and a 600 s kill;
- errors = 0 in every run;
- no `sorry`, `admit`, added axiom or `native_decide`.

| File | What | Status | Peak / time |
|---|---|---|---|
| `Carry.lean` | `carryQ` (`N`, `Q`); `carryQ_safe5`, `carryQ_letOK` | **[MC]** (`decide`) for the two syntactic facts; [Eval] answers on 9 instances (all equal `(N, ⌊N/2⁶⁴⌋)`); costs as §3.2 | 293 MB / 4 s |
| `CarryK.lean` | kernel checks: answer at q = 1; cost 106 at q = 1 with L = 2 and L = 6; cost 63 at q = 0 | **[MC-bounded]** (`decide +kernel`): `ans_q1`, `cost_q1_L2` (= 106), `cost_q1_L6` (= 106), `cost_q0` (= 63); axioms `propext, Classical.choice, Quot.sound` | 634 MB / 8 s |
| `Encode.lean` | `encQ` (carry + 8 byte lets + CAT); `encQ_safe5`, `encQ_letOK` | **[MC]** (`decide`) for the two syntactic facts; [Eval] answers on E0, E1, E3, E6 (all equal `PutFixed64(N mod 2⁶⁴)`); costs as §3.2 | 362 MB / 388 s |
| `EncodeB.lean` | the same definitions; controls F6, G0 | [Eval] | 358 MB / 237 s |

**Killed or stopped:** none. No run reached the 600 s limit or the 3000 MB cap.

**Axioms:**
- `Carry.carryQ_safe5`: `propext`.
- `Carry.carryQ_letOK`: `propext, Classical.choice, Quot.sound`.
- `Encode.encQ_safe5` and `encQ_letOK` are the same `decide` form on the larger query, checked with errors = 0. Their axioms were not printed, because re-running `Encode.lean` costs 388 s.

**Lock incident (reported, not hidden).** One run of `CarryK.lean`, which only added `#print axioms` (9 s, 635 MB), went out in parallel with a failed `mkdir` of the lock, while another agent held it. So it ran **without the lock**. My cleanup found no lock directory, so the other agent's lock was not deleted. `CarryK.lean` was then re-run properly under the lock (errors 0, 634 MB, 8 s, same output), and that run is the one cited. Every other run held the lock.
