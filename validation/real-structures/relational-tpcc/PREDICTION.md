# Real-structure test R-1 (TPC-C relational schema): pre-registered predictions

- **Date:** 2026-12-18.
- **Written before any construction.** Phase 1 only. No template, Lean model or L₅ program exists for this test yet; no Lean was run. The predictions below must not be edited after phase 2 starts; any revision goes in a new dated section at the end.
- **Subject:** frozen C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`), read with frozen C-4.12 FS¹¹ (`foundations/frozen/C-4.12-v1/C-4.12.md`), which C-5.6 amends. Not modified.
- **Challenge:** `SPEC.md` in this directory (obligations 1–11, §9).
- **Grading:** `validation/PROTOCOL.md` Stage D categories, the acceptance criteria 1–9 of `validation/disclosed/withheld/challenges-v3.md`, and rules **G-1..G-8** (PROTOCOL, "Grading rules added after round 3").
- **Inputs read:** F-028 (all; esp. §6.4 H-F1″, §7, §8 item 4), PROTOCOL (all), C-5.6 §0 and Δ6–Δ10, §4–§8, C-4.12 FS-1 to FS-8, FS-12 to FS-16 and selected §5 limitations, `validation/results/round3/V3-C7.md`, the v3 challenge format and criteria, and the TPC-C text cited in `SPEC.md` §0.
- **Isolation:** the sealed repository was not read, listed or hashed.

**Labels:** [Hyp] prediction (a hypothesis about phase 2's outcome) · [IA] informal argument · [Text] an argument from the frozen text, clause cited · [Emp] observation about the repository's existing results · [Known, UNVERIFIED (confidence)] · [Eng] decision · [Unres] open.

## 0. Why this test is regression-like, not validation

1. [Emp] The structure is public, and the designer of these predictions knows TPC-C and SQL well.
2. [Emp] A relational table was **design input**: "finite relation / table with schema" is in the visible set of PROTOCOL Stage A, and C-4.12 §3.2's `S_TB` (a table with key uniqueness) is one of the foundation's own theorem subjects.
3. [IA] So a good outcome here is evidence that C-5.6 does what it was built for, applied at a realistic scale of schema. It is **not** out-of-sample evidence (PROTOCOL Stage E, last sentence; F-028 §8 item 4: "Real structures are public, so these tests are regression-like").
4. [IA] What the test *can* show is (a) whether H-F1″ (F-028 §6.4) predicts the outcome of a schema the round-3 cases did not resemble, and (b) which C-6 items (F-028 §8 item 2) a real database workload forces.

## 1. Expected construction shape [Hyp]

Phase 2 is expected to build roughly the following. The grades below are conditional on it, and G-2 grades whatever is actually presented.

- **Template `K_tpcc`:** `τ = frozen`, `ν = strict`, `χ = coop`, most likely `κ = opaque` (§5). One program per operation of SPEC §5.1–§5.3 and §5.6. Every operation is **one invocation** (one commit), so SPEC's transaction atomicity is FS-2.8's commit atomicity.
- **Heads:** one head family per table. Wide rows (CUSTOMER has 12 columns) are split into narrow heads keyed by the primary key, because each fact costs `2^arity` index updates (C-4.12 L-26). HISTORY is stored with a **multiplicity column** (value-level), not with per-row Idents.
- **Template-only heads** (in `V_K \ V_S`): per district, the least undelivered order and the NEW_ORDER count; per customer, the last order; constant tables of decimal digits and powers of ten (for `dec`, SPEC §5.2).
- **Constraints as guards.** Primary keys, U1, foreign keys, RESTRICT, CHECKs and domains are FS-7 step-5 program guards in `¬∃` form, probing the per-head hash indexes of FS-12.7. CASCADE and SET NULL are delete and insert queries. The consistency conditions are not re-evaluated by the five transactions (they preserve them by construction, obligation 3) and are checked **incrementally** by `dml`'s guards.
- **Witnesses** (FS-7 `WIT_j`) for the values Β₅ cannot compute: rounding, decimal rendering, truncation, substring containment, the stock quantity of a repeated item, and the median customer.

## 2. Predictions per obligation

"Met" means the acceptance criterion the obligation feeds is satisfied. "S-level [MC]" means machine-checkable on a standalone Lean model of SPEC's S, as V3-C7 did; it does **not** mean the template was checked (A0–A6 stay informal everywhere so far, F-028 §1.2).

| # | Obligation (SPEC §9) | Predicted result [Hyp] | C-5.6 items expected to bite | Why |
|---|---|---|---|---|
| 1 | Schema constraints (PK, U1, FK, domains, K1–K11, N1) | **Met.** Preservation by every operation: S-level [MC] in general. Template: informal. Cost O(1) per written row | L-26 (narrow heads; a constant factor only). G-5 for `D_MAX` (N1 counts `D_MAX` dist rows; one template per `D_MAX`, uniform; `D_MAX ≤ 20`) | Each constraint is a point probe or a Β₅ comparison on the written row: `<`, `len`, `=` (C-5.6 Δ8). No order, no aggregate over unbounded data |
| 2 | Referential actions (CASCADE, SET NULL, RESTRICT, NO ACTION; RESTRICT through CASCADE) | **Met.** S-level [MC] on the closure definition. Template: informal; O(1) per closure row | None of the L-items. The null-as-flag presentation of SPEC A3 (a presentation choice, not G-4) | The cascade graph has fixed depth ≤ 2 (ITEM → STOCK → STOCK_DIST; ORDER → NEW_ORDER, ORDER_LINE), so the closure is a fixed join, with no TC or IFP. RESTRICT is a probe of the child's FK columns, which FS-12.7 indexes ("a hash index on every subset of its columns") |
| 3 | Consistency conditions: preserved by the three transactions; enforced on `dml` | **Met semantically.** Preservation: S-level [MC] in general for New-Order, Payment, Delivery is likely [Hyp, medium]. Enforcement on `dml`: informal. **Cost: met except two `dml` paths** (below) | LET-Σ (C-5.6 Δ9) for the sums of CC1, CC4, CC8–CC10, CC12. The Δ10 LET-Σ charge (below, P3). **Gap G1 / R-COST** for CC2 when a batch deletes a district's maximal order or lowers `next_o` | An incremental check (pre-state satisfied the condition; check only the groups the batch touches, from the batch's `ARG_i` relations) costs O(batch). A full re-evaluation would cost Θ(history of a warehouse) per commit. **CC2 after deleting the maximal order** needs that district's next-largest order: with hash indexes only, Θ(m) for m orders in the district, against O(log N) in `R_tpcc` (SPEC B10) |
| 4 | Transaction semantics (New-Order, Payment, Delivery; 1% rollback) | **Met, informal, with witnesses.** S-level [MC] on the example and in general for the state effects | **L-12** four times: rounding needs division; `dec` needs `Int → Str`; `trunc500` and `contains` need substring. **Δ10's LET-Σ row** for written aggregate values (P3). L-105 does not bite (all three are operations) | Each L-12 gap has a witness-checked workaround inside an **operation** (P2). Every witness has constant size, because the strings involved are bounded by SPEC §4.1's domains (≤ 50 or ≤ 500 bytes). The rollback is FS-7's first failing step: state unchanged, `next_o` included [Text, FS-7] |
| 5 | Stock lemma (range 10..100; order-independence modulo 91) | **Met, S-level [MC]** by exhaustive `decide` over the finite range (s ∈ 10..100, q ∈ 1..10, and pairs of lines) | L-12 (no `mod`): the template takes the final quantity `v` and `k` as a witness and checks `v = s − Σqty + 91·k ∧ 10 ≤ v ≤ 100` with `·` | [IA] f_q maps 10..100 into 10..100 and preserves the residue of `s − q` modulo 91, and 10..100 holds exactly one value of each residue. The proof is finite |
| 6 | Observers (Order-Status, Stock-Level, `get`, `scan`, `range`, `customers_by_last`) | **Semantics met** (every observer is L₅-definable and polynomially bounded). **Cost met** for `get`, `scan`, `stock_level`, `customers_by_last`. **Cost not met** for `order_status` by last name, `order_status`'s last order after a `dml` delete, and `range` | **Gap G1, R-COST**: no ordered or range index row; **L-105 / U-1**: observers have no witness, so the median and top-k cannot be certified; R-ORD-adjacent (rank and order of `Int`/`Str` keys) | See P1. `stock_level` is saved by the constant 20: twenty index probes at the computed keys `next − 1, …, next − 20` (an (A1) probe with a ground computed term is allowed; C-5.6 §4, PB2-1 "Caution") |
| 7 | Identity (value keys; HISTORY multiset; nothing physical observable) | **Met.** S-level [MC] that every observer is a function of the abstract state | None. No entities at all: `ents(s) = ∅`, so L-11, L-110 and U-4 do not arise | Keys are values, as C-4.12 FS-1.3's `=` and `<` treat them. The multiset is a value-level multiplicity column. A per-row-Ident presentation would also be correct but costs more (P3) |
| 8 | Atomicity and durability under `crash()` | **Met, informal**, through FS-16 directly. Conditional on FA-1 to FA-7 | FS-16 D1–D3; **FA-1** (gap G5: false under buffered fsync, V3-C11). Media failure is declared out of scope by SPEC §7 itself | Unlike V3-C7, the spec has no volatile state, so SPEC's crash **is** FS-16's crash: one transaction is one commit, recovery resumes at a committed state, and every acknowledged commit survives (D1, D2, D3). Evidence is [MC] on the persistence model (MC-T26, Model-C4.5), not on this template |
| 9 | Costs expressed | **Criterion 5 met** (G-1): every bound B1–B11 is a count of index accesses and row operations, so it can be stated as an FS-12.9 grade against `R_tpcc` (F-028 D-1's "grade O(1) against an R whose own cost is B"). **Proved: none.** χ = coop only | L-96 (χ = nc unvalidated), L-8 (Hyp-E untested). G-6 and G-7 not triggered: SPEC states no device-I/O bound | Bounds that phase 2 is expected to **miss**: B5 (by last name), B9 (`range`), and B10 on the CC2 path. These are graded "unacceptable cost", not "bound not expressible" |
| 10 | Example run reproduces | **Met at S level, [MC]** by `decide` on a standalone model (13 steps, tiny instance). **No L₅ run on the C5 machine** | Gap G9 (kernel evaluation of L₅ reached 7–12 GB in round 3) | So A0–A6 stay informal, which caps the outcome at "informal" |
| 11 | CC11 counterexample | **Met, S-level [MC]**: step 6 of the example breaks CC11 | None | One Delivery changes `count(O) − count(NO)` by +1. This is a **defect of the TPC-C text** as an invariant (V3-C4 precedent: a false claimed invariant is a recorded defect, not "ill-posed"). SPEC already excludes CC11 from `Inv_S`, so SPEC is not ill-posed on its account |

## 3. Where C-5.6's limits are expected to bite, and why

### P1. Ordered access: `MAX`, `MIN`, `ORDER BY`, `LIMIT`, range scans (gap G1; R-COST; R-ORD-adjacent; L-105) [Hyp]

FS-12.7 gives every head a **hash** index on every column subset, and nothing else [Text, C-4.12 FS-12.7 "Indexes"]. `<` exists in Β₅, so order is **definable**, but its cost is the cost of scanning a group. The paths SPEC needs, one by one:

| Path | Expected template | E₅ cost | `R_tpcc` | Verdict |
|---|---|---|---|---|
| Delivery's least NEW_ORDER per district | template head with the least `o` and the count, maintained by New-Order (+1 at the top), Delivery (−1 at the bottom) and `dml`. CC3 (contiguity) is enforced, so a legal batch can only remove the least or the largest member, and the head moves by one step | O(1) per district | O(log N) | **met** [Hyp]. CC3, a TPC-C invariant, is what makes the maintenance O(1) |
| Order-Status: the customer's last order | template head `LastO(w, d, c, o)`, set by New-Order (a new order always has the largest `o` of its district) | O(1) | O(log N) | **met** for the five transactions |
| … after a `dml` that deletes the customer's last order | the next-largest order of that customer must be found | Θ(k), k = the customer's orders, with a witness and a guard `¬∃o′ …`; Θ(k²) without one | O(log N) | **missed** unless a witness-certified doubly linked chain of the customer's orders is built [IA: insert and delete are then O(1) with neighbour witnesses] |
| CC2 after a `dml` that deletes the district's maximal order, or lowers `next_o` | the same, per district | Θ(m) or Θ(gap) | O(log N) | **missed**, same fix argued |
| Payment by last name (an operation) | witness = the chosen `c`; guard: the counts of smaller `(first, c)` and of the group satisfy the `⌈n/2⌉` rule, by LET-Σ | O(g) | O(log N + g) | **met** |
| Order-Status by last name (an **observer**) | no witness (L-105): for each candidate, a LET-Σ rank count | Θ(g²) | O(log N + g) | **missed**: g is unbounded once `dml` can insert customers with equal last names |
| `customers_by_last` | the group as a set, sorted by the decoder (as V3-C7's `range`) | O(g) | O(log N + g) | **met** |
| `range(T, prefix, lo, hi, dir, limit)` | scan the prefix group, filter `lo ≤ x < hi`, then rank or sort | Θ(group) at least; Θ(r²) if LIMIT is computed by rank counts | O(log N + k) | **missed** whenever the group is much larger than the output. Whether a decoder may truncate to `limit` is [Unres] (C-5.6 Δ5's shape library was not read for this) |
| Stock-Level's last 20 orders | twenty probes at `next − j`, `j = 1..20` | O(20 · 15) | O(log N) | **met** (constant window) |

[IA] So the ordered-access failures are confined to (i) one observer variant, (ii) the generic `range` observer and (iii) `dml` paths that remove maxima. The five TPC-C transactions themselves are expected to meet their bounds, because TPC-C's own invariants (CC2, CC3) and its monotone order numbers make the needed extremes maintainable in O(1). That is a **prediction about TPC-C specifically**, not about relational workloads in general.

**Fix argued (G-2: does not change the grade):** an ordered-index row in FS-12.7 and Hyp-E (F-028 §7, G1(a)), or witness-certified chains plus a witnessed-operation presentation of the ordered observers (the V3-C2 precedent).

### P2. Value algebra: money, division, strings (L-12; gap G3) [Hyp]

- **Money arithmetic is exact and fits Β₅.** Scaled integers with `+`, `−`, `·` (Δ8) give every stored amount exactly. New-Order's total is kept in 10⁻¹⁰ units (SPEC §5.1), which is a product of three integers: no division [IA].
- **Rounding to cents needs division.** Β₅ has none (L-12). Workaround: the honest witness supplies `q`, and a guard checks `q·10⁸ ≤ total + 5·10⁷ < (q + 1)·10⁸`. The output query may read `WIT_j` [Text, C-4.12 FS-4.1 contexts table: program output allows `WIT_j`]. This is the integer-division-by-guard route F-028 §5.4 confirmed. **Met** [Hyp].
- **`dec(n)` (Payment's `C_DATA`) needs `Int → Str`** (L-12). Workaround: a witness gives each number's digits; constant template tables give each digit's character and the powers of ten (up to 10¹², a fixed constant); a guard checks the value by LET-Σ (`Σ digit·10^pos = n`, using `·`) and the string by LET-CAT (key = position). Constant size per number. **Met**, at a constant factor [Hyp]. This is V3-C2's "ranks and tables" pattern.
- **`trunc500` and `contains("ORIGINAL")` need substring** (L-12: no substring, no byte indexing). Workarounds, operation-side only:
  - truncation: witness `(head, tail)` with `head ++ tail = enc ++ data` and `len(head) = min(500, len(enc ++ data))`;
  - containment: witness `(pre, post)` with `pre ++ "ORIGINAL" ++ post = s`;
  - **non-containment** (brand `"G"`) needs a certificate of absence: for every offset `p ∈ 0..len(s) − 8`, a split `pre_p ++ mid_p ++ post_p = s` with `len(pre_p) = p`, `len(mid_p) = 8`, `mid_p ≠ "ORIGINAL"`, and a count showing every offset is covered. Its size is O(len(s)²), at most about 2,500 bytes, because I_DATA and S_DATA are at most 50 bytes (SPEC §4.1). **Constant**, so A6-w holds [IA].

  So the brand flag is **met only because TPC-C bounds the string length** [Hyp]. With unbounded strings the certificate would be quadratic in the input, and the grade would fail. Precomputing the flag at insert time moves the same certificate to `dml` and changes nothing.
- **Duplicate items on one order** need `mod 91` (obligation 5): witnessed, as in the table above.
- **Ordering by `C_FIRST`** uses Β₅'s bytewise `<` on `Str`. That is why SPEC fixed bytewise comparison and no collation (SPEC A4).

[IA] Net: L-12 bites four times and never blocks, because every use sits in an **operation** (witnesses allowed) and every operand is bounded by a TPC-C domain. If any of these values had to be computed in an **observer**, L-105 would block the witness route and the observer would need a different presentation. None does in SPEC.

### P3. Aggregates (Δ9 LET-Σ, Δ10 cost) [Hyp, IA]

- Sums and counts (CC1, CC4, CC6, CC8–CC10, CC12; Delivery's `Σ OL.amount`; Stock-Level's distinct count) are LET-Σ or `#` aggregates. Definability: met.
- **A cost trap expected to shape the template.** Δ10's (LET-Σ) row charges `Σ_{a ∈ Enum(U)}` over the unbound free variables `U` of the aggregate other than its own `x̄` [Text, C-5.6 Δ10]. In a query's **let prefix** the query's output variables are still unbound, so a per-group aggregate written as an output (for example, "for each delivered order's customer, the new balance `balance + Σ amount`") enumerates the full sorted domains `D_Int × …`. Output terms may use only prefix lets [Text, C-5.6 Δ9, Lean issue 5]. So a **written value that is an aggregate per group** must come either from a prefix let with no free output variable (possible for Delivery by unrolling the `D_MAX` districts as constants, G-5) or from a witness checked by a guard, where the enclosing (A1) atom binds the group first and `U = ∅`. Predicted: phase 2 uses witnesses for Delivery's per-customer sums and for New-Order's repeated-item stock totals.
- HISTORY's multiplicities are stored, not aggregated, for the same reason.

### P4. Constraints as guards: the core of the research question [Hyp]

- **Predicted to be the strongest part of the test.** Every SQL constraint in SPEC §4.1–§4.3 is either a point probe or a comparison on a written row, and every referential action is a fixed-depth join. All are O(1) per affected row against `R_tpcc`.
- **The three-way placement of checks** is a template choice, and each is allowed: program guards (FS-7 step 5), own MO5 state constraints (FS-6), or own transition constraints over `h^ins`/`h^del` (FS-7 step 9). Under `τ = frozen` only the template's sealed programs write its heads, so program guards suffice for correctness [Text, FS-14 `Runs_τ`; C-4.12 FS-6 sealing].
- **Risk if MO5 constraints are used for the consistency conditions:** FS-7 step 9 evaluates **every** guard whose scope meets the delta, in full, with no early exit [Text, C-4.12 FS-7 step 9]. A CC8 written as a whole-warehouse Σ would cost Θ(history) on every Payment. Incremental transition constraints avoid this. Predicted: phase 2 uses incremental program guards [Hyp].
- **Error priority** (SPEC §5 conventions) is a fixed guard order. FS-7 reports the first failing guard, so each SPEC label maps to the guard labels of one phase, and A3(b) holds if the guards are ordered as SPEC orders the failures [IA].

### P5. Identity and relationships [Hyp]

- Identity is by key value, and C-5.6 has value equality and order on `Int` and `Str` (FS-1.3). No Ident is needed, so Th-G, L-11 (allocation order leaks) and U-4 do not arise.
- Relationships are foreign keys between value columns. Joins are (A1) probes. Nothing relies on an entity graph.
- [IA] This is the opposite of round 3's hard identity cases (C3's stable node names, C10's enqueue events). Identity is predicted to be the **easiest** dimension here, which is itself informative: relational identity is what the foundation's visible set was built around (§0).

### P6. Failure and crash semantics [Hyp]

- Every SPEC failure is an FS-13 failure: a finite label set, no state change, fixed priority. No outcome carries data beyond a table, column or constraint name from a finite set, so **G-8 is not needed**.
- Delivery's "skipped" is a success outcome; G-8 is not needed there either.
- Crash: FS-16 native (obligation 8). The durability claim is only as good as FA-1 (gap G5): on a stock buffered-I/O kernel it needs V3-C11's fsync protocol (F-028 §8 item 4).

### P7. What is **not** expected to bite

- **L-70 / L-104** (flat arguments): every argument is a flat collection of atoms, including New-Order's lines (`Seq(Int, Int, Int)`) and `dml`'s per-table sets. `dml` has 29 collection arguments, which is a presentation burden only.
- **L-1, L-18** (serial, no concurrent histories): concurrency is out of scope by SPEC A9.
- **L-13** (no clock): time is the argument `now` (SPEC A2).
- **L-112, L-113** (argument domains): SPEC uses no proper domain (`BadBatch` is a failure label), and `BadBatch`'s shape checks are linear in `¬∃` form.
- **G-3, G-4, G-6, G-7, G-8:** no hashing, no recursive arguments, no device-I/O bound, every bound expressible, no data-carrying failure.

## 4. Expected overall grade

**Predicted: Accommodated at unacceptable cost** [Hyp; confidence: medium].

- **Semantically** (criteria 1–4 and 6–9): every obligation is predicted met, at "informal", with S-level [MC] for obligations 1, 2, 5, 7, 10 and 11, and largely for 3 and 4.
- **On cost** (criterion 5 together with G-2): bounds B5 (Order-Status by last name), B9 (`range` with `LIMIT`) and B10 (the `dml` paths that remove a maximal order) are predicted **missed as presented**, by factors Θ(g), Θ(group / (log N + k)) and Θ(m / log N). This is because C-5.6 has no ordered-index row and observers have no witness. The fixes are argued but are not expected to be built.
- **Not "inherent"** [Hyp]. All four semantic conditions of H-F1″ (F-028 §6.4) hold for SPEC: a state-based atomic machine (serial); flat atomic arguments; observers that are L₅-definable and polynomially bounded; and failures that fit FS-13 with FS-16's durable-only crash. H-F1″ therefore predicts semantic accommodation, with cost acceptable "only where hash-indexed access suffices, or where the result built the witness-maintained structure it needs". This prediction applies H-F1″ unchanged.
- **Not "Accommodated (machine-checked)"** [Hyp, high]: A0–A6 of the template will be informal, and no L₅ run on the C5 machine is expected (gap G9).

**Sensitivity** [Hyp]:
- **→ Accommodated (informal)** if phase 2 builds witness-certified ordered chains (per customer, and per district for orders) and presents `order_status` by last name and `range` as witnessed state-preserving operations (accepted for V3-C2 under F-028). G-2 then grades the built structure. I expect this to be **too much construction to be built in full** (six tables are `range`-able), so I do not predict it.
- **→ Accommodated (informal) for the TPC-C core only.** If the grade were restricted to the five TPC-C transactions plus `get` and `scan` (dropping SPEC's generic `range` and the `dml` maximum-removal paths), I predict **informal**. This is the most informative single number this test can give for the research question, and phase 2 should report it separately.
- **→ Not accommodated (inherent)** would falsify H-F1″ on a case it claims to cover. I give this a low probability. The most likely way it could happen is an unforeseen definability gap in one of the witness workarounds of P2 (for example, if the non-containment certificate cannot be checked by a guard within FS-7's witness cap).
- **→ Construction failure** is possible if a witness check of P2 or P3 turns out to be wrong; it would be graded as such, not as a foundation limit.

**Predicted FS-14 parameters** [Hyp]: `τ = frozen`, `κ = opaque`, `ν = strict`, `χ = coop`, `μ = wc`.
- `κ = transparent` is possible in principle. T1 would need CUSTOMER as one 12-ary head (2¹² index updates per fact, a constant), with the template-only heads outside `V_S`. T2 would need each consistency condition as an incremental transition constraint. I expect phase 2 to choose `opaque`, for simplicity.

## 5. Summary table

| Obligation | Predicted result | Limits expected to bite |
|---|---|---|
| 1 Schema constraints | Met (S-level MC; template informal) | L-26 (constant), G-5 (`D_MAX`) |
| 2 Referential actions | Met | none |
| 3 Consistency conditions | Met semantically; cost missed on `dml` max-removal paths | LET-Σ (Δ9/Δ10), gap G1 / R-COST |
| 4 Transactions | Met with witnesses | L-12 ×4 (division, `Int→Str`, substring ×2); Δ10 LET-Σ charge |
| 5 Stock lemma | Met (S-level MC, finite) | L-12 (`mod`, witnessed) |
| 6 Observers | Semantics met; cost missed for Order-Status by name and `range` | gap G1, R-COST, L-105 / U-1 |
| 7 Identity | Met | none |
| 8 Crash | Met, informal, conditional on FA-1 | FS-16 FA-1 (gap G5) |
| 9 Costs expressed | Criterion 5 met (G-1); nothing proved | L-96, L-8 |
| 10 Example run | Met at S level (MC); no L₅ run | gap G9 |
| 11 CC11 counterexample | Met (S-level MC); a defect of TPC-C's text | none |
| **Overall** | **Accommodated at unacceptable cost** (TPC-C core alone: informal) | ordered access and observer witnesses |

## 6. What these predictions do not claim

- They are not results. Nothing was built or checked.
- They do not claim that phase 2 will build the construction shape of §1. G-2 grades whatever is presented, and a different shape may move individual rows.
- They make no claim about concurrency, isolation levels other than serial execution, device I/O, media failure, or TPC-C's performance metric.
- The SQL-standard semantics of SPEC §4.5 are this spec's definitions. Their agreement with ISO/IEC 9075-2 is [Known, UNVERIFIED (medium)].
