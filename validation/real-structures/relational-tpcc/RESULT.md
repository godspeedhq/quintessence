# Real-structure test R-1 (TPC-C relational schema): phase 2 result on frozen C-5.6 v1

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`, SHA-256 `f6421904…a883d`, read with frozen C-4.12 FS¹¹ (`foundations/frozen/C-4.12-v1/C-4.12.md`), which it amends. Not modified |
| Challenge text | `SPEC.md` (this directory), SHA-256 `e6057a03…afa56d`; pre-registered predictions `PREDICTION.md`, SHA-256 `281a78e8…733845`. Both committed at `d7a4122` before any construction, and not edited since |
| Source standard | TPC Benchmark C, Revision 5.11 (PDF SHA-256 `a96e1761…d1191a`). Read from a scratch copy; **not** committed and not copied into the repository |
| Template | `K_tpcc` (§3): `τ = frozen`, `κ = opaque`, `ν = strict`, `χ = coop`, `μ = wc`. Presented at L₅ program level, **not** run on the C5 machine |
| Lean | `Quintessence.Validation.Real.TPCC.Stock` and `Quintessence.Validation.Real.TPCC.Model`. Both are standalone S-level models (they import nothing from the C-5 machine) and both are **machine-checked**. Figures in §6 |
| **Outcome** | **Accommodated at unacceptable cost.** Every obligation is met semantically. Six are machine-checked at S level: the stock lemma, the example run, the CC11 counterexample, and Payment's preservation of CC8, CC9, CC10 and CC12 in every state. The template's A0–A6 are informal, so the outcome is capped at "informal". Cost: every bound of the five TPC-C transactions and of TPC-C's two read-only transactions is met. Three bounds of SPEC's **added** generic interface are missed as built: `range` with `LIMIT` (B9), and two kinds of `dml` path (B10): one removes a district's or a customer's **maximal** order; the other changes a last-name group, through the median head of §3.3. All three misses come from the same source: FS-12.7 has hash indexes only, and observers have no witness. **TPC-C core alone** (the five transactions, `get`, `scan`, `customers_by_last`, from any `Inv_S` initial state with no `dml`): **Accommodated (informal)** |

**Isolation and regression caveat.** TPC-C and SQL are public, and the builder knows both well. A relational table with keys was design input to the foundation (PREDICTION §0). This is therefore a **regression-like** test, not an out-of-sample one. The sealed repository was not read, listed or hashed. No frozen file and no existing file was changed. All Lean is in new files.

**Labels:** [MC] machine-checked in the Lean files named · [IA] informal argument · [Text] argument from the frozen text, clause cited · [Def] definition · [Eng] engineering decision · [CEx] concrete counterexample · [Unres] open.

## 1. Subject `S_TPCC` (FS-13) and interpretation choices

The subject is SPEC §3–§7 exactly, with abstractions A1–A11 as stated there. FS-13 fit [IA]:
- **States** are ten finite relations (HISTORY a multiset).
- **Operations** `new_order`, `payment`, `delivery` and `dml` have finite failure label sets (SPEC §5). Each failure leaves the state unchanged and follows a fixed priority.
- **Observers** `order_status`, `stock_level`, `get`, `scan`, `range` and `customers_by_last` are total functions.
- Every argument is a flat atom or a flat collection of atoms: `lines : Seq(Int, Int, Int)` and `dml`'s per-table `Set`s and `Map`. C-5.6 Δ1–Δ5 admits these as `Rel` arguments.

**Interpretation choices made while building** [Eng]. Each matches SPEC's text. Where SPEC was silent, the choice is listed.

| # | Point | Choice |
|---|---|---|
| I-1 | Order of `DomainViolation` and `CheckViolation` inside a **transaction's** last failure group (SPEC §5.1 item 4: "in the convention order") | All domain violations first (table order, then column order), then all checks (table order, then K id). This is §5.6 phase 2's order. SPEC's convention sentence could also be read as interleaving them per table. The example run cannot tell the two apart (§8, E-2) |
| I-2 | `NULL` presentation (A3) | In Lean, a nullable column is an `Option`. So `dml`'s BadBatch cases "`cref` partly null" and "null flag with a non-zero payload" cannot be written there, and the Lean `badBatch` omits them. The template keeps them as `¬∃` guards on the flag+payload presentation |
| I-3 | HISTORY multiset | Lean: a list whose order is ignored. `scan(HISTORY)` returns `(row, multiplicity)`, and the final state is compared up to permutation (`List.isPerm`). Template: a multiplicity column (§3.1) |
| I-4 | Stock quantity of a repeated item | Per-line values as SPEC states them (`sq_k` after line `k`). The template certifies them as a chain, not by a `mod 91` witness (§3.3) |

## 2. Obligations

Status: **MC** = machine-checked in the Lean named · **informal** · **open**. "S-level" = about SPEC's state machine, not about the template. The template's A0–A6 are informal in every row, because there is no L₅ run (§6, G9).

| # | Obligation (SPEC §9) | Result | Status | Evidence |
|---|---|---|---|---|
| 1 | Schema constraints hold in every reachable state; each operation fails with its label exactly when success would break one | **Met** | S-level MC on the example: `invAll` holds on `I₀` and after every successful step (`I0_inv`, `step1`, `step3`, `step4`, `step6`, `step10`, `step13_final`). For `dml`, MC in general: every success passes U1, FK1–FK11, N1, CC1–CC10, CC12 (`dml_final`). Preservation by the three transactions in **every** state: **informal**. Template: informal (§3.2) | `Model.lean` |
| 2 | Referential actions (CASCADE, SET NULL with merge, RESTRICT through CASCADE, deferred NO ACTION) | **Met** | S-level MC on the example: RESTRICT reached through ITEM → STOCK CASCADE fails the whole batch with `RestrictViolation(FK8)` (`step9`); SET NULL (`step10`, final HISTORY in `step13_final`). General closure properties: informal. Template: informal; O(1) per closure row (§3.4) | `Model.lean` |
| 3 | CC1–CC10, CC12 preserved by the three transactions, enforced on `dml` | **Met semantically.** Cost missed on the `dml` max-removal paths (B10) | **Payment: MC in every state** for CC8, CC9, CC10, CC12 (`payment_cc`; CC1 to CC7 are untouched by Payment's writes [IA]). New-Order and Delivery: MC on the example only (`invAll` after steps 1 and 6), informal in general. `dml` enforcement: MC in general (`dml_final`) | `Model.lean` |
| 4 | Transaction semantics, including exact and rounded totals, brand, `C_DATA` rewrite and truncation, median customer, oldest undelivered order, 1% rollback | **Met with witnesses** | S-level MC on the example: total `344770000000`, rounded `3448`, brands `B`/`G`, `C_DATA = "2 1 1 1 1 300 hist"`, median = ANN, Delivery of order 2, rollback with `next_o` unchanged (`step1`–`step6`). Template: informal (§3.3). L-12 bites four times (§5) | `Model.lean` |
| 5 | Stock lemma (range 10..100; order independence) | **Met** | **MC in general**, not just finitely: `step_range`, `run_spec` (any sequence of lines keeps `10..100` and the residue of `s − Σq` mod 91), `run_perm` (any permutation of the lines gives the same final quantity) | `Stock.lean` |
| 6 | Observers exactly (ordering, LIMIT, ties, ⌈n/2⌉, distinct count, multiplicities) | **Semantics met.** Cost missed for `range` (B9) | S-level MC on the example: `order_status` by id and by last name, `range` with `desc` and `limit 2`, `customers_by_last` (`step7a`–`step7d`; tuple results compared through an injective-on-these-values key `osKey`); `stock_level = 1` (`step8`). Template: informal (§3.5) | `Model.lean` |
| 7 | Identity: no observer outputs a row id, address or insertion order | **Met** | Informal [IA]. Every observer is a function of key values and row values. HISTORY is read only through multiplicities. `ents = ∅`. Not machine-checked: the Lean HISTORY is a list, and no theorem states permutation invariance of every observer | — |
| 8 | Atomicity and durability under `crash()` | **Met, conditional on FA-1** | Informal. One operation is one FS-7 invocation, which is one commit. So SPEC §7's crash is FS-16's crash: D1–D3 give a committed prefix containing every acknowledged commit [Text, C-4.12 FS-16]. Evidence for FS-16 itself: MC-T26 on the persistence model, not on this template. FA-1 is false under buffered fsync (gap G5, V3-C11) | — |
| 9 | Costs B1–B11 expressed (G-1), and proved or marked | **Criterion 5 met** (every bound expressible as an FS-12.9 grade against `R_tpcc`). **Proved: none**; all marked (§4) | Informal | — |
| 10 | Example run reproduces exactly, including every failure label | **Met** | **S-level MC**: all 13 steps, every return value, every failure label (`ItemNotFound`, `CheckViolation(HISTORY,K9)`, `RestrictViolation(FK8)`, `UniqueViolation(U1)`, `ConsistencyViolation(CC3)`), "state unchanged" after every failure, and the final state (`step1`–`step13_final`). **No L₅ run** on the C5 machine (G9) | `Model.lean` |
| 11 | CC11 counterexample | **Met** | **S-level MC** (`cc11_counterexample`; §7) | `Model.lean` |

Only obligations 5, 10 and 11 are fully machine-checked as stated; obligation 3 is machine-checked for Payment. Every obligation's **template** side is informal. "Accommodated (machine-checked)" is therefore excluded.

## 3. The construction `K_tpcc` [IA throughout; presented, not run]

### 3.1 Heads

- **Narrow `V_S` heads** (C-4.12 L-26: a fact costs `2^arity` index updates). For each keyed table `T` with key `k̄`:
  - a presence head `T(k̄)`;
  - one head `T_col(k̄, v)` per non-key column, so CUSTOMER has 9 value heads of arity 4.
  - Nullable columns use a flag and a payload (A3).
  - Largest arity: `ORDER_LINE`'s value heads, 5. So at most 32 index updates per fact.
- **HISTORY** is one head `H(f, cw, cd, cc, hd, hw, date, amt, data, m)` with a multiplicity `m ≥ 1`. Arity 10, so 1024 index updates per fact: a constant (L-26).
- **Template-only heads** (`V_K \ V_S`):
  - `NOMin(w,d,o)` and `NOCnt(w,d,n)`: the least undelivered order and the count.
  - `MaxO(w,d,o)`: the largest order of the district.
  - `LastO(w,d,c,o)`: each customer's largest order.
  - `Med(w,d,last,c)`: the customer at position `⌈n/2⌉` of each last-name group.
  - `Ctr(w,d,c,ds,hs)`: each customer's delivered-line sum and history sum, kept for incremental CC10/CC12.
  - All are set by the initial encoding (α of `Inv_S` initial states) and maintained by every program that changes their inputs.
- **No MO5 constraints.** Under `τ = frozen` only `K_tpcc`'s sealed programs write its heads [Text, FS-14 `Runs_τ`]. So program guards suffice. This also avoids FS-7 step 9's full evaluation of every triggered constraint [Text, C-4.12 FS-7 step 9].

### 3.2 Constraints as guards (obligation 1)

Each SPEC failure is one or more FS-7 step-5 guards in `¬∃` form, labelled with SPEC's label and ordered as SPEC orders the failures. FS-7 reports the first false guard, so A3(b) holds by the order [IA]. Shape and domain guards are separate members of the guard list (C-5.6 E-13(a)).

- **PK:** `¬∃ ARG_ins(k̄,…) ∧ T(k̄)`.
- **U1:** a probe of `D_name` on `(w, name)`.
- **FK:** a probe of the parent presence head.
- **RESTRICT:** a probe of the child head's FK columns, which FS-12.7 indexes ("a hash index on every subset of its columns").
- **K1–K11 and domains:** Β₅ comparisons and `len` on the written row.
- **N1:** `D_MAX` probes per written STOCK row (G-5: one template per `D_MAX`, uniform in it).
- **Cost:** each check is O(1) per written or deleted row [IA]. Argument relations are indexed [Text, C-5.6 Δ7: "Hyp-E for indexed argument relations"]. So BadBatch's duplicate tests are O(‖B‖).

### 3.3 The three transactions (obligation 4); where Β₅ falls short (L-12)

**New-Order.**
- **Guards, in SPEC's order:** NotFound ×3, `ItemNotFound` (`¬∃k i sw q. ARG_lines(k,i,sw,q) ∧ ¬I(i)`), NotFound(STOCK), then domains and checks. On `ItemNotFound` nothing commits, so `next_o` is unchanged [Text, FS-7: first failing step, no state change].
- **Per-line stock values `sq_k`** (L-12: no `mod`; no recursion over computed values, because IFP stages range over `D`). Witness `WIT_1(k, v)`, checked by three guards in PB2-1's pattern [Text, C-5.6 §4 PB2-1]:
  - (G0) every line has an entry;
  - (G1) `WIT_1` is functional;
  - (G2) each `v_k` equals the stock rule applied to `base_k`. `base_k` is `WIT_1(p, ·)` for the previous line `p` with the same `(sw, i)`, defined by `¬∃` of a line strictly between, or `S_qty(sw, i, ·)` if there is none.
  - **Cost:** O(L³) E₅ steps, and L ≤ 15 (K5), so constant. The K5 guard precedes the chain guards, so a long `lines` argument is rejected before the chain runs [IA].
  - **No `mod 91` witness is needed.** This differs from PREDICTION (§9). The stock lemma (obligation 5) is a fact about S. The template does not rely on it.
- **Written per-item stock sums** (`ytd += Σ qty` over the lines of an item). These are per-group aggregates written as output values. In a delta query's let prefix, `(sw, i)` would be unbound, and Δ10's LET-Σ row would charge `Σ_{a ∈ Enum(U)}` over `D_Int × D_Int` [Text, C-5.6 Δ10 (LET-Σ)]. So the sums come from a witness `WIT_2(sw, i, t)`, checked by `[y := Σ_k[q : ARG_lines(k, i, sw, q)]] y = t` with `(sw, i)` bound by the enclosing `WIT_2` atom (`U = ∅`; O(L) each). Another guard checks that the witness covers every line's `(sw, i)`. Exactly PREDICTION P3's trap.
- **Total.** The exact total is a product of three integers in 10⁻¹⁰ units (Β₅ `·`). The output's let prefix has no free output variable, so there is no `Enum` blow-up.
- **Rounding** (L-12: no division). Witness `q`; guard `q·10⁸ ≤ total + 5·10⁷ < (q+1)·10⁸`. Out reads `WIT_j` [Text, C-4.12 FS-4.1 contexts table].
- **Brand** (L-12: no substring).
  - `contains`: witness `(pre, post)` with `pre ++ "ORIGINAL" ++ post = s`.
  - Non-containment: a witness split `(p, pre_p, mid_p, post_p)` for every offset `p ∈ 0..len(s)−8`, with `len(pre_p) = p`, `len(mid_p) = 8` and `mid_p ≠ "ORIGINAL"`, plus a LET-Σ count of distinct offsets equal to `len(s) − 7`. Witness values are in `D` [Text, C-4.12 FS-4.3: `D` includes "every value in `WIT_j`"], so the guards may quantify over them.
  - **Size:** O(len(s)²) bytes, at most about 2.2 kB per string, because `I_DATA` and `S_DATA` are ≤ 50 bytes. So O(L) per invocation, within A6-w [Text, FS-12.9 A6-w: `wit_H ≤ c·(cells(ā) + wlive + 1)`].
  - This is **constant only because TPC-C bounds the strings** (§5).
- **Template-only heads:** `MaxO := o`, `NOCnt += 1`, `NOMin` set if it was absent, `LastO(w,d,c) := o`. CC2 makes the new `o` the district's maximum, so each is O(1).

**Payment.**
- **Median by last name.** Witness `c`. A guard computes `r := Σ[1 : same group ∧ (first′, c′) < (first, c)]` and `n := Σ[1 : same group]` and checks `n ≥ 1 ∧ (2(r+1) = n ∨ 2(r+1) = n+1)`. `<` on `Str` is FS-1.3's bytewise order (SPEC A4). Cost O(g), meeting B3.
- **`dec(n)`** (L-12: no `Int → Str`). Witness digits `(pos, digit)`. Guards check `Σ digit·10^pos = n` (powers supplied in the witness and checked by `p_{k+1} = 10·p_k`) and the string via LET-CAT over `pos`. O(cells) per number.
- **`trunc500`** (L-12: no substring). Witness `(head, tail)` with `head ++ tail = enc ++ data` and `len(head) = min(500, len(enc ++ data))`.
- **Effects.** HISTORY's `m` is incremented if an equal row exists, else the row is inserted with `m = 1`. `Ctr`'s history sum is updated. Every write is O(1).

**Delivery.**
- For each district of `w`, at most `D_MAX` of them (G-5): `NOMin` gives `o` in O(1).
  - Delete `NO(w,d,o)`, set the carrier, and set `deliv` on the order's lines (at most 15).
  - Then `NOMin := o + 1` if `NOCnt > 1`, else delete it. CC3 (contiguity) makes `o + 1` the next member [IA].
- **Per-district written sums `s_d`** come from a witness checked with `(d, o)` bound (`U = ∅`), as for New-Order. A customer belongs to one district, so no customer receives two increments in one invocation.
- Delivery outputs `Set(d, o)` and the skipped `Set(d)`. A skip is a success; G-8 is not needed.

### 3.4 `dml` (obligations 1–3, B10)

The phases follow SPEC §5.6, as guards in that order.
- **Closure.** CASCADE has fixed depth ≤ 2 (ITEM → STOCK → STOCK_DIST; ORDER → NEW_ORDER, ORDER_LINE), so the closure is a fixed join with no TC or IFP. RESTRICT is a probe from each closure row.
- **SET NULL** probes `H` on `(cw, cd, cc)` and merges multiplicities by probing for an equal null-`cref` row.
- **Consistency conditions, checked incrementally** from the batch's `ARG_i` relations and the deltas. With the pre-state satisfying `Inv_S`:
  - CC1: re-sum ≤ `D_MAX` districts per touched warehouse.
  - CC4 and CC6: ≤ 15 lines per touched order.
  - CC5 and CC7: per row.
  - CC8 and CC9: the change in `ytd` against the batch's change in Σ HISTORY.
  - CC10 and CC12: through `Ctr`.
  - CC3: through `NOMin`/`NOCnt`; a legal batch can only extend or shrink the interval at its ends.
- **Cost.** O(‖B‖ + |Del| + |SET NULL rows|) [IA], with **three exceptions**:
  - (a) Deleting a district's **maximal** order, or lowering `next_o`, needs the next-largest order for `MaxO` and CC2: Θ(m), where m is the district's orders.
  - (b) Deleting a customer's **last** order needs `LastO`'s replacement: Θ(k), where k is the customer's orders.
  - (c) Inserting, deleting or renaming a customer moves `Med` for its last-name group by a rank recount: Θ(g).
  - Each is a scan where `R_tpcc` uses O(log N) ordered-index steps.

### 3.5 Observers (obligation 6)

| Observer | Template | E₅ cost | `R_tpcc` bound | Verdict |
|---|---|---|---|---|
| `order_status`, by id | `LastO` probe, then ≤ 15 line probes | O(1 + L) | B5 O(log N + L) | met |
| `order_status`, by last name | `Med` probe, then as above | O(1 + L) | B5 O(log N + g + L) | met |
| `stock_level` | 20 probes `OL(w, d, next − j, ·)`, `j = 1..20`, with a ground computed key (allowed [Text, C-5.6 §4 PB2-1 "Caution"]), a LET-Σ distinct count, and a home-stock probe each | O(20·15) | B6 O(log N) | met |
| `get(T, key)` | one probe per narrow head | O(1) | B7 | met |
| `scan(T)` | head scan; HISTORY with `m` | O(\|T\|) | B8 | met |
| `customers_by_last` | the group by hash probe on `(w, d, last)`, sorted by the decoder (V3-C7's `range` precedent) | O(g) | B9 O(log N + k), k = g | met [IA, decoder reading] |
| `range(T, prefix, lo, hi, dir, limit)` | the prefix group by hash probe, filtered by `lo ≤ x < hi`; `LIMIT` by rank counts (no witness in observers, L-105) | Θ(group) at least; Θ(r²) for the rank-based LIMIT | B9 O(log N + k) | **missed** |

## 4. Cost (criterion 5; FS-12.9 grades against `R_tpcc`)

All bounds are **expressible** (G-1): each is a count of index steps and row operations against SPEC §8's `R_tpcc`. G-6 and G-7 are not triggered (no device-I/O bound; every bound is expressible). **None is proved** (χ = coop; L-96, L-8).

| Bound | Grade claimed [IA] | Verdict |
|---|---|---|
| B1 `new_order` | O(L), L ≤ 15; the witness is O(L) | met |
| B2 `payment` by id | O(1) plus O(cells) for `dec` | met |
| B3 `payment` by last | O(g) | met |
| B4 `delivery` | O(Σ_d (1 + L_d)) | met |
| B5 `order_status` | O(1 + L) through `LastO`/`Med` | met |
| B6 `stock_level` | O(1) | met |
| B7 `get`, B8 `scan` | O(1), O(\|T\|) | met |
| B9 `customers_by_last` | O(g) | met |
| B9 `range` | Θ(group), with a rank-LIMIT up to Θ(r²) | **missed** by Θ(group / (log N + k)) |
| B10 `dml` | O(‖B‖ + \|Del\| + \|SET NULL\|) except paths (a)–(c) of §3.4 | **missed** on (a) Θ(m / log N), (b) Θ(k / log N), (c) Θ(g / log N) |
| B11 space | O(N): narrow heads, constant-arity template heads, no per-row Idents | met |

**Fix argued, not built** (G-2: does not change the grade):
- either an ordered-index row in FS-12.7 with Hyp-E (gap G1);
- or witness-certified doubly linked chains, which make insert and delete O(1) with neighbour witnesses. Chains would be needed per district by `o`, per customer by `o`, per last-name group by `(first, c)`, and per `range`-able prefix group by its last key column.
- `range`'s `LIMIT` would also need a witnessed-operation presentation (the V3-C2 precedent) or a decoder that truncates [Unres].

## 5. Which limits bite

| Item | Bites? | Where |
|---|---|---|
| **L-12** (Β₅: no division, remainder, substring, `Int → Str`) | **Yes, four times; never blocking** | Rounding (division), `dec` (`Int → Str`), `trunc500` and `contains` (substring). Each is a witness in an **operation**. The non-containment certificate is quadratic in the string length, and is constant **only** because TPC-C bounds `I_DATA` and `S_DATA` at 50 bytes. `mod 91` is **not** needed (§3.3) |
| **L-70** (as amended in C-5.6: collection-typed **specification** arguments are not encoded in Lean, NO-15) | **Yes, as an evidence gap** | `new_order`'s `lines` and every `dml` batch are collection-typed arguments. The text covers them (Δ1–Δ5), but no C5-model theorem can be stated about this template's invocations until NO-15 is done. That adds to G9 in keeping A0–A6 informal. The S-level model is unaffected |
| Gap G1 / R-COST (hash indexes only) | **Yes** | B9 `range`; B10 paths (a)–(c) |
| L-105 / U-1 (observers have no witness) | **Yes** | `range`'s `LIMIT`. It forces template-maintained `Med`, which moves the median's cost into `dml` path (c) |
| Δ10 LET-Σ `Enum(U)` charge | **Yes; shapes the template** | Written per-group sums (New-Order's per-item stock totals, Delivery's per-district sums) must be witnessed (§3.3) |
| L-26 (2^arity) | Constant factor | Narrow heads; HISTORY arity 10 |
| G-5 | Yes, harmless | `D_MAX` (N1, Delivery's loop, the per-district checks): one template per `D_MAX ≤ 20` |
| Gap G5 / FA-1 | Conditional | Durability (obligation 8) |
| Gap G9 (kernel evaluation of L₅) | **Yes** | No L₅ run, so A0–A6 stay informal |
| L-1, L-18 (serial only); L-13 (no clock); G-3, G-4, G-6, G-7, G-8 | No | SPEC is serial (A9); time is an argument (A2); no hashing, recursive arguments, device-I/O bound or data-carrying failure |

## 6. Lean evidence

Both files were checked with `scripts/leancheck.ps1`, one file per invocation, under the `formal/lean/.leanlock` mkdir lock. The lock was released immediately after each run, and only this agent's own lock was ever removed. A scratch copy of the watchdog, identical except that it prints the full Lean output so that `#print axioms` is visible, was used for the axiom listing. No `lake build`. No `sorry`, `admit`, added axioms or `native_decide`. Example-run proofs use `decide +kernel`, which is kernel reduction and adds no axiom.

| File | Lines | Result | Peak RAM | Axioms of headline theorems |
|---|---|---|---|---|
| `formal/lean/Quintessence/Validation/Real/TPCC/Stock.lean` | 87 | errors = 0, killed = no (3 s) | 260 MB | `run_perm`, `run_spec`: `propext`, `Classical.choice`, `Quot.sound` |
| `formal/lean/Quintessence/Validation/Real/TPCC/Model.lean` | 1189 | errors = 0, killed = no (30 s) | 590 MB | `dml_final`, `cc11_counterexample`, `step13_final`, `step7a`–`step7d`, `I0_inv`: `propext` only; `payment_cc`: `propext`, `Quot.sound` |

**Nothing was killed.** Earlier checks of `Model.lean` while it was being written:
- 7 errors (a `split` timeout in `dml_final`; a wrong `split` in `payment_ok`). Fixed by restructuring the code with a `gate` combinator.
- 2 errors in the CC8 and CC12 proofs, then fixed.
- 1 error, twice: `Decidable` could not be synthesised for the equality of step 7's nested tuple results. In that failed run, `#print axioms step7` showed `sorryAx`, from the elaboration error. Fixed by splitting step 7 into `step7a`–`step7d`, which compare the tuples component by component. The final run has no `sorryAx` anywhere.

The largest peak in any run was 3,748 MB, in the run with the heartbeat timeout. Every later run, including the final one, stayed under 600 MB.

**Model content.**
- The ten tables as row lists.
- Every domain constraint, K1–K11, PK, U1, FK1–FK11, N1, CC1–CC12.
- The three transactions, the observers, and `dml` with SPEC §5.6's nine phases.
- General theorems: `dml_final`, `payment_cc` (with `payApply_cc8/9/10/12`), and the stock lemma in `Stock.lean`.
- The 13-step example run of SPEC §10 with `D_MAX = 2`.

## 7. The CC11 counterexample (obligation 11) [MC, `cc11_counterexample`]

`KCC11(1,1) = 1`; every other district `↦ 0`.

| Point in the run | District (1,1): ORDER rows | NEW_ORDER rows | `count(O) − count(NO)` | CC11 |
|---|---|---|---|---|
| `I₀` | {1, 2} | {2} | 1 | holds (`I0_inv`) |
| after step 1, `new_order(1,1,1,[(2,1,4),(3,2,2)],100)` | {1, 2, 3} | {2, 3} | 1 | holds |
| after steps 2–5 (one rollback, two payments, one failed payment) | {1, 2, 3} | {2, 3} | 1 | holds (`cc11 K11 t5 = true`) |
| after step 6, `delivery(1, 7, 130)` | {1, 2, 3} | {3} | **2** | **fails** (`cc11 K11 t6 = false`) |

At the same state `t6`, every condition of `Inv_S` holds (`invAll t6 = true`). So it is CC11 itself, not the run, that is at fault. Delivery deletes one NEW_ORDER row and no ORDER row, so the difference grows by one at every delivered order. CC11 is a **defect of TPC-C's text read as an invariant** (V3-C4 precedent). What holds is the derived form CC11′ (`count(O) − count(NO)` = the orders with a carrier), which CC5 implies. SPEC already excluded CC11 from `Inv_S`, so SPEC is not ill-posed on its account.

## 8. Example run reproduction and errors found in SPEC / PREDICTION

**Reproduction.** SPEC §10 reproduces **exactly** at S level [MC]: every return value, every failure label, every "state unchanged", and the final state. HISTORY is compared as a multiset; the other tables are compared literally. In particular:
- `total = 344770000000` and `rnd = 3448`;
- stock `(1,2) → 99`, `(2,3) → 28`;
- customer 2 ends at balance `−50`;
- `stock_level(1,1,25) = 1`;
- step 9 gives `RestrictViolation(FK8)`, step 11 `UniqueViolation(U1)`, step 12 `ConsistencyViolation(CC3)`;
- step 13's recovered state is the state after step 10. Crash itself is not modelled in Lean; that step rests on FS-16 (obligation 8).

**Errors and gaps found in SPEC and PREDICTION** (recorded here; those files are not edited):
- **E-1 (PREDICTION P7, wrong):** "L-70 / L-104 (flat arguments) … not expected to bite". C-5.6's amended L-70 still lists collection-typed specification arguments as unencoded in Lean (NO-15), and this spec's `new_order` and `dml` take such arguments. L-70 bites as an evidence gap (§5).
- **E-2 (SPEC §5.1–§5.3, ambiguous):** "`DomainViolation`, `CheckViolation`, in the convention order" does not say whether domain violations of every table precede checks, or whether they are interleaved per table. §5.6 phase 2 says "`DomainViolation`, then `CheckViolation`". The model reads the transactions the same way (I-1). No example step distinguishes the readings.
- **E-3 (SPEC §5.6 phase 1, presentation-dependent):** BadBatch's "`cref` partly null" and "a null flag with a non-zero payload" exist only in the flag+payload presentation of A3. They are not properties of S's abstract argument domain. An `Option` presentation makes them unrepresentable. Harmless, but strictly they belong to the template's argument encoding, not to S.
- **E-4 (PREDICTION, internal tension):** PREDICTION predicts `order_status` by last name **missed** (Θ(g²)) and also "TPC-C core alone: informal", although Order-Status is a core transaction. The two are reconciled only because, without `dml`, no transaction changes a customer's `first` or `last`. So the median per group is fixed by the initial encoding (`Med`, §3.1). PREDICTION did not say this.
- **E-5 (PREDICTION obligation 4/5, over-predicted):** a `mod 91` witness is not needed for repeated items. The per-line chain of §3.3 uses only comparisons, `−` and `+`.

## 9. Predictions against outcome

| Obligation | Predicted | Actual | Hit or miss |
|---|---|---|---|
| 1 Schema constraints | Met; S-level MC; template informal; O(1) per row | Met; S-level MC on the example and for `dml` in general; preservation by the three transactions in general **informal**; O(1) per row | **Hit**, slightly weaker evidence than "S-level MC in general" |
| 2 Referential actions | Met; S-level MC on the closure definition | Met; MC on the example (RESTRICT through CASCADE, SET NULL merge) only | **Hit** on the result; the evidence is the example, not a general closure theorem |
| 3 Consistency conditions | Met semantically; cost missed on `dml` max-removal (CC2) | Same, plus a general MC proof for Payment (CC8–10, 12); New-Order and Delivery in general informal | **Hit** |
| 4 Transactions | Met with witnesses; L-12 four times; LET-Σ charge | Same four L-12 uses; LET-Σ trap realised exactly; **no `mod` witness needed** | **Hit**; the `mod 91` part over-predicted (E-5) |
| 5 Stock lemma | S-level MC by exhaustive `decide` over the finite range | S-level MC **in general** by `omega` and induction (all sequences, all permutations) | **Hit**, stronger than predicted |
| 6 Observers | Cost missed for `order_status` by name, `order_status` after a `dml` delete, and `range` | `range` missed. `order_status` by name **met** through the `Med` head; its cost moves to `dml` path (c). `order_status` after deleting a last order is `dml` path (b) | **Partial miss**: the median cost was mis-placed (observer → `dml`) |
| 7 Identity | Met; S-level MC that observers are functions of the abstract state | Met; **informal** only | **Hit** on the result; the predicted MC was not delivered |
| 8 Crash | Met, informal, conditional on FA-1 | Same | **Hit** |
| 9 Costs expressed | Criterion 5 met; misses B5, B9, B10; none proved | Criterion 5 met; misses B9 and B10 (three paths); **B5 met**; none proved | **Partial miss** (B5) |
| 10 Example run | Met at S level (MC); no L₅ run | Same | **Hit** |
| 11 CC11 counterexample | Met; S-level MC; a TPC-C text defect | Same | **Hit** |
| Limits | L-12 ×4; G1; L-105; L-26; G-5; FA-1; G9; **L-70 not biting** | All as predicted, except **L-70 bites** (evidence gap) and `mod` not needed | **Miss** on L-70 (E-1) |
| **Overall** | **Accommodated at unacceptable cost**; TPC-C core alone: informal; not inherent; κ = opaque, τ = frozen, ν = strict, χ = coop | **Accommodated at unacceptable cost**; TPC-C core alone: **Accommodated (informal)**; not inherent; same parameters | **Hit** |

**H-F1″** (F-028 §6.4) predicted this outcome unchanged. SPEC's machine is state-based, atomic and serial. Its arguments are flat. Its observers are L₅-definable and polynomial. Its failures fit FS-13 and FS-16. Cost is acceptable wherever hash access, or a template-maintained structure, suffices.

## 10. Outcome justification

- **Not "machine-checked":** A0–A6 of `K_tpcc` are informal (no L₅ run, G9; collection arguments unencoded, L-70).
- **Not "Accommodated (informal)":** three bounds of SPEC §8 are missed **as built** (G-2): B9 `range`, and B10 on paths (a)–(c). The fixes are argued, not built. Criterion 5 fails on cost, not on expressibility, so G-7 does not apply and the category is "unacceptable cost".
- **Not "inherent":** every obligation is met semantically by a presented construction, and the misses are cost misses with known fixes (an ordered index or witness-certified chains).
- **Not "construction failure":** no witness check was found wrong. The S-level model reproduces every SPEC value. The template's guards are argued, not run, which is why the outcome is capped at informal.

**Exactly one category: Accommodated at unacceptable cost.**

## 11. New limits found

1. **N-R1: ordered maintenance under arbitrary deletes.** TPC-C's own transactions never delete a maximum: orders grow, and deliveries take the minimum of a contiguous interval. So every extreme they need is O(1)-maintainable with hash indexes. Any **generic** DML on the same schema breaks this. Hash-only FS-12.7 makes "find the next-largest after deleting the largest" Θ(group). This is gap G1 seen on a real schema: the benchmark's workload hides it, and SQL's DML exposes it.
2. **N-R2: substring absence needs a quadratic certificate.** Without substring in Β₅, proving that a string does **not** contain a pattern takes one witnessed split per offset, O(len²) bytes. TPC-C's 50-byte bound keeps it constant. Any schema with unbounded text and a `LIKE '%…%'`-style predicate would fail A6-w. This sharpens L-12: a substring **test** with a negative answer is the expensive case, not substring extraction.
3. **N-R3: observers cannot use per-group order statistics without a template-maintained head.** With no witness in observers (L-105), a median or top-k observer is Θ(g²) by rank counting. The only O(1) route is a maintained head (`Med`), whose update cost then falls on whatever operation changes the group. For TPC-C that is only `dml`.
4. **N-R4: CC11 is false as stated** (TPC-C 3.3.2.11 read as an invariant of the transaction mix). Recorded as a defect of the source text, not of the foundation.
5. **Not new, but confirmed on a real schema:** the Δ10 LET-Σ `Enum(U)` charge forces witnesses for every per-group aggregate **written** into the state. Every such witness is cheap to check because the enclosing witness atom binds the group.
