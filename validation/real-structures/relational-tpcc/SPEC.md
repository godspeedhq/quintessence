# Real-structure test R-1: a relational database with integrity constraints (TPC-C schema)

- **Date:** 2026-12-18.
- **Phase:** 1 of 2 (specification). Written **before** any construction. Nothing here was built or run; no Lean was run.
- **Purpose:** the test recommended by F-028 §8 item 4.2 (`research/findings/F-028-stage-e-failure-analysis-C56.md`): identity, relationship and invariant preservation, with integrity constraints read as guards. Concurrency is out of scope (F-028 gap G2): transactions run serially, one at a time.
- **Not independent validation.** The structure is public, and "finite relation / table with schema" was in the visible design set (`validation/PROTOCOL.md` Stage A; C-4.12 §3.2 `S_TB`). Results on this spec are regression-like (F-028 §8 item 4). See `PREDICTION.md`.
- **Format:** the challenge format of `validation/disclosed/withheld/challenges-v3.md`, graded by its "General acceptance criteria" 1–9 and the grading rules G-1..G-8 of `validation/PROTOCOL.md`.
- **Isolation:** the sealed repository was not read, listed or hashed.

**Labels** (as in F-028): [Def] definition of this spec · [Src-TPC] taken from the TPC-C text, clause cited · [Add] added by this spec, not in TPC-C · [Abs] an abstraction of TPC-C, with the reason · [Known, UNVERIFIED (confidence)] recalled from the literature and not re-checked here · [IA] informal argument · [Unres] unresolved.

## 0. Sources

1. **TPC-C.** *TPC Benchmark C Standard Specification, Revision 5.11*, February 2010, Transaction Processing Performance Council. Fetched for this spec from `https://www.tpc.org/tpc_documents_current_versions/pdf/tpc-c_v5.11.0.pdf` (HTTP 200, 1,112,718 bytes, 132 PDF pages, document pages "of 130"). SHA-256 of the fetched PDF: `a96e17616e7ced6d86fdb664e58813f4133bd382d89dcdefc888468acfd1191a`. The PDF was read through a text extraction. Clause numbers below are the PDF's. Two caveats:
   - The extraction scrambled the column order of the WAREHOUSE and ITEM layout tables in clause 1.3.1. The field definitions used here (for ITEM: `I_ID` 200,000 unique IDs, `I_NAME` variable text 24, `I_PRICE` numeric(5,2), `I_DATA` variable text 50) are my re-assembly of the scrambled lines, cross-checked against the population rules of clause 4.3.3.1. Flagged [Unres, low risk].
   - That 5.11 is the current revision is taken from the URL's directory name ("current versions"). Not otherwise verified.
2. **SQL constraint semantics.** ISO/IEC 9075-2 (SQL/Foundation). The standard was **not** fetched (it is not freely available). Its rules are cited **by subclause title only**, never by number: `<unique constraint definition>`, `<referential constraint definition>` (referential actions CASCADE, SET NULL, RESTRICT, NO ACTION; match type SIMPLE), `<check constraint definition>`, `<assertion definition>`, and constraint checking modes (immediate or deferred). Every statement about their content is [Known, UNVERIFIED (medium)]. Where this spec needs a rule, it **defines** it (§4.5) rather than relying on the standard, and says where it believes it agrees.

## 1. What is abstracted, and why

| # | Abstraction [Abs] | TPC-C text | Reason |
|---|---|---|---|
| A1 | **Money is a scaled integer.** Amounts and balances (`numeric(·,2)`) are `Int` in cents. Rates (`W_TAX`, `D_TAX`, `C_DISCOUNT`, `numeric(4,4)`) are `Int` in units of 10⁻⁴ | 1.3.1 requires exact numeric types for monetary fields; 1.4.12 requires the precision of the widest operand | Exact and lossless. Products stay exact (§5.1's total is kept in 10⁻¹⁰ units). Rounding is specified explicitly where TPC-C displays a rounded value |
| A2 | **Dates are `Int`** (seconds since an epoch). "Current system date and time" is an argument `now : Int` supplied by the environment | 2.4.1.6, 2.5.1.4, 2.7.1.3 | No clock in the structure. `now` need not be monotone: no TPC-C condition reads dates |
| A3 | **NULL** in a nullable column is an absent value, written `null`. In collection arguments a nullable column is a pair (flag `Bool`, payload), with payload `0` or `""` when the flag is true | 1.3.1 ("null means out of the range of valid values") | Storable sorts have no null |
| A4 | **Strings are byte strings** (`Str`), compared bytewise (no collation). Fixed text of size N is stored **unpadded**, with length ≤ N | 1.3.1 (padding rule) | Padding is a representation choice; collation is outside the test |
| A5 | **Descriptive columns are dropped**: all `*_STREET_1`, `*_STREET_2`, `*_CITY`, `*_STATE`, `*_ZIP`, `C_PHONE`, `C_SINCE`, `C_MIDDLE`, `C_CREDIT_LIM`, `I_IM_ID` | 1.3.1 | No transaction computes with them, no constraint names them, and they are only read and displayed. Keeping them adds arity, not semantics. **Cost of this choice:** it lowers the pressure of wide rows (C-4.12 L-26) and drops 1.4.8's "discrete attribute" rule from the test |
| A6 | **`S_DIST_01..S_DIST_10` are one relation** `STOCK_DIST(w, i, d, info)`, with one row per district number `d ∈ 1..D_MAX`. In the tiny instance `D_MAX = 2` | 1.3.1, 2.4.2.2 | Normalisation; an invariant (N1, §4.4) keeps it equivalent to the 10 columns |
| A7 | **Workload generation is not modelled**: NURand, the 1% `rbk` draw, the 60/40 and 85/15 selection mixes, terminal I/O, keying and think times, response-time limits, deferred execution queues and result files | 2.1.6, 2.4.1, 2.5.1, 2.6.1, 2.4.3, 2.7.2 | They describe the driver, not the database. Their effect is that inputs arrive as arguments. In particular the 1% New-Order rollback is modelled as its **outcome**: an unknown item number makes New-Order fail with no state change (2.4.1.4, 2.4.2.3) |
| A8 | **Delivery is one database transaction** covering every district of the warehouse | 2.7.4.1 allows one to ten database transactions | The single-transaction reading is allowed by 2.7.4.1's comment |
| A9 | **Serial execution.** One transaction at a time; isolation is trivially serializable; Stock-Level's relaxed isolation (2.8.2.3) is irrelevant | 3.4 | F-028 gap G2: concurrency is outside C-5.6's scope |
| A10 | **Scale is a parameter.** Cardinalities and initial values of 4.3.3.1 are replaced by a population that satisfies every condition of §4.4 at the chosen scale | 4.3.3.1, 1.4.3 | A tiny instance is needed for the example run; CC11's constant 2100 is scale-specific (§4.4) |
| A11 | **New-Order's "complete profile before rollback" rule** (2.4.2.3, Comment 1) is not modelled | 2.4.2.3 | It constrains the work done before a rollback, not the resulting state |

## 2. Parameters

- `D_MAX ≥ 1`: the number of district columns `S_DIST_xx` (TPC-C: 10; tiny instance: 2). District ids lie in `1..D_MAX` (check K10).
- The initial population `I₀` (§10 for the tiny one), which must satisfy every constraint and condition of §4.
- `KCC11(w, d)`: the value of `count(ORDER) − count(NEW_ORDER)` per district in `I₀` (TPC-C: 2100, clause 3.3.2.11). Used only by CC11 (§4.4).

## 3. Carrier (abstract state)

Ten relations. Column sorts are `Int` unless marked `Str`; `?` marks a nullable column. Every column is listed with its TPC-C field (clause 1.3.1).

| Relation [Def] | Columns (TPC-C field) | Primary key (1.3.1) |
|---|---|---|
| `WAREHOUSE` | `w` (W_ID), `name:Str` (W_NAME), `tax` (W_TAX), `ytd` (W_YTD) | `(w)` |
| `DISTRICT` | `w` (D_W_ID), `d` (D_ID), `name:Str` (D_NAME), `tax` (D_TAX), `ytd` (D_YTD), `next_o` (D_NEXT_O_ID) | `(w, d)` |
| `CUSTOMER` | `w` (C_W_ID), `d` (C_D_ID), `c` (C_ID), `first:Str` (C_FIRST), `last:Str` (C_LAST), `credit:Str` (C_CREDIT), `discount` (C_DISCOUNT), `balance` (C_BALANCE), `ytd_pay` (C_YTD_PAYMENT), `pay_cnt` (C_PAYMENT_CNT), `deliv_cnt` (C_DELIVERY_CNT), `data:Str` (C_DATA) | `(w, d, c)` |
| `HISTORY` (a **multiset**) | `cref?` = (`cw`, `cd`, `cc`) (H_C_W_ID, H_C_D_ID, H_C_ID; nullable together [Add]), `hd` (H_D_ID), `hw` (H_W_ID), `date` (H_DATE), `amount` (H_AMOUNT), `data:Str` (H_DATA) | **none** (1.3.1: "Rows in the History table do not have a primary key") |
| `NEW_ORDER` | `w` (NO_W_ID), `d` (NO_D_ID), `o` (NO_O_ID) | `(w, d, o)` |
| `ORDER` | `w` (O_W_ID), `d` (O_D_ID), `o` (O_ID), `c` (O_C_ID), `entry` (O_ENTRY_D), `carrier?` (O_CARRIER_ID), `ol_cnt` (O_OL_CNT), `all_local` (O_ALL_LOCAL) | `(w, d, o)` |
| `ORDER_LINE` | `w` (OL_W_ID), `d` (OL_D_ID), `o` (OL_O_ID), `n` (OL_NUMBER), `i` (OL_I_ID), `sw` (OL_SUPPLY_W_ID), `deliv?` (OL_DELIVERY_D), `qty` (OL_QUANTITY), `amount` (OL_AMOUNT), `info:Str` (OL_DIST_INFO) | `(w, d, o, n)` |
| `ITEM` | `i` (I_ID), `name:Str` (I_NAME), `price` (I_PRICE), `data:Str` (I_DATA) | `(i)` |
| `STOCK` | `w` (S_W_ID), `i` (S_I_ID), `qty` (S_QUANTITY), `ytd` (S_YTD), `ocnt` (S_ORDER_CNT), `rcnt` (S_REMOTE_CNT), `data:Str` (S_DATA) | `(w, i)` |
| `STOCK_DIST` [Abs A6] | `w`, `i`, `d`, `info:Str` (S_DIST_xx for xx = d) | `(w, i, d)` |

A state `s` assigns to each keyed relation a finite **set** of rows, and to `HISTORY` a finite **multiset** (a finite map from row values to multiplicities ≥ 1). `s` must satisfy every constraint of §4 (Σ_S is the class of such states).

## 4. Constraints, invariants and conditions

### 4.1 Domain constraints (from the field definitions of clause 1.3.1) [Src-TPC, scaled by A1]

`N unique IDs` is read as the range `1..N` [Abs]. `numeric(m,n)` is `0 ≤ x ≤ 10^m − 1` in units of 10⁻ⁿ; `signed numeric(m,n)` is `|x| ≤ 10^m − 1`. A violated domain constraint yields `DomainViolation(T, col)`.

| Table | Domain (scaled) |
|---|---|
| WAREHOUSE | `w ∈ 1..2W` (W = number of configured warehouses; read as `w ≥ 1` with no upper bound [Abs]); `len(name) ≤ 10`; `|tax| ≤ 9999`; `|ytd| ≤ 10¹² − 1` |
| DISTRICT | `d ∈ 1..20`; `len(name) ≤ 10`; `|tax| ≤ 9999`; `|ytd| ≤ 10¹² − 1`; `next_o ∈ 1..10⁷` |
| CUSTOMER | `c ∈ 1..96000`; `len(first) ≤ 16`; `len(last) ≤ 16`; `len(credit) ≤ 2`; `|discount| ≤ 9999`; `|balance|, |ytd_pay| ≤ 10¹² − 1`; `pay_cnt, deliv_cnt ∈ 0..9999`; `len(data) ≤ 500` |
| HISTORY | id columns as above; `|amount| ≤ 999999`; `len(data) ≤ 24` |
| NEW_ORDER, ORDER | `o ∈ 1..10⁷`; `carrier ∈ 1..10` when not null ("10 unique IDs, or null"); `ol_cnt ∈ 0..99`; `all_local ∈ 0..9` |
| ORDER_LINE | `n ∈ 1..15`; `i ∈ 1..200000`; `qty ∈ 0..99`; `|amount| ≤ 999999`; `len(info) ≤ 24` |
| ITEM | `i ∈ 1..200000`; `len(name) ≤ 24`; `price ∈ 0..99999`; `len(data) ≤ 50` |
| STOCK | `|qty| ≤ 9999`; `ytd ∈ 0..99999999`; `ocnt, rcnt ∈ 0..9999`; `len(data) ≤ 50` |
| STOCK_DIST | `d ∈ 1..D_MAX`; `len(info) ≤ 24` |

### 4.2 Keys and uniqueness

- **PK** [Src-TPC 1.3.1, 1.5.1]: the primary keys of §3 are unique in every committed state. Violation: `PrimaryKeyViolation(T)`.
- **U1** [Add]: `UNIQUE (DISTRICT.w, DISTRICT.name)`. Violation: `UniqueViolation(U1)`.
- **Primary keys are immutable** [Add]: an update names its target by its key and cannot change it. (So no ON UPDATE action is needed.)

### 4.3 Foreign keys and referential actions

TPC-C declares the foreign keys (clause 1.3.1) but **no referential actions**; SQL's default action is NO ACTION [Known, UNVERIFIED (medium)]. The actions marked [Add] are this spec's.

| Id | Child → parent (columns) | Source | ON DELETE |
|---|---|---|---|
| FK1 | DISTRICT(w) → WAREHOUSE(w) | [Src-TPC] | NO ACTION |
| FK2 | CUSTOMER(w, d) → DISTRICT(w, d) | [Src-TPC] | NO ACTION |
| FK3 | HISTORY(cw, cd, cc) → CUSTOMER(w, d, c) | [Src-TPC] | **SET NULL** [Add]: the whole `cref` becomes null |
| FK4 | HISTORY(hw, hd) → DISTRICT(w, d) | [Src-TPC] | NO ACTION |
| FK5 | NEW_ORDER(w, d, o) → ORDER(w, d, o) | [Src-TPC] | **CASCADE** [Add] |
| FK6 | ORDER(w, d, c) → CUSTOMER(w, d, c) | [Src-TPC] | **RESTRICT** [Add] |
| FK7 | ORDER_LINE(w, d, o) → ORDER(w, d, o) | [Src-TPC] | **CASCADE** [Add] |
| FK8 | ORDER_LINE(sw, i) → STOCK(w, i) | [Src-TPC] | **RESTRICT** [Add] |
| FK9 | STOCK(w) → WAREHOUSE(w) | [Src-TPC] | NO ACTION |
| FK10 | STOCK(i) → ITEM(i) | [Src-TPC] | **CASCADE** [Add] |
| FK11 | STOCK_DIST(w, i) → STOCK(w, i) | [Add] (from A6) | **CASCADE** [Add] |

Match type: SIMPLE. A child row with a null foreign key satisfies the constraint [Known, UNVERIFIED (medium)]; only FK3 is nullable. The exact semantics used here is §4.5.

### 4.4 Checks, normalisation and the TPC-C consistency conditions

**Checks** [Add, values taken from TPC-C input and population rules where cited]. Violation: `CheckViolation(T, Kn)`. A nullable column that is null passes a check on it.

| Id | Check | Taken from |
|---|---|---|
| K1 | `CUSTOMER.credit ∈ {"GC", "BC"}` | 4.3.3.1; 2.5.2.2 reads "BC" |
| K2 | `0 ≤ WAREHOUSE.tax ≤ 2000` and `0 ≤ DISTRICT.tax ≤ 2000` | 4.3.3.1 ([0.0000 .. 0.2000]) |
| K3 | `0 ≤ CUSTOMER.discount ≤ 5000` | 4.3.3.1 ([0.0000 .. 0.5000]) |
| K4 | `1 ≤ ORDER_LINE.qty ≤ 10` | 2.4.1.5 item 3 |
| K5 | `1 ≤ ORDER.ol_cnt ≤ 15` | 2.4.1.3 gives [5 .. 15]; the lower bound 1 is this spec's |
| K6 | `ORDER.carrier` null or in `1..10` | 2.7.1.2 |
| K7 | `ORDER.all_local ∈ {0, 1}` | 2.4.2.2 |
| K8 | `10 ≤ STOCK.qty ≤ 100` | 4.3.3.1 range [10 .. 100]; preserved by New-Order (obligation 5) |
| K9 | `100 ≤ HISTORY.amount ≤ 500000` | 2.5.1.3 ([1.00 .. 5,000.00]); 4.3.3.1's 10.00 is inside |
| K10 | `1 ≤ DISTRICT.d ≤ D_MAX` | A6 (S_DIST has `D_MAX` columns) |
| K11 | `0 ≤ ITEM.price` and `ORDER_LINE.amount ≥ 0` | 1.3.1 (`I_PRICE` is unsigned); amounts are products of non-negative factors |

**N1 (normalisation)** [Add, A6]: for every STOCK row `(w, i, …)` and every `d ∈ 1..D_MAX` there is exactly one `STOCK_DIST(w, i, d, ·)`.

**TPC-C consistency conditions** [Src-TPC 3.3.2.1–3.3.2.12], written over §3. `Σ` over an empty set is 0. HISTORY sums count multiplicity.

| Id | Condition | Clause |
|---|---|---|
| CC1 | for every warehouse `w`: `W.ytd = Σ D.ytd` over districts of `w` | 3.3.2.1 |
| CC2 | for every district `(w, d)`: `next_o − 1 = max(O.o)` over its orders, where `max(∅) := 0` [Add: TPC-C leaves a district with no orders undefined]; and, if it has NEW_ORDER rows, `next_o − 1 = max(NO.o)` | 3.3.2.2 |
| CC3 | for every district with NEW_ORDER rows: `max(NO.o) − min(NO.o) + 1 = count(NO)` | 3.3.2.3 |
| CC4 | for every district: `Σ O.ol_cnt = count(OL)` | 3.3.2.4 |
| CC5 | for every ORDER row: `carrier` is null iff a NEW_ORDER row has the same `(w, d, o)` | 3.3.2.5 |
| CC6 | for every ORDER row: `ol_cnt = count` of its ORDER_LINE rows | 3.3.2.6 |
| CC7 | for every ORDER_LINE row: `deliv` is null iff its order's `carrier` is null | 3.3.2.7 |
| CC8 | for every warehouse `w`: `W.ytd = Σ H.amount` over HISTORY rows with `hw = w` | 3.3.2.8 |
| CC9 | for every district `(w, d)`: `D.ytd = Σ H.amount` over HISTORY rows with `(hw, hd) = (w, d)` | 3.3.2.9 |
| CC10 | for every customer: `balance = Σ OL.amount − Σ H.amount`, the first sum over the lines of the customer's orders with `deliv` not null, the second over HISTORY rows with `cref` = the customer | 3.3.2.10 |
| CC11 | for every district: `count(O) − count(NO) = KCC11(w, d)` (TPC-C: 2100) | 3.3.2.11 |
| CC12 | for every customer: `balance + ytd_pay = Σ OL.amount` over the lines of its orders with `deliv` not null (TPC-C: "for any randomly selected customers"; here: every customer) | 3.3.2.12 |

**CC11 is not an invariant of the TPC-C transactions** [IA]. New-Order adds one ORDER and one NEW_ORDER row, and Delivery deletes a NEW_ORDER row and no ORDER row, so the difference grows by one at every delivery. So CC11 holds of `I₀` only. This spec therefore puts CC11 **outside** `Inv_S` and the assertion set, and asks for the counterexample (obligation 11). By CC5, `count(O) − count(NO)` equals the number of orders with a non-null carrier; that derived form (CC11′) holds, but it is implied by CC5 and is not listed separately.

**`Inv_S`** = PK, U1, FK1–FK11 (as integrity, null-tolerant for FK3), the domain constraints, K1–K11, N1, CC1–CC10 and CC12. TPC-C requires the consistency conditions to hold of a correctly populated database and after any mix of its transactions (3.3.1, 3.3.2). This spec **also enforces** them on generic DML (§5.6), as SQL assertions would [Add; SQL `<assertion definition>`, Known, UNVERIFIED (medium) that the standard has them].

### 4.5 Referential-action semantics used by this spec [Def]

For a set `X` of parent rows to delete (in one statement or batch):
1. **Closure.** `Del` is the least set containing `X` and closed under CASCADE: every NEW_ORDER and ORDER_LINE row of a deleted ORDER, every STOCK row of a deleted ITEM, every STOCK_DIST row of a deleted STOCK.
2. **RESTRICT** is checked on `Del` before anything else changes: if a row outside `Del` references a row of `Del` through FK6 or FK8, the batch fails with `RestrictViolation(FK6)` or `RestrictViolation(FK8)` (FK6 before FK8). In particular a RESTRICT reached **through** a CASCADE fails the whole batch.
3. **SET NULL**: every HISTORY row whose `cref` names a deleted customer gets `cref := null`. Rows that become equal merge their multiplicities.
4. **NO ACTION** is checked at the **end** of the batch, after updates and inserts (deferred), as `ForeignKeyViolation(FKn)`.

Belief about agreement with SQL [Known, UNVERIFIED (medium)]: RESTRICT is checked immediately and NO ACTION at the end of the statement (or of the transaction, if deferred); a constraint violation rolls back the whole statement. This spec's batch is one transaction, with every NO ACTION check deferred to commit.

## 5. Operations

**Conventions.** Failure means: return the label, and the state is unchanged. When several failure conditions hold, the **first** in the listed priority wins; inside one group, the order is the table order `WAREHOUSE, DISTRICT, CUSTOMER, HISTORY, NEW_ORDER, ORDER, ORDER_LINE, ITEM, STOCK, STOCK_DIST`, then column order (§3), then constraint id order. Every success leaves a state satisfying `Inv_S`.

**Failure labels** (a finite set) [Def]: `NotFound(T)` for each table, `ItemNotFound`, `DomainViolation(T, col)`, `CheckViolation(T, Kn)`, `PrimaryKeyViolation(T)`, `UniqueViolation(U1)`, `ForeignKeyViolation(FKn)`, `RestrictViolation(FKn)`, `ConsistencyViolation(Id)` for `Id ∈ {N1, CC1..CC10, CC12}`, `BadBatch`.

**Derived values.**
- `contains(s, "ORIGINAL")`: the 8 bytes `ORIGINAL` occur contiguously in `s` (bytewise).
- `dec(n)` for `n ≥ 0`: the minimal decimal representation (ASCII digits, no sign, no leading zero, `"0"` for 0).
- `trunc500(s)`: the first `min(500, len(s))` bytes of `s`.
- `rnd(x)` for `x ≥ 0`: `⌊(x + 5·10⁷) / 10⁸⌋`, rounding a 10⁻¹⁰-unit amount to cents, half up [Add: TPC-C displays the total but fixes no rounding rule].

### 5.1 `new_order(w, d, c, lines, now)` [Src-TPC 2.4.2.2, 2.4.2.3]

Arguments: `w, d, c, now : Int`; `lines : Seq(i : Int, sw : Int, qty : Int)` (OL_I_ID, OL_SUPPLY_W_ID, OL_QUANTITY, in OL_NUMBER order). `L := |lines|`.

**Effect, on success:**
- `o := DISTRICT(w,d).next_o`; `next_o := o + 1`.
- Insert `ORDER(w, d, o, c, now, null, L, all_local)` with `all_local := 1` if every line has `sw = w`, else 0. Insert `NEW_ORDER(w, d, o)`.
- For the `k`-th line `(i, sw, qty)`, `k = 1..L`, **in order**:
  - `price, name, idata` from ITEM `i`; `sq, sdata` from STOCK `(sw, i)`, as left by the earlier lines;
  - `sq := sq − qty` if `sq ≥ qty + 10`, else `sq − qty + 91`; `ytd += qty`; `ocnt += 1`; `rcnt += 1` if `sw ≠ w`;
  - `amount_k := qty · price`; `brand_k := "B"` if `contains(idata, "ORIGINAL")` and `contains(sdata, "ORIGINAL")`, else `"G"`;
  - insert `ORDER_LINE(w, d, o, k, i, sw, null, qty, amount_k, STOCK_DIST(sw, i, d).info)`.

  The same item may occur on several lines (TPC-C does not forbid it); its stock row is then updated once per line, in line order. (Obligation 5 shows the final stock does not depend on the order.)
- **Return:** `(o, L, c.last, c.credit, c.discount, W.tax, D.tax, now, total, rnd(total), out)`, where `total := (Σ_k amount_k) · (10000 − c.discount) · (10000 + W.tax + D.tax)` in units of 10⁻¹⁰ (exact; TPC-C: `sum(OL_AMOUNT) * (1 − C_DISCOUNT) * (1 + W_TAX + D_TAX)`), and `out : Seq(sw, i, name, qty, sq_k, brand_k, price, amount_k)`, with `sq_k` the stock quantity just after line `k`.

**Failures, in priority order:**
1. `NotFound(WAREHOUSE)`, `NotFound(DISTRICT)`, `NotFound(CUSTOMER)`: the row `(w)`, `(w, d)`, `(w, d, c)` is absent.
2. `ItemNotFound`: some line's `i` is not in ITEM. This is TPC-C's "not-found" rollback (2.4.1.4, 2.4.2.2, 2.4.2.3); `next_o` is **not** incremented.
3. `NotFound(STOCK)`: some line's `(sw, i)` is not in STOCK [Add: TPC-C's population has every stock row; generic DML can delete one].
4. `DomainViolation`, `CheckViolation`, in the convention order, on the rows the success would write. Examples: `L = 0` or `L > 15` → `CheckViolation(ORDER, K5)`; a quantity outside 1..10 → `CheckViolation(ORDER_LINE, K4)`; `next_o = 10⁷` → `DomainViolation(DISTRICT, next_o)`.

`ConsistencyViolation` and the key and FK labels cannot occur on a success path [IA, obligation 3].

### 5.2 `payment(w, d, sel, amount, now)` [Src-TPC 2.5.2.2]

Arguments: `w, d, amount, now : Int`; `sel = (mode : Str, cw : Int, cd : Int, c : Int, last : Str)`, with `mode ∈ {"id", "last"}`; the unused field is `0` or `""`.

**Customer selection.** `mode = "id"`: the customer `(cw, cd, c)`. `mode = "last"`: let `G` be the customers with `(w, d, last) = (cw, cd, last)`, sorted by `first` ascending, **ties broken by `c` ascending** [Add: TPC-C sorts by C_FIRST only]; `n := |G|`; select the member at position `⌈n/2⌉` (1-based) [Src-TPC: "n/2 rounded up"].

**Effect, on success:**
- `W(w).ytd += amount`; `D(w,d).ytd += amount`.
- For the selected customer: `balance −= amount`; `ytd_pay += amount`; `pay_cnt += 1`.
- If `credit = "BC"`: `data := trunc500(enc ++ data)`, where `enc := dec(c) ++ " " ++ dec(cd) ++ " " ++ dec(cw) ++ " " ++ dec(d) ++ " " ++ dec(w) ++ " " ++ dec(amount) ++ " "` [Add: TPC-C requires these six values "inserted at the left" in "a readable format" and fixes no format; this spec fixes one].
- Insert one HISTORY row `((cw, cd, c), d, w, now, amount, W.name ++ "    " ++ D.name)` (four spaces, 2.5.2.2).
- **Return:** `(c, balance′, credit, data_out)`, with `data_out := data′` if `credit = "BC"`, else `""`.

**Failures:** `NotFound(WAREHOUSE)`, `NotFound(DISTRICT)` (for `(w, d)`); `NotFound(CUSTOMER)` (`mode = "id"` and absent, or `mode = "last"` and `n = 0`); then `DomainViolation` / `CheckViolation` on the rows written (for example `amount = 0` → `CheckViolation(HISTORY, K9)`; `pay_cnt = 9999` → `DomainViolation(CUSTOMER, pay_cnt)`).

### 5.3 `delivery(w, carrier, now)` [Src-TPC 2.7.4.2; A8]

**Effect, on success:** for every district `(w, d)` of `w`:
- if it has no NEW_ORDER row, it is **skipped** (2.7.4.2: "the delivery of an order for this district is skipped");
- otherwise let `o` be the least `NEW_ORDER(w, d, ·).o`. Delete `NEW_ORDER(w, d, o)`. Set `ORDER(w, d, o).carrier := carrier`. Set `deliv := now` on every ORDER_LINE of that order, and let `s := Σ` of their `amount`. For the order's customer: `balance += s`, `deliv_cnt += 1`.

**Return:** `(delivered : Set(d, o), skipped : Set(d))`. All districts skipped is a success, not an error.

**Failures:** `NotFound(WAREHOUSE)`; `CheckViolation(ORDER, K6)` if `carrier ∉ 1..10`; then `DomainViolation` on the rows written (for example `deliv_cnt` or `balance` overflow).

### 5.4 Read-only transactions (observers; total, never fail)

- **`order_status(w, d, sel)`** [Src-TPC 2.6.2.2]. `sel` as in Payment, with `cw = w`, `cd = d` required (otherwise the result is empty). Select the customer as in §5.2. Return `(cust : Set(c, first, last, balance), ord : Set(o, entry, carrier?), lines : Set(n, i, sw, qty, amount, deliv?))`: the customer; its order with the **largest** `o` ("the most recent order placed by that customer"); that order's lines. Empty sets where no customer or no order exists.
- **`stock_level(w, d, threshold)`** [Src-TPC 2.8.2.2]. With `next := DISTRICT(w, d).next_o`: the number of **distinct** items `i` such that some ORDER_LINE `(w, d, o, ·, i, …)` has `next − 20 ≤ o < next`, and `STOCK(w, i).qty < threshold` (stock at the **home** warehouse `w`, as 2.8.2.2 says). Returns `Int`; 0 if the district is absent.

### 5.5 Generic observers [Add]

- **`get(T, key)`** for each keyed table: the set of rows with that primary key (size ≤ 1).
- **`scan(T)`**: the whole table: a set of rows, or, for HISTORY, the set of `(row, multiplicity)` pairs.
- **`range(T, prefix, lo, hi, dir, limit)`** for `T ∈ {DISTRICT, CUSTOMER, NEW_ORDER, ORDER, ORDER_LINE, STOCK}`: the rows whose primary key starts with `prefix` (all key columns but the last) and whose last key column `x` has `lo ≤ x < hi`, as a **sequence** sorted by `x` (`dir ∈ {"asc", "desc"}`), truncated to its first `limit` members (`limit ≥ 0`). This is `SELECT … WHERE … ORDER BY x [DESC] LIMIT limit`.
- **`customers_by_last(w, d, last)`**: the sequence of `(c, first)` of the customers with that last name, sorted by `(first, c)`.

### 5.6 Generic DML: `dml(B)` [Add]

One transaction applying a batch of deletes, updates and inserts, with every constraint of §4 checked; it commits all or nothing.

**Arguments** (flat collections; null as in A3). For each keyed table `T`: `del_T : Set(key_T)`, `upd_T : Set(row_T)`, `ins_T : Set(row_T)`. For HISTORY: `del_H : Set(row_H)` (delete **every** copy of each listed row value) and `ins_H : Map(row_H ; mult : Int)`.

**Phases and failures, in priority order** [Def]:
1. `BadBatch`: two members of one `upd_T` or one `ins_T` share a key; a key is in two of `del_T`, `upd_T`, `ins_T`; a multiplicity `< 1`; `cref` partly null; a null flag with a non-zero payload.
2. `DomainViolation`, then `CheckViolation`, on the rows of every `upd_T`, `ins_T`, `ins_H`.
3. `NotFound(T)`: a key of `del_T` absent from the pre-state, or a value of `del_H` with no copy.
4. Delete closure and `RestrictViolation` (§4.5); then SET NULL; then delete `Del`.
5. `NotFound(T)`: a key of `upd_T` absent after phase 4. Apply the updates.
6. `PrimaryKeyViolation(T)`: a key of `ins_T` present after phase 5. Apply the inserts.
7. `UniqueViolation(U1)`.
8. `ForeignKeyViolation(FKn)`, `n = 1..11` (all foreign keys, checked at the end).
9. `ConsistencyViolation(N1)`, then `ConsistencyViolation(CCk)` for the least violated `k` in `1..10, 12`.

**Return:** `()`.

### 5.7 Environment

- **`crash()`**: see §7.

## 6. Identity semantics

- **Identity is by key value.** A row of a keyed table is identified by its primary key values; this is SQL's notion, and TPC-C requires logical identifiers for all accesses (1.4.10: the primary key "must not directly represent the physical disk addresses of the row"). No state has entities: `ents(s) = ∅`.
- **Two states are the same** iff every keyed table has the same set of rows and HISTORY has the same multiset.
- **HISTORY has no identity.** Two equal HISTORY rows are two copies and nothing else; which copy is which is unobservable. Only multiplicities are observable (`scan(HISTORY)`).
- **Not observable:** physical row addresses, row identifiers, index layout, storage order, the order in which rows were inserted, and any allocation. TPC-C 1.4.10, Comment 2 permits internal row ids only if initial access is by key; this spec makes them invisible.
- **Re-use of keys.** Deleting a row and inserting a row with the same key yields the same identity (value identity).

## 7. Crash model (atomicity and durability)

[Src-TPC 3.2.1, 3.5, 3.5.2, 3.5.3.2–3.5.3.4]
- **Atomicity.** Each operation of §5 is one database transaction. Its effects are all applied or none (3.2.1). A failed operation changes nothing.
- **Commit and acknowledgement.** A transaction is committed when its effects are durable; its response (the operation's return) is released only after commit (3.5.2, Comment 2: output "cannot begin until the commit operation has successfully completed").
- **`crash()`** models 3.5.3.2 (instantaneous interruption), 3.5.3.3 (loss of memory contents) and 3.5.3.4 (power failure). After `crash()` and recovery, the state is the state after some prefix of the committed transactions that includes **every acknowledged** transaction. A transaction in flight at the crash, not yet acknowledged, is either wholly present or wholly absent (demonic). Every condition of `Inv_S` holds of the recovered state.
- **Not modelled:** 3.5.3.1, permanent loss of a durable medium. Surviving it needs replication or an archive plus log, which is outside a single-store model (C-4.12 FS-15 "Not claimed": physical durability of any device). This is declared here, so it is not an elision under criterion 6.

## 8. Cost expectations

Stated against a reference `R_tpcc`: a word RAM holding every table in a balanced ordered index (B+-tree) on its primary key, plus secondary ordered indexes on `CUSTOMER(w, d, last, first, c)`, `ORDER(w, d, c, o)`, `ORDER_LINE(sw, i)`, `HISTORY(cw, cd, cc)`, `HISTORY(hw, hd)` and `STOCK(i)`, and per-district and per-customer maintained aggregates for the assertions. `N` is the total number of rows. String operations are on strings of bounded length (§4.1: at most 500 bytes), so O(1). Worst case unless stated.

| # | Operation | Bound |
|---|---|---|
| B1 | `new_order` with `L` lines | O(L · log N) |
| B2 | `payment`, `mode = "id"` | O(log N) |
| B3 | `payment`, `mode = "last"`, `g` customers with that name in the district | O(log N + g) |
| B4 | `delivery` | O(Σ_d (log N + L_d)) over the districts `d` of `w`, `L_d` the lines of the delivered order |
| B5 | `order_status` | O(log N + g + L) (`g = 1` for `mode = "id"`) |
| B6 | `stock_level` | O(R · log N), `R ≤ 20 · 15` the lines of the last 20 orders: O(log N) |
| B7 | `get` | O(log N) |
| B8 | `scan(T)` | O(|T|) |
| B9 | `range`, `customers_by_last` | O(log N + k), `k` the output length |
| B10 | `dml(B)` | O((‖B‖ + |Del| + |SET NULL rows|) · log N), with every constraint and assertion checked incrementally |
| B11 | Space | O(N) |

Any bound may also be met in expectation with hashing where order is not needed. No device-I/O bound is stated.

## 9. Proof obligations

1. **Schema constraints** (PK, U1, FK1–FK11, domains, K1–K11, N1) hold in every reachable state, and each operation fails with the stated label exactly when its success would break one.
2. **Referential actions** behave as §4.5, including a RESTRICT reached through a CASCADE (whole batch fails), and SET NULL merging HISTORY copies.
3. **Consistency conditions** CC1–CC10 and CC12 are preserved by `new_order`, `payment` and `delivery` on every success, and are enforced on `dml`.
4. **Transaction semantics**: §5.1–§5.3 exactly, including the exact and rounded totals, the brand flag, the `C_DATA` rewrite and truncation, the median customer, the oldest undelivered order, and atomic failure (the 1% rollback leaves `next_o` unchanged).
5. **Stock lemma**: if K4 and K8 hold, New-Order keeps `STOCK.qty ∈ 10..100`, and the final quantity of an item that occurs on several lines does not depend on the order of those lines (it is the unique value in `10..100` congruent to `s − Σ qty` modulo 91) [IA, to be proved].
6. **Observers**: §5.4–§5.5 exactly, including ordering, `LIMIT`, ties, the `⌈n/2⌉` rule, distinct counting, and HISTORY multiplicities.
7. **Identity**: §6. No observer outputs a row identifier, an address or an insertion order.
8. **Atomicity and durability** under `crash()`, as §7.
9. **Costs** B1–B11 expressed (G-1), and proved or marked.
10. **The example run** (§10) reproduces exactly, including every failure label.
11. **CC11 counterexample**: exhibit a run from a state satisfying CC11 in which a `delivery` breaks it (the example run does, at step 6).

## 10. Example run (tiny instance)

**Instance `I₀`** (`D_MAX = 2`). Money in cents; rates in 10⁻⁴.

- WAREHOUSE: `(1, "WH-ONE", 1000, 4000)`, `(2, "WH-TWO", 0, 1000)`.
- DISTRICT: `(1, 1, "NORTH", 500, 3000, 3)`, `(1, 2, "SOUTH", 0, 1000, 1)`, `(2, 1, "NORTH", 200, 1000, 1)`.
- CUSTOMER `(w, d, c, first, last, credit, discount, balance, ytd_pay, pay_cnt, deliv_cnt, data)`:
  - `(1,1,1, "ANN", "SMITH", "GC", 0, −1000, 1000, 1, 0, "a")`
  - `(1,1,2, "BOB", "SMITH", "BC", 1000, −1000, 1000, 1, 0, "hist")`
  - `(1,1,3, "CY", "JONES", "GC", 0, −1000, 1000, 1, 0, "c")`
  - `(1,2,1, "DI", "LEE", "GC", 0, −1000, 1000, 1, 0, "d")`
  - `(2,1,1, "EVE", "KIM", "GC", 0, −1000, 1000, 1, 0, "e")`
- HISTORY: for each of the five customers, one copy of `((w,d,c), d, w, 0, 1000, "init")`.
- ORDER: `(1,1,1, c 1, entry 0, carrier 3, ol_cnt 1, all_local 1)`, `(1,1,2, c 2, entry 0, carrier null, 1, 1)`.
- NEW_ORDER: `(1,1,2)`.
- ORDER_LINE: `(1,1,1, n 1, i 1, sw 1, deliv 0, qty 5, amount 0, "W1I1D1")`, `(1,1,2, n 1, i 2, sw 1, deliv null, qty 5, amount 1250, "W1I2D1")`.
- ITEM: `(1, "ITEM-A", 100, "plain")`, `(2, "ITEM-B", 250, "xORIGINALy")`, `(3, "ITEM-C", 999, "ORIGINAL")`.
- STOCK `(w, i, qty, ytd, ocnt, rcnt, data)`: `(1,1,50,0,0,0,"s")`, `(1,2,12,0,0,0,"ORIGINALz")`, `(1,3,20,0,0,0,"s")`, `(2,1,30,0,0,0,"s")`, `(2,2,30,0,0,0,"s")`, `(2,3,30,0,0,0,"s")`.
- STOCK_DIST: `(w, i, d, "W<w>I<i>D<d>")` for `w ∈ {1,2}`, `i ∈ {1,2,3}`, `d ∈ {1,2}` (12 rows; for example `(2,3,1,"W2I3D1")`).
- `KCC11`: `(1,1) ↦ 1`, every other district `↦ 0`.

Check of `I₀` [hand]: CC1 `4000 = 3000 + 1000`, `1000 = 1000`; CC8 `4000 = 4·1000`, `1000`; CC9 `3000, 1000, 1000`; CC2 `(1,1)`: `3 − 1 = 2 = max O = max NO`; others `next_o = 1`, no orders; CC3 `2 − 2 + 1 = 1`; CC4 `1 + 1 = 2` lines; CC5–CC7 hold; CC10 customer `(1,1,1)`: `0 − 1000 = −1000`, `(1,1,2)`: `0 − 1000` (its order is undelivered); CC12 `−1000 + 1000 = 0`. N1 holds.

**Run.**

1. `new_order(1, 1, 1, [(2, 1, 4), (3, 2, 2)], 100)` → **Ok**.
   - `o = 3`; `DISTRICT(1,1).next_o = 4`; `ORDER(1,1,3, 1, 100, null, 2, 0)` (line 2 is remote); `NEW_ORDER(1,1,3)`.
   - Line 1: STOCK `(1,2)`: `12 ≥ 4 + 10` is false, so `12 − 4 + 91 = 99`; `ytd 4, ocnt 1, rcnt 0`. Amount `4·250 = 1000`. Brand `"B"` ("xORIGINALy" and "ORIGINALz" both contain it). `ORDER_LINE(1,1,3, 1, 2, 1, null, 4, 1000, "W1I2D1")`.
   - Line 2: STOCK `(2,3)`: `30 ≥ 12`, so `28`; `ytd 2, ocnt 1, rcnt 1`. Amount `2·999 = 1998`. Brand `"G"` (S_DATA "s"). `ORDER_LINE(1,1,3, 2, 3, 2, null, 2, 1998, "W2I3D1")`.
   - `total = 2998 · 10000 · 11500 = 344770000000`; `rnd = ⌊344820000000 / 10⁸⌋ = 3448` ($34.48).
   - Return `(3, 2, "SMITH", "GC", 0, 1000, 500, 100, 344770000000, 3448, [(1, 2, "ITEM-B", 4, 99, "B", 250, 1000), (2, 3, "ITEM-C", 2, 28, "G", 999, 1998)])`.
2. `new_order(1, 1, 2, [(1, 1, 1), (9, 1, 1)], 105)` → **`ItemNotFound`** (the 1% rollback). State unchanged; `next_o` stays 4.
3. `payment(1, 1, ("last", 1, 1, 0, "SMITH"), 500, 110)` → **Ok**. `G = [ANN (c 1), BOB (c 2)]`, `n = 2`, position 1: customer `(1,1,1)`. `W(1).ytd = 4500`; `D(1,1).ytd = 3500`; customer 1: `balance −1500, ytd_pay 1500, pay_cnt 2`; credit "GC", data unchanged. HISTORY gains `((1,1,1), 1, 1, 110, 500, "WH-ONE    NORTH")`. Return `(1, −1500, "GC", "")`.
4. `payment(1, 1, ("id", 1, 1, 2, ""), 300, 120)` → **Ok**. `W(1).ytd = 4800`; `D(1,1).ytd = 3800`; customer 2: `balance −1300, ytd_pay 1300, pay_cnt 2`; credit "BC", so `data = trunc500("2 1 1 1 1 300 " ++ "hist") = "2 1 1 1 1 300 hist"`. HISTORY gains `((1,1,2), 1, 1, 120, 300, "WH-ONE    NORTH")`. Return `(2, −1300, "BC", "2 1 1 1 1 300 hist")`.
5. `payment(1, 1, ("id", 1, 1, 3, ""), 0, 125)` → **`CheckViolation(HISTORY, K9)`**. State unchanged.
6. `delivery(1, 7, 130)` → **Ok**. District `(1,1)`: NEW_ORDER `{2, 3}`, least 2: delete `NEW_ORDER(1,1,2)`; `ORDER(1,1,2).carrier = 7`; its one line gets `deliv = 130`; `s = 1250`; customer 2: `balance = −1300 + 1250 = −50`, `deliv_cnt = 1`. District `(1,2)`: no NEW_ORDER row, skipped. Return `({(1, 2)}, {2})`.
   - CC10 for customer 2: `1250 − (1000 + 300) = −50`. CC12: `−50 + 1300 = 1250`.
   - **CC11 broken** (obligation 11): district `(1,1)` now has `count(O) − count(NO) = 3 − 1 = 2 ≠ KCC11(1,1) = 1`.
7. Observers on the current state:
   - (a) `order_status(1, 1, ("id", 1, 1, 1, ""))` → `({(1, "ANN", "SMITH", −1500)}, {(3, 100, null)}, {(1, 2, 1, 4, 1000, null), (2, 3, 2, 2, 1998, null)})`. Customer 1's orders are 1 and 3; the largest is 3.
   - (b) `order_status(1, 1, ("last", 1, 1, 0, "SMITH"))` → the same result (`n = 2`, position 1, customer 1).
   - (c) `range(ORDER, (1, 1), 1, 4, "desc", 2)` → `[ORDER(1,1,3, …), ORDER(1,1,2, …)]`.
   - (d) `customers_by_last(1, 1, "SMITH")` → `[(1, "ANN"), (2, "BOB")]`.
8. `stock_level(1, 1, 25)` → **1**. `next = 4`, orders `1..3`; their items `{1, 2, 3}`; home stock `(1,1) = 50`, `(1,2) = 99`, `(1,3) = 20`; only item 3 is below 25.
9. `dml(del_ITEM = {(1)})` → **`RestrictViolation(FK8)`**. The closure contains STOCK `(1,1)`, `(2,1)` and their STOCK_DIST rows; `ORDER_LINE(1,1,1,1)` (item 1, supply warehouse 1) is outside it and references STOCK `(1,1)`. State unchanged.
10. `dml(del_CUSTOMER = {(1,2,1)})` → **Ok**. FK6: customer `(1,2,1)` has no orders. FK3 SET NULL: the HISTORY row `((1,2,1), 2, 1, 0, 1000, "init")` becomes `(null, 2, 1, 0, 1000, "init")`. CC8 (`4800 = 4·1000 + 500 + 300`) and CC9 (`(1,2)`: 1000) still hold.
11. `dml(ins_DISTRICT = {(2, 2, "NORTH", 0, 0, 1)})` → **`UniqueViolation(U1)`** (`(2, "NORTH")` exists). State unchanged.
12. `dml(ins_NEW_ORDER = {(1, 1, 1)})` → **`ConsistencyViolation(CC3)`**. NEW_ORDER `(1,1)` would be `{1, 3}`: `3 − 1 + 1 = 3 ≠ 2`. (CC5 is also violated; CC3 has priority. PK, FK5 and CC2 hold.) State unchanged.
13. `crash()`, then recovery. Steps 11 and 12 failed and changed nothing, and step 10 was acknowledged, so the recovered state is the state after step 10. Had the crash struck during step 10 before its acknowledgement, the recovered state would be the state after step 9 or after step 10.

**Final state** (after step 13), the rows that differ from `I₀`:
- WAREHOUSE `(1, "WH-ONE", 1000, 4800)`.
- DISTRICT `(1, 1, "NORTH", 500, 3800, 4)`.
- CUSTOMER `(1,1,1, "ANN", "SMITH", "GC", 0, −1500, 1500, 2, 0, "a")`; `(1,1,2, "BOB", "SMITH", "BC", 1000, −50, 1300, 2, 1, "2 1 1 1 1 300 hist")`; `(1,2,1)` deleted.
- HISTORY: `((1,1,1),1,1,0,1000,"init")`, `((1,1,2),1,1,0,1000,"init")`, `((1,1,3),1,1,0,1000,"init")`, `((2,1,1),1,2,0,1000,"init")`, `(null,2,1,0,1000,"init")`, `((1,1,1),1,1,110,500,"WH-ONE    NORTH")`, `((1,1,2),1,1,120,300,"WH-ONE    NORTH")`, each with multiplicity 1.
- ORDER `(1,1,2, 2, 0, 7, 1, 1)`; added `(1,1,3, 1, 100, null, 2, 0)`.
- NEW_ORDER `{(1,1,3)}`.
- ORDER_LINE `(1,1,2,1, 2, 1, 130, 5, 1250, "W1I2D1")`; added `(1,1,3,1, 2, 1, null, 4, 1000, "W1I2D1")` and `(1,1,3,2, 3, 2, null, 2, 1998, "W2I3D1")`.
- STOCK `(1,2, 99, 4, 1, 0, "ORIGINALz")`, `(2,3, 28, 2, 1, 1, "s")`.

Check of the final state [hand]: CC1 `4800 = 3800 + 1000`; CC2 `(1,1)`: `4 − 1 = 3 = max O = max NO`; CC3 `{3}`; CC4 `1 + 1 + 2 = 4` lines; CC5–CC7 hold (order 2: carrier 7, line delivered; order 3: null, null); CC10 customer 1: `0 − 1500 = −1500` (order 3 undelivered), customer 2: `1250 − 1300 = −50`, customer 3: `−1000`, customer `(2,1,1)`: `−1000`; CC12 `0, 1250, 0, 0`; K8 `99, 28` in range.
