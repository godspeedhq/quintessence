# C7-Show, independent re-grade: V4-C12 on template T7 under candidate C-7.1 (Δ7-1, dense `seq(1)` charge)

| Item | Value |
|---|---|
| Task | C-7.1 §0.4 item 1 and §3 row C7-Show. PROTOCOL Stage C and Stage E (F2): a provisional addition must be shown before the freeze. P2-decisions OPEN-4: the grader must have drafted none of the candidate |
| Candidate | `foundations/candidates/C-7.1.md`, draft 2 (not frozen). Only Δ7-1 touches cost. `Dense` means the positions are a permutation of `1..n`, and the decoder is `seq(1)` |
| Case | Challenge 12, `validation/disclosed/withheld/challenges-v4.md` lines 1003–1101, with the general acceptance criteria and the self-check |
| Template graded | **T7₁** = T7 of `validation/results/C7-show/V4-C12.md` (cited as **CS1**, §2: R4's template plus Δa, Δb and Δc), with the adjustment the brief requires (§1). R4 = `validation/results/round4/V4-C12.md` |
| Grader | Built nothing graded here, drafted no part of C-7 or C-7.1, and built no round-4 case. Builder and grader are separate (PROTOCOL Stage D step 1). Per G-2, I do not change the template. Better designs are recorded as "fix argued" |
| Lean | `formal/lean/Quintessence/C7/Show/C12Seq1.lean` (new file): leancheck **errors=0, peak 258 MB, 3 s, not killed**. SHA-256 `58be9fe8…a708282fc4b17`. A grep finds no `sorry`, `admit`, `native_decide` or `axiom` |
| Not done | No file was changed apart from the two new ones. Nothing was committed or pushed. The sealed repository was not read, listed or hashed |

Labels: [MC] machine-checked in `C12Seq1.lean`. [IA] informal argument. [Text] a cited line. [R4] or [CS1] carried, with that result's status.

---

## 0. Headline

**Governing grade (strict, G-2 and G-13): Not accommodated (construction failure)** on T7₁ as presented. The failure is one correctness defect, in `scale`'s witness check (§2.1). It is not a cost defect, and it has nothing to do with Δ7-1. A one-line fix is argued. With that fix the grade would be **Accommodated (informal)**: every bound, B4 included, is met under C-7.1 and missed by B4 alone under C-6 v1.

**Δ7-1 not shown.** Reasons:

1. F2 (ii) needs a construction graded under G-2 that moves the verdict. On T7₁ as presented, the verdict does not reach "Accommodated". G-2 says a fix argued does not change the grade.
2. The cause is the conflict between T7's position-head invariant `Inv-Pos: Pos = {0..n−1}` (CS1 §2 Δb, an equality) and R4's `scale` guard. That guard checks the product limb columns "by a `¬∃ j` violation test over `Pos`" (R4 line 45). Columns with `j` outside `Pos` are never checked. Any adjustment to 1-based counting keeps this conflict: `Pos = {1..n}` or `{0..n}`.
3. Nothing found here counts against Δ7-1 itself. The decoder side holds [MC], Δc is sound, and B4 is O(n) uniformly in digits [IA]. If a builder (not this grader) re-presents T7 with the Pos fix of §2.1, I expect Δ7-1 to be shown. That re-presentation is a single re-check of §2.1, because §§3–4 carry over unchanged apart from O(L) extra `Pos` facts per `insert`, which fit inside B1.

---

## 1. The C-7.1 adjustment (as briefed)

- **Δa₁.** `Ans = {(i, id) : Walk(e₀, 1) reaches (id, i)}`. The edge is `Next(e, e′) ∧ i′ = i + 1 ∧ Pos(i′)`, the start `(e₀, 1)` is ground, and the answer is decoded by `seq(1)`.
- **Δb₁.** The head must contain `{2..n}`. T7's `{0..n−1}` lacks `n`, so with a counter from 1 it **drops the last id**: `walkIds rateNx 3 10 1 3 = [3, 1, 4]` [MC]. I adopt the most charitable minimal adjustment that keeps every T7 fact: `Pos(0)` installed, and `insert` adds `Pos(n+1)`. So `Pos = {0..n}`, an O(1) cost.
- `Next`, `RNx`, `RFirst` and the due-tree successor are as in CS1 Δa and Δc.

**Density, completeness and charge** [MC]:

| Theorem | What it shows |
|---|---|
| `walk1_eq_numberFrom` | the answer is `numberFrom 1 ids` |
| `dense_numberFrom_one`, `dense_walk_one` | `Dense(1, Ans)` holds for **every** chain, fuel and head size N. So a head larger than n cannot break density, which matters for the fix in §2.1 |
| `runQ_numberFrom_one` | `seq(1)` returns exactly the visited ids, in visit order |
| `decCharge71_walk`, `decCharge71_walk_linear` | the charge is `‖Ans‖_u + n + 1 ≤ 2‖Ans‖_u + 1` |
| `not_dense71_numberFrom_zero` | CS1's 0-based answer is **not** dense under C-7.1, so CS1's MC lemmas do not transfer and had to be redone |
| Example run (`decide`) | steps 5–6 give `[3, 1, 4, 2]` and `[1, 2, 4, 3]`. The charge is 17 against the frozen 25 (u = 64). It is unchanged with N = 9 |

Completeness on the template (the walk reaches all n entries because `RNx` is the full successor relation and `Pos ⊇ {2..n}`) is [IA]. The general Lean lemma is per step only (`walkIds_complete_step`).

---

## 2. Findings

### 2.1 New defect: `Pos` is too small for `scale`'s column check (G-2: graded as presented)

R4's `scale` lets the witness supply the product limbs and carries. It checks each column `Σ a_i·r_{i′} + carry_j = p_j + 10⁴·carry_{j+1}` "by a `¬∃ j` violation test over `Pos`" (R4 line 45).

- The product has up to L + 2 columns, where L is the rate's limb count.
- Under T7 (`Pos = {0..n−1}`) and T7₁ (`{0..n}`), columns `j > max Pos` are **unchecked** whenever L + 2 > n + 1.
- R4 never fixed the range of `Pos`. Read charitably, its own grade stands. T7 fixed the range by an equality invariant.

**Concrete counterexample** (n = 1):

1. `insert(1, '2005-04-02 12:00:00-07', '1.00', '100000000')`. The amount is 100 cents and the rate limbs are `[0, 0, 1]`.
2. `scale(1)`. In S, 1.00 × 100000000 = 100000000.00, which gives **`NumericFieldOverflow`** (line 1039).
3. In T7₁, `Pos = {0, 1}`. A witness `p = (0, 0, 0)` with zero carries passes columns 0 and 1, and column 2 is never tested.
4. The template stores amount 0.00 with no error.

This breaks criterion 1 (errors), I1 and obligation 3. FS-14 correctness is quantified over **every admitted witness** (C-4.12 MC-T11 text: "with any admitted witnesses"), so the χ regime does not rescue it. If R4's overflow test ("any nonzero digit above the 7-digit range", line 45) also ranges over `Pos`, then even the honest witness passes, and the χ = coop run is wrong too. R4 leaves that domain unspecified.

**Fix argued (not graded, G-2).** Keep `Pos ⊇ {0..max(n, K)}`, where K is the largest product column of any stored rate (L_max + 2). `insert` adds the missing `Pos` facts:

- cost O(L_new) facts, inside B1's "arithmetic O(digits)" (line 1067);
- no witness;
- `wbits_H` O(L) against R's O(digits) row write;
- density unaffected (`dense_walk_one`, any N [MC]), because the walk is bounded by the chain, not by `Pos`. Equivalently, use a separate column head.

Under this fix every row of §3 is unchanged.

### 2.2 Question 1: Δc (successor chain `RNx`, neighbour splice, O(L) guard, rate tree dropped)

**Correctness** [IA]. ρ = (rate, id) is a strict total order:

- NaN is the maximum and equals itself; −∞ < finite < +∞ < NaN;
- equal values such as 1.00 and 1 are separated by id.

So each new row has exactly one gap (p, s). The guard checks:

- `RNx(p, s)`, or the right `RFirst`/`RLast` or empty-chain fact;
- `ρ(p) < ρ(id) < ρ(s)`.

That check is necessary and sufficient for the spliced relation to be the successor relation on rows ∪ {id}.

| Property | Argument |
|---|---|
| `Inv-RNx` | Holds by induction. The row set changes only on a successful `insert` (the challenge has no delete). `shift`, `scale` and `setTimeZone` never change a rate |
| Error paths | `UniqueViolation` and `NumericFieldOverflow` fire before the splice, which applies only on success. A wrong neighbour witness is rejected and changes nothing (I5). Every successful insert has an admissible witness |
| Example run | The chain 3 → 1 → 4 → 2 matches line 1093 |

**Bounds.**

- **`insert` = O(log n + ℓ + L)** (due tree, `DT` and date tree [R4]; lexing O(ℓ); splice: 3 probes plus 2 rate comparisons).
- Each comparison is O(L_p + L_id + L_s). Limbs are stored "as given" (R4 choice 2, I3), so trailing zeros count. Comparing 1.5 with 1.5000…0 scans the zero tail of the stored neighbour, which is O(digits of the operands).
- That is within line 1067 read as "arithmetic is O(digits of its operands)". The reading is supported by the text: `scale` has no numeric argument, so "digits" must include stored operands (G-13, every reading implies it).
- No other parameter enters: not n, not m, not |Z|, not c.
- A6-w: 2 ids, O(1) words.
- The search for the neighbours sits with the witness producer, as in every witnessed construction under C-6 (X-ORD §2.5 precedent). It is not a Δc-specific gap.

**Dropping the rate B+-tree** breaks no operation or observer:

- In R4 the tree was read only by the `insert` descent and the `orderByRate` walk (R4 lines 44, 51).
- `eq` and the comparisons read the `RL` limbs directly. `show` reads `RateTxt`. No observer takes a rate range.
- The phrase "with B-tree indexes on `due` and `rate`" (line 1065) describes the reference's configuration. It does not require the construction to have a B-tree (criterion 6: bounds are restated in the construction's own vocabulary).

**Verdict on Δc: correct, and within every bound uniformly** (G-5 parameters as in (a) below).

### 2.3 Question 2: R4's `orderByRate` walk is Θ(n·L). **Verified**

- R4's rate tree has `Child`, separators, `NLeaf` and counts per X-ORD §2 (R4 line 40). X-ORD's leaves are `LeafOf(pg, n)`, with **no order among the entries of one leaf** (X-ORD RESULT §2.1). So `Next` inside a leaf, and the first entry of the next leaf, need key comparisons.
- R4's rate comparison is a lexicographic TC over limbs that stops at the first difference (R4 line 48). For rates sharing an (L−1)-limb prefix, every comparison costs Θ(L), and every walk step makes at least one.
- Bounds: **Ω(n·L)**, and O(n·c²·L) above. With the template's fixed fanout c, that is **Θ(n·L)**.
- Such rates are legal: `rate numeric` is unconstrained (line 1028). Digits are a named cost parameter (line 1067) and are not named in `orderBy* O(n)` (line 1065). So under G-5 the bound misses ("presupposes constant digits").
- The due tree is unaffected, because its keys are two `Int` cells.
- **Qualification.** This holds for R4 *as presented* (G-2). A leaf with stored slot order would avoid it, but R4 presents none.

### 2.4 Question 3: "TimeZone is session state". **Supported** (G-13)

- Line 1032 lists `TimeZone` in State. Line 1040 gives `setTimeZone(tz)`.
- The observers have no arguments (lines 1043–1046). Line 1037 says "in the session `TimeZone`". I2 (line 1051) speaks of *changing* `TimeZone`. Example step 8 changes it by `setTimeZone`.
- Line 1028's "Session `TimeZone` is a parameter of the observers" says which session setting the observers depend on. An explicit-argument reading would contradict the stated signatures and State. So every reading the text allows treats it as session state, and the reading is supported.
- Materialising per-zone data moves work into `setTimeZone`, which is unbounded (line 1040 states no bound). This does not exploit an abstraction (criterion 13), because no bound is bypassed.
- Sensitivity recorded (not headline): under an argument reading, B5 misses (C-6 L-115).

---

## 3. Cost of every bound under C-7.1 (T7₁; χ = coop; at χ = nc the positive grades are [IA] per C-6 R-6 and C-4.12 L-96, unvalidated)

Notation: n rows, m dates, L limbs of the longest rate involved, ℓ argument text length, c the fanout (a template constant), u the word size.

| Id | Bound (line) | T7₁ cost | R | Status |
|---|---|---|---|---|
| B1 | insert O(log n) (1065) | O(c·log n) due tree + O(log n) `DT` and date tree + O(ℓ) lexing + O(L) splice + O(1) `Pos`/`Cnt` | O(log n) descents with O(digits) comparisons, O(ℓ) `numeric_in` | met [IA]. With the §2.1 fix: + O(L), still met |
| B2 | shift O(log n) | O(1) witnessed calendar + O(c·log n) tree move + O(log n) `ShowDue`/`LD`/`DT` [R4] | O(log n) | met [IA] |
| B3 | scale O(log n) | O(L) column check + O(1) `Spl` + O(log m) `DT` [R4] | O(log n + digits) | cost met [IA]. **Correctness of the guard fails (§2.1)** |
| B4 | `orderBy*` O(n) (1065) | walk: n reached pairs × O(1) edge for rate (`RNx`, `i+1`, `Pos`); O(c²) `Int` comparisons plus O(c·log n) for `e₀` for due. Decoder C-7.1: `‖Ans‖_u + n + 1` = 3n + n + 1 = **4n + 1** [MC charge; 3 cells per tuple as CS1] | Θ(n) index walk | **met** [IA walk; MC decoder]. Uniform in L |
| B5 | `dailyTotals` O(n) (1066) | O(m) read of `DT`, decoder `set` (charge equal on C-6 and C-7.1: `C71.decCharge7_eq_of_seqFree`, as reported) | O(n) | met [IA; R4] |
| B6 | one date range O(log n + m) | date-tree descent + leaf walk [R4] | O(log n + m) | met [IA] |
| B7 | arithmetic O(digits), representation stated, no floats (1067) | `Int` cents; base-10⁴ limbs; every rate operation linear in its operands' limbs; no decimal → binary conversion; Β₅ has no floats | — | met [IA; R4] |

Space: O(n·(L + ℓ)) rows and renderings, O(n) for `RNx`, `Pos` and the due tree, O(m) for `DT`. R has rows plus two indexes. `space_H ≤ c·space_R` [IA]. With the fix, `Pos` is O(n + L_max), still within.

---

## 4. Grading checklist (PROTOCOL Stage D step 2)

**(a) Parameters (G-5).** n; m; digits (L, rates unconstrained; amounts ≤ 7 digits); ℓ; the zone set Z and its yearly transitions (one template per Z, R4 line 6; the tz database is abstracted, line 1099); u. The fanout c is a template constant, and the challenge names no fanout or device.

| Bound | Constant independent of every unnamed parameter? |
|---|---|
| B1 | yes: L and ℓ fall under "arithmetic O(digits)" (1067). Comparisons are charged by operand digits, a supported reading (§2.2) |
| B2 | yes |
| B3 | yes (cost) |
| B4 | **yes on T7₁**: the edge is O(1) or O(c²), independent of L, ℓ, m and Z. **No on R4's rate tree with the output change alone** (Θ(n·L), §2.3) |
| B5 | yes: reads `DT`, independent of Z |
| B6 | yes |
| B7 | yes |

**(b) Ordered outputs.**

| Output | Decoder and charge stated? | Charge in the bound's check? | Set-valued to dodge an ordering charge? |
|---|---|---|---|
| `orderByDue()` | yes: `seq(1)`, `‖Ans‖_u + n + 1` since `Dense(1, Ans)` [MC `decCharge71_walk`] | yes (B4) | no |
| `orderByRate()` | yes: same | yes (B4) | no |

The other observers are set-valued, and their clients need no order (1043, 1046). Not applicable.

**(c) Memory-resident state.** Not applicable for B1–B7. No bound is graded on a device-read count. The challenge has no device, and durability is out of scope (1062).

**(d) Expressible (G-1, G-10, G-11).**

| Bound | Over a quantity the construction defines? | G-1 exception used? | Expected-cost bound? | G-11: device-I/O bound met only by an S-level count? |
|---|---|---|---|---|
| B1–B3, B5–B7 | yes: FS-12.9 work grades | no | not applicable (worst case) | not applicable (no I/O bound; 1062) |
| B4 | yes: FS-12.9 `obs_H` including the C-7.1 decoder charge | no | not applicable | not applicable |

**(e) Presented template (G-2).**

| Bound | Graded template = presented one? | Every "fix argued" listed? | Rows on a disputed reading marked? |
|---|---|---|---|
| B1 | yes: T7₁ (T7 as presented in CS1 §2 plus the briefed adjustment) | yes: §2.1 (Pos range) | conditional on "comparisons cost O(digits of operands)", which is supported (§2.2) |
| B2 | yes | yes (none) | no row rests on a disputed reading |
| B3 | yes. **Correctness defect, §2.1** | yes: §2.1 | no row rests on a disputed reading |
| B4 | yes. Δc was built by CS1's grader, and is checked here independently (§2.2) | yes (none for B4) | conditional on "O(n) uniform in digits" (strict, adopted). Under the lenient reading, R4's tree walk would also do |
| B5, B6 | yes | yes (none) | conditional on TimeZone as session state, which is supported (§2.4) |
| B7 | yes | yes (none) | no row rests on a disputed reading |

**(f) Space (G-12).**

| Bound | Space inequality holds? | G-1(b) restatement used instead? |
|---|---|---|
| B1–B7 | yes [IA] (§3) | no (not applicable) |

**(g) Cooperation regime.** Is the regime stated for each grade? **Yes**, for B1–B7: χ = coop. The nc positive grades are [IA] and unvalidated (C-4.12 L-96). The §2.1 defect is independent of χ.

**(h) False required items (G-9).** Not applicable: none was found false. I re-read I1–I5 and obligations 1–6 against the example and the self-check, which covers rounding, the shifts, scaling, both orders and both totals. Did the self-check cover the items? Yes.

**(i) Strict headline (G-13).**

| Choice | Supported by the text? | Headline |
|---|---|---|
| R4-1: witnessed lexing | forced by A3; line 1099 abstracts statement parsing only | — |
| R4-2: base-10⁴ limbs | yes: line 1067 asks for a representation | — |
| R4-3: TimeZone is session state | **yes** (§2.4: lines 1032, 1037, 1040, 1043–1046, 1051) | sensitivity: under an argument reading B5 misses |
| R4-4: ties broken by id | silent (1044) | grade-neutral |
| R4-5: 0·±∞ = NaN | **no** (1039) | strict alternative `NumericFieldOverflow`: grade-neutral (one O(1) guard) |
| R4-6: nonexistent or ambiguous local times | abstracted (1099) | — |
| `orderBy*` O(n) uniform in digits | the strict reading, adopted as headline (G-5) | lenient: digits constant |
| Arithmetic digits = operands' digits | yes (§2.2) | — |
| "With B-tree indexes" describes R, not a required structure | yes: no observer needs a rate range, and criterion 6 asks for the construction's own vocabulary | grade-neutral |

**(j) Previous candidate.** Would the case grade the same on frozen C-6 v1?

- **Yes** for the strict headline. T7₁'s `scale` defect is candidate-independent, so the grade is Not accommodated (construction failure) on both.
- **No** with the §2.1 fix. On C-6 v1 the B4 decoder is `4n + n·⌈log₂(n+1)⌉ + 1`, so the grade is log n and the case is Accommodated at unacceptable cost. On C-7.1 it is Accommodated (informal). The **only** difference is Δ7-1. Every other row has a `seq`-free decoder or no decoder (`C71.gradeCoop7_of_gradeCoop6`, `…_eq_of_seqFree`, as reported).

---

## 5. Decision line

**Δ7-1 not shown.**

- **Reason.** The construction offered to show it (T7, adjusted to C-7.1) fails criterion 1 in `scale` on a concrete run (§2.1), so it does not move the verdict at the level required (F2 (ii), G-2). The defect comes from T7's `Pos = {0..n−1}` invariant meeting R4's `scale` guard. It is not caused by Δ7-1.
- **Evidence for Δ7-1 (all else holds).**
  - Dense `1..n` answers, the exact `seq(1)` output and the 4n + 1 charge [MC].
  - Δc correct and within every bound uniformly in L [IA].
  - R4's latent Θ(n·L) rate walk confirmed, so Δc is needed [IA].
  - The TimeZone reading is supported.
  - With the fix, B4 is the only row that differs between C-6 v1 and C-7.1.
- **What would show it.** A builder re-presents T7 with `Pos ⊇ {0..max(n, L_max + 2)}` (or a separate column head) maintained by `insert`. A grader who built none of it re-checks §2.1 and confirms that §§3–4 are unchanged. C-7.1 §3 then decides between that and withdrawal.

## 6. Caveats

1. **Machine-checked scope.** Only the decoder side is [MC]. The E₅ cost of the walk, the `RNx` maintenance, the template-to-abstract-walk correspondence and the RAM cost of the `Dense` pass (OBL-7.6) are [IA]. `#print axioms` was not run, because leancheck prints errors only.
2. **Regression evidence only.** V4-C12 is disclosed, so this is regression evidence (Stage E), not independent validation.
3. **Isolation.** Prior knowledge of PostgreSQL was not removed. X-ORD is program-level, not kernel-checked.
4. **Severity of §2.1.** I grade it strictly, as G-2 requires. A reader who takes R4's unspecified `Pos` to override T7's explicit equality would instead grade **Accommodated (informal) with Δ7-1 shown**. That reading contradicts CS1 §2 Δb's stated invariant, so it is not the headline.
