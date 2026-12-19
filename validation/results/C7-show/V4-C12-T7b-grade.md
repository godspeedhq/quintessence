# C7-Show, final grade: template T7b for V4-C12 under candidate C-7.1

| Item | Value |
|---|---|
| Task | The final C7-Show attempt (C-7.1 §0.4 item 1, §3 row C7-Show; PROTOCOL Stage E, F2; P2-decisions OPEN-4). This grade decides whether Δ7-1 is shown or withdrawn |
| Graded | `validation/results/C7-show/V4-C12-T7b.md` (commit `370412c`, cited as **T7b**), presented by its builder. The Lean file is `formal/lean/Quintessence/C7/Show/C12ColDom.lean` |
| Earlier files | R4 = `validation/results/round4/V4-C12.md`. CS1 = `…/C7-show/V4-C12.md`. IG = `…/C7-show/V4-C12-independent.md` (my earlier grade of T7) |
| Grader | Built no part of T7b, T7 or any round-4 case, and drafted no part of C-7 or C-7.1. I graded T7 earlier (IG). The builder's T7b fixes the defect I found there. I do not change the template (G-2) |
| Lean re-run | `C12ColDom.lean` under `formal/lean/.leanlock`, `-CapMB 4000`: **errors=0, peak 228 MB, 3 s, not killed**. SHA-256 `3b99335e…fa1448b0`, matching the builder's figure. A grep finds no `sorry`, `admit`, `native_decide` or `axiom`. The output side is my `C12Seq1.lean` (IG, errors=0) |
| Source check | One public fetch, of the challenge's cited page `datatype-numeric.html`. Its §8.1 introduction says "The syntax of constants for the numeric types is described in Section 4.1.2". Nothing private was sent |
| Not done | Only this file was written. Nothing was committed or pushed. The sealed repository was not read, listed or hashed |

Labels: [MC] machine-checked (file named), [IA] informal argument, [Text] cited line.

---

## 0. Headline

**Governing grade (strict, G-2 and G-13): Not accommodated (construction failure)** on T7b as presented.

Two of T7b's interpretation choices are **not supported** by the challenge text, and each strict reading defeats the case for a reason that has nothing to do with Δ7-1:

| Choice | Strict reading | Effect on T7b as presented |
|---|---|---|
| **I-7, the narrow literal grammar** (§2) | the inputs are PostgreSQL's input language | T7b rejects literals that PostgreSQL accepts, for example `insert(5, …, '1.00', '1e5')` and timestamps written with a zone name, which the cited §8.5 page documents. It returns `InvalidTextRepresentation` where S inserts the row. This fails criteria 1 and 11. The fix is argued, and it is not a foundation limit |
| **I-1, texts passed as `Seq(Int)` character codes** (§1) | the text arguments are of sort `Str` | **A6-w fails at B1 for every construction on C-6 or C-7.1**, by a factor of Θ(w_H). That puts the case at unacceptable cost for a **foundation** reason that has no limitation row of its own |

**Lenient sensitivity** (I-1 and I-7 accepted): **Accommodated (informal)**. Every bound is met under C-7.1 (§4). On C-6 v1 the case is at unacceptable cost, and B4 alone makes the difference. **On that reading alone, Δ7-1 would be shown.**

So the strict headline **does not move** the verdict from C-6 v1 to C-7.1. Under I-1, no template can move it.

---

## 1. Reading I-1: texts as character-code sequences

**Is the reading faithful?**

- *Information:* yes. A `Seq(Int)` of codes carries a text injectively, and invalid codes are caught by `InvalidTextRepresentation`. Nothing is opaque (criterion 7).
- *Cost-relevant interface:* no.
  - A `Str` of ℓ characters is `1 + ⌊8ℓ/u⌋` cells (C-4.12 FS-1.4, line 710).
  - An M-in `Seq(Int)` of the same text is about 3ℓ cells (one tuple `(i, code)` per character).
  - So I-1 multiplies the argument's size by Θ(u). That raises FS-12.9's input allowance and the A6-w budget `c·(cells(ā) + wlive_R + 1)` (C-4.12 line 1349) by the same factor.
  - The builder says this is what makes witness-free lexing fit (T7b §9.2 F-3).

**Is the reading supported (G-13)?** **No.**

- No sentence of the challenge states it. The texts are `due_text`, `amount_text` and `rate_text` (line 1035).
- Line 1067 asks how *decimal digits* are represented and costed. That concerns the stored and arithmetic representation, as R4 choice 2 read it, not the sort of the argument.
- Line 1099 abstracts SQL statement parsing, not the literal's type.
- The readings the text allows include C-6's own text sort, `Str`, which R4, CS1 and T7 all used. So not every allowed reading implies I-1.
- The strict reading is therefore `Str`.

**Under `Str`: does every construction fail?** **Yes** [IA]. I confirm the builder's F-3:

1. Β₅ cannot read the characters of a `Str`: there is no substring, no `Str → Int` and no `Int → Str` (C-5.6 L-12). An observer has no witness (C-5.6 L-105).
2. `insert` must lex. Its overflow error depends on the digits (line 1036), and so does the order splice.
3. The only route is a witness that splits the text into pieces, each interpreted through a **static** table. Static tables have constant size, so the pieces have bounded length b, and the witness is at least ℓ/b cells.
4. The budget is `c·(1 + 8ℓ/u + wlive_R + 1)`. R writes the row and index entries, which is Θ(ℓ/u) words, so the budget is Θ(ℓ/u).
5. Here u = w_H = c_w·w_ρ, and w_ρ ≥ log₂ T_R grows with the run (FS-12.3; C-4.12 L-14). So for every fixed c, a long enough run followed by one long literal violates A6-w.
6. G-5 rules out one template per word size, because u is not fixed for an instance's life.

The case is then at unacceptable cost at B1 (insert), whatever Δ7-1 does.

**Is it recorded as a limitation?**

- **The ingredients are recorded:**
  - C-5.6 L-12: no substring, no `Str → Int`;
  - C-4.12 L-27: the witness cap is linear in the packed argument size;
  - C-5.6 L-105: observers have no witness;
  - C-4.12 L-14: w_ρ grows with T_R.
- **The consequence is not.** No row of C-4.12, C-5.6, C-6 or C-7.1 says that an operation which must read a `Str` argument character by character exceeds A6-w by Θ(w_H). C-4.12 L-12's "with witnesses … not within A6-w [Hyp]" concerns Β₀ `append`, not lexing.
- I agree with the builder: this is a **possible defect in the frozen text, for Stage E**.

---

## 2. Reading I-7: the accepted literal grammars

**Is the reading supported (G-13)?** **No.**

- The challenge cites no input grammar, and no sentence restricts it.
- The cited page itself defers to PostgreSQL's constant syntax: §8.1 points to §4.1.2, which includes exponent forms such as `1.925e-3` [Text, fetched].
- The cited §8.5 page documents timestamptz input forms with a zone name, for example `… America/New_York`.
- Criterion 11 requires that behaviour attributed to the real system not be altered. A restricted grammar is one reading, not one implied by every reading.

**Strict reading: PostgreSQL's input language.** T7b as presented maps `'1e5'`, and an ISO timestamp with a zone-name suffix, to `InvalidTextRepresentation`, where S inserts the row. That is a criterion-1 failure on a documented input.

**Is it fixable within the bounds?** **Yes**, so this is a construction failure, not a foundation limit [IA]:

- **Timestamp forms:** a larger constant-size DFA, plus a `TrY` lookup by zone name, O(ℓ).
- **Exponent forms:** the value is stored as aligned, stripped limbs with a weight (I-2), O(ℓ). Only the canonical text `RTxt` (line 1043, "rate text as stored") grows with the value's digit count V. For example, `1e100000` renders as 100001 characters.
  - Materialising `RTxt`, or a doubling table of zero strings, costs O(V) facts or O(V/u) cells at `insert`.
  - The cited page defines a numeric's precision as "the total count of significant digits in the whole number, that is, the number of digits to both sides of the decimal point". So V is the value's "digits", and O(V) is within "arithmetic O(digits)" (line 1067) under the **source's own definition**.
  - The builder's F-7 "missed" branch rests on reading "digits" as text length, which no sentence supports.

Recorded as **fix argued** (G-2). It does not change the grade.

---

## 3. The builder's new findings on round 4 (task item 3)

| # | Finding | Verdict | Basis | T7b's fix holds? |
|---|---|---|---|---|
| F-1 | R4's witnessed product breaks A6-w | **Confirmed** | FS-12.5 counts only blocks live at the boundary, plus 1 per freed block (C-4.12 lines 1259–1264). `mul_var`'s temporary is freed within the step, so it adds 1, not O(L). Whether R updates in place (O(1)) or writes a new MVCC tuple (Θ(L/u) words), the witness of Θ(L) cells exceeds the budget by Θ(u) | yes: `scale` is witness-free (§4.3), so A6-w is trivial |
| F-2 | R4's "`¬∃ j` over `Pos`" enumerates `Pos` | **Confirmed** | `Pos` is the binder, so E₀ enumerates it. That is O(\|Pos\|) ≥ O(n) per `scale` once `Pos ⊇ {1..n}` (as in T7), against O(log n) | yes: `Pos` is only **probed**, at j′ ≤ K (T7b §7 #2). `colDom_le`, `colDom_ge` and `colDom_complete` [MC, re-run] |
| F-3 | A `Str` lexing witness breaks A6-w | **Confirmed** (§1) | as §1 | T7b "fixes" it only by I-1, which is not supported. Under the strict reading it is not fixable (foundation) |
| F-4 | LET-CAT lexing and rendering cost Θ(ℓ log ℓ) | **Confirmed** | Fix 55 adds `(\|P\| + Σ cells)·⌈log₂(\|P\|+1)⌉` (C-5.6 line 1071). R4's O(length) claim was wrong, and B1 then misses uniformly in ℓ (G-5) | yes, given I-1: DFA run by TC, O(ℓ). LET-CAT appears only in `show`, which has no bound |
| F-5 | No outcome for invalid text | **Confirmed** | FS-13 requires outcomes on all of `Arg_o` (C-5.6 L-112). R4's S was silent | yes. The label is PostgreSQL's own 22P02, so it agrees with the cited system. But the grammar it guards is too narrow (§2) |

**IG's `Pos` defect is fixed.**

- `Inv-Pos` gives `Pos = {1..max(8, n, ℓ_max)}`.
- K = L + 2 ≤ ⌈ℓ_r/4⌉ + 3 ≤ max(8, ℓ_r), checked for ℓ_r ≤ 8 and ℓ_r ≥ 9.
- So the column pass reaches exactly 1..K [MC `colDom_complete`]. IG's counterexample is rejected (`decide`, re-run).
- A larger head does not break density: `dense_walk_one` holds for any N (IG, [MC]).

---

## 4. Cost of every bound under C-7.1 on T7b (χ = coop; at χ = nc the positive grades are [IA] and unvalidated, C-4.12 L-96)

These costs hold on the lenient readings (I-1, I-7). Under the strict readings, see §0.

| Id | Bound (line) | T7b cost | Status |
|---|---|---|---|
| B1 | insert O(log n) (1065) | O(ℓ) DFA runs and chunk TCs + O(L) splice comparisons + O(c·log n) due tree + O(log n) date tree + O(ℓ_r) `Pos` growth. The witness is O(1) cells (2 ids, calendar quotients, one `TrY` row) | met [IA] (lenient). **Strict I-1: A6-w fails. Strict I-7: wrong outcome** |
| B2 | shift O(log n) | O(1) witnessed calendar + O(c·log n) tree move + O(log n) views | met [IA] |
| B3 | scale O(log n) | case split O(1). Column pass over K = L + 2 columns, each O(1): at most 302 static-table probes, `RL` probes at computed k, and a `Car` probe. Read-off O(1). Delta O(log m). **O(L), no witness** | met [IA], uniform in digits (§5) |
| B4 | `orderBy*` O(n) | walk: n pairs × O(1) edge (rate) or O(c²) edge (due), + O(c·log n) for e₀. Decoder `seq(1)`, `Dense(1, Ans)`, charge `‖Ans‖_u + n + 1` = 4n + 1 [MC IG `decCharge71_walk`] | met [IA walk; MC decoder] |
| B5 | `dailyTotals` O(n) | O(m) read of `DT`, decoder `set` | met [IA] |
| B6 | one date range O(log n + m) | descent + leaf walk | met [IA] |
| B7 | arithmetic O(digits), representation stated, no floats | `Int` cents; aligned, stripped base-10⁴ limbs; comparison O(min(L_a, L_b) + 1); pass O(L); no floats in Β₅ | met [IA] |

Space: rows, texts and limbs O(n·ℓ); `Pos` O(max(n, ℓ_max)); `RNx` and the due tree O(n); `DT` O(m). Against R's rows plus two indexes, `space_H ≤ c·space_R` [IA]. `wbits` for insert is O(ℓ + log n) against R's O(ℓ/u + log n)-word row and index writes. That is within under I-1's cell counting. Under `Str` it is the same Θ(u) issue as A6-w.

`setTimeZone` (Θ(n) work, Θ(n) witness) and `show` (O(ℓ log ℓ)) have no stated bound. Nothing is claimed for them, consistently with R4, CS1 and IG.

---

## 5. Task item 4: the witness-free `scale`, uniformly in digits

- **Cases first.** If e_hi ≥ 2 (overflow) or e_hi ≤ −3 (result 0), the operation ends in O(1).
- **Otherwise the pass runs.** It processes K = L + 2 columns, and L ≤ ⌈ℓ/4⌉ + 1, where L is the rate's stored (stripped) limbs.
- **Every low column is needed.** Their carries reach the rounding limb, so the work is Θ(L) in the worst case. PostgreSQL's `mul_var` is Θ(L) too, at 2 amount limbs.
- **Each column is O(1).** x_j < 2·10⁸ + 2·10⁴, so the quotient is below 20004. The quotient search covers at most 302 constant-table rows, and every computed term is one or two cells.
- **Uniform in every parameter.** The constant is independent of n, m, ℓ, |Z| and u. Under line 1067 (arithmetic is O(operands' digits)) the work is **O(L)**, which is within "scale O(log n), arithmetic O(digits)" uniformly (G-5).
- **Rounding is correct.** "Round up iff p_{j₀−1} ≥ 5000" is exact for ties away from zero: the fraction of a cent is at least ½ iff its top base-10⁴ limb is at least 5000. Overflow is tested on the reached columns of weight ≥ 2 plus the carry out of K, after rounding (obligation 1).
- **No witness**, so A6-w holds trivially and IG's attack has nothing to forge.

---

## 6. Grading checklist (PROTOCOL Stage D step 2)

**(a) Parameters (G-5).** n; m; digits (L, ℓ, the value precision V); the zone set Z with its yearly transitions (one template per Z); u = w_H (not fixed for an instance's life: FS-12.3). The fanout c and the static tables are template constants.

| Bound | Constant independent of every unnamed parameter? |
|---|---|
| B1 | lenient: yes. **Strict I-1: no.** The A6-w constant would have to grow with u ("presupposes constant u") |
| B2 | yes |
| B3 | yes (§5) |
| B4 | yes |
| B5 | yes |
| B6 | yes |
| B7 | yes |

**(b) Ordered outputs.**

| Output | Decoder and charge stated? | Charge in the check? | Made set-valued to dodge? |
|---|---|---|---|
| `orderByDue()` | yes: `seq(1)`, 4n + 1 (T7b §5) | yes (B4) | no |
| `orderByRate()` | yes: same | yes (B4) | no |

The other observers are set-valued or `single`, and their clients need no order (lines 1043, 1046, 1047). Not applicable.

**(c) Memory-resident state.** Not applicable for B1–B7. No bound is graded on a device-read count, and the challenge has no device (line 1062).

**(d) Expressible (G-1, G-10, G-11).**

| Bound | Over a defined quantity? | G-1 exception used? | Expected-cost bound? | G-11: device-I/O bound met only by an S-level count? |
|---|---|---|---|---|
| B1–B3, B5–B7 | yes: FS-12.9 work grades | no | not applicable (worst case) | not applicable (no I/O bound; line 1062) |
| B4 | yes: `obs_H` with the C-7.1 decoder charge | no | not applicable | not applicable |

**(e) Presented template (G-2).**

| Bound | Graded = presented? | Every fix argued listed? | Disputed readings marked? |
|---|---|---|---|
| B1 | yes: T7b | yes: §2 (wider grammars) | yes: conditional on I-1 and I-7, both **not supported** (§1, §2) |
| B2 | yes | yes (none) | conditional on I-7 for `due_text` forms. The shift itself is unaffected |
| B3 | yes | yes (none) | no row rests on a disputed reading |
| B4 | yes | yes (none) | conditional on "O(n) uniform in digits", the strict reading, which is met |
| B5, B6 | yes | yes (none) | conditional on I-3 (session `TimeZone`), which is supported (IG §2.4: lines 1032, 1037, 1040, 1043–1046, 1051) |
| B7 | yes | yes (none) | I-2 is supported by line 1067 |

**(f) Space (G-12).**

| Bound | Space inequality holds? | G-1(b) used instead? |
|---|---|---|
| B1–B7 | yes [IA] (§4) | no (not applicable; the challenge states no space bound) |

**(g) Cooperation regime.** Is the regime stated for each grade? **Yes**, for B1–B7: χ = coop, with nc [IA] and unvalidated. The §1 failure holds under both regimes, because A6-w is per step.

**(h) False required items (G-9).** Not applicable: none was found false. I re-read I1–I5 and obligations 1–6 against the example and the self-check (lines 1245–1257). Did the self-check cover the items? Yes: rounding, the shifts, scaling, both orders and both totals.

**(i) Strict headline (G-13).**

| Choice | Supported? (line) | Headline and sensitivity |
|---|---|---|
| I-1 `Seq(Int)` texts | **no** (§1; 1035, 1067, 1099) | strict `Str`: A6-w fails at B1 for any construction (foundation) |
| I-2 aligned, stripped limbs, separate `dscale` | yes (1067; I3 kept through `dscale` and `RTxt`) | — |
| I-3 session `TimeZone` | yes | argument reading: B5 misses (L-115) |
| I-4 ties broken by id | silent (1044) | grade-neutral |
| I-5 0·±∞ = NaN | no (1039) | `NumericFieldOverflow`: grade-neutral |
| I-6 local-time gaps | abstracted (1099) | — |
| I-7 narrow grammar | **no** (§2; cited §8.1 → §4.1.2; §8.5 input forms) | strict: wrong outcome on documented inputs. Construction failure, fix argued |
| I-8 `eq` on values | yes (1047 "numeric equality"; 1092 `eq(rate(3), 1)`) | — |
| Error priority `UniqueViolation` before input errors | silent (1036). PostgreSQL coerces the input first | grade-neutral (O(1) reordering). Recorded |
| `orderBy*` uniform in digits | the strict reading, adopted | — |
| "digits" means value precision (for I-7's fix) | yes: the cited §8.1.2 definition of precision | — |

**(j) Previous candidate.** Would the case grade the same on frozen C-6 v1?

- **Yes**, for the strict headline. The I-7 failure is candidate-independent, so the grade is Not accommodated (construction failure) on both. With the I-7 fix and under strict I-1, it is unacceptable cost at B1 on both.
- **No**, on the lenient sensitivity: unacceptable cost on C-6 v1 (B4 decoder `4n + n⌈log₂(n+1)⌉ + 1`) against Accommodated (informal) on C-7.1. Δ7-1 is the only difference (`C71.gradeCoop7_of_gradeCoop6`, `…_eq_of_seqFree`, as reported).

---

## 7. Decision

On the strict headline, F2 (ii) is **not met**: T7b does not move the verdict at the level of the original verdict under G-2 and G-13.

- **The I-7 cause is a construction gap.** A wider grammar is fixable within the bounds, but G-2 does not count a fix argued, and this was the final attempt.
- **The I-1 cause is a foundation limit, independent of Δ7-1, and no limitation row records it** (§1).
  - It means V4-C12 cannot show Δ7-1 on **any** template under the strict reading.
  - It also qualifies F2 (i), "single cause": a second missing item, the reading of `Str` arguments within A6-w, would have to change too.
- **Nothing found counts against Δ7-1's charge itself.**
  - Dense `1..n` answers, the exact `seq(1)` output and the 4n + 1 charge are [MC].
  - On the lenient readings, B4 is the only row that differs between C-6 v1 and C-7.1.
- **Recommended for Stage E:**
  - a limitation row: reading a `Str` argument by character exceeds A6-w by Θ(w_H);
  - F-1 to F-5 recorded against round 4's C12 result (as findings; the result file is left as written).

Δ7-1 not shown
