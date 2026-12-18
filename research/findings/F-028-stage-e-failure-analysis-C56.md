# F-028: Stage E failure analysis of C-5.6 v1

- **Date:** 2026-12-18.
- **Subject:** frozen C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`, `FREEZE.md`; tag `freeze/C-5.6-v1`, commit 045c877). Not modified.
- **Independent evidence:** Stage D round 3, `validation/results/round3/SUMMARY.md` and the 20 files `V3-C1..V3-C12`, `V3-I1..V3-I8`, graded against `validation/disclosed/withheld/challenges-v3.md` ("General acceptance criteria" 1–9). The inventions were graded against the same criteria by analogy.
- **Regression evidence (not independent):** `validation/results/regression-C5/SUMMARY-round1.md`, `SUMMARY-round2.md` and their 30 case files.
- **Method and template:** F-027 (`research/findings/F-027-stage-e-failure-analysis.md`); `validation/PROTOCOL.md` Stage D (outcome categories) and Stage E (failure causes).
- **Status:** analysis. No Lean was run for this finding. Theorem names are cited as the result files report them; they were not re-checked here. The sealed repository was not read, listed or hashed.

**Labels.** [Def] Definition · [Assum] Assumption · [Hyp] Hypothesis · [Conj] Conjecture · [MC] Machine-checked theorem (as reported in the cited result file) · [IA] Informal argument · [Emp] Empirical observation · [Exp] Experimental result · [Eng] Engineering decision · [Disproven] Disproven claim · [Unres] Unresolved question.

---

## 1. The evidence and its limits

1. [Emp] **Only round 3 is independent evidence about C-5.6.** Its 20 cases were sealed on 2026-12-14, before the C-5.6 freeze, and disclosed after it (`SUMMARY.md`; hashes in `validation/commitments.md`). The 30 regression cases forced C-5.6's design (C-5.6 §0.3, §4), and every regression outcome matched the designer's expectation in C-5.6 §4 (`SUMMARY-round2.md` §1, "Match with C-5.6 §4's expectations"). So they show that C-5.6 does what it was built to do, and nothing more.
2. [Emp] **No case is Accommodated (machine-checked).** In every result, A0–A6 of FS-14 for the template are informal. What is machine-checked is the S-level model of the challenge (its obligations and example run), plus kernel evaluation of a few L₅ queries on the C5 model. The link "template ≡ S" is informal everywhere. On the C5 machine, `V3.C5.Run` was killed at 11.8 GB, `V3-I6`'s run timed out, and `V3-C7`/`V3-I1` did not attempt an L₅ run because of memory.
3. [Emp] **Cost claims are χ = coop only.** χ = nc is unencoded and unvalidated (C-4.12 L-96, carried by C-5.6 §7). The E₅ costs are [IA]: E₅ for let queries is not ported (C-5.6 §1.0F F-31), and several results read the TC row as "charged by path length" (V3-C7, V3-I1, V3-I4).
4. [Emp] **A record discrepancy that is not a defect.** V3-C1, V3-C3 and V3-C4 cite the frozen file's SHA-256 as `f6421904…a7883d`. The other results cite `31b3bc1d…cad72a`, the committed-blob hash in `commitments.md` line 29. I computed both hashes for this finding: `f6421904…` is the working-tree copy (CRLF line endings) of the same file, and `31b3bc1d…` is `git show HEAD:` of it. The content is the same.
5. [Emp] **Isolation caveat (as in every result).** The validating model's prior knowledge of the classical structures (C1–C12) was not removed.

## 2. Totals

| Outcome | C-4.12, rounds 1+2 (30, independent; F-027) | C-5.6, round 3 as graded (20, independent) | C-5.6, round 3 after §4's decisions | C-5.6 regression, as graded (30, **not** independent) | C-5.6 regression after §4's decisions |
|---|---|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 | 0 | 0 |
| Accommodated (informal) | 14 | 9 | **7** | 23 | 18 |
| Accommodated at unacceptable cost | 3 | 5 | **7** | 2 | 7 |
| Not accommodated (construction failure) | 1 | 0 | 0 | 2 | 2 |
| Not accommodated (inherent) | 12 | 4 | 4 | 3 | 3 |
| Challenge ill-posed | 0 | 2 | 2 | 0 | 0 |

- **Round 3 after §4** [Eng consequence]: V3-C5 and V3-I1 move from informal to unacceptable cost. Every other grade stands.
- **Regression after §4** [Eng consequence]: round-1 C7, and round-2 P-A2, P-A3, P-A4 and P-A5, move to unacceptable cost (decisions D-2 and D-6).
- **Sensitivity.** On round 3, the opposite (lenient) choice on D-2 would lift V3-C3, V3-I5 and V3-I6 to informal, giving 12 / 2 / 0 / 4 / 2. So the informal count of round 3 lies between 7 and 12, depending on one rule that the protocol does not yet fix. F-027's counts for C-4.12 used the lenient rule. Under D-2 they would also fall (at least P-A2 and P-A4), so the comparison between the two candidates is only approximate.

## 3. Classification of every non-accommodated, costly or judgement-dependent round-3 outcome

**Root-cause classes** (PROTOCOL Stage E, grouped as the brief asks):
- **FL** (foundation limit): the cause is a C-5.6 or C-4.12 L-item, or a deferred requirement from C-5.6 §5.
- **CG** (construction gap): a construction is argued possible on C-5.6, but it was not built.
- **CD** (challenge defect): the challenge is ill-posed.
- **GJ** (grading judgement): the outcome turns on a reading of the protocol.

| Id | As graded | Class | Specific cause (L/R items) | Criteria check and comment |
|---|---|---|---|---|
| V3-C1 | Inherent | FL (+GJ) | `split` takes a function `M → Bool`. Δ6 admits flat collections of atoms only, so this is L-70 in a new, higher-order form. Β₅ is closed (Δ8), so a general monoid is not term-definable. | **Agree.** Criterion 2 fails for arbitrary `p`. On a "predicate family" reading (thresholds, as in U-3), the fragment's correctness is informal, but the encoded eager template misses persistent amortised O(1). Under D-2 that fragment would be at **unacceptable cost**. It is never informal |
| V3-C2 | Informal | GJ | Q1. L-12 (no `Str→Int`, `mod`, `XOR`) forces ranks and tables. The observer `lookup` as encoded is O(m + 2^f) | **Agree, with corrections (§5).** Under D-1 criterion 5 is met: FS-12.5's reference charges are expectations over R's coins, so "expected O(1) insert" can be stated as a grade. The informal grade rests on presenting `lookup` as a state-preserving operation with a witnessed rank (choice 7; `Run.rank_witness` [MC]), which meets O(b). As an observer it is at unacceptable cost |
| V3-C3 | Unacceptable cost | CG + FL | The encoded `K_par` costs Θ(depth). `K_lct` is only sketched. Its bound would hold under χ = coop only (L-96). Splay caches need witnesses because computed values never enter `D` (Δ9) | **Agree** under D-2 |
| V3-C4 | Informal | CD (minor) | The challenge's invariant 4 is false at n = 1 | **Agree.** A false claimed invariant is recorded as a defect, not as ill-posed. Round-2 precedent: B2-3, B2-6 |
| V3-C5 | Informal | CG + FL + GJ | (i) The `get` query, as written, scans all range tombstones: "unacceptable as encoded" (V3-C5 §4). The fix is argued, not encoded (R-COST, range indexes). (ii) The I/O, Bloom and block bounds are about quantities `K_lsm` does not define (no device or block model at template level). (iii) Obligation 5 needs R-INT. (iv) `V3.C5.Run` is not checked | **Dispute: should be unacceptable cost** (D-1 and D-2, each sufficient). §5 |
| V3-C6 | Inherent | FL (+GJ) | BM25 needs `ln`, division and real-valued scores. L-12 (amended); FS-13 Out has no reals; observers have no witness (L-105) | **Agree with the grade, dispute part of the reasoning** (§5): integer division *is* guard-checkable with `·`. The hit-set fragment is informal |
| V3-C7 | Informal | GJ (+FL) | Q1 for page accesses, log forces and restart length. L-1: lock waits become a `Wait` outcome with client retry | **Agree.** Under D-1 the bounds can be stated: log forces and restart length are counts of S-level actions (`flush_log`, `restart_step`) that the construction itself defines. The header's "strict → inherent" note is withdrawn by D-1 and D-7 |
| V3-C8 | Inherent | FL | L-18: the denotation is a concurrent-history (linearizability) specification. L-1: a serial commit stream | **Agree.** The lenient "system as data" reading (round-1 C2) is rightly refused, because C8's denotation is not state-based (rule in D-4) |
| V3-C9 | Informal | — | Distribution as data (L-1), with a state-based denotation | **Agree** |
| V3-C10 | Inherent | FL | L-1, L-18. No progress vocabulary (C-4.12 L-50), so lock-freedom cannot be stated: criterion 5 fails | **Agree** |
| V3-C11 | Informal | — | All obligations [MC] at S level. **Finding:** FS-16's FA-1 (honest flush) is the assumption that buffered fsync breaks | **Agree.** The finding is a foundation issue (§7, G5) |
| V3-C12 | Informal | GJ (mild) | No clock (L-13): time is environment data. The liveness bound is a lemma about environment ticks (`grantable_by` [MC]) | **Agree.** Under D-1 the bound can be stated (an S-level theorem). The protocol split of `acquire` is allowed because the denotation is state-based (D-4) |
| V3-I1 | Informal | CG + FL | `sum_bounds` as written is O(live), against O(log n + k). The ordered index is argued, not built (R-COST). PO6 ("no residue") cannot be stated: FS-16 hides the device image | **Dispute: should be unacceptable cost** (D-2), as in V3-I5/I6/C3. PO6 is a listed gap (D-6) |
| V3-I2 | Unacceptable cost | FL | `order() = lcm` grows faster than any polynomial (Landau). L₅ outputs are polynomially bounded (Δ9; no Π/lcm aggregate). Observers have no witness (L-105). A witnessed operation form fails A6-w (V3-I2 §4) | **Agree** |
| V3-I3 | Ill-posed | CD | `witness`, `witness_N1` [MC]: `memory` is not a function of the declared state | **Agree.** No reading avoids it |
| V3-I4 | Informal | — | `kempe_components` costs up to n·(n+\|E\|), and I4 states no bound | **Agree** |
| V3-I5 | Unacceptable cost | CG + FL | No spatial index (R-COST). The bucketed variant with a witnessed floor is argued, not built. A general monoid fold needs L-105/L-12 | **Agree** under D-2 |
| V3-I6 | Unacceptable cost | CG + FL | No ordered or rank index (R-COST, R-ORD-adjacent). FS-13 failure labels carry no data, so `Breach(ids)` is returned as a success | **Agree.** The success-shaped `Breach` is acceptable under D-8 |
| V3-I7 | Unacceptable cost | FL + CG | Free reduction is a high-degree IFP. No `Int → Str` for key hashing (L-12). The template is a design only | **Agree** (unacceptable under any rule; the design itself misses the bound) |
| V3-I8 | Ill-posed | CD (+FL) | `ex_watermark_conflict` [MC]. Under the minimal repair, `Volatile` cannot be expressed (FS-16 D2: every committed fact is durable) | **Agree** with ill-posed (protocol definition: contradictory). Record the conditional outcome, Not accommodated (inherent) for `Volatile`, as a sensitivity (§6) |

[IA] **Counting by class, after §4:**
- FL decides 4 cases outright: C1, C6, C8, C10.
- FL together with CG decides the 7 cost cases: C3, C5, I1, I2, I5, I6, I7. I2 is pure FL; the rest are partly CG.
- CD decides 2: I3, I8.
- No case is a pure construction failure.
- GJ changed 2 grades (C5, I1). It would change 5 more under a lenient D-2 (C3, I5, I6) or a strict-to-inherent reading of Q1 (C5, C7).

## 4. Decisions on the grading questions

The protocol does not settle these. Each is an [Eng] decision for Stage E counting. Each should be written into `validation/PROTOCOL.md` (or the next challenge set's criteria) before round 4, and was not written there by this finding.

### D-1. Q1: does a cost bound proved only at meta level satisfy criterion 5?

**Decision [Eng]: No. But "the construction's own vocabulary" is wider than FS-12 grades.**

A stated cost, progress or space bound **is expressed** (criterion 5) if it can be written as a precise claim of one of two kinds:
- an FS-12.9 claim, with the mode μ, the regime χ, the grade g and the reference R named. FS-12 grades are relative, so an absolute bound B is expressed as "grade O(1) against an R whose own cost is B" (R1-C5 notes that absolute amortised bounds are R-COST);
- a theorem about the construction's own S-runs or K-runs, over quantities those runs define: invocation counts, moves, witness size, or environment data the construction models (time in V3-C12, the log and pages in V3-C7).

The claim may be proved, argued, or marked unproved; criterion 5 only demands that it can be stated.

A bound over a quantity that the construction does not define is **not** expressed, however rigorous its meta-level proof. Examples: device I/O or blocks at template level, bytes on a medium, message rounds when no messages are modelled, progress over infinite schedules. Such a bound fails criterion 5.

There is one exception, for probabilistic accuracy bounds over an idealised hash (C2's false-positive rate). The deterministic core must be stated in S. The probabilistic step may then be an external, declared analysis, by the same rule as U-8 (D-3).

**Rationale [IA].**
- Criterion 5 says "state them in its own vocabulary … A construction that cannot even express them fails". The test is vocabulary, not where the proof lives.
- Reading "own vocabulary" as "FS-12 grades only" would fail V3-C12's real-time liveness bound, which is an S-level theorem (`grantable_by`).
- Accepting any meta-level statement would make the criterion vacuous, because anything can be said in the grader's mathematics.

**D-7 (category).** A case whose only failure is criterion 5 is graded **Accommodated at unacceptable cost**, annotated "(bound not expressible)". It is not graded "Not accommodated (inherent)". That category stays for failures of criteria 1–4 and 6–9 rooted in the foundation, so the categories keep separating "semantics fails" from "the cost requirement fails". This overrides the "strict-reading → inherent" notes in V3-C5 and V3-C7.

**Effect.**

| Case | Effect of D-1 / D-7 |
|---|---|
| V3-C2 | **Stays informal.** Expected O(1) `insert` can be stated as a grade against a randomised R, because FS-12.5's reference charges are "expected over R's coins" (frozen C-4.12 FS-12.5 heading, line 1259; R "may be randomised", line 1212). The host side would then rest on an external assumption on `H` (L-106), which criterion 5 allows if it is marked. The false-positive rate is also obligation 6 ("stated and justified"): its deterministic core (≤ 2b+1 fingerprints at x's pair) is an S-level statement, and the uniform-split step is external (D-3). Worst-case and O(b) bounds are FS-12 grades |
| V3-C5 | **Fails criterion 5 as presented.** The per-`get` and per-iterator I/O and the Bloom expected I/O concern quantities `K_lsm` does not define. Write amplification and space amplification could have been stated as S-level counts of compaction moves and entries, as V3-C7 does for log forces. Not stating them is a construction gap. **→ unacceptable cost** (also by D-2) |
| V3-C7 | **Stays informal.** Log forces and restart length are counts of S-level actions. Page accesses are O(height) descents with O(c) work per page at fixed page capacity |
| V3-C12 | Stays informal |
| V3-I1 | Criterion 5 met: all bounds are in FS-12 vocabulary. D-2 decides it |
| V3-C8, V3-C10 | Criterion 5 also fails (message rounds; lock-freedom). Their grade is inherent for other reasons, so it is unchanged |

### D-2. Designs that are argued but not built

**Decision [Eng].** A case is graded on the template the result actually presents: encoded, or written at program level (heads, guards, witness shape, and the cost rows used). An alternative design described only in prose, which would meet a bound the presented template misses, does not change the grade. It is recorded as "fix argued".

**Rationale [IA].**
- V3-C3 and V3-I5 applied this rule. V3-C5 and V3-I1 did not, although their presented queries miss the bound by their own account. One rule must apply across batches.
- The stricter rule is the only one that keeps "Accommodated (informal)" meaning that a construction exists, rather than that one is believed possible.

**Effect.** V3-C5 and V3-I1 → unacceptable cost. V3-C3, V3-I5 and V3-I6 unchanged. In the regression, round-1 C7 → unacceptable cost: its O(1) `nearest` rests on a certificate argument "which is not built" (`SUMMARY-round1.md` §1).

### D-3. U-8 (collision-explicit presentations)

**Decision [Eng]: accept.** The S applies the real `H` and gives a `collision` outcome. A challenge's idealised-hash claims are then discharged inside S where possible, or else marked as an external, declared analysis (criterion 4 allows an obligation to be "explicitly marked … not discharged, with the reason").

**Rationale [IA].**
- The collision-explicit S is the only total and deterministic presentation of a real hash function.
- The idealised property ("no collision step occurs") is exactly the challenge's own permitted assumption (CR).
- Stating collision resistance inside the foundation was removed on purpose (L-106).

**Effect.**
- P-A1 stays informal: I3 is discharged inside S without CR [IA].
- P-A5 stays informal, with T3's reduction to CR listed as an undischarged, external obligation (C-5.6 §4 already says so).
- The same rule covers V3-C2's false-positive rate.

### D-4. U-3 (term-graph and labelled presentations), and "protocol as data"

**Decision [Eng]: accept** a labelled or term-graph presentation of a recursive argument or a nested value if three conditions hold:
- S's outcomes are invariant under relabelling (L-104 puts this burden on the specification);
- the domain is a D1 sentence with a linear guard, or is certified by a witness (L-113);
- the challenge's operations are carried on the structure, not on a serialisation (criterion 7).

**Effect.** BI-2, PB2-4 and PB2-6's nesting stay informal.

A **step presentation of a protocol** is accepted under one condition: the challenge's denotation is state-based (V3-C9, V3-C12, round-1 C2). It is refused when the denotation is a property of concurrent histories (V3-C8, V3-C10). This rule reproduces every round-3 grade on the point.

### D-5. Per-fixed-parameter templates (PB2-6 per n; V3-C2's (m, b, f); V3-C1's monoid)

**Decision [Eng]: accept one template per parameter value** for correctness when two conditions hold:
- the parameter is fixed for the life of an instance;
- every template comes from one uniform construction.

A cost bound that the challenge states uniformly in the parameter must hold with a constant independent of it. Otherwise the case is at unacceptable cost **for that bound**. The result must say which holds; family-uniform grades are R-COST item (2).

**Effect.**
- PB2-6 stays informal on correctness. Its uniform-in-n cost is unexpressed (R2-PB2-6 §4); I did not re-read B2-6's text to see whether a uniform cost is demanded [Unres].
- V3-C2's space bound of m·b·f bits is met only up to an additive 2^f template constant (the `Gm` table, forced by L-12). This is uniform in m and not in f. It is a declared gap, not decisive at the challenge's practical f.

### D-6. Bounds that rest on argued-but-unproved backends (P-A2 to P-A5 block bounds, P-B3 bounded recovery)

**Decision [Eng].** D-2 applies to backends as it does to templates. Device-block bounds can be stated over FS-16's device actions (the round-2 persistence models count them), so criterion 5 is met. If the only backends proved admissible are the whole-state ones, which rewrite Θ(|σ|) per commit, the grade is unacceptable cost until an incremental backend is proved.

**Effect.**
- P-A2, P-A3, P-A4 and P-A5 → unacceptable cost. `SUMMARY-round2.md` §1 already flags this sensitivity.
- P-B3's bounded recovery depends on the status of the `predo` backend ("open under D_T", `SUMMARY-round2.md` §4). I left P-B3 informal and did not re-grade it [Unres].

### D-8. Failures that carry data (V3-I6's `Breach(ids)`)

**Decision [Eng]: accept** a tagged success-shaped return in place of a data-carrying error under two conditions:
- the state effect equals the failure's (no change);
- the tag is distinct from every success outcome, so criterion 2's "non-error outcomes stay distinct from errors" is respected from the client's side.

This is a presentation rule, not a foundation change (§7, G7).

## 5. Disputed grades and statements (the result files are not edited)

1. **V3-C5: Accommodated (informal) → Accommodated at unacceptable cost.**
   - The presented `get` is "unacceptable as encoded" (V3-C5 §4), and the fix is not encoded (D-2).
   - Independently, its I/O bounds are about quantities the construction does not define (D-1).
   - Also, its statement "amortised grades are absent from FS-12 (R-COST item 2)" is inaccurate. FS-12.9 defines μ = am (frozen C-4.12, line 1351). What is absent is absolute bounds and template-level device I/O.
2. **V3-I1: Accommodated (informal) → Accommodated at unacceptable cost.** `sum_bounds` as written has wc grade O(n/(log n + k)), by V3-I1 §4's own statement, and the ordered index is "argued, not built". That is the situation V3-I5, V3-I6 and V3-C3 graded as unacceptable.
3. **V3-C2: grade upheld, three statements corrected.**
   - "Expected O(1): not expressible (no expectation in FS-12)" is inaccurate, because FS-12.5's reference charges are expectations (D-1).
   - The graded presentation should be named explicitly: the informal grade holds only with `lookup` as a witnessed operation. The observer form is O(m + 2^f) as encoded.
   - The space gap is non-uniform in f (D-5).
4. **V3-C6: grade upheld, reasoning overstated.** "No guard can verify … a float division" is false for integer division: `q·d ≤ n < (q+1)·d` is a Β₅ guard, used for floors by V3-I1 and V3-I8. The sound reasons are four:
   - Β₅ and FS-13 Out have no reals;
   - an exact BM25 top-k order compares sums of logarithms, and no practical L₅-checkable certificate for that is known [IA];
   - `search` is naturally an observer, and observers get no witness (L-105);
   - C6 fixes no float semantics.

   A fixed-point or float-emulation reading was not tried. Under it, the case would most likely be at unacceptable cost rather than inherent [Hyp].
5. **V3-C7: the header's strict-reading note is withdrawn** (D-1, D-7). The grade is upheld.
6. **SUMMARY.md, "L-70 … bit in no round-3 case".** This is true of L-70's original form (unbounded atom tuples). V3-C1 itself attributes its failure to "L-70 in a new form" (function arguments). The summary should say so.

No grade of an inherent or ill-posed case is disputed.

## 6. What round 3 says about the research question

The research question: can a minimal foundation accommodate existing and future structures, without being changed, preserving five things?
- information, identity and relationships;
- operations, observations and invariants;
- transitions and composition;
- failure semantics;
- cost (PROTOCOL Stage D items 8–9).

### 6.1 Independent evidence (round 3 only)

- **Unchanged foundation** [Emp]. All 20 constructions report using only frozen mechanisms, and nothing under `foundations/frozen/` was modified. I did not re-audit each construction against the frozen-core rules.
- **Semantics** [Emp, from the result files].
  - Of the 18 well-posed cases, 14 have their identity, operations, observations, invariants and failure semantics accommodated: the 7 informal and the 7 unacceptable-cost cases after §4.
  - The S-level obligations of these cases are largely [MC] in general, not only on the example. Examples: V3-C7's atomicity and durability for every crash point and restart sequence (`restart_correct`), V3-C9 over every reachable state, V3-C11's six obligations, V3-C12's `fencing_safe_run` and `tokens_increase`, V3-C2's `no_false_negatives`.
  - Identity was the challenge's own in every one of the 14, including some hard ones: per-bucket multisets (C2), endpos classes (C4), dots (C9), visible/durable view pairs (C11), token epochs (C12), anonymous colour classes (I4) and keyless cells (I5).
  - One declared refinement was forced by the challenge text: C5's stall counters.
- **Semantic failures** [Emp]: 4 of 18.
  - Higher-order arguments: C1.
  - Real-valued functions: C6.
  - Concurrent-history specifications and progress: C8, C10.

  Partial semantic gaps inside accepted cases, all in FS-16:
  - no volatile tier (I8);
  - no erasure or no-residue (I1 PO6);
  - corruption detection only through a chosen backend (C5 obligation 5, R-INT);
  - FA-1 is false under buffered fsync (C11).
- **Cost** [Emp]: the weakest dimension. 7 of 18 are at unacceptable cost after §4. Six of the seven trace to the absence of ordered, range, spatial or rank access paths and of built witness-maintained structures. The seventh, I2, traces to polynomially bounded outputs. All grades are χ = coop, and none is machine-checked.
- **Composition** [Emp]: barely tested. Only V3-I8 composes two structures, inside one template, and that case is ill-posed. Composition across owners was not tested in round 3.
- **Existing vs future structures** [Emp].
  - Withheld (existing), after §4: 6 of 12 informal (C2, C4, C7, C9, C11, C12), 2 at unacceptable cost (C3, C5), 4 inherent.
  - Inventions (future-style), after §4: 1 of 6 well-posed informal (I4), 5 at unacceptable cost (I1, I2, I5, I6, I7), plus 2 ill-posed.

  The inventions pressed on unusual observables (lcm, homotopy, quantiles, tolerance chains) and found cost and value-algebra gaps rather than semantic ones. 2 of 8 inventions were ill-posed, so invention quality needs checking before sealing.
- **Minimality** [IA]. Round 3 was not designed to test minimality, but it bears on U-2 ("are `ser`, CAT and `H` justified beyond the regression set?"). The independent cases used:
  - `H` and `ser` (C2's hash);
  - `++` with LET-CAT (C3's ordered fold, C1's free monoid);
  - `·` (C1's affine and matrix monoids; I1, I6 and I8's division-free tests and witnessed floors).

  So R-ALG's additions were used outside the cases that forced them. That is positive evidence for U-2, not proof.

### 6.2 Comparison with C-4.12 (rounds 1 and 2; F-027)

[Emp] The not-accommodated rate fell from 13 of 30 (43%) to 4 of 18 well-posed (22%). F-027's rank-1 cause, L-70 (9 failures), decided no round-3 case in its original form. Rank 2, L-12, decided C6 and I2, where it previously decided 4 failures.

The informal rate did not rise: 14 of 30 (47%) before, 9 of 20 (45%) as graded or 7 of 20 (35%) after §4. Unacceptable cost rose from 3 of 30 (10%) to 7 of 20 (35%).

[IA] The interpretation is that R-ARG and R-ALG converted "cannot be stated" failures into "can be stated, too slow" outcomes. F-027's ranks 3 and 4 (order and cost) are now the binding constraint.

Caveats:
- the two challenge sets differ in authors and emphasis (round 3 has four concurrency or distribution cases and two failure scenarios);
- the rule in D-2 changes the counts on both sides.

So the comparison is indicative, not controlled.

### 6.3 Regression evidence (not independent)

[Emp] C-4.12 failed 16 of the 30 regression cases (F-027 §1). As graded, C-5.6 turns 9 of them into Accommodated (informal): BI-2, BI-5, C7 (round 1); P-A1, P-A3, P-A5, PB2-1, PB2-4, PB2-6 (round 2). After §4 the count is 6:
- C7 reverts to unacceptable cost (D-2);
- P-A3 and P-A5 move from inherent to unacceptable cost (D-6).

No case got worse than on C-4.12.

This confirms that R-ARG and R-ALG work as designed on the cases that motivated them. It says nothing about structures the designer did not see.

### 6.4 Verdict

[Hyp, H-F1″; refines F-027's H-F1 and C-5.6 §4's H-F1′] A structure is Accommodated (informal) by C-5.6, **semantically**, if all of the following hold:
- its denotation is a state-based atomic state machine;
- its arguments are flat collections of atoms (not functions);
- its observers need only L₅-definable, polynomially bounded values;
- its failure semantics fit FS-13 and FS-16's durable-only crash model.

Its **cost** is acceptable only where hash-indexed access suffices, or where the result built the witness-maintained structure it needs.

[Emp] Round 3 is consistent with this hypothesis on all 18 well-posed cases. It is not evidence of universality (PROTOCOL Stage F).

[IA] C-5.6 is a credible **semantic** foundation for single-writer, state-based storage structures. It is not yet a **cost-faithful** one, and it deliberately does not cover concurrency.

## 7. Gaps, ranked

**Ranking.** Gaps are ranked first by the number of round-3 cases they decide after §4, then by regression cases, then by how fundamental they are: core semantics > failure and persistence model > cost model > presentation.

**Recommendation codes.**
- (a) Address in C-6.
- (b) Declare a boundary of the foundation.
- (c) Leave to a layer above.

| Rank | Gap | Round 3 decided (contributes) | Regression | Fundamental? | Rec. |
|---|---|---|---|---|---|
| G1 | **Cost model and access paths:** no ordered, range, rank or spatial index row; IFP row recharges stages (R-COST(1)); no absolute or family-uniform bounds (R-COST(2)); χ = nc unvalidated (L-96, R-COST(3)); witness-maintained structures unbuilt | C3, C5, I1, I5, I6 (I7, C6 skip lists, C2's observer form) | C6, C8 (R-ORD), C5, C9, BI-4, P-A2–P-A5 | Cost model, not semantics | **(a)** |
| G2 | **Concurrency:** serial commit stream (L-1), no concurrent-history specifications (L-18), no progress vocabulary (L-50) | C8, C10 (C7, C9, C12 by workaround) | R1-C2 | Core semantics | **(b) + (c)** |
| G3 | **Value algebra:** no division or remainder, no `Int→Str`, no reals or `ln`, no lcm or Π; outputs polynomially bounded (L-12 amended, Δ9) | C6, I2 (I7, C1, I5, C2 tables, I1 and I8 witnessed floors) | C3 hash family, C4 GF(p), BI-3, PB2-3 | Primitives | **(a)** for div/mod/`Int→Str`; **(b)** for reals and transcendental functions, lcm, output size |
| G4 | **Higher-order arguments and general monoid folds** (Δ6, Δ8 closed; L-105) | C1 (I5, C3) | — | Core semantics | **(b)** for function arguments; U-1 left **unresolved**, not added |
| G5 | **FS-16 failure model:** FA-1 false under fsyncgate; no integrity clause (R-INT; `cow_admissible_but_lies`); no volatile tier; no erasure | I8 conditionally (C5 obl. 5, I1 PO6, C11 finding) | P-B2, P-B3, P-B4, P-A2–P-A5 | Failure model, safety-relevant | **(a)** for FA-1, R-INT and volatile class; **(c)** for erasure |
| G6 | **Device I/O at template level:** no external-memory cost vocabulary; layout hidden by FS-16.6 | (C5, C7 by proxy) | P-A2–P-A5 | Cost model vs abstraction | **(c)**, with the boundary declared in the core |
| G7 | FS-13 failures carry no data | none (I6 workaround) | — | Presentation | **(c)** (D-8) |
| G8 | No clock (L-13) | none (C12 workaround) | — | Environment | **(b)** |
| G9 | Evidence apparatus: A0–A6 informal everywhere; kernel evaluation of L₅ hits 7–12 GB | all 20 (no machine-checked outcome) | all 30 | Not a foundation gap | tooling |

### Arguments and minimality risks

**G1, (a).** Add to FS-12.7 and Hyp-E:
- an ordered-index row: range atoms `lo ≤ x < hi` on an indexed column at O(log n + output);
- a range-count row for LET-Σ over a range;
- a semi-naive IFP row.

Allow absolute bounds alongside relative grades. Validate χ = nc (L-96) before relying on any cost claim.

[IA] This changes no L₅ semantics, because `<` is already in Β₅. It strengthens only the assumed evaluator (Hyp-E, C-4.12 L-8, untested) with a standard structure. That would likely flip C5, I1 and I6, and P-A2/P-A3's range predicates. I5 would need the bucketed template with a witnessed floor, which already works on C-5.6. C3 needs only to be built, plus nc.

Minimality risk: **low** for semantics. The risk is to the trusted evaluator and to FS-12, which has had a defect at every encoding so far (C-4.12 L-96 text).

**G2, (b) + (c).**
- Keep the core serial. FS-2.8's atomic commits underlie MC-T26 and FS-16 D1–D7, and adding concurrent histories would reopen all of them.
- Provide a layer above. An implementation subject (protocol steps as data, as in V3-C8(b) and V3-C10's step presentation) **refines** an atomic specification subject. Linearizability is that refinement relation, and the atomic register and queue are already accommodated atomically.
- Progress and lock-freedom need fairness over infinite runs: a temporal layer, not FS-12.

Minimality risk of (a) instead: **high**. Risk of (b) + (c): the layer must not hand essential correctness to an unspecified external system (PROTOCOL Stage D, frozen-core rules). So the refinement relation must be stated precisely before it is used.

**G3.**
- **(a)** Add integer `div` and `mod` (⊥ on a zero divisor) and an injective `Int→Str` to Β₆, charged as non-unit (consistent with Fix 62).
  - [IA] They are total, deterministic and polynomial-time.
  - Operations can already check them with `·` and a witness. So they add expressiveness only to observers and remove witness and table overheads.
  - Cases across rounds: C3 hash family, C4 GF(p), BI-3, PB2-3 (regression); C2, I1, I7, I8 (round 3). Minimality risk: **low**.
- **(b)** Reals and transcendental functions. Exact real comparison has no general certificate, and floats are a representation choice. Challenges needing them should be graded on a declared fixed-point reading.
- **(b)** Lcm/Π and super-polynomial outputs. This is inherent to fixed-arity query languages, and real database queries share it. I2 alone forces it.

**G4, (b).** Function-valued arguments require evaluating client-supplied code. That is the unrestricted-interpreter route that F-001 showed makes the host vacuous. The maximum is a syntactic presentation from a definable family (D-4).

General monoid folds in observers need U-1, an observer witness channel. Current practice (read-only witnessed operations: round-1 C5's `find`, V3-C1, V3-C2) is a working substitute. U-1 would add an input to M-obs and to FS-14 A4, with a cap. Leave U-1 **unresolved** until a sealed case needs it as an observer [Unres].

**G5, (a).** This gap matters most for real deployments.
- V3-C11 shows that C-5.6's durability (D2/D3) relies on FA-1, which Linux buffered fsync violates [MC at S level, as reported]. C-6 should replace FA-1 with a flush that may *report* failure, and make D2/D3 conditional on a successful report. This is the fsyncgate protocol of V3-C11's obligation 4.
- Add R-INT's integrity clause, so that a lying backend such as `cow_admissible_but_lies` is not admissible.
- Add an optional **volatile head class**, whose facts are not durable and are dropped on crash. Real systems have such state: memtables, unlogged and temporary tables.
- Erasure and no-residue is a property of the backend. Give it an optional backend class, **(c)**.

Minimality risk: **medium**. FS-16 is the best-evidenced part, so any change must keep `backend_independent` and round 2's `PB1`–`PB4` theorems.

**G6, (c), with the boundary declared in the core.** FS-16.6 hides layout and makes backends replaceable, so a template cannot promise device I/O. I/O bounds belong to a physical-design layer that pairs a template with a backend and counts FS-16 device actions, as round 2 did for P-B cases.

Minimality risk of putting I/O into FS-12 instead: **high**, because it would make layout observable to templates. But see §8: real database structures are defined largely by their I/O, so this layer is needed before cost claims about them mean anything.

**G7, G8.** Workarounds exist and decided nothing (D-8; environment time in V3-C12). Keep the core clockless. Real-time liveness bounds are stated as S-level lemmas over environment time.

**G9.** Not a foundation gap, but it caps every outcome at "informal". Two steps:
- a template-level checker that instantiates A0–A6 on a concrete template;
- an evaluator for L₅ runs that does not reduce in the kernel, cross-checked on tiny instances by `decide +kernel`. The C5 runs reached 7.6–12 GB on small states.

## 8. Recommended next steps

1. **Fix the grading rules first** [Eng]. Write D-1 to D-8 into the protocol or the round-4 criteria, before any new candidate is frozen. Round 3 shows that one unwritten rule (D-2) moves the informal count between 7 and 12.
2. **Scope C-6 narrowly** [Eng, provisional].
   - Include: G1 (index rows, semi-naive IFP, absolute bounds, χ = nc validation); G3(a) (div, mod, `Int→Str`); G5(a) (fsync-aware FA-1, R-INT, volatile class).
   - Declare as boundaries in the text: G2 core concurrency, G3(b), G4 function arguments, G6 template-level I/O, G8.
   - Leave U-1 open.

   Each item needs a minimality-ledger entry naming the round-3 cases that force it. The round-3 cases now become regression cases for C-6; validating C-6 needs fresh sealed sets (v4).
3. **Commission v4 sealed sets** with three properties:
   - a consistency self-check by the inventor (2 of 8 inventions were ill-posed);
   - at least two composition cases across owners (composition is untested);
   - several real database-engine structures (below).
4. **Real-database testing (the stated goal).**

   [IA] **Partly ready.** C-5.6 is ready for **semantic** tests on real single-writer storage structures (identity, operations, invariants, crash semantics). Round 3's storage cases (C5, C7, C11) and round 2's persistence cases show that these fit, with S-level obligations machine-checked.

   It is **not** ready for cost-faithful or concurrent real-database tests, for four reasons:
   - grades are χ = coop and informal;
   - there is no ordered-index row (G1);
   - device I/O cannot be stated (G6);
   - concurrency is out of scope (G2).

   And FA-1 (G5) means its durability claims do not hold on a stock buffered-I/O kernel without the V3-C11 protocol.

   Run real-structure tests as **scoped semantic tests on C-5.6 now**:
   - expected outcomes written down before each construction, as C-5.6 §4 did;
   - cost and concurrency marked out of scope.

   Use the results to prioritise C-6. Real structures are public, so these tests are regression-like and cannot count as independent validation.

   Most informative first tests, in order:
   1. **SQLite's file format and journal (rollback journal and WAL).** Single writer, so L-1 fits. Real B-tree pages, rowid and index trees, and documented crash and fsync behaviour. It tests FS-16/FA-1 (G5), ordered access (G1) and identity of rowids against Idents (R-ORD).
   2. **A relational schema with integrity constraints** (a TPC-C-like schema: keys, foreign keys, cascades, unique and check constraints, serializable transactions run serially). It tests identity and relationship preservation, and constraints as guards: the core of the research question.
   3. **Redis sorted sets with TTL expiry and AOF or no-persistence modes.** It tests rank and range indexes (G1), time as environment data (G8) and a volatile tier (G5).
   4. **RocksDB with real merge operators and column families.** It extends V3-C5 toward real formats, and separates semantic fit from the I/O gap (G6).

   Defer the following until G2's refinement layer exists:
   - PostgreSQL MVCC/snapshot isolation. SI is not serializable, so it is a direct G2 boundary test.
   - Nested document stores (MongoDB-style), which stress L-104 and U-3.

5. **Memory budget.** Real structures are larger than any round-3 instance. Keep the one-Lean-job rule (`scripts/leancheck.ps1`, at most two agents) and build G9's evaluator before attempting C5-machine runs on them.

## 9. What this finding does not claim

- It does not edit or re-grade any result file. §2's adjusted totals are a Stage E reading under §4's decisions.
- It re-ran no Lean. Every [MC] item is as reported by the cited file.
- It does not claim that C-5.6 is minimal, universal, or validated as a cost model.
- It did not re-read the v1 or v2 challenge texts. Its statements about regression cases rest on the regression summaries and files cited.
