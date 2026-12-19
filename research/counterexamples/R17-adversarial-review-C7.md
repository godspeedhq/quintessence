# R17 (C-7): adversarial review of candidate C-7 (draft 1)

Reviewer: adversarial; aim: break C-7; drafted no part of it. Object: `foundations/candidates/C-7.md` draft 1 (uncommitted working copy on `research/stage-0-orientation`, after `c945e5b`), a delta over frozen `foundations/frozen/C-6-v1/C-6.md`; its model `formal/lean/Quintessence/C7/Charge7.lean` and `C7/FAITH7.md`; `validation/regression/C-7/PREDICTION-draft.md`. Scope source: F-031 §9. Freeze rules: PROTOCOL Stage C as amended by P2.

**Id note.** The id "R17" is already used by `R17-adversarial-review-C62.md` (review of C-6.2). This file is named as briefed. Cite it as "R17-C7" to avoid a collision.

Inputs:
- **Read in full:** `C-7.md`; `Charge7.lean`; `FAITH7.md`; `PREDICTION-draft.md`; F-031 §9–§10; PROTOCOL Stage C and "Forcing standard".
- **Read in part:** frozen C-4.12 (FS-11.2 decoder library, lines 1183–1200; FS-12.6, lines 1268–1286; FS-12.9 μ modes, lines 1344–1351; MC-T16, line 1958); frozen C-5.6 (Δ5 M-in, M-obs, shape formulas, lines 804–840; Fix 55; L-105; P-A5 row, line 1673); frozen C-6 (lines 330–345, 400–415, 529, 600–660, 955–975, 1115–1140, 1240–1260, 1363); `foundations/candidates/C-6.3.md` lines 107, 191, 433; `validation/results/regression-C6/SUMMARY.md` line 41; `validation/results/regression-C6/R2-P-A5.md`; `validation/results/regression-C5/R2-P-A5.md`; `Bench/BENCH.md` (grep); `Checker/CHECKER.md` §0.

Constraints observed:
- `quintessence-sealed` was not read, listed or hashed.
- No file was changed except this one. Nothing was committed or pushed.
- One Lean run: `Charge7.lean` alone, under `formal/lean/.leanlock` (taken by `mkdir`, removed after): **errors=0, peakMB=289, not killed, 3 s.**
- `scripts/check_table.py --strict` was run on `FAITH7.md` and on `C-7.md` with `Charge7.lean` intent-to-add in a **scratch copy** of the git index (`GIT_INDEX_FILE` in the session scratchpad; the real index was not touched): both exit 0 (FAITH7: 4 claiming rows, 0 fail; C-7.md: 0 claiming rows).
- Old-text checks were made by a Python script that compares the quoted strings with the frozen files' lines (results in §3.2).

Severity: **blocking** (must be fixed before freeze), **should-fix** (a false or overstated claim, or a gap a grader could trip on), **nit** (misleads, changes no requirement).

---

## 1. Scoreboard

| Id | Finding | Severity |
|---|---|---|
| **R17C7-B1** | The K9 correction does not remove the inconsistency: frozen C-6 line 1136 (block A157, RC-37) still says "the Δ-K6 clarification is the literal reading", and C-7 line 155 falsely says RC-37 "is not part of frozen C-6" | **blocking** |
| **R17C7-B2** | Freeze precondition C7-A06: the A0–A6 checker now exists but is untracked, and its own CHECKER.md §0 says it falls short of P2-2 read strictly, which needs a new amendment. C-7 §0.3 R7-14 and §3 are stale | **blocking** (freeze) |
| R17C7-S1 | L-141 overclaims: operation returns (`dec_o`) carry **no** decoder charge at all (FS-12.6 has no `dec_o` term, as C-7 Δ7-1(d) itself says); `nest_map`/`nest_set` are not sequence-valued; LET-CAT's ordering charge is an E charge, not a decoder charge | should-fix |
| R17C7-S2 | "No hidden sort [IA]" is false as justified: `Dense` can hold on stored data that happens to be dense, with nothing "already paid". The charge is still sound, but for a different reason (direct addressing is O(n)) | should-fix |
| R17C7-S3 | 0-based `Dense` against the language's 1-based sequence encoding (C-5.6 Δ5 M-in, `WF_Seq`): a stored `Seq` argument is never dense | should-fix |
| R17C7-S4 | Δ7-6 "makes no new assumption" is false: granularity is unbounded (a deployment may declare multi-block atomicity), TornDetect is restated per sector, block-granular backend proofs are not said not to transfer, and the deployment declaration (line 656) gains a field without a listed replacement | should-fix |
| R17C7-S5 | Prediction B.2's "other 67 of the 74" subtracts 7 **rows**, but B.1's rows name at least 10 items (and "PB2-*"). The blanket falsifier is ambiguous | should-fix |
| R17C7-S6 | Grade conservativity is machine-checked for μ = wc only; FS-12.9 also has μ = am (C-4.12 line 1351). C-7 Δ7-1(d) says "every coop or nc grade check" without that qualifier | should-fix |
| R17C7-N1 | L-144 cites "R2-P-A5 lines 62, 86, 97", which do not exist in `regression-C6/R2-P-A5.md` (48 lines) and are blank/unrelated in the C-5 file; "no witness-free route" needs L-105's scope | nit |
| R17C7-N2 | Δ7-6 line list: 958 is the FA-2T definition, not an "FA-2 or FA-2T" occurrence; 1363 (L-131), which the sentence names, is missing | nit |
| R17C7-N3 | FAITH7 counts wrong: 12 rows (not 13); 8 NOT-MODELLED status (not 9); 7 NOT-MODELLED fidelity (not 8) | nit |
| R17C7-N4 | Δ7-1(c) RAM argument: "`w_H ≥ log₂ n`, which holds because R is stored" (R is a query result, not stored); the fallback path does pass + sort but is charged only the frozen row (constant factor; say so) | nit |
| R17C7-N5 | OBL-7.5 (set-extensionality, antitone in u) is left open though it is a few lines in the existing model | nit |
| R17C7-N6 | PREDICTION B.1 row 1 is "conditional on C7-Show", but C7-Show precedes the freeze commit, so the final file can and should state the resolved prediction | nit |

**What survived.** I found **no** way to obtain a cheaper-than-real ordered output through Δ7-1, no break of conservativity, renaming invariance or set-extensionality, and no C-6 theorem used by the accommodation relation that Δ7-1 invalidates (§3.1). The Lean model is faithful at statement level for what it claims. All quoted old texts match the frozen files byte for byte (§3.2). Scope matches F-031 §9 exactly (§3.3).

---

## 2. Findings in detail

### R17C7-B1. RC-37 still calls the Δ-K6 clarification the literal reading [Text]

**Where.** C-7 Δ7-5(b), lines 145–155. Frozen C-6 line 1136, block A157 (`[src: C-6.3 §3.3, lines 427–428, 431–433]`), table "RC | Change":

> | RC-37 | **Not reopened**: A6-w is unchanged, and the Δ-K6 clarification is the literal reading |

C-7 line 155 says: "C-6.3's RC-37 row ("the Δ-K6 clarification is the literal reading", C-6.3 line 433) is draft history and is **not part of frozen C-6**." That is false: the row was copied into frozen C-6 at line 1136 (A157 is a live block; line 1135, A156, also lists RC-37 as "Reopened by K9 … reading narrowed").

**Failure scenario.** After C-7 freezes, a grader of an A6-w case (SQ `scanWit`, P-A5 proof generation) reads C-6 §3.3 as incorporated and finds "the Δ-K6 clarification is the literal reading" next to Fix 96's "It is **not** the literal reading" (line 411). The contradiction R7-7 required C-7 to remove is still in F₇, and C-7 asserts it is not there.

**Fix.** Add **Δ7-5(c)**: "**Replaced cell** (text correction). C-6 §3.3, block A157, row RC-37, column "Change" (C-6 line 1136). Old: `**Not reopened**: A6-w is unchanged, and the Δ-K6 clarification is the literal reading`. New: `**Not reopened**: A6-w is unchanged. FS-12.5 is read under Fix 96 (C-6 line 409), which resolves an ambiguity and is not the literal reading (C-6 line 411); the earlier words described C-6.3's Δ-K6 clarification, replaced by C-6.4's Fix 96`." Add the row to §0.0's clause table (`C-6 line 1136 | Δ7-5: replaces the cell`). Replace C-7 line 155's last sentence with: "RC-37's cell (C-6 line 1136) carried the same words; Δ7-5(c) corrects it. `grep -n literal` over frozen C-6 finds no other occurrence of the claim." (Checked: `literal` occurs at lines 338, 411, 1136 only.)

### R17C7-B2. The A0–A6 checker precondition is unmet, and C-7's record of it is stale [Text; process]

**Where.** C-7 §0.3 R7-14 ("A0–A6 checker: **no output recorded at drafting time**"); §3 C7-A06. PROTOCOL Stage C (P2): benchmark and A0–A6 checker are **hard preconditions**; "If either precondition is shown infeasible by a recorded attempt …, the freeze may proceed only under a new amendment, reviewed by an agent who drafted no part of the candidate, that names the shortfall and states that no case of the following round may be graded "Accommodated (machine-checked)"."

**State found.** `formal/lean/Quintessence/Checker/` exists (18 files, including `CHECKER.md`) and is **untracked** (`git status`: `?? formal/lean/Quintessence/Checker/`). CHECKER.md §0: "**P2-2 verdict (§6): the checker runs on the benchmark templates and its output is recorded, but it is not a checker of A0–A6 as FS-14 states them** … read strictly, it falls short, and P2-2's last bullet then requires a new amendment naming the shortfall."

**Failure scenario.** C-7 freezes with C7-A06 marked "not recorded at drafting time"; nothing in the freeze conditions forces the orchestrator either to accept the bounded checker as "an A0–A6 checker" or to write the shortfall amendment. Round 5 could then grade a case "Accommodated (machine-checked)" in violation of P2.

**Fix.** (1) Commit `Checker/` (its output must be in the tracked tree to be "recorded"). (2) The orchestrator records a decision: either the bounded checker satisfies P2-2 (with reasons), or a P3 amendment names the shortfall (bounded depth, restricted clauses, canonical allocator only) and bans "Accommodated (machine-checked)" in round 5, reviewed by a non-drafter. (3) Update C-7 §0.3 R7-14 and §3 C7-A06 to cite the commit and the decision. Also record the benchmark caveat (§4): BENCH B1(a)'s reference cross-check peaked at **3026 MB**, over the 3000 MB cap.

### R17C7-S1. L-141 is false for operation returns, and mislabels two items [Text]

**Where.** C-7 Δ7-2 (line 129): "A sequence-valued output of n items is charged `‖R‖_u + n·⌈log₂(n + 1)⌉ + 1` or more unless it is produced by `seq(pos)` on an input with `Dense(pos, R)` … This covers every `sort(col)` output; …; `nest_map` and `nest_set`; and every sequence built in the query by LET-CAT".

**Defects.**
1. Frozen C-4.12 FS-12.6 (lines 1276–1282) lists `work_H`'s step charges; none is `dec_o`. Only `obs_H` adds "the charge of `dec_q`" (line 1286; C-5.6 line 935). C-7 Δ7-1(d) states this itself ("`work_H` does not charge `dec_o`"). So an S-**operation** whose return is a sequence, decoded by `dec_o = sort(col)` or `seq(pos)`, pays **zero** decoder charge, dense or not. Counterexample to L-141 as written: an operation `pop_all_sorted()` returning the whole sorted contents through `dec_o = sort(1)`; its return of n items is charged nothing for ordering.
2. `nest_map` outputs a map and `nest_set` a set of sets (C-4.12 lines 1195–1196); they are not sequence-valued outputs.
3. LET-CAT builds a `Str` inside the query; its ordering charge (C-5.6 Fix 55) is part of E₅'s charge, not a decoder charge. "Ω(n log n) in decoder charge" does not cover it.

**Fix.** Replace L-141's body with: "**An observer's ordered output costs Ω(n log n) in its charge, except dense `seq`.** For an S-observer, a sequence-valued return of n items decoded by `dec_q` is charged at least `‖R‖_u + n·⌈log₂(n + 1)⌉ + 1` by its decoder, unless `dec_q` is `seq(pos)` on an input with `Dense(pos, R)` (Δ7-1). This covers every `sort(col)` output and every `seq(pos)` output whose positions have gaps, do not start at 0, repeat, or are not `Int`s. A sequence encoded in the query by LET-CAT pays the same order in E₅ (C-5.6 Fix 55). `nest_map` and `nest_set` carry the same charge for grouping. An O(n) "scan in order" bound is met only by a template that produces dense positions at a cost within the bound. Frozen C-4.12, C-5.6 and C-6 had no such row (V4-C12 line 91)." Add **L-146 (new) [Def]**: "**Operation-return decoders are not charged.** FS-12.6's `work_H` has no term for `dec_o` (C-4.12 lines 1276–1282); only `obs_H` charges a decoder (`dec_q`). An operation's ordered or grouped return is therefore charged only through its output queries. Pre-existing since C-4.12; recorded here, not changed." Add L-146 to §7 and a "none expected" row to the prediction.

### R17C7-S2. "No hidden sort" rests on a false premise [IA; Text]

**Where.** Δ7-1(c), line 108: "`Dense` holds only if the query itself produced positions `0..n−1` … So Δ7-1 removes the decoder's ordering charge only where the template has already paid for the order."

**Counterexample [CEx-hand].** S is a set of `Int` keys with an observer `sorted()`. Run: insert 3, 0, 2, 1 (and in general any run whose key set is `{0..n−1}`). The template stores `Key(k)` and the observer query is `Q(k, k) :- Key(k)` with `dec_q = seq(1)`. On this run `Dense(1, R)` holds; the query did no ranking and the template maintained no order, yet the decoder charge is `‖R‖_u + n + 1`. Nothing was "already paid".

**Why the mechanism is still sound.** Sorting n distinct `Int`s that form `0..n−1` really is O(n) by direct addressing, which is exactly the pass Δ7-1(c) describes. And under μ = wc the bound must hold on **every** relevant run, so the template above still grades n log n (runs with keys outside `0..n−1` are non-dense). So no grade is gained unfairly, but the stated reason is wrong, and a grader relying on it ("if `Dense` holds, the template must have paid somewhere") would look for a charge that does not exist.

**Fix.** Replace the "No hidden sort" paragraph with: "**No hidden sort [IA].** `Dense(pos, R)` certifies that the order is recoverable by direct addressing, which costs O(`‖R‖_u`) (the pass above) and uses no comparison; the charge pays for that pass and assumes nothing about how the positions arose. A comparison sort of arbitrary keys never becomes cheaper: on a non-dense input the frozen charge applies. Because grades quantify over every relevant run (FS-12.9), a template gains from Δ7-1 only if its observer's input is dense on every such run, which in practice means the template maintains a position head or an order structure whose cost E₇ and `work_H` charge (L-114)."

### R17C7-S3. 0-based `Dense` against the language's 1-based sequences [Text]

**Where.** Δ7-1(c) `Dense` (positions `0..n−1`). Frozen C-5.6 Δ5, M-in: `in(Seq(c̄) ∋ [x̄₁, …, x̄_n]) := {(i, x̄ᵢ) : 1 ≤ i ≤ n}`; `WF_Seq` checks `1 ≤ p ∧ p ≤ n` (C-5.6 lines 808, 818).

**Failure scenario.** S has `set_list(xs : Seq(Str))` and observer `get_list()`. The natural template stores `ARG_1` as is (positions `1..n`) and decodes with `seq(1)`: never dense, so graded n log n against an O(n) bound, although the same template, outputting `p − 1`, is O(n). Every grader and every challenge author who follows the language's own convention hits this; U-36 mentions only walk counters "that start at 1", not that the language's own sequence encoding does.

**Fix.** Either (a) define `Dense` over `1..n` to match M-in and `WF_Seq` (Lean: `denseRange n := (List.range n).map (fun k => Val.int (Int.ofNat (k + 1)))`; the conservativity proofs do not depend on the offset; F-031's "0..n−1" names the idea, not a forced constant), or (b) keep `0..n−1` and add to Δ7-1(c): "M-in encodes sequences at positions `1..n` (C-5.6 Δ5); such a column is not dense, and a template outputs `p − 1`, which E₇ charges O(1) per tuple." and widen U-36's text to cite M-in. (a) is preferred: it removes a trap at no cost.

### R17C7-S4. Δ7-6 adds assumptions it says it does not [Text]

**Where.** Δ7-6, line 161: "the declared crash model may be either one **at a declared write granularity** … The granularity is part of the deployment declaration (Δ-P3(i)). This makes no new assumption."

**Defects and scenarios.**
1. **Unbounded granularity.** Nothing bounds the declared granularity by the block. A deployment can declare "FA-2 at 1 MiB granularity" (each 1 MiB write lands whole or not), a multi-block atomic-write assumption no current device class guarantees, and a backend relying on it (a redo log with a commit record spanning blocks, no checksum) is then "correct under FA-2".
2. **Proof transfer.** Frozen FA-2 and the Lean crash models (`CrashSubset`, `fmTorn`, `Persistence/Device.lean`) are per pending write = per block. A backend proved at block granularity has fewer crash outcomes to handle than one at sector granularity; the reading does not say that the backend's proof must be at the declared granularity (or finer). A deployer can declare "FA-2 at sector granularity" for a device and cite a block-granular proof.
3. **TornDetect restated.** C-6 line 972 defines TornDetect by "the backend's per-**block** check". "TornDetect is then per sector" is a different assumption (a per-sector check).
4. **Declaration changed.** Line 656 ("its crash model (FA-2 or FA-2T) and its corruption model") gains a field, but §0.0's table does not list a replaced cell.

**Fix.** Replace Δ7-6's sentence with: "**Reading of "FA-2 or FA-2T" [Def; C-7 Δ7-6].** Wherever C-6 says "FA-2 or FA-2T" (lines 529, 607, 609, 656, 1363), the declared crash model is one of them **at a declared granularity g**, where g divides the block size (g = the block by default). At granularity g, a pending block write is the list of its g-unit writes, each an FA-2 (or FA-2T) pending write. TornDetect at granularity g [Assum; a per-unit form of Fix 95] is: every torn landing of a g-unit leaves content that the backend's per-unit check rejects. A backend proved at granularity g covers a deployment declared at granularity g′ only if g divides g′. The deployment declaration (line 656) reads "its crash model (FA-2 or FA-2T) at a granularity g, and its corruption model, if any". Round 2's per-sector tearing (`regression-C6/SUMMARY.md` line 41) is FA-2 at sector granularity." Delete "This makes no new assumption"; add line 656 to §0.0's table.

### R17C7-S5. Prediction B.2's count does not identify its items [Text]

**Where.** `PREDICTION-draft.md` lines 45, 54: "Every other item keeps its baseline verdict: the other 67 of the 74 … **Miss if** any of the 67 changes verdict."

**Defect.** 74 − 7 = 67 counts B.1's **rows**. B.1 names V4-C12, V4-C3, V4-C4, P-A5, P-B2 "and round-2 tearing cases (PB2-*)", V4-I6, V4-I7, V4-I3, V4-C7: at least 10 items, plus an open set. A changed verdict on, say, V4-I3 or a PB2 case is then both "in B.1" and possibly "one of the 67". Pre-registered falsifiers must name their set.

**Fix.** In B.1, give each row exactly one item id from the 74 (split row 6 into I6, I7, I3; replace "PB2-*" by the named round-2 items, or drop them if they are outside the 74). Recompute: "the other 74 − k items", and list k's ids in B.2.

### R17C7-S6. μ = am is not covered by the machine-checked conservativity [Text; Src]

**Where.** Δ7-1(d): "**every coop or nc grade check that passes on C-6 passes on C-7**" [MC-C7]. The Lean checks `gradeCoop6`/`gradeNc6` are FS-12.9's μ = wc checks (docstrings, `Charge7.lean` lines 290, 307). FS-12.9 also has μ = am (C-4.12 line 1351; MC-T16 is stated "for each μ ∈ {wc, am}").

**Failure scenario.** A grader of an amortised claim (CG3-style "`append` at μ = am", C-6 line 1187) cites `C7.gradeCoop7_of_gradeCoop6` for conservativity; the theorem does not mention μ = am.

**Fix.** Write: "every μ = wc coop or nc grade check … [MC-C7]. For μ = am the same holds, because the am inequalities are sums of the same per-event charges and `obs_H` only decreases [IA]." Optional: prove it against C-4.12's `gradeAMCoop` if that check is reachable from the C6 model.

### R17C7-N1. L-144's citation and scope

"R2-P-A5 lines 62, 86, 97" (copied from F-031 line 127): `validation/results/regression-C6/R2-P-A5.md` has 48 lines; its relevant lines are **9, 33, 44**. In `regression-C5/R2-P-A5.md`, lines 62, 86, 97 are blank, the corruption clause and L-105. Fix: cite `regression-C6/R2-P-A5.md` lines 9, 33, 44. Also, "There is no witness-free route, because observers have no witness (C-5.6 L-105)" needs L-105's actual ground: the proof's hashes for a historical tree size are not stored and need iteration within one evaluation. Write "when the Θ(log n) words are not stored and need iteration within one evaluation (C-5.6 L-105)". Note in passing that frozen C-5.6 line 1673 calls `inclusion_proof` an observer while `regression-C5/R2-P-A5.md` line 47 says A5 lists it as an operation (a pre-existing inconsistency; not C-7's to fix, but L-144 should cite the operation reading).

### R17C7-N2. Δ7-6's line list

§0.0's table, row Δ7-6: "C-6 lines 529, 607, 609, 656, 958". `grep -n "FA-2 or FA-2T"` finds 529, 607, 609 ("FA-2 (CrashSubset) or FA-2T"), 656, **1363** (L-131). Line 958 is the FA-2T definition ("proved under FA-2 or under FA-2T"). Fix: "529, 607, 609, 656, 1363; anchored after block A94 (lines 968–973)".

### R17C7-N3. FAITH7 counts

Rows in the table: F7-INH, F7-1a…F7-1f, F7-2…F7-6 = **12**. Status: 4 MATCH, **8** NOT-MODELLED. Fidelity: 3 EXACT, 1 DEV, 1 inherited, **7** NOT-MODELLED (F7-1e, F7-1f, F7-2..F7-6). Fix §Counts.

### R17C7-N4. RAM argument wording

"`w_H ≥ log₂ n`, which holds because R is stored": R is the observer query's result, not a stored head. Write "because R is materialised in w_H-bit words, so `n < 2^{w_H}`". Also say that on a non-dense input the decoder spends the pass **and** the sort but is charged only the frozen row; the pass is O(`‖R‖_u`) and the frozen row already contains `‖R‖_u`, so the difference is a constant factor, as for every [Fix] charge.

### R17C7-N5. OBL-7.5 is cheap

Set-extensionality: `Dense` and `decCharge7` read `R` only through `dedup R` up to `Perm` and its length, so two lists with equal element sets give permuted `dedup`s. Antitone in u: `cellsR` is antitone (C-4.12's FAITH row) and `(dedup R).length` does not depend on u. Both are a few lines in `Charge7.lean`. Renaming invariance needs the C43 renaming action on `Val` and is fine to leave [IA]. Fix: prove the first two, or say why not.

### R17C7-N6. Conditional pre-registration

B.1 row 1 and B.3 are "conditional on C7-Show". C7-Show is a freeze condition, so its result exists before the final `PREDICTION.md` is committed. The final file should state the resolved prediction (V4-C12 accommodated, informal; or Δ7-1 withdrawn and the row "unchanged") rather than a conditional.

---

## 3. Checks by scope item

### 3.1 Δ7-1: definition, checkability, exploits, conservativity, Lean

- **Well defined.** `Dense(pos, R)` is a property of the set R and one column: the `pos`-components form a permutation of `Int` `0..n−1` with n = |R|. It reads no Ident, no order on Idents and no representation datum. Tuples too short or with non-`Int` positions fail it (Lean `getD pos .bot`). It is decided by the **decoder** (a host mechanism, FS-11.2), not by an L₅ formula; that matches F-031's "checkably", and the decoder already decides `seq`'s distinctness test the same way.
- **Checkable within the charge [IA, agreed].** One pass over R with an n-slot table: each `pos` cell is read once (in `‖R‖_u`), the bound test `0 ≤ k < n` is O(1) after reading k, and slot collision is O(1). Total O(`‖R‖_u` + n) = O(`‖R‖_u`) since `|R| ≤ ‖R‖_u` (`C7.length_le_cellsR`). Large `Int` positions cost their cells, which are in `‖R‖_u`. The decoder's O(n) scratch is the same order as the frozen sort's; decoder scratch is not in `space_H` (C-4.12 line 1284) under either rule.
- **Exploits tried.**
  - (a) Positions computed cheaply in E: every rank of arbitrary keys needs either a position head / order structure (maintenance charged in `work_H` at update time) or LET-Σ counting (quadratic); the range-sum row and `ser` on `Int` are ledger items (C-6 line 330), so E₅ has no cheap rank primitive. A walk along a stored successor relation is the legitimate route (order paid at insertion); its E₅ cost (IFP/TC charges, K1) is what C7-Show must check.
  - (b) Dense data by coincidence: possible (R17C7-S2), but the O(n) charge is then genuinely the cost, and wc grading removes any advantage unless density holds on every run.
  - (c) Client-supplied positions: only where S's own operations take positions (insert-at-index); maintaining density under middle insertion costs O(n) renumbering in `work_H`. No gain.
  - (d) Charge on a `⊥_dec` result: excluded, since a dense input passes the distinctness test (`C7.dense_colDistinct`, `C7.seq_run_dense`).
  - (e) Operation returns: decoders there were already free (R17C7-S1); Δ7-1 changes nothing for them.
- **Conservativity.** Pointwise `decCharge7 ≤ Dec.charge` by induction including composition (`C7.decCharge7_le`). Only `obs_H` changes (`C7.evCharges7_rel`, with `rfl` on the other components, which also confirms that `evCharges7` is a faithful copy of `evCharges6`). Grade transfer for wc coop/nc with and without the length test: proved. am: see R17C7-S6.
- **C-6 theorems used by the accommodation relation.** Non-vacuity (MC-T16, `K_blob` against `R_hash`) rests on A6-w and `wbits` violations by `put`s (C-4.12 line 1958); `slowfail_grade_false5` is a `work_H` violation. Neither uses an observer decoder, so lowering a decoder charge cannot make them vacuous. Th-G decoder equivariance: outputs unchanged (`Dec.run` reused). `probe_𝔅 ≤ E` (L-140) and `costE6_up` do not involve decoders. A grep of `C5/`, `C6/` and `C43/` for `.seq` finds uses only in the decoder library, M-in and Th-G output lemmas, none in a cost lower bound.
- **Renaming invariance, set-extensionality, antitone in u.** Agreed [IA]; the last two are easy to prove (R17C7-N5).
- **Lean faithfulness (statement level).** `Dense` = `List.Perm` of `(dedup R).map (getD pos .bot)` with `(List.range n).map (Val.int ∘ Int.ofNat)`, n = `(dedup R).length`: exactly the text's definition, read on R as a set. `decCharge7` on `.seq pos` / `.rel R` is `cellsR u R + (dedup R).length + 1` if dense, the frozen row otherwise; composition as FS-11.2; every other row falls through to `Dec.charge` (so `sort` keeps its value, Δ7-1(b)). The grade checks quantify over every C6-model template and reference, so they specialise to F₇'s. Inherited deviations (F-L6: the model's logic is a superset) are stated in FAITH7 F7-1d. **Re-check:** errors=0, 289 MB, 3 s.

### 3.2 Text deltas: byte checks and line numbers

| Item | Check | Result |
|---|---|---|
| Δ7-1(a) old `seq(pos)` row | equal to C-4.12 line 1193 | **exact** |
| Δ7-1(a) new row | first two cells identical to old; only the charge cell changes | correct |
| Δ7-1(b) old `sort` cell "as `seq`" | in C-4.12 line 1194 | **exact** |
| Δ7-1(c) anchor "Composition `d₂ ∘ d₁` is charged …" | C-4.12 line 1200 | correct |
| Δ7-5(b) old K9 cell | exact suffix of C-6 line 338 (before the closing `|`) | **exact** |
| Lines 409, 411 | "Resolution [Eng; Fix 96]" and "**Label.** … It is **not** the literal reading" | correct |
| C-6.3 lines 107, 191, 433 | K9 row; "This is the literal reading of frozen FS-12.5"; RC-37 | correct, but RC-37 is **also** in frozen C-6 line 1136 (R17C7-B1) |
| Δ7-6 line list | R17C7-N2 | partly wrong |
| L-142's C-4.12 lines 956, 976 | H2 and MO3 | correct |
| L-143 | L-118 (revised/amended, C-6 lines 1249, 1255), D8′ (line 742) | accurate; D8′ protects Idents only |
| L-144 | Fix 96 mechanism accurate; citation wrong (R17C7-N1) | partly |
| L-145 | Δ7-1 unmeasured and provisional | accurate |
| L-141 | R17C7-S1 | overclaims |
| K9 correction vs line 411 | the new cell is consistent with line 411 | resolves line 338, **not** line 1136 |

### 3.3 Scope against F-031 §9

Adopted: R7-1 (Δ7-1, F2), R7-2 (L-141), R7-3 (L-142), R7-5 (L-143), R7-7 (Fix 96 kept; L-144; K9 cell), R7-9 (Δ7-6). Carried: R7-4 ledger with forcing test; **R7-6 not adopted, with the consequence stated (L-117 stands; FS-16's crash kinds, classes, `delayed(δ)` and SC-1m untestable in round 5)**, repeated in §7 and in the prediction; R7-8 ledger; R7-10–R7-12 protocol; R7-13 construction; R7-14 process (freeze preconditions); R7-15, R7-16 ledger. This is exactly the briefed set; nothing extra is adopted. The R7-7 reversal is recorded as ledger (F3) and not adopted [Eng, orch.], as F-031 classifies it.

### 3.4 Prediction draft against Stage C

- Each addition (Δ7-1..Δ7-6) and the non-adoption of R7-6 has a row with kinds of case, expected movement (or "None expected"), and a counter-result: **met**.
- Δ7-6 states "Route by which Stage D could test it: none in C-7": **met** (P2's expressibility clause).
- Falsifiers are real for Δ7-1 (1), (2), (4), Δ7-2, Δ7-3, Δ7-4, Δ7-5. Δ7-1 (3) is a model-consistency check, not a falsifier of the prediction (harmless). Δ7-6's counter-result is close to vacuous, which is honest given "no route".
- Defects: R17C7-S5 (blanket set ambiguous), R17C7-N6 (conditional). With S1's fix, add a "none expected" row for L-146.
- Commit timing: draft only; the final file must name the final blob SHA-256 and be committed no later than the freeze commit: **pending**.

---

## 4. Stage C completeness (PROTOCOL as amended by P2)

| Condition | State |
|---|---|
| Complete specification (incl. permitted mechanisms) | **met by reference** (C-6 v1 + deltas); subject to B1, S1, S4 text fixes |
| Non-vacuous accommodation relation | **met** (inherited; MC-T16 unaffected, §3.1) |
| Lean formalisation of core definitions | **met** for Δ7-1 (`Charge7.lean`, re-checked errors=0); **pending** tracking (file untracked) |
| Adversarial review, findings recorded | **this file**; pending orchestrator disposition of B1, B2, S1–S6 |
| Faithfulness table, `check_table.py --strict` exit 0 on tracked tree | **pending**: exit 0 only on a scratch index (both FAITH7 and C-7.md); must be re-run after commit; FAITH7 counts wrong (N3) |
| Forcing status for every addition; provisional shown or withdrawn | statuses assigned (**met**); Δ7-1 is F2 and **unmet until C7-Show** (independent grade of V4-C12 under Δ7-1, which must also confirm the walk's E₅ cost) |
| Pre-registration committed by the freeze commit | **pending** (draft; S5, N6) |
| Evaluator benchmark, passed and recorded | **recorded** (`Bench/BENCH.md`, `60f9753`) for E₆ = E₇. Caveat for the orchestrator: B1(a)'s reference cross-check on the tiny state peaked at 3026 MB, over the 3000 MB cap; whether the cap applies to the cross-check needs a ruling |
| A0–A6 checker, output recorded (hard precondition) | **unmet** (B2): output exists untracked; self-assessed as short of P2-2 read strictly; needs commit plus acceptance or a shortfall amendment |

## 5. Verdict

**Not ready to freeze.** Δ7-1's mechanism holds up: it is well defined on R as a set, its check fits its charge, it cannot make any ordering cheaper than direct addressing really is, it is conservative (wc proved, am by an obvious argument), and its Lean model is faithful at statement level. The blocking items are a text inconsistency that C-7 claims is absent (B1, a one-cell fix) and the A0–A6 hard precondition (B2, a process decision). C7-Show remains the gate for Δ7-1 itself. S1–S6 should be fixed in draft 2; none needs a new mechanism.
