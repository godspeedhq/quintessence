# R10: adversarial review of candidate C-4.10

Reviewer: R10 (adversarial; aim: invalidate C-4.10; no stake in it). The status block names R10 as the only table signer.

Scope:
- Read in full: `foundations/candidates/C-4.10.md` §0, §1.0, FS-0, FS-16.3, §4 preamble and re-check rule (4), §4.3, §4.0.1, §5 (L-71 to L-86) and Appendix A. Parts A and B were read by targeted extraction of every claiming and L0-only row.
- Also read: R9, F-022 to F-024, `scripts/check_table.py`, and `validation/PROTOCOL.md` Stage C.
- Lean: the git-tracked Lean tree at 681882d, read for the statements named below.
- Not read: the sealed repository. Untracked `formal/lean/Quintessence/C412/` was not opened and is not evidence.
- Nothing was edited except this report, and nothing was committed.

Tags:
- **[CEx-hand]**: a hand-checked instance.
- **[Lean reading]**: a Lean statement or definition read and compared with the text.
- **[Script]**: a mechanical check that I ran.
- **[Text]**: an argument from the candidate's own text.
- **[IA]**: my informal argument.

Severity:
- **Major**: blocks freezing as the status block is written.
- **Minor**: needs a local edit.
- **Note**: no edit is required.

---

## 0. Mechanical baseline [Script]

| Check | Result |
|---|---|
| `python scripts/check_table.py foundations/candidates/C-4.10.md --verbose` | `checked 201 claiming rows; 0 fail (0 vacuous); 0 ambiguous and 0 older-model citations (warnings)`, exit 0. **Agrees** with the end of part B |
| Part A token recount (`grep -c '\| TOKEN \|'`, l. 1862–2143) | MATCH 136, MATCH-L0 22, MPL 13, CHANGE 8, ENC-DONE 17, ENC-DONE-L0 4, ENC-OPEN 9, PARTIAL 15, PART-B 13, NOT-MODELLED 13, ABSENT 17, ABSENT-SHOULD 3; 270 rows. **Agrees** |
| Part B token recount | YES 42, YES+ 4, CHECK 2, YES-L0 19, YES+-L0 5, CHECK-L0 8, NO 3, OPEN 7, OPEN-SHOULD 7; 97 rows. **Agrees** |
| Arithmetic | Claiming rows: 136 + 17 + 42 + 4 + 2 = 201. Signable part A: 136 + 17 + 13 + 3 = 169. **Agrees.** The transitions from C-4.9 in §0.0 reproduce both columns |
| L0-only rows against §4.3 items 26–32 | All 26 part-A and 32 part-B L0-only rows are named there |
| `[by-def]` rows | The 8 rows of Appendix A.1 |

---

## 1. Scoreboard

| Id | Finding | Class | Severity | Counts (§0.0 rule) |
|---|---|---|---|---|
| **W-1** | The machine C-4.10 signs against is not FS¹⁰'s machine at the budget check, and the re-check lists omit what M10-1 and M10-3 invalidate. `budgetHit` compares fuel with `L.cost` (`C43/Core.lean:757–760`), and `C48.L0C_cost : L0C.cost = L0.cost`. So the L0C machine's admission at step 9 is E10-1's uncorrected cost. Every L0C port through `C410.invoke_congr` uses `budgetHit_shape sameShape_L0C` (`Congr.lean:216`; `TR.lean:175`). `SameShape` includes `L1.cost = L2.cost` (`Congr.lean:67`), so it becomes false once M10-1 lands. The same holds for `C411.EquivC` (`L0C_cost_eq`), MC-T6′ and MC-T8′(b)'s cost conjuncts, and MC-T8′(g)(ii). Separately, `C411.AccRCC`'s A1(ii) (`S.Sigma`) and T2 (`Framework.lean:506–514`) read `C43.eval`, so M10-3 changes the relation of B-T12, B-T20, B-T23 and B-T24. §4.3 items 31 and 32 list only the cost and specification rows. Status (4) ("listed by name in §4.3") and §0.2 item 6 ("§4.3 names every theorem that still needs an L0C re-check") are therefore false | Lean reading | **Minor** (text); the Lean work is real | **1 non-core defect** (shown false; the V-2 kind, relocated) |
| **O-1** | Three claims say M10-1 changes no proved result: §0.0 ("it changes no proved result … [IA, F-021 `k*_tcAgree`]"), the §6 IA row ("M10-1 and M10-3 change no proved result") and §0.0's "small to moderate". `k*_tcAgree` covers template formulas only. The accommodations and every K-reachability result quantify over foreign commits with arbitrary guards, including granted guards with a TC atom inside a count, sum or IFP, whose budget verdict M10-1 changes. Sketch [CEx-hand, not machine-checked]: at a state like `C49.Cex.l0c_admission_differs`'s `sV`, take a granted guard `#x:Int.[TC_{u,v} v = v](len("ab"), x) = 0` with `b0` equal to the corrected E₀. The (CNT) row of `costE_CNT` counts the tuple `x = 5` under `evalD` but not under `evalDC`, so the uncorrected cost is one higher. The L0C machine vetoes by budget an invocation that FS¹⁰ admits. L-80 concedes the channel; what is overstated is the conclusion drawn from it | IA + Lean reading | Minor | **overstatement 1** |
| **W-2** | Table rows claim L0C checks they lack (T10 kind). The machine rule is applied to cited lemmas but not to `thm T` checks, nor to the *contents* of C410/C411 names. (a) Rows whose `thm` points at an L0-only part-B row: **C-3-MODE** MATCH (thm MC-T3 via B-T3-perm, YES-L0); **C-4.3-SERR** MATCH (thm MC-T25; B-T25 YES-L0); **C-4.3-EVAL** MATCH (thm MC-T25(a), and its Note says so); **C-16.2-EV** ENC-DONE (thm MC-T28(a), (b); every B-T28* row is L0-only, and C-16.3-D4 is ENC-DONE-L0 for the same reason). Borderline: C-1.1-ORD (MC-T2c; B-T2c-reach is YES-L0), and C-2.1-FACT and C-2.6-OBS (MC-T1 without saying which part; B-T1a is YES-L0). (b) **C-9.2-HYP** MATCH `[by-def]` cites `C43.DepHyp`, whose (g) field (`hg`) is stated over `zsOf`, i.e. `mintReqs L0` (`C43/Dependence.lean:59–63`). That is not "logic-free", as the Note claims. `C411.Dep.DepHyp` (over `L0C`) exists and should be cited. (c) **B-T12, B-T20, B-T23, B-T24** YES (and B-ALLOC*, C-14-ACC) rest on `AccRCC`, whose T2 and A1(ii) read `C43.eval`. C-14-T2, S-CONV and C-13-SIG read MATCH-L0 for exactly that reason. For the visible templates the two agree (TC-free; `k*_tcAgree`), but no glue lemma is cited. (d) C-2.8-TRANS's Note says B-T2b-b is YES-L0; it is YES (`C411.Dep.invoke_setext`) | Lean reading + Text | **Minor** (rows) | **1 non-core defect** (T10 kind, one per round) |
| W-3 | The checker can still be gamed with the new tokens (§5). All seven fabricated rows pass, exit 0: an L0-only lemma as MATCH; Model-C4.5's `inv_meta` as YES; an L0-only token citing a non-existent name; two `[by-def]` rows "listed" only because Appendix A *mentions* their ids (in A.1's prose, or in A.2); an ambiguous name; a `thm`-only claim. Warnings do not fail | Script | Minor (process) | — |
| W-4 | Status inconsistencies. Status (3) says "M8-1, M8-2 and M8-4 are done", but §4 preamble and §4.3 item 22 say M8-4 is done on L0 only, with M8-4 on L0C open; status (3)'s list of required edits omits that. Part A's count says "§4.3 items 27–32"; it should say 26–32. The C-4.9 row of §0.0 omits F-024 under "Attacked by" | Text | Minor | — |
| W-5 | D-2 survives (§3.2). Its label "Decision"/"Def" understates it: it is the only faithful encoding of FS-0, not a choice | Lean reading + IA | Note | — |
| W-6 | D7's epoch-qualified index survives as a sufficient design only with two unstated conditions (§4.1) | CEx-hand + IA | Note | — |
| W-7 | Appendix A.2's bridge rests on inspection. I confirmed it: `C48.evalDC` repeats `C43.evalD` verbatim except `.tc`. One-line `rfl` case lemmas would make machine rule (e) mechanical | Lean reading | Note | — |

**No core-semantics defect was found.**
- Core: 0. Non-core: ≥ 2 (W-1, W-2). Overstatements: 1 (O-1).
- C-4.10's prediction of 1 to 3 non-core defects holds.
- Six consecutive rounds have now found no core text defect.

---

## 2. R9's attacks re-run

| R9 item | Status in C-4.10 | Evidence |
|---|---|---|
| V-1 (Tmpl's script principals) | **Closed** | C-11.2-REP and C-14-TMPL are ENC-DONE, with `ScriptByOwner` and `k*_scriptByOwner`; C-14-ACC's Note carries R9's exception |
| V-2 (rule (4) incomplete) | **Closed for M8-1; relocated to M10-1/M10-3 (W-1)** | The five R9 items and E10-1 are added. The completeness claim now fails one model edit later |
| V-3 (B-T11-utv Note) | **Closed** | — |
| V-4 (rows claiming checks they lack) | (a)–(d) **closed**. The **kind is reintroduced** at the machine level (W-2) | §0 and §6 |
| V-5 (checker gameable) | **Partly closed** (hardening applied); new routes found (W-3) | §5 |
| V-6 ("one evaluator fix") | **Closed in text** (§0.0 assessment 1, L-71, D-1). **Recurs one level down**: L0C versus FS¹⁰ at the budget (W-1, O-1) | §3.1 |
| V-7 (D7 index) | **Closed** ("qualified by recovery epoch"); Note W-6 | §4.1 |
| V-8 (do not narrow to reachable Γ) | **Closed** (not adopted; L-85; B-T11-utv stays NO) | — |
| V-9 (C-12.5) | **Closed** (Note and Appendix A.1 exception) | — |
| R9-E1 to E4 | **All applied.** E1's residue is relocated (W-1) | — |

---

## 3. D-1 and D-2

### 3.1 D-1 and the machine rule: the rule is unsound as a test of "evidence about FS¹⁰" [Lean reading]

1. **Clause (c) is a namespace test.** It accepts "a C410 or a C411 name". But `C411.AccRCC := AccRLA L0C (metaCommitRL L0C) AdmAllocC` embeds `A1` (`defined : … S.Sigma …`) and `T2` (`eval κ (postS F) p0`), both over `C43.eval`.
   - So a YES row can rest on L0-evaluated content while passing (c).
   - This matters only for subjects or templates with TC, so nothing proved is wrong. But the rule's guarantee ("every check … stated on the L0C machine") is not delivered (W-2(c)).
2. **`thm T` checks are not covered.** The rule speaks of "every check it names". The editor did not propagate part-B tokens into part-A `thm` checks, so four claiming rows rest wholly or partly on L0-only rows (W-2(a)).
3. **The L0C machine is not FS¹⁰'s machine.**
   - Its budget (FS-7 step 9) uses `C43.costE` with `evalD`. D-1's own argument ("the two machines admit differently on a reachable state, so a result about one is about a different admission relation") applies verbatim to L0C versus FS¹⁰ (O-1 sketch).
   - Status (4) handles this correctly ("as corrected by M10-1 to M10-3"). The table, the machine rule, rule (4), §4.3 and §0.2 do not.
   - Rule (d)'s cited basis, `C410.sameShape_L0C`, includes cost equality and will be false after M10-1. `scope_L0C` uses only `refs` and survives. `live_L0C` goes through `live_shape sameShape_L0C` and needs re-proof against a cost-free shape relation.
4. **Can a MATCH row rest on L0-only evidence under the rule? Yes.** Three routes:
   - a `thm` check (W-2(a));
   - an L0 definition reached through a non-logic field, which is how C-9.2-HYP's `hg` reaches `mintReqs L0` (W-2(b));
   - a C410/C411 wrapper around a C43 evaluator (W-2(c)).

   The checker sees none of these (W-3).

**Fix to the rule (text):**
- (f) a `thm T` check carries the token of part-B row T;
- (c′) a C410/C411 definition whose body calls `C43.eval`, `C43.evalQ` or `L.cost` makes the row L0-only in that conjunct, unless the row cites an agreement lemma for the formulas involved;
- restate rule (d) on a cost-free `SameShape`;
- define the L0C machine as including M10-1's cost, and treat the current C410/C411 instance as provisional.

### 3.2 D-2: not a hidden change of FS-0 [Lean reading + IA]

- **What FS-0 says.** An allocator makes an admissible choice of `k` Idents "for each commit", avoiding `Alloc ∪ live(F) ∪ lits(κ)`. The `k`, and the request keys, are the ones the semantics asks for: FS-7 step 6's mint queries, evaluated by FS-4.3.
- **What Lean has.** The allocator is `zf : (Nat × List Val) → Nat`, and admissibility is "`invoke` never returns `inadmissible`".
- **Why `AdmAlloc` was unfaithful.** It asks this of `invoke L0`, so the request list comes from the wrong evaluator. `AdmAllocC` (`C411/Alloc.lean:44`) asks it of `invoke L0C`.
- So D-2 is the faithful reading and the old class was the defect. "No FS text changes" holds: the §2 diff against C-4.9 shows only the FS⁹→FS¹⁰ rename and the evidence sentences in FS-0, FS-8, FS-12.7, FS-15 G1a and FS-16.3 D7.
- **M10-1 does not affect D-2.** `invoke` checks admissibility at step 6 (`Core.lean`: `if !admissible L σ … then .inadmissible`) and uses `L.cost` only at step 9.
- Note W-5: call D-2 an encoding with an [IA] obligation (it is FS-0's class), not a "Decision"/"Def".

---

## 4. Attacks on C-4.10's new text

### 4.1 D7 epoch-qualified index: **survives**; Note W-6 [CEx-hand + IA]

Re-run of R9's instance with epochs:
1. `(e0, 5)` is durable.
2. Crash; resume at σ₄, which starts epoch e1.
3. σ₅′ is committed as `(e1, 5)` and acknowledged, so `a = 5`.
4. Crash; the newest copy is corrupt.

The stale `(e0, 5)` is now distinguishable. But the sentence does not say:
- (i) that the epoch counter must be durable before the epoch's first release (a device write, hence inside `M.repair` by the fifth serial bullet);
- (ii) how an older-epoch copy `(e0, i)` is shown to be in the committed sequence. It is a member iff `i ≤` the resumption index of every later epoch, which needs those indices recorded.

It is sufficient if read as "accept only a copy whose (epoch, index) is lexicographically ≥ the newest readable (epoch, index)". Suggest adding (i) and that reading. No requirement changes.

### 4.2 Re-check rule (4) completed: **fails one edit later** (W-1) [Lean reading]

The M8-1 list is now complete as far as I can find: every [MC] result that unfolds `invoke`, a meta-commit's installation check, `Step`/`Reach`/`KReach`/an accommodation relation, or `evalQ` is named.

What is missing is the consequence of M10-1 and M10-3 for results that are **already** YES on L0C:
- `acc_*CC` and their history forms, through `invoke_congr` and `budgetHit_shape sameShape_L0C`;
- B-T2c-inv and B-T2c-meta, through `C411.EquivC` and `L0C_cost_eq`;
- B-T6's cost conjuncts;
- B-T8b's cost conjunct;
- B-T8g-ii (`L0C.cost`);
- B-T10b-op;
- for M10-3, every row on `AccRCC`.

Results derived from C44's logic-generic `…G` lemmas (the C410 core invariants, `inv_stateC`, the `tsysC` persistence theorems) survive any cost. B-T14b's Note already says so; the others should.

### 4.3 E10-1, M10-1 and M10-3 framing [Text + Lean reading]

**E10-1** is correct:
- `costE_C`, `costE_CNT`, `costE_SUM` and `costE_IFP` use `evalD` (`Costs.lean`), and `L0C_cost` holds by `rfl`.
- It is counted correctly: the text is right, so it is a model defect, and the counted defect is the false evidence sentence.

**M10-1** is understated (O-1). The edit is small, but it breaks the shared basis of the L0C ports (`SameShape`'s cost conjunct). The route is:
1. a cost-free shape relation;
2. a lemma `cost_eq_of_tcFree` (costE agrees on formulas whose evaluated subformulas are TC-free; the proof follows from `evalDC_eq_of_tcFree`);
3. re-running `invoke_congr` with a cost-agreement side condition.

**M10-3** is framed correctly for the visible subjects (their Inv_S and template κ are TC-free). Its reach into `AccRCC` (W-1, W-2(c)) is not stated.

### 4.4 L-80 to L-86 [Text]

| Limitation | Verdict |
|---|---|
| L-80 | Correct, but should add: "so the L0C machine's admission differs from FS¹⁰'s on such guards, and every L0C Step, Reach or Acc result is provisional until M10-1 (§4.3)" |
| L-81 | Correct (W-5 wording) |
| L-82 | Should name T2 and `AccRCC` |
| L-83, L-84, L-85 | Correct |
| L-86 | Correct; W-3 adds that warnings are not failures |

L-71's "the table is signed against [the L0C machine]" needs O-1's qualifier.

### 4.5 The C-4.9 count row [Text]

- Core 0; non-core ≥ 3 (V-2, V-4 as one T10-kind defect, E10-1); overstatement 1 (V-6). **Verified** against R9 §1 and the attribution rule.
- E10-1's sentence dates from C-4.8, and attributing it to C-4.9 follows the stated rule. **Agrees.**
- Minor: F-024 is missing from "Attacked by" (W-4).

---

## 5. Gaming the checker [Script]

I made a scratch copy with seven fabricated rows inserted before part B (`…/scratchpad/game.md`). Result: `checked 207 claiming rows; 0 fail (0 vacuous); 1 ambiguous and 2 older-model citations (warnings)`, **exit 0**.

| Row | Fabrication | Caught? |
|---|---|---|
| Z-1 | MATCH citing only `C43.frame` (L0-only per B-T5a) | **no** (warning only: "also in C44") |
| Z-2 | YES citing `C45.inv_meta` (Model-C4.5) | **no** (warning only) |
| Z-3 | MATCH-L0 citing `totally_fake_lemma` | **no**: L0-only rows are outside the gate (the editor's separate scan is not part of status (1)) |
| Z-4 | C-14-TMPL as MATCH `[by-def]` | **no**: `by_def_appendix` collects every row id *mentioned* anywhere in Appendix A, including the sentence "C-11.2-REP and C-14-TMPL are no longer tagged" |
| Z-5 | C-4.3-SUM as MATCH `[by-def]` | **no**: listed in A.2, not A.1 |
| Z-6 | YES citing unqualified `inv_meta` (6 declarations) | **no** (warning only) |
| Z-7 | MATCH with `thm MC-T25` plus `C48.evalC` | **no** |

**Hardening (minimal):**
- `--strict`, making warnings fatal, and status (1) should require it;
- read `[by-def]` ids from the first column of the A.1 table only;
- treat the L0-only tokens as claiming for existence;
- fail a claiming row whose `thm T` names a part-B row with an L0-only token;
- a deny-list of L0-machine heads (`C45.*`, `C44.*`, `C43.inv_*`, `C43.frame`, `mrun5`, `tsys5`, `KReachR`, `AccR`) on claiming rows, unless the Note says "for every L" and names the lemma's `L` parameter.

---

## 6. Faithfulness audit

### 6.1 Sample: 43 statements behind MATCH/YES rows anchored to L0C, or to every L [Lean reading]

**Statement equals the clause or target, on the machine named:**
- C410 core invariants: `inv_type`, `inv_type'`, `inv_id`, `inv_ent`, `defined_of_present`, `inv_uniq`, `no_resurrection`, `inv_seal`, `frozen_noninterference`, `AccGR.inv_fresh_meta` (every state, `metaCommitRL L0C`).
- C410 sovereignty and removal: `sovereigntyC` (the `respOf` conjunct is omitted, which is harmless: E10-4), `removal_admittedC`, `removal_by_grantorC`.
- Inv-STATE and holds: `C411.inv_stateC`, `inv_state_holdsC`, `holds_idSC`/`holdsC` (C-4.5-HOLDS).
- Equivalence and dependence: `C411.Dep.invoke_setext`; `C411.Dep.outcome_dependence`, whose conclusion `LabelEquiv`, `SetEq` Δ⁻/Δ⁺ and every charge equal is FS-9.2's.
- Accommodation and allocators: `C411.AccRCC`/`accRCC_iff`, `acc_kv_kmapCC`, `acc_alloc_historyC`, `accH_accC`, `accHRC_iff_accRCC`, `realiseC`, `thG_op_okCC`.
- MC-T8′ and MC-T21 on L0C: `foreign_verdict_dependenceC`, `exposure_boundC`, `Cex.q1_blocked_repairedC`, `Cex.z4_blockedC`.
- Persistence: `Persist.persist_ack_durableC`, `persist_no_reABAC`, `committed_iff_reachableC`.
- Corrected machine: `C48.tcReachC_iff`/`tcReachC_iff_stmt` (start tuple and every path tuple in `cands`: FS-4.3 exactly), `C49.stepL_L0_iff`.
- Generic in L: `metaCommit_spec`, `metaCommit5_spec` (stated for every L), `invoke_unknown`, `mintReqs_spec`, `C43.minted_once_invoke`, `C43.fuel_respected`, `C43.state_grant_requires_stateC`.

**Adequate with a note:**
- B-T8b's and B-T8g-ii's cost conjuncts, and B-T6's charges, are about `L0C.cost`, the uncorrected cost. The statements hold for any cost, so they survive M10-1 only if re-run; W-1.
- B-T12, B-T20, B-T23 and B-T24 are hybrids on T2 and A1(ii); W-2(c).

**Inadequate:** C-9.2-HYP's citation (W-2(b)), and the four `thm` rows (W-2(a)).

### 6.2 Appendix A.1 (every `[by-def]` row inspected)

| Row | Inspected | Verdict |
|---|---|---|
| C-2.7-GEN | `C43.genesis := ⟨[], genesisIds⟩` (`Core.lean:203`); FS-2.7 `σ_g := (∅, Gen)` | **Signed** |
| C-2.8-TRANS | `C49.StepL` (`MachineL.lean:58`): `inv` with `invoke L … zf = .ok σ' Z outs`; `mc` with `metaCommitRL L σ p ops M = .ok σ' M`. Admissibility is inside each, which return `inadmissible` otherwise. `C43.Res`/`C43.MRes`: only `ok` carries a state | **Signed with exception**: correct the stale Note (B-T2b-b is YES on L0C) |
| C-4.3-EVAL | `C48.evalC` is a non-`partial` `def` built on structurally recursive `evalDC`, so it is total; free variables read `.bot` via `env0` | **Signed as `[by-def]` only.** Drop "thm MC-T25(a)" or make the row MATCH-L0 (W-2(a)) |
| C-9.2-HYP | `C43.DepHyp0` fields ha1/ha2, hb–hf match FS-9.2 (a)–(f) (R9 confirmed). `hg` is over `zsOf` = `mintReqs L0` | **Signed with exception**: cite `C411.Dep.DepHyp0`/`C411.Dep.DepHyp` (same fields, `hg` over `L0C`); drop "logic-free" |
| C-12.0 | `C43.costU (u)`, `C43.cellsV (u)` | **Signed** |
| C-12.5 | `C45Cost.StepCharge`; R9 V-9 exception recorded | **Signed with exception** (as recorded) |
| C-13-ID | `C43.P2.Spec.ents` | **Signed** |
| C-13-PRIN | `C43.P2.Spec.prin` | **Signed** |

### 6.3 Appendix A.2 (every evaluator-bridge row inspected)

`C48/TC.lean:173–215` against `C43/Logic.lean:443–480, 756–775`:
- `evalDC` repeats `evalD` **verbatim** in the cases `rel`, `wit`, `xrel`, `eq`, `lt`, `invk`, `invkBot`, `neg`, `conj`, `disj`, `ex`, `all`, `ifp`, `count` and `sum`, with recursive calls to `evalDC`.
- Only `.tc` differs: `tcReachC` is `if s ∈ cands then tcReach … else []`.
- `evalC` and `evalQC` repeat `eval` and `evalQ` over `evalDC`, with the same `dom`, `numBound`, `tuples` and `noBot`.

Rows C-1.3-EQ, C-4.3-QUANT, C-4.3-IFP, C-4.3-CNT, C-4.3-SUM, C-4.3-INVK, C-4.3-UOUT and C-4.3-QSEM are **signed**. C-4.3-SERR is **signed** for its bridge half only, since its `thm MC-T25` is L0-only (W-2(a)). Note W-7: add `rfl` case lemmas.

---

## 7. §0.0 count for this round

- **R10 on C-4.10:** core **0**; non-core **≥ 2**:
  - W-1: the re-check-list completeness claims in status (4) and §0.2 item 6 are false for M10-1 and M10-3;
  - W-2: rows claiming L0C checks they lack, one T10-kind defect.
- Overstatements: **1** (O-1).
- C-4.10's prediction (1 to 3) **holds**.
- As in R8 and R9, every defect is in an evidence sentence or the table, not in an FS¹⁰ requirement.

---

## 8. Verdict

**C-4.10 is not freezable as its status block is written, but no core defect blocks it.** The core text (FS-1 to FS-11, FS-13, FS-14, FS-16) survives a sixth round with no core defect:
- R9's attacks are closed or relocated;
- D-2 is FS-0's faithful reading;
- "no FS text changes" holds by diff.

The defects are in the evidence apparatus:
- the machine rule is syntactic;
- the table is signed against a machine that still differs from FS¹⁰ at the budget check;
- the re-check lists stop one model edit short.

All the fixes are local.

## 9. Table sign-off

**Signed with exceptions** (against the L0C machine as built at 681882d, which is provisional until M10-1).
- **Not signed as tokened:**
  - C-3-MODE, C-4.3-SERR and C-4.3-EVAL as MATCH. Each becomes signable by dropping its L0-only `thm` check where the remaining checks suffice (C-4.3-EVAL, C-4.3-SERR), or else as MATCH-L0;
  - C-16.2-EV as ENC-DONE (it should be ENC-DONE-L0).
- **Signed with exceptions:**
  - C-9.2-HYP (re-cite `C411.Dep.DepHyp`);
  - C-2.8-TRANS (Note);
  - C-1.1-ORD, C-2.1-FACT, C-2.6-OBS (name the MC-T2c and MC-T1 part and its machine);
  - B-T12, B-T20, B-T23, B-T24, B-ALLOC, B-ALLOC-conv, B-ALLOC-core, C-14-ACC (state that T2 and A1(ii) read `C43.eval`, and cite the template agreement `k*_tcAgree` or a glue lemma);
  - C-12.5 (R9's exception);
  - B-T6, B-T8b, B-T8g-ii (state that the charges are `L0C.cost`, re-run after M10-1).
- **Signed:** every other claiming row in parts A and B (the 43-statement sample, R9's earlier signatures for rows whose statements are verbatim restatements, and the existence check), including all of Appendix A.2 and the A.1 rows C-2.7-GEN, C-12.0, C-13-ID and C-13-PRIN.
- L0-only rows are correctly unsigned. Their citations exist (the editor's scan), but they are outside the gate (W-3).
- The mechanical gate passes, and is still gameable (§5).

## 10. Freeze-readiness list

### A. Blocking text edits (C-4.11, or C-4.10 amended)

1. **R10-E1 (W-1, O-1).**
   - Add to rule (4) and §4.3 a new item: after M10-1, re-run every L0C result that uses `sameShape_L0C`, `budgetHit_shape`, `invoke_congr` or `L0C_cost_eq`. That is `acc_*CC` and the history forms, B-T2c-inv/meta, B-T6, B-T8b, B-T8g-ii and B-T10b-op. After M10-3, re-run every row on `AccRCC`. Results from logic-generic `…G` lemmas are exempt; say so per row.
   - Withdraw "M10-1 changes no proved result", or restrict it to logic-generic results.
   - Replace "small to moderate".
   - Qualify D-1, L-71 and L-80: the L0C machine is FS¹⁰'s except at the budget until M10-1.
   - Make status (4) and §0.2 item 6 true.
2. **R10-E2 (W-2).**
   - Machine rule: add (f) (`thm` inherits the part-B token) and (c′) (the contents of a C410/C411 wrapper count). Restate (d) on a cost-free shape relation.
   - Re-token the four rows; fix C-9.2-HYP and C-2.8-TRANS; annotate the accommodation, B-ALLOC* and cost-conjunct rows as in §9.
   - Recount (part A signable: 165 after the four re-tokens).
3. **R10-E3 (W-4).**
   - Status (3): M8-4 is done on L0 only; add "M8-4 on L0C" to its required edits.
   - Part A: "items 26–32".
   - §0.0: add F-024 under "Attacked by".

### B. Optional

4. **R10-E4 (W-6).** D7: epoch counter durable before the epoch's first release; lexicographic acceptance rule.
5. **R10-E5 (W-3).** Checker hardening (§5). Status (1) should require `--strict`.
6. **R10-E6 (W-5, W-7).** Relabel D-2 as an encoding with an [IA] obligation; add `rfl` case lemmas for `evalDC`.

### C. Lean obligations blocking under the current status block

7. **M10-1.**
   - A corrected `costE` over `evalDC` and `L0C.cost := it`.
   - A cost-free `SameShape`, and `cost_eq_of_tcFree`.
   - Then the re-runs of A.1: the four accommodations, E-Alloc, equivariance, MC-T6′, MC-T8′(b) and (g)(ii), MC-T10b′(i).
   - Then §4.3 item 31 (cost rows, `kmap_grade_coop_allC` over `AdmAllocC` with `gradeCoopS`; `workH_zf_indep`).
8. **M10-3** (`Spec.Sigma`, T2 with `evalC`), then the `AccRCC` rows; **M8-3** `CoopT.WK`; **M8-4 on L0C**.
9. §4.3 items 26–30: the 32 part-B and 26 part-A L0-only rows, by the named route.
10. §4.3 items 19, 20 and 25: `STR_prio` (B-T24, S-TR), the MPL rows (`*_inv_syntax`, `sortOf_*`), `query_vars_sub`, `SpecN`, the `*_prio` vectors, and the general `m ≥ 1` driver.
11. MC-T13 (item 16′).

### D. Carry as explicit limitations (not freeze-blocking if the status block is rewritten to say so)

- χ = nc: `NcRuns`, MC-T22(a-nc), (b), (c-nc), MC-T16. This is the highest spec risk; FS-12 has never been encoded under nc.
- MC-T15′ / T-UPG: needs E8-1's definitions first (L-75).
- MC-T11 ν = up-to-veto for every Γ (V-8, L-85).
- The should-targets (MC-T10b-fail, -own, MC-T10c-gen, MC-T17 to MC-T19, MC-T26(g)(iii), Th-K).

### E. Would a freeze with the Lean-open items recorded as explicit limitations be honest?

**Yes for the core text, with three conditions; not by freezing C-4.10 as it stands.**
- **The core is stable.** Six rounds without a core defect (four adversarial), and every recent defect is in evidence text. PROTOCOL Stage C requires a Lean formalisation of the core definitions, one adversarial round, and a passing gate; it does not require every theorem.
- Freezing honestly requires:
  1. **A new candidate whose status block states the relaxed conditions.** C-4.10's own conditions (2) to (4) are not met, and freezing under them silently would be dishonest.
  2. **A.1 to A.3 done.** They are small text edits.
  3. **M10-1 and the four accommodations re-run on the corrected machine before the freeze, or a limitation saying plainly** that no machine-checked admission or accommodation result covers FS¹⁰'s budget on guards whose counted, summed or IFP subformulas contain TC. M10-1 is the one Lean item I would not carry: it touches core admission, the edit is small, and without it the headline "accommodated on the faithful machine" is not literally true.
- C.9 to C.11 and all of D can honestly be carried as limitations, with **FS-12 under χ = nc flagged as unvalidated**. A freeze that includes FS-12 should expect a revision there.
