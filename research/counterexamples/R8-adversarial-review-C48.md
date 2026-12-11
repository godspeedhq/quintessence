# R8 — Adversarial review of candidate C-4.8

Reviewer: R8 (adversarial; aim: invalidate C-4.8; no stake in it).
Scope: `foundations/candidates/C-4.8.md` (2230 lines, read in full), R7's review, F-018 to F-021, the tracked Lean tree under `formal/lean`, and `scripts/check_table.py`. The sealed repository was not read. Nothing outside this report was edited, and nothing was committed.

Classification tags:
- **[CEx-hand]**: an explicit counterexample, checked by hand.
- **[Lean reading]**: a Lean statement read and compared with its clause.
- **[Script]**: a mechanical check that I ran.
- **[Text]**: an argument from the candidate's own text.

Severity:
- **Major**: blocks freezing.
- **Minor**: needs a local edit before freezing.
- **Note**: no edit is required.

---

## 0. Mechanical baseline [Script]

| Check | Result |
|---|---|
| `python scripts/check_table.py foundations/candidates/C-4.8.md` | `checked 274 claiming rows; 0 cite undeclared names`, exit 0 |
| `lake build` (from `formal/lean`, with `~/.elan/bin` on PATH) | `Build completed successfully (370 jobs)`; warnings are deprecations only |
| `Audit*.lean` `#print axioms` | No `sorryAx`. The C48 declarations use only `propext`, `Classical.choice` and `Quot.sound` |
| `git grep` for `sorry`, `axiom`, `native_decide`, `admit` in tracked Lean | Mentions in comments only |
| Status-token recount, Part A (270 rows) | MATCH 174, MPL 11, ENC-DONE 18, ENC-OPEN 8, PARTIAL 13, PART-B 13, NOT-MODELLED 13, ABSENT 17, ABSENT-SHOULD 3. **Agrees with the status block** |
| Status-token recount, Part B (97 rows) | YES 58, YES+ 14, CHECK 10, NO 1, OPEN 7, OPEN-SHOULD 7. **Agrees with the status block** |
| Claiming rows: 174 + 18 + 82 = 274 | Agrees with the checker's count |
| Audit-scope gap: `audit_c43.sh` scans only C43 `{Core, Logic, L0, LogicInv}` | The audit patterns (sort, min/max, Fact matches, fresh) have no hits in `C45/Core.lean` or in `C43/Phase2/Repair.lean`'s `metaCommitR`. **Benign** |

---

## 1. Scoreboard

| Id | Finding | Class | Severity | Counts against |
|---|---|---|---|---|
| U-1 | D4's restricted sentence is still false: allocator choices carry information about discarded, non-durable states into `ok(M)` (R7 T3 relocated) | CEx-hand | **Minor** (text edit; defect under the §0.0 rule: shown false) | C-4.8 (sentence rewritten in C-4.7/C-4.8) |
| U-2 | [Fix] 20 / FS-12.12 driver commit `register([[Bool]] × m, owner)` is ill-defined at `m = 0` (MO1 needs `k ≥ 1`; Lean `register` needs `rs ≠ []`); `S_KV` has `m = 0` | Text + Lean reading | **Minor** (defect: ill-defined) | earliest candidate carrying the sentence (the driver commit is C-4.5 [Fix]); recorded here |
| U-3 | FS-4.3's new sentence "TC of the IFP encoding, whose stages are subsets of `D_s̄`" and F18-1's argument (2) are false for the unary encoding F18-1 itself writes | CEx-hand | **Minor** (defect: shown false) | C-4.8 |
| U-4 | `Spec.failSame` is cited as a **new** Lean artefact on MATCH row C-13-TOT; it is not declared anywhere. The checker skips it because its last segment has no `_` (R7 T10 reintroduced, one row) | Script | **Minor** | C-4.8 |
| U-5 | C-13-TOT MATCH cites `Spec.closed` per subject, but `SKV_not_closed` refutes it for `S_KV`; the right predicate is `closedA`. The priority vectors are unnamed; `STR_prio` is unwritten | Lean reading | **Minor** (row) | — |
| U-6 | C-13-OBS and C-13-OPS are MATCH "by type", but FS-13 `Out` now nests while Lean `SOut` is flat (C-4.8 concedes this itself in L-72) | Text + Lean reading | **Minor** (row) | — |
| U-7 | B-T22a-coop YES+: `kmap_grade_coop` is proved for one allocator instantiation (`KMapT.σ₀ := σ0 7 8 9 10`); FS-12.10/A6 quantify over every allocator | Lean reading | **Minor** (row; also overstatement) | — |
| U-8 | B-T24 YES+ rests on `STR`, whose faithfulness row S-TR is MPL (`STR_prio` unwritten) | Lean reading | **Minor** (row) | — |
| U-9 | The checker can be passed vacuously: 11 or more MATCH rows have no checkable lemma name, 45 citations in 27 rows resolve by suffix to several models, and names with `?`, CamelCase names and names inside formula backticks are skipped | Script | **Minor** (process) | — |
| U-10 | D7: "must establish `j ≥ a` from durable data … otherwise it faults" is presented as an [IA] consequence of D2 and FA-4; it is a sufficient design, not a requirement. Persisting the mark is a device action outside `M.prog`/`M.repair`, which conflicts with the fifth serial bullet | Text | Note | — |
| U-11 | M8-3 omits the cost model's `CoopT.WK : St → …`, which still reads the full state | Lean reading | Note | — |
| U-12 | Re-check rule (4)'s list is incomplete after M8-1: every Step/invoke theorem changes machine (MC-T2b(b′), MC-T2c, MC-T5(b), MC-T6′, MC-T10b, MC-T11, MC-T14′(b)(d), MC-T21(c), MC-T28(a) observer, the accommodations). Status condition (4) subsumes this | Text | Note | — |
| U-13 | `thG_obs_H5` (B-T10b(b)) concludes only for state-based `Allocator`; G1b's "every allocator" for FS-14 needs `state_alloc_realises` [IA] | Lean reading | Note (overstatement) | — |
| U-14 | C-4.2-QUERY: `outSorts_some` proves `Nodup x̄` only, not "ū's variables are among x̄" | Lean reading | Minor (row) | — |
| U-15 | C-4.2-TERMS cites "cases `sortOf_*` (six cases)"; only `sortOf_var` and `Term.sortOf_ren` exist | Script | Minor (row) | — |
| U-16 | C-9.2-HYP: "spec: `DepHyp` fields equal (a)–(g)" names no field lemma; only `depHyp_g` exists, for (g) | Script | Minor (row) | — |
| U-17 | C-10.1 cites **new** `Ext`, which is not declared (`mem_GK`, `mem_CK`, `mem_PK` exist) | Script | Note (row wording) | — |
| U-18 | B-PH lists `resolveR_slot_alpha` as **new**, but F-017 proved it and C-6-PH-CODE says so | Text | Note | — |
| U-19 | C-14-TMPL "spec `lamDisjoint`" cites a definition, not a lemma; C-13-INV "vec per subject" names no vector | Script | Minor (rows) | — |

No core-semantics defect was found: admission, transitions, result payloads and E₀ verdicts were all attacked, with the result in §3.

---

## 2. R7 attacks re-run against C-4.8

| R7 | Subject | Status in C-4.8 | Evidence |
|---|---|---|---|
| T1 | MC-T22(a) false (RHash put charge) | **Closed** | `rh7Step` put: `time = 1 + cells k + cells v + cells(v_old)`, and `wlive` excludes `v_old`, as §3.6 states. `kmap_grade_coop`: `gradeCoop RHash7 KMapT cw cMap (fun _ => 1) ρ = true` for every `cw ≥ 1` and every `KVStep` run, with `cMap = 32`. `kmap_space_coop` gives `space_H ≤ 3·space_R` (M8-4) [Lean reading]. Residue: single allocator (U-7) |
| T2 | D2 evidence cited for backends it does not cover | **Closed** | `serial_D2_eq` and `TraceE` match C-16.4-D2EQ. The conclusion gives `SysReach`, clean, `RecE`, `≈` reachable and `a ≤ rest.length`. `trace_traceE`, `traceE_sysReach` and `trace_sysReach5` give the projection [Lean reading] |
| T3 | D4 sentence false | **Relocated** (U-1) | Narrowed to "content of every non-fault response comes from durable states"; still false through allocator choices |
| T4 | Deduplication remedy false | **Closed** | Marker head: `register([[Bool]], owner)` plus a final `name(s_req, #(i, 1))`. A retry fails MO9 (the name is taken). The batch is atomic, so the marker and the effects land together. The register mints exactly one Ident [Text + Lean reading of `applyOp` `.name`] |
| T5 | Repair rule needs the lost `a` | **Closed in substance**; Note U-10 | The persisted release mark makes `a` durable. The obligation is phrased too strongly, and it creates a device-action tension with the serial bullets |
| T6 | `accH_acc` stated as fact | **Closed** | `accH_acc` and `accHR_iff_accR` proved. `HAllocator : (Hist, St, …) → choices` matches C-0-ALLOC-HIST [Lean reading] |
| T7 | MC-T10b missing hypothesis | **Closed** | π·Γ = Γ hypothesis stated in MC-T10b and G1b; Lean statement carries it |
| T8 | `ram_to_refmodel` false as worded | **Closed** (restated as obligation) | — |
| T9 | De-amortised resizing remedy false for `wlive` | **Closed** (restated as obligation) | — |
| T10 | MATCH tokens without checks | **Partially reintroduced** (U-4, U-5, U-9, U-15, U-16, U-19) | All backticked lemma-style names exist ([Script]: checker exit 0). But `Spec.failSame` is missing and hidden from the checker, and several MATCH rows pass vacuously |
| T11 | §0.0 count | **Closed** (method), see §7 | The count now applies the stated definition |
| T12 | Under-report | Closed | — |
| Headline overstatements | §0.0 / §4.2 phrasing | **Mostly closed** | "Converging core" is withdrawn. Two remaining overstatements are in table rows (U-7 YES+, U-13) |

---

## 3. Attacks on text new since C-4.6

### 3.1 RHash `put` charge
Closed; see the T1 row above. Instance checked: a `put(k, v)` overwriting `v_old` with `cells(v_old) = 50` and `cells(v) = 1` is charged time `1 + cells k + 1 + 50`, and `wlive` drops by 49. `RHash7_antitone` holds. **Survives.**

### 3.2 D4 restriction (U-1) [CEx-hand]
D4 now says that the content of every non-fault response comes from durable states. Counterexample:
1. The FS-0 allocator may depend on the full history, including states later discarded by a crash (FS-0, FS-16.6, L-11).
2. The allocator is chosen so that it mints Ident 999 at the next commit iff the in-flight, non-durable post-state `σ_{n+1}` had property P. That state is then lost in a crash, so `σ_{n+1}` is never durable.
3. After recovery, a client submits a commit that mints one Ident and returns it as `ok(M)` with `M = [999]` or `M = [1000]`. Comparing the payload against literal 999 by equality reveals P.

The response content therefore depends on a non-durable state. **Edit:** add "except allocator choices (FS-0; L-11)" to D4's sentence and to L-60. This counts as one non-core defect (shown false).

### 3.3 Marker-head deduplication
Closed (T4 row). Every alternative I tried fails as the text predicts:
- naming a non-MO1 `#(i, 1)` fails MO9 on every attempt;
- a batch with no mint has no `#(i, 1)`.

**Survives.**

### 3.4 Persisted release mark (U-10)
D7 has an implementation persist the release mark `a` before it releases a quiescent response, and FA-4 requires repair to "establish `j ≥ a` from durable data … otherwise fault".
- A backend that tracks `a` by another sound means (a monotone counter in the commit block itself, say) is not required to fault. The sentence is sufficient, not necessary. It should be labelled a design choice, not an [IA] consequence.
- Persisting the mark for a release with no commit is a device write that is in neither `M.prog` nor `M.repair`. The fifth serial bullet forbids device writes outside them, so MC-T26/MC-T28 evidence does not cover such a backend unless the mark write is modelled as part of `M.prog` (a commit of the empty transaction).

**Edit:** one sentence under D7. Note only.

### 3.5 `W_K(θ, F, arg)` alloc-free typing
`TmplV` and `tmplV_forb` match C-11.2-FORB, and `acc_view_corrected` transfers all four accommodations [Lean reading]. No proved template uses an `Alloc`-reading `W_K`: all have `W_K = ∅`, and `K_blob` reads `F` only. The cost model's `CoopT.WK : St → …` still takes the whole state (U-11); M8-3 should list it. **Survives.**

### 3.6 FS-13 `Out` nesting sentence (U-6)
FS-13 now allows nested set-of-sets observer outputs (the M-out decoders `nest_map` and `nest_set`). Lean `Spec.obs` and `Spec.ops` return the flat `SOut`, which C-4.8's own L-72 states. C-13-OBS and C-13-OPS still claim MATCH "by type". The text is fine; the rows are inadequate (§6).

### 3.7 MC-T8′(f) reachable-Γ narrowing
`frozen_guards_constant` takes exactly these hypotheses: `Reachable σ₀`, a frozen `V_K` owned by `p_K`, no grant whose heads meet `V_K`, and `Steps`. Its conclusion is that guards over `V_K` are constant and are `SELF` guards. `_acc` specialises this to `σ_g`. The narrowing to reachable Γ is accurate, and every blocking use has Γ = σ_g. **Survives.**

### 3.8 FS-4.6 E8-1 (L-75)
Accepted. "Compositional" and "polynomially bounded" are undefined. It is right to count this against C-4.7 and to record T-UPG as imprecise. **Survives** as an honest limitation.

### 3.9 Driver commit at m = 0 (U-2) [Lean reading]
FS-12.12 / [Fix] 20 gives the coop driver commit as `register([[Bool]] × m, owner)`, with m the number of distinct `fresh(k)`.
- For `S_KV`, `m = 0`, so the commit is `register([], owner)`.
- MO1 requires arity list length `k ≥ 1`. Lean `Core.lean` `register` requires `rs ≠ []`, and `driverScript_zero : driverScript 0 = [.base (.register [] .owner)]`.
- So the commit fails, and the "first event" of every `S_KV` coop run is ill-defined.

C-12.9-COOP's PARTIAL note ("for `S_KV`, m = 0 and it changes no charge") hides this. **Edit:** "if m ≥ 1, the first event is …; if m = 0 there is no driver commit". One non-core defect (ill-defined).

---

## 4. Divergence adjudications

| Divergence | C-4.8 verdict | R8 judgement |
|---|---|---|
| F18-1 TC start tuple | TEXT right; model wrong (M8-1, `tcReachC`) | **Correct verdict.** Argument (1) is decisive: the model includes `i = 0` with an unchecked `s̄`. But argument (2) and the new FS-4.3 sentence are wrong (U-3, below) |
| F18-2 nest decoders | MODEL wrong (order-dependent, concatenates groups) | **Correct.** `nestMapC_spec` and `nestSetC_spec` state the FS-11.2 grouping exactly [Lean reading] |
| F18-3 `W_K` reads `Alloc` | TEXT fix (W_K alloc-free; `rz` may read it) | **Correct.** No proved result depends on the old typing; L-73 records the residue. M8-3 should add `CoopT.WK` (U-11) |

**U-3 [CEx-hand].** F18-1's encoding is unary: `X(ȳ) ← φ(s̄, ȳ) ∨ ∃z̄ (X(z̄) ∧ φ(z̄, ȳ))`.
- Take `φ = [TC_{x,y} y = y](len("ab"), 5)`, with `D = {"ab", 5}` and `D_Int = {5}`.
- Every stage of the unary IFP is `{5}`, which is a subset of `D_Int`. So the IFP reading makes the atom **true**.
- FS⁸'s text makes it **false**, because `val(s̄) = 2 ∉ D_Int`.
- The model's `tcReach` literally *is* this unary IFP (`ifpLoop cands (edge s b || …)`). That is why "stages ⊆ D_s̄" does not rescue the model.
- Only the binary (pairs) encoding `X(x̄, ȳ)`, read at `(s̄, t̄)`, agrees with the text.

**Edit:** say "the binary (pairs) IFP encoding" in FS-4.3 and in F18-1's adjudication. The verdict (TEXT right) is unaffected.

`tcReachC = if s ∈ cands then tcReach … else []`. Since `cands ⊆ D` contains no `⊥`, this also gives the no-`⊥` condition and matches M8-1. `tcReachC_iff_stmt` has the same path statement as F-018's `tcReach_iff_stmt`, and `tcReach_iff_false` is the divergence witness [Lean reading]. `TmplTCAgree` covers ops, guards (under the `Asig` proviso), `Q`, `inv` and η-inv. F-021 states that other principals' code is in the run class and its TC verdicts do change, and that the machine over `L0C` is not instantiated. C-4.8 carries both facts honestly in L-71 and M8-1.

---

## 5. Lean faithfulness audit

### 5.1 Part A sample (48 rows; statements read against clauses) [Lean reading]
Rows where the statement equals the clause:
- **C-0 to C-3:** C-0-LITS (`litsI_spec`, `litsR_spec`); C-0-ADM (`admissible_iff`); C-1.2-SORTS (`storable_iff`); C-1.3-LT (`ltV_str`/`else`/`prefix`); C-1.4-CELLS (`cellsV_int`/`str`/`else`, `bitlen_spec`); C-1.4-TUPLE (`cellsT_spec`); C-1.4-ARGS (`tooBig_spec`); C-1.4-W (`wCells_spec`); C-1.4-FX (`rdCells_spec`); C-3-REGC (`regc_spec`).
- **C-4:** C-4.1-CTX-C (`cvocab_iff`); C-4.2-WF (`progOK_iff`, `codeOK_iff`); C-4.3-WIT (`witRel_spec`); C-4.3-UARG (`evalT_arg_oob`); C-4.3-UVAR (`env0_bot`); C-4.3-SERR (`atomIn_spec`); C-4.3-SORTED (`numBound_spec`, `mem_domS`, `mem_dom`); C-4.3-IFP (`evalD_ifp_first`, `ifpStage`); C-4.3-OUTD (`evalT_unrestricted`); C-4.5-STATEC (`stateC_iff`).
- **C-6 and C-7:** C-6-MINTS (`mints_other`, `mintReqs_spec`); C-6-H1 (`H1_iff`); C-6-H2 (`H2_iff`); C-6-NOOTHER (`metaCommit5_spec`); C-6-MO7 (`applyOp_grant_iff`; the extra `g ∉ alloc` conjunct is noted in the row); C-6-RESULT (`invoke_outs`); C-7-2 (`wellShaped_iff`); C-7-5 (`firstFail_spec`); C-7-7 (`mem_deltaFacts`, `applyΔ_spec`); C-7-9 (`fuel_spec`).
- **C-11 and C-12:** C-11.1-SPH (`resolveS_meta`/`inv`, `runScript_slot_fail`); C-11.1-INST (`instantiate_spec`); C-11.1-OBJ (`inst_lits`); C-11.2-OUT (`nestMapC_spec`, `nestSetC_spec`); C-11.2-FORB (`tmplV_forb`); C-12.3-BITS (`bitsRun_spec`); C-12.6-WORK (`workH_s24`/`s7`); C-12.6-SPACE (`spaceH_spec`); C-12.6-OBS (`obsH_spec`); C-12.7-TCR (`costE_TC_i`/`iv`); C-12.7-FREE (`costE_tc_free`).
- **C-13, C-14 and S-:** C-13-SIG (`Sigma_def`); C-14-RUNS (`runs_owner`; the exclusion is vacuous on an unresolvable batch, which is harmless); C-14-KR (`KReach_spec`); C-14-A0 (`A0_iff`); C-14-A1 (`A1_iff`); C-14-A2 (`A2_def`); C-14-A4 (`A4_def`, adding a `sortsMatch` domain the text implies); C-14-A5 (`A5_def`, as weak as the text); C-14-T1 (`T1_def`); C-14-T2 (`T2trans_def`); S-TB (`STB_insert_dup`); S-CL (`listFn_sort`).

Inadequate in the sample: C-4.2-QUERY (U-14), C-4.2-TERMS (U-15), C-9.2-HYP (U-16), C-13-OBS/OPS (U-6), C-13-TOT (U-4, U-5), C-13-INV and C-14-TMPL (U-19). Per-row verdicts are in §8.

### 5.2 Part B sample (27 rows) [Lean reading]
Rows that match:
- **Allocation and persistence:** B-ALLOC-conv (`accH_acc`, `accHR_iff_accR`); B-T26h-eq (`serial_D2_eq`, `TraceE`); B-T26-proj (`trace_traceE`, `traceE_sysReach`, `trace_sysReach5`); B-T26 crash rows (`persist_crash_event_eq`).
- **Frozen guards and verdicts:** B-T8f-cor (`frozen_guards_constant`, `_acc`); B-T8 (`frozen_noninterference`, `inv_gpg`, `foreign_verdict_dependence_L0`).
- **Generality and accommodations:** B-T10b non-vacuity (`not_accHR_cl5`, `thnv_regFI`, `thnv_regFI_H`); B-M8-xfer (`acc_nest_corrected`, `acc_view_corrected` for the four templates, `accR_of_accRV`, `not_acc_clV`); B-T22c-coop (`slowfail_work_violation`; one allocator suffices for a negative result).
- **Meta-commits:** B-T2c-meta (`metaCommitR5_ren`, an equality); `fail_label_choice_indep_meta`; `obs_idents_alloc`.
- **C45 results:** `C45.exposure_bound`; `C45.sovereignty` (`respOf = okM []`, exact post-state, same alloc); `acc_alloc_history`; `C45.meta_setextR`; `C45.no_store_wide_brick`; `acc_gr5`; `acc_kv_kmap5`; B-T14c (`fuel_exhaustion`, whose C43 version matches MC-T14′(c)).
- **Templates:** `tmpl_vectors_tr`.

Row-level problems:
- B-T22a-coop (U-7) and B-T24 (U-8).
- B-T10b(b) `thG_obs_H5` (U-13, Note).

### 5.3 Task 3(a): the 14 rows whose backticks were removed [Script]
- `bt.py` diffed C-4.8 against C-4.6.
- Every removed backtick is one of two kinds:
  - **Spec notation:** `cells_u`, `live_X`, `WIT_j`, `D_s`, `V_K`, `C_K`, `G_K`, `P_K`, `time_R`, `wlive_R`, `space_R`, `work_H`, `Arg_o`, `Ret_o`, `Fail_o`, `Inv_S`, `Runs_*`, `S_KV`, `S_TB`, `S_GR`, `T_KV`, `K_map`, `K_slowfail`, and others. None of these is declared in Lean (`git grep` count 0).
  - **A rename whose new name exists:** `minted_once` → `minted_once_invoke`, `evalD_ifp` → `evalD_ifp_first`, `thnv_*` → `*R`, `*_nonvacuous` → `*5`, `tau_inj` → `TauInj`, `WK_matches` → `WKMatches`, `TKV_cost` → `costU_TKV_le`, `KSlow_*` → `gamma_ge`.
- In every affected row, at least one other named check is a real declaration.

**No removal hides a missing Lean artefact.** Some of these rows are weak for other reasons: C-12.5 and C-13-* are "by definition/type", and C-10.1's `Ext` is U-17.

### 5.4 Task 3(b): corrected definitions cited
The MATCH and ENC rows for TC, nesting and template views cite `tcReachC`, `tcReachC_iff_stmt`, `L0C`, `nestMapC_spec`, `nestSetC_spec`, `TmplV` and `tmplV_forb`. None cites the old `tcReach`, the old `nest*` or `Tmpl` decoders as faithful; the old names appear only as divergence witnesses. **OK.**

### 5.5 Task 3(c): named lemmas
| Lemma | Row | Verdict |
|---|---|---|
| `acc_tr5` | B-T24 YES+ | The statement is `AccR mrun5 .frozen .strict .strict genesis STR`, which is correct for the model. But `STR`'s priorities have no faithfulness proof (S-TR is MPL; `STR_prio` is unwritten). **YES pending S-TR** (U-8) |
| `kmap_grade_coop` | B-T22a-coop YES+ | Correct for `KMapT.σ₀ = σ0 7 8 9 10` only. **Not "stronger than target"**: the target quantifies over allocators (U-7) |
| `accH_acc` | B-ALLOC-conv, C-0-ALLOC-HIST, C-14-ACC | **Matches** |
| `serial_D2_eq` | B-T26h-eq, C-16.4-D2EQ | **Matches** |

---

## 6. Can `check_table.py` be gamed? [Script]

Yes. The checker is sound for what it checks (names exist), but it passes all of the following:
1. **Vacuous rows.** Rows whose checks cell holds no lemma-shaped backticked name pass unconditionally:
   - C-12.5 ("by definition of RefModel");
   - C-13-OPS and C-13-OBS ("by type");
   - C-13-ID and C-13-PRIN ("by definition");
   - C-12.0 ("by signature");
   - C-11.2-REP ("by construction");
   - C-13-INV (unnamed "vec per subject");
   - C-9.2-HYP (prose "spec: DepHyp fields…");
   - C-5.2-2 to C-5.2-6 ("as above").
2. **Last segment without `_` or prime.** These names are never looked up: `Spec.failSame` (missing; U-4), `Ext` (missing; U-17), `tcReachC`, `TraceE`, `TmplV`, `RHash7`, `lamDisjoint`. Of 132 such tokens on claiming rows, most are fields or constructors, but two are cited as **new** artefacts and do not exist.
3. **Names with `?`** fail `IDENT` and are skipped (`srt?_bot`, `srt?_some`, `uniq?_congr`, `ident?_eq`). All four exist, by luck rather than by check.
4. **A statement inside the backticks** (`accH_acc : AccHR …`, `correct_correctEq : …`) fails `IDENT` and is skipped.
5. **Wildcards.** `sortOf_*` is skipped; only `sortOf_var` and `Term.sortOf_ren` exist (U-15).
6. **Suffix resolution across models.** 45 citations in 27 claiming rows resolve to several namespaces. Examples:
   - `fuel_exhaustion` resolves into C4, C41, C42 and C43;
   - `step_good` into five models;
   - `query_locality`, `eval_generic` and `mem_live` into four each.

   A row could cite a superseded model's lemma and pass. I spot-checked B-T14c, where the C43 lemma matches.
7. **Escaped `\|`** shifts cells. **Note cells** are never checked, though several rows put their real evidence there.

**Recommended minimal hardening** (not done here, since I may edit only this report):
- check every backticked token whose head is a Lean identifier, with or without `_`, after stripping `: …`, `?` and `*`;
- reject MATCH rows whose checks cell contains no resolvable declaration unless the row is explicitly tagged `by-type`;
- warn when a suffix resolves to more than one model.

---

## 7. §0.0 convergence count

I re-derived the counts from C-4.7's table, R7, F-018 to F-021 and C-4.8, under the stated definition: "shown false, ill-defined, or unable to discharge a blocking theorem", counted against the earliest candidate in the attacking round's scope.

| Candidate | C-4.8's claim | R8 recount | Comment |
|---|---|---|---|
| C-4.2 to C-4.6 rows | carried from C-4.7 | **Agree** | C-4.6's 5 match R7 T2, T7, T8, T9 and T10. C-4.5's "≥ 6" matches F-016 D1, F-014, and R7 T1, T3, T4 and T5 |
| C-4.7 core | 0 | **Agree** | F18-1 is a model divergence (the text was right) |
| C-4.7 non-core | ≥ 2 (F18-3, E8-1) | **Agree**, with a caveat on attribution | C-4.8 notes that both date from C-4/C-4.1. The rule says "in the attacking round's scope", and F-018 attacked C-4.7. Acceptable |
| C-4.7 overstatements | 1 (F19-4) | Agree | — |
| **C-4.8 (this round)** | — | **core 0; non-core ≥ 3**: U-1 (D4 still false), U-2 (driver commit ill-defined at m = 0), U-3 (FS-4.3 IFP sentence false). **Overstatements ≥ 2**: U-7, U-13. U-4 is table bookkeeping of the T10 kind, so it counts as a 4th non-core defect if T10's precedent is followed | C-4.7's prediction (new text keeps carrying defects at a steady rate) holds again, at a lower rate: 3–4 against 5–6 |

C-4.8's stated count is **verified as correct for C-4.7 and earlier.** It does not and cannot include this round.

---

## 8. Per-row verdicts for inadequate rows

| Row | Claimed | R8 verdict | Reason and minimal fix |
|---|---|---|---|
| C-13-TOT | MATCH | **PARTIAL** | `Spec.failSame` does not exist; it is encoded by the `Outcome` type, so say that. Cite `closedA`, not `closed` (`SKV_not_closed`). Priority vectors are unnamed; `STR_prio` and the KV/GR equivalents are to be written |
| C-13-OBS | MATCH | **ENC-OPEN** (or PARTIAL) | Lean `SOut` is flat; FS-13 `Out` nests (L-72) |
| C-13-OPS | MATCH | **ENC-OPEN** (or PARTIAL) | Same reason, for `Ret_o` |
| C-13-INV | MATCH | **MPL** | The "vec per subject" is not named; name the vectors |
| C-9.2-HYP | MATCH | **MPL** | Only (g) has a lemma (`depHyp_g`); (a)–(f) need a named field-by-field spec, or the row should say "by definition, inspected" |
| C-4.2-TERMS | MATCH | **MPL** | Six `sortOf_*` case lemmas are cited; only `sortOf_var` exists |
| C-4.2-QUERY | MATCH | **PARTIAL** | `outSorts_some` gives `Nodup x̄` only; the inclusion of ū's variables in x̄ is unchecked |
| C-14-TMPL | MATCH | **MATCH with exception** | The check is a definition, not a lemma. Acceptable only if relabelled "by definition, inspected" (I inspected it, and it matches) |
| C-10.1 | MATCH | MATCH (wording fix) | Drop "**new** `Ext`"; the sets are top-level `GK`, `CK` and `PK`, and their `mem_*` lemmas exist |
| B-T22a-coop | YES+ | **YES with exception** (not YES+) | Proved for one allocator instantiation. It needs ∀-allocator, or an Ident-renaming invariance of `gradeCoop`, before YES+ or "stronger than target" can stand |
| B-T24 | YES+ | **YES conditional on S-TR** | `acc_tr5` is proved for `STR`, whose §3.4 priority faithfulness is MPL |
| B-T10b(b) | YES | YES with note | State-based allocators only; FS-14 "every allocator" goes through `state_alloc_realises` [IA] |
| B-PH | OPEN | OPEN (fix wording) | `resolveR_slot_alpha` exists (F-017); it is not new |
| C-12.9-COOP | PARTIAL | PARTIAL (fix note) | "m = 0 changes no charge" should read: "at m = 0 the driver commit is ill-defined (U-2)" |

All other sampled rows (48 in Part A, 27 in Part B) are adequate as claimed.

---

## 9. Verdict

**Freezable after listed minimal edits, given the listed Lean obligations.**

No core-semantics defect was found. Every Lean citation resolves, the build is clean and axiom-free, and the three divergences were adjudicated in the right direction. The remaining defects are local text edits:
- **E1 (U-1):** exempt allocator choices in D4's sentence and in L-60.
- **E2 (U-2):** "if m ≥ 1" in FS-12.12 / [Fix] 20, and the C-12.9-COOP note.
- **E3 (U-3):** "binary (pairs) IFP encoding" in FS-4.3 and in F18-1's argument (2).
- **E4:** the row edits in §8 (13 rows).
- **E5 (U-10):** one sentence on D7's mark as a design choice and on its device-write status.
- **E6 (U-11):** add `CoopT.WK` to M8-3.

The Lean obligations C-4.8 already lists (M8-1 machine over `L0C`, M8-3, M8-4, S-TR `STR_prio`, the MPL rows) remain obligations. Add the ∀-allocator `kmap_grade_coop` to them.

## 10. Table sign-off

**Signed with listed exceptions.**
- **Signed:** all Part A MATCH/ENC-DONE rows and all Part B YES/YES+/CHECK rows, except those listed below.
- **Not signed:** C-13-TOT, C-13-OBS, C-13-OPS, C-13-INV, C-9.2-HYP, C-4.2-TERMS and C-4.2-QUERY (Part A). Each needs the downgrade or fix in §8.
- **Signed only at the lower status:**
  - B-T22a-coop, at YES with the single-allocator exception;
  - B-T24, at YES conditional on S-TR;
  - C-14-TMPL, as "by definition, inspected".

The self-declared non-signable rows (MPL, ENC-OPEN, PARTIAL, ABSENT, NO, OPEN, OPEN-SHOULD) are out of scope for signature, as C-4.8 states.

The mechanical gate passes (`check_table.py` exit 0). Under PROTOCOL Stage C, that gate is necessary but, as §6 shows, it does not show that a row is adequate.
