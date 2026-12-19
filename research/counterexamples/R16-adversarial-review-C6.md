# R16: adversarial review of candidate C-6 (draft 1)

Reviewer: R16 (adversarial; aim: break C-6; no stake in it). Object: `foundations/candidates/C-6.md` as committed at `67f4653`, a revision of frozen C-5.6 v1. Scope, as briefed:
1. soundness of the new definitions (Δ-K1 with Δ-safety, Δ-A1, Δ-A2, Δ-K5, Δ-K9);
2. the cost split Δ-K0, `hcost`, and `costGrade6_le`;
3. the FS-16 revisions Δ-P1 to Δ-P6 (crash kinds, SC-9, commit classes, the volatile class and `reset`, D2′, D3′, D4′, D8′, FA-8, FA-1′ with SC-8 and DurableRead, FA-6′ with SC-INT, FA-2T);
4. minimality;
5. consistency (Δ list, faithfulness-table plan, RC6 list, freeze conditions, §4 predictions);
6. integrity (labels, citations, Lean names, `foundations/frozen/`).

Inputs:
- **Read in full:** `foundations/candidates/C-6.md`; `research/findings/F-029-C6-requirements.md`; `validation/PROTOCOL.md`; `research/experiments/X-ORD/RESULT.md` (§0, §1, §3 to §5; §2 headers).
- **Read in part:** `research/experiments/E1-evalIx/RESULT.md` (§1, §4, §5 by search); `research/findings/F-028-stage-e-failure-analysis-C56.md` (headings, §1 to §3 by search); frozen C-5.6 (`ser`, Fix 49, the term-cost rows, LET-Σ, the faithfulness table rows C-6 cites, `FREEZE.md`); frozen C-4.12 (FS-4.3 including R-DOM, FS-4.5, FS-6 MO1 and MO5, `REL` modes, FS-8 Inv-SEAL and Inv-FROZEN, FS-12.4, FS-12.7 rows, MC-T3 and MC-T8′ rows).
- **Lean, read only:** `C5/Core.lean` (`Logic5.cost`, line 749 fuel test), `C5/InvokeUp.lean` (`invoke_up_L0E`, `hcost`), `C5/Cost5.lean` (`invoke_up_L0E5`), `C5/L5.lean` (`Formula`, `dom`, `eval`), `C5/Values.lean` (`leb`, `lebAux`, `serV`), `C5/Frozen.lean` (`inv_frozen`, `frozen_steps`, `frozen_writer_set_fixed`, `frozen_noninterference`), `C5/Persist5.lean` (`persist_no_reABA5`, `persist_no_resurrection5`), `C5/Coop5.lean`, `C5/RECHECK.md` (the RC-1 to RC-37 rows), `Persistence/Device.lean` (`applyW`, `CrashSubset`, `fmOrdered`, `fmTorn`), `C47Cost/Slowfail.lean` (search for IFP).

Constraints observed:
- `quintessence-sealed` was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened.
- One Lean file was written and checked: `formal/lean/Quintessence/Review/R16/ResetStable.lean` (§4). It was checked alone with `scripts/leancheck.ps1` under the `formal/lean/.leanlock` lock, which I took with `mkdir` and removed after the run: errors 0, peak 243 MB, 5 s. No `sorry`, `admit`, added axiom or `native_decide`. No `lake build`.
- No existing file was modified. Nothing was committed or pushed.

Tags:
- **[CEx-hand]** is a hand-checked instance.
- **[CEx-MC5]** is a counterexample kernel-checked on the C-5 evaluator. It is evidence about F₆ only where C-6 leaves the evaluated construct unchanged, which it does for every construct used.
- **[Text]** is an argument from the candidate's text or a cited text.
- **[Src]** is a reading of Lean source.
- **[IA]** is my informal argument.
- **[Known, UNVERIFIED (confidence)]** is a literature or systems fact cited from memory and not re-checked.

Classes are used as in R10 to R15:
- **Core:** a defect in FS text, so that a definition is contradictory, ill-defined or vacuous, or a stated guarantee is false as written.
- **Non-core:** a defect in the cost layer, the evidence apparatus, an assumption, a limitation or an outcome claim. Overstatements are counted here.
- **Editorial:** text that misleads but changes no requirement.

---

## 1. Scoreboard

| Id | Finding | Class | Blocks the Lean machine model? |
|---|---|---|---|
| **R16-C1** | **The MO5 reset-stability test is unsound.** FS-4.3's local domain (R-DOM) is `vals(S, refs(c)) ∪ consts ∪ mvals`. Deleting volatile facts shrinks the domain that every quantifier of `c` ranges over, so a constraint with only negative volatile references can hold before `reset` and fail after it. Kernel-checked on the C-5 evaluator: `∃x:Int. ¬V(x, x)` and `(∃y:Int. ¬R(y)) ∧ ∀x:Int. ¬V(x, x)`. The second has a universal, negative volatile reference, and the failure lands on the durable conjunct. Inv-STATE and Inv-CON "by reset-stability" are false, and `resetStable_sound6` (C6-V) cannot be proved | **Core** | **Yes** (M6-3, M6-6) |
| **R16-C2** | **`reset` breaks Inv-SEAL, MC-T3 and MC-T7 as stated.** C-6 says Inv-SEAL holds because "meta facts are untouched". Inv-SEAL constrains changes to **user** facts: "a commit changes `F\|{h}` only if it is an invocation of some `o` with `SEAL(h, o)`". [MC-C5] `inv_seal` and `frozen_writer_set_fixed` are stated over every `Step`, and C-6 adds `reset` as a `Step` constructor. A sealed, frozen, volatile head loses its facts with no invocation. RC-17 (permanence, sovereignty), RC-29 and RC-16 are missing from the RC6 list | **Core** | **Yes** (M6-3, M6-6) |
| **R16-C3** | **The binding floor `a*_κ` counts responses whose states an earlier crash discarded.** A `delayed(δ)` response whose grace expires **after** a crash that lost its state still enters `a*` at every later crash. After two crashes, D2′ (and SC-INT) can demand `j ≥ k` for a `k` that no longer exists in the committed sequence. The only compliant behaviour is then never to resume | **Core** | **Yes** (M6-7, `serial_D2c_eq6`) |
| **R16-C4** | **SC-9 does not follow from FA-1′(b).** FA-1′(b) guarantees on `ok` only writes made "through a handle that has been open continuously since before the write was issued". After `crash(proc)`, the recovery flush necessarily uses new handles, so its `ok` says nothing about the dead process's pending writes. SC-9's "the durable image … is then `applyW(d, p)` (under FA-1′(b))", SC-2p ("issued ⇒ proc-durable") and "Why no theorem is lost" all fail. A CoW trace breaks D1 after a later power crash. The same handle clause makes "FA-1 is FA-1′ in which `err` never occurs" false | **Core** | **Yes** (M6-7, C6-P(i)) |
| **R16-C5** | **SC-8 reads the durable image once, then leaves a stale cache in force.** FA-1′(c) lets the visible content of failed blocks differ from their durable content, and nothing makes the two converge. After SC-8(iii) recovers σ_j by DurableRead, the backend's next ordinary read sees the visible content of a discarded state. "D1 to D7 hold under FA-1′ + SC-8" is false. The trace is a CoW root slot | **Core** | **Yes** (M6-7) |
| R16-N1 | **FA-1′(b) contradicts the fsyncgate result it was introduced for.** A retry flush that returns `ok` after an `err` would, by (b), make the failed writes power-durable. That is exactly what `naive_retry_loses` (V3-C11, as reported) shows real kernels do not do. SC-8 stays safe in practice only because it reads by DurableRead | Non-core (assumption) | No |
| R16-N2 | **SC-8 and FA-8 are underspecified for delayed classes.** SC-8(i) cannot constrain responses that D4′ released before the failing periodic flush. D2′ is stated for crashes only, so the floor at an `err` recovery is undefined. FA-8 states an implementation obligation (issue the flush in time) as an environment assumption, and no SC clause carries it | Non-core | No |
| R16-N3 | **D1's wording forces volatile facts to be persisted.** D1 says: resume at σ_j "as a whole", then `reset`. An implementation that never writes volatile facts resumes directly at `reset(σ_j)`, which D1 does not allow. FS-16.1's κ-durability ("or at `reset(σ_k)`") allows it. The volatile class then costs what it was meant to save. `reset` steps also have no class, so `γ` is undefined over them | Non-core | No (M6-7 must choose) |
| R16-N4 | **The identity table overstates no-ABA.** "No Ident in `Alloc` of a revealed state is minted again: kept for every class" is false. D8′ protects only Idents **contained** in a released response, and the trace in §2 re-mints an Ident of a revealed state's `Alloc`. The Lean form of MC-T26(c) (`persist_no_reABA5`: `Alloc` monotone across crashes) is **lost** for delayed classes, not kept. Also, D8′'s "sufficient design" (a high-water mark) is not sufficient under FA-2T: a torn overwrite of the mark destroys the reservation | Non-core (overstatement) | No |
| R16-N5 | **FA-6′'s PerfectDetection is ill-formed for some declared CMs.** Detection is a function of the image. If a CM can produce an image that is also a valid, uncorrupted image (rollback of a block to an older valid version, or a garble equal to a valid record), "detects every CM corruption with certainty" is unsatisfiable, or at least not a checksum property (the claimed G-3 analogue) | Non-core (assumption) | No |
| R16-N6 | **FA-NS(b) is undefined for dependent namespace actions.** "Some subset … in any order" leaves open what applying `rename(f, g)` means when `create(f)` was not applied, or `unlink(f)` before `create(f)`. (a) does not say which directory's `dsync` makes a cross-directory `rename` durable | Non-core | No |
| R16-N7 | **(IFP-Δ) is not textbook semi-naive, and it can raise grades.** φ^{(j)} keeps every X-free disjunct, so each is re-evaluated k times per stage, and any gain depends on conjunct order. Instance: a path of length L plus L² isolated edges. E_grade = Θ(L³) = Θ(E_fuel), while textbook semi-naive is Θ(L²). E_grade can exceed E_fuel by up to κ, so the regression claim "no Δ makes any case worse" rests on `costGrade6_le` [Conj]. Correctness is unaffected | Non-core (cost layer) | No |
| R16-N8 | **`probe_𝔅` is not an upper bound on the probes of an evaluator that realises E.** Row (TC)(i)'s `min` is taken over the zeroed recursion, so it picks the direction with fewer probes. E and Hyp-E's evaluator pick the direction with fewer steps. Instance: 2 probes counted against about 1000 performed | Non-core (cost layer) | No |
| R16-N9 | **Minimality: the riskiest additions are forced by no case that moves.** By §4's own predictions, no cited case changes outcome because of Δ-K1 (and so of Δ-K0), Δ-K5, Δ-K2 or Δ-P3(ii). Δ-P3(ii), the volatile class, is the source of R16-C1, R16-C2 and R16-N3, and U-16 already calls it a removal candidate | Non-core | No (but see verdict) |
| R16-N10 | **§4 attributes construction gains to C-6.** V3-I6 and TP move to informal because of X-ORD's constructions, built on **frozen C-5.6** (G-2). They would move on C-5.6 by the same rule. The "expected net: three to five improvements" counts them as C-6 improvements | Non-core (outcome claim) | No |
| R16-N11 | **The RC6 list is incomplete.** It omits RC-16 (exposure bound and foreign-verdict dependence on reachable states), RC-17 (MC-T3, MC-T7, MC-T8′(f)), RC-29 (frozen guards constant), RC-33 and RC-34 (`instantiate5_reachable`, `kreach5_reachable`, invocation lemmas), RC-31 (removal theorems on reachable states) and RC-23's done part (`accKFull5_KMap`). Every one of these quantifies over `Step`/`Reachable`, which `reset` changes, or over formulas, which the new constructors change | Non-core (evidence apparatus) | No |
| R16-E1 | §0.2 item 4: "four symbols and one former" lists three symbols (`div`, `mod`, `iser`) and one former | Editorial | No |
| R16-E2 | §0.2 item 1 says `invoke_up_L0E5` and `costE5_up` "would fail as stated" without the split. RC6-1 correctly says they are C-5 theorems and stay true; what fails is their C-6 analogue | Editorial | No |
| R16-E3 | Δ-list FS-clause columns: Δ-P1 lists FS-16.3 but changes FS-16.1; Δ-P3 omits FS-16.6, which it amends | Editorial | No |
| R16-E4 | Δ-A1's cost bullet repeats the same formula twice. `iser` uses `\|v\|` for absolute value next to `\|s\|` for length. `iser`'s Hyp-E row "O(k) word operations" hides a `w_H/7` factor (one shift and mask per output byte), which L-121 records for `div` but nothing records for `iser` | Editorial | No |
| R16-E5 | C6-S and §5 (K4 row: "v4 should contain one of each") are written as if v4 were still to be commissioned. Commit `29cb3d6`'s message says the v4 hashes were committed before any C-6 text, so the recommendation can no longer reach v4 | Editorial | No |
| R16-E6 | Faithfulness-table plan: F-31 is expected EXACT, but C-5.6 has it DEV, and no fix is planned. F-56 is expected EXACT, but that assumes Inv-SEAL survives `reset` (R16-C2). "70 rows" (from `FREEZE.md`) does not match the 71 F-rows (F-1 to F-71) of frozen §1.0F; this is pre-existing | Editorial | No |
| R16-E7 | The reading rule assigns E_fuel or E_grade by clause, but does not name MC-T8′(b), (g)(ii), (g)(iii) or FS-9.2's step-9 cost, which read `E₀^{64}`. The intent (E_fuel) is clear only by inference | Editorial | No |
| R16-E8 | Fix 71 makes every observer response after a volatile-only commit non-binding (`γ = ∞`), even when it reveals only durable data that is already binding. This is harmless, but L-118 should say it | Editorial | No |

**Counts:**
- core **5** (R16-C1 to R16-C5; four of the five are in FS-16 or the volatile class);
- non-core **11** (R16-N1 to R16-N11; N4 and N10 are overstatements);
- editorial **8** (R16-E1 to R16-E8; E6's row count is pre-existing).

---

## 2. Findings in detail

### R16-C1. The reset-stability test is unsound [CEx-MC5; Text]

**Text.** Δ-P3(ii) accepts an installed constraint `c` that mentions a volatile head if:
- (1) `c` is a state constraint;
- (2) every volatile reference is negative;
- (3) no volatile reference lies inside IFP, TC, `#`, `Σ` or a let.

It then claims [IA]: "A reset-stable constraint is antitone in the volatile heads (FO with negative occurrences only …), so `holds(c, F)` implies `holds(c, reset(F))`."

**Why it fails.** The antitonicity argument holds for FO over a **fixed** domain. FS-4.5 defines `holds(c, F) := eval(c, S_F, π̄_∅)`, and FS-4.3 evaluates with the R-DOM domain `D(φ, S, π̄) := vals(S, refs(φ)) ∪ consts(φ, ū) ∪ mvals(…)`. `V ∈ refs(c)`, so `reset` deletes V's values from `D`, and every `∃` and `∀` in `c` ranges over the smaller set. `D_Num = {0, …, |D|^a}` shrinks too. MO5 requires no safety (range-restriction) of a constraint (C-4.12 line 978).

**Counterexamples** (`formal/lean/Quintessence/Review/R16/ResetStable.lean`, kernel-checked by `rfl` on `Quintessence.C5.eval`). Head 7 plays the volatile head `V`, head 8 a durable head `R`, all references `post`:
1. `c₁ := ∃x:Int. ¬V(x, x)`. V's single reference is under one `¬`. With `V = {(1, 2)}`, `D = {1, 2}` and `x = 1` witnesses, so `c₁` holds. After `reset`, `V = ∅` and `D = ∅`, so `c₁` fails (`c1_not_reset_stable`).
2. `c₂ := (∃y:Int. ¬R(y)) ∧ ∀x:Int. ¬V(x, x)`. The volatile reference is universal and negative. With `R = {(1)}` and `V = {(2, 3)}`, `D = {1, 2, 3}`, `y = 2` witnesses the first conjunct, and the second holds. After `reset`, `D = {1}` and the **durable** conjunct fails (`c2_not_reset_stable`).

Both pass tests (1) to (3). So:
- Inv-STATE ("by reset-stability") and Inv-CON ("every installed state constraint still holds afterwards") are false on a C-6 machine;
- `resetStable_sound6` (F-79, C6-V) is unprovable as stated.

**Fix (one option).** Require every constraint that mentions a volatile head to be **safe-range with respect to durable heads**:
- every quantified variable is range-restricted by a positive atom of a non-volatile head; or
- it occurs in the pattern `¬∃x̄ (V(x̄) ∧ ψ)`, where V ranges the variables and ψ is itself safe-range in that sense.

Then state soundness as domain independence plus antitonicity. Alternatively, evaluate such constraints over a domain that excludes volatile values. Either way the test changes, and F-13, F-14 and F-79 move with it.

### R16-C2. `reset` breaks Inv-SEAL, MC-T3 and MC-T7 [Text; Src]

**Text.** C-4.12 FS-8 states Inv-SEAL as "A commit changes `F|{h}` only if it is an invocation of some `o` with `SEAL(h, o)` in its pre-state". Its target is MC-T3: "for reachable σ, **every step**". In C-5, [MC-C5] `inv_seal` is used by `frozen_writer_set_fixed` (`C5/Frozen.lean:544`). That theorem concludes, for **any** `Step L σ1 σ2` that changes a user fact of a frozen head, `∃ p o args w zf Z outs, invoke L σ1 p o args w zf = .ok σ2 Z outs ∧ SEAL(h, o) ∈ σ.F` [Src].

C-6 makes `reset` a `Step` constructor (FS-2.8/FS-8 new step). Its invariant list says: "Inv-META, Inv-SEAL, Inv-FROZEN, Inv-CONSENT, Inv-GPG: meta facts are untouched (meta heads are never volatile)." That misreads Inv-SEAL, which is about **user** facts.

**Trace [CEx-hand].**
1. Principal `p` runs MO1 `register([[Int]], frozen, volatile)`, minting `h`, and seals `h` to program `o` in `regc(h)`.
2. Invoking `o` writes `h(1)`, giving σ_2.
3. `crash(power)` happens. D1 resumes at σ_2 and continues with `σ_3 := reset(σ_2)`, which removes `h(1)`.

The step σ_2 → σ_3 changes `F|{h}` and is no invocation at all. So:
- `frozen_writer_set_fixed`'s conclusion is false for it;
- MC-T3's "every step" form is false;
- MC-T7's sovereignty on reachable states (only authorised principals change a head) fails for owner-mode volatile heads too, since `reset` has no principal.

The X-ORD note in Δ-K3 ("with τ = frozen, foreign principals cannot write the template's heads") is still true, but the system now can.

**Fix.** Either forbid `volatile` on `frozen` heads, or restate Inv-SEAL, MC-T3, MC-T7 and MC-T8′(f) with an explicit `reset` exception for volatile heads. Add RC-16, RC-17 and RC-29 to RC6 (see R16-N11). C-6 should also state what permanence means for a frozen template with volatile heads.

### R16-C3. The binding floor survives the crash that killed its state [CEx-hand; Text]

**Text.** For a response `r`:
- `γ_κ(r) := max{δ : i ≤ k_r, σ_i not κ-durable at t_r, c_i^κ = delayed(δ)}`;
- `a*_κ(t_c) := max({k_r : r released before t_c and t_r + γ_κ(r) ≤ t_c} ∪ {0})`.

D2′ requires `j ≥ a*_κ(t_c)`, and SC-INT repeats it. Neither excludes responses whose revealed state an **earlier** crash discarded.

**Trace (no volatile heads).**
1. Commits κ_1 to κ_3 each have class `(durable, delayed(δ))`. At `t = 0`, `r = ok(κ_3)` is released; D3′ needs proc-durability only. `k_r = 3`, and `γ_power(r) = δ`, because σ_1 to σ_3 are not power-durable at `t_r`.
2. At `t = 0.5δ`, a `crash(power)` hits before the periodic flush. `a*_power(0.5δ) = 0`, so resuming at σ_0 is allowed. FA-8 ("unless a crash intervenes") also allows it. The committed sequence is now σ_0.
3. No further commit. At `t = 2δ`, a second `crash(power)` hits. `r` was released before `2δ`, and `t_r + γ = δ ≤ 2δ`, so `a*_power(2δ) ≥ 3`. D2′ demands `j ≥ 3`, but the committed sequence has one state.

D2′ is therefore unsatisfiable, unless the implementation refuses to resume. If commits κ′_1 to κ′_3 had followed the first crash, D2′ would instead demand resumption at or after a **different** state σ′_3 that `r` never revealed.

C-4.12's D2 never had this problem, because an acknowledged state was durable and so never discarded. The same defect reaches SC-INT, FS-16.7(2) and the planned `serial_D2c_eq6` (C6-P(ii)).

**Fix.** Count a response in `a*_κ(t_c)` only if no crash occurred in `(t_r, t_r + γ_κ(r)]`, or only if its revealed state is still in the committed sequence. Equivalently, index states by (epoch, index).

### R16-C4. SC-9 and FA-1′(b)'s handle clause [CEx-hand; Text]

**Text.**
- FA-1′(b): "`ok`: every write to `f` issued before the flush, **through a handle that has been open continuously since before the write was issued**, is power-durable."
- SC-9: "Recovery after a `crash(proc)` begins with a store-wide flush … If that flush completes with `ok`, recovery proceeds from the durable image, which is then `applyW(d, p)` (under FA-1′(b))."
- FA-4p: at `crash(proc)` the process's volatile state is lost. Its open handles are part of that state.

The recovering process cannot hold a handle that was open before the dead process's writes. So FA-1′(b) gives SC-9's `ok` **no** content about `p`. Under C-6's own model those writes are neither durable nor failed after the flush: they stay pending (FA-4p: "until the pending writes are flushed", which FA-1′(b) does not count as flushed) and can be lost at the next power crash.

**Trace (two-slot CoW backend, power class durable, proc class "issued").**
1. The dead process issued writes of tree nodes `N` and of the root slot pointing to `N` for commit κ_k, and released `ok` at `ackAt^proc` (SC-2p). Then `crash(proc)`.
2. Recovery flushes through new handles and gets `ok`. It reads the visible image (SC-9 does not require DurableRead), finds the root pointing to `N`, and resumes at σ_k.
3. Commit κ_{k+1} writes `N′`, which references `N`, and a new root, flushes them `ok` through its own handle, and acknowledges.
4. A `crash(power)` hits. The new root and `N′` are durable. `N` never became durable, because FA-1′(b) covered no write of the dead process.

The durable image denotes no committed state, so D1 fails. "Every MC-T26 statement proved under FA-2 holds for `crash(proc)`" and "a commit whose writes have been issued … is proc-durable" do not follow.

On Linux ≥ 4.16 an unseen writeback error is reported to the next `fsync` on a new descriptor [Known, UNVERIFIED (medium)], so real behaviour may be better than the text's model. But the text must not rely on that silently.

**Same clause, second consequence.** "FA-1 is FA-1′ in which `err` never occurs" is false. FA-1′ without `err` still restricts `ok` to continuously open handles, so it is **weaker** than C-4.12's FA-1. FA-1 is FA-1′ without `err` **and** without the handle restriction.

**Fix.** Give FA-1′ a clause for flushes through new handles. For example: an `ok` on `f` through any handle covers every pending write to `f` whose writeback has not been reported failed to any handle. Or make SC-9 read by DurableRead and treat `p` as **not** durable until a covered flush.

### R16-C5. SC-8 leaves a stale cache after recovery [CEx-hand; Text]

**Text.** FA-1′(c) says that after `err` "the **visible** content of those blocks (reads through the operating system) may differ from their durable content". SC-8(iii) reads the durable image by DurableRead once, at recovery. No clause makes visible and durable content converge, and no clause requires later reads to bypass the cache.

**Trace.**
1. Commit κ_2 writes root slot `b := v₂` (pointing to κ_2's tree). The flush returns `err`. The durable `b` is `v₁`; the visible `b` is `v₂`, cached clean (V3-C11 §5's scenario, as C-6 itself describes in §0.5 item 7).
2. SC-8 faults, flushes store-wide with `ok`, reads `b = v₁` by DurableRead, and resumes at σ_1.
3. The next commit's program reads `b` through the operating system, gets `v₂`, and builds on κ_2's discarded tree.

The implementation now behaves according to a state outside the committed sequence, so D1 fails. The claim "D1 to D7 hold under FA-1′ + SC-8 (with FA-3 to FA-7)" is false as written.

**Fix.** After an `err`, SC-8 must require every later read of an affected file to be a DurableRead, or reopen the file in a mode where reads are durable, until every affected block has been rewritten and flushed `ok`.

### R16-N1. FA-1′(b) contradicts `naive_retry_loses` [Text]

C-6 cites V3-C11's `naive_retry_loses` [MC, as reported]: "retrying after `err` … an acknowledged write is lost". Under FA-1′(b) as written, a retry flush through the **same** continuously open handle that returns `ok` makes "every write to `f` issued before the flush" power-durable. That includes the writes whose earlier flush failed. FA-1′(c) and (b) together then force the failed blocks' fate to be the written value. So in FA-1′'s model, naive retry would be **sound**, and FA-1′ does not model the fsyncgate behaviour that motivates P4.

SC-8 survives in practice only because it reads the durable image directly. The text should say "issued after the last `ok` **or `err`** on `f`" in (b). F-029's wording had a version of this clause ("after the previous `ok` this process observed").

### R16-N2. SC-8 and FA-8 under delayed classes [Text]

- **SC-8(i)** ("releases no response whose content depends on a write pending at the failed flush") cannot apply to `delayed` responses. D4′ released them **before** the periodic flush that fails. Read as "from the `err` on", it is satisfiable, but then the text must say what binds after an `err` recovery. D2′ speaks of "a crash of kind κ at time `t_c`", and an `err` is not a crash, so the floor `a*` at SC-8(iii) is undefined.
- **FA-8** says "every flush the implementation issues for a `delayed(δ)` class completes … within the time the implementation allots to it, **so that** every state revealed by a response is power-durable within δ". The first half is an environment assumption (device latency). The second half is an implementation obligation (issue the flush early enough), and no SC clause states it. State the obligation as an SC clause, for example "SC-10 Timeliness", and keep FA-8 to latency.

### R16-N3. D1 forces volatile facts to be persisted [Text]

D1 (amended) says: resume at σ_j "restored as a whole (`F` …)", and if some head is volatile, continue with `σ_{j+1} := reset(σ_j)`.

An implementation whose volatile tier is never written to disk can only reconstruct `reset(σ_j)`, not σ_j. That is not a resumption allowed by D1's wording, although it is observationally identical. FS-16.1's κ-durability already says "resumes at some `σ_k` … (or at `reset(σ_k)`)", which contradicts D1.

Since the volatile class exists so that a deployment can offer cheap temporary tables (U-16), D1 should allow resuming directly at `reset(σ_j)`.

Separately, the committed sequence contains `reset` steps, which have no class. `γ_κ(r)`'s "`c_i^κ`" is then undefined for those indices. Define `reset` steps as `durable`, or exclude them from `γ`.

### R16-N4. No-ABA overstated; D8′'s sufficient design [CEx-hand; Src]

**The claim.** The Δ-P3(iv) table reads: "External no-ABA (MC-T26(c), FS-16.7(3)): no Ident in `Alloc` of a revealed state is minted again … **kept for every class**."

**Trace.**
1. Commit κ_1 has class `(delayed(δ), delayed(δ))`. It mints `z` and writes `R(z)`. The response `ok()` contains no Ident.
2. An observer returns `#R = 1`, which reveals σ_1 but contains no Ident. D8′ is not triggered, because no released response contains `z`.
3. A crash hits before δ. Recovery resumes at σ_0, and the next commit's allocator mints `z` again (it is not reserved, and `z ∉ Alloc(σ_0)`).

`z ∈ Alloc(σ_1)`, σ_1 was revealed, and `z` was minted again. So the table's guarantee is false. C-6's own FS-16.7(3) states the narrower, correct property: "no Ident revealed by a released response". The Lean form of MC-T26(c) is `persist_no_reABA5`: `∀ x ∈ σ.alloc, x ∈ σ'.alloc` for a later system-reachable σ′ [Src]. That form is **lost** for delayed classes, and it should be listed as weakened, next to no-resurrection.

**D8′'s design note.** "The allocator … keeps a power-durable high-water mark `m` … raising `m` … costs one durable write per `B` reservations." Under FA-2T, raising `m` from 200 to 300 is a pending overwrite of the block that holds 200, and a torn landing can leave any value, for example 7. Recovery then re-mints Idents in `[7, 200)` that responses revealed. The sequence-cache design is sufficient only with an integrity-protected or copy-on-write reservation record. The note should say so, or D8′ should require reservations to meet SC-INT.

### R16-N5. PerfectDetection is ill-formed for some CMs [Text]

FA-6′ allows any declared CM ("a relation between images") and assumes "the backend's integrity check detects every CM corruption with certainty". Detection reads only the image.

If the CM can produce an image `img′` that is also the durable image of some uncorrupted run, then detection must both accept `img′` (in the uncorrupted run) and reject it (as corrupted). Examples are a block rolled back to an older valid version (a "lost write" disk), or a garbled record equal to a valid one. No check can do both. For rollback-type corruption, detection is not a property of the checksum at all, so it is not "the G-3 analogue".

Restrict CM to corruptions whose images are not valid images, or require versioning for rollback. The remark on `corrupt_no_atomicity` already gestures at this, and it should be a condition on CM.

### R16-N6. FA-NS(b) and dependent actions [Text]

"The durable namespace updated by some subset of the non-durable namespace actions, in any order" gives no meaning to:
- `rename(f, g)` applied when `create(f)` is not in the subset;
- `unlink(f)` ordered before `create(f)`.

Either define such applications as no-ops, or restrict the orders to those consistent with dependencies. FA-NS(a) ("a `dsync` of its directory") does not say which directory a cross-directory `rename` needs; both do, on most file systems [Known, UNVERIFIED (medium)]. These matter for M6-7's `FaNs`.

### R16-N7. (IFP-Δ) re-evaluates X-free parts and is order-dependent [IA; CEx-hand]

φ^{(j)} is φ with one occurrence replaced. Every disjunct and conjunct that does not contain occurrence j is kept and re-evaluated at every stage, k times. Under row (C), the ΔX atom gains only if it is the **left** conjunct.

**Instance.** `φ(x, z) = E(x, z) ∨ ∃y (X(x, y) ∧ E(y, z))` over a graph that is a path of length L plus B = L² isolated edges:
- `m ≈ L`, and `|E| = L + L²`;
- (IFP-Δ) charges at least `m·|E| = Θ(L³)` for the base disjunct alone;
- row (IFP) charges `Σ_i (|E| + …) = Θ(L³)` as well;
- a textbook semi-naive evaluator (base rules once, deltas only) is Θ(L + B + L²) = Θ(L²).

So the row can fail to give any asymptotic gain where semi-naive does. It can also cost more than the naive row (up to `κ = k + 1`), so positive grades can get worse. §4's "no Δ is expected to make any case worse" then rests on `costGrade6_le` [Conj], as C-6 half-states.

Correctness (Hyp-E's new equation) is unaffected (§3.1). **Suggested repair:** charge the X-free part once (at stage 0), and for each j only the minimal subformula containing occurrence j under `∨`. Alternatively define E_grade's row as `min` of (IFP) and (IFP-Δ). The `min` is still antitone and set-extensional, and it makes `E_grade ≤ E_fuel` pointwise.

### R16-N8. `probe_𝔅` and row (TC)(i) [IA; CEx-hand]

Δ-K8 zeroes every constant and term charge "with the enumeration structure unchanged". Row (TC)(i) (both ends ground) is `1 + 2·min(Fwd_until, Bwd_until)`. Its zeroed version takes the `min` of the two **probe** sums, while E (and an evaluator realising Hyp-E) chooses by **steps**.

**Instance.** Forward: 10 steps and 1000 device probes. Backward: 1000 steps and 1 probe.
- E picks forward (or alternates by steps and finishes forward first): about 1000 probes performed.
- `probe_𝔅 = 2·min(1000, 1) = 2`.

A bound on `probe_𝔅` therefore does not bound the device reads of the evaluator that Hyp-E posits. Define `probe_𝔅` along the direction E chooses, as "probes of the E-plan", not as the same recursion with zeros. L-123's "transfers … only if the device heads model the device faithfully" does not cover this, because the mismatch is in the plan, not the heads.

### R16-N9. Minimality [Text]

Taking §0.3's "Forced by" column against §4's predictions:

| Δ | Cases cited as forcing | §4 prediction for those cases | Comment |
|---|---|---|---|
| Δ-K1 (and so Δ-K0) | R-COST(1); C6, C8, C4 `betti`; V3-I7; V3-C3 | C6, C8, C4, V3-C3: unchanged; V3-I7: unchanged "unless the template is built", low | No cited case moves on K1. Δ-K0 is "forced only by Δ-K1", and it is a second cost function in the part of the text with a defect at every encoding (L-96; F-029 risk 2). Δ-K1's own justification is R-COST(1) as a requirement, not a case |
| Δ-K5 | RK W5 seek; TP B10; SQ `index_seek` | "no regression case flips on Δ-K5 alone" (§0.3) | Stated honestly; still unforced |
| Δ-K2 | R-COST(2), V3-C5, V3-C2, RZ | "not forced by expressibility" | Checkability only [Eng] |
| Δ-P3(ii) volatile class | V3-I8 | V3-I8 unchanged (U-12) | U-16 says it is a removal candidate. It is the only P item that changes the core, and it causes R16-C1, R16-C2 and R16-N3 |
| Δ-A2 `iser` | V3-I7 (design-only), X-ORD §3.2 (ii) under G-3 | V3-I7 low; V3-I1 medium-low and conditional | Weakly forced, as stated |

**Not silently dropped.** Every F-029 item has a decision in §0.4 (checked row by row), including F-029 §3.1 item 7 (μ = am, inside Δ-K2) and K6's LET-Σ note (L-115). F-029's NO-15 and A0–A6 checker are moved, with reasons (§0.5 item 11).

**Recommendation.** For draft 2, defer Δ-P3(ii) until U-12 is adopted or a v4 case forces it. The commit classes need no core change and can stay. Label Δ-K1/Δ-K0 as forced by R-COST(1) **as a requirement**, with no case moving, so that U-2-style removal applies to them as it does to K5 and `iser`.

### R16-N10. §4 attributes X-ORD gains to C-6 [Text]

X-ORD built every target on **frozen C-5.6** ("No foundation file was changed"). Under G-2 (graded on what is built), re-grading V3-I6 and TP with those constructions moves them on C-5.6 just as on C-6. §4.3 lists "K5 (`admissible_insert` without a chain walk)" for V3-I6, but X-ORD met it without K5.

The "expected net … three to five improvements (V3-I6, TP; possibly V3-I1 …)" should separate construction gains (any candidate) from Δ gains (C-6 only). On the text's own rows, the Δ gains are RK W2 inside a case that stays at unacceptable cost, and P-B2's R-INT gap inside a case that stays informal.

### R16-N11. RC6 omissions [Src; Text]

Comparing C-6 §3.3 with `C5/RECHECK.md` RC-1 to RC-37:

| RC | Status in C-6 | What reaches it |
|---|---|---|
| RC-16 | not listed | `G.foreign_verdict_dependence`, `exposure_bound_L5E` (reachable states; formulas) |
| RC-17 | not listed | `G.inv_frozen`, `G.frozen_steps`, `G.frozen_writer_set_fixed`, `G.frozen_noninterference`, `G.sovereignty_reachable` (every `Step`; see R16-C2) |
| RC-29 | not listed | `G.frozen_guards_constant5` (K-reachable and reachable states) |
| RC-33, RC-34 | not listed | `instantiate5_reachable`, `kreach5_reachable`; `invoke_outs5`, `guardAuth_iff5` (MO5 changes) |
| RC-31 | not listed | `G.removal_admitted` and related (reachable) |
| RC-23 (done part) | carried "as in C-5.6" | `accKFull5_KMap` runs on the C-5 machine; on Core6 it needs the embedding or a port |

RC-26 "not reopened" is right: `TR5` does not read A6-w.

---

## 3. Checks by scope item

### 3.1 Soundness of the new definitions

**Δ-K1, Δ-safety: sufficient. No counterexample found** [IA]. The (⊆) argument holds for paths of `∧`, `∨`, `∃` and let bodies whose aggregate part does not mention X:
- a satisfying assignment fixes one tuple per occurrence;
- if all of those tuples were in `X_{i−1}`, the same choices satisfy φ at `X_{i−1}`.

I tried the cases below:
- **Let bodies:** the let value is a function of parts that do not mention X, so it is the same at `X_{i−1}`.
- **∃ over D:** D is the enclosing formula's domain, and X's tuples lie in it, so D does not change between stages.
- **Nested IFPs:** an outer X inside an inner IFP is not Δ-safe; an inner Δ-eligible IFP is evaluated with the outer variables fixed.
- **Disjunctions with X-free disjuncts:** correct, though costly (R16-N7).
- **TC or IFP siblings that do not mention X:** unaffected.
- **Repeated variables and ground arguments in X atoms:** unaffected.

C-6's counterexample to F-029's positivity condition (`∀y (R(y) → X(y))`) is right.

**`costGrade6_le`: plausible as sketched** [IA]. The path rows (A1), (C), (D), (E) and the let rows are monotone in the relation read at the occurrence: (A1) through `|M|`, (C) through `gen`, and (D), (E) and the lets because they do not depend on it. So `E(φ^{(j)}; X_i, ΔX_i) ≤ E(φ; X_i)`. Row (IFP) sums stages `0..m`, so (IFP-Δ) ≤ `k·`(IFP) plus twice the index term, giving `κ = k + 1`. Nesting multiplies, because an inner IFP never reads an outer Δ-safe X, and the rows are linear in subformula costs with semantic (cost-independent) `gen` sets. The non-monotonicity of row (IFP) in a relation its body reads (more edges can mean fewer stages) never arises on a Δ-safe path. I did not find a counterexample, and U-13 stays open only on the exact constant.

**Δ-A1: correct** [IA]. For a floor quotient `q`:
- `v mod v′ = v − v′·q` lies in `[0, v′)` for `v′ > 0` and in `(v′, 0]` for `v′ < 0`;
- `0` and `⊥` divisors, `⊥` arguments and wrong sorts give `⊥`;
- `|a div b| ≤ |a|` for `|b| ≥ 1`, including negatives (for example `(−1) div 3 = −1`);
- the row `cells·cells` is antitone in `u`.

The Hyp-E argument (reciprocal of the leading divisor word, schoolbook quotient digits) is standard [Known, UNVERIFIED (high)].

**Δ-A2: correct, byte by byte** [Src; IA]. `leb` = `lebAux (n+1) n` (`C5/Values.lean:56–63`) emits `n % 128 + 128` while `n ≥ 128`, then a final byte `n < 128`. Checked by cases:
- A `ser` code `leb(|s|) ‖ s` starts with `0x80` only if `|s| ≥ 128` and `|s| ≡ 0 (mod 128)`. Its second byte is either a continuation byte (`≥ 0x80`) or the final byte `⌊|s|/128⌋ ≥ 1`, so never `0x00`.
- Every `iser` code starts `0x80 0x00`. The two sets differ at byte 1 or byte 2, so neither code is a prefix of the other.
- `iser` codes are mutually prefix-free: fixed 2-byte head, a 1-byte sign, then `leb`, which is prefix-free.
- `ser("") = 0x00` differs from every `iser` code at byte 1.
- "−0" is never produced.

So `{ser} ∪ {iser}` is a prefix code, and unique decodability of concatenations follows. `Str` is a byte list in the model, so byte talk is exact.

**Δ-K5: correct** [IA].
- It terminates: one pass over a finite `gen`.
- `v` is a function of the set `V`.
- The static sort rule and strictness exclude Ident and Prin.
- `v ∈ D` when `t` is a bound variable, but `y` stays a let variable, so it is not a TC start and no computed value enters `D`.
- The row mirrors LET-Σ (C-5.6 line 1070), with `cmp ≤ cells` of the new value.

The only gap is R16-C1's: an extreme let in a constraint is excluded from reset-stability by (3), which is fine.

**Δ-K9: sound** [IA]. `wout_R` is a property of the reference (S's canonical output), so a template cannot inflate it. `wbits_H` and `wlive_R` are unchanged. The MC-T16 narrowing is stated.

**Δ-K2: not gameable** [Text]. `n^H` is `max size(α(θ, σ̂))` (C-4.12 FS-12.4), an S-state size, so a template cannot pad it.

### 3.2 The cost split (Δ-K0)

- **The cost reaches `invoke` only through the fuel test** [Src: `C5/Core.lean:749`, `decide (fuel F g … < L.cost κ …)`; `L.cost` has no other use in `invoke`].
- `invoke_up_L0E`'s hypothesis is exactly `hcost : ∀ φ S P, cost5 (Formula.up φ) S (Params.up P) = C412.L0E.cost φ S P` [Src].
- E_fuel adds rows only for constructors that L₅ formulas do not contain. The only other change, the extended let prefix, is inert on L₅ queries.

So `costFuel6_up` is true by construction, and `hcost` stays dischargeable. **No new row leaks into fuel.** IFP-Δ is in E_grade only, and `probe_𝔅` uses E_grade but is read by no admission rule.

What does change is the **meaning** of MC-T8′(g)(ii)'s exposure bound: it bounds E_fuel work, and grade work only up to `κ` (L-119). R16-E7 records the reading-rule gap.

### 3.3 FS-16 (Δ-P1 to Δ-P6)

Core findings R16-C3, R16-C4 and R16-C5; non-core findings R16-N1 to R16-N6. Attacks that did not break:
- **D1 with reservations:** D8′ keeps `Alloc` inside the state, and reservations live outside it. Whole-state recovery is intact, apart from R16-N3's wording.
- **Volatile-only commits as `delayed(∞)`:** `reset(σ_{i−1}) = reset(σ_i)` when κ_i touches only volatile heads and mints nothing. The claim is right.
- **Meta-commits always durable:** revocations and seals are never undone. Right.
- **No-resurrection through `reset`:** `reset` only removes facts, and FS-7 step 8 rejects writes of dead Idents. A crash that resumes at a state where `z` was live only through volatile facts is followed by `reset`, which kills `z` again. No resurrection arises through volatile facts. The weakening is real only for durable facts under delayed classes, as stated.
- **Power-durable ⇒ proc-durable:** this holds when the durable image already contains σ_j, independently of R16-C4.
- **The FA-2T model:** it matches `fmTorn` (`Persistence/Device.lean:114`), and `applyW(d, p)` is a `CrashSubset` outcome (take `s = p`). Right.
- **FA-1′ + SC-8's reduction to an FA-2 outcome holds inside the model**, once R16-N1 is read. The defects are R16-C5 (after recovery) and R16-C4 (proc crash).

### 3.4 Minimality

See R16-N9.

### 3.5 Consistency

- **Δ list against body:** 18 Δs, counted. Clause columns: R16-E3.
- **Faithfulness-table plan:** R16-E6. The rows C-6 cites (F-5, F-7, F-10 to F-14, F-18, F-22 to F-32, F-35, F-39, F-40, F-42, F-54, F-56, F-60, F-61, F-63, F-64, F-66) exist with the labels C-6 gives. F-28 does contain the IFP row. The F-64 note (stale ABSENT after phase 13) is right; F-54 is equally stale.
- **RC6 list:** R16-N11.
- **Freeze conditions:**
  - **C6-V** cannot be met: `resetStable_sound6` is false (R16-C1).
  - **C6-P(i)** cannot be met for SC-9 (R16-C4).
  - **C6-P(ii)** cannot be met meaningfully for D2′ (R16-C3).
  - **C6-S** looks already met (R16-E5).
  - The others can be met as written. C6-K3 explicitly allows a refutation.
- **§4 against the text:** the predictions match the Δs, except for R16-N10. The U-12 caveat is applied consistently, so no crash-specifying S is predicted to move.

### 3.6 Integrity

- **`foundations/frozen/`:** `git log 045c877..HEAD -- foundations/frozen` is empty, and `git diff 045c877 HEAD -- foundations/frozen` is empty. The only commits touching the path are the two freezes. The working tree was clean at start.
- **Candidate copy:** `foundations/candidates/C-5.6.md` is byte-identical to the frozen copy (`diff -q`), as C-6 says.
- **Lean names:** every non-proposed Lean name in C-6 was grepped for a declaration: about 100 names, including the §3.3 table and the namespace-qualified ones (`Resp.`, `LRen.`, `G.`, `Vec.`). **All exist.** `G.state_grant_requires_stateC` is in `C5/Frozen.lean:840`.
- **§0.5 item 13:** checked. No `ifp` occurs in `Coop5.lean`, `Coop5KMap.lean`, `KMap5.lean`, `KMapAcc5.lean` or the embedded slow-fail guard's source `C47Cost/Slowfail.lean`.
- **Citations of X-ORD and E1:** the figures cited check against the result files:
  - X-ORD: K4 verdict, μ = am for I1, MB-pointwise for C5, PO6 route (ii), the weighted-`Pos` caveat, `#eval` runs 5 to 199 s;
  - E1: 244 to 1 532 MB, the 12.4 GB kill, the three axioms, the §5 limits.
- **Labels:** I found no unlabelled claim of consequence. The [IA] labels on "Why no theorem is lost" (Δ-P1) and "Why FA-2 backend proofs carry over" (Δ-P4) are honest labels on arguments that fail (R16-C4, R16-C5). [Assum] is used correctly for the FA items.
- **Not a finding:** commit `67f4653` also touched `research/agent-log.md` (one line; seen in `git show --stat` only, not read). C-6's isolation sentence speaks for the drafter.

---

## 4. Lean check

File: `formal/lean/Quintessence/Review/R16/ResetStable.lean` (new; imports `Quintessence.C5.L5` only).

| Theorem | Statement | Result |
|---|---|---|
| `c1_not_reset_stable` | `eval Hs c1 S1 P0 = true ∧ eval Hs c1 S1r P0 = false` | `rfl`, kernel |
| `c2_not_reset_stable` | `eval Hs c2 S2 P0 = true ∧ eval Hs c2 S2r P0 = false` | `rfl`, kernel |

Run: `scripts/leancheck.ps1` on that one file, under `.leanlock` (taken by `mkdir`, removed after): errors 0, peak 243 MB, 5 s. This is evidence about the C-5 evaluator's R-DOM. C-6 does not change the constructs used (`ex`, `all`, `neg`, `conj`, `rel` on `post` references), so it transfers to F₆ under C-6's own §1.0F6 rule.

---

## 5. Gate verdict

**Five core findings.** Four of them sit in the parts F-029 named as the top identity risk: the volatile class (R16-C1, R16-C2) and the FS-16 contract (R16-C3 to R16-C5).

The cost and value-algebra half of C-6 survived this round on paper:
- Δ-K0 keeps fuel equal to E₅ on the embedded fragment, so `hcost` stays dischargeable;
- Δ-safety is sufficient for exact delta evaluation, and `costGrade6_le` is plausible with `κ = k + 1`;
- `div`/`mod` and MIN/MAX are total and set-extensional;
- `iser` is prefix-free and disjoint from `ser`, byte for byte.

The findings against that half are non-core: R16-N7 on the IFP-Δ row's efficiency, and R16-N8 on `probe_𝔅`.

**C-6 draft 1 is not fit to go to Lean model work as a whole.** By phase:
- **Can start now**, because none of their inputs is affected by a core finding: M6-0, M6-1 (L₆ syntax and evaluation), M6-2 (E_fuel), M6-4 (E_grade), and M6-8 (the evaluator port).
- **Must wait for draft 2:** M6-3 (Core6 carries MO1's `volatile` form and the MO5 test), M6-6 and M6-7.

**What must change first:**
1. **R16-C1 and R16-C2:** preferably remove Δ-P3(ii) (the volatile class) from draft 2, which R16-N9 and U-16 independently support. Otherwise:
   - make the MO5 test domain-independent;
   - restate Inv-SEAL, MC-T3 and MC-T7 with a `reset` exception (or forbid `frozen` + `volatile`);
   - add RC-16, RC-17 and RC-29 to RC6.
2. **R16-C3:** exclude responses from `a*_κ` whose grace window contained a crash, or index states by epoch. Apply the same change in SC-INT and FS-16.7(2).
3. **R16-C4 and R16-N1:** rewrite FA-1′(b):
   - cover flushes through new handles;
   - exclude writes already reported failed;
   - correct "FA-1 is FA-1′ without `err`".

   Then re-derive SC-9, or require DurableRead in SC-9.
4. **R16-C5:** SC-8 must keep later reads durable (or reopen) until the affected blocks are rewritten.
5. Before Lean work on FS-16:
   - **R16-N2** (an SC clause for timeliness; the `err`-recovery floor);
   - **R16-N3** (D1 may resume at `reset(σ_j)`, if the volatile class stays);
   - **R16-N4** (relabel no-ABA; reservation integrity under FA-2T);
   - **R16-N5** (restrict CM);
   - **R16-N6** (FA-NS ordering).
6. Text edits: R16-N7 to R16-N11 and R16-E1 to R16-E8.

**Another adversarial paper round is needed** for the revised FS-16 text (Δ-P1 to Δ-P4, and Δ-P3 if kept). That round should be narrow, as R15 was. The cost and algebra Δs need only a verification check of the R16-N7, R16-N8 and editorial edits.
