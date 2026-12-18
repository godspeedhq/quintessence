# C-5 RECHECK status (Lean, phases 1–14), tracked against `C-5.4.md` (draft 5); phase 14 applies `C-5.6.md`'s freeze conditions C1 (M-16) and C2 (M-17)

**Phase 14 (2026-12-18): C-5.6 freeze conditions C1 and C2 done (M-16, M-17).** Two model
definitions changed, exactly as `C-5.6.md` §1.0M2 states; **no theorem statement changed**.
**M-16 (V17-1, Δ10 "Query cost"; F-31):** `Cost5.costQU5` now charges each output term as
`tcost5 u H P (letEnv H D N S P q.φ a ρ0) t` (was `tcost5 u H P a t`), with `D`, `N` its own —
the assignment under which `evalQ` reads the outputs, i.e. Δ10's `tc(uᵢ, (b ∪ a)⁺)`. Proofs
adjusted: `costQU5_up` (adds `letEnv_up`; statement unchanged), `costQU5_anti` (`tcost5_anti` at
the extended assignment; `letEnv` does not read `u`), `costQU5_rel` (rewrites with `letEnv_rel`
before `tcost5_rel`); `costQU5_generic`, `costQU5_congr`, `costQ_locality5`, `obsH` and every
user (`SetExt`, `Coop5`) re-checked unchanged. Concrete witness (`Cost5Rows`, `LetCostEx`, all by
`decide`): on `{y·y : [y := Σ_{x:Int}[x : R(x)]] (0 = 0)}` with `R = {(2²⁰)}`, `u = 1`, `H = id`,
`evalQ_q` (answer `{(2⁴⁰)}`), **`costQU5_q`**: `costQU5 = costQU5pre + 483` (= `22·22 − 1·1`; the
product is now charged on `cells₁(c) = 22` instead of `cells₁(⊥) = 1`), `costQU5_q_gt`;
`costQU5pre` is C-5.5's formula, kept for this comparison only. **M-17 (V17-2, Δ15; F-35):** `L5`'s
`cvocab` adds `φ.letOK []` (empty scope). `guardAuth` reads `cvocab` on the constraint it installs;
`installGuardS` resolves its placeholders (`resolveOne`, `L.renF`) to an `installGuard` before
`applyOp` calls `guardAuth`, so every MO5 path applies the test after resolution. Proofs adjusted:
`renL5`'s `cvocab` field (`Reach`, adds `Formula.letOK_ren5`), `metaOK_L0E`'s `cvocab` field
(`MetaUp`, adds `Formula.letOK_up`: an embedded C-4.12 constraint passes), `argctx_constraint5`
(projection indices only; statement unchanged). New: **`constraint_letOK5`** (a constraint `cvocab`
accepts passes `letOK []`). `guardAuth_iff5`, `G.good_reachable`, `Emb.metaCommitR_up`,
`metaCommitR_up_L0E5`, `reachableR_up_L0E5`, `Vec.t9_vectors5`, `Vec.frozen_guards_constant_nonvacuous5`
and all MO5 vectors re-checked unchanged (their constraints have no lets). **Faithfulness:** with
these changes `costQU5` is Δ10's query cost and the model's MO5 applies Δ15's test, so **F-31 and
F-35 match the C-5.6 text exactly (EXACT)**, giving §1.0F's expected 45 EXACT / 19 DEV / 6 ABSENT;
the M-15 name check on the tagged commit (§3.7 C3) is still to be run. All 47 C5 modules downstream
of `Core`/`Cost5` re-checked and rebuilt one at a time; `Axioms.lean`: 400 names, all within
`propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`.

**Phase 13 (2026-12-18): RC-22 done (cost teeth: MC-T22(a-coop) for `K_map`, MC-T22(c) for
`K_slowfail`, both on C-5's machine with Δ7's additive allowance).** No existing definition or
statement changed; three new leaf modules (`Coop5`, `Coop5KMap`, `Reg5`; `Axioms.lean` extended to 396
names, all within `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`). **FS-12.6/FS-12.9 on
C-5:** `C5/Coop5.lean` defines the host charges over C-5's own `invoke (L5 H E₅)` charged at
`u = w_H` with `costU5 u H`/`costQU5 u H` — `workH5` (steps 2–4 charge `inAllow u args`, which
counts `Rel` tuples), `wbitsH5`, `spaceH5`, `witH`, `obs_H` = `Cost5.obsH` (charges `‖in(ā)‖`) —
a C-5 coop template `CoopT5` (`inp` gives `in(ā)` as C-5 argument values), the coop run
(`coopStep5`, `coopStates5`, `induced5`, `coopRecords5`) and **`gradeCoop5`**: FS-12.9 (μ = wc,
χ = coop) with the **additive** allowance `+ c·‖ā_t‖_{w_H}` on the `work_H` and `obs_H`
inequalities, A6-w with `‖ā_t‖`, and M8-4's observer `space_H` check in one pass. Transfer
(embedding `E5 H := embL0E H E₅`): on embedded states and atom arguments `work_H`, `wbits_H`,
`space_H` are **equal** to C-4.12's corrected charges (`workH5_up`, `wbitsH5_up`, `spaceH5_up`,
the first a step-by-step walk through FS-7 with the `Dep` decomposition), the coop step is the
embedding (`coopStep5_up`, by `invoke_up_L0E5`), and `obs_H` gains exactly `‖ā‖`
(`evCharges5_up`); hence **`gradeCoop5_of_SE`** (C-4.12's `gradeCoopSE` ⇒ C-5's `gradeCoop5` for
every `c ≥ 1`) and, at `c = 0`, the converse `gradeCoopE_of_5_zero`. `C5/Coop5KMap.lean`:
**`kmap_grade_coop5`** — for every allocator of FS-0's class `Adm5`, `K_map` instantiates on
`L5 H E₅` (σ₀ = `σK5 M`, τ = `KMap5`'s, `kmapT5_tau`) and `gradeCoop5` holds for every `c_w ≥ 1`
and every S-run of `S_KV` at `c = 32`; non-vacuity `kmap_coop5_nonvacuous` (passes at 32, fails at
0). `K_slowfail` on C-5 (`codeRemoveSF5`, `σsf5`, `scriptSF_run5`, `KSFT5`):
**`slowfail_work_violation5`**, **`slowfail_grade_false5`**, `slowfail_large_N5`,
`slowfail_instance5` — the violation **re-shown with the allowance**, under the hypothesis
`c·(3 + 2·cells₁(k*)) < (N+1)⁶` (C-4.12's was `c·(2 + cells₁(k*)) < (N+1)⁶`; spec issue 38). **RC-19,
partial:** `C5/Reg5.lean` gives the operational core of a stored register for `RegF (· + 1)`
(`invoke_step5`, `regVal_step5`, `getR5`); the template, its batch run and `AccKFull5` are still
missing, so Th-NV's non-vacuity remains witnessed only by the degenerate `Kid`. Not attempted: RC-37
(`K_blob`), RC-23's `K_TB`, RC-36's history direction (see "Missing:"). New spec issues 38, 39.

**Phase 12 (2026-12-18): RC-23 partial (`K_map` done); stateful witness for the Th-G operation
half.** No existing definition or statement changed; three new leaf modules (`KMap5`, `KMapAcc5`,
`KMapNV5`; `Axioms.lean` extended to 363 names, all within `propext`, `Classical.choice`,
`Quot.sound`). **`K_map` on C-5:** `C5/KMap5.lean` states C-4.12's `K_map` codes as embeddings
(`codePut5`, `codeRemove5`, `qDl5`, `qIn5`, `gAbs5`, `TKV5`) and computes their invocations on
L₅/E₅ for every `H` (`invoke_put5`, `invoke_remove_present5`, `invoke_remove_absent5`,
`invoke_malformed5`), by reducing L₅ evaluation of TC-free atom-argument formulas to C-4.3's.
`C5/KMapAcc5.lean` makes `K_map` a syntactic template (`KMapS : STmpl5`, script = C-4.12's repaired
batch `script5` with placeholders, `mc_script5` via `metaCommitR_up_L0E5`), proves its invariant on
every reachable state (`kinv5`, `func_inv5`) and the complete FS-14 body: **`accKFull5_KMap H :
AccKFull5 (LK H) (rfL5E H) Formula.up (Adm5 (LK H)) frozen5 .frozen .strict .strict genesis (KMap5 H)`**
(A0–A5, A1(ii), T1, T2, κ = strict, for every `Adm5` allocator), `accK5_KMap`. A2 is shown against
every commit of the machine (frozen writer-set fixed, `frozen_noninterference`). `C5/KMapNV5.lean`:
**`thG_op_nonvacuous_KMap`** — every hypothesis of `thG_op5_full` discharged for `put(k, v)` at
`Alloc05`, π = (7 5000), with the invocation writing `(k, v)` into the (empty) frozen head
(`kmap_run05`). RC-22, RC-37, RC-36's history direction, RC-1's linear bound: not attempted
(see "Missing:"). No new spec issues.

**Phase 11 (2026-12-18): spec issue 35 repaired; RC-21, RC-24, RC-26 done.** No existing definition
or statement changed (one docstring in `Persist5`); five new leaf modules (`Slot5`, `ThGCl5`,
`Persist5`, `MetaSetext5`, `WRho5`; `Axioms.lean` extended to 351 names).
**Issue 35 (scripts semantic):** `C5/Slot5.lean` adds a syntactic subclass, `STmpl5` (script a list
of `Commit5` with slot Idents, resolved by `instS5 slots θ`; `STmpl5.toTmpl5`), with Ident
substitution `Commit5.subst` and its laws (`LRen.commit_subst5`: renaming commutes with
substitution for every `MetaOK` logic). **`STmpl5.kfix`** proves `KFix5` (no longer assumed) for
every π fixing the template's Idents and query Idents; `Uniform5`, `STmpl5.uniform`,
`STmpl5.uniform_L5E`. **RC-21 (G1b′, MC-T10c):** `C5/ThGCl5.lean` ports `C44.ThG.not_acc_cl`
(`AllocB5`, `adm5_AllocB5`, `AInv5`, `allocB5_step`, `add_step5`): **`not_acc_cl5`** (every
`Uniform5` template), **`not_acc_cl_syn5`** (no syntactic template satisfies `AccKFull5` for
`SCl srt`, ν = up-to-veto), `not_acc_cl_synK5` (`AccK5` form), `not_acc_cl_lt5`.
**RC-24 (MC-T26):** `C5/Persist5.lean` builds `tsys5 L` from C-5's `invoke`/`metaCommitP`
(`committed_iff_reachable5`) and re-runs the generic persistence layer on it: (a)–(f), (h),
projection, FA-7 (`rollback_loses_ack5`, instance on L₅); (g)/(h′) under `Setext5 L`, which
`C5/MetaSetext5.lean` discharges on L₅/E₅ (`meta_setext5`, port of `C43/MetaSetext.lean`;
**`setext5_L5E`**, `persist_safe_eq5_L5E`, `serial_D2_eq5_L5E`). **RC-26:** `C5/WRho5.lean` models
presentations and W-4's single `T_R^{(w)} = max_P` (`PRefModel`, `TR5`, `wRep5`): `TR5_antitone`,
**`wRep5_spec`** (annotated references), `wRep5_spec_fix39` (any member, Fix 39 with `max_P`),
`TR5_single`, and **`x4_narrowing`** (R15 X-4: two presentations each fit, the maximum never).
New spec issues 36, 37.

**Phase 10 (2026-12-18): spec issue 33 repaired; RC-19, RC-20 done; RC-7, RC-31, RC-33, RC-34 done;
RC-1, RC-36 partial.** No existing definition or statement changed; seven new modules, all leaves
(`MetaUpR`, `ThGW5`, `Lemmas5`, `Vec9`, `Cost5Rows`, `AllocWF5`; `Axioms.lean` extended).
**Issue 33 (NO-13 with in-code/in-guard placeholders):** `C5/MetaUpR.lean` embeds C-4.12's repaired
batches `C43.P2.MetaOpR` (`base`, `installOpS`, `installGuardS`; FS-6 item 37) by `Emb.mopRUp` and
proves **`Emb.metaCommitR_up`**: C-5's `metaCommitP` on embedded state/batch = embedding of
**`C49.metaCommitRL L`** (C-4.12's own machine, `metaCommitRL L0E` in `C412/AccEAlloc.lean`), same
label (`install(I)`), post-state, mints, every `M`; hypotheses `Emb.MetaOK` (phase 4) and the new
`Emb.SlotOK` (the logic's Ident lists are L0's; `uF`/`uQ` commute with Ident substitution).
Not weakened: `Emb.metaCommitRL_base` shows `metaCommitRL L` on `ops.map .base` is phase 8's
`metaCommitP45 L`, so `Emb.metaCommitR_up_base` re-derives `Emb.metaCommitP_up`'s statement.
Steps/reachability: `Emb.stepR_up`, `Emb.reachableR_up`; L0E (every `H`, `E₅^{64}`, no
hypothesis): **`metaCommitR_up_L0E5`**, **`reachableR_up_L0E5`** (`C49.ReachableL L0E` states embed).
**RC-20/RC-19:** `C5/ThGW5.lean` models A1(ii) (`TmplOp5.A1ii_5`, `α ∈ Σ_S`) and T2 (`TmplOp5.T2_5`,
`Inv_S` translated along η and by `up : C43.Formula → Fm`, state or transition form, C-4.12's
`plainS`/`postS`), the complete body `AccKFull5` (`AccKFull5.toAccK5`), and a witness with an
operation: `Kid` for `RegF id` (one MO2 installing the empty program; α constant; κ = opaque),
**`accKFull5_Kid`** for every allocator of `Adm5` on L₅/E₅, **`thG_op_nonvacuous5`** (every
hypothesis of the Th-G operation half discharged, π = (7 5000), the invocation succeeds, π moves
σ₀), **`thnv_nonvacuous5`** (Th-NV's `hacc` discharged). The witness is degenerate (see RC-19).
New spec issue 35 (model gap: scripts are semantic, so G1b′ cannot be ported as stated).

**Phase 9 (2026-12-18): repair of spec issue 32 (model gap), RC-12, RC-25, RC-29, RC-35.**
Batch placeholders `#(i′, j)` may now occur **inside MO2 codes and MO5 constraints** (C-4.12 FS-6
item 37; port of C-4.12's `MetaOpR`/`resolveR`/`resolveR_slot_alpha`). **Definitions that
changed:** `Logic5` has two new fields `renF`, `renQ` (Ident renaming of formulas / queries; L₅:
`Formula.ren`, `Query.ren`); `MetaOpP` has two new constructors `installOpS code sub` and
`installGuardS κ sub g` (`sub : List (Nat × PH)`, slot Idents bound to placeholders; slots are not
literals of the batch: `litIdents` drops the slot keys and adds the placeholders' literals);
`resolveOne`, `resolveGo`, `resolveP` take the logic `L` (they substitute resolved slots with
`Code.subst L`/`L.renF`); new `substF5`, `Code.subst`, `subKeys5`, `subLits5`, `resSub5` (Core);
`LRen.MetaOK` has six new fields (`rF_eq`, `rQ_eq`, `renF_comp`, `renQ_comp`, `renF_congr`,
`renQ_congr`; all proved for L₅ in `metaOK_L5`, via new `Formula.ren_congr5`, `Query.ren_congrI5`
etc.). **Statements that changed** (none weakened as a claim about old batches):
`LRen.resolveOne_ren`, `resolveGo_ren`, `resolveP_ren` now assume `MetaOK` and π injective;
`LRen.litIdents_ren`, `litsP_ren` assume π injective (Reach); **`LRen.mopP_fix` is removed** (π·op = op
is false for an operation with slots) and replaced by slot alpha-conversion `LRen.resolveOne_fix`,
`resolveGo_fix`, **`LRen.metaCommitP_slot_alpha`** (Mint; C-4.12 `resolveR_slot_alpha`), so
`mintRenamingMeta` keeps its statement; `Good.resolveOne_mints'`, `resolveGo_mints`, `resolveP_mints`
take `L` implicitly. **`Vec.q1_frozen_seal_blocked5` held at commit ccc3b22** (phase 8: on the
pre-repair model a frozen head can never be sealed) and is **replaced** by the positive B-T8e check
(4) **`Vec.q1_frozen_sealed5`**. Every C5 module downstream of Core was re-checked and rebuilt one at
a time in dependency order; edits were needed in Core, MetaUp, Reach, Mint, Perm, Good, ThGA,
Frozen, Vec5. New modules `RespI5.lean` (RC-12 invocation half), `FrozenCor5.lean` (RC-29
B-T8f-cor), `Safe5.lean` (RC-25). `Axioms.lean`: 245 names (+31; the issue-32 witness replaced), all
within `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. New: spec issues 33 (model gap,
NO-13 coverage) and 34 (`safe` and let variables).


**Phase 8 (2026-12-18): repair of spec issue 31 (model defect).** `C5/Core.lean`'s `metaCommit`
now fails the installation check with **`install(I)`, `I := guardIdx C′ 0 ops`, the 0-based
operation indices of the MO5s whose minted guard is in `C′`** (FS-6 as C-4.12 writes it; port of
`C45.guardIdx` / `C45.metaCommit5`, including the condition "if `I ≠ ∅`"). `installFails` (= `C′`,
the failing guards' Idents) is unchanged and is now only an intermediate. New in Core:
`guardIdx`, `opGuards`, `applyOp(s)_newGuards`, `guardIdx_nil_iff`, `guardIdx_congr`, `guardIdx_lt`,
`mem_installFails`, `installIdx_ne_nil_iff` (`I ≠ ∅ ⟺ C′ ≠ ∅`: admission and post-states are
unchanged), `metaCommitC` (the pre-repair function, kept for the relation), `liftIdx`,
**`metaCommit_eq_liftIdx`** (repaired = pre-repair with the label relabelled), `liftIdx_ok`.
**Definitions that changed:** `Core.metaCommit` (label), `MRes.install`'s field renamed `C → I`;
`Reach.LRen.mres` no longer renames `install` payloads (indices are fixed by π; new
`LRen.guardIdx_ren`). **Statements that changed** (no theorem was weakened):
`Emb.metaCommit_up`, `Emb.metaCommitP_up`, `metaCommitP_up_L0E5` (MetaUp, NO-13) now have C-4.12's
side as `C45.metaCommit5` / new `metaCommitP45` (C43 placeholder resolution + `metaCommit5`,
i.e. the `install(I)` label, = `C49.metaCommitRL`'s shape) instead of `C43.metaCommit(P)` (C-4.4's
`install(C′)`), with `metaCommitP45_ok` (same admitted steps, so `stepMC_up`, `steps_up`,
`reachable_up` keep their statements). Before the repair both sides carried Idents and agreed; now
both carry indices. `LRen.metaCommit_ren` / `metaCommitP_ren` keep their statements over the new
`mres`. Proof edits only: `G.metaCommit_ok` (Good; uses `installIdx_ne_nil_iff`),
`no_store_wide_brick` (Frozen; `guardIdx` in the simp set). **Every C5 module downstream of Core
was re-checked and rebuilt one at a time in dependency order** (Core, Run, InvokeUp, ObsGen, WF,
Cost5, Anti5, MetaUp, Cost5Gen, InvokeEq, Reach, SetExt, Mint, Perm, ThG, Fuel, Good, ThGA, Frozen,
ThGOp, Exposure, ThNV, InvType, Vec5, Utv5, Resp5); only Core, MetaUp, Reach, Good, Frozen needed
edits. Then `Resp5.lean` was rewritten (RC-12/RC-30 port, below) and `Vec5.lean` extended (RC-35).
`Axioms.lean`: 214 names (+23; the counterexample's name removed), all within `propext`,
`Classical.choice`, `Quot.sound`; no `sorryAx`. **New model gap found: spec issue 32** (no batch
placeholders inside codes/constraints, so frozen heads can never be sealed).

**Record of the phase-7 counterexample (superseded).** At commit bd9e855 `C5/Resp5.lean` proved
`Quintessence.C5.Resp.install_label_choice_dep5`: `Reachable Lv ρG ∧ Gen ⊆ ρG.alloc ∧
admissibleMP Lv ρG [.installGuard post7 (.lit 8)] [9] ∧ … [10] ∧ metaCommitP Lv ρG 2 [.installGuard
post7 (.lit 8)] [9] = .install [9] ∧ … [10] = .install [10] ∧ 9 ∉ ρG.alloc ∧` the two results differ
(`post7 := ∃x:Ident. #7^post(x)`). It held on the pre-repair model and is false now; it is replaced
by `Resp.install_label_choice_indep5` (both choices give `install [0]`).

**Phase 7 (2026-12-18).** New modules `InvType.lean` (RC-13: `qsound_L5`, so Inv-TYPE holds on L₅
unconditionally; general Inv-STATE `G.inv_state` and `inv_state_L5E`), `Vec5.lean` (concrete
vectors on `L5 Hs (cost5 Hs)`: B-T2-chk, B-T5c, B-T6-chk, B-T8g-i, B-T8g-neg, B-T14c, B-T21b,
MC-T25 checks), `Utv5.lean` (RC-19: owner-script up-to-veto variant of Th-NV, every ν),
`Resp5.lean` (RC-12/RC-30: **counterexample** — the C5 model's `install` label carries rolled-back
guard Idents, so MC-T28(b)'s meta half is false on the model; spec issue 31). No existing
definition changed. `Axioms.lean` gained 4 imports and 23 names (191 in all; all within `propext`,
`Classical.choice`, `Quot.sound`; no `sorryAx`). RC-5 and RC-9 are now marked **paper-only by
spec** (C-5.4 §3.3: "RC-5 and RC-9 stay [IA]"; §3.6 RC-5 "[IA] only, by design").

**Phase 6 (2026-12-18).** New modules `ThGA.lean` (RC-20: FS-0's allocator class `Adm5`, its closure
under conjugation, Th-G observer half over the class, over D1 domains, clean G1b form, non-vacuity),
`ThGOp.lean` (RC-20: FS-14 A0–A3, A5, T1 on C-5's machine, Th-G operation half), `Good.lean` (RC-13:
port of C-4.12 `Inversion`/`Invariants`/`Preservation`, namespace `C5.G`), `Frozen.lean` (RC-13,
RC-17, RC-16: port of C-4.12 `Identity`/`Sealing`/`Sovereignty`), `Exposure.lean` (RC-16: exposure
bound, verdict capping, L₅/E₅ instances), `ThNV.lean` (RC-19 core). **One definition changed:**
`ThG.Tmpl5.Q` is now `Theta5 → S.Ob → Qm` (`Q_q[θ]`, as C-4.12's `Query.ren (K.inst θ)`), with
`KFix5.Q` and `A4_5` adjusted; without it no template could observe a minted head (the
non-vacuity witness needs it). `ThG.lean` and every dependent module were re-checked; `Axioms.lean`
gained 6 imports and 51 names (168 in all). The C-4.12 ports were made by copying the C-4.12
proofs onto C-5's definitions; the only adaptations were `Logic → Logic5`, `List Val → List AVal`
for arguments, `Fact.subj` (added), `QSound` (argument match per Δ4, `Rel` tuple by tuple), and
three `open`/dot-notation fixes. No proof needed a new idea: C-5's FS-6 and FS-8 are C-4.12's, and
C-5's `invoke` has C-4.12's step structure.

**Phase 3 (2026-12-18), §1.0M M-1 and M-3.** The tracking target is now
**`foundations/candidates/C-5.4.md`** (§3.3 RC-1..RC-37, §3.5 NO-1..NO-14, §3.6 freeze list). Per
C-5.4 §1.0L, spec issues 1–12 below are resolved normatively (11 need no model change; issue 2
needed M-1, now done). Module docstrings now cite C-5.4 (M-2, done in phase 4; C-5.4 keeps
C-5.2/C-5.3's Δ numbering). Phase-3 changes: the let-variable test of 𝓛0 (NO-14) in `Core.lean`;
new modules `WF.lean`, `Cost5Gen.lean`, `InvokeEq.lean`. **No evaluator, E₅ row, FS-7, M-in or
`WF_T` definition changed**; every module downstream of `Core` was rebuilt and re-checked
(the concrete run `Run.lean` still reduces by `rfl` with the new test inside `codeOK`).


**Phase 5 (2026-12-18).** New modules `SetExt.lean` (RC-11 invocation set-extensionality,
RC-15 FS-9.2, RC-14 frame, generic over a new `LSet` abstraction: eval/cost/evalQ read relations
and `π̄` only as sets), `Perm.lean` (RC-17 permanence and MC-T7), `Fuel.lean` (RC-18, RC-16 state-local
part), `ThG.lean` (RC-20 FS-14 bookkeeping and Th-G observer half). C-4.12's proofs
(`C43/Dependence`, `Targets`, `Sovereignty`, `C413/ThGE`) are re-run on C-5's own types. **No
definition in an existing module changed**; only `Axioms.lean` was edited (4 imports, 30 names).
New `.olean`s built one module at a time (`lake build Quintessence.C5.{SetExt,Perm,Fuel,ThG}`).

**Phase 4 (2026-12-18).** New modules `Reach.lean` (meta-commit equivariance, reachability under
renaming), `Mint.lean` (RC-10 mint renaming), `Anti5.lean` (E₅ antitone in `u`), `MetaUp.lean`
(NO-13 / M-4 meta-commit conservativity over L0E). Old modules: docstrings only (M-2); every C5
module was re-checked and rebuilt one at a time. **No definition changed.**

Spec: written against `foundations/candidates/C-5.2.md` (draft 3), §3.3 RC-1..RC-37; now
tracked against **`C-5.3.md` (draft 4)**, which per the coordinator leaves L₅, Β₅, E₅, FS-7,
M-in and WF_T unchanged. (Phase 4: module docstrings now cite C-5.4, M-2.)

### Impact of C-5.3 on these definitions

* **E-13(a)** (each `δ_o` and `WF_T` is its own guard-list member, never conjoined): no
  definition changes. `Run.code8` already has `WF_Seq` as a separate member `(lShape, wfSeq)`
  of `G`; `firstFail` evaluates each member alone. `e7_alone`/`e7_conj` are a machine-checked
  witness that the rule is necessary (conjoining changes the active domain).
* **W-4** (`T_R` = max over presentations of Σ time, for Set/Map runs): not affected — `w_ρ`
  and `T_R` are not modelled here (RC-26 open). Any later port must follow W-4: for a presentation
  `P`, `T_R^{(w)}(ρ, P) := Σ_t time_R^{(w)}(ρ_P, t)` and **`T_R^{(w)}(ρ) := max_P T_R^{(w)}(ρ, P)`**, the
  only definition (not the sum of FS-12.5's per-step maxima). Phase 2 defines only the host-side
  run charges that E₅ needs: `Cost5.inAllow` (`‖ā‖_u = cells_u(in(ā))`, the measure of FS-12.9's
  additive input allowance) and `Cost5.obsH` (FS-12.6 `obs_H`, decoder charge a parameter).
* **Collisions gone; `H : String → String`.** No collision notion is modelled (`AdmH` only
  fixes a 32-byte output length and is assumed by no theorem; it could be deleted). `H` stays
  `Str → Str` = `List UInt8 → List UInt8` because FS-1 `Str` is a byte string in the model;
  see spec issue 1. All theorems are for every `H`, so nothing depends on the choice. Lean 4.36 core, no
`sorry`/`admit`/`axiom`/`native_decide`. Axiom audit: `C5/Axioms.lean` (all phase-1 and phase-2 key
theorems use only `propext`, `Classical.choice`, `Quot.sound`; checked 2026-12-14; phase 3 re-run with 63 names, 2026-12-18).

Status legend: **done** = machine-checked here, in the form stated; **partial** = some halves
machine-checked, the rest open; **open** = not ported (definitions may exist).

## Modules (watchdog peak memory)

| Module | Content | Peak MB |
|---|---|---|
| `C5/Values.lean` | Β₅(H): `·`, `++`, `ser`, `H`, `=`, Fix 61 total order | 311 |
| `C5/L5.lean` | L₅ syntax + evaluator (`ARG_i`, LET-Σ, LET-CAT, new terms) | 304 |
| `C5/Conservative.lean` | L₅ conservative over L0E | 321 |
| `C5/Generic.lean` | Ident-genericity of `eval`, `evalQ` | 355 |
| `C5/MIn.lean` | M-in `in`, injectivity, NO-1, NO-2 | 308 |
| `C5/Core.lean` | FS-2..FS-7 machine with `Rel` arguments, `L5` instance | 318 |
| `C5/Run.lean` | concrete run (Seq arg, `++`, CAT, shape guard), E-7 | 306 |
| `C5/CatOrder.lean` | **phase 2.** RC-4 / spec issue 4: CAT and LET-Σ order-independence | 252 |
| `C5/GenericSet.lean` | **phase 2.** Set-form genericity, set-extensionality, locality (evaluation) | 295 |
| `C5/ObsGen.lean` | **phase 2.** G1b observer half at the observer level (RC-20 partial) | 260 |
| `C5/InvokeUp.lean` | **phase 2.** Invoke-level conservativity: C-5 `invoke` embeds C-4.12's (L0E) | 340 |
| `C5/Cost5.lean` | **phase 2.** E₅ (Δ10 rows, `hc_u`, Fix 55), conservativity over E₀, `obs_H`, allowance | 325 |
| `C5/Core.lean` (phase 3 edit) | **M-1**: `Formula.binders`, `Formula.letOK`; `Formula.progOK` adds `letOK []`, `Query.progOK` adds `letOK x̄` | 320 (9 s) |
| `C5/Run.lean` (re-checked) | concrete run, now through the new `codeOK` | 313 (4 s) |
| `C5/InvokeUp.lean`, `C5/Cost5.lean`, `C5/ObsGen.lean` (re-checked, unchanged) | rebuilt against the new `Core` | 341 / 321 / 29* (5 / 6 / 2 s) |
| `C5/WF.lean` | **phase 3.** NO-14: no-shadowing, query let prefix, concrete accept/reject instances | 300 (4 s) |
| `C5/Cost5Gen.lean` | **phase 3.** E₅ renaming invariance, locality, set-extensionality (RC-2/3/4/6 cost halves) | 308 (5 s) |
| `C5/InvokeEq.lean` | **phase 3.** RC-11 invocation half: `invoke` equivariance, generic logic + L₅/E₅ instance | 358 (5 s) |
| `C5/Axioms.lean` (phase 3) | `#print axioms` (phases 1–3; 63 names) | 262 (2 s) |
| `C5/Reach.lean` | **phase 4.** RC-11: meta-commit equivariance (FS-6, M-commit with placeholders), steps, reachability of π·σ; L₅/E₅ instance | 351 (7 s) |
| `C5/Mint.lean` | **phase 4.** RC-10: mint renaming for `invoke` and meta-commits | 291 (4 s) |
| `C5/Anti5.lean` | **phase 4.** RC-6 residue: E₅ non-increasing in `u` | 279 (3 s) |
| `C5/MetaUp.lean` | **phase 4.** NO-13 / M-4: meta-commit, step and reachability conservativity over L0E | 358 (6 s) |
| all other C5 modules (phase 4 re-check after M-2 docstrings) | unchanged code; peaks 252–358 | ≤ 358 (2–9 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–4; 87 names) | 262 (3 s) |
| `C5/SetExt.lean` | **phase 5.** RC-11 set-extensionality, RC-15 FS-9.2, RC-14 frame; `LSet`, `DepHyp5`, `lsetL5E` | 332 (4 s) |
| `C5/Perm.lean` | **phase 5.** RC-17 permanence, MC-T7; `invoke_ok5`, `invoke_nonuser5`, `meta_user5` | 322 (6 s) |
| `C5/Fuel.lean` | **phase 5.** RC-18 fuel (MC-T14′(b, c, d)), RC-16 state-local verdict dependence | 299 (4 s) |
| `C5/ThG.lean` | **phase 5.** RC-20 FS-14 bookkeeping, Th-G observer half | 260 (2 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–5; 117 names; all within `propext`, `Classical.choice`, `Quot.sound`) | 279 (3 s) |
| `C5/ThG.lean` (phase 6 edit) | `Tmpl5.Q` θ-dependent; `KFix5.Q`, `A4_5`, `thG_obs5` adjusted | 254 (3 s) |
| `C5/ThGA.lean` | **phase 6.** RC-20: `Adm5`, `LInv`, `conjA5`, `LInv.adm5_conj`, Th-G over the class / over D1 domains / clean form; `Alloc05`; non-vacuity (`S1`, `K1`) | 337 (7 s) |
| `C5/ThGOp.lean` | **phase 6.** RC-20: `TmplOp5`, A0–A3, A5, T1, `AccK5`, Th-G operation half | 274 (3 s) |
| `C5/Good.lean` | **phase 6.** RC-13: `G.Good`, `G.good_reachable` (port of C-4.12 Inversion/Invariants/Preservation, 1.4 k lines) | 402 (12 s) |
| `C5/Frozen.lean` | **phase 6.** RC-13/16/17: Identity, Sealing (MC-T3), Sovereignty (Inv-CONSENT, MC-T8′(b)) ports | 328 (4 s) |
| `C5/Exposure.lean` | **phase 6.** RC-16: exposure bound, `classify_capped`, L₅/E₅ instances | 309 (4 s) |
| `C5/ThNV.lean` | **phase 6.** RC-19: Th-NV core on C-5's machine | 305 (5 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–6; 168 names; all within `propext`, `Classical.choice`, `Quot.sound`) | 262 (3 s) |
| `C5/InvType.lean` | **phase 7.** RC-13: `qsound_L5`, `typed_reachable_L5E`, `eval_prin5`, `G.meta_new_guards`, `G.StateLogic`, `G.inv_state`, `inv_state_L5E` | 327 (6 s) |
| `C5/Vec5.lean` | **phase 7.** RC-13/27/28/29/32/35 concrete vectors (`rfl`/`decide`) | 320 (5 s) |
| `C5/Utv5.lean` | **phase 7.** RC-19: `UInv`/`WInv` preservation, `ScriptByOwner5`, `utv_sigma0_no_granted_guard5`, `thnv_utv_owner5`, `thnv_utv_owner5_L5E` | 335 (4 s) |
| `C5/Resp5.lean` | **phase 7.** RC-12/RC-30: `install_label_choice_dep5` (counterexample) | 262 (3 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–7; 191 names; all within `propext`, `Classical.choice`, `Quot.sound`) | 269 (3 s) |
| `C5/Core.lean` (phase 8 edit) | spec issue 31 repair: `guardIdx`, `metaCommit` label `install(I)`, `installIdx_ne_nil_iff`, `metaCommit_eq_liftIdx` | 342 (6 s) |
| `C5/MetaUp.lean` (phase 8 edit) | `metaCommitP45`, `metaCommitP45_ok`, `Emb.guardIdx_up`; NO-13 against `C45.metaCommit5` | 361 (6 s) |
| `C5/Reach.lean` (phase 8 edit) | `LRen.mres` fixes `install`; `LRen.guardIdx_ren` | 354 (7 s) |
| `C5/Good.lean`, `C5/Frozen.lean` (phase 8 proof edits) | `G.metaCommit_ok`; `no_store_wide_brick` | 395 / 326 (16 / 4 s) |
| all other C5 modules downstream of Core (phase 8 re-check, unchanged) | Run 315, InvokeUp 337, ObsGen 251, WF 297, Cost5 321, Anti5 270, Cost5Gen 307, InvokeEq 358, SetExt 334, Mint 291, Perm 322, ThG 277, Fuel 298, ThGA 338, ThGOp 266, Exposure 279, ThNV 305, InvType 326, Utv5 327 | ≤ 358 (2–6 s) |
| `C5/Vec5.lean` (phase 8 edit) | RC-35: B-T8e checks (1)–(3) `q1_checks5`, issue-32 witness `q1_frozen_seal_blocked5`, `Rel`-argument run on E₅ `rel_arg_run5` | 321 (6 s) |
| `C5/Resp5.lean` (phase 8 rewrite) | RC-12/RC-30: MC-T28(a) meta + observer clause, MC-T28(b) meta half, B-T28c vectors | 261 (3 s) |
| `C5/Core.lean` (phase 9 edit) | issue-32 repair: `renF`/`renQ`, `installOpS`, `installGuardS`, slot substitution in `resolveOne` | 339 (6 s) |
| `C5/Reach.lean` (phase 9 edit) | `MetaOpP.ren5` on slots, `code_subst_ren`, `MetaOK` fields, `Formula.ren_congr5` | 370 (10 s) |
| `C5/Mint.lean` (phase 9 edit) | slot alpha-conversion `resolveOne_fix`, `metaCommitP_slot_alpha` | 291 (5 s) |
| `C5/Good.lean`, `Perm`, `Frozen`, `ThGA`, `MetaUp` (phase 9 edits) | `resolveP L`; S-cases | 407 / 324 / 322 / 337 / 358 (12 / 6 / 4 / 6 / 6 s) |
| other C5 modules downstream of Core (phase 9 re-check, unchanged) | Run 319, InvokeUp 343, ObsGen 281, WF 297, Cost5 322, Anti5 257, Cost5Gen 308, InvokeEq 356, SetExt 337, ThG 281, Fuel 299, ThGOp 261, Exposure 261, ThNV 299, InvType 334, Utv5 324, Resp5 268 | ≤ 356 (3–6 s) |
| `C5/Vec5.lean` (phase 9 edit) | B-T8e check (4) `q1_frozen_sealed5` | 327 (8 s) |
| `C5/RespI5.lean` (phase 9, new) | RC-12: MC-T28(a)/(b) invocation half | 312 (6 s) |
| `C5/FrozenCor5.lean` (phase 9, new) | RC-29: B-T8f-cor, acc forms, non-vacuity | 287 (3 s) |
| `C5/Safe5.lean` (phase 9, new) | RC-25: let transfer, `tcFree5`/`safe5`, M10-3 bridge | 312 (4 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–9; 245 names; all within `propext`, `Classical.choice`, `Quot.sound`) | 259 (3 s) |
| `C5/MetaUpR.lean` (phase 10, new) | issue 33: NO-13 against `C49.metaCommitRL L` (slots in codes/constraints) | 283 (3 s) |
| `C5/ThGW5.lean` (phase 10, new) | RC-19/RC-20: A1(ii), T2, `AccKFull5`, witness `Kid`, non-vacuity | 290 (3 s) |
| `C5/Lemmas5.lean` (phase 10, new) | RC-33/RC-34: invocation lemmas (C-4.1-CTX-O), run-class and template lemmas, `Runs_owner` | 313 (6 s) |
| `C5/Vec9.lean` (phase 10, new) | RC-31: B-T9a/b/c | 284 (3 s) |
| `C5/Cost5Rows.lean` (phase 10, new) | RC-7: E₅ new-row lemmas | 244 (3 s) |
| `C5/AllocWF5.lean` (phase 10, new) | RC-36 (class form), RC-1 (argument-context test) | 267 (3 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–10; 305 names; all within `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`) | 287 (3 s) |
| `C5/Slot5.lean` (phase 11, new) | issue 35: slot syntax `STmpl5`, `Commit5.subst`, `STmpl5.kfix` | 259 (7 s) |
| `C5/ThGCl5.lean` (phase 11, new) | RC-21: G1b′ `not_acc_cl5`, `not_acc_cl_syn5` | 263 (3 s) |
| `C5/Persist5.lean` (phase 11, new) | RC-24: `tsys5`, MC-T26 (a)–(h′), projection, FA-7 | 345 (7 s) |
| `C5/MetaSetext5.lean` (phase 11, new) | RC-24 (g)/(h′): meta set-extensionality, `setext5_L5E` | 260 (4 s) |
| `C5/WRho5.lean` (phase 11, new) | RC-26: `T_R^{(w)} = max_P`, `wRep5_spec`, X-4 witness | 275 (3 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–11; 351 names: 304 `[propext, Classical.choice, Quot.sound]`, 27 `[propext, Quot.sound]`, 20 `[propext]`; no `sorryAx`) | 277 (3 s) |
| `C5/KMap5.lean` (phase 12, new) | RC-23: `K_map` codes and their invocations on L₅/E₅ | 334 (31 s) |
| `C5/KMapAcc5.lean` (phase 12, new) | RC-23: `KMapS`, `kinv5`, **`accKFull5_KMap`** | 359 (17 s) |
| `C5/KMapNV5.lean` (phase 12, new) | RC-19/RC-20: `thG_op_nonvacuous_KMap` | 276 (3 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–12; 363 names; the 12 new ones `[propext, Classical.choice, Quot.sound]`; no `sorryAx`) | 279 (3 s) |
| `C5/Coop5.lean` (phase 13, new) | RC-22: FS-12.6 charges on C-5 (`workH5`, `wbitsH5`, `spaceH5`), `CoopT5`, `gradeCoop5` (Δ7 allowance), transfer `workH5_up` … `gradeCoop5_of_SE` | 1011 (42–49 s) |
| `C5/Coop5KMap.lean` (phase 13, new) | RC-22: **`kmap_grade_coop5`**, `kmap_coop5_nonvacuous`; `K_slowfail` on C-5, **`slowfail_grade_false5`** | 281 (3 s) |
| `C5/Reg5.lean` (phase 13, new) | RC-19 (partial): `RegF (· + 1)`'s `step` on L₅/E₅, `invoke_step5`, `regVal_step5`, `getR5` | 333 (33 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–13; 396 names; the 33 new ones: 28 `[propext, Classical.choice, Quot.sound]`, 4 `[propext, Quot.sound]`, 1 `[propext]`; no `sorryAx`) | 293 (3 s) |
| `C5/Core.lean`, `C5/Cost5.lean` (phase 14 edits) | M-17: `L5.cvocab` adds `letOK []`; M-16: `costQU5` under `letEnv`, `costQU5_up` proof | 356 / 323 (6 / 6 s) |
| `C5/Cost5Gen.lean`, `Anti5`, `Reach`, `MetaUp`, `AllocWF5` (phase 14 proof edits) | `costQU5_rel`, `costQU5_anti`, `renL5.cvocab`, `metaOK_L0E.cvocab`, `argctx_constraint5`; new `constraint_letOK5` | 307 / 245 / 370 / 360 / 256 (5 / 2 / 10 / 7 / 2 s) |
| `C5/Cost5Rows.lean` (phase 14 edit) | M-16 witness `LetCostEx` (`evalQ_q`, `costQU5_q`, `costQU5_q_gt`), `costQU5pre` | 258 (3 s) |
| other C5 modules downstream of Core (phase 14 re-check, unchanged) | InvokeUp 337, InvokeEq 357, ObsGen 251, ThG 254, ThGA 338, ThGOp 248, SetExt 327, Perm 321, Good 405, Frozen 320, ThNV 299, Exposure 252, Mint 307, Fuel 301, InvType 327, Run 294, Vec5 315, FrozenCor5 258, ThGW5 260, Lemmas5 313, WF 297, Utv5 323, Resp5 254, RespI5 310, Safe5 309, MetaUpR 262, Vec9 257, Slot5 260, ThGCl5 255, Persist5 344, MetaSetext5 261, WRho5 251, KMap5 340, KMapAcc5 358, KMapNV5 230, Coop5 1011, Coop5KMap 276, Reg5 334 | ≤ 1011 (2–45 s; Coop5 45 s, KMap5 31 s, Reg5 33 s) |
| `C5/Axioms.lean` | `#print axioms` (phases 1–14; 400 names: 347 `[propext, Classical.choice, Quot.sound]`, 31 `[propext, Quot.sound]`, 22 `[propext]`; no `sorryAx`) | 279 (2 s) |

(*) ObsGen finished within one 1 s watchdog sample; the true peak was not sampled. Peaks are
from `scripts/leancheck.ps1` (20 GB cap, 5 GB free-RAM floor); no run was killed. Dependency
`.olean`s were rebuilt one module at a time (`lake build Quintessence.C5.<M>` for Core, Run,
InvokeUp, Cost5, ObsGen, WF, Cost5Gen, InvokeEq).

## Results outside the RC table

### Phase 14 (C-5.6 freeze conditions C1, C2)

| Claim | Lean name | Status |
|---|---|---|
| **M-16** (V17-1, Δ10 "Query cost", F-31): output terms charged under `(b ∪ a)⁺` | `Cost5.costQU5` (changed definition); `costQU5_up`, `costQU5_anti`, `costQU5_rel`, `costQU5_generic`, `costQU5_congr`, `costQ_locality5`, `obsH` (statements unchanged) | done; **F-31 EXACT** |
| M-16 witness: a let-prefix product is charged on its operands' cells | `LetCostEx.evalQ_q`, **`LetCostEx.costQU5_q`**, `LetCostEx.costQU5_q_gt`, `costQU5pre` | done |
| **M-17** (V17-2, Δ15, F-35): MO5 applies the let test with empty scope, after placeholder resolution, on every MO5 path | `L5.cvocab` (changed definition), **`constraint_letOK5`**; `guardAuth_iff5`, `argctx_constraint5`, `metaOK_L0E`, `slotOK_L0E`, `Emb.metaCommitR_up`, `metaCommitR_up_L0E5`, `G.good_reachable`, `Vec.t9_vectors5`, `Vec.frozen_guards_constant_nonvacuous5` (statements unchanged) | done; **F-35 EXACT** |

### Phase 13 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| FS-12.6 host charges on C-5's machine (`L5 H E₅`, `u = w_H`; `‖args‖_u` counts `Rel` tuples) | `workH5`, `wbitsH5`, `spaceH5`, `guardsRun5`, `deltaOf5`, `cellsF5`, `arityF5` | done (definitions) |
| FS-12.9 (μ = wc, χ = coop) on C-5 with Δ7's additive allowance, A6-w, M8-4 | `CoopT5`, `coopStep5`, `induced5`, `evCharges5`, `rec5`, `coopRecords5`, `recOK5`, **`gradeCoop5`**, `gradeCoop5_sound` | done (definitions) |
| C-4.12's corrected charges are C-5's on atom-argument templates (left-hand sides unchanged; `obs_H` + `‖ā‖`) | `inAllow_up`, `guardsRun5_up`, `Tof_up` … `VOf_up`, **`workH5_up`**, **`wbitsH5_up`**, **`spaceH5_up`**, `upK`, `UpOK`, **`coopStep5_up`**, `coopStates5_up`, `induced5_up`, **`evCharges5_up`**, `ZE`, `coopRecords5_up`, `rec_up_mem` | done |
| §3.1(d) "positive grade claims stay true" for coop grades (right-hand sides only grow), machine-checked | **`gradeCoop5_of_SE`** (every `c ≥ 1`), `gradeCoopE_of_5_zero` | done |
| MC-T22(a-coop) on C-5 | **`kmap_grade_coop5`**, `kmapT5_ok`, `kmapT5_σ₀`, `kmapT5_tau`, `kmap_coop5_nonvacuous` | done |
| RC-19 core (not yet a witness): `RegF (· + 1)`'s `step` on a stored register | `C5X.RegEval.mem_qAll`, `mem_qInc`, `mem_qOne`, `mem_qGetR`, `Reg.codeStepR5`, `Reg.KR5`, **`Reg.invoke_step5`**, `Reg.rows_step5`, **`Reg.regVal_step5`**, `Reg.getR5` | partial |
| MC-T22(c) on C-5 with the allowance | `codeRemoveSF5`, `σsf5`, `σsf5_op`, `scriptSF_run5`, `KSFT5`, `ksft5_ok`, `C5X.SlowfailCa.slowfail_work_violation_ca`, **`slowfail_work_violation5`**, **`slowfail_grade_false5`**, `slowfail_large_N5`, `slowfail_instance5` | done |

### Phase 12 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| L₅ evaluation of TC-free atom-argument formulas/queries reduces to C-4.3's | `evalQ_tf`, `eval_tf`, `mem_qDl5`, `mem_qIn5`, `eval_gAbs5` | done |
| `K_map` script runs on C-5 for every admissible choice | `script5`, `admissible_script5`, **`mc_script5`**, `instantiate_KMap5`, `kmap_run05` | done |
| `K_map`'s invariant on every reachable state (frozen head functional) | `KF5`, **`kinv5`**, `inv_effect5`, `func_inv5` | done |

### Phase 11 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| Ident substitution on commits commutes with renaming (every `MetaOK` logic) | `Commit5.subst`, `SubstLaws`, `LRen.MetaOK.laws`, `Commit5.subst_congr5`, **`LRen.commit_subst5`**, `instS5_ren` | done |
| Script equivariance proved for syntactic templates (issue 35) | `STmpl5`, `STmpl5.toTmpl5`, **`STmpl5.kfix`**, `Uniform5`, `STmpl5.uniform`, `STmpl5.uniform_L5E` | done |
| C-5 transition system; committed = reachable | `Tx5`, `tsys5`, `step_iff_tx5`, **`committed_iff_reachable5`**, `tsys5_preserves` | done |
| MC-T2b(b′) for meta-commits with placeholders (any `LSet` logic) | `applyOp_congr5`, `applyOps_congr5`, `installFails_congr5`, `metaCommit_setext5`, **`meta_setext5`**, `setext5_of_lset` | done |

### Phase 10 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **NO-13 for C-4.12's repaired batches** (FS-6 item 37: placeholders inside MO2 codes and MO5 constraints), any embedding with `MetaOK` + `SlotOK`; L0E/E₅ no hypothesis | `Emb.mopRUp`, `Emb.SlotOK`, **`Emb.metaCommitR_up`**, `Emb.metaCommitRL_base`, `Emb.metaCommitR_up_base`, `Emb.stepR_up`, **`Emb.reachableR_up`**, `slotOK_L0E`, **`metaCommitR_up_L0E5`**, **`reachableR_up_L0E5`**, `Formula.up_ren`, `Query.up_ren` | done |
| FS-14 A1(ii), T2; complete per-template body | `TmplOp5.A1ii_5`, `TmplOp5.T2_5`, `plainS5`, `postS5`, `TmplOp5.etaF5`, `AccKFull5`, `AccKFull5.toAccK5`, `thG_op5_full` | done |
| Witness with an operation: `RegF id`, template `Kid` (empty program `code0`), every `Adm5` allocator, L₅/E₅ | `invoke_code0`, `evalQ_q0`, `kid_mc_ok`, `instantiate_Kid`, `findOp_Kid`, **`accKFull5_Kid`** | done |
| Th-G operation-half non-vacuity; Th-NV non-vacuity | **`thG_op_nonvacuous5`**, **`thnv_nonvacuous5`** | done (degenerate witness, RC-19 note) |
| RC-34 invocation lemmas | `invoke_inadmissible_iff5` (C-0-ADM-INV), **`invoke_outs5`** (C-7-10 / C-4.1-CTX-O), `invoke_ctx5`, `invoke_sealed_spec5` (C-7-7S), `invoke_dead_spec5` (C-7-8), `installFails_spec5` (C-6-IC), `guardAuth_iff5` (C-6-MO5), `ctx_o_instance5` | done |
| RC-33 template/run-class lemmas | `KReach5_spec` (C-14-KR), `runs_frozen5`, `runC5_spec`, `allowedR5`, `opExcl5`, `allowedR5_frozen`, `allowedR5_owner` (C-14-RUNS), `instantiate5_spec` (C-11.1-INST), `instantiate5_reachable`, `kreach5_reachable`, `A2_5_def`, `A3_5_def`, `A4_5_def`, `A4D_5_def`, `A5_5_def` | done |
| RC-31 vectors | `Vec.t9_vectors5` (B-T9a, B-T9b, stranger refused, revoke, B-T9c), `Vec.t9a_generic5`, `Vec.t9b_generic5`, `Vec.ρG1_reachable` | done |
| RC-7 new rows | `tcost5_mul`, `tcost5_cat`, `tcost5_ser`, `tcost5_hash`, `tcost5_hash_str`, `hcU_pos`, `costE5_argRel`, `costE5_letSum`, `costE5_letCat`, `catCharge_ge_out`, `sumL_ge` | done |
| RC-36 class form; RC-1 argument-context test | `adm5_iff`, `adm5_cost_indep`, `mem_litsI_rel`, `admissible_lit_false`; `sigOK_iff`, `argctx_prog5`, `argctx_query5`, `argctx_constraint5` | done (rows partial) |

### Phase 9 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| FS-6 item 37: placeholders inside codes/constraints commute with renamings; slot alpha-conversion | `LRen.code_subst_ren`, `LRen.resolveP_ren`, **`LRen.resolveOne_fix`**, **`LRen.metaCommitP_slot_alpha`** | done |
| B-T8e check (4): a frozen head registered and sealed in one batch (code `put` naming it through a slot), honest `put` succeeds; the literal forms stay refused | **`Vec.q1_frozen_sealed5`**, `Vec.q1_setup_stepR5`, `Vec.Q1s_reachable5` | done |
| **MC-T28(a), invocations** (any logic with `HasRen`, reachable σ; L₅/E₅) | **`Resp.resp_idents_alloc_inv5`**, **`Resp.resp_idents_alloc_inv_L5E`**, `Resp.invoke_label_generic5`, `Resp.invoke_fail_label_bound5` | done |
| **MC-T28(b), invocations** (`Gen ⊆ Alloc`, two admissible choices, first fails ⇒ results **equal**; stronger than C-4.12's `ResEquiv`) | `Resp.relabel5`, **`Resp.fail_label_choice_indep_inv5`**, **`Resp.fail_label_choice_indep_inv_L5E`**, non-vacuity `Resp.fail_inv_instance5` | done |
| **B-T8f-cor** (MC-T8′(f) corollary) state form and A0 (frozen, strict) form over `KReach5` | `G.self_guard_persists5`, **`G.frozen_guards_constant5`**, **`frozen_guards_constant_acc5`**, `frozen_guards_constant_acc5₂`, `runScript5_steps`, `kreach5_steps` | done |
| B-T8f-cor non-vacuity on L₅/E₅ (a `self` guard on a frozen head, needs a slot in the constraint; literal forms refused) | **`Vec.frozen_guards_constant_nonvacuous5`**, `Vec.frozen_self_guard_literal5` | done |
| RC-25: predicates through lets; M10-3 agreement of corrected/uncorrected TC on `safe5` formulas through lets; model `δ_o` (`WF_Seq`, `δ7`) safe | **`let_transfer5`**, **`letCat_transfer5`**, `stateC_letSum5`, **`evalD_eq_of_safe5`**, **`eval_eq_of_safe5`**, `eval_eq_of_tcFree5`, `safe_of_tcFree5`, `wfSeq_safe5`, `safe5_let_start` | done |

### Phase 8 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **FS-6 install label = operation indices** (spec issue 31 repaired); `I ≠ ∅ ⟺ C′ ≠ ∅`; repaired = pre-repair relabelled | `guardIdx`, `metaCommit`, **`installIdx_ne_nil_iff`**, **`metaCommit_eq_liftIdx`**, `guardIdx_lt`, `guardIdx_congr` | done |
| `I` invariant under renaming; NO-13 against C-4.12's `install(I)` form | `LRen.guardIdx_ren`, `LRen.metaCommit_ren`, `Emb.guardIdx_up`, `Emb.metaCommit_up`, `metaCommitP45_ok`, `Emb.metaCommitP_up`, `metaCommitP_up_L0E5` | done (statements changed, see top) |
| **MC-T28(a), meta-commits** (every logic, every state): failures carry no Ident; `ok(M)`'s Idents are in `Alloc_σ′` | **`Resp.resp_idents_alloc_meta5`** (`respOf5` into C-4.5's `MResp`) | done |
| **MC-T28(a), observer clause (repaired)** on `L5 H cost`, every `H`, every cost, `Rel` arguments: reachable σ, `Rd`, `idents(Q)`, argument Idents ⊆ `Alloc` ⇒ every answer Ident ∈ `Alloc` | **`Resp.obs_idents_alloc5`** | done |
| **MC-T28(b), meta half**: `Gen ⊆ Alloc`, two admissible mint lists, a failure ⇒ equal results (generic over `HasRen`; L₅/E₅ instance with no hypothesis) | `Resp.LRen.mres_fail`, `Resp.relabel_meta5`, **`Resp.fail_label_choice_indep_meta5`**, `Resp.hasRen_L5E`, **`Resp.fail_label_choice_indep_meta_L5E`**, `Resp.gen_alloc5` | done |
| B-T28c (MC-T28(c)) and the replaced counterexample | `Resp.install_label_indices5` (`install [1]`, no Ident), `Resp.s1_no_remint5`, `Resp.fail_meta_instance5`, **`Resp.install_label_choice_indep5`** | done |
| B-T8e (MC-T8′(e)) checks (1)–(3); check (4) unreachable on the model (spec issue 32) | `Vec.q1_checks5`, `Vec.q1_frozen_seal_blocked5` (held at ccc3b22; replaced in phase 9 by `Vec.q1_frozen_sealed5`) | partial (done in phase 9) |
| A `Rel`-argument invocation run on E₅ (RC-35) | `Vec.rel_arg_run5` | done |

### Phase 7 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **`QSound` for L₅** (every `H`, every cost): query answers have their static output sorts (let-prefix outputs have the let's sort, `catAgg` sorts, terms) | `catAgg_srt`, `letEnv_var`, `term_sound5`, `var_sound5`, **`qsound_L5`** | done (closes spec issue 26) |
| **Inv-TYPE on L₅/E₅, unconditional** | **`typed_reachable_L5E`**, `typed_reachable_L5` | done |
| **Inv-STATE** (MC-T5(b), MC-T21(c)): every installed state constraint holds on every reachable state, for any logic with `G.StateLogic` (state constraints local to user facts, blind to `post`, principal and `invoked`); L₅ instance | `eval_prin5`, `G.meta_new_guards`, `G.StateLogic`, `G.rows_iff_seteq`, **`G.inv_state`**, `stateLogic_L5E`, **`inv_state_L5E`** | done |
| B-T2-chk (MC-T2) | `Vec.inv_id_attack_blocked5`, `Vec.nores_attack_blocked5`, `Vec.nores_code_constant_blocked5` | done |
| B-T5c (Inv-STATE attack), B-T6-chk (MC-T6′(i)), B-T8g-i (one guard per grant), B-T8g-neg, B-T14c, B-T21b | `Vec.inv_state_attack_blocked5`, `Vec.dep_pair_agrees5`, `Vec.p11_second_guard5`, `Vec.exposure_every_invocation_false5`, `Vec.fuel_exhaustion_instance5`, `Vec.z4_blocked5` | done |
| MC-T25 (totality; ill-sorted atoms false; Fix 46 `$i` on `Rel` is ⊥, `ARG_i` on an atom is ∅; `ser(Int)` ⊥; LET-CAT ⊥) | `Vec.eval_total5`, `Vec.atom_illsorted_false5`, `Vec.p9_checks5` | done |
| **Th-NV owner / up-to-veto variant** (C-4.13 `thnv_regFI_utv_ownerE`): if every script commit is by the template owner, σ₀ has no granted guard on any fresh head, so `thnv_core5` applies for every ν | `Utv.UInv`, `Utv.WInv`, `Utv.runScript5_uinv`, `ScriptByOwner5`, **`utv_sigma0_no_granted_guard5`**, **`thnv_utv_owner5`**, **`thnv_utv_owner5_L5E`** | done |
| **MC-T28(b) meta half is false on the C5 model**: from reachable `ρG`, two admissible choices `[9]`, `[10]` give `install [9]` ≠ `install [10]` | `Resp.install_label_choice_dep5` (commit bd9e855) | **superseded in phase 8**: held on the pre-repair model; removed after the repair of spec issue 31, replaced by `Resp.install_label_choice_indep5` |

### Phase 6 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **FS-0's allocator class on C-5's machine** (C-4.12 `AdmE`): meta choices pass `admissibleMP`, invocation choices never `inadmissible`; **non-empty** (`Alloc05`, any logic) | `Adm5`, `Alloc05`, `adm5_Alloc05`, `invoke_inadm5` | done |
| Inverse logic renamings (π, ρ with ρ∘π = π∘ρ = id on Idents, formulas, queries) and round trips; L₅/E₅ instance for any permutation | `LInv`, `LInv.st_rt`, `LInv.mopP_rt`, `LInv.code_rt`, `linvL5E`, `inj_of_linv5` | done |
| **Conjugate allocator** is a π-conjugate (`Conj5`) and **FS-0's class is closed under conjugation** (C-4.12 `conjA`, `admE_conj`) — removes phase 5's `hA'`/`hc` | `conjA5`, `LInv.conj5`, **`LInv.adm5_conj`** | done |
| **Th-G observer half over FS-0's class** (frozen run class), no allocator hypothesis | `thG_obsA5G`, `thG_obsA5`, **`thG_obsA5_L5E`** | done |
| Th-G observer half **over domains** (Δ6: A4 only on `arg ∈ Dom_q`; NO-2 closure for D1 domain guards) | `A4D_5`, `AccObsD5`, `thG_obsD5`, `domD1`, `domD1_closed`, **`thG_obsD5_L5E`** | done (atom spec arguments; spec issue 24) |
| **G1b clean form** (A1(iii) equivariance + `ObsResp`) (C-4.12 `thG_obs_cleanE`) | `ObsResp5`, `RenFam`, `A1e5`, `AccObsA5`, `thG_obs_cleanA5`, **`thG_obs_cleanA5_L5E`** | done |
| **Non-vacuity** (C-4.12 `thG_kv_nonvacuousE`): spec `S1`, template `K1` (script = one `REGISTER`, observer over the minted head); every hypothesis of `thG_obs_cleanA5_L5E` holds **for every allocator of `Adm5`**; concrete run `instantiate5 … Alloc05 = some ([[7]], σ1)` by `rfl`; π = (7 5000) moves σ1 (`decide`) | `accObsA5_K1`, `k1_mc_ok`, `a1_K1`, `a4_K1`, `kfix_K1`, `k1_run`, **`thG_nonvacuous5`** | done (observer half; `K1`'s α is read off its observer query, spec issue 26) |
| **FS-14 A0, A1 (i, iii, iv), A2, A3, A5, T1 on C-5's machine**; per-template body over a class; projection to the observer body | `TmplOp5`, `A0_5`, `A1_5`, `A2_5`, `A3_5`, `A5_5`, `T1_5`, `AccK5`, `AccK5.toObs` | definitions (T2, A1(ii) not modelled) |
| **Th-G operation half** (MC-T10b′(i), C-4.12 `thG_op_okEE`): realised `ok` outcomes, `s₂ ≡ π·s₁`, `r₂ ≡ π·r₁`, over FS-0's class, ν = strict | `Dec.runO_ren5`, `SEq.ren5`, `thG_op5`, **`thG_op5_L5E`** | done |
| **FS-8 bundled invariant on every reachable C-5 state**, every logic (Inv-META, ID, ENT, UNIQ, **CONSENT**, GPG; facts for TYPE) | `G.Good`, `G.good_genesis`, `G.step_good`, **`G.good_reachable`**, `good_reachable_L5E`; inversion `G.invoke_ok`, `G.metaCommit_ok`, `G.metaCommitP_ok` | done |
| Inv-META, Inv-ID, Inv-ENT, Inv-UNIQ, Inv-FRESH/NOABA/NORES, Inv-SEAL | `G.MetaInv_reachable`, `G.inv_id`, `G.inv_ent`, `G.inv_uniq`, `G.defined_of_present`, `G.inv_fresh_invoke`, `G.inv_fresh_meta`, `G.never_reminted`, `G.minted_once_invoke`, `G.minted_once_meta`, `G.no_resurrection`, `G.inv_seal` | done |
| Inv-TYPE | `G.QSound` (adapted to `Rel` arguments), `G.typed_reachable` | done **given `QSound L`**; `QSound (L5 H c)` open (spec issue 26) |
| **MC-T3** (Inv-FROZEN), corollary, MC-T8′(f) | **`G.inv_frozen`**, `G.frozen_steps`, **`G.frozen_writer_set_fixed`**, `G.frozen_noninterference`, `inv_frozen_L5E`, `frozen_writer_set_fixed_L5E` | done |
| **Inv-CONSENT** (MC-T8′(a)), no orphaned veto, MC-T7 on reachable states, removal | **`G.inv_consent`**, `inv_consent_L5E`, `G.no_orphaned_veto`, `G.sovereignty_reachable`, `G.removal_admitted`, `G.removal_by_grantor`, `G.no_store_wide_brick` | done |
| **MC-T8′(b), reachable form** (FS-4.4 locality of L₅/E₅ + Inv-CONSENT) | `local_L5E`, `G.foreign_verdict_dependence`, **`foreign_verdict_dependence_reach_L5E`** | done |
| **MC-T8′(g)(ii) exposure bound** (admitted invocations, every K) | `G.GK`, `G.memG`, `G.deltaG`, **`G.exposure_bound`**, **`exposure_bound_L5E`** | done (no concrete instance on L₅) |
| **MC-T8′(g)(iii) verdict capping** (`fuel_g + 1` classification), every state | `G.classify_capped_guard`, **`G.classify_capped`** | done |
| **Th-NV core** (MC-T11(ii), ν = strict; up-to-veto given X7 at σ₀), any logic and L₅/E₅ (C-4.12 `thnv_coreRL`) | `Traj5`, `traj5_kreach`, `thnv_alpha5`, `thnv_traj5`, `invoke_veto_ne5`, `NoGrantedGuard5`, `thnv_traj_exists5`, **`thnv_core5`**, **`thnv_core5_L5E`** | done (core); owner/up-to-veto variant and non-vacuity open |

### Phase 5 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **`LSet L`**: eval/cost depend only on the sets `S(r)`, `r ∈ refs(φ)`, and on `π̄` up to `PRelS id`; evalQ set-equal on set-equal structures. L₅/E₅ instance with **no hypothesis** | `LSet`, `lsetL5`, `lsetL5E` | done |
| **Invocation set-extensionality** (MC-T2b(b′)): set-equal `F`, `Alloc` ⇒ `ResEquiv5` results, every allocator choice; MC-T2b(c) | `LSet.invoke_setext`, `invoke_setext_L5E`, `LSet.same_state_same_result`, `same_state_same_result_L5E` | done |
| **FS-9.2 outcome dependence** (MC-T6′), any two states, (a)–(g) | `DepHyp05`, `DepHyp5`, `LSet.outcome_dependence0`, `LSet.outcome_dependence`, `outcome_dependence_L5E` | done |
| **FS-9.1 frame**, any two fact lists; every `E₅^u` | `LSet.frame`, `LSet.frame_progS`, `frame_L5E` | done |
| Inversion of an admitted invocation / meta-commit | `invoke_ok5`, `metaCommit_ok5`, `metaCommitP_ok5`, `applyOps_induct5` | done |
| Invocations change only user facts; meta-commits never change user facts | `invoke_nonuser5`, `meta_user5` | done |
| **FS-3 permanence** (`OP`, irrevocable `GRANT`), every step | `perm_op5`, `perm_grant_irrev5`, `steps_perm_op5`, `steps_perm_grant_irrev5` | done |
| **MC-T7 revocation**, every state | `sovereignty5` | done |
| **MC-T14′(b, c, d)** fuel respected / exhaustion / mint invariance | `fuel_respected5`, `fuel_respected_L5E`, `fuel_exhaustion5`, `fuel_exhaustion_L5E`, `fuel_mint_invariant_L5E` | done |
| MC-T8′(b), given Inv-CONSENT's conclusion | `foreign_verdict_dependence5`, `foreign_verdict_dependence_L5E` | done (state-local) |
| FS-14 bookkeeping: runs of `A` renamed are runs of a π-conjugate `A′` (commit, script, K-reach) | `LRen.runC5_conj`, `LRen.runScript5_conj`, `LRen.kreach5_conj` | done |
| **Th-G observer half** (MC-T10b raw form) over `AccObs5` (instantiation + A4), conjugate allocator in the class as hypothesis | `thG_obs5`, `thG_obs5_L5E` | done (conditional on `hA'`/`Conj5`) |

### Phase 4 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **Meta-commit equivariance** (any logic with `LRen` + `MetaOK`: renaming commutes with `refsQ`, arity, `outSorts`, `progOK`, `cvocab`, `stateC`): MO1–MO10 op by op, `metaCommit`, placeholder resolution, `metaCommitP` | `LRen.applyOp_ren`, `LRen.metaCommit_ren`, `LRen.resolveP_ren`, `LRen.metaCommitP_ren` | done |
| Steps and **reachability under renaming**: every injective π fixing `genesisIds` maps reachable states to reachable states (π need not be a permutation) | `LRen.step_ren`, `LRen.steps_ren`, `LRen.reachable_ren` | done |
| L₅/E₅ instance, **no hypothesis** (`metaOK_L5`, `metaOK_L5E`) | `metaCommitP_ren_L5E`, `steps_ren_L5E`, `reachable_ren_L5E` | done |
| **Mint renaming** (RC-10): if `zf′ = π ∘ zf` and π fixes `alloc`, live Idents and the literal Idents (incl. those in `Rel` args), then `invoke … zf′ = π·(invoke … zf)`; same for meta-commits with mint list `M.map π` | `LRen.mintRenaming`, `LRen.mintRenamingMeta`, `mintRenaming_L5E`, `mintRenamingMeta_L5E` | done |
| **E₅ antitone in `u`** for `1 ≤ u ≤ u′`; every row; `cost₅ = E₅^{64} ≤ E₅^u` for `1 ≤ u ≤ 64` | `costE5_anti`, `costU5_anti`, `costQU5_anti`, `cost5_le` | done |
| **Meta-commit conservativity** (NO-13 / M-4): for any `Emb L L′` with `Emb.MetaOK`, C-5's MO1–MO10, `metaCommitP`, steps and reachability on embedded states are C-4.12's; L0E instance with E₅, no hypothesis | `Emb.applyOp_up`, `Emb.metaCommitP_up`, `Emb.step_up_any`, `Emb.reachable_up`, `metaOK_L0E`, `metaCommitP_up_L0E5`, `reachable_up_L0E5` | done |

### Phase 3 (C-5.4)

| Claim | Lean name | Status |
|---|---|---|
| **NO-14 / M-1: the let-variable test of 𝓛0** (Δ9 "No rebinding of a let variable"): `y` not in an enclosing scope, not among its own `x̄`, and bound by no binder inside `φ`, `u`, `k`, `ψ`; part of `progOK` (sentences, scope `[]`) and `Query.progOK` (scope `x̄`) | `Formula.binders`, `Formula.letOK`, `Formula.progOK`, `Query.progOK` (Core); `letOK_dec` (a `Bool`, so decidable) | definitions (linear time not stated) |
| On a formula passing the test, **no binder rebinds a let variable in scope** (`noShadow`: at every quantifier, IFP/TC, aggregate and let binder, the bound variables avoid the let variables in scope — exactly the places where `setE`/`bindL` would shadow and where `costE5` applies `dropB`); `dropB` is then the identity | `letOK_noShadow`, `letOK_noShadow_nil`, `Formula.noShadow` (WF); `dropB_self` (Cost5Gen) | done |
| A well-formed query's let prefix: variables pairwise distinct and distinct from `x̄` | `letOK_prefix`, `query_prefix_distinct` | done |
| Concrete: `WF_Seq` and `qLog` pass; a quantifier rebinding `y` inside `ψ`, and a prefix variable equal to an output variable, are rejected; the run's install (`run_commitB`) passes the new `codeOK` | `wfSeq_letOK`, `qLog_letOK`, `rebind_rejected`, `prefix_clash_rejected`, `Run.run_commitB` | done (concrete) |
| **E₅ renaming invariance, set form** (D′ ~ π·D, S′(π·r) =_set π·S(r), ρ′ =_set π·ρ, `PRelS`): the new term rows, row (A1) with let-bound variables, LET-Σ, LET-CAT with Fix 55's charge (which reads `P_a` only through its size and key cells) | `tcost5_rel`, `atomCost5_rel`, `catPa_perm`, `catCharge_perm`, `costE5_rel`, `costU5_rel`, `costQU5_rel`, `costU5_generic`, `costQU5_generic`, `cost5_generic` | done |
| **E₅ locality and set-extensionality** (𝓛6, 𝓛6′ cost halves) | `costU5_congr`, `costQU5_congr`, `cost_setext5`, `cost_locality5`, `costQ_locality5` | done |
| **Step-by-step `invoke` equivariance (exact)**, for any logic with an `LRen` (renamings of formulas/queries commuting with eval, cost, evalQ, refs, idents), every injective π fixing `Gen`, atom and `Rel` arguments, allocator choices with `zf′(π·e) = π(zf e)` on mint requests: `invoke L (π·σ) p (π o) (π·args) (π·w) zf′ = π·invoke L σ p o args w zf` | `LRen.invoke_ren` (steps 1–10: `wellShaped_ren`, `tooBig_ren`, `allA_ren`, `firstFail_ren`, `Tof_ren`, `Zof_ren`, `admissible_ren`, `FpOf_ren`, `HOf_ren`, `IOf_ren`, `BOf_ren`, `VOf_ren`, `outsOf_ren`, `core9_ren`) | done |
| An invocation step `σ → σ′` gives an invocation step `π·σ → π·σ′` (π need not be onto: `zf′ := π ∘ zf ∘ π⁻¹` with a left inverse) | `LRen.stepInv_ren` | done |
| L₅ instance: `renL5` (any `H`, any renaming-invariant cost), `renL5E` (`cost₅ = E₅^{64}`, **no hypothesis**); headline instances | `renL5`, `renL5E`, `invoke_ren_L5E`, `stepInv_ren_L5E`; syntax: `Formula.ren_inj5`, `Query.ren_inj5`, `Formula.idents_ren5`, `Query.idents_ren5` | done |

### Phases 1 and 2

| Claim | Lean name | Status |
|---|---|---|
| Fix 61 order on Bool/Int/Str/Prin is a total order | `leVal_refl`, `leVal_total`, `leVal_antisymm`, `ltVal_trans`, `leVal_trans` | done |
| New ops ⊥ on Ident/Prin; invariant under every renaming; `=` reads Ident equality only | `build_bot_of_identPrin`, `ops_ren_invariant`, `mulV_ren`, `catV_ren`, `serV_ren`, `hashV_ren`, `eqV_ren_iff` | done |
| Conservativity: an L0E formula/query, embedded in L₅, evaluates as in L0E (args all atoms), every `H` | `eval_up`, `evalQ_up`, `eval_up_L0E`, `evalQ_up_L0E`, `eval_atomArgs`, `evalQ_atomArgs` | done (evaluation level; invoke-level conservativity open) |
| M-in injective per argument type (Fix 48) | `inC_inj`, `inArgs_inj`, `seqRel_inj`, `mapRel_inj` | done |
| Honest `in(a)` passes FS-7 step 2 | `inC_matches` | done |
| Concrete run: install template with `Seq(Str)` arg and `++`, invoke, observe | `run_commitA`, `run_commitB`, `run_invoke`, `run_observe`, `run_reachable` | done (stand-in `H`, zero cost) |
| **RC-4 core / spec issue 4: CAT reads its pairs as a set.** Two lists of generated (key, piece) pairs with the same members (any order, any multiplicity) give the same CAT value, `⊥` included; LET-CAT depends only on the set of candidate bindings; LET-Σ only on the candidate list up to permutation | `catAgg_setEq`, `catAgg_perm`, `catOf_setEq`, `sumOf_perm`; order lemmas `sortByKey_sorted`, `sortByKey_perm`, `eq_of_perm_sorted`, `key_tri_of_ok` | done |
| Fix 61's `<_val` equals FS-1.3's `<` on keys that pass Fix 52 (both `Int` or both `Str`), so reading CAT's key order as either gives the same CAT | `ltVal_eq_ltV_key` | done |
| The two strictness clauses are **necessary**: without "keys of one sort" or "distinct pairs, distinct keys", insertion sort gives different strings on the two enumerations of one two-element set; with them both instances are `⊥` | `mixed_sorts_order_dependent`, `equal_keys_order_dependent`, `strict_instances_bot` | done (concrete) |
| **Set-form genericity** (the C-4.12 form of MC-T10a′): `D′` any permutation of π·`D`, `S′(π·r)` set-equal to π·`S(r)`, `Rel` arguments, witnesses, minted triples as sets (`PRelS`); every `H` | `evalD_rel`, `letEnv_rel`, `dom_relS`, `eval_generic_set`, `evalQ_generic_set` | done |
| 𝓛6/𝓛6′ evaluation halves: locality, set-extensionality (relations and `Rel` arguments as sets) | `eval_congr5`, `evalQ_congr5`, `set_extensionality5`, `set_extensionalityQ5`, `locality5`, `query_locality5` | done (cost halves open) |
| G1b observer half **at the observer level**: on states whose user rows are related by π as sets (`RowsRel`), observer answers are equivariant; with M-in arguments (NO-1) and a D1 domain (NO-2), `arg ∈ Dom ⇒ π·arg ∈ Dom` and the answer on `π·arg` is π·(answer) | `progS_rel`, `observe_generic`, `observe_generic_in`, `g1b_observer`, `observe_setext` | done; reachability under renaming (RC-11) and the accommodation bookkeeping not ported |
| **Invoke-level conservativity.** For any embedding `Emb L L′` (injective on formulas/queries, preserving `eval`, `cost`, `evalQ`, `refs`, `idents` on atom-only parameters), C-5's `invoke` on the embedded state with atom arguments is the embedding of C-4.12's `invoke`: same label, post-state, `Z`, outputs, every allocator choice; an invocation step embeds | `Emb.invoke_up`, `Emb.step_up`; L0E instance `embL0E`, `invoke_up_L0E` (with `hcost`), `invoke_up_L0E5` (`cost₅ := E₅`, **no hypothesis**) | done (invocations; meta-commits not covered) |
| FS-7 step 3 left-hand side unchanged on atom arguments (§3.1(d) "steps 2–4 already charged `‖args‖`") | `argCells_up`, `Emb.tooBig_up`, `Emb.wellShaped_up` | done |
| **E₅ ported** (Δ10): new term costs (Fix 53, per-block `hc_u` Fix 54), `ARG_i` row (A1), LET-Σ, LET-CAT with Fix 55's per-key-cell sort charge; let variables in a separate bound set (Fix 56) | `Cost5.costE5`, `costU5`, `cost5`, `costQU5`, `tcost5`, `hcU`, `catCharge` | definitions |
| **E₅ conservative over E₀** (L0E's corrected `costEC`) on every C-4.12 formula, every `u`, `H` | `costE5_up`, `costU5_up`, `cost5_up`, `costQU5_up` | done |
| `hc_u` non-increasing in `u` | `hc_antitone`, `ceilDiv_anti` | done |
| Domain guard separate (E-7): malformed / gapped `Rel` pass step 2 and fail the shape guard; conjoining a domain sentence changes its meaning | `run_dup_shape`, `run_gap_shape`, `run_sort_malformed`, `e7_alone`, `e7_conj` | done (concrete) |

## RC table

| RC | Item | Status | Lean names / note |
|---|---|---|---|
| RC-1 | 𝓛0 well-formedness decidable, linear | partial | **Phase 10** (AllocWF5): the argument-context test stated — `sigOK_iff` (`$i` at an atom sort of `Asig`, `ARG_i(t̄)` at `Rel(s̄)` with `|s̄| = |t̄|`), `argctx_prog5`, `argctx_query5` (program sentences and queries), `argctx_constraint5` (constraints: no `$i`, `ARG_i`, mints, witnesses; Δ2). Phase 3: the let test `Formula.letOK` (NO-14) in both `progOK`s. Decidability is by definition (`Bool` checks). **Missing:** the linear-time bound for `progOK`/`sigOK`/`letOK` (needs a cost model of the checker — a step-counting evaluator of the `Bool` checks over the formula tree, with a lemma that each node is visited O(1) times; [IA] otherwise; phases 11–12: not attempted) |
| RC-2 | 𝓛1 genericity of `eval`, `evalQ`, E₀ | **done** | Evaluation half in the C-4.12 (set) form: `eval_generic_set`, `evalQ_generic_set` (GenericSet). **Cost half (phase 3)**: `costU5_rel`, `costQU5_rel` (E₅, every `u`, `H`, set form), `costU5_generic`, `costQU5_generic`, `cost5_generic` (Cost5Gen) |
| RC-3 | 𝓛6 locality | **done** | Evaluation half: `locality5`, `query_locality5`, `eval_congr5`. **Cost half (phase 3)**: `cost_locality5`, `costQ_locality5`, `costU5_congr`, `costQU5_congr` |
| RC-4 | 𝓛6′ set-extensionality (CAT over a set) | **done** | CAT part: `catAgg_setEq` (CatOrder), `set_extensionality5`, `set_extensionalityQ5`. **Cost half (phase 3)**: `cost_setext5`, `costU5_congr`, `costQU5_congr` (relations, `Rel` arguments, witnesses, minted triples as sets; Fix 55's charge via `catCharge_perm`) |
| RC-5 | 𝓛2 polynomial data complexity | paper-only by spec | C-5.4 §3.3 note "RC-5 and RC-9 stay [IA]"; §3.6 RC-5 "[IA] only, by design". Not a Lean target |
| RC-6 | E₀ properties | **done** | E₅ defined (`Cost5.costE5`), conservative over E₀ (`costE5_up`); `hc_u` antitone (`hc_antitone`). **Phase 3: locality, set-extensionality and renaming invariance of E₅** (`costE5_rel`, `costU5_rel`, `costQU5_rel`, `costU5_congr`, `costQU5_congr`). **Phase 4: antitone in `u`** (`costE5_anti`, `costU5_anti`, `costQU5_anti`, `cost5_le`; needs `u ≥ 1`, spec issue 16). Determinism/computability are by definition (total functions) |
| RC-7 | FS-12.7 row lemmas | **done** | **Phase 10** (Cost5Rows): new rows `tcost5_mul` (`·`), `tcost5_cat` (`++`), `tcost5_ser`, `tcost5_hash`/`tcost5_hash_str` (`H`, Fix 54 `hc_u`), `costE5_argRel` (`ARG_i`), `costE5_letSum` (LET-Σ), `costE5_letCat` (LET-CAT, Fix 55 `catCharge`), `hcU_pos`, `catCharge_ge_out`. Old rows: `costE5_up` (E₅ = C-4.12's `costEC` on C-4.12 formulas), so `C412.costEC_*` transfer |
| RC-8 | Evaluator totality / termination; `decide` on concrete runs | done | `evalT`, `evalD`, `eval`, `evalQ` (L5) are total structural definitions with `H` a parameter; let bound to ⊥ by `setE`; concrete runs by `rfl` in `Run.lean` (kernel, ~4 s) |
| RC-9 | Hyp-E | paper-only by spec | C-5.4 §3.3: "[IA] only"; note "RC-5 and RC-9 stay [IA]". Not a Lean target |
| RC-10 | Determinism / mint renaming | **done** | **Phase 4.** Determinism: `invoke`, `metaCommitP`, `step` are functions (by definition). Mint renaming: `LRen.mintRenaming`, `LRen.mintRenamingMeta`, `mintRenaming_L5E`, `mintRenamingMeta_L5E` (Mint) |
| RC-11 | Invocation set-ext. and equivariance; reachability under renaming | **done** | Phase 3: `LRen.invoke_ren`, `invoke_ren_L5E`, `LRen.stepInv_ren`, `stepInv_ren_L5E`. Phase 4: `LRen.metaCommitP_ren`, `LRen.reachable_ren`, `metaCommitP_ren_L5E`, `reachable_ren_L5E` (Reach). **Phase 5: invocation set-extensionality** (C-4.12 `Dependence.invoke_setext` / C-4.13 `DepE` form, `ResEquiv`): `LSet.invoke_setext` (any logic with `LSet`), `invoke_setext_L5E` (L₅/E₅, every `H`, no hypothesis), MC-T2b(c) `same_state_same_result_L5E` (SetExt) |
| RC-12 | Response guarantees MC-T28 | **done** | **Phase 9** (RespI5): invocation half — (a) **`Resp.resp_idents_alloc_inv5`** (any logic with `HasRen`, reachable σ), **`Resp.resp_idents_alloc_inv_L5E`**; (b) `Resp.relabel5`, **`Resp.fail_label_choice_indep_inv5`** (conclusion: equal results), **`Resp.fail_label_choice_indep_inv_L5E`**; `Resp.invoke_label_generic5`, `Resp.invoke_fail_label_bound5`, `respOfI5`, `core9_*5`; non-vacuity `Resp.fail_inv_instance5`. **Phase 8** (Core repair of spec issue 31, Resp5): (a) meta `Resp.resp_idents_alloc_meta5`; (a) observer clause (repaired) `Resp.obs_idents_alloc5`; (b) meta half `Resp.fail_label_choice_indep_meta5`, `Resp.fail_label_choice_indep_meta_L5E`. Phase 7's counterexample `install_label_choice_dep5` is superseded |
| RC-13 | FS-8 invariants | **done** | **Phase 7** (InvType, Vec5): `qsound_L5` so Inv-TYPE is unconditional on L₅ (`typed_reachable_L5E`); Inv-STATE `G.inv_state`, `inv_state_L5E`; B-T2-chk `Vec.inv_id_attack_blocked5`, `Vec.nores_attack_blocked5`, `Vec.nores_code_constant_blocked5`. **Phase 6** (Good, Frozen; port of C-4.12 `Inversion`/`Invariants`/`Preservation`/`Identity`/`Sealing`/`Sovereignty`, every logic): `G.good_reachable` (Inv-META, ID, ENT, UNIQ, CONSENT, GPG bundled), `G.MetaInv_reachable`, `G.inv_id`, `G.inv_ent`, `G.inv_uniq`, `G.inv_fresh_invoke`, `G.inv_fresh_meta`, `G.never_reminted`, `G.no_resurrection`, `G.inv_seal`, `G.inv_frozen`, `G.inv_consent`; L₅/E₅: `good_reachable_L5E`, `inv_consent_L5E`. Phase 5: `invoke_nonuser5`, `meta_user5` |
| RC-14 | FS-9.1 frame | **done** | **Phase 5** (SetExt): `LSet.frame`, `LSet.frame_progS` (any logic with `LSet`, any two fact lists agreeing on the user facts of `scope(φ)`), `frame_L5E` (`eval` and every `E₅^u`) |
| RC-15 | FS-9.2 outcome dependence | **done** | **Phase 5** (SetExt): hypotheses (a)–(g) `DepHyp5` ((f) over every Ident in `Rel` argument tuples and witnesses, `argIdents`); `LSet.outcome_dependence` (generic: `LabelEquiv5`, `Δ⁻`, `Δ⁺`, step-9 cost/verdict/fuel of every guard of `𝒢_W`, step-5 guard costs); `outcome_dependence_L5E` adds every `E₅^u` charge of each step-5 guard and each query of `N`, `Dl`, `In`, `Out`. Step lemmas `DepHyp05.*` (`tb`, `ff`, `Tset`, `P12`, `del`, `ins`, `dm`, `dp`, `Hset`, `I`, `trigS`, `guard`, `hits`, `BV`, `outs`) |
| RC-16 | Foreign verdict dependence, exposure bound, `fuel_g + 1` classification | **done** | **Phase 6** (Frozen, Exposure): MC-T8′(b) reachable form `G.foreign_verdict_dependence` (any `Local` logic), `local_L5E`, `foreign_verdict_dependence_reach_L5E`; MC-T8′(g)(ii) `G.exposure_bound`, `exposure_bound_L5E`; MC-T8′(g)(iii) `G.classify_capped_guard`, `G.classify_capped` (C-4.12 `C44.classify_capped`). Phase 5: state-local `foreign_verdict_dependence5`, `foreign_verdict_dependence_L5E`. No concrete L₅ instance of the exposure bound (C-4.12's `exposure_bound_instance` is on L0) |
| RC-17 | Permanence, revocation | **done** | **Phase 6** (Frozen): MC-T3 `G.inv_frozen`, `G.frozen_steps`, `G.frozen_writer_set_fixed`, MC-T8′(f) `G.frozen_noninterference`; L₅/E₅ `inv_frozen_L5E`, `frozen_writer_set_fixed_L5E`; MC-T7 on reachable states `G.sovereignty_reachable`. Phase 5 (Perm): `perm_op5`, `perm_grant_irrev5`, `steps_perm_op5`, `steps_perm_grant_irrev5`, `sovereignty5` |
| RC-18 | Fuel | **done** | **Phase 5** (Fuel): Inv-CON / MC-T14′(b) `fuel_respected5`, `fuel_respected_L5E`; MC-T14′(d) fuel invariance under minting `fuel_mint_invariant_L5E` (via `mintRenaming_L5E`; `vetoB_live5`, `invoke_veto_live5`); also MC-T14′(c) `fuel_exhaustion5`, `fuel_exhaustion_L5E` |
| RC-19 | Th-NV | **done** | **Phase 13** (Reg5, partial towards a non-degenerate witness): the operational core of `RegF (· + 1)` on L₅/E₅ — head `Reg : [Int]`, `codeStepR5` (Dl `{x : Reg(x)}`, In `{x + 1 : Reg(x)} ∪ {1 : ¬∃x Reg(x)}`), invariant `KR5`, **`invoke_step5`** (every `KR5` state, principal, allocator choice, `H`), **`rows_step5`**, **`regVal_step5`** (stored value `z ↦ z + 1`, still one row), `getR5` (`get()` = `qGetR5` reads it; empty head = `init`). **Missing:** the template and its batch run for every `Adm5` allocator (no C-4.12 counterpart to embed, unlike `K_map`), `KR5` over `Steps`, α, A2–A5, T1/T2, `AccKFull5` and the non-degenerate Th-NV instance. **Phase 10** (ThGW5): non-vacuity — `Kid` (`RegF id`) satisfies `AccKFull5`/`AccK5` for **every** `Adm5` allocator on L₅/E₅ (`accKFull5_Kid`), so `thnv_core5_L5E`'s hypothesis is discharged (`thnv_nonvacuous5`). **Note:** the witness is degenerate (`f = id`, α constant, κ = opaque); C-4.12 itself has no `RegF` accommodation witness (its Th-NV non-vacuity is the σ₀ premise via `K_map`, `C413.ThNVE.kmapE_noGrantedGuard`). **Phase 12:** a non-degenerate accommodation witness now exists on L₅/E₅, `accKFull5_KMap` (`K_map`, κ = strict, α reads a frozen head), and `thG_op_nonvacuous_KMap` (KMapNV5) discharges the Th-G operation half with it; but `K_map` is not a `RegF f` accommodation, so a stateful **register** witness remains undone (**Missing:** an accommodation of `RegF f` with a stored value, i.e. symbolic `invoke` of a one-row update program on L₅/E₅ plus the frozen-writer argument for A2/A5). **Phase 7** (Utv5): `thnv_utv_owner5`, `thnv_utv_owner5_L5E`. **Phase 6** (ThNV): `thnv_core5`, `thnv_core5_L5E`, `thnv_traj_exists5`, `thnv_traj5`, `thnv_alpha5` |
| RC-20 | Th-G over domains; NO-1; NO-2; non-vacuity | **done** | **Phase 12** (KMapNV5): operation-half non-vacuity with a **state-carrying** witness, `thG_op_nonvacuous_KMap` (`K_map`'s `put(k, v)`, `accKFull5_KMap`, `Alloc05`, π = (7 5000); the invocation writes the row). **Phase 11** (Slot5): the `KFix5` hypothesis of every Th-G theorem is now **proved** for syntactic templates (`STmpl5.kfix`, `STmpl5.uniform_L5E`; issue 35). **Phase 10** (ThGW5): T2 and A1(ii) modelled (`TmplOp5.T2_5`, `TmplOp5.A1ii_5`, complete body `AccKFull5`, `thG_op5_full`); **operation-half non-vacuity** `thG_op_nonvacuous5` (template `Kid` with operation `step`, `accKFull5_Kid` for every `Adm5` allocator; every hypothesis of `thG_op5_L5E` discharged at `Alloc05`, π = (7 5000)). Spec issue 24 (FS-13 collection-sort spec arguments) remains a spec-side question, not a Lean obligation of this row. **Phase 6** (ThGA, ThGOp): FS-0's class `Adm5` (non-empty: `adm5_Alloc05`) **closed under conjugation** `LInv.adm5_conj` (`conjA5`, `LInv.conj5`), so `hA'`/`Conj5` are gone: `thG_obsA5`, `thG_obsA5_L5E`; **over D1 domains** `thG_obsD5`, `thG_obsD5_L5E` (`domD1_closed`); **clean G1b form** `thG_obs_cleanA5`, `thG_obs_cleanA5_L5E`; **operation half** `thG_op5`, `thG_op5_L5E`; FS-14 A0–A3, A5, T1 (`A0_5` … `T1_5`, `AccK5`); **non-vacuity** `thG_nonvacuous5` (`accObsA5_K1`, `k1_run`). Still open: T2 and A1(ii) not modelled; spec arguments of collection sort (FS-13 side, spec issue 24); non-vacuity of the operation half (`S1` has no operations). Earlier phases: NO-1: `inC_ren`, `inArgs_ren`. NO-2 (domain closure): `d1_equivariant`. **G1b observer half at the observer level**: `g1b_observer` (ObsGen), for any two states with `RowsRel π`, with set-form arguments (`observe_generic`). Phase 3: invocation steps commute with π (`stepInv_ren_L5E`). **Phase 4: reachability of π·σ** (`reachable_ren_L5E`). **Phase 5** (ThG): FS-14 bookkeeping on C-5's machine, generic over `LRen` + `MetaOK`: `Commit5`, `Alloc5`, `runC5`, `runScript5`, `instantiate5`, `KReach5`, `Conj5`, `Tmpl5`, `KFix5`, `A4_5`, `AccObs5`; closure lemmas `LRen.runC5_conj`, `LRen.runScript5_conj`, `LRen.kreach5_conj`; **Th-G observer half (MC-T10b raw form)** `thG_obs5`, `thG_obs5_L5E`. (phase-5 open items now closed as above) (phase-7 Missing items closed in phase 10) |
| RC-21 | G1b′ | **done** | **Phase 11** (Slot5, ThGCl5): port of `C44.ThG.not_acc_cl` on L₅/E₅, every `H`, `SCl srt` with `ListFn srt`, ν = up-to-veto, τ = frozen, κ = strict, Γ = genesis: **`not_acc_cl5`** (every template whose script is equivariant, `Uniform5`), **`not_acc_cl_syn5`** (no syntactic template `IsSyn5` with the complete body `AccKFull5`), `not_acc_cl_synK5` (`AccK5`), `not_acc_cl_lt5`; allocator `AllocB5` (`adm5_AllocB5`), invariant `AInv5`, `allocB5_step`, `runScript5_pres`, `kreach5_pres`, `add_step5`. Equivariance comes from `STmpl5.kfix` (issue 35 repaired). Scope: the quantifier is over syntactic templates (`STmpl5`), C-4.12's FS-11.1 class; spec issue 36 records the one semantic deviation (unresolved slots) |
| RC-22 | Cost teeth | **done** | **Phase 13** (Coop5, Coop5KMap): FS-12.6/FS-12.9 modelled on C-5's machine (`workH5`, `wbitsH5`, `spaceH5`, `obsH`; `gradeCoop5` with Δ7's additive allowance on `work_H` and `obs_H`, A6-w, M8-4). **(a-coop):** **`kmap_grade_coop5`** — every `Adm5` allocator, `K_map` instantiated on `L5 H E₅` (`instantiate_KMap5`), every `c_w ≥ 1`, every S-run of `S_KV`, `c = 32`; non-vacuity `kmap_coop5_nonvacuous`; via `gradeCoop5_of_SE` (left-hand sides equal: `workH5_up`, `wbitsH5_up`, `spaceH5_up`; `obs_H` + `‖ā‖`; right-hand sides + `c·‖ā‖`). **(c):** `K_slowfail` on C-5 (`KSFT5`, `scriptSF_run5`); **`slowfail_work_violation5`**, **`slowfail_grade_false5`**, `slowfail_large_N5` (`N ≥ c·(3 + 2·cells₁(k*))`), `slowfail_instance5`: the violation survives the allowance, with the hypothesis `c·(3 + 2·cells₁(k*)) < (N+1)⁶` (spec issue 38). **Limits:** the S-run type is C-4.5's (`SArg`: values and entity references), so collection arguments in S-runs are not modelled; the C-5 grade is checked against C-4.12's annotated reference `RHash7` (atom-only runs, one presentation; W-4's `max_P` is `WRho5`'s, not composed here); `upK` needs `W_K` state-independent (true of `K_map`, `K_slowfail`). Earlier text: **Phase 12:** unblocked for (a-coop) — `K_map` is now on C-5 (`accKFull5_KMap`, invocation lemmas in `KMap5`). Not attempted. **Missing:** a C-5 coop grade (`CoopT`/`coopStepE`/`workHE`/`wbitsHE`/`gradeCoopSE` of `C412/CoopE.lean` re-stated over `invoke (LK H)` with `inAllow`, `obsH`) and the transfer of `kmap_grade_coop_allE`, `slowfail_grade_falseE` through `invoke_up_L0E5`; (c) also needs `K_slowfail` on C-5. Earlier text: MC-T22(a-coop) and (c) need `K_map` on C-5 (RC-23): `C412.CostE.kmap_grade_coop_allE`, `slowfail_grade_falseE` re-shown with FS-12.9's additive allowance (`Cost5.inAllow`) and `obs_H` (`Cost5.obsH`). New-row charges needed for it are in `Cost5Rows`. Phase 11: not attempted (blocked on RC-23) |
| RC-23 | Four visible accommodations | partial | **Phase 12** (KMap5, KMapAcc5): **`K_map` done** — `accKFull5_KMap` (complete FS-14 body on L₅/E₅, every `H`, every `Adm5` allocator, τ = frozen, κ = ν = strict; port of `C412.E.Acc.acc_kv_kmapEE`), `accK5_KMap`, `instantiate_KMap5`, `kinv5`, invocation lemmas `invoke_put5`, `invoke_remove_present5`, `invoke_remove_absent5`, `invoke_malformed5`. The "mech." estimate held for `K_map` (atoms only; A2 via `frozen_noninterference` over all C-5 commits incl. `Rel` arguments and placeholder batches). **Missing:** `K_TB`, `K_GR`, `K_TR` (`acc_tbEE`, `acc_grEE`, `acc_trEE`; C-4.4 sources ~3.0k, ~2.5k, ~6k lines) and all four history forms (`C413.HistE.acc_*_histE`, needs RC-36's history allocators). Earlier text: port of `K_map`, `K_TB`, `K_GR`, `K_TR` accommodations (`C412.E.Acc.acc_kv_kmapEE`, `acc_tbEE`, `acc_grEE`, `acc_trEE`, their history forms) to C-5's `AccKFull5` on L₅/E₅ (thousands of lines in C-4.12). Prerequisites now present: `AccKFull5`, slots in codes (issue 32), `Lemmas5`, `findOp_Kid`-style persistence argument, and (phase 11) syntactic templates `STmpl5`. Phase 11: not attempted; the size estimate stands (C-4.12's A2 argument for `K_map` ranges over every commit of the machine and must be redone for C-5's `Rel` arguments and placeholder batches) |
| RC-24 | Persistence | **done** | **Phase 11** (Persist5, MetaSetext5): `tsys5 L` (every logic; `Valid := Reachable L`, `committed_iff_reachable5`). (a) `persist_safe5`; (b) `persist_ack_durable5`; (c) `persist_no_reABA5`, `persist_minted_fresh5`, `persist_no_resurrection5`; (d) `persist_reachable_iff5`, `persist_backend_independent5`; (e) `persist_cow_instance5`, `persist_redo_instance5` (block encoding `enc5`/`dec5`, `dec5_enc5`); (f) `persist_crash_event5`; (g) `persist_safe_eq5`, `persist_no_reABA_eq5`, `persist_crash_event_eq5`; (h) `serial_D25`; (h′) `serial_D2_eq5`; projection `trace_sysReach5`; FA-7 / FS-16.4 fifth bullet `rollback_loses_ack5`, `background_loses_ack5`, instance `rollback_loses_ack5_instance` (copy-on-write under FM-R, transaction `tKid`). (g)/(h′) take `Setext5 L`, discharged on L₅/E₅ by **`setext5_L5E`** (invocation half `invoke_setext_L5E`; meta half **`meta_setext5`**), giving `persist_safe_eq5_L5E`, `serial_D2_eq5_L5E`. See spec issue 37 |
| RC-25 | Syntactic predicates through lets; M10-3 `safe` for `δ_o` | **done** | **Phase 9** (Safe5): transfer through lets **`let_transfer5`**, **`letCat_transfer5`** (`refs`, `consts`, `args`, `argRels`, `mints`, `wits`, `usesPrin`, `usesInvk`, `stateC`, `idents`, `tcFree5`, `safe5` of a let are computed from `u`, `k`, `φ`, `ψ`), `stateC_letSum5`; `Formula.tcFree5`, `Formula.safe5` (C48's `tcFree`/`safe` through lets; a let variable is not a safe TC start, spec issue 34); M10-3 bridge: `evalDU5`/`evalU5` (L₅ with the uncorrected TC), **`evalD_eq_of_safe5`**, **`eval_eq_of_safe5`**, `eval_eq_of_tcFree5`, `safe_of_tcFree5`; the model's domain sentences `WF_Seq`, `δ7` are safe and agree (`wfSeq_safe5`); non-vacuity `safe5_let_start`. L₅'s own `eval` uses the corrected TC (`tcReachC`), so A2–A4's `δ_o` are read under M10-3's reading by definition. Phase 7: `eval_prin5` |
| RC-26 | `w_ρ` existence | **done** | **Phase 11** (WRho5), following M-7: S-runs with `CVal` arguments (`SRun5`; `|ρ|_bits` via `cellsA 64 (inC v)`, so collections count their tuples: `bitsRun5`); references indexed by word size and presentation (`PRefModel`, non-empty `pres`); **W-4's single total** `TR5 R ρ w = max_P TRP R ρ P w`; `wRep5` (least `w ≥ 1` with `2 + |ρ|_bits + T_R^{(w)} ≤ 2^w`). **`TR5_antitone`** (NO-8: max of antitone totals, Fix 60), **`wRep5_spec`** (existence and leastness for annotated references, C-4.12 `wRep_spec`), **`wRep5_spec_fix39`** (any member meeting Fix 39 read with `max_P`, no antitonicity), `wRep5_unique`, `TR5_single` (one presentation: C-4.12's total), `TRP_le_TR5`; **`x4_narrowing`** (R15 X-4 machine-checked: a non-antitone reference with two presentations each fitting at some `w`, whose maximum fits at none). Not modelled: what a RAM program is (𝓡(S) itself, FS-12.1), so U-10's grade-claim question is untouched |
| RC-27 | MC-T21 | **done** | **Phase 7**: (a) `G.state_grant_requires_stateC` (Frozen); (b) R3 Z4 `Vec.z4_blocked5`; (c) `inv_state_L5E` (InvType). `Formula.stateC` recurses through lets (definition) |
| RC-28 | MC-T25 sanity | **done** | **Phase 7** (Vec5): `Vec.eval_total5`, `Vec.atom_illsorted_false5`, `Vec.p9_checks5` (incl. Fix 46 `$i` on `Rel` = ⊥, `ARG_i` on an atom = ∅, `ser(Int)` = ⊥, LET-CAT ⊥) |
| RC-29 | MC-T8′(f), (g)(i) | **done** | **Phase 9** (FrozenCor5): B-T8f-cor **`G.frozen_guards_constant5`** (state form), **`frozen_guards_constant_acc5`**, `frozen_guards_constant_acc5₂` (A0 frozen/strict, every allocator, every K-reachable state; via `runScript5_steps`, `kreach5_steps`), non-vacuity on L₅/E₅ **`Vec.frozen_guards_constant_nonvacuous5`** (needs a slot in the constraint; literal forms refused, `Vec.frozen_self_guard_literal5`). **Phase 7**: B-T8g-i `Vec.p11_second_guard5`; (f) `G.frozen_noninterference` (phase 6); one guard per grant on reachable states is Inv-GPG (`G.good_reachable`) |
| RC-30 | MC-T28(c) | **done** | **Phase 8** (Resp5): B-T28c `Resp.install_label_indices5` (two-op batch from reachable `ρG` fails with `install [1]`, response Idents `[]`), `Resp.s1_no_remint5` (the rolled-back Ident 10 is minted by the next commit), non-vacuity `Resp.fail_meta_instance5`, `Resp.install_label_choice_indep5`. Audit `resp-no-alloc`: by inspection, neither `MRes` (Core) nor `MResp` (C45, used by `respOf5`) has a field of type `State` or an `alloc` list. (`observer_repaired_instance` not ported: the observer clause itself is `obs_idents_alloc5`) |
| RC-31 | MC-T9′ | **done** | **Phase 10** (Vec9): checked that `G.removal_admitted`, `G.removal_by_grantor`, `G.no_store_wide_brick` have the hypotheses and conclusions of C-4.12's `C44.removal_admitted`, `removal_by_grantor`, `no_store_wide_brick` (with C-5's `metaCommitP` for the repaired `metaCommitR`); vectors on L₅/E₅ from reachable `ρG1`: **`Vec.t9_vectors5`** (B-T9a installer removes, B-T9b grantor-owner removes, a stranger is refused, revoke removes grant and guard, B-T9c), `Vec.t9a_generic5`, `Vec.t9b_generic5` (through the generic theorems) |
| RC-32 | MC-T14′(c) | **done** | Generic `fuel_exhaustion5`, `fuel_exhaustion_L5E` (Fuel, phase 5); **phase 7** concrete B-T14c `Vec.fuel_exhaustion_instance5` (granted guard with fuel 0 vetoes under E₅) |
| RC-33 | Template / run-class lemmas | **done** | **Phase 10** (Lemmas5), every logic: C-14-KR `KReach5_spec`; C-14-RUNS `runs_frozen5`, `runC5_spec`, `Runs_owner` `allowedR5`/`opExcl5` (C-4.12 `C45.allowedCR`), `allowedR5_frozen`, `allowedR5_owner`; C-11.1-INST `instantiate5_spec`, `instantiate5_reachable`, `kreach5_reachable`; C-14-A2..A5 `A2_5_def`, `A3_5_def`, `A4_5_def`, `A4D_5_def` (Δ13 domains), `A5_5_def`; `utv_sigma0_no_granted_guard5` (phase 7). Note: the phase-6 theorems are stated over a generic `allowed` and `frozen5`; none is yet instantiated at `allowedR5 .owner` |
| RC-34 | Invocation lemmas incl. C-4.1-CTX-O | **done** | **Phase 10** (Lemmas5), every logic, `Rel` arguments: C-0-ADM-INV `invoke_inadmissible_iff5`; **C-4.1-CTX-O / C-7-10 `invoke_outs5`** (outputs = `code.Out` on `progS F′ Rd` under `P1 = (args, w, Z, p, ⊥)`), other contexts `invoke_ctx5` (guards/mint requests `P0`, deltas `P1`, constraints `conParams p o`); C-7-7S `invoke_sealed_spec5`; C-7-8 `invoke_dead_spec5`; C-6-IC `installFails_spec5`; C-6-MO5 `guardAuth_iff5`; concrete `ctx_o_instance5` |
| RC-35 | Invocation vectors on the new `invoke` | **done** | **Phase 9**: B-T8e check (4) **`Vec.q1_frozen_sealed5`** (after the issue-32 repair; `q1_frozen_seal_blocked5` held at ccc3b22 and is replaced). **Phase 8** (Vec5): B-T8e checks (1)–(3) `Vec.q1_checks5`; `Rel`-argument run under E₅ `Vec.rel_arg_run5`. **Phase 7**: B-T5c `Vec.inv_state_attack_blocked5`, B-T6-chk `Vec.dep_pair_agrees5`, B-T8g-neg `Vec.exposure_every_invocation_false5` |
| RC-36 | E-Alloc | partial | **Phase 10** (AllocWF5): the class form — `adm5_iff` (FS-0's class unfolded through C-0-ADM-INV; `lits(κ)` includes `Rel` tuple Idents, `mem_litsI_rel`, `admissible_lit_false`), `adm5_cost_indep` (C-4.12 `admAllocE_iff`: the class does not depend on the cost). **Missing:** the history-allocator direction (C-4.12 `C413.HistE.acc_alloc_historyE`, `accH_accE`, `accHRE_iff_accRCW`): C-5 has no history allocators/`KReachH5` yet (phases 11–12: not attempted; the C-4.12 proof `C413/HistE.lean` is ~820 lines, `realiseE` its core) |
| RC-37 | MC-T16 / G1c truth | open | Phase 13: `wbits_H` is now modelled on C-5 (`Coop5.wbitsH5`, equal to C-4.12's on embedded states, `wbitsH5_up`) and FS-12.9's `wbits` inequality is part of `gradeCoop5`; `K_blob` is still not modelled (C-4.12 has no Lean `K_blob` either), so no truth check. **Missing:** `K_blob` (C-4.12 §3.6) as a `CoopT5` with its witness, and a decision of MC-T16 (open in C-4.12, L-96) on it. Phase 12: not attempted. Earlier **Missing:** a truth check of MC-T16 on C-5 (C-4.12: conjecture, L-96). Needs `K_blob` and FS-12.9's `wbits` in the model; neither is modelled. (No Lean evidence either way in phases 10–11; `WRho5` supplies `|ρ|_bits` and `T_R^{(w)}` but not `wbits_H`) |

**Counts (phase 13): done 31 (+RC-22), partial 3 (RC-1, RC-23, RC-36), paper-only by spec 2 (RC-5, RC-9), open 1 (RC-37).** Phase 12 was: done 30 (unchanged), partial 3 (RC-1, RC-23, RC-36), paper-only by spec 2 (RC-5, RC-9), open 2 (RC-22, RC-37).** Phase 11 was: done 30 (RC-2, RC-3, RC-4, RC-6, RC-7, RC-8, RC-10, RC-11, RC-12, RC-13, RC-14, RC-15, RC-16, RC-17, RC-18, RC-19, RC-20, RC-21, RC-24, RC-25, RC-26, RC-27, RC-28, RC-29, RC-30, RC-31, RC-32, RC-33, RC-34, RC-35), partial 2 (RC-1, RC-36), paper-only by spec 2 (RC-5, RC-9), open 3 (RC-22, RC-23, RC-37).** Phase 10 was: done 27 (RC-2, RC-3, RC-4, RC-6, RC-7, RC-8, RC-10, RC-11, RC-12, RC-13, RC-14, RC-15, RC-16, RC-17, RC-18, RC-19, RC-20, RC-25, RC-27, RC-28, RC-29, RC-30, RC-31, RC-32, RC-33, RC-34, RC-35), partial 2 (RC-1, RC-36), paper-only by spec 2 (RC-5, RC-9), open 6 (RC-21, RC-22, RC-23, RC-24, RC-26, RC-37).** Phase 9 was: done 21 (RC-2, RC-3, RC-4, RC-6, RC-8, RC-10, RC-11, RC-12, RC-13, RC-14, RC-15, RC-16, RC-17, RC-18, RC-25, RC-27, RC-28, RC-29, RC-30, RC-32, RC-35), partial 2 (RC-19, RC-20), paper-only by spec 2 (RC-5, RC-9), open 12 (RC-1, RC-7, RC-21, RC-22, RC-23, RC-24, RC-26, RC-31, RC-33, RC-34, RC-36, RC-37).** Phase 8 was: done 17 (RC-2, RC-3, RC-4, RC-6, RC-8, RC-10, RC-11, RC-13, RC-14, RC-15, RC-16, RC-17, RC-18, RC-27, RC-28, RC-30, RC-32), partial 5 (RC-12, RC-19, RC-20, RC-29, RC-35), paper-only by spec 2 (RC-5, RC-9), open 13 (RC-1, RC-7, RC-21, RC-22, RC-23, RC-24, RC-25, RC-26, RC-31, RC-33, RC-34, RC-36, RC-37).** Phase 7 was: done 16 (RC-2, RC-3, RC-4, RC-6, RC-8, RC-10, RC-11, RC-13, RC-14, RC-15, RC-16, RC-17, RC-18, RC-27, RC-28, RC-32), partial 4 (RC-19, RC-20, RC-29, RC-35), paper-only by spec 2 (RC-5, RC-9), open 15 (RC-1, RC-7, RC-12, RC-21, RC-22, RC-23, RC-24, RC-25, RC-26, RC-30, RC-31, RC-33, RC-34, RC-36, RC-37; RC-12 and RC-30 blocked on the model defect of spec issue 31).** Phase 6 was: done 12, partial 3, open 22.
(Phase 5: 10 / 3 / 24; phase 4: 6 / 2 / 29; phase 3: 4 / 3 / 30; phase 2: 1 / 4 / 32; phase 1: 1 / 2 / 34.) NO-13 done in phase 4.

### New obligations (C-5.4 §3.5) and FT

| Item | Status | Lean names / note |
|---|---|---|
| NO-1 | done (model) | `inC_inj`, `inArgs_inj`, `seqRel_inj`, `mapRel_inj`, `inC_ren`, `inArgs_ren`, `inC_matches` |
| NO-2 | done (model) | `d1_equivariant` |
| NO-5 | not a Lean obligation | — |
| NO-6 | partial | set-extensionality: `catAgg_setEq`, `catOf_setEq`; E₅ reads `P_a` as a set: `catCharge_perm`; E₅/FS-4.3 agreement on `⊥`-valued lets open |
| NO-7, NO-8, NO-10 | open | NO-10 necessity only: `e7_alone`, `e7_conj` |
| NO-9 | partial | `≤_val` total order done; path order and `ret` open |
| NO-13 | **done** (C-4.4/C-4.5 batches; phase 10: C-4.12 repaired batches) | **Phase 10** (MetaUpR): `Emb.metaCommitR_up`, `Emb.reachableR_up`, `metaCommitR_up_L0E5`, `reachableR_up_L0E5` against `C49.metaCommitRL L` (slots in codes/constraints; spec issue 33 repaired); `Emb.metaCommitR_up_base` contains the phase-4/8 statement. **Phase 4** (M-4): `Emb.metaCommitP_up`, `Emb.reachable_up`, `metaCommitP_up_L0E5`, `reachable_up_L0E5` (MetaUp) |
| **NO-14** | **partial** | test: `Formula.letOK` in both `progOK`s (M-1, done) and, phase 14 (M-17), in MO5's `cvocab` (`constraint_letOK5`); harmlessness: `letOK_noShadow`, `letOK_prefix`, `query_prefix_distinct`, `dropB_self`; every earlier theorem is stated for all formulas, so it holds for well-formed ones. Open: the linear-time bound (with RC-1) |
| FT | open | faithfulness table (M-5) not started |
Outside the table, phase 2 adds as done: CAT/LET-Σ order-independence, set-form genericity,
invoke-level conservativity over L0E (with E₅, no hypothesis), E₅ conservativity over E₀.

## Spec issues found while formalising

1. **`H`'s type.** FS-1 `Str` is a byte string; C-5.3 writes `H : String → String`. The model
   uses `Str → Str` on bytes (`List UInt8`); the spec should say whether `String` means FS-1
   `Str` (bytes) or text. Fix 54's cost condition on `H` cannot be stated without a word-RAM
   model; `AdmH` (32-byte output) is defined but assumed by no theorem.
2. **Let variables re-bound inside `ψ`.** Δ9 does not say what happens if a quantifier inside
   `ψ` binds the let variable `y` again. The model shadows (`setE` overrides); the spec should
   forbid it or state shadowing.
3. **"Let bound to ⊥" (Fix 56)** has semantic content only through outputs (dropped by
   `noBot`) and cost; it conflicts in wording with C-4.12's `unboundV` convention (cf. RC-8).
4. **CAT and the key order — SETTLED (phase 2), true as written.** Under C-5.3 Δ9 (P a set;
   `⊥` on keys of two sorts and on two distinct pairs with equal keys; else pieces in increasing
   FS-1.3 `<` order) CAT depends only on the **set** of generated pairs (`catAgg_setEq`), so
   LET-CAT depends only on the set of bindings (`catOf_setEq`), and genericity and
   set-extensionality hold in the set form (`eval_generic_set`, `set_extensionality5`). Both
   strictness clauses are **load-bearing**: `mixed_sorts_order_dependent` and
   `equal_keys_order_dependent` show order-dependence without either. Recommendation for R15
   (wording only): state the lemma ("CAT is a function of `P`") next to Fix 52, since its proof
   uses the one-sort clause, which reads like a sort check rather than an order condition.
   (The coordinator's phrase "Fix 61 order on the key tuple" does not match Δ9: a CAT key is
   one term `k`, ordered by FS-1.3's `<`; Fix 61 is cost-side. On admissible keys the two orders
   coincide, `ltVal_eq_ltV_key`, so nothing depends on the reading. If tuple keys were intended,
   the spec would need Fix 61-style lexicographic order and a per-component one-sort test.)
5. **Query let prefix.** Δ9 "the answer is the assignments satisfying the body" was read as
   satisfying the whole let-formula, with output terms evaluated under the let bindings; the
   output-sort test (FS-5.2(5)) must then see let sorts (`Formula.letSorts`). The spec should
   say so explicitly.
6. **LET-Σ / LET-CAT range.** The binders range over tuples of the active domain (as Σ in
   C-4.12); for `ARG_i` values this is fine because `mvals` now includes every value in an
   argument tuple (Δ2). The spec does not say whether Σ counts a *set* of bindings or a
   multiset of `(key, piece)` pairs; the model uses the set of bindings for Σ and the
   deduplicated set of pairs for CAT (Fix 52's "two distinct pairs with equal keys").
7. **`Rel` values as sets.** Arguments are lists read as sets (`AVal.sem`); FS-1.4
   `cells(R)` is computed over `dedup R`. The spec's `in(Map)` concatenates key and value
   tuples; injectivity needs the key arity fixed by the type (`mapRel_inj` uses it).
8. **Active-domain quantifiers in domain sentences (E-7).** `e7_conj` shows that a
   domain sentence `δ` is not compositional: `δ ∧ φ` may fail where `δ` and `φ` hold, because
   constants of `φ` enter the domain. Δ5's "domain guard is its own guard" is therefore
   necessary, not stylistic; FS-14 / A2–A4 statements that quantify over `δ_o` must use the
   separate-guard reading.
9. **D1 test.** NO-2 needs only "no head reference, no `invoked`, no Ident constant"; Δ6's
   D1 also forbids `WIT_j`, `z_j`, `principal`, which is not needed for equivariance (only for
   the argument context).
10. **LET-CAT cost row wording (phase 2).** Δ10 writes (LET-CAT) as "otherwise as (LET-Σ), with
    `tc(u) + tc(k) + cells(u) + cells(k)` per generated binding". It is not explicit whether
    LET-Σ's `1 +` per generated binding is kept. `Cost5.costE5` keeps it
    (`1 + tc(u) + tc(k) + cells(u) + cells(k)`). The row should be written out in full. No
    theorem here depends on the choice (conservativity concerns C-4.12 formulas only).
11. **Let variables in `B` and the ground test (phase 2).** Δ10 puts a let variable in `B`
    whatever its value; C-4.12's E₀ encodes `B` by "value ≠ ⊥" (`unboundV`, `groundT`), which
    cannot express a `⊥`-valued bound variable. `Cost5` carries the let part of `B` as a separate
    list and treats a let variable as ground in rows (A1)–(A3) (so `y = t` with `y ↦ ⊥` costs
    `1 + tc + tc + cmp` with `cmp = 0`, not the "bare unbound variable" charge). This is the
    reading Δ10 implies but does not spell out for (A2). Quantifiers that rebind a let variable
    remove it from the bound set (shadowing; cf. issue 2). On C-4.12 formulas the bound set is
    always empty and E₅ is E₀ (`costE5_up`).
12. **Invocation conservativity needs no new hypothesis (phase 2, observation).** With atom
    arguments, C-5's FS-7 steps 2–10 coincide with C-4.12's for every allocator choice
    (`invoke_up_L0E5`); in particular step 2's length-and-`zip` test equals C-4.12's
    `sortsMatch` and step 3's `‖args‖` equals `cellsT 64 args` (`sorts_zip`, `argCells_up`). This
    confirms §3.1(d)'s claim that, for atom-only templates, the left-hand sides do not change.
    Meta-commits (FS-6) are not covered (`MetaOpP` carries `Code` with `ASrt`; the embedding of
    `codeOK`'s `asrtOK`/`progOK` tests is not stated).

**Status of 1–12 under C-5.4:** all resolved normatively by C-5.4 §1.0L; issue 2's model change
(M-1) is done in phase 3 (`Formula.letOK`).

13. **Output variables as an enclosing scope (phase 3).** Δ9 requires prefix let variables to be
    distinct from the output variables `x̄`, and every let variable distinct from "every variable
    bound in an enclosing scope". The model reads `x̄` as an enclosing scope of the **whole** query
    body (`Query.progOK` runs `letOK` with scope `x̄`), so a let **deeper** in the body may not reuse
    an output variable either. That is the reading the general rule implies, but Δ9's "Queries"
    sentence names only the prefix; the spec should say that `x̄` is bound in an enclosing scope of
    every let of the body.
14. **"IFP or TC variable" (phase 3).** Δ9's prohibition lists "a quantifier, an IFP or TC
    variable, the bound variables of an aggregate, or another let". The model reads "IFP
    variable" as the IFP's bound tuple `x̄` (an ordinary variable) and **not** its relation variable
    `X`, which lives in a separate name space (`Formula.binders`). The spec should say so; with
    the other reading the test would compare a relation variable with an element variable.
15. **Step-by-step equivariance needs E₅'s renaming invariance (phase 3, observation).** FS-7
    step 9's budget test reads `cost`; the exact `invoke` equivariance for L₅ therefore rests on
    `cost5_generic` (now proved). Any other cost plugged into `L5 H c` must be renaming-invariant
    (`renL5`'s hypothesis `hc`); a cost that reads Ident values would break MC-T2c at step 9 only.

16. **E₅ antitonicity needs `u ≥ 1` (phase 4).** `cells_u(x) = 1 + ⌊x/u⌋` is undefined at `u = 0`
    (Lean's `x/0 = 0` makes `E₅^0` the smallest cost, so "antitone in `u`" fails between 0 and 1).
    FS-12.7 should state `u ≥ 1` wherever `E₅^u` is quantified over `u` (`costE5_anti`'s `hu`).
17. **Reachability under renaming needs only an injective π fixing `Gen` (phase 4, observation).**
    No surjectivity is used (`reachable_ren_L5E`); the spec's "permutation" may be weakened.
18. **Mint renaming must fix literal Idents inside `Rel` arguments (phase 4).** RC-10's statement
    ("ζ′ = π∘ζ with π fixing the pre-state's Idents") needs π also to fix `litsI` (Idents in the
    argument tuples and witnesses) and, for meta-commits, `litsP` of the ops; otherwise the
    arguments themselves change. `mintRenaming`'s `hfix` is the exact hypothesis.
19. **Meta-commit conservativity needs the embedding to preserve `progOK`, `outSorts`, `cvocab`,
    `stateC` (phase 4, observation).** `Emb.MetaOK` lists them; for L0E all hold by definition
    (`metaOK_L0E`), with C-4.12 atom signatures read as C-5 `ASrt.atom` signatures. No
    hypothesis remains in `reachable_up_L0E5`.
20. **FS-9.2 (f) and `Rel` arguments (phase 5, observation).** Hypothesis (f) is modelled as
    agreement of `Alloc` on `argIdents args w`, which includes every Ident inside a `Rel` argument
    tuple and every witness Ident; with that reading `outcome_dependence_L5E` needs nothing else.
    Set-extensionality is proved for set-equal **states**; the two invocations take the same `args`
    list. Arguments that are equal only as sets (a `Rel` value listed in another order) are read as
    sets by evaluation (`PRelS`), but `wellShaped`/`argCells` on such pairs are not stated here.
21. **FS-11.1 slots in the C-5 bookkeeping (phase 5).** `ThG.lean` models a script commit as a
    function of `θ` (the Idents minted by earlier commits) instead of C-4.12's slot table; `KFix5`
    then asks each script commit to commute with π on `θ`. This is the semantic content of C-4.12's
    `slotsOK`/`instS`; the spec should confirm FS-11.1 is unchanged by C-5 (no slot inside a `Rel`
    argument value is mentioned anywhere in Δ).
22. **Conjugate allocators (phase 5).** Th-G's observer half needs FS-0's allocator class closed
    under conjugation by π. In the generic C-5 setting (`LRen` only, π injective, not onto) the
    conjugate is not definable without a left inverse on states and logic syntax; for a
    permutation π it is. `thG_obs5` takes the conjugate's membership (`hA'`, `Conj5`) as a
    hypothesis; C-4.12 proved it (`admE_conj`). G1b quantifies over permutations, so nothing in
    the spec needs changing; the obligation is a Lean one.
23. **MC-T8′(b) reads reachability only through Inv-CONSENT (phase 5, observation).** The C-5
    proof (`foreign_verdict_dependence5`) needs only `scope(κ) ⊆ H_g` for the guard; constraints get
    `π̄_c` with no arguments (Δ4), so `Rel` arguments cannot enter. The reachable form is reduced to
    Inv-CONSENT (RC-13).

24. **Spec-side collection arguments in Th-G (phase 6).** The Lean FS-14/Th-G statements use
    C-4.12's FS-13 `Spec` (`argS`/`argQ : List Srt`, arguments `List Val`); M-in (`inp`, `inpQ`) maps
    them to machine arguments `List AVal`, so `Rel` arguments are allowed on the machine side and
    renamed by π, but a spec operation or observer whose **spec** argument is a `Set`/`Seq`/`Map`
    value is not modelled. C-5.4 should state FS-13's argument sorts for collections, π's action on
    them (the model's `CVal.ren`), and how `sortsMatch`/`argIds` in A2–A4 extend; the Lean proofs
    would then go through unchanged (they use only `inp(π·arg) = π·inp(arg)` and closure of `Dom`).
25. **Conjugation needs a two-sided inverse (phase 6, observation; resolves issue 22).** FS-0's
    class (C-4.12 FS-0, unchanged by Δ0) is closed under conjugation by every **permutation** π fixing
    `Gen` (`LInv.adm5_conj`); the proof uses only an inverse ρ with logic renamings for π and ρ
    (`LInv`), for any `Logic5`. For injective, non-onto π the conjugate allocator is not defined on
    states outside `π·State`; G1b quantifies over permutations, so no spec change is needed.
26. **Inv-TYPE on L₅ needs a sort-soundness lemma (phase 6). RESOLVED (phase 7): `qsound_L5`, `typed_reachable_L5E`; see issue 29.** `G.typed_reachable` holds for every
    logic with `QSound` (query answers have their static output sorts when arguments match `Asig`,
    `Rel` arguments tuple by tuple). `QSound (L5 H c)` is not proved: the output-sort test must
    agree with evaluation on `·`, `++`, `ser`, `H`, `ARG_i` atoms and let-bound outputs. Until then Inv-TYPE (and anything reading sorts of stored values)
    is conditional on L₅. Consequently the Th-G non-vacuity witness `K1` reads α off its observer
    query (A4 by construction); a template whose α is the head's rows would need typed rows.
27. **`Fact.subj` and `QSound` (phase 6, model).** C-5's `Core` had no `Fact.subj`; it is added in
    `Good.lean` with C-4.12's definition. `QSound`'s argument premise is C-5's step-2 test (length
    and per-argument `AVal.matches`), not C-4.12's `sortsMatch asig args`.
28. **Th-G operation half reads only realised outcomes (phase 6, observation, as C-4.12).** A2/A3 pin
    the realised `ok` outcome only; full outcome-set equivariance for nondeterministic (minting) spec
    operations is not derivable from A0–A5 (C-4.4 `ThGOp` note); `thG_op5` is the C-4.12 form.
29. **`QSound` for L₅ needs only the let-sort reading of `outSorts` (phase 7, observation; resolves
    issue 26).** `qsound_L5` holds for every `H` and every cost once a query's static output sort for
    a let-prefix output variable is the let's sort (`letEnv_var`), and `catAgg` yields `Str` or ⊥
    (`catAgg_srt`). No spec text change is needed; Inv-TYPE now holds on L₅ without hypothesis.
30. **Inv-STATE needs state constraints blind to the principal and `invoked` (phase 7).** The generic
    `G.inv_state` asks for `G.StateLogic`: the logic is `Local`, every reference of a state constraint
    (`stateC`) is a `post` reference, and its value is the same under the invoker's and the
    installer's parameters (principal, `invoked`; `eval_prin5`).
    L₅'s `stateC` enforces all three through lets (`stateLogic_L5E`). C-5.4 states Inv-STATE without
    naming the last condition; it holds for L₅ by `stateC`'s definition, so this is a clarification,
    not a defect.
31. **`install` label in the C5 model is C-4.4's, not FS-6's (phase 7, model defect).** FS-6 (C-4.12,
    unchanged by C-5.4 §3.3) fails the installation check with `install(I)`, `I` a set of
    **operation indices**, carrying no Ident (C-4.5 S1). `C5/Core.lean`'s `installFails` returns
    the failing new guards' **Idents** `c` (`ws.newGuards …map Prod.fst`). These are rolled-back
    fresh Idents chosen by the allocator, so the label depends on the choice:
    `Resp.install_label_choice_dep5` (reachable `ρG`, choices `[9]`/`[10]` give `install [9]` ≠
    `install [10]`). MC-T28(b)'s meta half and B-T28c are false on the current model. Repair: return
    the operation index (as C-4.12's `guardIdx`) in `newGuards`/`installFails` and re-check every C5
    module that reads `MRes.install` (`Reach.mres` maps `install C` by π and would become the
    identity). The spec is not affected.
    **Status (phase 8): repaired.** `metaCommit` returns `install(guardIdx C′ 0 ops)` (as C-4.12's
    `C45.metaCommit5`); `Reach.mres` is the identity on `install`; every downstream module re-checked;
    MC-T28(b) meta half now holds (`Resp.fail_label_choice_indep_meta_L5E`). NO-13 (`MetaUp`) is now
    stated against `C45.metaCommit5` / `metaCommitP45` (statement change, see the phase-8 note).
32. **No batch placeholders inside codes or constraints in the C5 model (phase 8, model gap).**
    C-4.12 FS-6 item 37 (unchanged by C-5.4) lets a batch placeholder occur at any Ident position,
    "including inside an MO2 code and an MO5 constraint"; C-4.12's model has `MetaOpR.installOpS`
    (`resolveR`, `resolveR_slot_alpha`). C5's `MetaOpP` (copied from C-4.3's `C43.MetaOpP`) has
    `installOp (code)` and `installGuard (κ) g` with **literal** codes/constraints only. Consequence
    (FS-6's own remark: "for a frozen head this is the only way to seal it"): on the C5 model a frozen
    head can **never** be sealed — in its registering batch the code must name it by a literal, which
    makes it a literal of the batch, so the mint list is `inadmissible`; in a later batch MO3 needs
    owner mode or `regc` (`unauthorized`). Witness: `Vec.q1_frozen_seal_blocked5`. So B-T8e's check
    (4), C-4.12's `K_map`-style templates (RC-23) and any frozen-head accommodation are unreachable on
    the model, and the frozen-head theorems (`G.inv_frozen`, `G.frozen_writer_set_fixed`) have no
    reachable instance with a sealed frozen head (not checked further). The spec is not affected. Repair: port C-4.4's
    `MetaOpR`/`resolveR` (placeholders `#(i′, j)` inside codes and constraints, as `Code`/`Formula`
    renamings applied by `resolveOne`), `litsP` excluding placeholders, and re-prove `Reach`
    (`resolveR_ren`), `Mint` (`resolveR_slot_alpha`), `MetaUp`, `Good` (`resolveP_mints`) on it.
    **Status (phase 9): repaired.** `MetaOpP.installOpS`/`installGuardS` with slot lists; `resolveOne L`
    substitutes the resolved slots (`Code.subst`, `Logic5.renF`); slots are not batch literals;
    `LRen.resolveP_ren` and slot alpha-conversion `LRen.metaCommitP_slot_alpha` (replaces the false
    `mopP_fix`); every downstream module re-checked. `Vec.q1_frozen_seal_blocked5` (held at ccc3b22)
    is replaced by `Vec.q1_frozen_sealed5` (B-T8e check (4)); a `self` guard naming a frozen head is
    installable (`Vec.frozen_guards_constant_nonvacuous5`). Remaining coverage gap: issue 33.
33. **NO-13 does not cover batches with in-code placeholders (phase 9, model gap).** `MetaUp`'s
    conservativity (`Emb.metaCommitP_up`, `metaCommitP_up_L0E5`) embeds C-4.4's `C43.MetaOpP` (literal
    codes/constraints) into C5's `MetaOpP`; the new `installOpS`/`installGuardS` have no C-4.4/C-4.5
    counterpart, so NO-13 is not stated against C-4.12's `MetaOpR`/`resolveR` (the C-4.12 FS-6 item 37
    form). Repair: an embedding of `MetaOpR` and `Emb.metaCommitR_up`. The spec is not affected.
    **Status (phase 10): repaired.** `C5/MetaUpR.lean`: `Emb.mopRUp`, `Emb.SlotOK`,
    `Emb.metaCommitR_up` against `C49.metaCommitRL L` (C-4.12's repaired machine; `L0E` instance
    `metaCommitR_up_L0E5`, `reachableR_up_L0E5`); `Emb.metaCommitR_up_base` re-derives the old
    statement, so nothing is weakened.
34. **`safe` through lets does not say whether a let variable is a safe TC start (phase 9, spec
    underspecified).** C-5.4 FS-3/RC-25 says `safe` recurses into `φ`, `u`, `k`, `ψ` of every let, and
    M10-3's `safe` lets a TC start be a variable bound at its sort. A let variable `y` of `ψ` is bound,
    but its value is computed (Δ9: computed values never enter the local domain `D`), so the
    corrected and uncorrected TC readings can disagree when it starts a TC. The Lean `Formula.safe5`
    removes `y` from the context (not a safe start; `safe5_let_start`), which makes
    `evalD_eq_of_safe5` hold. The spec should say so (or restrict TC starts to quantified variables
    and `$j`).
35. **Template scripts are semantic in the C5 model (phase 10, model gap).** `ThG.Tmpl5.script` is a
    `List (Theta5 → Commit5)` (arbitrary functions of the earlier mints), whereas C-4.12's FS-11.1
    scripts are syntax with slots, so π-equivariance of the script (`KFix5.script`) is automatic
    there and a hypothesis here. Every Th-G theorem on C5 carries `KFix5` explicitly, so none is
    wrong; but MC-T10c (G1b′, RC-21), which quantifies over **all** templates, cannot be ported as
    stated: a non-uniform script function is a template C-4.12's syntax cannot express. Repair:
    restrict `Tmpl5.script` to slot syntax (C-4.12 `SCommit` with `instS`), or state G1b′ over
    templates with `∀ π, KFix5`. The spec is not affected (FS-11.1 is syntactic). Observation (not
    an issue): FS-14 admits `V_K = ∅`, κ = opaque accommodations of specs whose state never changes
    (`Kid` for `RegF id`), which is what makes the phase-10 non-vacuity witnesses small.
    **Status (phase 11): repaired.** `C5/Slot5.lean`: syntactic templates `STmpl5` (scripts of
    `Commit5` with slot Idents, `instS5`), `STmpl5.toTmpl5`, and **`STmpl5.kfix`** (`KFix5` proved);
    G1b′ is stated over them (`ThGCl5.not_acc_cl_syn5`). `Tmpl5` itself is unchanged, so every
    earlier theorem keeps its statement.
36. **Unresolved slots (phase 11, model deviation; the spec is not affected).** C-4.12's
    `runScriptL` fails a script step whose slot is not yet resolved (`slotsOK`); C-5's `instS5`
    instead lets an unresolved slot denote its own Ident (`thetaGet5` default). The C-5 class of
    syntactic templates is therefore no smaller than C-4.12's (every C-4.12 script that runs is
    one here with the same run; informal, not machine-checked), so the negative result G1b′ (`not_acc_cl_syn5`) is at least as
    strong as C-4.12's. A positive accommodation built on `STmpl5` that relied on an unresolved
    slot would have no C-4.12 counterpart; none exists.
37. **MC-T26 needs no conservativity argument (phase 11, observation).** The persistence layer
    (`Persistence`, `C45.Persist`, `C47.Block`) is generic in `TSys`, so RC-24 is a new transition
    system on C-5's machine (`Persist5.tsys5`), not an embedding of C-4.12's; the clauses are about
    C-5's own `Reachable`. Clauses (g)/(h′) require MC-T2b(b′) for meta-commits as well as
    invocations (`Setext5`), which C-5.4 lists under RC-4 only for the evaluator; the meta half is
    `MetaSetext5.meta_setext5`. Recommendation (wording only): name MC-T2b(b′) for meta-commits in
    RC-24's "needs" column.
38. **MC-T22(c)'s hypothesis under the allowance (phase 13).** C-4.12's `slowfail_grade_falseE`
    assumes `c·(2 + cells₁(k*)) < (N+1)⁶`; with Δ7's additive allowance the violated inequality is
    `work_H ≤ c·(time_R + 1) + c·‖ā_t‖`, and the machine-checked sufficient hypothesis is
    `c·(3 + 2·cells₁(k*)) < (N+1)⁶` (`slowfail_work_violation5`; `‖(k*)‖_{w_H} ≤ 1 + cells₁(k*)`).
    Whether C-4.12's hypothesis alone still suffices is not shown. MC-T22(c)'s "for all large `N`"
    is unaffected (`slowfail_large_N5`, `N ≥ c·(3 + 2·cells₁(k*))`). Recommendation: state
    MC-T22(c) in C-5 with the new constant, or as "for all large `N`".
39. **`obs_H`'s argument charge has no teeth under the allowance (phase 13, observation).** Δ7
    adds `‖in(ā)‖` to `obs_H` and `c·‖ā_t‖` to its bound; for `c ≥ 1` the first is always paid by
    the second (`gradeCoop5_of_SE` uses exactly this), so the argument charge changes no `obs_H`
    verdict at `c ≥ 1` and only matters at `c = 0`. Not an error; if the intent was that observer
    arguments count against `g(n)`, the allowance should exclude `obs_H` or the charge should be
    multiplied. Also: C-5's A6-w right side reads `‖ā_t‖_{w_H} = inAllow`, which for atom arguments
    is C-4.12's `cells_{w_H}(ā_t)` (`inAllow_up`).
