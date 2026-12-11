# F-022: C-4.9 Lean obligations: ∀-allocator MC-T22(a), M8-1 machine over `L0C`, `lam_labels`, M8-4, U-2, MC-T11 up-to-veto

Status: **Machine-checked** (Lean 4.36 core; no `sorry`, `admit`, `axiom` or `native_decide`), except where a row below says OPEN.
Inputs: C-4.8 (§4 preamble M8-1 to M8-4, §4.3, status block), R8 (U-2, U-7, §9), F-019 §5, F-020, F-021, and the Lean under `C45/`, `C47/`, `C47Cost/` and `C48/`. The sealed repository was not read. No existing file was edited, and nothing was committed.

## Files (new only)

| File | Content |
|---|---|
| `formal/lean/Quintessence/C49/KMapAlloc.lean` | `KMapTA`, `kmapTA_7`, the parametric invariant (`HIA`, `SimA`, `findOp_FK1/2`, …), `kmap_grade_coopA`, `kmap_space_coopA`, `kmap_invoke_zf`, **`kmap_grade_coop_all`**, `kmapTA_other_nonvacuous` |
| `formal/lean/Quintessence/C49/GradeObs.lean` | `obsSpaceRecs`, `gradeObsSpace`, **`gradeCoopS`**, `gradeCoopS_sound`, `kmap_obsSpaceA`, **`kmap_grade_coopS`**, `kmap_grade_coopS_all`, `kmap_grade_coopS_7`, `obsSpace_ρ1_c0`, `obsSpace_ρ1` |
| `formal/lean/Quintessence/C49/Driver.lean` | **`driver_zero_fails`**, `driver_zero_unauthorized`, `driverCommit`, `hostStart`, `driver_pos_ok`, **`skv_first_event_defined`** |
| `formal/lean/Quintessence/C49/LamLabels.lean` | `CoreLabel`, `Res.label`, `TmplVL`, **`lam_labels`**, `tmplVL_forb`, `LabelTyped`, `labelTyped_iff_view`, `AccRVL`, **`acc_lam_corrected`**, `not_acc_clVL`, `Cex.lam_reads_alloc_not_view` |
| `formal/lean/Quintessence/C49/UtvGuard.lean` | `NewOK`, `Tr`, `applyOp_tr`, `metaCommitR5_tr`, `invoke_tr`, `runScript_tr`, `ScriptByOwner`, **`utv_sigma0_no_granted_guard`**, `AccRO`, **`thnv_regFI_utv_owner`**, `k*_scriptByOwner`, `kmap_noGrantedGuard`, `Cex.foreign_script_guard` |
| `formal/lean/Quintessence/C49/MachineL.lean` | `metaCommitRL`, `StepL`/`StepsL`/`ReachableL`, `stepL_L0_iff`, `stepL_stepG`, `runCL`, `runScriptL`, `instantiateL`, `KReachRL`, `A2RL`/`A3L`/`A4L`/`A5RL`, **`AccRL`**, **`accRL_L0_iff`**, `StepC`/`ReachableC`/`AccRC`, `L0C_qsound`, `reachC_good`, `reachC_typed`, `reachC_consent`, `reachC_frozen`, **`Cex.l0c_admission_differs`**, `Cex.sV_reachable` |
| `formal/lean/AuditC49.lean` | `#print axioms` for all 107 theorems |

Imports to add to `Quintessence.lean`:
```
import Quintessence.C49.KMapAlloc
import Quintessence.C49.GradeObs
import Quintessence.C49.Driver
import Quintessence.C49.LamLabels
import Quintessence.C49.UtvGuard
import Quintessence.C49.MachineL
```
All names are in `Quintessence.C49` (counterexamples in `Quintessence.C49.Cex`). There are three exceptions, declared in root namespaces for dot notation: `Quintessence.C43.Res.label`, `Quintessence.C43.P2.SCommit.prin` and `…SCommit.prin_ren`.

Axiom audit (`lake env lean AuditC49.lean`): 107 declarations. 79 use `[propext, Classical.choice, Quot.sound]`, 8 use `[propext, Quot.sound]`, 17 use `[propext]` and 3 use none. There is no `sorryAx`. Build: `lake build Quintessence.C49.<Mod>` succeeds for all six modules (235 jobs).

## Summary

| # | Obligation | Result |
|---|---|---|
| 1 | `kmap_grade_coop` for every admissible allocator (R8 U-7) | **PROVED** (`kmap_grade_coop_all`) |
| 2 | `accR_L0C`: machine over `L0C`; transfer of `acc_kv_kmap5`, `acc_tb5`, `acc_gr5`, `acc_tr5` | **PARTIAL.** The machine is parameterised and instantiated (`AccRL`, `AccRC`, `accRL_L0_iff`), and the generic invariants are re-proved for `L0C`. **Finding:** the `L0C` machine admits differently on a reachable state (`l0c_admission_differs`). The transfer of the four accommodations is **OPEN** (reduced, §2) |
| 3 | `lam_labels` (λ_o typed on failure labels), with transfer | **PROVED** (`lam_labels`, `acc_lam_corrected`, `not_acc_clVL`) |
| 4 | M8-4: `gradeCoop` with observer `space_H`; `kmap_grade_coop` re-proved | **PROVED** (`gradeCoopS`, `kmap_grade_coopS_all`) |
| 5 | U-2: driver commit at `m = 0` | **Defect confirmed in Lean** (`driver_zero_fails`). **Repaired** (`driverCommit`), with `m ≥ 1` consistency checked on instances (`driver_pos_ok`) and the first event defined for `S_KV` (`skv_first_event_defined`) |
| 6 | MC-T11, ν = up-to-veto: `utv_sigma0_no_granted_guard` | **PROVED under two hypotheses**: Γ reachable, and every script commit by `p_K`. **The lemma is false without the second** (`Cex.foreign_script_guard`). MC-T11(ii) for every ν is proved on `AccRO` (`thnv_regFI_utv_owner`) |

---

## 1. MC-T22(a-coop) for every admissible allocator (R8 U-7)

**Problem.** F-020's `kmap_grade_coop` is stated for `KMapT`, whose `σ₀ := σ0 7 8 9 10` is a single allocator choice.

**Method.** F-020's entire symbolic proof (`HI`, `Sim`, the per-event bounds, `event_ok`, `induced_eq`, `good_all`, `space_all`) is re-done with the installation choice `[m, o₁, o₂, c]` as a parameter. The only hypothesis is FS-0's side condition `C44.Acc.Gd m o₁ o₂ c`: the four Idents are distinct and non-genesis.
- Two steps were `decide` for the concrete choice and are now symbolic: `findOp_FK1` and `findOp_FK2` (these need `o₁ ≠ o₂`), and `hi_initA`.
- `KMapTA m o₁ o₂ c` is `KMapT` with `σ₀ := σ0 m o₁ o₂ c`, `τ(put) = o₁` and `τ(remove) = o₂`. Its observer queries and `V_K` are over `m`.
- `kmapTA_7 : KMapTA 7 8 9 10 = KMapT` holds by `rfl`, so F-020's theorem is a special case.

**Results.**
- `kmap_grade_coopA (hg : Gd m o₁ o₂ c) cw (hcw : 1 ≤ cw) ρ (hρ : ∀ s ∈ ρ, KVStep s) : gradeCoop RHash7 (KMapTA m o₁ o₂ c) cw 32 (fun _ => 1) ρ = true`. `kmap_space_coopA` is the analogue of `kmap_space_coop`.
- `kmap_grade_coop_all (hA : AdmAlloc A)`: for every admissible allocator `A`, there is a choice `[m, o₁, o₂, c]` with `Gd` such that:
  - `instantiate mrun5 genesis KMap A = some (thK m o₁ o₂ c, σ0 m o₁ o₂ c)`, which is Model-C4.5's installation (via `instantiate_KMap`);
  - `(KMapTA m o₁ o₂ c).σ₀ = σ0 m o₁ o₂ c`;
  - for every `c_w ≥ 1` and every `S_KV` S-run, the grade holds at `c = 32`, and observer `space_H` is at most `3·space_R`.
- `kmap_invoke_zf`: the allocator's later choices (`A.inv`, the invention function) do not change `put` or `remove` on any invariant state. `K_map`'s codes have `N = []`, so `FpOf` is `zf`-independent (`fpOf_put_zf` and `fpOf_remove_zf`, both by `rfl`).
  - Scope: this covers the host **run**. The charge functions `workH` and `wbitsH` are still evaluated at F-016's fixed `zf0`. They read `zf` only through `Z = []`, but that equality is not stated as a separate lemma.
- Non-vacuity: `kmapTA_other_nonvacuous`. The choice `[20, 21, 22, 23]` satisfies `Gd`, and on it `ρ₁` passes at `c = 32` and fails at `c = 0` (by `decide`).

**Table.** B-T22a-coop can return to YES+ on `kmap_grade_coop_all`, which closes R8 U-7. FS-12.10 quantifies over every allocator, and the theorem does too.

## 2. M8-1: the machine over `L0C` (`accR_L0C`), PARTIAL

**Done.**
- **Parameterised machine.** `metaCommitRL L`, `StepL L`, `StepsL L` and `ReachableL L` are defined, and so is FS-14's relation over `L`: `runCL`, `runScriptL`, `instantiateL`, `KReachRL`, `A2RL`, `A3L` (`invoke L`), `A4L` (`L.evalQ`), `A5RL` and `AccRL L mr τ κ ν Γ S`.
  - A0, A1, T1, T2 and `Σ_S` are kept as in `AccR`. They are the specification's side and evaluate the spec's own sentences with `eval`; see "Spec note" below.
- **Faithful at `L0`.**
  - `metaCommitRL_L0 : metaCommitRL L0 = metaCommitR5` (`rfl`).
  - `stepL_L0_iff : StepL L0 σ σ' ↔ C45.Step σ σ'` and `reachableL_L0_iff`.
  - `accRL_L0_iff : AccRL L0 (metaCommitRL L0) τ κ ν Γ S ↔ AccR mrun5 τ κ ν Γ S`.
- **Instantiated.** `StepC := StepL L0C`, `ReachableC` and `AccRC := AccRL L0C (metaCommitRL L0C)`.
- **Generic logic lemmas for `L0C`** (the first half of re-check rule (4)):
  - `stepL_stepG` maps every `StepL L` step to C44's logic-generic `StepG L`, so every C44 `…G` invariant applies to `L0C`-reachable states;
  - `reachC_good` gives `Good L0C` (Inv-META, UNIQ, CONSENT, ENT, GPG, liveness);
  - `L0C_qsound` holds, because the corrected TC only filters, and `reachC_typed` gives Inv-TYPE;
  - `reachC_consent`;
  - `reachC_frozen`: a frozen relation, its seals, and its `self` guards are constant.

**Finding: the corrected machine is a different machine** (`Cex.l0c_admission_differs`, all by `rfl`; `Cex.sV_reachable`).
- From `σ_g`, principal 1 registers `V = 7`. The resulting state `sV` is reachable on both machines.
- Principal 1 then installs the `self` guard `[TC_{x,y} y = y](len("ab"), 5) ∧ ¬∃x. V(x)`.
- `metaCommitRL L0` admits the commit, because the installation check is true under `eval`.
- `metaCommitRL L0C` returns `install([0])`, because the start `2 ∉ D_Int`.

So the K-reachable sets under `L0` and `L0C` differ. `AccRC` therefore cannot be obtained from `AccR` by rewriting. It needs a re-proof over the `L0C` run class. This confirms F-021's caveat in Lean: other principals' code is in the run class, and its TC verdicts change.

**OPEN: transfer of `acc_kv_kmap5`, `acc_tb5`, `acc_gr5`, `acc_tr5` to `AccRC`.** A route that uses what now exists:
1. **`invoke` congruence.** Show that `invoke L0C σ p o … = invoke L0 σ p o …` when two things agree under `L0C` and `L0` on every structure:
   - the code's guards and queries;
   - every guard in `σ.F` whose scope meets `code.W`.

   The fields `scope`, `idents`, `cost` and `fuel` of `L0C` are `L0`'s, so `trig`, `budgetHit`, `admissible` and `vetoB` agree by definition. Only `firstFail`, `mintReqs`, `deltaFacts`, `violHit` and the `Out` queries need the hypothesis. For the four templates, the hypothesis holds on every K-reachable state:
   - frozen relations carry only the template's own `self` guards (`reachC_frozen`), and the strict-ν `A0.strictG` rules out grants;
   - those guards are TC-agreeing (`kmap_/ktb_/kgr_/ktr_tcAgree`), with `K_tr`'s `Asig` proviso discharged by `invoke`'s step 2.
2. **Port the C44 run invariants** (`kinv`, `inv_effect`, `func_inv` and their TB/GR/TR analogues) from `C44.Steps` to `StepsL L0C`. Steps that are not the template's own are handled only through the `…G` frame lemmas, which now hold for `L0C`.
3. **Re-run the A1–A5, T1 and T2 proofs**, with (1) substituted for the `invoke L0` computations (`invoke_put` and the others) and `evalQC_eq_of_tcFree` substituted in A4.

Estimated size: of the order of the original C44 accommodation files (several thousand lines for the four templates). That is why the transfer is not done here.

**Spec note (for the editor).** `Σ_S` (A1(ii)) and T2 evaluate specification sentences with `holdsS`/`eval`, that is, with the uncorrected evaluator.
- `S_TR`'s `Inv_TR` uses TC, with a start variable bound at its sort. It is `safe`, so `evalC = eval` on it (`evalC_eq_of_safe`).
- M8-1's text should still say whether FS-13 specification sentences are read with the corrected TC. The answer is "yes", since FS-4.3 is the one semantics. No result changes for the four subjects.

## 3. `lam_labels`: M8-3 complete

- `CoreLabel` is FS-7's core failure labels: `unknown`, `malformed`, `tooLarge`, `forged`, `fail ℓ`, `sealed H`, `dead I` and `veto B V`.
  - `Res.label` maps `ok` and `inadmissible` to `none` (`inadmissible` is not a core label, M13).
  - `label_toRes` and `toRes_label` show that labelled results and labels correspond one to one.
- `TmplVL S` is F-021's `TmplV` with `lamL : S.Op → Nat → CoreLabel → Prop` and `LamWL : CoreLabel → Prop`. `toTmplV` embeds it, defining `λ_o(ℓ)(r)` as "`r` has a core label and `lamL` holds of it".
- **`lam_labels K`**: for every `TmplVL`, `λ` and `Λ_w` satisfy `LabelOnly`.
  - They hold only on labelled results, and they agree on results with equal labels.
  - They are false on every `ok σ Z outs`, so no post-state and no `Alloc` is read.
  - `tmplVL_forb` combines this with `tmplV_forb`, so **C-11.2-FORB holds by typing** for `TmplVL`.
- `labelTyped_iff_view`: a `TmplV` is an image of a `TmplVL` iff it is `LabelTyped`.
- **Non-vacuity** (`Cex.lam_reads_alloc_not_view`): a `λ` that reads `σ.alloc` through `ok` is not an image.
- **Transfer.**
  - All four templates are `LabelTyped`: every `λ_o` matches `fail` labels, and every `Λ_w = {malformed}` (`kmap_/ktb_/kgr_/ktr_labelTyped`).
  - `acc_lam_corrected` gives `AccRVL` for `S_KV`, `S_TB`, `S_GR` and `S_TR` at the same (τ, κ, ν) as `acc_kv_kmap5`, `acc_tb5`, `acc_gr5` and `acc_tr5`.
  - `accR_of_accRVL` gives `AccRVL → AccRV → AccR`, so `not_acc_clVL` (MC-T10c) transfers.

## 4. M8-4: `gradeCoop` with observer `space_H`

- `gradeObsSpace R K cw c g ρ` checks FS-12.9's inequality `space_H(t) ≤ c·g(n)·(space_R(ρ̂, t̂) + n + 1)` at every honest **observer** event.
  - It uses the same per-event zip as `coopRecords`.
  - `space_H` is read after the event, following F-016's reading R-SP. An observer event leaves the state unchanged.
- `gradeCoopS := gradeCoop && gradeObsSpace` is FS-12.9 (μ = wc, χ = coop) with the observer inequality. `gradeCoopS_sound` unfolds it.
- `kmap_grade_coopS` covers every `Gd` choice, `kmap_grade_coopS_all` every admissible allocator, and `kmap_grade_coopS_7` F-020's instance. All are at `c = 32`, every `c_w ≥ 1` and every `S_KV` run. The proof uses `kmap_space_coopA` and `3 ≤ 32`.
- Non-vacuity: `obsSpace_ρ1_c0` (by `decide`). The new observer check alone fails at `c = 0` on `ρ₁`, whose `get` and `keys` follow non-empty `Map` states. `obsSpace_ρ1` shows that it passes at `c = 32`.

## 5. U-2: the driver commit at `m = 0`

- **`driver_zero_fails`**: for every state, principal and mint list, `metaCommitR5 σ p (driverScript 0) M` is never `ok`. The admissible list must have length 0, and `applyOp` refuses `register` with `rs = []` (MO1 requires `k ≥ 1`). At `K_map`'s `σ₀` the result is `unauthorized(0)` (`driver_zero_unauthorized`).
- This confirms R8 U-2: FS-12.12 / [Fix] 20 as written is ill-defined for `S_KV`.
- **Repair** (R8 E2, minimal): `driverCommit m := if m = 0 then none else some (driverScript m)`. `hostStart K p_D m M` is the state the honest events start from.
- **Consistency for `m ≥ 1`** (`driver_pos_ok`, `rfl`): at `σ0 7 8 9 10`, the driver commit by `p_D = 3` is admitted and registers exactly the fresh `[bool]` owner-mode relations owned by `p_D`. This is checked for `m = 1` and `m = 2`. The general `m ≥ 1` statement is **not** proved.
- **`skv_first_event_defined`**: for every `Gd` choice, every `p_D`, `M` and every `S_KV` step `s`:
  - `hostStart (KMapTA …) p_D 0 M = some σ₀`;
  - the first event `coopStep K σ₀ s` is realised (`.2 = true`);
  - it induces `[s]`.

  So the first event of every non-empty `S_KV` coop run is defined. F-016's `coopStates` (which has no driver commit) is exactly the repaired `m = 0` case.

**Edit.** In FS-12.12 / [Fix] 20: "if m ≥ 1 the first event is the driver commit; if m = 0 there is none". In the C-12.9-COOP note: cite `driver_zero_fails`, not "changes no charge".

## 6. MC-T11, ν = up-to-veto: `utv_sigma0_no_granted_guard`

**Statement proved.**
```
utv_sigma0_no_granted_guard (hΓ : C45.Reachable Γ) (hpK : ScriptByOwner K)
    (hI : instantiate mrun5 Γ K A = some (θ, σ₀)) (h0 : A0 K θ Γ σ₀ τ ν) :
  NoGrantedGuard (K.VKθ θ) σ₀
```
`ScriptByOwner K := ∀ c ∈ K.script, c.prin = K.pK` is FS-11.1's "script commits are by p_K".

**What the proof needs, compared with F-019's list.**
- (a) "A guard's `q` is its installer, and a new grant's grantor is the committer and differs from its grantee" is proved as **step tracking**, not as a state invariant. Along any run of commits by one principal `p`:
  - every new `GUARD` has `q = p` (MO5 inserts `GUARD(c, p, g, …)`);
  - every new `GRANT(g, a, b, …)` has `a = p`, `b ≠ p` and a fresh `g` (MO7);
  - invocations add only user facts.

  These are `applyOp_tr`, `metaCommitR5_tr`, `invoke_tr` and `runScript_tr`.
- (b) "The grantee of the guard's grant is its installer" is Inv-CONSENT (`Good.consent`) together with Inv-UNIQ. Model-C4.5 **already states** both.
- (c) "The grantor owns `H`" is **not needed**.
- **Hypothesis added: Γ reachable** (`Good` at Γ). Two cases use it:
  - a grant already in Γ mentions only Idents allocated in Γ (`liveA`), while `V_K` is fresh (`A0.vk`);
  - a guard already in Γ is under a grant whose Ident is in `Alloc(Γ)` (`subjA`), whereas grants minted by the script have fresh Idents.
- **Proof sketch.** Let `GUARD(c, q, g, κ)` and `GRANT(g, a, b, H, …)` both be in σ₀, with `h ∈ H ∩ V_K`. CONSENT and UNIQ give `b = q`. Then:
  - if the grant is in Γ, then `h ∈ Alloc(Γ)`, which contradicts A0;
  - otherwise `b ≠ p_K` and `g ∉ Alloc(Γ)`:
    - if the guard is in Γ, its grant's Ident is in `Alloc(Γ)`, a contradiction;
    - otherwise `q = p_K = b`, a contradiction.

**Necessity of `ScriptByOwner`** (a counterexample to the lemma, kernel-checked by `rfl`): `Cex.foreign_script_guard`.
- From `σ_g`, `p_K = 1` registers `V = 7` and grants it to principal 3, giving `s1`. Principal 3 then installs a guard over `V` under that grant, giving `s2`.
- Both commits are admitted on Model-C4.5. `V_K = [7]` satisfies A0(iii) (minted, owned by `p_K`, absent from `Alloc(σ_g)`).
- `¬ NoGrantedGuard [7] s2`.

This refutes the **lemma** for scripts with a foreign commit. It does not show that MC-T11 itself fails for such templates. The necessity of "Γ reachable" is argued by hand only (an unreachable Γ can hold a granted guard whose grant names an Ident that is not yet allocated, which the allocator then mints for `V_K`); it is not mechanised.

**MC-T11(ii) for every ν.**
- `AccRO` is `AccR` whose witness template satisfies `ScriptByOwner`; `accR_of_accRO` gives `AccRO → AccR`.
- **`thnv_regFI_utv_owner`**: for every reachable Γ, every τ, κ and ν, `AccRO mrun5 τ κ ν Γ (RegFI f)`, and every admissible `A`, trajectories of admitted `τ(step)` invocations of every length exist, and the observer decodes `orb_f(t)` along each one.
- The proof is F-019's `thnv_traj_exists_utv` and `thnv_trajR` with X7 discharged.
- Non-vacuity of the lemma:
  - `kmap_noGrantedGuard` applies it to `K_map` from `σ_g` for every admissible allocator;
  - `k*_scriptByOwner` shows all four visible templates satisfy the side condition.

**Edits** (minimal, nothing weakened silently):
- (1) Add `ScriptByOwner` to FS-14's template, as FS-11.1 already demands; `AccRO`.
- (2) MC-T11 / G1a / MC-T10c-gen for ν = up-to-veto: quantify over **reachable** Γ (or Γ satisfying FS-8's invariants), not "every Γ". MC-T11's ν = strict half (`thnv_regFI`) is unaffected.
- (3) B-T11-utv: NO → YES on `AccRO` for reachable Γ (`thnv_regFI_utv_owner`, `utv_sigma0_no_granted_guard`).
- (4) §4.3 item 13 is done, under (1) and (2).

## Suggested table rows

| Row | From | To | Names |
|---|---|---|---|
| B-T22a-coop | YES with single-allocator exception | YES+ (∀ admissible allocator) | `kmap_grade_coop_all`, `kmap_grade_coopA` |
| C-12.9-WC / M8-4 | open | ENC-DONE / YES | `gradeCoopS`, `gradeCoopS_sound`, `kmap_grade_coopS_all`, `obsSpace_ρ1_c0` |
| C-11.2-FORB (λ part) / M8-3 | open (`lam_labels`) | MATCH | `TmplVL`, `lam_labels`, `tmplVL_forb`, `acc_lam_corrected`, `Cex.lam_reads_alloc_not_view` |
| C-12.9-COOP note / U-2 | "changes no charge" | defect confirmed; repaired | `driver_zero_fails`, `driverCommit`, `skv_first_event_defined`, `driver_pos_ok` |
| B-T11-utv | NO | YES on `AccRO`, reachable Γ | `utv_sigma0_no_granted_guard`, `thnv_regFI_utv_owner`, `Cex.foreign_script_guard` |
| M8-1 / §4.3 item 22 | machine over `L0C` open | machine defined and instantiated, generic invariants proved; **accommodation transfer OPEN** | `AccRL`, `accRL_L0_iff`, `AccRC`, `reachC_good`, `reachC_typed`, `reachC_frozen`, `Cex.l0c_admission_differs` |
