# F-019: C-4.7 blocking items on Model-C4.5: `accH_acc`, `trace_sysReach`, `serial_D2_eq`, `frozen_guards_constant`, and MC-T11 with `Inv_RegF`

**Classification:** each claim is tagged **[MC]** (machine-checked in Lean 4.36 core, no `sorry`/`admit`/`axiom`/`native_decide`; `#print axioms` in `formal/lean/AuditBlock.lean` shows, for all 71 declarations, only `propext`, `Quot.sound`, `Classical.choice`, or a subset), **[MC-inst]** (machine-checked on a concrete instance), or **[IA]** (informal argument).
**Date:** 2026-12-11
**Inputs:** `foundations/candidates/C-4.7.md` (§1.4 E-Alloc, §4.1 MC-T8′(f), MC-T10b, MC-T10c, MC-T11, MC-T13, MC-T15′, MC-T26(h)/(h′), §4.3 items 8′, 10, 13, 16, 17, 20′; rows C-16.4-TRACE, S-REGF, B-ALLOC-conv, B-T8f-cor, B-T11), R7 (T2, T5, T6), F-014, F-017, Model-C4.5 (`formal/lean/Quintessence/C45/`, `C45/Acc/`). Sealed material was not read. The `C44/Accommodation2/TR*`, `C47/Faith/` and `C47Cost/` trees were not used or touched.

## Summary

| # | Result | Class |
|---|---|---|
| 1 | **No target was false.** Every target attempted is proved as C-4.7 states it. One target (`frozen_guards_constant`) is proved with the context hypothesis `Reachable Γ` stated explicitly (Γ = σ_g is covered). Nothing was weakened silently | — |
| 2 | **`accH_acc`** (§4.3 item 8′, B-ALLOC-conv, R7 T6): `AccHR τ κ ν Γ S → AccR mrun5 τ κ ν Γ S` for **every** τ, κ, ν, Γ, S; per template (`accHRK_accRK`). With F-017's `acc_alloc_history`: **`accHR_iff_accR`**, so the two relations are equal on Model-C4.5. Frozen and Model-C4.4 forms into F-013's relations | MC |
| 3 | **MC-T10b(b), MC-T10c(b)**: Th-G with FS-14's history relation as hypothesis (`thG_obs_H5`, `thG_obs_clean_H5`); the separator against FS-14's relation (`not_accHR_cl5`, `not_accH_cl5`, `not_accH_cl_lt5`) | MC |
| 4 | **`trace_sysReach`** (§4.3 item 20′, row C-16.4-TRACE, Y14): for every `Correct` backend, every `Trace` configuration projects to the `SysReach` configuration with the same image and state. `Correct` is needed for this form (see §2) | MC |
| 5 | **`serial_D2_eq`** (MC-T26(h′), should; R7 T2 edit (a)): a new trace model `TraceE E` (crash rule tests `E r (apply t s)` and resumes at the recovered `r`); index-level D1/D2/D3 for every `CorrectEq` backend; the projection to `SysReach` holds with **no** backend hypothesis (`traceE_sysReach`); F-014's `Trace` embeds in `TraceE Eq` (`trace_traceE`). Non-vacuity: copy-on-write under FM-R with a released `ok`, `a = 1` | MC; MC-inst |
| 6 | **`frozen_guards_constant`** (§4.3 item 10, B-T8f-cor): under A0 with τ = frozen, ν = strict and reachable Γ, the guards whose scope meets `V_K[θ]` are the same at every K-reachable state as at σ₀(A), and all are `SELF` guards. Non-vacuity: `K_map`'s σK (frozen head 7, guard `T_KV`, no grant) | MC; MC-inst |
| 7 | **MC-T11, ν = strict** (§4.3 item 13, first half): `acc_inv_weaken` (any sub-list of `Inv_S`, Model-C4.5 `AccR`, every `mr`, τ, κ, ν, Γ); §3.5's `Inv_RegF` restored as three L₀ sentences (`RegFI f`) with vectors; Th-NV reduction on Model-C4.5 for every τ (`thnv_coreR`), with `Inv_RegF` (`thnv_regFI`), and for FS-14's relation (`thnv_regFI_H`) | MC; MC-inst |
| 8 | **MC-T11, ν = up-to-veto**: reduced to X7's conclusion at σ₀(A). Proved: honest trajectories change no meta fact, `invoke` vetoes only with `B ∪ V ≠ ∅`, so with `NoGrantedGuard (V_K[θ]) σ₀` A3's up-to-veto escape never fires and trajectories of every length exist (`thnv_regFI_utv`). **Open:** `NoGrantedGuard` at σ₀(A) itself (X7, [IA]) | MC (reduction); IA (X7) |
| 9 | **Not done:** MC-T13 (`S_tk`), MC-T15′ (T-UPG). The T5 release-mark repair is [IA] in C-4.7 (Y5) with no MC target, so it was not formalised (§6) | — |

---

## 1. Files and imports

New files only, in `formal/lean/Quintessence/C47/Block/`. No existing file was edited.

| File | Content |
|---|---|
| `C47/Block/AccHAcc.lean` | `toH`, `hadm_toH`, `runScriptH5_toH`, `kreachHR_toH`, `kreachR_toH`, `reachHR_toH`, `stepHR_toH`, `AccHRK`, `accHRK_accRK`, **`accH_acc`**, **`accHR_iff_accR`**, `accH_acc_frozen`, `accH_acc_c44`, `thG_obs_H5`, `thG_obs_clean_H5`, `not_accHR_cl5`, `not_accH_cl5`, `not_accH_cl_lt5`, `accH_acc_nonvacuous` |
| `C47/Block/Trace.lean` | **`trace_sysReach`**, `trace_sysReach_full`, `trace_sysReach5`; `TraceE`, `traceE_sysReach`, `serial_D2E`, `trace_traceE`, **`serial_D2_eq`**, `serial_D2_eq_nonvacuous` |
| `C47/Block/Frozen.lean` | `self_guard_persists`, **`frozen_guards_constant`**, `frozen_guards_constant_acc`, `frozen_guards_constant_acc₂`, `runC5_step`, `kreachR5_steps`, `runScript5_steps`, `instantiate5_steps`, `reachable_of_steps`, `frozen_guards_constant_nonvacuous` |
| `C47/Block/ThNV.lean` | `Spec.withInv`, `Tmpl.castInv`, **`acc_inv_weaken`**, `accHR_inv_weaken`; `invReg1..3`, `invRegF`, `RegFI`, `regF_eq`, vectors `invRegF_init/_empty/_two/_neg`; `traj_kreachR`, `thnv_alphaR`, `thnv_trajR`, `thnv_traj_existsR`, **`thnv_coreR`**, **`thnv_regFI`**, `thnv_regFI_H`; `invoke_veto_ne`, `NoGrantedGuard`, `noGrantedGuard_invoke`, `noGrantedGuard_traj`, `not_vetoByGrant`, `thnv_traj_exists_utv`, **`thnv_regFI_utv`** |
| `formal/lean/AuditBlock.lean` | `#print axioms` for all 71 declarations |

Import lines for `Quintessence.lean`:

```lean
import Quintessence.C47.Block.AccHAcc
import Quintessence.C47.Block.Trace
import Quintessence.C47.Block.Frozen
import Quintessence.C47.Block.ThNV
```

Each module builds with `lake build Quintessence.C47.Block.<Mod>`. The audit runs with `lake env lean AuditBlock.lean`.

---

## 2. `accH_acc` (R7 T6, B-ALLOC-conv) [MC]

**Statement.** `accH_acc : AccHR τ κ ν Γ S → AccR mrun5 τ κ ν Γ S`, for every τ, κ, ν, Γ, S. The template is unchanged: `accHRK_accRK : AccHRK τ κ ν Γ S K → AccRK mrun5 τ κ ν Γ S K`.

**Route (C-4.7 §1.4's [IA], made exact).** `toH A` reads a state-based `Allocator` as a history allocator that ignores the history. `AdmAlloc A → HAdm (toH A)`. Under `toH A`:
- the history script run is the state-based run, once the history is forgotten (`runScriptH5_toH`);
- `reachHR (toH A) … = KReachR mrun5 A …` as predicates (`reachHR_toH`);
- `stepHR (toH A) …` holds iff the state is K-reachable, the commit is `allowedCR`, and `runC mrun5` admits it (`stepHR_toH`).

Owner-mode exclusions are evaluated at the same choice on both sides (`allowedCRH_toH`, by `Iff.rfl`). So the result holds for every τ, not only frozen. A2 and A5 transfer because `A2R`/`A5R` quantify over exactly `stepHR`'s three conjuncts.

**Consequences.**
- `accHR_iff_accR : AccHR τ κ ν Γ S ↔ AccR mrun5 τ κ ν Γ S`. With F-017, E-Alloc holds in both directions on Model-C4.5.
- F-013's relations: `accH_acc_frozen : C44.Acc.AccH .frozen … → AccR mrun5 .frozen …`, and `accH_acc_c44 : C44.Acc.AccH .frozen … → P2.Acc mrunR .frozen …`.
- **MC-T10b(b):** `thG_obs_H5` and `thG_obs_clean_H5` take `AccHRK .frozen κ ν Γ S K` as their hypothesis. Their other hypotheses are exactly `thG_obs5`/`thG_obs_clean5`'s.
- **MC-T10c(b):** `not_accHR_cl5 : ¬ AccHR .frozen κ .strict genesis (SCl srt)` for every `ListFn srt`, and `not_accH_cl5` in F-013's `AccH`.
- **MC-T11 (FS-14 reading):** `thnv_regFI_H` (§5).
- Non-vacuity: `accH_acc_nonvacuous` (the hypothesis holds for `S_KV` via F-013's `acc_kv_kmap_hist`).

**Table edits suggested.**
- B-ALLOC-conv: OPEN → YES (`accH_acc`, `accHR_iff_accR`).
- C-0-ALLOC-HIST, C-14-ACC: `accH_acc` done.
- B-T10b, B-T10c: the FS-14 reading is proved (`thG_obs_H5`, `not_accHR_cl5`).
- §4.3 item 8′: done.

---

## 3. `trace_sysReach` and `serial_D2_eq` (Y14, R7 T2) [MC]

### 3.1 `trace_sysReach` (row C-16.4-TRACE, blocking)

```lean
theorem trace_sysReach (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀)
    (h : Trace fm M d₀ s₀ d hist a) : ∃ s rest, hist = s :: rest ∧ SysReach T fm M d₀ s₀ d s
```

`trace_sysReach_full` adds `serial_D2`'s conclusions. `trace_sysReach5` is the Model-C4.5 instance: clean, `recover d = some σ`, `Reachable σ`, `a ≤ n`. Together they give the release bullets and the device bullets of FS-16.4 on one system.

**Why `Correct` is needed for this form.** After a crash whose recovered state `r` is not `apply t s`, `Trace` keeps `s` as the head, but `SysReach.crash` resumes at `r`. The projection therefore needs `r = s`, which `Correct` gives through `crash_event`. Without a contract the head and the recovered state can differ. No Lean counterexample was built; this is the reason the hypothesis is there, not a refutation.

### 3.2 `TraceE` and `serial_D2_eq` (MC-T26(h′), should)

`TraceE E` is `Trace` with two changes.
- A crash extends the ghost sequence iff `E r (T.apply t s)`.
- Both crash branches and idle crashes **continue at the recovered `r`**.

So the ghost head is always the state the implementation actually holds. As a result:
- `traceE_sysReach`: every `TraceE` configuration projects to `SysReach`, with **no** hypothesis on the backend.
- `serial_D2E` (generic: `Equivalence E`, `Respects T E`, `CorrectE E fm M`, `RecE E M d₀ s₀`): every configuration is clean, its image recovers a state `E`-equivalent to the head, the head is `E`-equivalent to a committed state, and `a ≤ n`.
- **`serial_D2_eq`** (Model-C4.5, `E = StEq`, every `CorrectEq` backend): all of the above, with the `SysReach` projection and a reachable set-equal state.
- `trace_traceE`: for a `Correct` backend, every `Trace` configuration is a `TraceE Eq` configuration (same image, sequence and index). So the new model generalises F-014's.
- `serial_D2_eq_nonvacuous` [MC-inst]: copy-on-write under FM-R is `CorrectEq`, and `TraceE StEq` reaches `[σK, genesis]` with `a = 1` (the `ok` of `K_map`'s installation released).

**On R7 T2's obstruction.** Testing `E r (apply t s)` in `TraceE`'s crash rule removes it. A canonicalising backend that recovers `r ≈ σ_{n+1}` after an acknowledged commit now extends the sequence, so the case `a = n + 1 > n` cannot arise. R7's instance against the list-equality `Trace` stays [CEx-hand]; it was not rebuilt in Lean.

**Table edits suggested.**
- C-16.4-TRACE: ENC-OPEN → MATCH (`trace_sysReach`, `trace_sysReach5`).
- MC-T26(h′): done (`serial_D2_eq`, `traceE_sysReach`).
- The narrowing of FS-16.4's evidence sentence to list-`Correct` backends (Y2, L-64) can be lifted if `TraceE` is adopted as the serial model.

---

## 4. `frozen_guards_constant` (MC-T8′(f) corollary, B-T8f-cor) [MC]

```lean
theorem frozen_guards_constant (hr : Reachable σ₀)
    (hvk : ∀ h ∈ VK, ∃ s, Fact.rel h pK .frozen s ∈ σ₀.F)
    (hstrict : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F → ∀ h ∈ H, h ∉ VK)
    (hs : Steps σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ VK, h ∈ scope L0 κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧ (Fact.guard c q g κ ∈ σ.F → g = SELF)
```

**Route.**
- (→) `frozen_noninterference`. A guard at σ over a frozen `h` is either a `SELF` guard already in σ₀, or under a grant in σ₀ with `h ∈ H`. A0(v) excludes the grant.
- (←) Inv-CONSENT at σ₀ and A0(v) make every such guard at σ₀ a `SELF` guard. `inv_frozen`'s second conjunct keeps it at every step (`self_guard_persists`).
- The run may contain any commits by any principals; only `Steps σ₀ σ` is used.

**As C-4.7 states it.** `frozen_guards_constant_acc`: for `A0 K θ Γ σ₀ .frozen .strict`, `instantiate mrun5 Γ K A = some (θ, σ₀)` and `KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ`. `frozen_guards_constant_acc₂` compares two K-reachable states.

**Hypothesis made explicit:** `Reachable Γ`, used for σ₀'s reachability through `instantiate5_steps`. Γ = σ_g is covered. C-4.7's sentence does not name Γ. For unreachable Γ the result is neither proved nor refuted here: Inv-CONSENT at σ₀ is what fails to be available. **Suggested edit** to MC-T8′(f)'s corollary: "for reachable Γ (in particular Γ = σ_g)".

**Non-vacuity** [MC-inst]: `frozen_guards_constant_nonvacuous`. In `K_map`'s σK, head 7 is frozen and owned by `p_K = 1`, there is no `GRANT`, and the guard `T_KV` (`c = 10`, `g = SELF`) has 7 in its scope. So that guard is present at every state reachable from σK.

**Table edit suggested.** B-T8f-cor: OPEN → YES (with the `Reachable Γ` hypothesis); §4.3 item 10: done.

---

## 5. MC-T11 (Th-NV) [MC]

### 5.1 `Inv_RegF` restored, and `acc_inv_weaken` (row S-REGF)

- `invRegF = [∃v. Reg(v), ∀v v′. ¬(Reg(v) ∧ Reg(v′)) ∨ v = v′, ∀v. ¬Reg(v) ∨ ¬(v < 0)]`, written as L₀ formulas over `Reg^pre`. `RegFI f := { RegF f with inv := invRegF }`. `regF_eq : Spec.withInv (RegFI f) [] = RegF f` holds by `rfl`.
- Vectors [MC-inst]:
  - `invRegF_init`: all three sentences hold on `{Reg(0)}`.
  - `invRegF_empty`: sentence 1 is false on `∅`.
  - `invRegF_two`: sentence 2 is false on `{Reg(0), Reg(1)}`.
  - `invRegF_neg`: sentence 3 is false on `{Reg(−1)}`.
- `acc_inv_weaken (hJ : ∀ I ∈ J, I ∈ S.inv) : AccR mr τ κ ν Γ S → AccR mr τ κ ν Γ (Spec.withInv S J)` holds for every `mr`, τ, κ, ν, Γ, using the same template (`Tmpl.castInv`). `Inv_S` occurs in FS-14 only in A1(ii) (`Σ_S`) and in T2, both positively. `accHR_inv_weaken` is the same for `AccHR`.

### 5.2 The reduction on Model-C4.5, every τ

- `thnv_coreR` (`AccR mrun5`, every τ, κ, Γ, ν = strict) is F-011's `thnv_core` re-proved on the resolved relation (`KReachR`, `A2R`). Invocations are always `allowedCR`, so owner mode needs no extra hypothesis.
- `thnv_regFI` assumes `AccR mrun5 τ κ .strict Γ (RegFI f)`, which is §3.5's spec with `Inv_RegF`. `thnv_regFI_H` assumes FS-14's relation `AccHR` (through `accH_acc`).
- Conclusion: for every admissible allocator, trajectories of admitted `τ(step)` invocations of every length exist. Along every trajectory, with any principals and any admitted witnesses, `dec_get(evalQ(Q_get, …))` at step `t` is `orb_f(t)`.

### 5.3 ν = up-to-veto: reduced to X7

- `invoke_veto_ne`: `invoke` returns `veto(B, V)` only with `B ≠ [] ∨ V ≠ []`. Without this lemma, A3's up-to-veto escape (`vetoByGrant`) would hold vacuously for `veto([], [])`.
- `noGrantedGuard_traj`: admitted invocations change no non-user fact (MC-T1, `C45.inv_meta`). So `NoGrantedGuard (V_K[θ])` (no guard under a grant whose `H` meets `V_K`) is preserved along every trajectory.
- `thnv_traj_exists_utv` and `thnv_regFI_utv` (every ν): if `NoGrantedGuard (V_K[θ]) σ₀` holds at σ₀(A), trajectories of every length exist. The decoding conclusion needs no hypothesis.

**Open:** `NoGrantedGuard` at σ₀(A), which is X7's argument and the `utv_sigma0_no_granted_guard` named in MC-T10c-gen. It is [IA], upheld by R7 §2.5. A Lean proof needs three invariants that Model-C4.5 does not yet state:
- the grantor of every `GRANT` owns `H`, and is not the grantee;
- a guard's `q` is its installer;
- in Lean, every script commit is by `K.pK` (FS-11.1 says so; `Tmpl` does not enforce it, so this would be a new template side condition).

**Table edits suggested.**
- S-REGF: CHANGE → MATCH (`RegFI`, `invRegF`, vectors; `acc_inv_weaken`).
- B-T11: NO → YES for ν = strict (`thnv_regFI`, `thnv_regFI_H`).
- For ν = up-to-veto: PARTIAL, conditional on `NoGrantedGuard` at σ₀ (§4.3 item 13 reduces to that one lemma).

---

## 6. Not done, and why

| Target | State | Reason |
|---|---|---|
| MC-T13 (`S_tk`) | open | It needs a new template `K_tk` and a full accommodation proof. Restricting `K_gr` does not work: `K_gr`'s other programs stay invocable on K-reachable states, so A2 fails for an `S_tk` abstraction. Estimated at `S_GR`'s scale (`C44/Accommodation2/GR*`, about 2.8k lines), less the edge operations |
| MC-T15′ (T-UPG) | open | Part A rows C-4.6-ADM and C-4.6-UPG are ABSENT: `Admissible (L)` and `ConsUpg (L, L′)` have no Lean definitions. Choosing them is specification work and must come before the proof |
| T5 persisted release mark | not formalised | C-4.7 records it as [IA] (Y5, §1.6) with no MC target. With a mark `m` persisted before each release, `m ≥ a` is an invariant, and resuming at `j ≥ m` gives `j ≥ a`. That is one line of arithmetic once `TraceE` has a durable mark; it is not stated as a target |
| `NoGrantedGuard` at σ₀(A) (X7) | open | See §5.3 |

## 7. Claim index

| Claim | Class | Lean |
|---|---|---|
| `AccHR → AccR mrun5`, every τ, κ, ν, Γ, S; the two are equal | MC | `accH_acc`, `accHR_iff_accR` |
| MC-T10b(b), MC-T10c(b) on FS-14's relation | MC | `thG_obs_H5`, `thG_obs_clean_H5`, `not_accHR_cl5`, `not_accH_cl5` |
| `Trace` projects to `SysReach` (`Correct` backends) | MC | `trace_sysReach`, `trace_sysReach5` |
| Index-level D1–D3 for `CorrectEq` backends on `TraceE StEq`; projection unconditional | MC; MC-inst | `serial_D2_eq`, `traceE_sysReach`, `serial_D2_eq_nonvacuous` |
| Guards over frozen strict `V_K` constant on K-reachable states (reachable Γ) | MC; MC-inst | `frozen_guards_constant_acc`, `frozen_guards_constant_nonvacuous` |
| `Inv_S` can be weakened in FS-14 | MC | `acc_inv_weaken`, `accHR_inv_weaken` |
| Th-NV reduction with `Inv_RegF`, ν = strict, every τ, both relations | MC | `thnv_regFI`, `thnv_regFI_H` |
| Th-NV for ν = up-to-veto, given `NoGrantedGuard` at σ₀ | MC | `thnv_regFI_utv` |
| `NoGrantedGuard` at σ₀(A) | IA (X7) | — |
| Th-NV's computability step | IA / Known (unchanged) | — |
