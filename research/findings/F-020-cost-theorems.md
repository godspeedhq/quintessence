# F-020: C-4.7 cost theorems in Lean: amended `R_hash`, MC-T22(a) proved symbolically under χ = coop, the MC-T22(c) family for all `N`, the MC-T22(b) guard charge for all `J`, μ = am

**Classification:** **[MC]** machine-checked in Lean 4.36 core (no `sorry`/`admit`/`axiom`/`native_decide`; `#print axioms` in `formal/lean/AuditCost47.lean` shows only `propext`, `Quot.sound`, `Classical.choice`, or no axioms); **[MC-inst]** machine-checked on a concrete instance; **[IA]** informal argument.
**Date:** 2026-12-11
**Inputs:** `foundations/candidates/C-4.7.md` (FS-12, §3.6, MC-T16, MC-T22, rows Y1/Y8/Y9, part-A rows C-12.*, S-RHASH), F-016, R7 (`research/counterexamples/R7-adversarial-review-C46.md`), `formal/lean/Quintessence/C45Cost/*`, `C44/Accommodation/KMap*`. Sealed material was not read. No existing file was edited.

## Summary

| # | Result | Class |
|---|---|---|
| 1 | `R_hash` amended per [Fix] 34 (`RHash7`: `put` charges `cells_w(v_old)` on overwrite). It is antitone, so the least-`w` `w_ρ` (`wRep`) is defined on every run | MC |
| 2 | R7 T1 re-run: on `ρ_L = [put("a","x"^L), put("a","z")]` the old `R_hash` fails grade 1 (`c = 12`, `L = 100`; `c = 32`, `L = 400`), and the amended one passes **for every `L`** at `c = 32` | MC |
| 3 | **MC-T22(a), χ = coop, proved symbolically**: for every `c_w ≥ 1` and **every** `S_KV` run (any mix of `put`/`remove`/`get`/`keys`, any keys and values), `K_map` against the amended `R_hash` meets all FS-12.9 μ = wc inequalities at grade `g ≡ 1` with `c = 32` (`kmap_grade_coop`). No counterexample exists, so no repair is needed beyond [Fix] 34 | MC |
| 4 | Faithfulness gap in F-016's `gradeCoop`: it does not check `space_H` at observer events. Closed separately: `space_H ≤ 3·space_R` at **every** event including observers (`kmap_space_coop`) | MC |
| 5 | **MC-T22(c), the family for all `N`**: for every `c`, `c_w ≥ 1`, every run of `N` `put`s with pairwise-distinct keys (any values) followed by `remove(k*)` with `k*` absent, the run is fully induced and its last event violates `work_H` at grade 1 whenever `c·(2 + cells₁(k*)) < (N+1)⁶`; in particular whenever `N ≥ c·(2 + cells₁(k*))` (`slowfail_work_violation`, `slowfail_large_N`). `K_slowfail`'s script commits (`scriptSF_run`) | MC |
| 6 | **MC-T22(b), guard charge for all `J`**: with `J` distinct `Junk` strings the honest `putJ` guard costs `≥ J` on any state (`junk_cost_all`; F-016 had `J ≤ 6`). The rest of (b) needs χ = nc runs (row C-12.9-NC, ABSENT) | MC (mechanism); IA (rest) |
| 7 | Row C-12.9-AM encoded on coop runs (`gradeAMCoop`). R7's remark is confirmed: under μ = am the **unamended** `R_hash` already passes T1 at `c = 12` | MC-inst |
| 8 | Row C-12.12-DRV encoded (`driverScript`) | Def |
| 9 | MC-T16 (`K_blob`): not encoded (no `ser`/`deser` in Lean); F-016's [IA] stands | open |

## 1. Files and imports

New files only:

| File | Content |
|---|---|
| `formal/lean/Quintessence/C47Cost/RHash.lean` | `rh7Step`, `rh7Exec`, `RHash7` ([Fix] 34); `RHash7_antitone`, `wRep7_spec`; `ρOv L`; `t1_old_fails`, `t1_new_ok` |
| `formal/lean/Quintessence/C47Cost/CostLemmas.lean` | E₀ upper bounds for `K_map`'s formulas: `costU_TKV_le`, `costQU_qDl_le`, `costQU_qGet_le`, `costQU_qIn_le`, `costU_gAbs_le`, `costQU_qKeys_le` |
| `formal/lean/Quintessence/C47Cost/KMapSym.lean` | invariants `HI`/`Sim` (host map ↔ `R_hash` map) over coop runs; per-event bounds; **`kmap_grade_coop`**, `kmap_space_coop`, `t1_family`, non-vacuity |
| `formal/lean/Quintessence/C47Cost/Slowfail.lean` | `K_slowfail` as a coop template (`KSFT`, `scriptSF`); `gamma_ge` (`E₀(γ) ≥ \|D_Str\|⁶`); **`slowfail_work_violation`**, `slowfail_grade_false`, `slowfail_large_N`; `junk_ge`, **`junk_cost_all`** |
| `formal/lean/Quintessence/C47Cost/GradeAM.lean` | `amPrefix`, `gradeAMCoop` (C-12.9-AM), `t1_old_am_ok`; `driverScript` (C-12.12-DRV) |
| `formal/lean/AuditCost47.lean` | `#print axioms` for 36 theorems |

Imports (the caller adds them to `Quintessence.lean`):

```
import Quintessence.C47Cost.RHash
import Quintessence.C47Cost.CostLemmas
import Quintessence.C47Cost.KMapSym
import Quintessence.C47Cost.Slowfail
import Quintessence.C47Cost.GradeAM
```

Build: `lake build Quintessence.C47Cost.Slowfail Quintessence.C47Cost.GradeAM` (builds all five), then `lake env lean AuditCost47.lean`.

## 2. Amended `R_hash` and T1 [MC]

`rh7Step w m (put k v)` has `time = 1 + cells_w(k) + cells_w(v) + [Map(k,·) present]·cells_w(v_old)` and `wlive = 1 + cells_w(k) + cells_w(v)` (unchanged); the other operations are F-016's `rhStep`. `RHash7_antitone`: every charge is non-increasing in `w`, so `wRep7_spec` gives the least `w ≥ 1` with `2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`.

T1: `t1_old_fails` (`RHash`, `c = 12`, `L = 100`, false) and `t1_old_fails_cMap` (`RHash`, `c = 32`, `L = 400`, false) confirm R7. `t1_family : ∀ L, gradeCoop RHash7 KMapT 1 32 (fun _ => 1) (ρOv L) = true`.

## 3. MC-T22(a) under χ = coop [MC]

```
theorem kmap_grade_coop (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    gradeCoop RHash7 KMapT cw cMap (fun _ => 1) ρ = true      -- cMap = 32
```

`KVStep` admits `put(k,v)`, `remove(k)`, `get(k)`, `keys()` with any string arguments. By `gradeCoop_sound` this is: every event is induced, and at every honest invocation `work_H ≤ 32·(time_R+1)`, `wbits_H ≤ 32·(wlive_R+1)`, `space_H ≤ 32·(space_R+n+1)`, `wit_H ≤ 32·(ca+wlive_R+1)`; at every observer call `obs_H ≤ 32·(time_R+1)`.

Proof structure. Invariant `HI` (the non-user facts are exactly `K_map`'s installation batch at `[7,8,9,10]`; user facts are `Map(str,str)`) and `Sim` (rows of `Map` = `R_hash`'s map, keys nodup) are preserved by every step (`hi_put`, `sim_put`, `hi_remove`, `sim_remove`; failed `remove` and observers change nothing). Per-event bounds, with `ck = cells_{w_H}(k)` etc.:

| Event | Host bound | Lemma |
|---|---|---|
| `put` | `work ≤ 29 + 6ck + 3cv + c(v_old)`; `wbits ≤ 9 + ck + cv` | `put_wAll`, `put_wbits` |
| `remove` | `work ≤ 24 + 6ck + c(v_old)`; `wbits ≤ 4` | `remove_wAll`, `remove_wbits` |
| `get` | `obs ≤ 6 + ck + Σ cv` | `obs_get_le` |
| `keys` | `obs ≤ 3 + 3\|m\| + Σ ck` | `obs_keys_le` |
| all | `space_H ≤ 3·space_R`; `wit_H = 0` | `space_le`, `space_all` |

`w_H = c_w·w ≥ w`, so `cells_{w_H} ≤ cells_w` and each host bound is within 32 times `R_hash`'s matching charge. Without [Fix] 34 the `c(v_old)` term of `put` has no counterpart, which is T1.

Non-vacuity: `kmap_grade_ρ1_c0` (the same check at `c = 0` is false); `t1_old_fails_cMap` (the old reference fails at `c = 32`).

**χ = nc not proved** (row C-12.9-NC is ABSENT). [IA] It should go through with the same constants: under nc, non-honest `put`/`remove` are admitted invocations of `τ(o)`, so they are induced steps and keep the host map and `R_hash`'s map equal. `kinv`/`func_inv` (C44) give the needed invariant on every reachable state; the `trig`-count bound would need `HI` generalised to states where other principals hold facts.

**Faithfulness note.** F-016's `gradeCoop` checks only `obs_H` at observer events, but FS-12.9 bounds `space_H` after every event. `kmap_space_coop` closes this for `K_map`. Row C-12.9-WC should record it.

## 4. MC-T22(c): `K_slowfail` for all `N` [MC]

`K_slowfail` is encoded as `KSFT := { KMapT with σ₀ := σsf }`, where `σsf` is the state that `scriptSF` commits at `[7,8,9,10]` (`scriptSF_run`, by `decide`). `scriptSF` is `K_map`'s script with `code_remove`'s guard replaced by `γ = ¬(¬∃v Map($1,v) ∧ ¬ψ)` (§3.6, F-016's `gammaS`).

```
theorem slowfail_work_violation (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    induced KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar ∧
      ∃ e ∈ coopRecords RHash7 KSFT cw (ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1)
```

Ingredients:
- `gamma_ge`: if `$1` is absent from `Map`, then `E₀^u(γ) ≥ |D_Str|⁶`. Row (N) on `¬ψ` charges `E(ψ)`, and `ψ`'s six `∃` with the chain `x_j = x_j` enumerate `D_Str` at each level (`chain_ge`).
- `domS_gamma_len`: `|D_Str| ≥ N + 1` (the `N` keys and `$1`).
- `workH_rem_sf_ge`: the failing `remove`'s `work_H` includes step 5's charge of `γ`.
- `time_R(remove k*) = 1 + cells_w(k*)` (absent key).

`slowfail_large_N` instantiates the hypothesis as `N ≥ c·(2 + cells₁(k*))`. Instances: `slowfail_instance` (N = 1, c = 1, false). `slowfail_instance_kmap` runs the same S-run against `K_map` and it passes, so the violation comes from `γ`.

## 5. MC-T22(b): `K_junk` [MC mechanism; IA rest]

`junk_cost_all (u j S P js) : js.Nodup → (∀ s ∈ js, Junk(s) ∈ S) → js.length ≤ E₀^u(∀s. Junk(s) → s = s)`. This holds for every `J` and any state, and generalises F-016's `junk_cost_grows` (`J ≤ 6`). The theorem itself needs χ = nc, because junk is written by a non-honest principal, together with F-016 D2's one-key adversary. Neither is encoded (C-12.9-NC ABSENT). [IA] Given NcRuns: the adversary inserts `J` junk strings and the honest principal re-`put`s one key. Then `n` stays fixed while `work_H ≥ J`, and `time_R` is bounded, so every `g` fails.

## 6. FS-12 rows

| Row | Status after F-020 |
|---|---|
| S-RHASH | **CHANGE done**: `RHash7` ([Fix] 34), `RHash7_antitone` |
| C-12.3-W | least-`w` for `RHash7`: `wRep7_spec` |
| C-12.9-WC | coop: proved for `K_map` (`kmap_grade_coop`); observer `space_H` gap closed by `kmap_space_coop` |
| C-12.9-AM | **encoded** on coop runs: `gradeAMCoop`, `gradeAMCoop_prefix`; instances `t1_old_am_ok`, `t1_new_am_ok`, `t1_am_c0`. Reading: per prefix, invocation charges summed against summed right-hand sides with `g(n_k)`; observer calls summed separately; A6-w per step |
| C-12.12-DRV | **encoded**: `driverScript m = [register (replicate m [bool]) owner]` (`driverScript_zero`). Not wired into `coopRecords` (for `S_KV`, `m = 0`) |
| C-12.9-NC, C-12.9-EXCL, C-12.10, C-12.12-HR, -RET, -TR | still ABSENT |

## 7. Open

- MC-T22(a), (b) under χ = nc. Both need `NcRuns` (C-12.9-NC).
- MC-T16 (`K_blob`). It needs `K_blob`'s script and `ser`/`deser` in Lean.
- MC-T22 at general `g`: (a) is proved at `g ≡ 1`, which implies every `g ≥ 1`. (c) violates `work_H` at `g ≡ 1` only. Against a general `g = o(n⁶)` the same proof gives the violation once `c·g(N)·(2 + cells₁(k*)) < (N+1)⁶`; this is not stated in Lean.
