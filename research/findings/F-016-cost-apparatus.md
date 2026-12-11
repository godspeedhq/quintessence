# F-016: The C-4.5 cost apparatus (FS-12, MC-T16, MC-T22) in Lean: one definitional defect, the KV templates, and a Python cross-check

**Classification:** each claim is tagged **[MC]** (machine-checked in Lean 4.36 core, no `sorry`/`admit`/`axiom`/`native_decide`; `#print axioms` in `formal/lean/AuditCost.lean` shows only `propext`, `Quot.sound`, `Classical.choice`, or no axioms), **[MC-inst]** (machine-checked on a concrete instance only), **[Exp]** (evaluated with `#eval` or the Python prototype), **[IA]** (informal argument).
**Date:** 2026-12-11
**Inputs:** `foundations/candidates/C-4.5.md` (FS-1.4, FS-7, FS-11, FS-12, §3.1, §3.6, §4.0 part A rows C-12.*, S-KBLOB, S-KJUNK, S-RHASH, part B rows B-T16, B-T22), F-005, F-008, F-012, F-013, `experiments/cost-model/` (read only; nothing there was modified), Model-C4.4 (`formal/lean/Quintessence/C44/`, `C43/Logic.lean` for the E₀ table). Sealed material was not read.

## Summary

| # | Result | Class |
|---|---|---|
| 1 | The FS-12 apparatus (S-runs, `\|ρ\|_bits`, annotated references, `T_R`, `w_ρ`, `w_H`, `work_H`, `wbits_H`, `space_H`, `wit_H`, `obs_H`, FS-12.9 wc inequalities, coop host runs and induced runs) is encoded on top of Model-C4.4's `invoke L0` and the unchanged C43 E₀ table | Def |
| 2 | **D1 (blocking): FS-12.3's `w_ρ` is not always defined.** `w_ρ` is defined from `T_R(ρ)`, and `R` "runs with `w = w_ρ`", so for `R_hash` (whose charges use `cells_w`) the clause is a fixed-point equation. For the one-step run `put(k, v)`, `\|k\| = 7`, `\|v\| = 923` bytes, it has **no solution** (`wrho_undefined`). Every FS-12.9 inequality, hence MC-T16 and MC-T22, is undefined on such runs | MC |
| 3 | Repair of D1: `w_ρ :=` the least `w ≥ 1` with `2 + \|ρ\|_bits + T_R^{(w)}(ρ) ≤ 2^w`. Well defined for every reference whose time is antitone in `w` (`wRep_spec`); `R_hash` is antitone (`RHash_antitone`). Where the original fixed point exists it is unique (`wRhoSpec_unique`) | MC |
| 4 | Part-A row C-12.1-RAM's signature `exec : SRun → List StepCharge` cannot express `R_hash` (no `w`); `RefModel.exec` must take `w` | MC (by D1) |
| 5 | MC-T22(a) (`K_map`, grade 1): **true on every run evaluated**; machine-checked on a run with every operation and observer, an overwrite and a failed `remove`, at `c = 12` (`kmap_grade_ρ1`). The symbolic theorem (all nc host runs) is **not** proved | MC-inst; Exp |
| 6 | MC-T22(c) (`K_slowfail`): the failing guard's charge is `≥ (2N+1)⁶` at `N = 1` against `time_R = 2` (`slow_cost_N1`). Mechanism confirmed; family not proved | MC-inst |
| 7 | MC-T22(b) (`K_junk`, nc): the statement is true by an argument the spec does not give. **D2 (editorial):** the adversary §3.6/MC-T22(b) describes ("`n` grows by one per step") does not refute `g` growing faster than `2^n`; an adversary that re-puts one key (so `n` stays fixed) does. Guard charge grows with `\|Junk\|` at fixed map (`junk_cost_grows`) | IA; MC-inst |
| 8 | MC-T16 (`K_blob`): b1 and b2′ are true by hand once D1 is repaired. Not encoded (`K_blob`'s script, `ser`/`deser` not in Lean) | IA |
| 9 | Smaller gaps: D3 (`size` sums over value occurrences or distinct values?), D4 (`w_ρ` vs `w_{ρ̂}` under χ = nc), D5 (FS-12.9 quantifies over honest events that may have no induced step), D6 (`R_hash` gives no `wlive` for observers), D7 (whether the steps 2–4 lump is charged when step 2 fails), D8 (`F_t` in `space_H`: pre- or post-state) | Def |
| 10 | Python cross-check: per-operation host cost is independent of `n` in both the Lean charges and the F-005 prototype (agreement in shape). Units do not match (cells vs probes), and the prototype's KV reference is not `R_hash` (probes grow with chain length, doubling is amortised, strings are one word). No numeric agreement is claimed | Exp |

---

## 1. Files and imports

New files only (no existing file edited; `Quintessence.lean` and `Audit.lean` untouched):

| File | Content |
|---|---|
| `formal/lean/Quintessence/C45Cost/Defs.lean` | FS-12.2–12.6, 12.9 definitions; `clog2_le_iff`, `wRep_spec`, `wRhoSpec_unique` |
| `formal/lean/Quintessence/C45Cost/RHash.lean` | §3.6 `R_hash`; `RHash_antitone`; **D1** `wrho_undefined`, `wrho_jump`, `wRep_ρBad` |
| `formal/lean/Quintessence/C45Cost/KMap.lean` | χ = coop host runs, `induced`, `coopRecords`, `gradeCoop`; `K_map` (`KMapT`); `kmap_grade_ρ1`, `kmap_work_ρ1` |
| `formal/lean/Quintessence/C45Cost/Slowfail.lean` | `K_slowfail`'s `γ` and `K_junk`'s `putJ` guard: `slow_cost_N1`, `junk_cost_grows` |
| `formal/lean/AuditCost.lean` | `#print axioms` for every theorem above |

Import lines:

```
-- Defs.lean
import Quintessence.C44.Model
import Quintessence.C43.Phase2.Specs
import Quintessence.C43.Dependence
-- RHash.lean
import Quintessence.C45Cost.Defs
-- KMap.lean
import Quintessence.C45Cost.RHash
import Quintessence.C44.Accommodation.KMapInvoke
-- Slowfail.lean
import Quintessence.C45Cost.KMap
-- AuditCost.lean
import Quintessence.C45Cost.Defs
import Quintessence.C45Cost.RHash
import Quintessence.C45Cost.KMap
import Quintessence.C45Cost.Slowfail
```

Build: `lake build Quintessence.C45Cost.Slowfail` (builds all four), then `lake env lean AuditCost.lean`.

## 2. Definitions (faithfulness to part A)

| Part-A row | Lean | Reading |
|---|---|---|
| C-12.2-RUN | `ERef` (`ret t path`, `init e`, `fresh k`), `SArg`, `SStep`, `SRun` | as FS-12.2. `SRun.wf` (path validity) not encoded: S_KV has no entities |
| C-12.3-BITS | `cArg`, `stepBits`, `bitsRun` | exactly `64·Σ_t (2 + Σ_a c(a))` |
| C-12.1-RAM, C-12.5 | `StepCharge` (`time`, `wlive`, `space`, `absSize`), `RefModel.exec : Nat → SRun → List StepCharge` | **indexed by `w`** (forced by `R_hash`; see D1) |
| C-12.3-W | `TR R ρ w`, `Xw`, `WRhoSpec` (FS-12.3 as written: `w = clog2 (2 + bits + T_R^{(w)})`), `wRep` (repair), `wH cw w = cw·w` | `clog2` is C43.P2's |
| C-12.4 | `kvSize`, `kvSizeF`; `prefMax`; `n = min(n^H, n^R)` inside `coopRecords` | S_KV only (no entities); value occurrences summed (D3) |
| C-12.6-EXEC, -WORK | `guardsRun` (step 5 up to and including the first false guard), `workH u utv σ p o args w zf` | follows `invoke`'s step order exactly, charging each executed step per FS-12.6; steps 2–4 lump charged once step 2 runs (D7); `Δ` deduplicated; step 9 drops granted guards iff `utv` |
| C-12.6-WBITS | `wbitsH` | `Σ_{Δ⁺} cells + Σ_Δ 2^arity + \|Z\|` on `ok`, else 0 |
| C-12.6-SPACE | `spaceH u VK F` | over the post-state (D8) |
| C-12.6-WIT | `witH = wCellsU u w` | witness as a set, width `u` |
| C-12.6-OBS | `obsH u q d S P = costQU u q S P + d.charge u (.rel (evalQ q S P))` | C43.P2 `Dec.charge` (FS-11.2 table) |
| C-12.9-WC | `WCInv`, `WCObs`, `A6w`; `gradeCoop` (Bool) with `gradeCoop_sound` | five inequalities, written as in FS-12.9 |
| C-12.9-COOP, C-12.12-IND | `CoopT`, `coopStep`, `coopStates`, `induced`, `coopRecords` | coop runs for templates whose `rz` returns `(o, ā)` on every admitted honest invocation of `τ(o)` (true of all four §3.6 templates). The driver commit is omitted: for S_KV, `m = 0` and it changes no charge |
| S-RHASH | `RHash` (`rhStep`, `rhExec`) | the §3.6 equations, with `wlive := 0` on observers (D6) |
| E₀ (C-12.7-*) | `costU`, `costQU` from `C43/Logic.lean`, unchanged | |

**Not encoded:** C-12.9-AM, C-12.9-NC (`NcRuns`), C-12.9-UTV beyond the `utv` flag, C-12.10 (`AccG`), C-12.12-HR (general events by other principals), -DRV, -RET, -TR (entity translation), `K_blob`, `K_junk` and `K_slowfail` as templates (only their guards).

## 3. D1: `w_ρ` is circular and can be undefined [MC]

FS-12.3: "`w_ρ := ⌈log₂(2 + |ρ|_bits + T_R(ρ))⌉` … R runs with `w = w_ρ`". §3.6 `R_hash`: "`put(k, v)`: `time = 1 + cells_w(k) + cells_w(v)`, where `w = w_ρ`". So `T_R(ρ)` depends on `w_ρ`, and `w_ρ` must solve `w = f(w) := clog2(2 + |ρ|_bits + T_R^{(w)}(ρ))`. Since `f` does not increase with `w`, it can jump over the diagonal.

`ρ_bad = [put(k, v)]` with `|k| = 7`, `|v| = 923` bytes: `|ρ|_bits = 64·(2 + 1 + 116) = 7616`, `T^{(w)} = 3 + ⌊56/w⌋ + ⌊7384/w⌋`.
- `w = 13`: `2 + 7616 + 575 = 8193 > 2¹³`, so `f(13) = 14`.
- `w = 14`: `2 + 7616 + 534 = 8152 ≤ 2¹³`, so `f(14) = 13`.

Lean: `wrho_jump` (the two values), **`wrho_undefined : ¬ ∃ w, WRhoSpec RHash ρBad w`** (all `w`, using `Nat.div_le_div_left` and `clog2_le_iff`).

**Consequence.** `w_H = c_w·w_ρ` and every `cells_{w_H}` charge are undefined on `ρ_bad`, and so is every FS-12.9 inequality on any run with `ρ_bad`'s numbers. MC-T16 (b1, b2′) and MC-T22 (a–c) quantify over such runs (MC-T22(a) "every honest event", (c) "the run of N `put`s" for every large N, with no constraint on string lengths), so they are ill-posed as written. Runs like `ρ_bad` are not rare: any run whose `2 + bits + T^{(w)}` crosses `2^w` between consecutive `w` will do.

**Minimal repair (one clause, FS-12.3):**

> `w_ρ :=` the least `w ≥ 1` such that `2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`, where `T_R^{(w)}(ρ)` is R's total expected time on ρ with word size `w`. R runs with `w = w_ρ`.

- `wRep_spec` [MC]: for every reference whose total time does not increase with `w` (`Antitone`), `wRep` exists, satisfies the bound, and is least.
- `RHash_antitone` [MC].
- `wRep_ρBad = 14` [MC].
- `wRhoSpec_unique` [MC]: where the original fixed point exists (antitone R), it is unique. It is then the least `w` with `X(w) ≤ 2^w` and `X(w−1) > 2^{w−1}`, so it equals the repaired value. The repair changes nothing where the original was defined.

For references that are not antitone in `w`, the repair also needs `T_R^{(w)} = o(2^w)`. Annotated references should be required to satisfy this ([IA]: every RAM program's expected time is non-increasing in `w` up to constants, and `R_hash` is exactly antitone).

**Part-A edits:** C-12.1-RAM should read `exec : ℕ → SRun → List StepCharge` (word size first). C-12.3-W's `wRho_spec` should read "least `w ≥ 1` with `Xw ≤ 2^w`".

## 4. Statuses of MC-T16 and MC-T22

| Target | Status | Lean / argument |
|---|---|---|
| MC-T16(a) definitions | **partial** | §2. Missing: AM, NC, `induced` for general host runs, entity translation |
| MC-T16(b1) `K_blob` violates A6-w | **true (after D1 repair), not encoded** [IA] | `wit_H = cells_{w_H}(ser) ≥ 8·\|ser\|/w_H`, with `\|ser\| ≥ 8N` after N distinct-key puts. RHS is `c·(cells(ā) + wlive_R + 1)`, constant for fixed-size keys and values. `w_H = c_w·w_ρ = Θ(c_w·log N)`, so `wit_H = Ω(N/(c_w log N))` exceeds the RHS for large N, for every `c`, `c_w` |
| MC-T16(b2′) `wbits` | **true (after D1), not encoded** [IA] | `wbits_H ≥ cells_{w_H}(Blob(ser)) = Θ(N/(c_w log N))`, against `c·g(n)·(wlive_R + 1)` with `n = Θ(N)`. Violated eventually iff `g(n)·log n/n → 0` along the run, as stated. L-47 is consistent |
| MC-T22(a) `K_map` grade 1, nc | **holds on every run evaluated; symbolic proof open** | `kmap_grade_ρ1` [MC-inst] (`c = 12`, `c_w = 1`, `g ≡ 1`, coop run with put, overwrite, failed and successful remove, get, keys); `kmap_work_ρ1` gives the exact charges. Hand closed form [IA]: `E₀(T_KV) = 4 + \|Δ⁺\| + Σ_{(k,v) ∈ Δ⁺} (1 + cells(k) + m_k + Σ_{v′} (2 + min(cells v, cells v′)))`, with `m_k ≤ 1` under `Inv_KV`, so `work_H(put) = O(1 + cells(k) + cells(v))`, independent of `n`. **[Exp]** work/(time+1) on runs of up to 30 distinct puts with values up to 2000 bytes stays in 2–8 (§5) |
| MC-T22(b) `K_junk` | coop: **true** [IA] (`W_K ≡ ∅`, so `Junk = ∅`, and the guard's domain has no strings). nc: **true** [IA], with **D2** | `junk_cost_grows` [MC-inst] |
| MC-T22(c) `K_slowfail` | **true for grade 1 (after D1)** [IA]; instance [MC-inst] | `slow_cost_N1`: `γ` false, `E₀^{64}(γ) ≥ 3⁶` on a one-entry map. Row (C) charges `E(¬ψ)` once; (A2)'s third case enumerates `D_Str` per conjunct, so `≥ \|D_Str\|⁶ ≥ (N+1)⁶` |

**D2 (MC-T22(b), editorial).** The text "an adversary's `put`s … double `Junk` while `n` grows by one per step" refutes `work_H ≤ c·g(n)·(…)` only for `g(n) = o(2^n)`. That is because `|Junk|` is at most about `3^s` after `s` steps, and `n ≥ s`. The theorem says "for every `g`". It is still true: let the adversary re-`putJ` a **single key** with maximal witnesses. Then `α` (and `n^H`, `n^R`) stay fixed while `‖F|Junk‖` roughly doubles per step, and the honest `put`'s guard charge is at least `|F|Junk|` (row (N) enumerates `D_Str ⊇ Junk`; `junk_cost_grows`). **Repair:** replace "while `n` grows by one per step" with "re-putting one key, so that `n` is constant".

## 5. Python cross-check [Exp]

The F-005 prototype (`experiments/cost-model/`, run read-only from a scratch script) charges **probes and words** for C-3-style hand-compiled plans. It does not charge E₀-steps in `w_H` cells. Its `RefKV` is a chained hash table with doubling, not `R_hash`. So only shape is compared.

Same run (`put a x; put bb yyyy; put a zz; remove c` (absent); `remove a; get bb; put c v`):

| op | Lean `work_H` / `obs_H` | Lean `R_hash` time | Py host probes (no count witness) | Py ref probes | Py ref words |
|---|---|---|---|---|---|
| put a x | 30 | 3 | 4 | 1 | 5 |
| put bb yyyy | 41 | 6 | 4 | 1 | 5 |
| put a zz (overwrite) | 42 | 4 | 5 | 2 | 1 |
| remove c (absent) | 6 | 2 | 1 | 1 | 0 |
| remove a | 25 | 4 | 5 | 2 | 2 |
| get bb | 11 | 6 | 2 | 2 | 0 |
| put c v | 30 | 3 | 4 | 1 | 5 |

(`keys` is in the Lean run with `obs_H = 8`, `time = 3`. The prototype has no `keys`.)

Scaling (last `put` of N distinct-key puts):
- Lean `(work, time)`: (35, 4) at N = 5 and (38, 5) at N = 30. With 200-byte values: (338, 105). With 2000-byte values (N = 5, `w = 17`): (2853, 944). A failed `remove` with a 105-byte key: (158, 78).
- Python host probes: 4 at N = 5, 30 and 1000. Python reference probes 1 → 4, from chain length.

**Agreements.**
- Host per-operation cost is flat in `n` in both, as F-005 E1 reported.
- The overwriting `put` and the successful `remove` cost more than a fresh `put` / failed `remove` in both.
- The failed `remove` is the cheapest host operation in both.

**Discrepancies.**
- (i) Units: Lean charges grow with string length (cells). The prototype treats a string as one word.
- (ii) Ratios: the Lean host/reference ratio is about 2–10 in E₀-steps against the prototype's 2–4 in probes. The E₀ table charges constant-size overheads (each `∃`, `¬`, `1 +` per row) that the prototype's plans do not.
- (iii) The prototype's reference charges grow with chain length and include amortised doubling. `R_hash`'s exact charges have neither, so the prototype is not a realisation of `R_hash` within the per-step constant factors §3.6's obligation needs (doubling is amortised, not worst case).

None of these is a defect of FS-12. (iii) bears on row S-RHASH's obligation `rhash_realisable` under μ = wc: a doubling hash table meets `R_hash` only amortised. That is an open point for the reviewer, not a disproof (de-amortised hashing exists).

## 6. What remains

1. Apply the D1 repair (FS-12.3, rows C-12.1-RAM and C-12.3-W) and the D2 text edit. Decide D3–D8, each one sentence.
2. Symbolic MC-T22(a): closed forms of `costU 64 (TKVM m)` and of the `qDl`, `qIn`, `Q_get`, `Q_keys` query costs on every `KF`-state (as F-013's `invoke_put` does for results). Then the nc-run induction over `Acc.kinv`/`func_inv`.
3. `K_blob` (with `ser`/`deser` and the script's `slots_disjoint`), `K_junk` and `K_slowfail` as templates. Then MC-T16 (b1, b2′) and MC-T22 (b, c) as families (for every `c`, `c_w`, `g`), using the D1-repaired `w_ρ` and the bound `wRep ≤ clog2(2 + bits + T^{(1)})`.
4. C-12.9-AM, -NC, -UTV, C-12.10, C-12.12-HR/-DRV/-RET/-TR in general form.
5. Row S-RHASH: state whether `R_hash`'s realisability obligation is worst case (needs de-amortised hashing) or amortised.
