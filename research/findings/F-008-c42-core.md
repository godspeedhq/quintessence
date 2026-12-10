# F-008: Machine-checking C-4.2's core targets (phase 1 of 2)

**Status:** Finding (phase 1, core). Lean 4.36 core, no Mathlib, no `sorry`, `admit` or custom `axiom`.
**Code:** `formal/lean/Quintessence/C42/` (15 files), imported from `formal/lean/Quintessence.lean`.
Axioms are audited in `formal/lean/Audit.lean` (62 new lines). Every audited C42 theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, or on a subset of them. The checks use kernel `rfl`/`decide`; there is no `native_decide`.
**Subject:** `foundations/candidates/C-4.2.md`: FS-1 to FS-9, FS-12.7, §4.0 (faithfulness table) and §4.1 (core targets).
**Records:** `formal/lean/Quintessence/C4/` and `C41/` are unchanged.
**Date:** 2026-12-10.

## Verdict

Most blocking core targets of §4.1 are machine-checked on Model-C4.2. The exceptions are MC-T2b(a), MC-T2c, MC-T14′(d) and the meta-commit half of MC-T2b(b′, c). With C-4.2's set-valued step 9 and its unique-or-undefined reading, **MC-T6′ (FS-9.2) holds for any states**, reachable or not. F-007's tie and fuel pairs now agree. F-007 needed three extra reachability hypotheses; C-4.2 needs none.

New negative result: **MC-T2b(a) read "for every state" is false.** The Lean counterexample is `Cex.choice_dependence_unreachable`. Minimal repairs are given in §3.

## 1. Status of every core §4.1 target

| Target | Status | Lean names (namespace `Quintessence.C42`) |
|---|---|---|
| MC-T1 Inv-META | **proved** | `MetaInv_reachable`, `good_reachable` |
| MC-T1 Inv-TYPE | **proved** (L₀) | `inv_type` (= `typed_reachable` + `L0_qsound`) |
| MC-T2 Inv-ID, ENT, UNIQ, FRESH, NOABA, NORES | **proved** | `inv_id`, `inv_ent`, `inv_uniq`, `inv_fresh_invoke`, `inv_fresh_meta`, `minted_not_in_state`, `never_reminted`, `no_resurrection` |
| MC-T2 F-006 runs | **checked** | `Cex.inv_id_attack_blocked`, `Cex.nores_attack_blocked`, `Cex.nores_code_constant_blocked` |
| MC-T2b(a) ζ-bijection, every state | **not proved; false as stated** | counterexample `Cex.choice_dependence_unreachable` (§3) |
| MC-T2b(b′) set-extensionality | **proved for invocations, any states**; meta-commits not proved | `invoke_setext` |
| MC-T2b(c) corollary | **proved for invocations** | `same_state_same_result` |
| MC-T2c equivariance | **not proved** (statement recorded as `CoreEquivariant`); tie check **done** | `Cex.tie_equivariant` (π = (9 10) maps `tie1` to `tie2`; both labels `veto(∅, {9,10})`) |
| MC-T3 Inv-SEAL, Inv-FROZEN | **proved** | `inv_seal`, `inv_frozen`, `frozen_writer_set_fixed` |
| MC-T4(a–d) | **proved** | `locality`, `query_locality`, `set_extensionality`, `set_extensionalityQ`, `eval_congr`, `evalQ_congr` (from `eval_cost_inv`, `evalQ_costQ_inv` at π = id) |
| MC-T5(a) frame | **proved, for any two states** (stronger) | `frame` |
| MC-T5(b) Inv-STATE | **proved** (L₀) | `inv_state` |
| MC-T5(c) | **checked**: F-006 `inv_state_false` gives `veto(∅,{9})`. F-004's `domain_dependence_breaks_frame` cannot be built, because `frame` holds for any two states | `Cex.inv_state_attack_blocked`, `frame` |
| MC-T6′ FS-9.2, any states | **proved** (L₀) | `outcome_dependence` (with `DepHyp` = (a)–(g)) |
| MC-T6′ checks (i)–(iii) | **checked** | `Cex.dep_pair_agrees`, `Cex.tie_agrees`, `Cex.fuel_agrees` |
| MC-T7 sovereignty, every state | **proved** | `sovereignty`, `sovereignty_reachable`, `no_orphaned_veto` |
| MC-T8′(a) Inv-CONSENT (`scope ⊆ H`) | **proved** | `inv_consent` |
| MC-T8′(b) verdict dependence | **proved** (any logic with `Local`; L₀ has it) | `foreign_verdict_dependence`, `L0_local` |
| MC-T8′(e) Q1 runs; Z5 | **checked** | `Cex.q1_blocked`. Z5 cannot be expressed: `MetaOp.grant` has no `C` |
| MC-T8′(f) frozen non-interference | **proved**; the A0(v) corollary waits for the phase-2 F21 definitions | `frozen_noninterference` |
| MC-T9′ | **proved** | `removal_admitted`, `removal_by_grantor`, `no_store_wide_brick` |
| MC-T10a′ | **proved** | `eval_generic`, `evalQ_generic` |
| MC-T14′(a) | **proved** | as MC-T4 and MC-T10a′ |
| MC-T14′(b) | **proved**, every state | `fuel_respected` |
| MC-T14′(c) | **proved**, every state | `fuel_exhaustion`, `invoke_step9` |
| MC-T14′(d) | **not proved** (it depends on MC-T2b(a)) | — |
| MC-T14′(e) totality + TC check | **proved/checked**. `costE` is a total Lean function, accepted by the kernel's structural or well-founded recursion. `E₀^{64}(¬∃u∃l.[TC_{x,y} Edge^post(x,l,y)](u,u)) = 57` on a 3-vertex path, and `84` with a third edge. The cycle sanity check is `Cex.tc_cycle_check` | `cost`, `costU`, `Cex.tc_cost_check` |
| MC-T21(a), (b), (c) | **proved/checked** | `state_grant_requires_stateC`, `Cex.z4_blocked`, `inv_state_holds` |

### How the proved statements differ from §4.1

- **MC-T6′.** (a) is the assumption `findOp σᵢ.F o = some code` in both states. The owner `p_o` is not compared, which makes the theorem stronger. (b)–(f) are stated as membership equivalences, which is the set reading. (g) is weakened: each choice `zf e` is in `Alloc₁` iff it is in `Alloc₂`. Conclusions:
  - `LabelEquiv` (same label; payloads equal as sets; on success the same `Z` and `outs`);
  - `Δ⁻` and `Δ⁺` equal as sets;
  - step-9 `E₀^{64}` charges equal for every guard of `𝒢_W`;
  - step-5 guard charges equal.

  Charge equality for the `N`/`Dl`/`In`/`Out` query costs follows from `evalQ_congr` but is not packaged as a conjunct.
- **MC-T6′, MC-T5(b) and MC-T2b(b′)** are proved for the core running L₀ (`L0`), not for an arbitrary logic. The core definitions themselves are generic in `Logic`.
- **Inv-ENT** is proved in a slightly stronger state form: the Ident is not the subject of any fact.

## 2. Model choices to review (Model-C4.2)

- **E1 (TC "bare").** In the FS-12.7 TC row, "bare" is read as *distinct unbound variables*. TC step 1 enumerates `U_φ \ (x̄ ∪ ȳ)` as the IFP row does. `costQ` sums over `Enum(x̄ \ fv φ)`.
- The cells of `⊥` count as 1. Variables with no binder sort are never enumerated.
- **C13.** The installation check evaluates every guard installed in the commit, including one installed and then removed in the same commit. FS-6 reads "the guards installed by this commit"; R5 should confirm.
- **F9.** `codeOK` checks index ranges, the minting rule, mint arity, distinct keys and output sorts against `REL` sorts (`progOK`/`progOKQ`). It does **not** sort-check atoms. No core theorem needs that check. It is recorded as a deviation.
- **MC-T8′(e).** `Map` is unary (`Map^ins(k)`). The binary `Map(k, v)` of R4 changes nothing in the MO5 argument.

## 3. MC-T2b(a) is false "for every state"

In `Cex.choice_dependence_unreachable`, σC has `REF(12)` with `12 ∉ Alloc`, so Inv-ID fails. Program 10 mints one Ident. Both choices `z = 12` and `z = 13` are admissible (outside `Alloc`), but the outcomes differ:

- with `z = 12`, the insert is absorbed;
- with `z = 13`, it adds a fact.

The post-states hold 1 and 2 `REF` facts. A renaming preserves that count, so no ζ relates them.

**Minimal repairs** (either one suffices):
- (i) define admissible choices as fresh for `Alloc ∪ live(F)`;
- (ii) restrict MC-T2b(a) to states satisfying Inv-ID. Every reachable state does (`inv_id`).

In both cases MC-T2b(a) follows from MC-T2c: π = the transposition ζ, which fixes σ. MC-T2c itself is not affected. Renaming the state moves the pre-existing `REF(12)` as well.

## 4. Faithfulness table (core rows; Model-C4.2)

| # | Lean definition (C42) | Status | Obligation / note |
|---|---|---|---|
| F1 | `REL…NAME`, `SELF`, `genesisIds` | matches | — |
| F2 | `Str := List UInt8`, `Val.str` | **matches** | — |
| F3 | `cellsV`, `cellsT`, `wCells`, `rdCells` | matches | — |
| F4 | `State.F : List Fact` | accepted encoding | MC-T4(d) proved. MC-T2b(b′) proved for invocations; meta-commits open |
| F5 | `Fact.idents`, `live`, `liveRd` | matches (`grant` has no `C`) | — |
| F6 | `uniq?`; `relOf`/`opOf`/`guardOf`/`grantOf`; `owns`, `hasMode`, `sortsOf`, `findOp`, `fuel` | **matches** (dedup singleton, else undefined) | `uniq?_congr` (set-invariance) |
| F7 | `Fact.guard c p g code`, `Fact.grant g a b H kind b0 b1 rev` | **matches** | — |
| F8 | `evalD`, `dom`, `mvals`, `numBound`, `witRel` (out of range ↦ ∅) | matches | — |
| F9 | `codeOK`, `progOK`, `progOKQ` | **deviates (atom sorts only)** | No theorem uses it (§2) |
| F10 | `costE`, `costU`, `cost`, `costQU` (FS-12.7 incl. TC step 1, `costQ` Enum) | **matches** (reading E1) | MC-T14′(e) checked |
| F11 | `codeOK` (distinct `Dl`/`In` keys, keys ∈ W, out sorts) | matches | — |
| F12 | `metaCommit`, `admissibleM`; minted Idents carried in `MetaOp` (C12) | accepted encoding | **Obligation open:** a lemma that the substituted batch equals FS-6's placeholder resolution |
| F13 | `applyOp .installGuard`, `guardAuth` (`scope ⊆ H`) | **matches** | `inv_consent` |
| F14 | `applyOp .grant` (`H ≠ ∅`, no `C`) | **matches** | `Cex.q1_blocked` |
| F15 | `installFails`, `MRes.install (C : List Nat)` (dedup set) | **matches** | — |
| F16 | `applyOp .unseal`, `.unname` | matches | — |
| F17 | `invoke` steps 1–8; `deltaFacts` keeps keys in `W ∩ Rd` | **matches** | — |
| F18 | `trig`, `budgetHit`, `violHit`, `vetoB`, `vetoV`, `Res.veto B V` | **matches** | — |
| F19 | `ResEquiv`, `LabelEquiv`, `MResEquiv` (incl. `veto`, `install`) | accepted encoding | Theorems compare with these |
| F20 | `Res.inadmissible`, `MRes.inadmissible`, `Step` | matches | — |
| F21–F23 | — | absent | phase 2 |

## 5. Open (blocking) after phase 1

1. MC-T2c and MC-T2b(a) (under repair (i) or (ii)), with MC-T14′(d) following from them. `Equivariance.lean` holds `Code.ren`, `Fact.ren`, `State.ren`, `Res.ren` and the statement `CoreEquivariant`. Invocation equivariance needs LogicInv's `PRel`/`SRel` lifted through `invoke`. Meta-commit equivariance needs the same through `applyOps`.
2. MC-T2b(b′) and (c) for meta-commits: set-invariance of `applyOp` and `codeOK` under `SetEq` working states.
3. The F12 placeholder lemma (C12).
4. The A0(v) corollary of MC-T8′(f), which needs the phase-2 F21 definitions.

## Correction (2026-12-10, found by the C-4.3 spec editor, item N2)

`fuel_exhaustion` and `invoke_step9` are **vacuous as stated**. Their
conclusion `∃ F′, …` is satisfied by choosing `F′ := σ.F`, so these theorems
give no evidence for MC-T14′(c). The Lean proofs are valid, but the statements
are weaker than intended. MC-T14′(c) must be treated as **not machine-checked**
until it is restated (C-4.3 pins `F′` to the step-7 post-state) and re-proved.
This is exactly the kind of defect that the "Lean statement matches §4" column
in the C-4.3 faithfulness table exists to catch.
