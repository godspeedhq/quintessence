# F-021: MC-T24 on Model-C4.5, and the three F-018 divergences corrected

Status: **Machine-checked** (Lean 4.36 core; no `sorry`, `admit`, `axiom`, `native_decide`).
Scope: (1) port MC-T24 (`S_TR`, ordered tree, F-015 `C44.AccTR.acc_tr`) to Model-C4.5, as
F-017 did for MC-T23/MC-T20; (2) for each FALSE row of F-018 (C-4.3-TC, C-11.2-OUT
`nest_map`/`nest_set`, C-11.2-FORB), a corrected definition, the row's faithfulness lemma
proved for it, and a transfer to the accommodation results `acc_kv_kmap5`, `acc_tb5`,
`acc_gr5`, `acc_tr5`.

## Files (new only)

| File | Content |
|---|---|
| `formal/lean/Quintessence/C48/PortTR.lean` | `acc_tr5`, `acc_tr_hist5`, `accK_tr`, `accRK_tr5`, `tr_nonvacuous5` |
| `formal/lean/Quintessence/C48/VectorsTR.lean` | `ktr_tauInj`, `ktr_inpStructural`, `ktr_wkMatches`, `ktr_qHeads`, `ktr_slotsDisjoint`, `tmpl_vectors_tr` |
| `formal/lean/Quintessence/C48/TC.lean` | `tcReachC`, `tcReachC_iff`, `evalDC`/`evalC`/`evalQC`/`L0C`, `safe`, agreement lemmas, `Cex.*` |
| `formal/lean/Quintessence/C48/TCTransfer.lean` | `TmplTCAgree`, `kmap_/ktb_/kgr_/ktr_tcAgree`, `ktr_uses_tc`, `gCyc_proviso` |
| `formal/lean/Quintessence/C48/Nest.lean` | `NOut`, `OutEqC`, `runDC`/`runQC`/`runOC`, `nestMapC_spec`, `nestSetC_spec`, setext, `AccRKC`, `accRKC_iff`, `acc_nest_corrected` |
| `formal/lean/Quintessence/C48/AllocFree.lean` | `TmplV`, `toTmpl`, `tmplV_forb`, `allocFree_iff_view`, `AccRV`, `acc_view_corrected`, `not_acc_clV` |
| `formal/lean/AuditC48.lean` | `#print axioms` for all 127 declarations |

All names are in `Quintessence.C48` (counterexamples/vectors in `Quintessence.C48.Cex`).
Imports to add to `Quintessence.lean`: `Quintessence.C48.PortTR`, `.VectorsTR`, `.TC`,
`.TCTransfer`, `.Nest`, `.AllocFree`.

Axiom audit (`lake env lean AuditC48.lean`): 127 declarations; 62
`[propext, Classical.choice, Quot.sound]`, 21 `[propext, Quot.sound]`, 31 `[propext]`,
13 none. No `sorryAx`.

## 1. MC-T24 on Model-C4.5

F-015's `acc_tr` proof inspects no `install` payload and no meta-commit response, so the
F-017 route applies unchanged: `acc_tr5 := accR_mrun5_iff.2 (accR_frozen_iff.2 acc_tr)`,
`acc_tr_hist5 := accHR_frozen_iff.2 acc_tr_hist` (frozen, strictly transparent, strict,
Γ = σ_g). `accK_tr` restates F-015's body for the template `K_tr`; `accRK_tr5` is its
Model-C4.5 form. `tr_nonvacuous5`: `AdmAlloc Alloc0`; for every admissible allocator the
script instantiates under `mrun5`, a `KReachR mrun5` run by principal 2 makes a fresh `x`
the first child of the root, and `deleteLeaf(root)` fails with `isRoot`.
`tmpl_vectors_tr` bundles `accRK_tr5` with `TauInj` (τ injective via `gd_ne`),
`InpStructural`, `WKMatches` (`W_K ≡ ∅`), `QHeads` and `slotsDisjoint` (keys 1000–1002).

## 2. Divergence 1: C-4.3-TC (start tuple)

**Correction.** `tcReachC cands edge s := if s ∈ cands then tcReach cands edge s else []`;
`evalDC` is `evalD` with this TC clause only; `L0C := { L0 with eval := evalC, evalQ := evalQC }`
(cost unchanged: `L0C_cost`).

**Faithfulness.** `tcReachC_iff : tcReachC_iff_stmt` — F-018's clause `tcReach_iff_stmt`
verbatim with `tcReachC` (path `ā₀ = s, …, ā_k = b`, `k ≥ 1`, every `āᵢ ∈ cands`, consecutive
edges). `Cex.tc_repaired : ¬ tcReach_iff_stmt ∧ tcReachC_iff_stmt`. Non-vacuity: F-018's
`[TC](⊥, 5)` and `[TC](len("ab"), 5)` are `true` under `eval` and `false` under `evalC`
(`Cex.tcC_start_bot`, `Cex.tcC_start_outside_D`); `[TC](5, 5)` stays `true`
(`Cex.tcC_start_inside`).

**Agreement.** `evalDC_eq_of_safe`: if every TC has a TC-free body and every start term is a
variable bound at the TC's sort or a `$j` of that sort (`safe`), `evalDC = evalD`. Sentence
forms: `evalC_eq_of_safe` (code guards: arguments matching the code's `Asig`, no `Num`
sort), `evalC_eq_of_safe0` (no `$j` starts: all parameters), `evalC_eq_of_tcFree`,
`evalQC_eq_of_tcFree`. `Cex.safe_rejects`: `safe` rejects F-018's formulas.

**Transfer (template level).** `TmplTCAgree K ops` := every code guard (on `Asig`-matching
arguments), code query and installed constraint of the resolved batch `ops`, every renamed
observer query `Q_q[θ]` (A4), every invariant of `S` (`Σ_S`) and every η-renamed invariant
(T2) has the same verdict/answer under `L0C` and `L0`, on every structure and parameter
tuple. Proved for all allocator choices: `kmap_tcAgree` (`opsK`), `ktb_tcAgree` (`opsTB`),
`kgr_tcAgree` (`opsG`), `ktr_tcAgree` (`opsTR`). `K_map`, `K_tb`, `K_gr` contain no TC.
`K_tr` does (`ktr_uses_tc`): `Inv_TR(8)` (start = a variable bound at `Ident`) and `move`'s
`cycle` guard `gCyc` (start = `$1`, `Ident` by `Asig = [Ident, Ident, Int]`); both are `safe`.

**Finding (proviso, not a defect of MC-T24).** `gCyc_proviso`: on arguments violating `Asig`
(`$1 = 2 : Int`) over an ill-typed `Child` row `(7, 0, 2)`, `eval gCyc = false` but
`evalC gCyc = true`. So `K_tr`'s `cycle` guard agrees only on `Asig`-matching arguments;
`invoke` checks `wellShaped` (FS-7 step 2, `sortsMatch code.Asig args`) before any guard
(step 5), so every guard evaluation the machine performs is in the agreeing case.

**Scope (stated precisely; not mechanized).** Model-C4.5's machine is hard-wired to `L0`
(`invoke L0` in `Step`, `runC`, `runScript`, `A3`; `eval` in `T2`, `holdsS`; `evalQ` in `A4`).
A Model-C4.8 machine over `L0C` is **not** instantiated, so `AccR` over `L0C` is not stated.
The proved part: no formula any of the four templates installs or reads changes verdict.
The open part: (a) re-parameterise Step/KReachR/AccR by the logic; (b) re-prove for `L0C`
the generic logic properties the C44 proofs use (FS-4.4 locality/set-extensionality and
equivariance, `L0_local`, `tcReach_rel`, `foreign_verdict_dependence_L0`); `tcReachC` is a
guarded `tcReach`, so these should follow, but that is not proved here. Other principals'
code is in the run class, and its TC verdicts do change under the correction; the C44
proofs consult foreign code only through admitted-commit frame lemmas, so no accommodation
result is known to be affected, and none is shown affected.

## 3. Divergence 2: C-11.2-OUT `nest_map` / `nest_set`

**Correction.** `NOut := old SOut | nmap (key ↦ set of rest tuples) | nset (set of sets of
tuples)`; `OutEqC` compares `nmap` by `MapEq` (same keys, groups `SetEq`; also against a
model `SOut.map`), `nset` by `SetSetEq`, `old` by `OutEq`. `runDC` keeps `groupBy`'s groups
as sets and does **not** flatten `nest_set` groups; every other decoder is `Dec.run`.

**Faithfulness.** `nestMapC_spec` ("the map from key tuples to the set of
remaining-column tuples" of `R`), `nestSetC_spec` ("the set of its groups"),
`runQC_nestMap_setext`, `runQC_nestSet_setext` (set-extensional in `R`). Non-vacuity:
F-018's reordered pairs are now `OutEqC` (`Cex.nestMap_repaired`, `Cex.nestSet_order_repaired`);
the model identifies the group `{(1),(2)}` with `{(1,2)}` (`OutEq` holds), the corrected
`nest_set` does not (`Cex.nestSet_concat_repaired`).

**Transfer (complete).** `AccRKC` = `AccRK` with A2/A4 using `runOC`/`runQC` and `OutEqC`.
`accRKC_iff`: for a template whose decoders are nest-free, `AccRKC ↔ AccRK`. All four
templates are nest-free (`kmap_/ktb_/kgr_/ktr_nestFree`), so `acc_nest_corrected` gives
MC-T12′, MC-T23, MC-T20, MC-T24 under the corrected decoders. Unaffected.
Note for the spec: `nset` has no `SOut` counterpart; a specification whose observer returns
a set of sets needs FS-13 `Out` to contain it (no current specification does).

## 4. Divergence 3: C-11.2-FORB (template reads `alloc`)

**Correction.** `TmplV S`: `α`, `rz`, `W_K` take the alloc-free view `List FactL` (`F`);
`TmplV.toTmpl` embeds by `σ ↦ σ.F`. `AccRV := ∃ KV : TmplV S, AccRK … KV.toTmpl`.

**Faithfulness.** `tmplV_forb`: the embedded `α`, `rz`, `W_K` agree on states with equal `F`
(`Q`, `Dec` take no state). `allocFree_iff_view`: a `Tmpl` is an image iff `AllocFree`.
Non-vacuity: `Cex.reads_alloc_not_view` (`K_map` with F-018's alloc-reading `rz` is not
an image).

**Transfer (complete).** `kmap_/ktb_/kgr_/ktr_allocFree` (all four read `σ.F` only), hence
`acc_view_corrected`: `AccRV` for `S_KV`, `S_TB`, `S_GR`, `S_TR` at the same (τ, κ, ν) as
`acc_kv_kmap5`, `acc_tb5`, `acc_gr5`, `acc_tr5`. `accR_of_accRV` gives `AccRV → AccR`, so
MC-T10c transfers (`not_acc_clV`). Unaffected. Not covered by the FORB clause: `λ_o` reads a
core `Res`, whose `ok` payload carries a post-state with `alloc`; the four templates' `λ_o`
match `fail` labels only.

## Summary

| Item | Result |
|---|---|
| MC-T24 on Model-C4.5 | PROVED (`acc_tr5`, `acc_tr_hist5`, `accRK_tr5`, `tr_nonvacuous5`, `tmpl_vectors_tr`) |
| C-4.3-TC corrected | PROVED (`tcReachC_iff`) |
| TC transfer | PROVED at template level for all four (`*_tcAgree`; `K_tr` under the `Asig` proviso that `invoke` enforces); machine over `L0C` NOT instantiated (open obligation above) |
| C-11.2-OUT nest corrected | PROVED (`nestMapC_spec`, `nestSetC_spec`, `runQC_nest*_setext`) |
| Nest transfer | PROVED, all four unaffected (`accRKC_iff`, `acc_nest_corrected`) |
| C-11.2-FORB corrected | PROVED (`tmplV_forb`, `allocFree_iff_view`) |
| FORB transfer | PROVED, all four unaffected (`acc_view_corrected`, `not_acc_clV`) |
