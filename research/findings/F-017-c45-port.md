# F-017: C-4.6 proof work on Model-C4.5: the accommodation port, the side-condition vectors, `resolveR_slot_alpha` and the meta halves, `acc_alloc_history`, and the repaired observer clause

**Classification:** each claim is tagged **[MC]** (machine-checked in Lean 4.36 core, no `sorry`/`admit`/`axiom`/`native_decide`; `#print axioms` in `formal/lean/AuditC45Acc.lean` shows, for all 117 theorems, only `propext`, `Quot.sound`, `Classical.choice`, or a subset), **[MC-inst]** (machine-checked on a concrete instance), **[IA]** (informal argument).
**Date:** 2026-12-11
**Inputs:** `foundations/candidates/C-4.6.md` (§1.2 E-Alloc, X1, X4, X26, X28, part-B rows B-T2b-a-meta, B-T2c-meta, B-T10b/c, B-T12, B-T20, B-T23, B-T28a/b, B-ALLOC; row 8–9 of the obligations table), F-013, F-014, F-015, Model-C4.5 (`formal/lean/Quintessence/C45/`), F-015's accommodation files (`C44/Accommodation2/`, the non-`TR*` files). Sealed material was not read. The `TR*` files were not used.

## Summary

| # | Result | Class |
|---|---|---|
| 1 | **No target was false.** Every target in scope is proved as stated in C-4.6, with the narrowings C-4.6 already makes (frozen Th-G) and one encoding note (C-11.2-IN, row 3 below) | MC |
| 2 | **Port (port_acc2).** `K_tb`, `K_gr` accommodations, their history forms, Th-G observer half (`thG_obs`, `thG_obs_clean`, operation half), its `K_map` instance and `not_acc_cl` hold on Model-C4.5 (`AccR mrun5`, `metaCommitR5`), by transport (`accRK_frozen_iff`, `accHR_frozen_iff`) | MC |
| 3 | **C-11.2 and `slotsDisjoint` vectors** for `K_map`, `K_tb`, `K_gr`: `tau_inj`, `inp_structural`, `WK_matches`, `Q_heads`, `slotsDisjoint` all proved. Encoding note: `Val` has only atoms and Idents (no sequences or sets), so M-in's "structural" maps are the identity here and `inp_structural` is stated as `in = in_q = id`; it discharges Th-G's `InpQEquiv` hypothesis (`inpQ_equiv_of_structural`) | MC |
| 4 | **`resolveR_slot_alpha`**: an injective renaming fixing `litsR ops` leaves `resolveR` unchanged; hence `admissibleMR`, `metaCommitR`, `metaCommitR5` are invariant under slot renaming | MC |
| 5 | **MC-T2c meta half** (`metaCommitR5_ren`, exact equivariance on Model-C4.5, every result) and **`reachable_ren`** | MC |
| 6 | **MC-T2b(a) meta half** (`mintRenamingR`, `mintRenamingR5`): with ζ fixing `Gen ∪ Alloc ∪ live(F) ∪ litsR(ops)`, the result with `ζ(M)` is the ζ-image of the result with `M`, **by equality** (install payloads are operation indices and are not renamed). Vector `Cex.mint_renaming_repaired` (K_map batch, ζ moves a slot key, so ζ·ops ≠ ops) | MC; MC-inst |
| 7 | **MC-T28(b) meta half** (`fail_label_choice_indep_meta`): with `Gen ⊆ Alloc_σ`, a failing meta-commit gives the same result (equal, not just set-equal) under every other admissible mint list. Non-vacuity: `Cex.fail_meta_instance` | MC; MC-inst |
| 8 | **`acc_alloc_history`** (E-Alloc, B-ALLOC): `AccR mrun5 τ κ ν Γ S → AccHR τ κ ν Γ S` for **every** τ (owner mode included, exclusions evaluated at the history allocator's own choice), κ, ν, Γ, S. Corollaries into F-013's `AccH` (frozen) from both Model-C4.5 and Model-C4.4 `Acc` | MC |
| 9 | **MC-T28(a) observer clause, repaired** (`obs_idents_alloc`, `obs_idents_alloc_st`): with `idents(Q) ∪ idents(args) ⊆ Alloc_σ`, every Ident of every answer tuple is in `Alloc_σ`, for the observer context `progS σ.F H` (any `H ⊆ Alloc_σ`) and for the plain state structure with any principal | MC |
| 10 | Still open in this area: `accH_acc` (the converse, R7 T6), `Lit(K)` dropped from Th-G in the model (now unblocked by row 4, not done), owner-mode Th-G (MC-T10b′(iii)), vector `Cex.placeholder_dead_in_batch` | — |

---

## 1. Files and imports

New files only. No existing file was edited; `Quintessence.lean` and the existing `Audit*.lean` are untouched.

| File | Content |
|---|---|
| `formal/lean/Quintessence/C45/Acc/Defs.lean` | `AccRK` (per-template body of `AccR`), `accRK_frozen_iff`; Model-C4.5 history relation: `runScriptH5`, `allowedCRH`, `KReachHR`, `reachHR`, `stepHR`, `AccHR`; `accHR_frozen_iff : AccHR .frozen ↔ C44.Acc.AccH .frozen` |
| `formal/lean/Quintessence/C45/Acc/Port.lean` | port_acc2 (§2) |
| `formal/lean/Quintessence/C45/Acc/Vectors.lean` | C-11.2 vectors (§3) |
| `formal/lean/Quintessence/C45/Acc/SlotAlpha.lean` | `resolveR_slot_alpha` and the meta halves (§4) |
| `formal/lean/Quintessence/C45/Acc/Observer.lean` | MC-T28(a) observer clause, repaired (§6) |
| `formal/lean/Quintessence/C45/Acc/AllocHist.lean` | `acc_alloc_history` (§5) |
| `formal/lean/Quintessence/C45/Acc/Checks.lean` | non-vacuity checks |
| `formal/lean/AuditC45Acc.lean` | `#print axioms` for all 117 theorems |

Import lines for `Quintessence.lean`:

```
import Quintessence.C45.Acc.Defs
import Quintessence.C45.Acc.Port
import Quintessence.C45.Acc.Vectors
import Quintessence.C45.Acc.SlotAlpha
import Quintessence.C45.Acc.Observer
import Quintessence.C45.Acc.AllocHist
import Quintessence.C45.Acc.Checks
```

Build: `lake build Quintessence.C45.Acc.Checks` (pulls in all seven). Audit: `lake env lean AuditC45Acc.lean`.

## 2. Port of F-015 to Model-C4.5 [MC]

All names are in `Quintessence.C45.Acc`.

| C-4.6 result | Model-C4.5 theorem |
|---|---|
| `acc_tb` | `acc_tb5 : AccR mrun5 .frozen .transparent .strict genesis STB`; template form `accRK_tb5`; non-vacuity `tb_nonvacuous5` |
| `acc_tb_hist` | `acc_tb_hist5 : AccHR .frozen …` |
| `acc_gr` | `acc_gr5`, `accRK_gr5`, `gr_absent5`, `gr_nonvacuous5` |
| `acc_gr_hist` | `acc_gr_hist5` |
| `K_map` history | `acc_kv_kmap_hist5'`, `accRK_kmap5` |
| Th-G observer half | `thG_obs5`, `thG_obs_clean5` (frozen, any κ, ν); conjugate-allocator lemmas `kreach_conj5`, `instantiate_conj5` |
| Th-G operation half | `thG_op_ok5` |
| Th-G on `K_map` | `thG_kv5`, `thG_kv_nonvacuous5` |
| `not_acc_cl` | `not_acc_cl5`, `not_acc_cl_lt5` |

Route: `accRK_frozen_iff` (per template: `AccRK mrun5 .frozen ↔ ThG.AccK mrunR .frozen`) and `accHR_frozen_iff` (frozen mode has no exclusions, and `runCH5 = runCH`), so every frozen result of F-015 carries over unchanged.

## 3. C-11.2 and `slotsDisjoint` vectors [MC]

Definitions (`Vectors.lean`): `TauInj K Γ` (for every admissible `A` and every `θ` that `instantiate` produces, `o ↦ K.inst θ (K.tau o)` is injective), `InpStructural K`, `WKMatches K codeOf`, `QHeads K` with a Boolean checker `qHeadsB` (`qHeads_of_B`; it rejects a bad query, `Cex.qHeadsB_rejects`).

| Template | Bundle | Note |
|---|---|---|
| `K_map` | `tmpl_vectors_kmap` (with `accRK_kmap5`, `Cex.kmap_slotsDisjoint`) | `WK_matches` holds because `W_K = []` (`wkMatches_of_nil`), for every `codeOf` |
| `K_tb` | `tmpl_vectors_tb` (`ktb_tauInj`, …, `ktb_slotsDisjoint`) | as above |
| `K_gr` | `tmpl_vectors_gr` (`kgr_tauInj`, …, `kgr_slotsDisjoint`) | as above |

**Encoding note on `inp_structural`.** In Lean, `Val` has only atoms and Idents. M-in's structural maps (entities to themselves, sequences and sets componentwise) are therefore the identity, and `InpStructural` says exactly `in = id ∧ in_q = id`. This is the hypothesis Th-G needs (`inpQ_equiv_of_structural`, `inp_equiv_of_structural`). Row C-11.2-IN for specs with structured values is not encoded; nothing here depends on it.

With these, B-T12, B-T20 and B-T23 have every listed obligation discharged.

## 4. `resolveR_slot_alpha` and the meta halves [MC]

- `resolveR_slot_alpha (hζ : injective ζ) ops M (hfix : ∀ x ∈ litsR ops, ζ x = x) : resolveR (ops.map (MetaOpR.ren ζ)) M = resolveR ops M`. Proof by induction on the batch through `resolveGoR`/`resolveOneR`, with `resSub` keys (`rkeys`) and `substF` invariant. Consequences: `litsR_fix`, `admissibleMR_slot_alpha`, `metaCommitR_slot_alpha`, `metaCommitR5_slot_alpha`.
- **MC-T2c meta** (`metaCommitR5_ren`): for injective π fixing `Gen`, `metaCommitR5 (π·σ) p (π·ops) (π·M) = MRes.ren5 π (metaCommitR5 σ p ops M)`, every result. `MRes.ren5` renames states and mint lists and leaves install indices alone. Then `step_ren`, `steps_ren`, **`reachable_ren`** (`PermFixGen π → Reachable σ → Reachable (π·σ)`).
- **MC-T2b(a) meta** (`mintRenamingR` on Model-C4.4, `mintRenamingR5` on Model-C4.5): for ζ a permutation fixing `Gen ∪ Alloc ∪ live(F) ∪ litsR(ops)`, `metaCommitR5 σ p ops (M.map ζ) = MRes.ren5 ζ (metaCommitR5 σ p ops M)`. This is stronger than C-4.6's `MResEquiv`: it is equality, because install payloads are index lists. `mintRenamingR_equiv` gives C-4.6's `MResEquiv` form (Model-C4.4). Vector `Cex.mint_renaming_repaired`: `K_map`'s batch at `genesis`, ζ = (7 1000) moves a slot key (so `ops.map ren ζ ≠ ops`), both `[7,8,9,10]` and `[1000,8,9,10]` are admissible, the second result is `ren5 ζ` of the first.
- **MC-T28(b) meta** (`fail_label_choice_indep_meta`): for σ with `Gen ⊆ Alloc_σ` and admissible `M`, `M′`: if the result with `M` is a failure, the result with `M′` is **equal** to it. Route: relabel both onto a canonical fresh list (`permOf`, `relabel_meta`) and use `ren5_fail` (a failure is fixed by `ren5`). Non-vacuity `Cex.fail_meta_instance` (a batch failing at `removeGuard` of a non-existent guard, mint lists `[7]` and `[8]`).

`Lit(K)` can now be dropped from Th-G's hypothesis in the model using `resolveR_slot_alpha`; that rewrite of `thG_obs` was **not** done here.

## 5. `acc_alloc_history` [MC]

**Statement.** `acc_alloc_history : AccR mrun5 τ κ ν Γ S → AccHR τ κ ν Γ S`, for every τ, κ, ν, Γ, S. `AccHR` (Defs.lean) is FS-14 with history-based allocators (F-013's `HAllocator`, `HAdm`) on Model-C4.5, with owner-mode exclusions evaluated at the history allocator's choice (`allowedCRH`). Template form: `accRK_accHR`. Corollaries: `acc_alloc_history_frozen : AccR mrun5 .frozen … → C44.Acc.AccH .frozen …` and `acc_alloc_history_c44_frozen : P2.Acc mrunR .frozen … → C44.Acc.AccH .frozen …`.

**Route.** The route C-4.6 gives, with one strengthening. A `Chain` is a finite run of events (state, commit, explicit choice). `realise` proves: for every chain of admitted events with admissible choices, and every admissible base allocator `A_b`, there is an admissible state-based `A` that makes every event's choice (`Realises`: equal mint list for meta-commits; equal `invoke` result for invocations) and agrees with `A_b` at the final state. Induction from the end: an event that mints puts a fresh `z ∉ Alloc_σ` into every later state (`steps_alloc_mono`), so no later state equals σ and overriding `A` at σ (`overrideAt`) does not disturb later events; an event that mints nothing needs no override (meta: admissibility forces `M = []`; invocation: `invoke_zf_congr` with no requests). The final-state agreement is what lets one more choice (A2/A5's step, or a failing script commit) be realised too. Then:
- `script_some`, `script_none`: a successful or failing history script run is a chain (plus at most one failing commit) that every realising allocator reproduces;
- `kreachHR_chain`: a history K-run is a chain; realising allocators have the same K-run (`allowedCR_of_realises`, `runC_of_realises`);
- `script_runs`: the hypothesis forces the history script to succeed;
- `reach_realised`: every history-reachable state with one more admissible choice is reached under a realising state-based allocator with the same `θ`, `σ₀`;
- each conjunct of `AccHR` is taken from the hypothesis at that allocator. A0, the σ-free parts of A1 and T1, T2, `V_K = V_S` and `lamDisjoint` depend only on `(θ, σ₀)`.

**Role.** C-4.6 X26 narrowed this lemma to "future positive results"; it is now proved, so positive results may be stated in state-based form alone. Non-vacuity: `Cex.hAlloc0_adm` (F-011's `Alloc0` read as a history allocator is admissible), `Cex.acc_alloc_history_nonvacuous` (applied to `K_map`, it produces a script run and A4 under it).

**Not done:** `accH_acc` (`AccH → Acc`, the converse, R7 T6). C-4.6 says it holds because every `Allocator` is an `HAllocator` [IA]; it is not in Lean.

## 6. MC-T28(a) observer clause, repaired [MC]

- `evalQ_idents_closed` (core): if the structure and parameters are fixed by every permutation fixing `D ⊇ Gen`, and `idents(Q) ⊆ D`, every Ident of every answer tuple is in `D`. Proof: if `x ∉ D` occurs, take `y` fresh, π = (x y); π fixes `D`, so by `evalQ_ren` the answer is π-closed, so `y` occurs, which contradicts freshness.
- `obs_idents_alloc` (observer context): reachable σ, `H ⊆ Alloc_σ`, `idents(Q) ⊆ Alloc_σ`, `argIds(args) ⊆ Alloc_σ` ⇒ every Ident in `evalQ q (progS σ.F H) (obsParams args)` is in `Alloc_σ`.
- `obs_idents_alloc_st`: the same for `stS σ.F` with parameters `⟨args, [], [], .prin p, none⟩` (the form of F-014's counterexample).
- Supporting: `gen_alloc` (`Gen ⊆ Alloc_σ` for reachable σ), `facts_fix_alloc` (uses `inv_id`: `live ⊆ Alloc`).
- Non-vacuity: `Cex.observer_repaired_instance` (a query whose answer is the genesis Ident `1`; the premise holds; F-014's `qConst` violates exactly the added premise).

## 7. Part-B status after this finding

| Row | Status | Names |
|---|---|---|
| B-T12 | **YES** | `acc_kv_kmap5`, `acc_kv_kmap_hist5'`, `tmpl_vectors_kmap` |
| B-T20 | **YES** | `acc_tb5`, `acc_tb_hist5`, `tmpl_vectors_tb`, `tb_nonvacuous5` |
| B-T23 | **YES** | `acc_gr5`, `acc_gr_hist5`, `tmpl_vectors_gr`, `gr_nonvacuous5` |
| B-T10b | **YES** (frozen, with `Lit(K)` fixed) | `thG_obs5`, `thG_obs_clean5`, `thG_op_ok5`, `thG_kv5`; `in` hypothesis by `inpQ_equiv_of_structural` |
| B-T10c | **YES** on Model-C4.5 for `S_cl` (as narrowed in C-4.6) | `not_acc_cl5`, `not_acc_cl_lt5` |
| B-T2b-a-meta | **YES** | `mintRenamingR5`, `mintRenamingR`, `Cex.mint_renaming_repaired` |
| B-T2c-meta | **YES** | `metaCommitR5_ren` |
| B-T2c-reach | **YES** | `reachable_ren`, `Cex.reachable_ren_instance` |
| B-T28b-meta | **YES** | `fail_label_choice_indep_meta`, `Cex.fail_meta_instance` |
| B-T28a-obs | **YES** (repaired clause) | `obs_idents_alloc`, `obs_idents_alloc_st`, `Cex.observer_repaired_instance` |
| B-ALLOC | **YES** for `acc_alloc_history`; `accH_acc` open | `acc_alloc_history`, `accRK_accHR`, `realise`, `acc_alloc_history_frozen` |
| C-6-PH-CODE | `resolveR_slot_alpha` **YES**; vector `Cex.placeholder_dead_in_batch` open | `resolveR_slot_alpha` |

## 8. Open

- `accH_acc` (`AccH → Acc`) in Lean.
- `Lit(K)` removed from Th-G's hypothesis in the model (X4); `resolveR_slot_alpha` is the needed lemma.
- Owner-mode Th-G (MC-T10b′(iii)).
- Vector `Cex.placeholder_dead_in_batch`.
- C-11.2-IN for specs whose values are sequences or sets (not expressible in the current `Val`).
