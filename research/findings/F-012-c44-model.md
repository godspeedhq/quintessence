# F-012: Model-C4.4 — placeholder repair as the meta-commit semantics; Part-B re-check; MC-T26 persistence refinement

**Status:** Finding (core re-check and MC-T26 complete; several Part-B rows remain open, listed below). Lean 4.36 core, no Mathlib. There is no `sorry`, `admit`, custom `axiom` or `native_decide` in `C44/` (checked by grep).
**Code:** `formal/lean/Quintessence/C44/` (5 new files): `Gen.lean`, `Model.lean`, `Checks.lean`, `Persist.lean`, `NonVacuity.lean`. All are imported from `formal/lean/Quintessence.lean`. No file in `C43/`, `C42/`, `C41/`, `C4/` or `Persistence/` was edited; `Persistence/` is imported unchanged.
**Axiom audit:** `formal/lean/Audit.lean` has a new section "Model-C4.4 (F-012)" with one `#print axioms` line per theorem in `C44/` (169 distinct names). `lake build` completes (208 jobs). `lake env lean Audit.lean` reports no `sorryAx` and no error. Every C44 name depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. Two (`Persist.dec_some`, `Persist.fmReorder_flush`) depend on no axioms.
**Subject:** `foundations/candidates/C-4.4.md`: §1.6 N5/N7, FS-6 (C-4.4 placeholders inside codes), MC-T8′(g)(iii), FS-16 (D1–D7, FA-1..FA-6), MC-T26, Part A rows C-0-ALLOC, C-4.5-HOLDS, C-6-PH-CODE, C-16.*, and Part B.
**Date:** 2026-12-11.

## Verdict

1. **Model-C4.4 is defined, and the meta-commit semantics is `metaCommitR`** (F-011's FS-6 placeholder repair: `MetaOpR = base | installOpS | installGuardS`, slot names resolved before authorisation, `litsR` excluding slot names). `C44.Step σ σ′` is an admitted invocation (`invoke L0`) or an admitted `metaCommitR σ p ops M = .ok σ′ M` (`Model.lean`). `C44.Reachable := Steps genesis`.
2. **All 27 "re-check" rows of Part B read YES on Model-C4.4 with no extra hypothesis** (table below). The method: a generic relation `StepG L` (any admitted invocation or any admitted *resolved* `metaCommit`, `Gen.lean`) to which the C43 proofs are transported verbatim (G-suffixed names). Then `step_stepG : C44.Step ⊆ StepG L0` via `metaCommitR_ok`. Also `step_of_c43 : C43.Step L0 ⊆ C44.Step` via `metaCommitR_base`, so every Model-C4.3-reachable state is Model-C4.4-reachable (`reachable_of_c43`).
3. **The two "no" rows that depend on the placeholder repair now read YES:**
   - **B-T8e:** `Cex.q1_blocked_repaired`. The Q1 setup is a reachable `metaCommitR` batch with `#(0,0)` inside `codePut`, and the literal setup is shown `.inadmissible`.
   - **B-T3-nv:** `Cex.frozen_sealed_reachable`, `NV.nv_frozen`. `σK` (frozen `Map = 7` sealed with `put = 8`, `remove = 9`) is `C44.Reachable`.
4. **MC-T8′(g)(iii) verdict capping is proved for every state, every F′, and every logic** (`classify_capped`, `classify_capped_guard`). This is stronger than the row asks for (the row states it on reachable states).
5. **MC-T26 is proved** (`Persist.lean`): (a)–(d) hold for every block type, failure model and mechanism with `Correct fm M`, and (e) holds on two concrete backends (copy-on-write and redo log). Every hardware assumption is an explicit hypothesis matching FA-1..FA-3. FA-4..FA-6 are structural (see §MC-T26).
6. **One clause of the C-4.4 row C-16.4-ENC is unnecessary.** `correct_comap` needs only `dec ∘ enc = some` (a left inverse). The second hypothesis `dec x = some s → x = enc s` is not used (`correct_comap_spec` keeps it for the row's exact shape). No theorem was found false in this round.

## Model (Part A rows touched)

| Row | Lean |
|---|---|
| C-0-ALLOC (change) | `C44.Step`, `step_iff` (invocation ∨ `metaCommitR` with choice `M`), `step_good` |
| C-0-ADM-META (change) | via `metaCommitR_ok` (`admissibleMR`) in `step_stepG`; `Cex.q1_blocked_repaired` (literal form inadmissible) |
| C-2.8-TRANS | `Step`, `Steps`, `Reachable`, `Steps.trans/single/head`, `reachable_steps` |
| C-4.5-HOLDS (was "lemma to write") | `holds`, `holds_idS`, `inv_state_holds'` (Checks.lean) |
| C-6-PH-CODE vectors | `Cex.kmap_step`, `Cex.dep_step1_onebatch` (F-006 setup in one batch), `Cex.placeholder_ill_defined_code` (`#(i′,j)`, `i′ ≥ i`, gives `unauthorized i`), `Cex.resolveR_prev_only` |
| C-6-PH-CODE obligation `resolveR_slot_alpha` | **open** |
| C-16.1-SEQ, C-16.4-ENC | `Persist.tsys`, `committed_iff_reachable`, `Mechanism.comap`, `correct_comap(_spec)`, `enc`, `dec`, `dec_enc`, `enc_inj` |

## Part B status on Model-C4.4

The 27 re-check rows (all **YES**, no hypothesis beyond the row's own) are listed in the first column with their Lean names on Model-C4.4 (namespace `Quintessence.C44`):

| Row | Lean (Model-C4.4) |
|---|---|
| B-T1a | `inv_meta` |
| B-T1b | `inv_type'`, `inv_typedFact` (`inv_type`, `inv_uniq` too) |
| B-T2-id | `inv_id` |
| B-T2-ent | `inv_ent`, `defined_of_present` |
| B-T2-uniq | `inv_uniq` |
| B-T2-fresh | `inv_fresh_meta` (on `metaCommitR`); `inv_fresh_invoke` carries |
| B-T2-noaba | `never_reminted`, `minted_once_meta` (on `metaCommitR`); `minted_once_invoke` carries |
| B-T2-nores | `no_resurrection` |
| B-T2-chk | `Cex.inv_id_attack_blocked_R`, `Cex.nores_attack_blocked_R`, `Cex.nores_code_constant_blocked_R` |
| B-T2b-c | `same_state_same_result`, `same_state_same_result_meta` |
| B-T3-seal | `inv_seal` |
| B-T3-frz | `inv_frozen`, `frozen_writer_set_fixed`, `frozen_steps` |
| B-T3-perm | `perm_op`, `perm_grant_irrev`, `steps_perm_op`, `steps_perm_grant_irrev`, `step_rel_mono` |
| B-T3-r2 | `Cex.r2t1_blocked_repaired` (the batch with placeholders inside codes still fails) |
| B-T5b | `inv_state`, `inv_state_holds`, `inv_state_holds'` (with `holds_idS`) |
| B-T5c | `Cex.inv_state_attack_blocked_R` (one-batch setup, incl. `installGuardS`) |
| B-T6-chk | `Cex.ρ1_reachable_R`, `Cex.σA_reachable_R`, `Cex.σB_reachable_R` |
| B-T7 | `sovereignty` (via `metaCommitR_base`) |
| B-T8a | `inv_consent`, `no_orphaned_veto` |
| B-T8b | `foreign_verdict_dependence_L0` |
| B-T8f | `frozen_noninterference` |
| B-T8g-i | `inv_gpg`, `Cex.p11_second_guard_R` |
| B-T8g-ii | `exposure_bound`, `Cex.exposure_bound_instance_R`; check `Cex.exposure_every_invocation_false_R` (B-T8g-neg) |
| B-T9a / B-T9b / B-T9c | `removal_admitted`, `removal_by_grantor`, `no_store_wide_brick` (via `metaCommitR_base`) |
| B-T14c | `Cex.fuel_exhaustion_instance_R` |
| B-T21a / B-T21b / B-T21c | `state_grant_requires_stateC` (carries); `Cex.z4_blocked_R`; `inv_state_holds` |
| B-T25 | `atom_illsorted_false_reachable` |

The 14 "carry" rows (B-T2b-b, B-T4, B-T5a, B-T6, B-T10a, B-T14a/b/d/e, etc.) concern single invocations, formulas or costs. They are unchanged, because `invoke L0` is unchanged.

Rows previously not "yes":

| Row | Status now | Lean |
|---|---|---|
| B-T2b-bm | **YES** | `meta_setextR` |
| B-T3-nv | **YES** | `Cex.frozen_sealed_reachable`, `NV.nv_frozen` |
| B-T8e | **YES** | `Cex.q1_blocked_repaired`, `Cex.Q0_reachable`, `Cex.Q1_reachable` |
| B-T8g-iii | **YES** | `classify_capped`, `classify_capped_guard`, `Cex.classify_capped_instance` |
| B-PH | **partial**: vectors YES; obligation `resolveR_slot_alpha` open | see C-6-PH-CODE above |
| B-T26a–e | **YES** | see §MC-T26 |
| B-T2b-a (meta half on `metaCommitR`) | open | needs `resolveR_slot_alpha` (§1.6 N7). F-009's `mintRenamingMeta` route does not apply verbatim |
| B-T2c (meta half), B-T2c-reach | open | needs `metaCommitR_ren` (the `MetaOpR.ren` of F-011 plus `metaCommitP_ren`'s method) and then `reachable_ren` |
| B-T11 | no (unchanged) | `ν = up-to-veto` and `Inv_RegF` not addressed |
| B-T12 `acc_kv_kmap` | open | not attempted in this round |
| B-T8f-cor, B-T10b, B-T10c, B-T13, B-T15–B-T24, B-T27 | open | not attempted |

Note: MC-T8′(e) in C-4.4 speaks of "any arity k". The Q1 check is a single instance of arity 1, as in F-009.

## MC-T26 (FS-16 refinement over F-010)

**Instantiation (row C-16.1-SEQ).** `Persist.tsys : Persistence.TSys`:
- `State := St` (the whole state `(F, Alloc)`, as D1 requires);
- `Tx := Persist.Tx` (a commit *with* its allocator choice: `.inv p o args w zf`, `.mc p ops M`);
- `Admissible t σ := (result t σ).isSome`;
- `apply t σ := (result t σ).getD σ` (a failed commit leaves the state unchanged: `tsys_apply_fail`, D5);
- `Valid := C44.Reachable` (`tsys_preserves`).

Supporting lemmas: `step_iff_tx`, `committed_iff_steps`, and `committed_iff_reachable : tsys.Committed genesis σ ↔ Reachable σ`.

**Theorems.** (a)–(c) hold for every `V`, `fm` and `M : Mechanism St V` with `Correct fm M`, from a clean image `d₀` with `M.recover d₀ = some genesis`:
- (a) `persist_safe`: every `SysReach` configuration `(d, σ)` has `Reachable σ ∧ M.recover d = some σ ∧ M.clean d`.
- (b) `persist_ack_durable`: from a reached `(d, σ)`, every `SysReach` successor `(d′, σ′)` has `Steps σ σ′`.
- (c) `persist_no_reABA` (`Alloc_σ ⊆ Alloc_σ′`); `persist_minted_fresh` (every Ident minted by an admitted commit after σ is outside `Alloc_σ` and inside `Alloc_σ′`; uses `mintsOf`, `mints_fresh`); `persist_no_resurrection`.
- (d) `persist_reachable_iff` (needs FA-3) and `persist_backend_independent` (needs FA-3 for both backends; block types and failure models may differ).
- Impossibility: `persist_lostFlush_impossible`. Under lost writes (FM-L), no mechanism over Model-C4.4 states is acknowledged-durable. The witness is `σK ≠ genesis`, which shows that FA-1 is needed.
- (e) Non-vacuity:
  - `Mechanism.comap` and `correct_comap`;
  - the encoding `enc σ = F.map inl ++ alloc.map inr` over `Blk = FactL ⊕ Nat`, with `dec_enc` and `enc_inj`;
  - `cowSt_correct_of` and `redoSt_correct_of` (hypotheses exactly `HonestFlush fm` (FA-1) and `CrashSubset fm` (FA-2));
  - `cowSt_correct` and `redoSt_correct` (FM-R, reusing F-010's `cow_correct`, `redo_correct`);
  - initial images `cowInit` and `redoInit` (`*_clean`, `*_recover = some genesis`);
  - `Cex.persist_cow_instance`, `Cex.persist_redo_instance`, `Cex.persist_cow_redo_same`.
- Concrete crash run:
  - `Cex.kmap_crash_all` (every backend with `Correct`, any failure model): after the K_map installation `tK = .mc 1 script [7,8,9,10]` is committed, every crash at every point of the next commit (`tPut`, a `put` by principal 2), followed by any interrupted recoveries and then a complete recovery, resumes at a reachable `r ∈ {σK, put(σK)}`. In `r`, `Map = 7` is frozen and sealed with 8 and 9.
  - `Cex.persist_kmap_crash` shows that such a run exists for both `cowSt` and `redoSt` under FM-R: crash after device action 1, via `exec_exists`.

**Failure-model assumptions (FS-16.5).**

| FA | Lean | Enters |
|---|---|---|
| FA-1 | `HonestFlush fm` | hypothesis of `cowSt_correct_of`, `redoSt_correct_of`; needed (`persist_lostFlush_impossible`) |
| FA-2 | `CrashSubset fm` | same; F-010's `corrupt_no_atomicity` shows it is needed |
| FA-3 | `FlushCanSucceed fm` | (d) only, and existence in (e) (`fmReorder_flush`) |
| FA-4 | structural: `Exec`/`CrashAfter` lose volatile `pend` at a crash; images unbounded | no hypothesis |
| FA-5 | structural: `SysReach` has one commit in flight | no hypothesis |
| FA-6 | subsumed by FA-2 (no invented values or torn blocks). Detected corruption = `recover = none`, from which `SysReach` never resumes (D7) | no extra hypothesis |

For a general backend, (a)–(c) assume only `Correct fm M`. FA-1/FA-2 enter only through whatever proves `Correct`.

## Non-vacuity

| Theorem(s) | Witness (all `C44.Reachable` unless stated) | Lean |
|---|---|---|
| inv_seal, inv_frozen, frozen_writer_set_fixed, frozen_noninterference | `σK`: frozen 7, two SEALs, own guard `T_KV` scoping 7; admitted `σK → σP` inserts a row of 7 | `NV.nv_frozen`, `NV.σP_reachable` |
| inv_state, inv_state_holds(′), MC-T21(c) | `s1` holds state guard `cState`; `holds = true` | `NV.nv_inv_state` |
| no_resurrection | `τ2`: 8 allocated, non-genesis, dead | `NV.nv_no_resurrection` |
| inv_consent, inv_gpg, foreign_verdict_dependence | `ρE2`: foreign guard 10 under grant 9 | `NV.nv_foreign` |
| sovereignty, removal_admitted, removal_by_grantor | `Q1` grant 10 revocable; `ρG1` guard 9 under foreign grant, grantor owns scope | `NV.nv_sovereignty_removal` |
| inv_fresh_meta, minted_once_meta | admitted repaired batch minting `[7,8,9,10]` | `NV.nv_minted` |
| atom_illsorted_false_reachable | `σK`, `REL[7]` sorts `[Str,Str]` | `NV.nv_atom_illsorted` |
| classify_capped | concrete capped verdict | `Cex.classify_capped_instance` |
| exposure_bound, fuel_exhaustion | as F-009, re-run on Model-C4.4 states | `Cex.exposure_bound_instance_R`, `Cex.fuel_exhaustion_instance_R` |
| MC-T26 (a)–(e) | crash run on cow and redo | `Cex.persist_kmap_crash`, `NV.nv_persist` |

## Counterexamples / repairs

- No new false theorem.
- `correct_comap_spec`'s second hypothesis is unnecessary (see Verdict 6). Suggested edit to row C-16.4-ENC: require only `dec ∘ enc = some`.
- Recorded checks re-run on Model-C4.4 (`*_R`) all still block or hold as on Model-C4.3.
