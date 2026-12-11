import Quintessence.C45.Acc.Port
import Quintessence.C44.Accommodation2.TRHist

/-!
# MC-T24 (`S_TR`, ordered tree) on Model-C4.5 (F-021)

Status: **Machine-checked.** The port follows F-017 (`C45/Acc/Port.lean`): F-015's
proof of `acc_tr` inspects no `install` payload and no meta-commit response, so it
transports along `accR_mrun5_iff`, `accR_frozen_iff`, `accRK_frozen_iff`,
`instantiate_mrun5`, `kreach5_frozen_iff` and, for history allocators,
`accHR_frozen_iff`.

| C-4.8 row | Model-C4.5 name |
|---|---|
| MC-T24 | `acc_tr5`, `acc_tr_hist5`, `accK_tr`, `accRK_tr5`, `tr_nonvacuous5` |
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C48

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C45 (AccR mrun5 KReachR accR_mrun5_iff accR_frozen_iff instantiate_mrun5)
open Quintessence.C45.Acc (AccRK AccHR accRK_frozen_iff accHR_frozen_iff kreach5_frozen_iff)
open Quintessence.C44.AccTR (KTR STR thTR ML σ1tr)

/-- **MC-T24 on Model-C4.5**: `S_TR` is accommodated by `K_tr`; frozen, strictly
transparent, strict, Γ = σ_g, every admissible state-based allocator. -/
theorem acc_tr5 : AccR mrun5 .frozen .strict .strict genesis STR :=
  accR_mrun5_iff.2 (accR_frozen_iff.2 C44.AccTR.acc_tr)

/-- **MC-T24 on Model-C4.5, FS-0 history allocators.** -/
theorem acc_tr_hist5 : AccHR .frozen .strict .strict genesis STR :=
  accHR_frozen_iff.2 C44.AccTR.acc_tr_hist

/-- `K_tr` witnesses `acc_tr` (F-015's body, stated for the template). -/
theorem accK_tr : C44.ThG.AccK mrunR .frozen .strict .strict genesis STR KTR := by
  intro A hA
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ :=
    C44.AccTR.instantiate_KTR hA
  have hr1 : C44.Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (C44.Steps.single (.mc C44.AccTR.pK _ _ hrun)).tail (.inv C44.AccTR.pK oI [] [] _ _ _ hinv)
  have hsub : ∀ σ, KReach mrunR A .frozen KTR.pK (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
      (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ →
      C44.Steps (C44.AccTR.S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ :=
    fun σ h => C44.Acc.steps_of_kreach h
  refine ⟨thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
    hI, C44.AccTR.a0_tr hg hz, C44.AccTR.a1_core hg hr1 hsub hz, ?_, C44.AccTR.a3_core hg hr1 hsub,
    C44.AccTR.a4_core hg hr1 hsub, ?_,
    fun _ => ⟨C44.AccTR.t1_core hg hr1 hsub, C44.AccTR.t2_tr⟩,
    fun _ => by rw [C44.AccTR.vs_KTR]; exact SetEq.refl _, C44.AccTR.lam_KTR⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact C44.AccTR.a2_core hg hr1 σ (hsub σ hσ) κ σ' outs (C44.Acc.admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact C44.AccTR.a5_core hg hr1 σ (hsub σ hσ) κ σ' outs (C44.Acc.admC_of_runC hrun')

/-- **`K_tr` witnesses MC-T24 on Model-C4.5** (the template of the TR vectors). -/
theorem accRK_tr5 : AccRK mrun5 .frozen .strict .strict genesis STR KTR :=
  accRK_frozen_iff.2 accK_tr

/-- Non-vacuity of `acc_tr5`: `AdmAlloc Alloc0`; under every admissible allocator the
script instantiates on Model-C4.5, a K-run by principal 2 inserts a fresh node `x` as
the first child of the root `z`, and `deleteLeaf(z)` fails with `isRoot` at `σ₁`. -/
theorem tr_nonvacuous5 :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
      instantiate mrun5 genesis KTR A =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) ∧
      (∃ σ₂ x, KReachR mrun5 A .frozen KTR.pK (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
          (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ₂ ∧
        x ∈ STR.ents (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ₂) ∧
        [Val.id z, .int 0, .id x] ∈ KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ₂ C44.AccTR.CHILD) ∧
      (∀ p zf, invoke L0 (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) p oD [.id z] [] zf =
        .fail C44.AccTR.isRootL) := by
  refine ⟨C44.AccTR.tr_nonvacuous.1, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hI, ⟨σ₂, x, hk, h1, h2⟩, hf⟩ :=
    C44.AccTR.tr_nonvacuous.2 A hA
  exact ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, by rw [instantiate_mrun5]; exact hI,
    ⟨σ₂, x, kreach5_frozen_iff.2 hk, h1, h2⟩, hf⟩

end Quintessence.C48
