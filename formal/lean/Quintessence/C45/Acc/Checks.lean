import Quintessence.C45.Acc.Vectors
import Quintessence.C45.Acc.SlotAlpha
import Quintessence.C45.Acc.Observer
import Quintessence.C45.Acc.AllocHist

/-!
# Non-vacuity checks for F-017

Status: **Machine-checked.**

* `hAlloc0_adm`, `acc_alloc_history_nonvacuous`: the `∀ A_h` of `AccHR` ranges over a
  non-empty class, and `acc_alloc_history` applied to `K_map` instantiates the script
  under a history allocator.
* `fail_meta_instance`: MC-T28(b)'s meta half has an instance with a failing batch
  and two **different** admissible mint lists.
* `reachable_ren_instance`: `reachable_ren` moves a reachable state to a different one.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C45.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

namespace Cex

/-- F-011's `Alloc0`, read as a (history-ignoring) FS-0 allocator. -/
def hAlloc0 : C44.Acc.HAllocator where
  mc _ σ p ops := Alloc0.mc σ p ops
  inv _ σ p o args w := Alloc0.inv σ p o args w

theorem hAlloc0_adm : C44.Acc.HAdm hAlloc0 :=
  ⟨fun _ σ p ops => admAlloc_A0.1 σ p ops, fun _ σ p o args w => admAlloc_A0.2 σ p o args w⟩

/-- `acc_alloc_history` is not vacuous: applied to `K_map`'s Model-C4.5 accommodation, it
yields the FS-14 conditions under the admissible history allocator `hAlloc0`. -/
theorem acc_alloc_history_nonvacuous :
    C44.Acc.HAdm hAlloc0 ∧
    ∃ θ σ₀ h₀, runScriptH5 hAlloc0 C44.Acc.KMap.slots [] genesis [] C44.Acc.KMap.script = some (θ, σ₀, h₀) ∧
      A4 C44.Acc.KMap θ (reachHR hAlloc0 .frozen C44.Acc.KMap.pK (C44.Acc.KMap.VKθ θ) h₀ σ₀) := by
  refine ⟨hAlloc0_adm, ?_⟩
  obtain ⟨θ, σ₀, h₀, hs, -, -, -, -, h4, -⟩ := accRK_accHR accRK_kmap5 hAlloc0 hAlloc0_adm
  exact ⟨θ, σ₀, h₀, hs, h4⟩

/-- A batch that mints one Ident and then removes a guard that does not exist. -/
def failOps : List MetaOpR := [.base (.register [[.str]] .frozen), .base (.removeGuard (.lit 999))]

/-- **Non-vacuity of `fail_label_choice_indep_meta`**: at `genesis` (`Gen ⊆ Alloc`),
`failOps` with the admissible mint lists `[7]` and `[8]` fails, and the theorem says the
two results are equal. -/
theorem fail_meta_instance :
    (∀ i ∈ genesisIds, i ∈ (genesis : St).alloc) ∧
    admissibleMR genesis failOps [7] = true ∧ admissibleMR genesis failOps [8] = true ∧
    (respOf (metaCommitR5 genesis 1 failOps [7])).isFail = true ∧
    metaCommitR5 genesis 1 failOps [8] = metaCommitR5 genesis 1 failOps [7] := by
  have hG : ∀ i ∈ genesisIds, i ∈ (genesis : St).alloc := fun i hi => hi
  have h7 : admissibleMR genesis failOps [7] = true := by decide
  have h8 : admissibleMR genesis failOps [8] = true := by decide
  have hf : (respOf (metaCommitR5 genesis 1 failOps [7])).isFail = true := by decide
  exact ⟨hG, h7, h8, hf, fail_label_choice_indep_meta hG 1 failOps h7 h8 hf⟩

/-- **Non-vacuity of `reachable_ren`**: `K_map`'s installed state is reachable on
Model-C4.5, and its image under `(7 5000)` is a different reachable state. -/
theorem reachable_ren_instance :
    Reachable (C44.Acc.σ0 7 8 9 10) ∧
    Reachable (State.ren (swapF 7 5000) (C44.Acc.σ0 7 8 9 10)) ∧
    State.ren (swapF 7 5000) (C44.Acc.σ0 7 8 9 10) ≠ C44.Acc.σ0 7 8 9 10 := by
  obtain ⟨m, o1, o2, c, -, hrun, hI⟩ := C44.Acc.instantiate_KMap (A := Alloc0) admAlloc_A0
  rw [C44.ThG.alloc0_kmap] at hI
  simp only [Option.some.injEq, Prod.mk.injEq] at hI
  obtain ⟨hθ, -⟩ := hI
  simp only [C44.Acc.thK, List.cons.injEq, Option.some.injEq, and_true] at hθ
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hθ
  have hR : Reachable (C44.Acc.σ0 7 8 9 10) := Steps.single (.mc _ _ _ (metaCommitR5_ok_iff.2 hrun))
  refine ⟨hR, reachable_ren (swapF_perm (by decide) (by decide)) hR, fun h => ?_⟩
  have := congrArg State.alloc h
  revert this
  decide

end Cex

end Quintessence.C45.Acc
