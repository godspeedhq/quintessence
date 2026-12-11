import Quintessence.C45.Core
import Quintessence.C44.Accommodation.KMapAcc

/-!
# Model-C4.5: concrete checks for the C-4.5 edits (F-014)

Status: **Machine-checked** by kernel evaluation (`rfl` / `decide`).

* MC-T28(c) `Cex.install_label_indices`: R6 §3.1's batch fails with `install({2})`
  (Lean `[1]`, 0-based); the Model-C4.4 label was `install({8})`, the guard Ident.
* MC-T28(c) `Cex.s1_no_remint`: in R6 §3.1's two-commit run, the response to `p`
  carries no Ident, and `q`'s later mint of `8` is therefore not a re-mint of any
  revealed Ident; in Model-C4.4 the same run revealed `8` to `p` first.
* S17 `Cex.opExcludedR_slot_literal`: an owner-mode `installGuardS` whose slot is
  bound to a literal head of `V_K` is not excluded by the unresolved test, and is
  excluded by `opExcludedR`.
* S9/S18 `Cex.kmap_slotsDisjoint`: `K_map` (F-013) satisfies `Tmpl.slotsDisjoint`;
  `Cex.slots_clash_detected`: a batch-slot key equal to a script-slot name is
  rejected by the check.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Quintessence.C45

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

namespace Cex

/-- Slot for "the head minted by op 1" inside the guard. -/
def SH : Nat := 1007

/-- `∃x:Bool. #(1,1)^post(x)` with the placeholder written as slot `SH`. -/
def gBool : Formula := .ex 0 .bool (.rel (.post SH) [.var 0])

/-- R6 §3.1 κ₁: `[register([[Bool]], owner), installGuard(∃x:Bool. #(1,1)^post(x), self)]`. -/
def kappa1 : List MetaOpR :=
  [.base (.register [[.bool]] .owner), .installGuardS gBool [(SH, .ph 0 0)] (.lit SELF)]

/-- R6 §3.1 κ₂ by `q`: `[register([[Int]], owner)]`. -/
def kappa2 : List MetaOpR := [.base (.register [[.int]] .owner)]

/-- **`Cex.install_label_indices` (MC-T28(c), C-4.5 S1).** R6 §3.1's batch, with
the admissible choice `[7, 8]`, fails the installation check. In Model-C4.4 the
label is `install({8})` (the rolled-back guard Ident); in Model-C4.5 it is
`install({2})` (Lean `[1]`: the second operation), and the response carries no
Ident. -/
theorem install_label_indices :
    admissibleMR genesis kappa1 [7, 8] = true ∧
    metaCommitR genesis 1 kappa1 [7, 8] = .install [8] ∧
    metaCommitR5 genesis 1 kappa1 [7, 8] = .install [1] ∧
    respOf (metaCommitR5 genesis 1 kappa1 [7, 8]) = .install [1] ∧
    (respOf (metaCommitR5 genesis 1 kappa1 [7, 8])).idents = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`Cex.s1_no_remint` (MC-T28(c)).** R6 §3.1's run: `p`'s batch fails, the state
stays `genesis` (`Alloc = Gen`), and `q`'s `register` with the admissible choice
`[8]` is admitted. In Model-C4.4, `8` had been revealed to `p` as "your guard"
before `q` minted it (FS-16.7(3) false). In Model-C4.5, the only Idents revealed
to `p` are those of `respOf` (none), so no revealed Ident is minted again. -/
theorem s1_no_remint :
    -- Model-C4.4: the label revealed 8, which is then minted for q
    metaCommitR genesis 1 kappa1 [7, 8] = .install [8] ∧
    admissibleMR genesis kappa2 [8] = true ∧
    metaCommitR5 genesis 2 kappa2 [8] = .ok ⟨[.rel 8 2 .owner [.int]], genesisIds ++ [8]⟩ [8] ∧
    -- Model-C4.5: p was revealed nothing
    (∀ i ∈ (respOf (metaCommitR5 genesis 1 kappa1 [7, 8])).idents,
      i ∉ (respOf (metaCommitR5 genesis 2 kappa2 [8])).idents) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i hi; simp [install_label_indices.2.2.2.2] at hi

/-! ## S17: resolved owner-mode exclusions -/

def SV : Nat := 1007

/-- An owner-mode guard whose slot `SV` is bound to the **literal** head `7`. -/
def guardOnSlot : MetaOpR := .installGuardS (.neg (.rel (.post SV) [.var 0])) [(SV, .lit 7)] (.lit SELF)

/-- **`Cex.opExcludedR_slot_literal` (C-4.5 S17).** With `V_K = [7]`: the
unresolved test `opExcluded` does not exclude `guardOnSlot` (its scope names the
slot `1007`, a sub key), while `opExcludedR` (on `resolveR`'s output, where the
scope is `{7}`) does. -/
theorem opExcludedR_slot_literal (σ : St) :
    ¬ opExcluded [7] σ guardOnSlot ∧ opExcludedR [7] σ [guardOnSlot] [20] := by
  refine ⟨?_, ?_⟩
  · simp [opExcluded, guardOnSlot, scope, subKeys]
    decide
  · intro ops' h
    have : resolveR [guardOnSlot] [20] =
        .ok [.installGuard 20 (.neg (.rel (.post 7) [.var 0])) SELF] := rfl
    rw [this] at h; cases h
    refine ⟨_, List.mem_cons_self, ?_⟩
    show ∃ h ∈ scope L0 (.neg (.rel (.post 7) [.var 0])), h ∈ [7]
    exact ⟨7, by decide, by decide⟩

/-! ## S9/S18: slot disjointness -/

/-- **`Cex.kmap_slotsDisjoint`**: the `K_map` template of F-013 satisfies
`Tmpl.slotsDisjoint` (its batch-slot key `1000` is not a script slot `2000–2003`
and not a genesis Ident). -/
theorem kmap_slotsDisjoint : C44.Acc.KMap.slotsDisjoint := by
  intro c hc p ops he
  simp only [C44.Acc.KMap, List.mem_singleton] at hc
  subst hc; cases he
  decide

/-- A batch whose slot key coincides with a script-slot name is rejected (R6 S18). -/
theorem slots_clash_detected :
    batchSlotsDisjoint [1000] [.installOpS KMapRun.codePut [(KMapRun.MAPS, .ph 0 0)]] = false := by decide

end Cex

end Quintessence.C45
