import Quintessence.C412.CoreRen
import Quintessence.C412.CoreLogic
import Quintessence.C45.Checks
import Quintessence.C45.Core
import Quintessence.C47.Faith.Core
import Quintessence.C44.Accommodation2.ThGKV

/-!
# C-4.12, §4.3 items 26, 27, 30: the concrete vectors re-run on the L0C machine

Status: **Machine-checked.** Every commit below is evaluated by `C410.metaCommitR`
(= `C49.metaCommitRL L0C`) or `invoke L0C`, and every state called reachable is
`C410.Reachable` (built from those commits). The Model-C4.5 originals are in `C45.Cex`,
`C45.Acc` and `C47.Faith.Cex`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C412.Cex

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C43.Cex
open Quintessence.C410 (Reachable Steps Step)

/-- The L0C machine's meta-commit. -/
abbrev mcC : P2.St → Nat → List MetaOpR → List Nat → MRes Formula Query := Quintessence.C49.metaCommitRL L0C

/-! ## B-T2-chk (F-006's attacks) -/

theorem τ1_stepC :
    mcC genesis 1 [.base (.register [[.ident]] .owner), .base (.grant 2 [.ph 0 0] .state 0 0 true)] [7, 8] =
      .ok τ1 [7, 8] := rfl
theorem τ2_stepC : mcC τ1 1 [.base (.revoke (.lit 8))] [] = .ok τ2 [] := rfl
theorem τ2_reachableC : Reachable τ2 :=
  Reachable.step (Steps.single (.mc 1 _ _ τ1_stepC)) (.mc 1 _ _ τ2_stepC)

theorem inv_id_attack_blocked_RC :
    mcC genesis 1 [.base (.grant 2 [.lit 99] .state 0 0 true)] [7] = .unauthorized 0 := rfl

theorem nores_attack_blocked_RC :
    mcC τ2 1 [.base (.grant 2 [.lit 8] .state 0 0 true)] [9] = .unauthorized 0 ∧ Reachable τ2 :=
  ⟨rfl, τ2_reachableC⟩

theorem nores_code_constant_blocked_RC :
    mcC τ2 1 [.base (.installOp codeConst)] [9] = .unauthorized 0 := rfl

/-! ## B-T3-nv, B-T3-r2 -/

theorem kmap_stepC :
    mcC genesis Quintessence.C44.Acc.pK KMapRun.script [7, 8, 9, 10] =
      .ok (Quintessence.C44.Acc.σ0 7 8 9 10) [7, 8, 9, 10] := rfl

/-- **B-T3-nv on the L0C machine**: an L0C-reachable state with a sealed frozen head. -/
theorem frozen_sealed_reachableC :
    ∃ σ, Reachable σ ∧ ∃ h a s o, Fact.rel h a .frozen s ∈ σ.F ∧ Fact.seal h o ∈ σ.F :=
  ⟨_, Steps.single (.mc _ _ _ kmap_stepC), 7, 1, [.str, .str], 8, by decide, by decide⟩

theorem ρF_stepC : mcC genesis 1 [.base (.register [[.ident]] .frozen)] [7] = .ok ρF [7] := rfl
theorem ρF_reachableC : Reachable ρF := Steps.single (.mc 1 _ _ ρF_stepC)

/-- **B-T3-r2 on the L0C machine.** -/
theorem r2t1_blocked_repairedC :
    Reachable ρF ∧
    mcC ρF 1 [.installOpS Quintessence.C44.Cex.codeRogueS [(Quintessence.C44.Cex.S7, .lit 7)],
      .base (.seal (.lit 7) (.ph 0 0))] [8] = .unauthorized 1 ∧
    mcC ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 [.base (.seal (.lit 7) (.lit 8))] [] =
      .unauthorized 0 ∧
    invoke L0C ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 8 [.id 7] [] z0 = .sealed [7] :=
  ⟨ρF_reachableC, rfl, rfl, rfl⟩

/-! ## B-T5c -/

theorem s1_stepC : mcC genesis 1 Quintessence.C44.Cex.setupSR [7, 8, 9] = .ok s1 [7, 8, 9] := rfl

/-- **B-T5c on the L0C machine**: the Inv-STATE attack is vetoed. -/
theorem inv_state_attack_blocked_RC :
    mcC genesis 1 Quintessence.C44.Cex.setupSR [7, 8, 9] = .ok s1 [7, 8, 9] ∧ Reachable s1 ∧
    invoke L0C s1 2 8 [] [] z10 = .veto [] [9] :=
  ⟨s1_stepC, Steps.single (.mc 1 _ _ s1_stepC), rfl⟩

/-! ## B-T6-chk -/

theorem ρ1_stepC : mcC genesis 1 Quintessence.C44.Cex.setupOne [7, 8, 9, 10, 11] = .ok ρ1 [7, 8, 9, 10, 11] := rfl
theorem dep_step2C : invoke L0C ρ1 2 10 [] [] z12 = .ok σA [(0, [], 12)] [] := rfl
theorem dep_step3C : invoke L0C σA 3 11 [] [] z12 = .ok σB [] [] := rfl

theorem ρ1_reachable_RC : Reachable ρ1 := Steps.single (.mc 1 _ _ ρ1_stepC)
theorem σA_reachable_RC : Reachable σA := Reachable.step ρ1_reachable_RC (.inv 2 10 [] [] _ _ _ dep_step2C)
theorem σB_reachable_RC : Reachable σB := Reachable.step σA_reachable_RC (.inv 3 11 [] [] _ _ _ dep_step3C)

/-! ## B-T8g-i, C-6-MO5 (P11: one guard per grant) -/

/-- **B-T8g-i vector on the L0C machine** (`metaCommitRL L0C`). -/
theorem p11_second_guard_RC :
    mcC ρG 2 [.base (.installGuard noPost7 (.lit 8))] [9] = .ok ρG1 [9] ∧
    mcC ρG1 2 [.base (.installGuard noPost7 (.lit 8))] [10] = .unauthorized 0 ∧
    mcC ρG 2 [.base (.installGuard noPost7 (.lit 8)), .base (.installGuard noPost7 (.lit 8))]
      [9, 10] = .unauthorized 1 := ⟨rfl, rfl, rfl⟩

/-- **C-6-MO5 vector at `L0C`** (`metaCommitP L0C`, C43's `Cex.p11_second_guard`). -/
theorem p11_second_guardC :
    metaCommitP L0C ρG 2 [.installGuard noPost7 (.lit 8)] [9] = .ok ρG1 [9] ∧
    metaCommitP L0C ρG1 2 [.installGuard noPost7 (.lit 8)] [10] = .unauthorized 0 ∧
    metaCommitP L0C ρG 2 [.installGuard noPost7 (.lit 8), .installGuard noPost7 (.lit 8)] [9, 10] =
      .unauthorized 1 := ⟨rfl, rfl, rfl⟩

/-! ## B-T8g-neg, B-T14c, B-T8g-iii instance -/

theorem e_step0C : mcC genesis 1 [.base (.register [[.ident]] .owner)] [7] = .ok ρN [7] := rfl
theorem e_step1C : mcC ρN 1 (setupE.map .base) [8, 9] = .ok ρE1 [8, 9] := rfl
theorem e_step2C : mcC ρE1 2 [.base (.installGuard noPost7 (.lit 9))] [10] = .ok ρE2 [10] := rfl

theorem ρE2_reachableC : Reachable ρE2 :=
  Reachable.step (Reachable.step (Steps.single (.mc 1 _ _ e_step0C)) (.mc 1 _ _ e_step1C)) (.mc 2 _ _ e_step2C)

theorem e_vetoC : invoke L0C ρE2 3 8 [] [] z11 = .veto [10] [] := rfl

/-- **B-T8g-neg on the L0C machine**: on an L0C-reachable state, an invocation is vetoed by the
budget of a granted guard whose fuel is 0 (so the unrestricted exposure form fails). -/
theorem exposure_every_invocation_false_RC :
    Reachable ρE2 ∧ invoke L0C ρE2 3 8 [] [] z11 = .veto [10] [] ∧ GK ρE2.F 1 [7] = [9] :=
  ⟨ρE2_reachableC, e_vetoC, rfl⟩

/-- **B-T14c instance on the L0C machine.** -/
theorem fuel_exhaustion_instance_RC :
    Reachable ρE2 ∧ ∃ B V, invoke L0C ρE2 3 8 [] [] z11 = .veto B V ∧ 10 ∈ B :=
  ⟨ρE2_reachableC, [10], [], e_vetoC, by decide⟩

/-- **B-T8g-iii non-vacuity on the L0C machine** (`classify_capped` is stated for every logic). -/
theorem classify_capped_instanceC :
    Reachable ρE2 ∧ invoke L0C ρE2 3 8 [] [] z11 = .veto [10] [] ∧
    10 ∈ vetoB L0C ρE2.F (Quintessence.C411.Dep.FpOf code20 3 [] [] z11 ρE2.F)
      (Quintessence.C411.Dep.dmOf code20 3 [] [] z11 ρE2.F) (Quintessence.C411.Dep.dpOf code20 3 [] [] z11 ρE2.F) 3 8 :=
  ⟨ρE2_reachableC, e_vetoC, by decide⟩

/-! ## C-0-ADM-META (N1) and C-6-IC -/

/-- **`n1_meta_literal_R` on the L0C machine.** -/
theorem n1_meta_literal_RC :
    mcC ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.lit 8))] [8] = .inadmissible ∧
    mcC ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.lit 8))] [9] = .unauthorized 1 ∧
    mcC ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.ph 0 0))] [8] =
      .ok ⟨ρN.F ++ [.op 8 1 codeN, .seal 7 8], ρN.alloc ++ [8]⟩ [8] ∧
    mcC ρN 1 [.base (.installOp codeN), .base (.seal (.lit 7) (.ph 0 0))] [9] =
      .ok ⟨ρN.F ++ [.op 9 1 codeN, .seal 7 9], ρN.alloc ++ [9]⟩ [9] ∧
    Reachable ρN := ⟨rfl, rfl, rfl, rfl, Steps.single (.mc 1 _ _ e_step0C)⟩

/-- **`Cex.c13` on the L0C machine** (installation check of a minted, still-present guard; a
guard removed in the same batch is not checked). Labels are operation indices. -/
theorem c13C :
    mcC ρN 1 [.base (.installGuard somePost7 (.lit SELF))] [8] = .install [0] ∧
    mcC ρN 1 [.base (.installGuard somePost7 (.lit SELF)), .base (.removeGuard (.ph 0 0))] [8] =
      .ok ⟨ρN.F, ρN.alloc ++ [8]⟩ [8] := ⟨rfl, rfl⟩

open Quintessence.C45.Cex (kappa1 kappa2) in
/-- **`install_label_indices` on the L0C machine.** -/
theorem install_label_indicesC :
    admissibleMR genesis kappa1 [7, 8] = true ∧
    mcC genesis 1 kappa1 [7, 8] = .install [1] ∧
    Quintessence.C45.respOf (mcC genesis 1 kappa1 [7, 8]) = .install [1] ∧
    (Quintessence.C45.respOf (mcC genesis 1 kappa1 [7, 8])).idents = [] := ⟨rfl, rfl, rfl, rfl⟩

open Quintessence.C45.Cex (kappa1 kappa2) in
/-- **`s1_no_remint` on the L0C machine.** -/
theorem s1_no_remintC :
    admissibleMR genesis kappa2 [8] = true ∧
    mcC genesis 2 kappa2 [8] = .ok ⟨[.rel 8 2 .owner [.int]], genesisIds ++ [8]⟩ [8] ∧
    (∀ i ∈ (Quintessence.C45.respOf (mcC genesis 1 kappa1 [7, 8])).idents,
      i ∉ (Quintessence.C45.respOf (mcC genesis 2 kappa2 [8])).idents) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi; simp [install_label_indicesC.2.2.2] at hi

/-! ## B-T2b-a-meta and B-T2c-reach non-vacuity -/

/-- **`mint_renaming_repaired` on the L0C machine**: a slot key is moved (ζ·ops ≠ ops), both
choices admitted, and the result for the renamed choice is the renamed result. -/
theorem mint_renaming_repairedC :
    PermFixGen (swapF 7 1000) ∧
    KMapRun.script.map (MetaOpR.ren (swapF 7 1000)) ≠ KMapRun.script ∧
    mcC genesis Quintessence.C44.Acc.pK KMapRun.script [7, 8, 9, 10] =
      .ok (Quintessence.C44.Acc.σ0 7 8 9 10) [7, 8, 9, 10] ∧
    mcC genesis Quintessence.C44.Acc.pK KMapRun.script [1000, 8, 9, 10] =
      Quintessence.C45.Acc.MRes.ren5 (swapF 7 1000) (mcC genesis Quintessence.C44.Acc.pK KMapRun.script [7, 8, 9, 10]) := by
  have hP : PermFixGen (swapF 7 1000) := swapF_perm (by decide) (by decide)
  have hfix : ∀ i ∈ (genesis : P2.St).alloc ++ live L0 (genesis : P2.St).F ++ litsR KMapRun.script,
      swapF 7 1000 i = i := by decide
  refine ⟨hP, (Quintessence.C45.Acc.Cex.mint_renaming_repaired).2.2.1, kmap_stepC, ?_⟩
  exact mintRenamingRC (swapF 7 1000) hP genesis _ _ [7, 8, 9, 10] hfix

/-- **`reachable_ren_instance` on the L0C machine.** -/
theorem reachable_ren_instanceC :
    Reachable (Quintessence.C44.Acc.σ0 7 8 9 10) ∧
    Reachable (State.ren (swapF 7 5000) (Quintessence.C44.Acc.σ0 7 8 9 10)) ∧
    State.ren (swapF 7 5000) (Quintessence.C44.Acc.σ0 7 8 9 10) ≠ Quintessence.C44.Acc.σ0 7 8 9 10 := by
  have hR : Reachable (Quintessence.C44.Acc.σ0 7 8 9 10) := Steps.single (.mc _ _ _ kmap_stepC)
  refine ⟨hR, reachable_renC (swapF_perm (by decide) (by decide)) hR, fun h => ?_⟩
  have := congrArg State.alloc h
  revert this
  decide

/-- **Non-vacuity of `no_store_wide_brickL` / `inv_metaL`**: their hypotheses hold on the
L0C-reachable `ρE2`. -/
theorem no_brick_instanceC : ∃ σ', Step ρE2 σ' ∧ σ' ≠ ρE2 := no_store_wide_brickC ρE2

/-! ## C-0-ADM-INV and B-T2b-a-inv vectors at `L0C` -/

/-- **C-0-ADM-INV vector at `L0C`**: choice `12` is inadmissible (`12 ∈ live(F)`), `13` admitted. -/
theorem choice_dependence_inadmissibleC :
    invoke L0C σC 2 10 [] [] z12 = .inadmissible ∧
    invoke L0C σC 2 10 [] [] z13 = .ok ⟨σC.F ++ [.user 8 [.id 13]], σC.alloc ++ [13]⟩ [(0, [], 13)] [] :=
  ⟨rfl, rfl⟩

/-- **MC-T2b(a) invocation check at `L0C`** (C43 `mint_renaming_check`). -/
theorem mint_renaming_checkC :
    State.ren swap1314 σC = σC ∧
    invoke L0C σC 2 10 [] [] (fun _ => 14) = Res.ren swap1314 (invoke L0C σC 2 10 [] [] z13) := ⟨rfl, rfl⟩

end Quintessence.C412.Cex
