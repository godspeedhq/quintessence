import Quintessence.C412.TmplThNV
import Quintessence.C413.HistE

/-!
# F-026, part 11: MC-T11(ii) under ν = up-to-veto on the L0E machine (L-95, row B-T11-utv)

Status: **Machine-checked.**

`C412.ThNV.thnv_regFI_utv_ownerC` is stated on `AccROC` (L0C). Here the same statement on the
L0E machine: `AccROE` is `AccRCW` (= F-025's `C412.AccRCE`, FS-0's class read with `invoke L0E`)
restricted to owner scripts. The proof is the every-L reduction (`thnv_traj_existsRL`,
`thnv_trajRL`) at `L0E`, with `Utv.utv_sigma0_no_granted_guardL` at `L0E` (every Γ).

* `accRKE_castInv`, `AccROE`, **`thnv_regFI_utv_ownerE`** (every τ, κ, ν, Γ; every allocator
  of the class);
* non-vacuity: `kmapE_noGrantedGuard`, `kmapE_noGrantedGuard_A0C` (the σ₀ premise for K_map on
  L0E, allocator `A₀ᶜ`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C413.ThNVE

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C47.Block (NoGrantedGuard RegFI Spec.withInv Tmpl.castInv)
open Quintessence.C49 (ScriptByOwner metaCommitRL runCL KReachRL instantiateL A2RL A3L A4L)
open Quintessence.C412 (L0E)
open Quintessence.C412.WC (AdmAllocE)
open Quintessence.C412.ThNV (TrajL thnv_traj_existsRL thnv_trajRL)
open Quintessence.C413.HistE (AccRKE mrE)

/-- `Inv_RegF` dropped from an `AccRKE` witness (C47's `acc_inv_weaken`). -/
theorem accRKE_castInv {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {f : Int → Int} {K0 : Tmpl (RegFI f)}
    (hK0 : AccRKE τ κ ν Γ (RegFI f) K0) : AccRKE τ κ ν Γ (Spec.withInv (RegFI f) []) (Tmpl.castInv K0 []) := by
  intro A hA
  obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK0 A hA
  exact ⟨θ, σ₀, h1, ⟨h2.init, h2.vk, h2.seals, h2.strictG⟩,
    ⟨h3.local_, fun σ hσ => Quintessence.C47.Block.sigma_withInv (fun I hI => by cases hI) (h3.defined σ hσ),
      h3.equiv, h3.ents⟩,
    h4, h5, h6, h7, fun hk => ⟨⟨(h8 hk).1.inj, (h8 hk).1.sub, (h8 hk).1.rel, (h8 hk).1.ent, (h8 hk).1.entNeeded⟩,
      fun I hI => by cases hI⟩, h9, h10⟩

/-- FS-14 on the L0E machine (FS-0's class read on the machine), owner scripts. -/
def AccROE (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, ScriptByOwner K ∧ AccRKE τ κ ν Γ S K

/-- **MC-T11 (ii) for every ν and every Γ on the L0E machine** (row B-T11-utv). -/
theorem thnv_regFI_utv_ownerE {f : Int → Int} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St}
    (hacc : AccROE τ κ ν Γ (RegFI f)) {A : Allocator} (hA : AdmAllocE A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiateL L0E mrE Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, TrajL L0E K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, TrajL L0E K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L0E.evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K0, hpK, hK0⟩ := hacc
  have hKc := accRKE_castInv hK0
  have hpKc : ScriptByOwner (Tmpl.castInv K0 []) := hpK
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hKc A hA
  have hX := Quintessence.C412.Utv.utv_sigma0_no_granted_guardL hpKc hI h0
  exact ⟨Tmpl.castInv K0 [], θ, σ₀, hI, thnv_traj_existsRL hA.2 h0 h2 h3 (fun _ => hX), thnv_trajRL h0 h2 h4⟩

/-! ## Non-vacuity -/

/-- The σ₀ premise for `K_map` from `σ_g` on L0E, every allocator of the class. -/
theorem kmapE_noGrantedGuard {A : Allocator} (hA : AdmAllocE A) :
    ∃ θ σ₀, instantiateL L0E mrE genesis Quintessence.C44.Acc.KMap A = some (θ, σ₀) ∧
      NoGrantedGuard (Quintessence.C44.Acc.KMap.VKθ θ) σ₀ := by
  obtain ⟨m, o1, o2, c, hg, _, hI⟩ :=
    Quintessence.C412.E.Acc.instantiateCE_KMap ((Quintessence.C412.WC.admAllocE_iff A).1 hA)
  exact ⟨_, _, hI, Quintessence.C412.Utv.utv_sigma0_no_granted_guardL (τ := .frozen) (ν := .strict)
    Quintessence.C49.kmap_scriptByOwner hI (Quintessence.C44.Acc.a0_kmap hg)⟩

theorem kmapE_noGrantedGuard_A0C :
    ∃ θ σ₀, instantiateL L0E mrE genesis Quintessence.C44.Acc.KMap Quintessence.C411.Alloc0C = some (θ, σ₀) ∧
      NoGrantedGuard (Quintessence.C44.Acc.KMap.VKθ θ) σ₀ :=
  kmapE_noGrantedGuard ((Quintessence.C412.WC.admAllocE_iff _).2 Quintessence.C411.admAllocC_A0C)

end Quintessence.C413.ThNVE
