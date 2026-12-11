import Quintessence.C44.Accommodation2.ThG

/-!
# Th-G instance: S_KV via K_map (F-013 `acc_kv_kmap`)

Status: **Machine-checked.**

* `accK_kmap`: `K_map` witnesses `A^{frozen,strict,strict}(F₄.₄, M, σ_g, S_KV)`.
* `kfix_kmap`: `KFix K_map π` iff π fixes the finite list `kvIds` (script Idents incl.
  batch slot key `MAPS`, template slot names `SM, SPUT, SREM, STKV`, query heads).
* `thG_kv`: the FS-15 G1b observer equation for S_KV, every admissible allocator,
  every K-reachable state, every permutation fixing `Gen ∪ kvIds`.
* `thG_kv_nonvacuous`: with `A₀` (mints `7,8,9,10`), π = (7 5000) satisfies every
  hypothesis and moves the map head `θ`-value (π∘θ ≠ θ, π·σ₀ ≠ σ₀).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.ThG

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

/-- `K_map` witnesses the accommodation (the body of `acc_kv_kmap`). -/
theorem accK_kmap : AccK mrunR .frozen .strict .strict genesis SKV KMap := by
  intro A hA
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiate_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := Steps.single (.mc pK _ _ hrun)
  have hsub : ∀ σ, KReach mrunR A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub,
    a4_core hg hr0 hsub, a5_kmap, fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  intro σ hσ κ σ' outs _ hrun'
  exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

/-- Every Ident written in `K_map`. -/
def kvIds : List Nat :=
  scIds (.mc pK KMapRun.script) ++ [SM] ++ Query.idents (qGetM SM) ++ Query.idents (qKeysM SM)

theorem kfix_kmap {π : Nat → Nat} (h : ∀ x ∈ kvIds, π x = x) : KFix KMap π := by
  refine ⟨fun c hc x hx => ?_, fun x hx => ?_, fun q x hx => ?_⟩
  · simp only [KMap, List.mem_singleton] at hc
    subst hc
    exact h x (by simp only [kvIds, List.mem_append]; exact Or.inl (Or.inl (Or.inl hx)))
  · simp only [KMap, List.mem_singleton] at hx
    exact h x (by simp only [kvIds, List.mem_append, List.mem_singleton]; exact Or.inl (Or.inl (Or.inr hx)))
  · cases q with
    | get => exact h x (by simp only [kvIds, List.mem_append]; exact Or.inl (Or.inr hx))
    | keys => exact h x (by simp only [kvIds, List.mem_append]; exact Or.inr hx)

theorem inpQ_kmap (π : Nat → Nat) : InpQEquiv KMap π := fun _ _ => rfl

theorem obsResp_kv : ObsResp SKV := by
  intro q s t a h
  right
  cases q with
  | get => exact SetEq.dedup (SetEq.filterMap _ (h MAPR))
  | keys => exact SetEq.dedup (SetEq.filterMap _ (h MAPR))

/-- **Th-G for S_KV (MC-T10b instance).** -/
theorem thG_kv {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St}
    (hI : instantiate mrunR genesis KMap A = some (θ, σ₀))
    {σ : St} (hσ : KReach mrunR A .frozen KMap.pK (KMap.VKθ θ) σ₀ σ)
    {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hK : ∀ x ∈ kvIds, π x = x)
    (q : KVOb) (arg : List Val) (hs : sortsMatch (SKV.argQ q) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (SKV.obs q ((KMap.alpha θ σ).ren π) (arg.map (Val.ren π))) (SOut.ren π (SKV.obs q (KMap.alpha θ σ) arg)) :=
  thG_obs_clean accK_kmap obsResp_kv hA hI hσ hP
    (fun i hi => by
      rcases List.mem_append.1 hi with h | h
      · exact hG i h
      · exact hG i h)
    (genesis_fix hG) (kfix_kmap hK) q arg (inpQ_kmap π q arg) hs ha

/-! ## Non-vacuity -/

theorem alloc0_kmap : instantiate mrunR genesis KMap Alloc0 = some (thK 7 8 9 10, σ0 7 8 9 10) := by
  decide

theorem kvIds_fix : ∀ x ∈ kvIds, swapF 7 5000 x = x := by decide

theorem thG_kv_nonvacuous :
    AdmAlloc Alloc0 ∧ instantiate mrunR genesis KMap Alloc0 = some (thK 7 8 9 10, σ0 7 8 9 10) ∧
    Perm (swapF 7 5000) ∧ (∀ i ∈ genesisIds, swapF 7 5000 i = i) ∧ (∀ x ∈ kvIds, swapF 7 5000 x = x) ∧
    thetaRen (swapF 7 5000) (thK 7 8 9 10) ≠ thK 7 8 9 10 ∧
    State.ren (swapF 7 5000) (σ0 7 8 9 10) ≠ σ0 7 8 9 10 := by
  have hp := swapF_perm (a := 7) (b := 5000) (by decide) (by decide)
  refine ⟨admAlloc_A0, alloc0_kmap, ⟨hp.1, hp.2.1⟩, hp.2.2, kvIds_fix, by decide, fun h => ?_⟩
  have := congrArg State.alloc h
  revert this
  decide

end Quintessence.C44.ThG
