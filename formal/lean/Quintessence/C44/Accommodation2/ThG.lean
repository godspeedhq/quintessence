import Quintessence.C44.Accommodation2.ThGDec

/-!
# Th-G (MC-T10b, FS-15 G1b, observer half) on Model-C4.4

Status: **Machine-checked.**

`thG_obs`: if K witnesses `A^{frozen,κ,ν}(F₄.₄, M, Γ, S)` (`AccK`), then for every
admissible allocator A (θ = θ_A, σ₀ = σ₀(A)), every K-reachable σ, every observer
q and well-sorted allocated argument, and every permutation π that fixes `Gen`,
fixes Γ (`π·Γ = Γ`) and fixes the Idents written in K (`KFix`: script literals,
batch slot keys, template slot names, `V_K` slot names, the idents of every `Q_q`),
with `in_q` equivariant:

  `q(α(π∘θ, π·σ), π·arg) ≡ π·q(α(θ, σ), arg)`              (OutEq)

and, with A1(iii) (π fixing `Alloc(Γ) ∪ Gen`) and observers respecting `SEq`
(`ObsResp`), `q(π·α(θ,σ), π·arg) ≡ π·q(α(θ,σ), arg)` (`thG_obs_clean`).

Route: closure lemma (ThGRen: `π·σ` is K-reachable under `conjA π A`, whose
instantiation is `(π∘θ, π·σ₀)`), then A4 for `conjA π A` at `π·σ`, `evalQ_ren`,
`Dec.runQ_ren`, A4 for A at σ.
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

/-- The body of `Acc` for a fixed template K (`Acc ↔ ∃ K, AccK`, by `rfl`). -/
def AccK (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Spec) (K : Tmpl S) : Prop :=
  ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiate mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem acc_iff_accK (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Spec) :
    Acc mr τ κ ν Γ S ↔ ∃ K, AccK mr τ κ ν Γ S K := Iff.rfl

/-- **`KFix K π`** (Tmpl well-formedness w.r.t. π): π fixes every Ident written in K —
the script (`ScriptFix`), the `V_K` slot names, and the Idents of every `Q_q`. -/
def KFix {S : Spec} (K : Tmpl S) (π : Nat → Nat) : Prop :=
  ScriptFix K π ∧ (∀ x ∈ K.VK, π x = x) ∧ ∀ q, ∀ x ∈ Query.idents (K.Q q), π x = x

/-- `in_q` is equivariant (Tmpl well-formedness). -/
def InpQEquiv {S : Spec} (K : Tmpl S) (π : Nat → Nat) : Prop :=
  ∀ q arg, K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π)

/-- Observers respect `SEq` (Spec well-formedness: observers are functions of the
τ_S-structure, not of its list presentation). -/
def ObsResp (S : Spec) : Prop :=
  ∀ q s t a, SEq s t → S.obs q s a = S.obs q t a ∨ OutEq (S.obs q s a) (S.obs q t a)

theorem argIds_ren (π : Nat → Nat) (arg : List Val) : argIds (arg.map (Val.ren π)) = (argIds arg).map π := by
  unfold argIds; exact filterMap_ident_ren π arg

section Main
variable {S : Spec} {K : Tmpl S} {π : Nat → Nat}

theorem VKθ_ren (hV : ∀ x ∈ K.VK, π x = x) (θ : Theta) : K.VKθ (thetaRen π θ) = (K.VKθ θ).map π := by
  unfold Tmpl.VKθ Tmpl.inst
  rw [List.map_map]
  exact List.map_congr_left (fun x hx => instS_ren K.slots θ (hV x hx))

theorem Q_ren {q : S.Ob} (hQ : ∀ x ∈ Query.idents (K.Q q), π x = x) (θ : Theta) :
    Query.ren (K.inst (thetaRen π θ)) (K.Q q) = Query.ren π (Query.ren (K.inst θ) (K.Q q)) := by
  rw [Query.ren_comp]
  exact Query.ren_congr_idents (fun i hi => instS_ren K.slots θ (hQ i hi))

/-- **Th-G, observer half (raw form).** -/
theorem thG_obs {mr : MRun} {κ : Kap} {ν : Nu} {Γ : St} (hK : AccK mrunR .frozen κ ν Γ S K)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrunR Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReach mrunR A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  obtain ⟨θ, σ1, hI1, -, -, -, -, hA4, -⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, -, -, -, -, hB4, -⟩ := hK (conjA π A) (admAlloc_conj hP hG hA)
  rw [instantiate_conj hP hG hΓ hF.1 hI] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  have hσ' := kreach_conj hP hG (VK' := K.VKθ (thetaRen π θ)) hσ
  have h1 := hA4 σ hσ q arg hs ha
  have h2 := hB4 (State.ren π σ) hσ' q (arg.map (Val.ren π)) (by rw [sortsMatch_ren]; exact hs) (by
    intro i hi
    rw [argIds_ren] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (List.mem_map.2 ⟨j, ha j hj, rfl⟩ : π j ∈ σ.alloc.map π))
  have hR : evalQ (Query.ren (K.inst (thetaRen π θ)) (K.Q q)) (progS (State.ren π σ).F (K.VKθ (thetaRen π θ)))
      (obsParams (K.inpQ q (arg.map (Val.ren π)))) =
      renLL π (evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ q arg))) := by
    rw [Q_ren (hF.2.2 q), VKθ_ren hF.2.1, hin,
      show obsParams ((K.inpQ q arg).map (Val.ren π)) = renP π (obsParams (K.inpQ q arg)) from rfl]
    exact evalQ_ren hP.1 (progS_ren hP.1 σ.F (K.VKθ θ)) _ _
  rw [hR, Dec.runQ_ren hP.1] at h2
  exact OutEq.trans (OutEq.symm h2) (OutEq.ren π h1)

/-- **Th-G, observer half (FS-15 G1b form).** -/
theorem thG_obs_clean {κ : Kap} {ν : Nu} {Γ : St} (hK : AccK mrunR .frozen κ ν Γ S K) (hO : ObsResp S)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrunR Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReach mrunR A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q ((K.alpha θ σ).ren π) (arg.map (Val.ren π))) (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := thG_obs (mr := mrunR) hK hA hI hσ hP hG hΓ hF q arg hin hs ha
  obtain ⟨θ, σ1, hI1, -, hA1, -⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  have he := hA1.equiv π hP hfix σ
  rcases hO q _ _ (arg.map (Val.ren π)) he.symm with e | e
  · rw [e]; exact h
  · exact OutEq.trans e h

end Main

theorem genesis_fix {π : Nat → Nat} (hG : ∀ i ∈ genesisIds, π i = i) : State.ren π (genesis : St) = genesis := by
  show (⟨[], genesisIds.map π⟩ : St) = ⟨[], genesisIds⟩
  congr 1
  conv => rhs; rw [← List.map_id genesisIds]
  exact List.map_congr_left hG


end Quintessence.C44.ThG
