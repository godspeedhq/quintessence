import Quintessence.C45.Acc.Defs
import Quintessence.C44.Accommodation2.TBMain
import Quintessence.C44.Accommodation2.GRHist
import Quintessence.C44.Accommodation2.ThGKV
import Quintessence.C44.Accommodation2.ThGCl
import Quintessence.C44.Accommodation2.ThGOp

/-!
# `port_acc2`: F-015's results on Model-C4.5 (F-017)

Status: **Machine-checked.** Every statement below is about Model-C4.5:
`AccR mrun5` (resolved owner-mode exclusions, `metaCommitR5` with `install` over
operation indices), `instantiate mrun5`, `KReachR mrun5`, and, for history
allocators, `AccHR` (`runScriptH5`, `KReachHR`, `runCH5`).

Route (C-4.6 re-check rule (3)): F-015's proofs inspect no `install` payload and no
meta-commit response, so they transport along
* `accR_mrun5_iff`, `accR_frozen_iff` (C45/Model), `accRK_frozen_iff` (Acc/Defs):
  frozen `AccR mrun5` = Model-C4.4 `Acc mrunR`;
* `instantiate_mrun5`, `kreach5_frozen_iff`;
* `accHR_frozen_iff`: frozen `AccHR` = F-013's `AccH`.

| C-4.6 row | Model-C4.5 name |
|---|---|
| B-T23 (MC-T23) | `acc_tb5`, `acc_tb_hist5`, `tb_nonvacuous5` |
| B-T20 (MC-T20) | `acc_gr5`, `acc_gr_hist5`, `gr_absent5`, `gr_nonvacuous5` |
| B-T12 (MC-T12′) | `acc_kv_kmap5` (F-014), `acc_kv_kmap_hist5'` (`AccHR`) |
| B-T10b (MC-T10b) | `thG_obs5`, `thG_obs_clean5`, `thG_kv5`, `thG_kv_nonvacuous5`; closure `kreach_conj5`, `instantiate_conj5` |
| B-T10b-op | `thG_op_ok5` |
| B-T10c (MC-T10c) | `not_acc_cl5`, `not_acc_cl_lt5` |
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C45.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## S_TB (MC-T23) -/

/-- **MC-T23 on Model-C4.5**: `S_TB` is accommodated by `K_tb`; frozen,
transparent, strict, Γ = σ_g, every admissible state-based allocator. -/
theorem acc_tb5 : AccR mrun5 .frozen .transparent .strict genesis C44.Acc2.STB :=
  accR_mrun5_iff.2 (accR_frozen_iff.2 C44.Acc2.acc_tb)

/-- **MC-T23 on Model-C4.5, FS-0 history allocators.** -/
theorem acc_tb_hist5 : AccHR .frozen .transparent .strict genesis C44.Acc2.STB :=
  accHR_frozen_iff.2 C44.Acc2.acc_tb_hist

/-- `K_tb` witnesses `acc_tb` (F-015's body, stated for the template). -/
theorem accK_tb : C44.ThG.AccK mrunR .frozen .transparent .strict genesis C44.Acc2.STB C44.Acc2.KTB := by
  intro A hA
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := C44.Acc2.instantiate_KTB hA
  have hr0 : C44.Reachable (C44.Acc2.σTB R T oI oU oD g1 g2 g3) := C44.Steps.single (.mc C44.Acc.pK _ _ hrun)
  have hsub : ∀ σ, KReach mrunR A .frozen C44.Acc2.KTB.pK (C44.Acc2.KTB.VKθ (C44.Acc2.thT R T oI oU oD g1 g2 g3))
      (C44.Acc2.σTB R T oI oU oD g1 g2 g3) σ → C44.Acc2.R0 R T oI oU oD g1 g2 g3 σ :=
    fun σ h => C44.Acc.steps_of_kreach h
  refine ⟨_, _, hI, C44.Acc2.a0_tb hg, C44.Acc2.a1_core hg hr0 hsub, ?_,
    C44.Acc2.a3_core hg hr0 hsub, C44.Acc2.a4_core hg hr0 hsub, ?_,
    fun _ => ⟨C44.Acc2.t1_core hg hr0 hsub, C44.Acc2.t2_tb⟩, (by intro h; cases h), C44.Acc2.lam_tb⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact C44.Acc2.a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (C44.Acc.admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact C44.Acc2.a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (C44.Acc.admC_of_runC hrun')

/-- **`K_tb` witnesses MC-T23 on Model-C4.5** (the template of the TB vectors). -/
theorem accRK_tb5 : AccRK mrun5 .frozen .transparent .strict genesis C44.Acc2.STB C44.Acc2.KTB :=
  accRK_frozen_iff.2 accK_tb

theorem tb_nonvacuous5 :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ R T oI oU oD g1 g2 g3,
      instantiate mrun5 genesis C44.Acc2.KTB A =
        some (C44.Acc2.thT R T oI oU oD g1 g2 g3, C44.Acc2.σTB R T oI oU oD g1 g2 g3) ∧
      (∃ σ₁ z, KReachR mrun5 A .frozen C44.Acc2.KTB.pK (C44.Acc2.KTB.VKθ (C44.Acc2.thT R T oI oU oD g1 g2 g3))
          (C44.Acc2.σTB R T oI oU oD g1 g2 g3) σ₁ ∧
        z ∈ C44.Acc2.STB.ents (C44.Acc2.KTB.alpha (C44.Acc2.thT R T oI oU oD g1 g2 g3) σ₁) ∧
        [Val.id z, .str [107], .int 5] ∈ C44.Acc2.KTB.alpha (C44.Acc2.thT R T oI oU oD g1 g2 g3) σ₁ C44.Acc2.ROW ∧
        [Val.int 5] ∈ rows σ₁.F T) ∧
      (∀ p zf, invoke L0 (C44.Acc2.σTB R T oI oU oD g1 g2 g3) p oU [.id R, .int 0] [] zf = .fail C44.Acc2.absentL) := by
  refine ⟨C44.Acc2.tb_nonvacuous.1, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hI, ⟨σ₁, z, hk, h1, h2, h3⟩, hf⟩ := C44.Acc2.tb_nonvacuous.2 A hA
  exact ⟨R, T, oI, oU, oD, g1, g2, g3, by rw [instantiate_mrun5]; exact hI,
    ⟨σ₁, z, kreach5_frozen_iff.2 hk, h1, h2, h3⟩, hf⟩

/-! ## S_GR (MC-T20) -/

/-- **MC-T20 on Model-C4.5**: frozen, strictly transparent, strict. -/
theorem acc_gr5 : AccR mrun5 .frozen .strict .strict genesis C44.AccGR.SGR :=
  accR_mrun5_iff.2 (accR_frozen_iff.2 C44.AccGR.acc_gr)

/-- **MC-T20 on Model-C4.5, FS-0 history allocators.** -/
theorem acc_gr_hist5 : AccHR .frozen .strict .strict genesis C44.AccGR.SGR :=
  accHR_frozen_iff.2 C44.AccGR.acc_gr_hist

/-- `K_gr` witnesses `acc_gr` (F-015's body, stated for the template). -/
theorem accK_gr : C44.ThG.AccK mrunR .frozen .strict .strict genesis C44.AccGR.SGR C44.AccGR.KGr := by
  intro A hA
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := C44.AccGR.instantiate_KGr hA
  have hr0 : C44.Reachable (C44.AccGR.σG v e aV rV aE rE c1 c2) := C44.Steps.single (.mc C44.Acc.pK _ _ hrun)
  have hsub : ∀ σ, KReach mrunR A .frozen C44.AccGR.KGr.pK (C44.AccGR.KGr.VKθ (C44.AccGR.thG v e aV rV aE rE c1 c2))
      (C44.AccGR.σG v e aV rV aE rE c1 c2) σ → C44.AccGR.R0 v e aV rV aE rE c1 c2 σ :=
    fun σ h => C44.Acc.steps_of_kreach h
  refine ⟨_, _, hI, C44.AccGR.a0_gr hg, C44.AccGR.a1_core hg hr0 hsub, ?_,
    C44.AccGR.a3_core hg hr0 hsub, C44.AccGR.a4_core hg hr0 hsub, ?_,
    fun _ => ⟨C44.AccGR.t1_core hg hr0 hsub, C44.AccGR.t2_gr⟩, fun _ => C44.AccGR.strict_gr, C44.AccGR.lam_gr⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact C44.AccGR.a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (C44.Acc.admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact C44.AccGR.a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (C44.Acc.admC_of_runC hrun')

/-- **`K_gr` witnesses MC-T20 on Model-C4.5.** -/
theorem accRK_gr5 : AccRK mrun5 .frozen .strict .strict genesis C44.AccGR.SGR C44.AccGR.KGr :=
  accRK_frozen_iff.2 accK_gr

/-- **MC-T20's absent-entity clauses on Model-C4.5** (every admissible allocator,
every K-reachable state of `Runs_frozen`). -/
theorem gr_absent5 {A : Allocator} (hA : AdmAlloc A) :
    ∃ θ σ₀, instantiate mrun5 genesis C44.AccGR.KGr A = some (θ, σ₀) ∧
      ∀ σ, KReachR mrun5 A .frozen C44.AccGR.KGr.pK (C44.AccGR.KGr.VKθ θ) σ₀ σ →
        (∀ h ∈ C44.AccGR.KGr.VKθ θ, h ∈ σ.alloc ∧ h ∉ C44.AccGR.SGR.ents (C44.AccGR.KGr.alpha θ σ)) ∧
        ∀ x ∈ σ.alloc, x ∉ C44.AccGR.SGR.ents (C44.AccGR.KGr.alpha θ σ) →
          (∀ p zf, invoke L0 σ p (C44.AccGR.KGr.inst θ (C44.AccGR.KGr.tau .removeVertex)) [.id x] [] zf =
            .fail C44.AccGR.absentL) ∧
          (∀ p l y zf, y ∈ σ.alloc →
            invoke L0 σ p (C44.AccGR.KGr.inst θ (C44.AccGR.KGr.tau .addEdge)) [.id x, .str l, .id y] [] zf =
              .fail C44.AccGR.absentL ∧
            invoke L0 σ p (C44.AccGR.KGr.inst θ (C44.AccGR.KGr.tau .addEdge)) [.id y, .str l, .id x] [] zf =
              .fail C44.AccGR.absentL) ∧
          evalQ (Query.ren (C44.AccGR.KGr.inst θ) (C44.AccGR.KGr.Q .label))
            (progS σ.F (C44.AccGR.KGr.VKθ θ)) (obsParams [.id x]) = [] ∧
          evalQ (Query.ren (C44.AccGR.KGr.inst θ) (C44.AccGR.KGr.Q .outEdges))
            (progS σ.F (C44.AccGR.KGr.VKθ θ)) (obsParams [.id x]) = [] := by
  obtain ⟨θ, σ₀, hI, h⟩ := C44.AccGR.gr_absent hA
  exact ⟨θ, σ₀, by rw [instantiate_mrun5]; exact hI, fun σ hk => h σ (kreach5_frozen_iff.1 hk)⟩

theorem gr_nonvacuous5 :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ v e aV rV aE rE c1 c2,
      instantiate mrun5 genesis C44.AccGR.KGr A =
        some (C44.AccGR.thG v e aV rV aE rE c1 c2, C44.AccGR.σG v e aV rV aE rE c1 c2) ∧
      (∃ σ₂ z, KReachR mrun5 A .frozen C44.AccGR.KGr.pK (C44.AccGR.KGr.VKθ (C44.AccGR.thG v e aV rV aE rE c1 c2))
          (C44.AccGR.σG v e aV rV aE rE c1 c2) σ₂ ∧
        z ∈ C44.AccGR.SGR.ents (C44.AccGR.KGr.alpha (C44.AccGR.thG v e aV rV aE rE c1 c2) σ₂) ∧
        [Val.id z, .str [120], .id z] ∈ C44.AccGR.KGr.alpha (C44.AccGR.thG v e aV rV aE rE c1 c2) σ₂ C44.AccGR.EDGE) ∧
      (∀ p zf, invoke L0 (C44.AccGR.σG v e aV rV aE rE c1 c2) p rV [.id v] [] zf = .fail C44.AccGR.absentL) := by
  refine ⟨C44.AccGR.gr_nonvacuous.1, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hI, ⟨σ₂, z, hk, h1, h2⟩, hf⟩ := C44.AccGR.gr_nonvacuous.2 A hA
  exact ⟨v, e, aV, rV, aE, rE, c1, c2, by rw [instantiate_mrun5]; exact hI,
    ⟨σ₂, z, kreach5_frozen_iff.2 hk, h1, h2⟩, hf⟩

/-! ## S_KV (MC-T12′): the history form on Model-C4.5's own relation -/

theorem acc_kv_kmap_hist5' : AccHR .frozen .strict .strict genesis SKV :=
  accHR_frozen_iff.2 C44.Acc.acc_kv_kmap_hist

/-- **`K_map` witnesses MC-T12′ on Model-C4.5.** -/
theorem accRK_kmap5 : AccRK mrun5 .frozen .strict .strict genesis SKV C44.Acc.KMap :=
  accRK_frozen_iff.2 C44.ThG.accK_kmap

/-! ## Th-G (MC-T10b) on Model-C4.5 -/

section ThG
variable {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat}

/-- **Closure lemma on Model-C4.5** (frozen run class): a K-run of `A`, renamed by a
permutation fixing `Gen`, is a K-run of the conjugate allocator `π∘A∘π⁻¹`. -/
theorem kreach_conj5 (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) {A : Allocator} {pK : Nat}
    {VK VK' : List Nat} {σ₀ σ : St} (h : KReachR mrun5 A .frozen pK VK σ₀ σ) :
    KReachR mrun5 (C44.ThG.conjA π A) .frozen pK VK' (State.ren π σ₀) (State.ren π σ) :=
  kreach5_frozen_iff.2 (C44.ThG.kreach_conj hP hG (kreach5_frozen_iff.1 h))

/-- Instantiation under the conjugate allocator, on Model-C4.5. -/
theorem instantiate_conj5 (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) {A : Allocator} {Γ : St}
    (hΓ : State.ren π Γ = Γ) (hF : C44.ThG.ScriptFix K π) {θ : Theta} {σ₀ : St}
    (hI : instantiate mrun5 Γ K A = some (θ, σ₀)) :
    instantiate mrun5 Γ K (C44.ThG.conjA π A) = some (C44.ThG.thetaRen π θ, State.ren π σ₀) := by
  rw [instantiate_mrun5] at hI ⊢
  exact C44.ThG.instantiate_conj hP hG hΓ hF hI

/-- **Th-G, observer half (raw form), on Model-C4.5** (MC-T10b, τ = frozen). -/
theorem thG_obs5 {κ : Kap} {ν : Nu} {Γ : St} (hK : AccRK mrun5 .frozen κ ν Γ S K)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : C44.ThG.KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (C44.ThG.thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  C44.ThG.thG_obs (mr := mrunR) (accRK_frozen_iff.1 hK) hA (by rw [← instantiate_mrun5]; exact hI)
    (kreach5_frozen_iff.1 hσ) hP hG hΓ hF q arg hin hs ha

/-- **Th-G, observer half (FS-15 G1b form), on Model-C4.5** (MC-T10b, τ = frozen). -/
theorem thG_obs_clean5 {κ : Kap} {ν : Nu} {Γ : St} (hK : AccRK mrun5 .frozen κ ν Γ S K)
    (hO : C44.ThG.ObsResp S)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ)
    (hF : C44.ThG.KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q ((K.alpha θ σ).ren π) (arg.map (Val.ren π))) (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  C44.ThG.thG_obs_clean (accRK_frozen_iff.1 hK) hO hA (by rw [← instantiate_mrun5]; exact hI)
    (kreach5_frozen_iff.1 hσ) hP hfix hΓ hF q arg hin hs ha

/-- **Th-G, operation half, realised `ok` outcomes, on Model-C4.5** (MC-T10b′(i)). -/
theorem thG_op_ok5 {κ : Kap} {Γ : St} (hK : AccRK mrun5 .frozen κ .strict Γ S K)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrun5 Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachR mrun5 A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ)
    (hF : C44.ThG.ScriptFix K π)
    (o : S.Op) (hτ : π (K.tau o) = K.tau o) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) :
    SEq (K.alpha (C44.ThG.thetaRen π θ) (State.ren π σ)) ((K.alpha θ σ).ren π) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (C44.ThG.thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren π) ∧ OutEq r₂ (SOut.ren π r₁) :=
  C44.ThG.thG_op_ok (accRK_frozen_iff.1 hK) hA (by rw [← instantiate_mrun5]; exact hI)
    (kreach5_frozen_iff.1 hσ) hP hfix hΓ hF o hτ arg hin hs ha p hp hex

end ThG

/-- **Th-G instance for `S_KV` on Model-C4.5.** -/
theorem thG_kv5 {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St}
    (hI : instantiate mrun5 genesis C44.Acc.KMap A = some (θ, σ₀))
    {σ : St} (hσ : KReachR mrun5 A .frozen C44.Acc.KMap.pK (C44.Acc.KMap.VKθ θ) σ₀ σ)
    {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hK : ∀ x ∈ C44.ThG.kvIds, π x = x)
    (q : KVOb) (arg : List Val) (hs : sortsMatch (SKV.argQ q) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (SKV.obs q ((C44.Acc.KMap.alpha θ σ).ren π) (arg.map (Val.ren π)))
      (SOut.ren π (SKV.obs q (C44.Acc.KMap.alpha θ σ) arg)) :=
  C44.ThG.thG_kv hA (by rw [← instantiate_mrun5]; exact hI) (kreach5_frozen_iff.1 hσ) hP hG hK q arg hs ha

theorem thG_kv_nonvacuous5 :
    AdmAlloc Alloc0 ∧
    instantiate mrun5 genesis C44.Acc.KMap Alloc0 = some (C44.Acc.thK 7 8 9 10, C44.Acc.σ0 7 8 9 10) ∧
    Perm (swapF 7 5000) ∧ (∀ i ∈ genesisIds, swapF 7 5000 i = i) ∧ (∀ x ∈ C44.ThG.kvIds, swapF 7 5000 x = x) ∧
    C44.ThG.thetaRen (swapF 7 5000) (C44.Acc.thK 7 8 9 10) ≠ C44.Acc.thK 7 8 9 10 ∧
    State.ren (swapF 7 5000) (C44.Acc.σ0 7 8 9 10) ≠ C44.Acc.σ0 7 8 9 10 := by
  obtain ⟨h1, h2, h3⟩ := C44.ThG.thG_kv_nonvacuous
  exact ⟨h1, by rw [instantiate_mrun5]; exact h2, h3⟩

/-! ## MC-T10c on Model-C4.5 -/

/-- **MC-T10c on Model-C4.5**: for every κ and every set-determined, duplicate-free
listing, `S_cl` is not accommodated (frozen, strict, Γ = σ_g). -/
theorem not_acc_cl5 {srt : List Nat → List Nat} (hs : C44.ThG.ListFn srt) (κ : Kap) :
    ¬ AccR mrun5 .frozen κ .strict genesis (C44.ThG.SCl srt) :=
  fun h => C44.ThG.not_acc_cl hs κ (accR_frozen_iff.1 (accR_mrun5_iff.1 h))

theorem not_acc_cl_lt5 (κ : Kap) : ¬ AccR mrun5 .frozen κ .strict genesis (C44.ThG.SCl C44.ThG.srtLt) :=
  not_acc_cl5 C44.ThG.listFn_lt κ

end Quintessence.C45.Acc
