import Quintessence.C411.ThGRenC
import Quintessence.C410.KMap

/-!
# F-024: Th-G, operation half (MC-T10b′(i)) on the corrected machine `L0C`

Status: **Machine-checked**, with one hypothesis made explicit (see below).

`AccKC Adm τ κ ν Γ S K` is the per-template body of FS-14 on the corrected machine over an
allocator class `Adm` (`AccRL L0C (metaCommitRL L0C)` is `∃ K, AccKC AdmAlloc …`, `accRC_iff`).

* `thG_op_okG` — for any class `Adm` closed under conjugation (`Adm (conjA π A)`), the
  conclusion of `thG_op_ok5` holds, provided the allocator's own `L0C` invocation of `τ(o)[θ]` at σ
  is not `inadmissible` (`hnad`).
* `thG_op_okC` — the `AccRC` form (`Adm = AdmAlloc`, closure by C44's `admAlloc_conj`), with `hnad`.
* `thG_op_okCC` — the `L0C`-class form (`AdmC` = F-024 6a's `AdmAllocC`; closure `admC_conj`),
  no extra hypothesis.
* `thG_op_kv_nonvacuousC` — every hypothesis (incl. `hnad`) discharged for S_KV / `K_map` on `L0C`.

Why `hnad` is a hypothesis: Model-C4.4's proof excludes A3's `inadmissible` disjunct by
`AdmAlloc`, whose clause reads `invoke L0`. On `L0C` the A3 disjunct reads `invoke L0C`; an
`inadmissible` verdict needs step 5 (`firstFail L0C`) to pass, and step 5 may pass under `L0C` while
failing under `L0` (TC guards), so `AdmAlloc` does not exclude it. Under the `L0C` class
(`invoke L0C … ≠ inadmissible`, `AdmC`) `hnad` is immediate (`thG_op_okCC`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C411.ThGC

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C44.ThG
open Quintessence.C48
open Quintessence.C49 (metaCommitRL runCL runScriptL instantiateL KReachRL A2RL A3L A4L A5RL AccRL)

/-- The per-template body of FS-14 on the corrected machine, over an allocator class `Adm`. -/
def AccKC (Adm : Allocator → Prop) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : Allocator, Adm A →
    ∃ θ σ₀, instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachRL L0C (metaCommitRL L0C) A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L0C θ (metaCommitRL L0C) A τ (KReachRL L0C (metaCommitRL L0C) A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L0C θ ν (KReachRL L0C (metaCommitRL L0C) A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L0C θ (KReachRL L0C (metaCommitRL L0C) A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L0C θ (metaCommitRL L0C) A τ (KReachRL L0C (metaCommitRL L0C) A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L0C (metaCommitRL L0C) A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem accRC_iff {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccRL L0C (metaCommitRL L0C) τ κ ν Γ S ↔ ∃ K, AccKC AdmAlloc τ κ ν Γ S K := Iff.rfl

/-- **Th-G, operation half (realised `ok` outcomes), corrected machine, any conjugation-closed
allocator class.** -/
theorem thG_op_okG {Adm : Allocator → Prop} {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat} {κ : Kap} {Γ : St}
    (hK : AccKC Adm .frozen κ .strict Γ S K)
    {A : Allocator} (hA : Adm A) (hconj : Adm (conjA π A)) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0C (metaCommitRL L0C) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : ScriptFix K π)
    (o : S.Op) (hτ : π (K.tau o) = K.tau o) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret))
    (hnad : invoke L0C σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)
      (A.inv σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)) ≠ .inadmissible) :
    SEq (K.alpha (thetaRen π θ) (State.ren π σ)) ((K.alpha θ σ).ren π) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren π) ∧ OutEq r₂ (SOut.ren π r₁) := by
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  obtain ⟨θ1, σ1, hI1, -, hA1, hA2, hA3, -⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, -, -, hB2, -⟩ := hK (conjA π A) hconj
  rw [instantiateL_conjC hP hG hΓ hF hI] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  refine ⟨hA1.equiv π hP hfix σ, ?_⟩
  let κ0 : Commit := .inv p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)
  rcases (hA3 σ hσ o arg hs ha).1 hex p hp
      (A.inv σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)) with
    ⟨σ', Z, outs, hok⟩ | hinad | ⟨hν, -⟩
  · have hrun : runCL L0C (metaCommitRL L0C) A σ κ0 = some (σ', outs) := by simp only [κ0, runCL, hok]
    have h2 := hA2 σ hσ κ0 σ' outs trivial hrun
    obtain ⟨-, s₁, r₁, hops1, hseq1, hret1⟩ := h2.2.1 o arg (h2.2.2 o arg ⟨p, _, rfl⟩)
    have hret1' := hret1 ⟨p, _, rfl⟩
    have hrun' := runCL_conjC hP hG hrun
    have hκ : Commit.ren π κ0 = .inv p (K.inst (thetaRen π θ) (K.tau o)) (K.inp o (arg.map (Val.ren π)))
        (wren π (K.WK θ σ o arg)) := by
      rw [show K.inst (thetaRen π θ) (K.tau o) = π (K.inst θ (K.tau o)) from instS_ren K.slots θ hτ, hin]
      rfl
    rw [hκ] at hrun'
    have hσ' := kreachRL_conjC hP hG (VK' := K.VKθ (thetaRen π θ)) hσ
    have h2' := hB2 (State.ren π σ) hσ' (.inv p (K.inst (thetaRen π θ) (K.tau o)) (K.inp o (arg.map (Val.ren π)))
      (wren π (K.WK θ σ o arg))) _ _ trivial hrun'
    obtain ⟨-, s₂, r₂, hops2, hseq2, hret2⟩ := h2'.2.1 o (arg.map (Val.ren π)) (h2'.2.2 o _ ⟨p, _, rfl⟩)
    have hret2' := hret2 ⟨p, _, rfl⟩
    rw [Dec.runO_ren hP.1] at hret2'
    refine ⟨s₁, r₁, s₂, r₂, hops1, hops2, ?_, OutEq.trans (OutEq.symm hret2') (OutEq.ren π hret1')⟩
    exact (hseq2.trans (hA1.equiv π hP hfix σ')).trans (SEq.ren' π hseq1.symm)
  · exact absurd hinad hnad
  · cases hν

/-- **Th-G, operation half, `AccRC` form** (MC-T10b′(i) on `L0C`; `AdmAlloc` as in `AccRL`). -/
theorem thG_op_okC {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat} {κ : Kap} {Γ : St}
    (hK : AccKC AdmAlloc .frozen κ .strict Γ S K)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0C (metaCommitRL L0C) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : ScriptFix K π)
    (o : S.Op) (hτ : π (K.tau o) = K.tau o) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret))
    (hnad : invoke L0C σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)
      (A.inv σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)) ≠ .inadmissible) :
    SEq (K.alpha (thetaRen π θ) (State.ren π σ)) ((K.alpha θ σ).ren π) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren π) ∧ OutEq r₂ (SOut.ren π r₁) :=
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  thG_op_okG hK hA (admAlloc_conj hP hG hA) hI hσ hP hfix hΓ hF o hτ arg hin hs ha p hp hex hnad

/-- The `L0C` allocator class (FS-0 on the corrected machine; definitionally F-024 6a's `AdmAllocC`). -/
def AdmC (A : Allocator) : Prop :=
  (∀ σ p ops, admissibleMR σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L0C σ p o args w (A.inv σ p o args w) ≠ .inadmissible

/-- The `L0C` class is closed under conjugation (via `Dep.invoke_renC`). -/
theorem admC_conj {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) {A : Allocator}
    (hA : AdmC A) : AdmC (conjA π A) := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w => ?_⟩
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁ : St, σ = State.ren π σ₁ := ⟨_, (st_il hP σ).symm⟩
    obtain ⟨ops₁, rfl⟩ : ∃ o₁ : List MetaOpR, ops = o₁.map (MetaOpR.ren π) := ⟨_, (ops_il hP ops).symm⟩
    rw [conj_mc hP, admissibleMR_ren hP.1 hG]
    exact hA.1 σ₁ p ops₁
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁ : St, σ = State.ren π σ₁ := ⟨_, (st_il hP σ).symm⟩
    obtain ⟨o₁, rfl⟩ : ∃ o₁ : Nat, o = π o₁ := ⟨_, (il hP o).symm⟩
    obtain ⟨a₁, rfl⟩ : ∃ a₁ : List Val, args = a₁.map (Val.ren π) := ⟨_, (vals_il hP args).symm⟩
    obtain ⟨w₁, rfl⟩ : ∃ w₁ : List (Nat × List Val), w = wren π w₁ := ⟨_, (w_il hP w).symm⟩
    rw [Dep.invoke_renC hP.1 hG σ₁ p o₁ a₁ w₁ (A.inv σ₁ p o₁ a₁ w₁) _
      (fun _ _ e _ => conj_inv hP σ₁ p o₁ a₁ w₁ e), Ne, res_inadm_iff hP hG]
    exact hA.2 σ₁ p o₁ a₁ w₁

/-- **Th-G, operation half, `L0C` allocator class** (no extra hypothesis). -/
theorem thG_op_okCC {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat} {κ : Kap} {Γ : St}
    (hK : AccKC AdmC .frozen κ .strict Γ S K)
    {A : Allocator} (hA : AdmC A) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0C (metaCommitRL L0C) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : ScriptFix K π)
    (o : S.Op) (hτ : π (K.tau o) = K.tau o) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) :
    SEq (K.alpha (thetaRen π θ) (State.ren π σ)) ((K.alpha θ σ).ren π) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren π) ∧ OutEq r₂ (SOut.ren π r₁) :=
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  thG_op_okG hK hA (admC_conj hP hG hA) hI hσ hP hfix hΓ hF o hτ arg hin hs ha p hp hex (hA.2 _ _ _ _ _)

end Quintessence.C411.ThGC

namespace Quintessence.C411.ThGKVC

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL AccRC)
open Quintessence.C410
open Quintessence.C410.Acc
open Quintessence.C411.ThGC (AccKC thG_op_okC)

/-- `K_map` accommodates `S_KV` on the corrected machine, per template (the body of `acc_kv_kmapC`). -/
theorem accKC_kmap : AccKC AdmAlloc .frozen .strict .strict genesis SKV KMap := by
  intro A hA
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateC_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := kmap_r0 hrun
  have hsub : ∀ σ, KReachRL L0C (metaCommitRL L0C) A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      C410.Acc.R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub,
    a4L_of_a4 ((kmap_tcAgree m o1 o2 c).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ _ κ σ' outs _ _ e he
    simp [SKV] at he

theorem alloc0_kmapC :
    instantiateL L0C (metaCommitRL L0C) genesis KMap Alloc0 = some (thK 7 8 9 10, σ0 7 8 9 10) := by
  rw [instantiateL_KMap_eq admAlloc_A0, Quintessence.C49.instantiateL_L0]
  show instantiate Quintessence.C45.mrun5 genesis KMap Alloc0 = _
  rw [Quintessence.C45.instantiate_mrun5]
  exact C44.ThG.alloc0_kmap

theorem kmap_r0_7 : Reachable (σ0 7 8 9 10) := by
  obtain ⟨m, o1, o2, c, -, hrun, hI⟩ := instantiateC_KMap admAlloc_A0
  rw [alloc0_kmapC] at hI
  simp only [Option.some.injEq, Prod.mk.injEq, thK, List.cons.injEq, Option.some.injEq, and_true] at hI
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := hI
  exact kmap_r0 hrun

/-- **Non-vacuity of `thG_op_okC`**: every hypothesis (incl. `hnad`) discharged for S_KV / `K_map`
on `L0C`, allocator `A₀`, the installed state, π = (7 5000) (moves the map head), `put([97],[98])`. -/
theorem thG_op_kv_nonvacuousC :
    SEq (KMap.alpha (C44.ThG.thetaRen (swapF 7 5000) (thK 7 8 9 10)) (State.ren (swapF 7 5000) (σ0 7 8 9 10)))
      ((KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)).ren (swapF 7 5000)) ∧
    ∃ s₁ r₁ s₂ r₂, SKV.ops .put (KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)) [.str [97], .str [98]] (.ok s₁ r₁) ∧
      SKV.ops .put (KMap.alpha (C44.ThG.thetaRen (swapF 7 5000) (thK 7 8 9 10)) (State.ren (swapF 7 5000) (σ0 7 8 9 10)))
        ([.str [97], .str [98]].map (Val.ren (swapF 7 5000))) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren (swapF 7 5000)) ∧ OutEq r₂ (SOut.ren (swapF 7 5000) r₁) := by
  have hp := swapF_perm (a := 7) (b := 5000) (by decide) (by decide)
  have hKF := (kinv kmap_r0_7 (.refl _)).2.1
  refine thG_op_okC (o := KVOp.put) accKC_kmap admAlloc_A0 alloc0_kmapC .refl ⟨hp.1, hp.2.1⟩
    (fun i hi => by rcases List.mem_append.1 hi with h | h <;> exact hp.2.2 i h)
    (C44.ThG.genesis_fix hp.2.2) (C44.ThG.kfix_kmap C44.ThG.kvIds_fix).1 (by decide) _ rfl rfl
    (fun i hi => by simp [argIds, Val.ident?] at hi) 0 trivial ⟨_, _, kvPut_spec _ _ _⟩ ?_
  show invoke L0C ⟨(σ0 7 8 9 10).F, (σ0 7 8 9 10).alloc⟩ 0 8 [.str [97], .str [98]] [] _ ≠ _
  rw [C410.Acc.invoke_put 0 _ _ _ _ hKF]
  simp

end Quintessence.C411.ThGKVC

