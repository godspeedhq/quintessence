import Quintessence.C412.AccEAlloc

/-!
# M10-3 (and M10-1): FS-14 with the specification sentences read by the corrected evaluator

Status: **Machine-checked.**

C43's `Spec.Sigma` (through `holdsS`, used by A1(ii)) and `T2` (through `eval κ` and
`holdsPlain`) evaluate with the uncorrected `C43.eval`. M10-3 reads them with `C48.evalC`:

* `holdsSC`, `SigmaC`, `A1C` (A1 with `SigmaC` in (ii)), `holdsPlainC`, `T2C` (T2 with `evalC`
  for the constraint and for `η(I)`), and **`AccRLE L mr Adm`** — `C411.AccRLA` with `A1C`, `T2C`;
* bridges: `tcFree_ren`; `sigmaC_iff` (`SigmaC = Sigma` when every `Inv_S` sentence is TC-free);
  `a1C_of_a1`; `t2C_of_t2` (when every `Inv_S` sentence is TC-free and every `self` guard of `pK`
  at σ₀ is TC-agreeing, `AgreeF0`);
* `SKV_inv_tcFree`, `STB_inv_tcFree`, `SGR_inv_tcFree`, `STR_inv_tcFree` (the four subjects' Inv_S are
  TC-free);
* **`acc_kv_kmapEE`, `acc_tbEE`, `acc_grEE`, `acc_trEE`** — MC-T12′, MC-T23, MC-T20, MC-T24 on the
  corrected-cost machine `L0E` (M10-1) with FS-0's class `AdmAllocC` and the sentences read with
  `evalC` (M10-3): `AccRCEE := AccRLE L0E (metaCommitRL L0E) AdmAllocC`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412.M103

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C49 (KReachRL instantiateL A2RL A3L A4L A5RL)

/-- `holdsS` read with `evalC`. -/
def holdsSC (φ : Formula) (s : SSt) : Bool := evalC φ (sStruct s) p0

/-- **`Σ_S` read with `evalC`** (M10-3). -/
def SigmaC (S : P2.Spec) (s : SSt) : Prop :=
  (∀ r, r ∉ S.rels → s r = []) ∧ (∀ r ∈ S.rels, ∀ t ∈ s r, sortsMatch (S.sorts r) t = true) ∧
  ∀ I ∈ S.inv, holdsSC I s = true

def holdsPlainC (φ : Formula) (F : List FactL) : Bool := evalC φ (plainS F) p0

section Conds
variable {S : P2.Spec} (K : Tmpl S)

/-- **A1 with `Σ_S` read by `evalC`.** -/
structure A1C (θ : Theta) (Γ : St) (reach : St → Prop) : Prop where
  local_ : ∀ σ σ' : St, (∀ h ∈ K.VKθ θ, SetEq (rows σ.F h) (rows σ'.F h)) →
    SEq (K.alpha θ σ) (K.alpha θ σ')
  defined : ∀ σ, reach σ → SigmaC S (K.alpha θ σ)
  equiv : ∀ π, Perm π → (∀ i ∈ Γ.alloc ++ genesisIds, π i = i) → ∀ σ : St,
    SEq (K.alpha (θ.map (List.map (Option.map π))) (State.ren π σ)) ((K.alpha θ σ).ren π)
  ents : ∀ σ, reach σ → ∀ e ∈ S.ents (K.alpha θ σ),
    (∃ h ∈ K.VKθ θ, ∃ vs ∈ rows σ.F h, Val.id e ∈ vs) ∧ relOf σ.F e = none

/-- **T2 read with `evalC`** (the constraint `c` and the translated sentence `η(I)`). -/
def T2C (θ : Theta) (σ₀ : St) : Prop :=
  ∀ I ∈ S.inv, ∃ c κ, Fact.guard c K.pK SELF κ ∈ σ₀.F ∧ (∀ h ∈ scope L0 κ, h ∈ K.VKθ θ) ∧
    (∀ h ∈ scope L0 (Formula.ren (K.etaF θ) I), h ∈ scope L0 κ) ∧
    ((Formula.stateC κ = true ∧ ∀ F, evalC κ (postS F) p0 = true →
        holdsPlainC (Formula.ren (K.etaF θ) I) F = true) ∨
     (∀ F F' p o, holdsPlainC (Formula.ren (K.etaF θ) I) F = true →
        evalC κ (conS F F' (F.filter (fun f => decide (f ∉ F'))) (F'.filter (fun f => decide (f ∉ F))))
          (conParams p o) = true →
        holdsPlainC (Formula.ren (K.etaF θ) I) F' = true))

end Conds

/-- **FS-14 with M10-3**: `C411.AccRLA` with A1(ii) and T2 read by `evalC`. -/
def AccRLE (L : Logic Formula Query) (mr : MRun) (Adm : Allocator → Prop)
    (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : Allocator, Adm A →
    ∃ θ σ₀, instantiateL L mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1C K θ Γ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L θ ν (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2C K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

/-- **FS-14 on the L0C′ machine with the M10-3 reading.** -/
abbrev AccRCEE := AccRLE L0E (Quintessence.C49.metaCommitRL L0E) C411.AdmAllocC

/-! ## Bridges -/

/-- `Inv_S` sentence safe for the corrected TC (F-021's `safe`, no argument sorts). -/
abbrev SafeI (φ : Formula) : Prop := safe (fun _ => none) Γ0 φ = true

theorem termOK_ren (π : Nat → Nat) (argS : Nat → Option Srt) (Γ : SCtx) (t : Term) (s : Srt) :
    termOK argS Γ (Term.ren π t) s = termOK argS Γ t s := by
  cases t <;> rfl

theorem startOK_ren (π : Nat → Nat) (argS : Nat → Option Srt) (Γ : SCtx) :
    ∀ (xs : List (Nat × Srt)) (ts : List Term), startOK argS Γ xs (ts.map (Term.ren π)) = startOK argS Γ xs ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (_, s) :: xs, t :: ts => by
    simp only [List.map_cons, startOK, termOK_ren, startOK_ren π argS Γ xs ts]

theorem tcFree_ren (π : Nat → Nat) : ∀ φ : Formula, tcFree (Formula.ren π φ) = tcFree φ := by
  intro φ
  induction φ with
  | neg φ ih => simp only [Formula.ren, tcFree, ih]
  | conj φ ψ ih1 ih2 => simp only [Formula.ren, tcFree, ih1, ih2]
  | disj φ ψ ih1 ih2 => simp only [Formula.ren, tcFree, ih1, ih2]
  | ex x s φ ih => simp only [Formula.ren, tcFree, ih]
  | all x s φ ih => simp only [Formula.ren, tcFree, ih]
  | ifp X xs φ ts ih => simp only [Formula.ren, tcFree, ih]
  | count t xs φ ih => simp only [Formula.ren, tcFree, ih]
  | sum t xs u φ ih => simp only [Formula.ren, tcFree, ih]
  | _ => rfl

theorem safe_ren (π : Nat → Nat) (argS : Nat → Option Srt) :
    ∀ (φ : Formula) (Γ : SCtx), safe argS Γ (Formula.ren π φ) = safe argS Γ φ := by
  intro φ
  induction φ with
  | neg φ ih => intro Γ; simp only [Formula.ren, safe, ih]
  | conj φ ψ ih1 ih2 => intro Γ; simp only [Formula.ren, safe, ih1, ih2]
  | disj φ ψ ih1 ih2 => intro Γ; simp only [Formula.ren, safe, ih1, ih2]
  | ex x s φ ih => intro Γ; simp only [Formula.ren, safe, ih]
  | all x s φ ih => intro Γ; simp only [Formula.ren, safe, ih]
  | ifp X xs φ ts ih => intro Γ; simp only [Formula.ren, safe, ih]
  | tc xs ys φ ss ts ih => intro Γ; simp only [Formula.ren, safe, tcFree_ren, startOK_ren]
  | count t xs φ ih => intro Γ; simp only [Formula.ren, safe, ih]
  | sum t xs u φ ih => intro Γ; simp only [Formula.ren, safe, ih]
  | _ => intro Γ; rfl

theorem sigmaC_iff {S : P2.Spec} (hI : ∀ I ∈ S.inv, SafeI I) (s : SSt) : SigmaC S s ↔ S.Sigma s := by
  unfold SigmaC P2.Spec.Sigma
  have : ∀ I ∈ S.inv, holdsSC I s = holdsS I s := fun I h => evalC_eq_of_safe0 (hI I h) _ _
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun I h => (this I h) ▸ h3 I h⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun I h => (this I h).symm ▸ h3 I h⟩

theorem a1C_of_a1 {S : P2.Spec} {K : Tmpl S} {θ : Theta} {Γ : St} {reach : St → Prop}
    (hI : ∀ I ∈ S.inv, SafeI I) (h : A1 K θ Γ reach) : A1C K θ Γ reach where
  local_ := h.local_
  defined := fun σ hσ => (sigmaC_iff hI _).2 (h.defined σ hσ)
  equiv := h.equiv
  ents := h.ents

theorem t2C_of_t2 {S : P2.Spec} {K : Tmpl S} {θ : Theta} {σ₀ : St}
    (hI : ∀ I ∈ S.inv, SafeI I)
    (hG : ∀ c κ, Fact.guard c K.pK SELF κ ∈ σ₀.F → AgreeF0 κ) (h : T2 K θ σ₀) : T2C K θ σ₀ := by
  intro I hmI
  obtain ⟨c, κ, hm, h1, h2, h3⟩ := h I hmI
  have hag : ∀ S P, evalC κ S P = eval κ S P := hG c κ hm
  have hp : ∀ F, holdsPlainC (Formula.ren (K.etaF θ) I) F = holdsPlain (Formula.ren (K.etaF θ) I) F :=
    fun F => evalC_eq_of_safe0 (by unfold SafeI at hI; rw [safe_ren]; exact hI I hmI) _ _
  refine ⟨c, κ, hm, h1, h2, ?_⟩
  rcases h3 with ⟨hs, h3⟩ | h3
  · refine Or.inl ⟨hs, fun F hF => ?_⟩
    rw [hp]; exact h3 F (by rw [← hag]; exact hF)
  · refine Or.inr (fun F F' p o hF hc => ?_)
    rw [hp] at hF ⊢
    exact h3 F F' p o hF (by rw [← hag]; exact hc)

/-- Every guard of a fact list whose formulas pass `safe` agrees (checked by evaluation). -/
theorem agree_of_list {L : List FactL}
    (h : L.all (fun f => match f with | .guard _ _ _ κ => safe (fun _ => none) Γ0 κ | _ => true) = true) :
    ∀ c q g κ, Fact.guard c q g κ ∈ L → AgreeF0 κ := by
  intro c q g κ hm
  exact agreeF0_of_safe (List.all_eq_true.1 h _ hm)

/-! ## The four subjects' `Inv_S` are `safe` (S_KV, S_TB, S_GR: TC-free; S_TR: `Inv_TR(8)` has a TC) -/

theorem SKV_inv_safe : ∀ I ∈ SKV.inv, SafeI I := by
  intro I h; simp only [SKV, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl

theorem STB_inv_safe : ∀ I ∈ C44.Acc2.STB.inv, SafeI I := by
  intro I h; simp only [C44.Acc2.STB, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem SGR_inv_safe : ∀ I ∈ C44.AccGR.SGR.inv, SafeI I := by
  intro I h; simp only [C44.AccGR.SGR, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem STR_inv_safe : ∀ I ∈ C44.AccTR.STR.inv, SafeI I := by
  intro I h; simp only [C44.AccTR.STR, C44.AccTR.invTR, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `S_TR`'s `Inv_S` is **not** TC-free (C-4.10's "the four Inv_S are TC-free" is false for S_TR;
the bridge needs `safe`, which holds). -/
theorem STR_inv_not_tcFree : ∃ I ∈ C44.AccTR.STR.inv, tcFree I = false :=
  ⟨C44.AccTR.I8 .pre C44.AccTR.NODE C44.AccTR.ROOT C44.AccTR.CHILD,
    by simp [C44.AccTR.STR, C44.AccTR.invTR], rfl⟩

end Quintessence.C412.M103

/-! ## MC-T12′ -/

namespace Quintessence.C412.E.Acc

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
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC mixA admAlloc_mixA instantiateL_mcOnly)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)
open Quintessence.C412.M103 (AccRCEE agree_of_list a1C_of_a1 t2C_of_t2 SKV_inv_safe STB_inv_safe SGR_inv_safe STR_inv_safe)

/-- **MC-T12′ with M10-1 and M10-3** (`L0E`, `AdmAllocC`, `Σ_S`/T2 read with `evalC`). -/
theorem acc_kv_kmapEE : AccRCEE .frozen .strict .strict genesis SKV := by
  refine ⟨KMap, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateCE_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := kmap_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1C_of_a1 SKV_inv_safe (a1_core hg hr0 hsub), ?_, a3_core hg hr0 hsub,
    a4L_of_a4 ((kmap_tcAgree m o1 o2 c).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2C_of_t2 SKV_inv_safe (fun c' κ hm => agree_of_list rfl c' _ _ κ hm) t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ _ κ σ' outs _ _ e he
    simp [SKV] at he

end Quintessence.C412.E.Acc

/-! ## MC-T23 -/

namespace Quintessence.C412.E.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc
open Quintessence.C44.Acc2
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC mixA admAlloc_mixA instantiateL_mcOnly)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)
open Quintessence.C412.M103 (AccRCEE agree_of_list a1C_of_a1 t2C_of_t2 SKV_inv_safe STB_inv_safe SGR_inv_safe STR_inv_safe)

/-- **MC-T23 with M10-1 and M10-3** (`L0E`, `AdmAllocC`, `Σ_S`/T2 read with `evalC`). -/
theorem acc_tbEE : AccRCEE .frozen .transparent .strict genesis STB := by
  refine ⟨KTB, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiate_KTB (admAlloc_mixA hA)
  have hI' : instantiateL L0E (metaCommitRL L0E) genesis KTB A =
      some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3) := by
    rw [instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩),
      instantiateL_KTB_eq (admAlloc_mixA hA), Quintessence.C49.instantiateL_L0]
    show instantiate Quintessence.C45.mrun5 genesis KTB (mixA A) = _
    rw [Quintessence.C45.instantiate_mrun5]; exact hI
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := tb_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3))
      (σTB R T oI oU oD g1 g2 g3) σ → R0 R T oI oU oD g1 g2 g3 σ := fun σ h => steps_of_kreach h
  refine ⟨thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, hI', a0_tb hg, a1C_of_a1 STB_inv_safe (a1_core hg hr0 hsub), ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((ktb_tcAgree R T oI oU oD g1 g2 g3).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2C_of_t2 STB_inv_safe (fun c' κ hm => agree_of_list rfl c' _ _ κ hm) t2_tb⟩, (by intro h; cases h), lam_tb⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.Acc2

/-! ## MC-T20 -/

namespace Quintessence.C412.E.AccGR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 (StepsG MetaInv_reachableG)
open Quintessence.C44.Acc (pK srt_str rows_setEq)
open Quintessence.C44.Acc2 hiding a1_core a2_core a3_core a4_core a5_core absentL alpha_seq alphaO domS_id
  ents_alpha ents_seq evalQ_qNew gd_ne qNew qOutZ R0 rz_inv rz_mc script_ren sigma_fn sigma_of slots_ok t1_core
  user_unchanged VK_eq VS_eq ws_false
open Quintessence.C44.AccGR
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC mixA admAlloc_mixA instantiateL_mcOnly)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)
open Quintessence.C412.M103 (AccRCEE agree_of_list a1C_of_a1 t2C_of_t2 SKV_inv_safe STB_inv_safe SGR_inv_safe STR_inv_safe)

/-- **MC-T20 with M10-1 and M10-3** (`L0E`, `AdmAllocC`, `Σ_S`/T2 read with `evalC`). -/
theorem acc_grEE : AccRCEE .frozen .strict .strict genesis SGR := by
  refine ⟨KGr, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiateC_KGr (admAlloc_mixA hA)
  rw [← instantiateL_mcOnly (A := A) (A' := mixA A) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩)] at hI
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := kgr_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2))
      (σG v e aV rV aE rE c1 c2) σ → R0 v e aV rV aE rE c1 c2 σ := fun σ h => steps_of_kreach h
  refine ⟨thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, hI, a0_gr hg, a1C_of_a1 SGR_inv_safe (a1_core hg hr0 hsub), ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((kgr_tcAgree v e aV rV aE rE c1 c2).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2C_of_t2 SGR_inv_safe (fun c' κ hm => agree_of_list rfl c' _ _ κ hm) t2_gr⟩, fun _ => strict_gr, lam_gr⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.AccGR

/-! ## MC-T24 -/

namespace Quintessence.C412.E.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc2 hiding a1_core a2_core a3_core a4_core a5_core absentL alpha_seq alphaO alphaR codeDel
  codeIns ents_alpha gd_ne invoke_ins_inadm RS rz_inv rz_mc SR t1_core TF Tof_ins TS VK_eq VS_eq
open Quintessence.C44.AccTR
open Quintessence.C44.Acc (rows_setEq)
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)
open Quintessence.C411 (AdmAllocC)
open Quintessence.C412 (L0E AccRCE)
open Quintessence.C412.WC (invoke_inadmissible_L0E)
open Quintessence.C412.M103 (AccRCEE agree_of_list a1C_of_a1 t2C_of_t2 SKV_inv_safe STB_inv_safe SGR_inv_safe STR_inv_safe)

/-- **MC-T24 with M10-1 and M10-3** (`L0E`, `AdmAllocC`, `Σ_S`/T2 read with `evalC`). -/
theorem acc_trEE : AccRCEE .frozen .strict .strict genesis STR := by
  refine ⟨KTR, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ := instantiateCE_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KTR.pK
      (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
      (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ →
      Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ := fun σ h => steps_of_kreach h
  refine ⟨thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
    hI, a0_tr hg hz, a1C_of_a1 STR_inv_safe (a1_core hg hr1 hsub hz), ?_, a3_core hg hr1 hsub,
    a4L_of_a4 ((ktr_tcAgree n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).2.1 _) (a4_core hg hr1 hsub), ?_,
    fun _ => ⟨t1_core hg hr1 hsub, t2C_of_t2 STR_inv_safe (fun c' κ hm => agree_of_list rfl c' _ _ κ hm) t2_tr⟩, fun _ => by rw [vs_KTR]; exact SetEq.refl _, lam_KTR⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.AccTR

