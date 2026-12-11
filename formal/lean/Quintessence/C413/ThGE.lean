import Quintessence.C413.EquivE
import Quintessence.C411.ThGOpC
import Quintessence.C412.AccEAlloc

/-!
# F-026, part 10: Th-G (MC-T10b observer half, MC-T10b′(i) operation half) on the L0E machine (L-94)

Status: **Machine-checked.**

Port of C44's `thG_obs`/`thG_obs_clean` (Model-C4.4/C4.5, L0 machine) and F-024's L0C
closure lemmas and `thG_op_okCC` to `runCL L0E (metaCommitRL L0E)` / `KReachRL L0E` /
`instantiateL L0E`. Invocations go through `EquivE.invoke_renE` (exact L0E invocation
equivariance with the **corrected** cost); meta-commits through `metaCommitRL L0E =
metaCommitRL L0C`; A4 reads `L0E.evalQ = evalQC`, renamed by `C411.Dep.evalQC_ren`.

* `metaCommitRL_ok_renE`, `runCL_conjE`, `kreachRL_conjE`, `runScriptL_conjE`, `instantiateL_conjE`;
* `AccKE Adm …` (per-template FS-14 body on L0E over a class `Adm`); `AdmE` (= `WC.AdmAllocE`),
  `admE_conj` (closed under conjugation);
* **`thG_obsE`**, **`thG_obs_cleanE`** — MC-T10b (G1b observer half), τ = frozen, every allocator of
  the class, every K-reachable σ of the L0E machine;
* `thG_op_okGE`, **`thG_op_okEE`** — MC-T10b′(i) on L0E;
* non-vacuity: `accKE_kmap` (K_map witnesses S_KV per-template on L0E over the class),
  `thG_kv_nonvacuousE` (every hypothesis of `thG_obs_cleanE` discharged for S_KV/K_map, A₀, π = (7 5000)),
  `thG_op_kv_nonvacuousE`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C413.ThGE

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C44.Acc
open Quintessence.C44.ThG
open Quintessence.C49 (metaCommitRL runCL runScriptL instantiateL KReachRL A2RL A3L A4L A5RL AccRL)
open Quintessence.C412 (L0E)

theorem mcE : metaCommitRL L0E = metaCommitRL L0C := Quintessence.C412.WC.metaCommitRL_L0E

theorem metaCommitRL_ok_renE {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitRL L0E σ p ops M = .ok σ' M') :
    metaCommitRL L0E (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) = .ok (State.ren π σ') (M'.map π) := by
  rw [mcE] at h ⊢; exact Quintessence.C411.ThGC.metaCommitRL_ok_renC hπ hG h

/-! ## Closure under the conjugate allocator -/

section Conj
variable {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i)
include hP hG

/-- One commit of `A` on the corrected machine, renamed, is a commit of `conjA π A`. -/
theorem runCL_conjE {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runCL L0E (metaCommitRL L0E) A σ κ = some (σ', outs)) :
    runCL L0E (metaCommitRL L0E) (conjA π A) (State.ren π σ) (Commit.ren π κ) =
      some (State.ren π σ', outs.map (renLL π)) := by
  cases κ with
  | inv p o args w =>
    simp only [runCL] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Commit.ren, runCL]
      rw [Quintessence.C413.EquivE.invoke_renE hP.1 hG σ p o args w (A.inv σ p o args w) _
        (fun _ _ e _ => conj_inv hP σ p o args w e), hI]
      rfl
    · cases h
  | mc p ops =>
    simp only [runCL] at h
    split at h
    · rename_i σ1 M1 hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Commit.ren, runCL]
      rw [conj_mc hP, metaCommitRL_ok_renE hP.1 hG hM]
      rfl
    · cases h

/-- **Closure lemma on the corrected machine (frozen run class).** -/
theorem kreachRL_conjE {A : Allocator} {pK : Nat} {VK VK' : List Nat} {σ₀ σ : St}
    (h : KReachRL L0E (metaCommitRL L0E) A .frozen pK VK σ₀ σ) :
    KReachRL L0E (metaCommitRL L0E) (conjA π A) .frozen pK VK' (State.ren π σ₀) (State.ren π σ) := by
  induction h with
  | refl => exact .refl
  | @step σ1 σ2 κ outs _ _ hr ih =>
    refine .step ih ?_ (runCL_conjE hP hG hr)
    cases κ with
    | inv => trivial
    | mc => exact Or.inl rfl

theorem runScriptL_conjE {A : Allocator} {slots : List (Nat × Nat × Nat)} :
    ∀ (cs : List SCommit) (σ : St) (θ θf : Theta) (σf : St),
    (∀ c ∈ cs, ∀ x ∈ scIds c, π x = x) →
    runScriptL L0E (metaCommitRL L0E) A slots σ θ cs = some (θf, σf) →
    runScriptL L0E (metaCommitRL L0E) (conjA π A) slots (State.ren π σ) (thetaRen π θ) cs =
      some (thetaRen π θf, State.ren π σf) := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θf σf _ h
    simp only [runScriptL, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro σ θ θf σf hfix h
    have hc := hfix c List.mem_cons_self
    have hcs := fun c' hc' => hfix c' (List.mem_cons_of_mem _ hc')
    simp only [runScriptL] at h ⊢
    rw [slotsOK_ren]
    split at h
    · cases h
    rename_i hok
    simp only [hok, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [scommit_inst_ren slots θ hc]
    generalize SCommit.ren (instS slots θ) c = c' at h ⊢
    cases c' with
    | mc p ops =>
      simp only [SCommit.ren] at h ⊢
      split at h
      · rename_i σ1 M1 hM
        rw [conj_mc hP, metaCommitRL_ok_renE hP.1 hG hM]
        have := ih _ _ _ _ hcs h
        rw [thetaRen_append] at this
        simpa [thetaRen, List.map_map, Function.comp_def] using this
      · cases h
    | inv p o args w =>
      simp only [SCommit.ren] at h ⊢
      split at h
      · rename_i σ1 Z outs hI
        rw [show List.map (fun e => (e.fst, List.map (Val.ren π) e.snd)) w = wren π w from rfl,
          Quintessence.C413.EquivE.invoke_renE hP.1 hG σ p o args w (A.inv σ p o args w) _
            (fun _ _ e _ => conj_inv hP σ p o args w e), hI]
        simp only [Res.ren]
        have hf : findOp (State.ren π σ).F (π o) = (findOp σ.F o).map (Code.ren π) := findOp_ren hP.1 σ.F o
        rw [hf]
        have := ih _ _ _ _ hcs h
        rw [thetaRen_append] at this
        have hn : ((findOp σ.F o).map (Code.ren π) |>.map (fun c => c.N.length)).getD 0 =
            ((findOp σ.F o).map (fun c => c.N.length)).getD 0 := by
          cases findOp σ.F o with
          | none => rfl
          | some cd => cases cd; simp [Code.ren]
        have hc := clauseIds_ren π Z ((Option.map (fun c => c.N.length) (findOp σ.F o)).getD 0)
        rw [hn, show (Z.map fun e => (e.fst, e.snd.fst.map (Val.ren π), π e.snd.snd)) = Z.map (Zg π) from rfl, hc]
        simpa [thetaRen] using this
      · cases h

/-- **The script under the conjugate allocator, on the corrected machine.** -/
theorem instantiateL_conjE {S : P2.Spec} {K : Tmpl S} {A : Allocator} {Γ : St} (hΓ : State.ren π Γ = Γ)
    (hfix : ScriptFix K π) {θ : Theta} {σ₀ : St}
    (h : instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀)) :
    instantiateL L0E (metaCommitRL L0E) Γ K (conjA π A) = some (thetaRen π θ, State.ren π σ₀) := by
  unfold instantiateL at h ⊢
  have := runScriptL_conjE hP hG K.script Γ [] θ σ₀ hfix h
  rw [hΓ] at this
  exact this

end Conj

/-- The per-template body of FS-14 on the corrected machine, over an allocator class `Adm`. -/
def AccKE (Adm : Allocator → Prop) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : Allocator, Adm A →
    ∃ θ σ₀, instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachRL L0E (metaCommitRL L0E) A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L0E θ (metaCommitRL L0E) A τ (KReachRL L0E (metaCommitRL L0E) A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L0E θ ν (KReachRL L0E (metaCommitRL L0E) A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L0E θ (KReachRL L0E (metaCommitRL L0E) A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L0E θ (metaCommitRL L0E) A τ (KReachRL L0E (metaCommitRL L0E) A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L0E (metaCommitRL L0E) A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem accRE_iff {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccRL L0E (metaCommitRL L0E) τ κ ν Γ S ↔ ∃ K, AccKE AdmAlloc τ κ ν Γ S K := Iff.rfl

/-- **Th-G, operation half (realised `ok` outcomes), corrected machine, any conjugation-closed
allocator class.** -/
theorem thG_op_okGE {Adm : Allocator → Prop} {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat} {κ : Kap} {Γ : St}
    (hK : AccKE Adm .frozen κ .strict Γ S K)
    {A : Allocator} (hA : Adm A) (hconj : Adm (conjA π A)) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0E (metaCommitRL L0E) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : ScriptFix K π)
    (o : S.Op) (hτ : π (K.tau o) = K.tau o) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret))
    (hnad : invoke L0E σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)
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
  rw [instantiateL_conjE hP hG hΓ hF hI] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  refine ⟨hA1.equiv π hP hfix σ, ?_⟩
  let κ0 : Commit := .inv p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)
  rcases (hA3 σ hσ o arg hs ha).1 hex p hp
      (A.inv σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)) with
    ⟨σ', Z, outs, hok⟩ | hinad | ⟨hν, -⟩
  · have hrun : runCL L0E (metaCommitRL L0E) A σ κ0 = some (σ', outs) := by simp only [κ0, runCL, hok]
    have h2 := hA2 σ hσ κ0 σ' outs trivial hrun
    obtain ⟨-, s₁, r₁, hops1, hseq1, hret1⟩ := h2.2.1 o arg (h2.2.2 o arg ⟨p, _, rfl⟩)
    have hret1' := hret1 ⟨p, _, rfl⟩
    have hrun' := runCL_conjE hP hG hrun
    have hκ : Commit.ren π κ0 = .inv p (K.inst (thetaRen π θ) (K.tau o)) (K.inp o (arg.map (Val.ren π)))
        (wren π (K.WK θ σ o arg)) := by
      rw [show K.inst (thetaRen π θ) (K.tau o) = π (K.inst θ (K.tau o)) from instS_ren K.slots θ hτ, hin]
      rfl
    rw [hκ] at hrun'
    have hσ' := kreachRL_conjE hP hG (VK' := K.VKθ (thetaRen π θ)) hσ
    have h2' := hB2 (State.ren π σ) hσ' (.inv p (K.inst (thetaRen π θ) (K.tau o)) (K.inp o (arg.map (Val.ren π)))
      (wren π (K.WK θ σ o arg))) _ _ trivial hrun'
    obtain ⟨-, s₂, r₂, hops2, hseq2, hret2⟩ := h2'.2.1 o (arg.map (Val.ren π)) (h2'.2.2 o _ ⟨p, _, rfl⟩)
    have hret2' := hret2 ⟨p, _, rfl⟩
    rw [Dec.runO_ren hP.1] at hret2'
    refine ⟨s₁, r₁, s₂, r₂, hops1, hops2, ?_, OutEq.trans (OutEq.symm hret2') (OutEq.ren π hret1')⟩
    exact (hseq2.trans (hA1.equiv π hP hfix σ')).trans (SEq.ren' π hseq1.symm)
  · exact absurd hinad hnad
  · cases hν

/-- The `L0E` allocator class (FS-0 on the corrected machine; definitionally F-024 6a's `AdmAllocC`). -/
def AdmE (A : Allocator) : Prop :=
  (∀ σ p ops, admissibleMR σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L0E σ p o args w (A.inv σ p o args w) ≠ .inadmissible

/-- The `L0E` class is closed under conjugation (via `Quintessence.C413.EquivE.invoke_renE`). -/
theorem admE_conj {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) {A : Allocator}
    (hA : AdmE A) : AdmE (conjA π A) := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w => ?_⟩
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁ : St, σ = State.ren π σ₁ := ⟨_, (st_il hP σ).symm⟩
    obtain ⟨ops₁, rfl⟩ : ∃ o₁ : List MetaOpR, ops = o₁.map (MetaOpR.ren π) := ⟨_, (ops_il hP ops).symm⟩
    rw [conj_mc hP, admissibleMR_ren hP.1 hG]
    exact hA.1 σ₁ p ops₁
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁ : St, σ = State.ren π σ₁ := ⟨_, (st_il hP σ).symm⟩
    obtain ⟨o₁, rfl⟩ : ∃ o₁ : Nat, o = π o₁ := ⟨_, (il hP o).symm⟩
    obtain ⟨a₁, rfl⟩ : ∃ a₁ : List Val, args = a₁.map (Val.ren π) := ⟨_, (vals_il hP args).symm⟩
    obtain ⟨w₁, rfl⟩ : ∃ w₁ : List (Nat × List Val), w = wren π w₁ := ⟨_, (w_il hP w).symm⟩
    rw [Quintessence.C413.EquivE.invoke_renE hP.1 hG σ₁ p o₁ a₁ w₁ (A.inv σ₁ p o₁ a₁ w₁) _
      (fun _ _ e _ => conj_inv hP σ₁ p o₁ a₁ w₁ e), Ne, res_inadm_iff hP hG]
    exact hA.2 σ₁ p o₁ a₁ w₁

/-- **Th-G, operation half, `L0E` allocator class** (no extra hypothesis). -/
theorem thG_op_okEE {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat} {κ : Kap} {Γ : St}
    (hK : AccKE AdmE .frozen κ .strict Γ S K)
    {A : Allocator} (hA : AdmE A) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0E (metaCommitRL L0E) A .frozen K.pK (K.VKθ θ) σ₀ σ)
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
  thG_op_okGE hK hA (admE_conj hP hG hA) hI hσ hP hfix hΓ hF o hτ arg hin hs ha p hp hex (hA.2 _ _ _ _ _)


/-! ## Th-G, observer half, on L0E -/

section Obs
variable {S : P2.Spec} {K : Tmpl S} {π : Nat → Nat}

theorem L0E_evalQ_eq : L0E.evalQ = evalQC := rfl

/-- **Th-G, observer half (raw form), on the L0E machine** (MC-T10b, τ = frozen), for every
allocator of a class closed under conjugation. -/
theorem thG_obsGE {Adm : Allocator → Prop} {κ : Kap} {ν : Nu} {Γ : St} (hK : AccKE Adm .frozen κ ν Γ S K)
    {A : Allocator} (hA : Adm A) (hconj : Adm (conjA π A)) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0E (metaCommitRL L0E) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  obtain ⟨θ1, σ1, hI1, -, -, -, -, hA4, -⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, -, -, -, -, hB4, -⟩ := hK (conjA π A) hconj
  rw [instantiateL_conjE hP hG hΓ hF.1 hI] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  have hσ' := kreachRL_conjE hP hG (VK' := K.VKθ (thetaRen π θ)) hσ
  have h1 := hA4 σ hσ q arg hs ha
  have h2 := hB4 (State.ren π σ) hσ' q (arg.map (Val.ren π)) (by rw [sortsMatch_ren]; exact hs) (by
    intro i hi
    rw [argIds_ren] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (List.mem_map.2 ⟨j, ha j hj, rfl⟩ : π j ∈ σ.alloc.map π))
  rw [L0E_evalQ_eq] at h1 h2
  have hR : evalQC (Query.ren (K.inst (thetaRen π θ)) (K.Q q)) (progS (State.ren π σ).F (K.VKθ (thetaRen π θ)))
      (obsParams (K.inpQ q (arg.map (Val.ren π)))) =
      renLL π (evalQC (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ q arg))) := by
    rw [Q_ren (hF.2.2 q), VKθ_ren hF.2.1, hin,
      show obsParams ((K.inpQ q arg).map (Val.ren π)) = renP π (obsParams (K.inpQ q arg)) from rfl]
    exact Quintessence.C411.Dep.evalQC_ren hP.1 (progS_ren hP.1 σ.F (K.VKθ θ)) _ _
  rw [hR, Dec.runQ_ren hP.1] at h2
  exact OutEq.trans (OutEq.symm h2) (OutEq.ren π h1)

/-- **Th-G, observer half, on L0E, FS-0's class** (`AdmE`). -/
theorem thG_obsE {κ : Kap} {ν : Nu} {Γ : St} (hK : AccKE AdmE .frozen κ ν Γ S K)
    {A : Allocator} (hA : AdmE A) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0E (metaCommitRL L0E) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obsGE hK hA (admE_conj hP hG hA) hI hσ hP hG hΓ hF q arg hin hs ha

/-- **Th-G, observer half (FS-15 G1b form), on L0E, FS-0's class.** -/
theorem thG_obs_cleanE {κ : Kap} {ν : Nu} {Γ : St} (hK : AccKE AdmE .frozen κ ν Γ S K) (hO : ObsResp S)
    {A : Allocator} (hA : AdmE A) {θ : Theta} {σ₀ : St}
    (hI : instantiateL L0E (metaCommitRL L0E) Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReachRL L0E (metaCommitRL L0E) A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : KFix K π)
    (q : S.Ob) (arg : List Val) (hin : K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (Val.ren π))
    (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc) :
    OutEq (S.obs q ((K.alpha θ σ).ren π) (arg.map (Val.ren π))) (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := thG_obsE hK hA hI hσ hP hG hΓ hF q arg hin hs ha
  obtain ⟨θ1, σ1, hI1, -, hA1, -⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  have he := hA1.equiv π hP hfix σ
  rcases hO q _ _ (arg.map (Val.ren π)) he.symm with e | e
  · rw [e]; exact h
  · exact OutEq.trans e h

end Obs

/-! ## Non-vacuity: S_KV / K_map on L0E -/

open Quintessence.C412.E (Reachable Steps)
open Quintessence.C412.E.Acc (instantiateCE_KMap)

theorem admE_iff (A : Allocator) : AdmE A ↔ Quintessence.C411.AdmAllocC A :=
  Quintessence.C412.WC.admAllocE_iff A

theorem admE_A0 : AdmE Quintessence.C411.Alloc0C := (admE_iff _).2 Quintessence.C411.admAllocC_A0C

/-- `K_map` witnesses S_KV per template on L0E over FS-0's class (the body of `acc_kv_kmapE`). -/
theorem accKE_kmap : AccKE AdmE .frozen .strict .strict genesis SKV KMap := by
  intro A hA
  have hA' := (admE_iff A).1 hA
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateCE_KMap hA'
  have hr0 : Reachable (σ0 m o1 o2 c) := Quintessence.C412.E.Acc.kmap_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      Quintessence.C412.E.Acc.R0 m o1 o2 c σ := fun σ h => Quintessence.C412.E.steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, Quintessence.C412.E.Acc.a1_core hg hr0 hsub, ?_,
    Quintessence.C412.E.Acc.a3_core hg hr0 hsub,
    Quintessence.C412.E.a4L_of_a4 ((Quintessence.C48.kmap_tcAgree m o1 o2 c).2.1 _)
      (Quintessence.C412.E.Acc.a4_core hg hr0 hsub), ?_,
    fun _ => ⟨Quintessence.C412.E.Acc.t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact Quintessence.C412.E.Acc.a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (Quintessence.C412.E.admC_of_runC hrun')
  · intro σ _ κ σ' outs _ _ e he
    simp [SKV] at he

theorem alloc0_kmapE :
    instantiateL L0E (metaCommitRL L0E) genesis KMap Quintessence.C411.Alloc0C = some (thK 7 8 9 10, σ0 7 8 9 10) := by
  rw [Quintessence.C411.instantiateL_mcOnly (A := Quintessence.C411.Alloc0C) (A' := Alloc0) rfl (fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩),
    Quintessence.C412.E.Acc.instantiateL_KMap_eq admAlloc_A0, Quintessence.C49.instantiateL_L0]
  show instantiate Quintessence.C45.mrun5 genesis KMap Alloc0 = _
  rw [Quintessence.C45.instantiate_mrun5]
  exact C44.ThG.alloc0_kmap

/-- **Non-vacuity of `thG_obs_cleanE`**: on L0E, allocator `A₀` (FS-0 class), K_map's installed
state, π = (7 5000) moving the map head, every hypothesis discharged; the conclusion for `get`. -/
theorem thG_kv_nonvacuousE (q : KVOb) (arg : List Val) (hs : sortsMatch (SKV.argQ q) arg = true)
    (ha : ∀ i ∈ argIds arg, i ∈ (σ0 7 8 9 10).alloc) :
    OutEq (SKV.obs q ((KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)).ren (swapF 7 5000)) (arg.map (Val.ren (swapF 7 5000))))
      (SOut.ren (swapF 7 5000) (SKV.obs q (KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)) arg)) ∧
    State.ren (swapF 7 5000) (σ0 7 8 9 10) ≠ σ0 7 8 9 10 := by
  have hp := swapF_perm (a := 7) (b := 5000) (by decide) (by decide)
  refine ⟨thG_obs_cleanE accKE_kmap obsResp_kv admE_A0 alloc0_kmapE .refl ⟨hp.1, hp.2.1⟩
    (fun i hi => by rcases List.mem_append.1 hi with h | h <;> exact hp.2.2 i h)
    (C44.ThG.genesis_fix hp.2.2) (C44.ThG.kfix_kmap C44.ThG.kvIds_fix) q arg (inpQ_kmap _ q arg) hs ha,
    (C44.ThG.thG_kv_nonvacuous).2.2.2.2.2.2⟩

/-- **Non-vacuity of `thG_op_okEE`** for `put([97],[98])` (all hypotheses discharged). -/
theorem thG_op_kv_nonvacuousE :
    SEq (KMap.alpha (thetaRen (swapF 7 5000) (thK 7 8 9 10)) (State.ren (swapF 7 5000) (σ0 7 8 9 10)))
      ((KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)).ren (swapF 7 5000)) ∧
    ∃ s₁ r₁ s₂ r₂, SKV.ops .put (KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)) [.str [97], .str [98]] (.ok s₁ r₁) ∧
      SKV.ops .put (KMap.alpha (thetaRen (swapF 7 5000) (thK 7 8 9 10)) (State.ren (swapF 7 5000) (σ0 7 8 9 10)))
        ([.str [97], .str [98]].map (Val.ren (swapF 7 5000))) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren (swapF 7 5000)) ∧ OutEq r₂ (SOut.ren (swapF 7 5000) r₁) := by
  have hp := swapF_perm (a := 7) (b := 5000) (by decide) (by decide)
  exact thG_op_okEE (o := KVOp.put) accKE_kmap admE_A0 alloc0_kmapE .refl ⟨hp.1, hp.2.1⟩
    (fun i hi => by rcases List.mem_append.1 hi with h | h <;> exact hp.2.2 i h)
    (C44.ThG.genesis_fix hp.2.2) (C44.ThG.kfix_kmap C44.ThG.kvIds_fix).1 (by decide) _ rfl rfl
    (fun i hi => by simp [argIds, Val.ident?] at hi) 0 trivial ⟨_, _, kvPut_spec _ _ _⟩

end Quintessence.C413.ThGE
