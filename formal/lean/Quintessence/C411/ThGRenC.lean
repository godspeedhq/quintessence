import Quintessence.C411.EquivC
import Quintessence.C44.Accommodation2.ThGOp
import Quintessence.C49.MachineL

/-!
# F-024: the conjugate-allocator closure on the corrected machine `L0C`

Status: **Machine-checked.** Port of `C44/Accommodation2/ThGRen.lean`'s closure lemmas to
`runCL L0C (metaCommitRL L0C)` / `KReachRL L0C` / `instantiateL L0C`:

* `metaCommit_renC` — MC-T2c for `metaCommit L0C` (`applyOps L0C = applyOps L0`, C410
  `applyOps_L0C`; `installFails` via `Dep.evalC_ren`);
* `metaCommitRL_ok_renC` — renamed `ok` meta-commits of `metaCommitRL L0C`;
* `runCL_conjC`, `kreachRL_conjC` (frozen), `runScriptL_conjC`, `instantiateL_conjC`;
* `admAlloc_conj` (C44, logic-free on the `L0` class) is reused unchanged.
Invocations use `Dep.invoke_renC` (exact `L0C` invocation equivariance, `EquivC.lean`).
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
open Quintessence.C48
open Quintessence.C44.ThG (conjA conj_mc conj_inv admissibleMR_ren resolveR_ren slotsOK_ren scommit_inst_ren
  clauseIds_ren thetaRen thetaRen_append ScriptFix scIds Commit.ren)
open Quintessence.C49 (metaCommitRL runCL runScriptL instantiateL KReachRL)

section MC
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem installFails_renC (p : Nat) (ws : WS Formula Query) :
    installFails L0C p (WS.ren π ws) = (installFails L0C p ws).map π := by
  have hm : ∀ c g κ, (Fact.guard (π c) p (π g) (Formula.ren π κ) ∈ ws.F.map (Fact.ren π)) ↔
      Fact.guard c p g κ ∈ ws.F := fun c g κ => mem_ren_iff hπ (f := Fact.guard c p g κ)
  have he : ∀ κ, L0C.eval (Formula.ren π κ) (idS (ws.F.map (Fact.ren π))) (metaParams p) =
      L0C.eval κ (idS ws.F) (metaParams p) :=
    fun κ => (Dep.evalC_ren hπ (idS_ren hπ ws.F) κ (metaParams p)).1
  show dedup (((ws.newGuards.map (Gg π)).filter (fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F.map (Fact.ren π)) &&
    !L0C.eval e.2.2 (idS (ws.F.map (Fact.ren π))) (metaParams p))).map Prod.fst) = _
  unfold installFails
  rw [filter_map_comm (p := fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F) &&
    !L0C.eval e.2.2 (idS ws.F) (metaParams p)) (fun e => by simp only [Gg, hm, he]), List.map_map,
    show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

/-- **MC-T2c for `metaCommit L0C`.** -/
theorem metaCommit_renC (σ : St) (p : Nat) (ops : List (MetaOp Formula Query)) :
    metaCommit L0C (State.ren π σ) p (ops.map (MetaOp.ren π)) = MRes.ren π (metaCommit L0C σ p ops) := by
  have h0 : (⟨(State.ren π σ).F, (State.ren π σ).alloc, [], []⟩ : WS Formula Query) =
      WS.ren π ⟨σ.F, σ.alloc, [], []⟩ := rfl
  unfold metaCommit
  rw [h0, Quintessence.C410.applyOps_L0C, Quintessence.C410.applyOps_L0C, applyOps_ren hπ hG,
    show (State.ren π σ).alloc = σ.alloc.map π from rfl, admissibleM_ren hπ]
  cases admissibleM σ.alloc ops
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases applyOps L0 p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok ws =>
      simp only [Except.map, installFails_renC hπ hG, ne_eq, List.map_eq_nil_iff]
      split
      · rfl
      · simp only [MRes.ren, State.ren, WS.ren, List.flatMap_map, mints_ren hπ, List.map_flatMap]

/-- Renamed `ok` meta-commits of `metaCommitRL L0C`. -/
theorem metaCommitRL_ok_renC {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitRL L0C σ p ops M = .ok σ' M') :
    metaCommitRL L0C (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) = .ok (State.ren π σ') (M'.map π) := by
  unfold metaCommitRL at h ⊢
  rw [admissibleMR_ren hπ hG, resolveR_ren hπ]
  cases hadm : admissibleMR σ ops M
  · rw [hadm] at h; cases h
  · rw [hadm] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hr : resolveR ops M with
    | error i => rw [hr] at h; cases h
    | ok ops' =>
      rw [hr] at h
      simp only [Except.map] at h ⊢
      rw [Quintessence.C45.metaCommit5_eq, Quintessence.C45.liftIdx_ok] at h ⊢
      rw [metaCommit_renC hπ hG, h]; rfl

end MC

/-! ## Closure under the conjugate allocator -/

section Conj
variable {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i)
include hP hG

/-- One commit of `A` on the corrected machine, renamed, is a commit of `conjA π A`. -/
theorem runCL_conjC {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runCL L0C (metaCommitRL L0C) A σ κ = some (σ', outs)) :
    runCL L0C (metaCommitRL L0C) (conjA π A) (State.ren π σ) (Commit.ren π κ) =
      some (State.ren π σ', outs.map (renLL π)) := by
  cases κ with
  | inv p o args w =>
    simp only [runCL] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Commit.ren, runCL]
      rw [Dep.invoke_renC hP.1 hG σ p o args w (A.inv σ p o args w) _
        (fun _ _ e _ => conj_inv hP σ p o args w e), hI]
      rfl
    · cases h
  | mc p ops =>
    simp only [runCL] at h
    split at h
    · rename_i σ1 M1 hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Commit.ren, runCL]
      rw [conj_mc hP, metaCommitRL_ok_renC hP.1 hG hM]
      rfl
    · cases h

/-- **Closure lemma on the corrected machine (frozen run class).** -/
theorem kreachRL_conjC {A : Allocator} {pK : Nat} {VK VK' : List Nat} {σ₀ σ : St}
    (h : KReachRL L0C (metaCommitRL L0C) A .frozen pK VK σ₀ σ) :
    KReachRL L0C (metaCommitRL L0C) (conjA π A) .frozen pK VK' (State.ren π σ₀) (State.ren π σ) := by
  induction h with
  | refl => exact .refl
  | @step σ1 σ2 κ outs _ _ hr ih =>
    refine .step ih ?_ (runCL_conjC hP hG hr)
    cases κ with
    | inv => trivial
    | mc => exact Or.inl rfl

theorem runScriptL_conjC {A : Allocator} {slots : List (Nat × Nat × Nat)} :
    ∀ (cs : List SCommit) (σ : St) (θ θf : Theta) (σf : St),
    (∀ c ∈ cs, ∀ x ∈ scIds c, π x = x) →
    runScriptL L0C (metaCommitRL L0C) A slots σ θ cs = some (θf, σf) →
    runScriptL L0C (metaCommitRL L0C) (conjA π A) slots (State.ren π σ) (thetaRen π θ) cs =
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
        rw [conj_mc hP, metaCommitRL_ok_renC hP.1 hG hM]
        have := ih _ _ _ _ hcs h
        rw [thetaRen_append] at this
        simpa [thetaRen, List.map_map, Function.comp_def] using this
      · cases h
    | inv p o args w =>
      simp only [SCommit.ren] at h ⊢
      split at h
      · rename_i σ1 Z outs hI
        rw [show List.map (fun e => (e.fst, List.map (Val.ren π) e.snd)) w = wren π w from rfl,
          Dep.invoke_renC hP.1 hG σ p o args w (A.inv σ p o args w) _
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
theorem instantiateL_conjC {S : P2.Spec} {K : Tmpl S} {A : Allocator} {Γ : St} (hΓ : State.ren π Γ = Γ)
    (hfix : ScriptFix K π) {θ : Theta} {σ₀ : St}
    (h : instantiateL L0C (metaCommitRL L0C) Γ K A = some (θ, σ₀)) :
    instantiateL L0C (metaCommitRL L0C) Γ K (conjA π A) = some (thetaRen π θ, State.ren π σ₀) := by
  unfold instantiateL at h ⊢
  have := runScriptL_conjC hP hG K.script Γ [] θ σ₀ hfix h
  rw [hΓ] at this
  exact this

end Conj

end Quintessence.C411.ThGC
