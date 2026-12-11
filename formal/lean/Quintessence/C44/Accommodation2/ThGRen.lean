import Quintessence.C44.Accommodation2.Common

/-!
# Th-G (F-015): renaming closure of K-runs

Status: **Machine-checked.**

* `metaCommitR_ren`: MC-T2c for **repaired** meta-commits (placeholders inside codes
  and constraints, slot keys renamed with everything else): for injective π fixing
  `Gen`, `metaCommitR (π·σ) p (π·ops) (π·M) = π·metaCommitR σ p ops M`.
* `conjA π A`: the **conjugate allocator** `π ∘ A ∘ π⁻¹` (state-based); admissible
  whenever `A` is (`admAlloc_conj`).
* `runC_conj`, `kreach_conj`: a run of `A` renamed by π is a run of `conjA π A`
  (τ = frozen).
* `runScript_conj`, `instantiate_conj`: the installation script under `conjA π A`
  yields `(π∘θ_A, π·σ₀(A))`, provided π fixes Γ and every Ident written in the
  script (its literals, batch slot keys and template slot names: `ScriptFix`).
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

/-! ## Composition of renamings -/

theorem PH.ren_comp (f g : Nat → Nat) (x : PH) : PH.ren g (PH.ren f x) = PH.ren (g ∘ f) x := by
  cases x <;> rfl

theorem MetaOpP.ren_comp (f g : Nat → Nat) (op : MetaOpP Formula Query) :
    MetaOpP.ren g (MetaOpP.ren f op) = MetaOpP.ren (g ∘ f) op := by
  cases op <;> simp [MetaOpP.ren, Code.ren_comp, Formula.ren_comp, PH.ren_comp, List.map_map, Function.comp_def]

theorem MetaOpR.ren_comp (f g : Nat → Nat) (op : MetaOpR) :
    MetaOpR.ren g (MetaOpR.ren f op) = MetaOpR.ren (g ∘ f) op := by
  cases op <;> simp [MetaOpR.ren, MetaOpP.ren_comp, Code.ren_comp, Formula.ren_comp, PH.ren_comp, List.map_map,
    Function.comp_def]

theorem PH.ren_id' (x : PH) : PH.ren (@_root_.id Nat) x = x := by cases x <;> rfl
theorem PH.ren_id_fun : PH.ren (@_root_.id Nat) = @_root_.id PH := funext PH.ren_id'
theorem Fact.ren_id_fun : Fact.ren (@_root_.id Nat) = @_root_.id (Fact Formula Query) := funext Fact.ren_id

theorem MetaOpP.ren_id' (op : MetaOpP Formula Query) : MetaOpP.ren (@_root_.id Nat) op = op := by
  cases op <;> simp [MetaOpP.ren, Code.ren_id, PH.ren_id', PH.ren_id_fun]

theorem MetaOpR.ren_id' (op : MetaOpR) : MetaOpR.ren (@_root_.id Nat) op = op := by
  cases op with
  | base op => simp [MetaOpR.ren, MetaOpP.ren_id']
  | installOpS code sub =>
    simp only [MetaOpR.ren, Code.ren_id]
    congr 1
    conv => rhs; rw [← List.map_id sub]
    exact List.map_congr_left (fun e _ => by simp [PH.ren_id'])
  | installGuardS code sub g =>
    simp only [MetaOpR.ren, Formula.ren_id, PH.ren_id']
    congr 1
    conv => rhs; rw [← List.map_id sub]
    exact List.map_congr_left (fun e _ => by simp [PH.ren_id'])

theorem State.ren_comp (f g : Nat → Nat) (σ : St) : State.ren g (State.ren f σ) = State.ren (g ∘ f) σ := by
  simp [State.ren, List.map_map, Function.comp_def, Fact.ren_comp]

theorem State.ren_id' (σ : St) : State.ren (@_root_.id Nat) σ = σ := by
  cases σ; simp [State.ren, Fact.ren_id, Fact.ren_id_fun]

theorem Val.ren_comp' (f g : Nat → Nat) (v : Val) : Val.ren g (Val.ren f v) = Val.ren (g ∘ f) v := by
  cases v <;> rfl

theorem comp_linv {π : Nat → Nat} (hs : ∀ b, ∃ a, π a = b) : π ∘ linv π = @_root_.id Nat := by
  funext b
  have h : ∃ x, π x = b := hs b
  show π (@dite _ (∃ x, π x = b) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => b)) = b
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- `Commit` renaming. -/
def Commit.ren (π : Nat → Nat) : Commit → Commit
  | .inv p o args w => .inv p (π o) (args.map (Val.ren π)) (wren π w)
  | .mc p ops => .mc p (ops.map (MetaOpR.ren π))

/-! ## MC-T2c for repaired meta-commits -/

section R
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem lookup_ren (rs : List (Nat × Nat)) (x : Nat) :
    (rs.map (fun e => (π e.1, π e.2))).lookup (π x) = (rs.lookup x).map π := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : x = a
    · subst h; simp [List.lookup]
    · have h' : (π x == π a) = false := by simpa using fun e => h (hπ _ _ e)
      have h'' : (x == a) = false := by simpa using h
      simp only [List.map_cons, List.lookup, h', h'', ih]

theorem substF_ren (rs : List (Nat × Nat)) (x : Nat) :
    substF (rs.map (fun e => (π e.1, π e.2))) (π x) = π (substF rs x) := by
  unfold substF
  rw [lookup_ren hπ]
  cases rs.lookup x <;> rfl

omit hπ in
theorem resSub_ren (prev : List (List Nat)) : ∀ sub : List (Nat × PH),
    resSub (prev.map (List.map π)) (sub.map (fun e => (π e.1, e.2.ren π))) =
      (resSub prev sub).map (List.map (fun e => (π e.1, π e.2)))
  | [] => rfl
  | e :: sub => by
    have ih := resSub_ren prev sub
    unfold resSub at ih ⊢
    simp only [List.map_cons, List.mapM_cons, PH.res_ren]
    cases PH.res prev e.2 with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih]
      cases List.mapM (fun e => (PH.res prev e.2).map (fun y => (e.1, y))) sub <;> rfl

theorem resolveOneR_ren (prev : List (List Nat)) (mine : List Nat) (op : MetaOpR) :
    resolveOneR (prev.map (List.map π)) (mine.map π) (MetaOpR.ren π op) =
      (resolveOneR prev mine op).map (MetaOp.ren π) := by
  cases op with
  | base op => exact resolveOne_ren prev mine op
  | installOpS code sub =>
    rcases mine with _ | ⟨o, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOneR, MetaOpR.ren, List.map_cons, List.map_nil, resSub_ren]
      cases resSub prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.map_some, MetaOp.ren, Code.ren_comp]
        rw [show (substF (rs.map (fun e => (π e.1, π e.2))) ∘ π) = (π ∘ substF rs) from
          funext (fun x => substF_ren hπ rs x)]
    · rfl
  | installGuardS code sub g =>
    rcases mine with _ | ⟨c, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOneR, MetaOpR.ren, List.map_cons, List.map_nil, resSub_ren, PH.res_ren]
      cases resSub prev sub with
      | none => rfl
      | some rs =>
        cases PH.res prev g with
        | none => rfl
        | some g' =>
          simp only [Option.map_some, Option.bind_some, MetaOp.ren, Formula.ren_comp]
          rw [show (substF (rs.map (fun e => (π e.1, π e.2))) ∘ π) = (π ∘ substF rs) from
            funext (fun x => substF_ren hπ rs x)]
    · rfl

omit hπ in
theorem nMintsR_ren (op : MetaOpR) : (MetaOpR.ren π op).nMints = op.nMints := by
  cases op with
  | base op => exact nMints_ren op
  | _ => rfl

theorem resolveGoR_ren : ∀ (ops : List MetaOpR) (prev : List (List Nat)) (i : Nat) (M : List Nat),
    resolveGoR (prev.map (List.map π)) i (ops.map (MetaOpR.ren π)) (M.map π) =
      (resolveGoR prev i ops M).map (List.map (MetaOp.ren π))
  | [], _, _, _ => rfl
  | op :: ops, prev, i, M => by
    simp only [List.map_cons, resolveGoR, nMintsR_ren, ← List.map_take, ← List.map_drop, resolveOneR_ren hπ]
    cases resolveOneR prev (M.take op.nMints) op with
    | none => rfl
    | some op' =>
      simp only [Option.map_some]
      rw [show prev.map (List.map π) ++ [(M.take op.nMints).map π] = (prev ++ [M.take op.nMints]).map (List.map π)
        by simp, resolveGoR_ren ops]
      cases resolveGoR (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) <;> rfl

theorem resolveR_ren (ops : List MetaOpR) (M : List Nat) :
    resolveR (ops.map (MetaOpR.ren π)) (M.map π) = (resolveR ops M).map (List.map (MetaOp.ren π)) :=
  resolveGoR_ren hπ ops [] 0 M

theorem filter_notin_ren (l K : List Nat) :
    (l.map π).filter (fun x => !decide (x ∈ K.map π)) = (l.filter (fun x => !decide (x ∈ K))).map π := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  show (!decide (π x ∈ K.map π)) = !decide (x ∈ K)
  rw [decide_eq_decide.2 (mem_mapπ_iff hπ)]

omit hπ in
theorem subKeys_ren (sub : List (Nat × PH)) :
    subKeys (sub.map (fun e => (π e.1, e.2.ren π))) = (subKeys sub).map π := by
  simp [subKeys, List.map_map, Function.comp_def]

omit hπ in
theorem subLits_ren (sub : List (Nat × PH)) :
    subLits (sub.map (fun e => (π e.1, e.2.ren π))) = (subLits sub).map π := by
  simp [subLits, List.flatMap_map, List.map_flatMap, PH.lits_ren]

theorem litIdentsR_ren (op : MetaOpR) : (MetaOpR.ren π op).litIdents = op.litIdents.map π := by
  cases op with
  | base op => exact litIdents_ren op
  | installOpS code sub =>
    simp only [MetaOpR.ren, MetaOpR.litIdents, List.map_append]
    rw [Code.idents_ren, subKeys_ren, subLits_ren, filter_notin_ren hπ]
  | installGuardS code sub g =>
    simp only [MetaOpR.ren, MetaOpR.litIdents, List.map_append, L0_idents_eq]
    rw [Formula.idents_ren, subKeys_ren, subLits_ren, filter_notin_ren hπ, PH.lits_ren]

theorem litsR_ren (ops : List MetaOpR) : litsR (ops.map (MetaOpR.ren π)) = (litsR ops).map π := by
  unfold litsR
  rw [List.flatMap_map]; simp only [litIdentsR_ren hπ]; rw [← List.map_flatMap]

variable (hG : ∀ i ∈ genesisIds, π i = i)
include hG

theorem admissibleMR_ren (σ : St) (ops : List MetaOpR) (M : List Nat) :
    admissibleMR (State.ren π σ) (ops.map (MetaOpR.ren π)) (M.map π) = admissibleMR σ ops M := by
  unfold admissibleMR
  rw [litsR_ren hπ, admissible_ren hπ hG, List.length_map, List.map_map]
  simp only [Function.comp_def, nMintsR_ren]

/-- **MC-T2c for repaired meta-commits** (every state, every batch). -/
theorem metaCommitR_ren (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    metaCommitR (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) = MRes.ren π (metaCommitR σ p ops M) := by
  unfold metaCommitR
  rw [admissibleMR_ren hπ hG, resolveR_ren hπ]
  cases admissibleMR σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases resolveR ops M with
    | error i => rfl
    | ok ops' => exact metaCommit_ren hπ hG σ p ops'

end R

/-! ## The conjugate allocator -/

/-- `conjA π A := π ∘ A ∘ π⁻¹` (on states, commits and mint requests). -/
noncomputable def conjA (π : Nat → Nat) (A : Allocator) : Allocator where
  mc σ p ops := (A.mc (State.ren (linv π) σ) p (ops.map (MetaOpR.ren (linv π)))).map π
  inv σ p o args w e := π (A.inv (State.ren (linv π) σ) p (linv π o) (args.map (Val.ren (linv π)))
    (wren (linv π) w) (Tg (linv π) e))

section Conj
variable {π : Nat → Nat} (hP : Perm π)
include hP

theorem li (x : Nat) : linv π (π x) = x := congrFun (linv_comp hP.1) x
theorem il (x : Nat) : π (linv π x) = x := congrFun (comp_linv hP.2) x

theorem st_li (σ : St) : State.ren (linv π) (State.ren π σ) = σ := by
  rw [State.ren_comp, linv_comp hP.1, State.ren_id']
theorem st_il (σ : St) : State.ren π (State.ren (linv π) σ) = σ := by
  rw [State.ren_comp, comp_linv hP.2, State.ren_id']
theorem ops_li (ops : List MetaOpR) : (ops.map (MetaOpR.ren π)).map (MetaOpR.ren (linv π)) = ops := by
  rw [List.map_map]; conv => rhs; rw [← List.map_id ops]
  exact List.map_congr_left (fun op _ => by
    show MetaOpR.ren (linv π) (MetaOpR.ren π op) = op
    rw [MetaOpR.ren_comp, linv_comp hP.1, MetaOpR.ren_id'])
theorem ops_il (ops : List MetaOpR) : (ops.map (MetaOpR.ren (linv π))).map (MetaOpR.ren π) = ops := by
  rw [List.map_map]; conv => rhs; rw [← List.map_id ops]
  exact List.map_congr_left (fun op _ => by
    show MetaOpR.ren π (MetaOpR.ren (linv π) op) = op
    rw [MetaOpR.ren_comp, comp_linv hP.2, MetaOpR.ren_id'])
theorem vals_li (l : List Val) : (l.map (Val.ren π)).map (Val.ren (linv π)) = l := by
  rw [List.map_map]; conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left (fun v _ => by
    show Val.ren (linv π) (Val.ren π v) = v
    rw [Val.ren_comp', linv_comp hP.1, Val.ren_id])
theorem vals_il (l : List Val) : (l.map (Val.ren (linv π))).map (Val.ren π) = l := by
  rw [List.map_map]; conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left (fun v _ => by
    show Val.ren π (Val.ren (linv π) v) = v
    rw [Val.ren_comp', comp_linv hP.2, Val.ren_id])
theorem w_li (w : List (Nat × List Val)) : wren (linv π) (wren π w) = w := by
  unfold wren; rw [List.map_map]; conv => rhs; rw [← List.map_id w]
  exact List.map_congr_left (fun e _ => by simp [vals_li hP])
theorem w_il (w : List (Nat × List Val)) : wren π (wren (linv π) w) = w := by
  unfold wren; rw [List.map_map]; conv => rhs; rw [← List.map_id w]
  exact List.map_congr_left (fun e _ => by simp [vals_il hP])
theorem T_li (e : Nat × List Val) : Tg (linv π) (Tg π e) = e := by
  simp [Tg, vals_li hP]

theorem conj_mc (σ : St) (p : Nat) (ops : List MetaOpR) :
    (conjA π A).mc (State.ren π σ) p (ops.map (MetaOpR.ren π)) = (A.mc σ p ops).map π := by
  simp only [conjA, st_li hP, ops_li hP]

theorem conj_inv (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (e : Nat × List Val) :
    (conjA π A).inv (State.ren π σ) p (π o) (args.map (Val.ren π)) (wren π w) (Tg π e) = π (A.inv σ p o args w e) := by
  simp only [conjA, st_li hP, li hP, vals_li hP, w_li hP, T_li hP]

variable (hG : ∀ i ∈ genesisIds, π i = i)
include hG

theorem linv_gen : ∀ i ∈ genesisIds, linv π i = i := by
  intro i hi
  have := li hP i
  rw [hG i hi] at this; exact this

theorem res_inadm_iff (r : Res Formula Query) : Res.ren π r = .inadmissible ↔ r = .inadmissible := by
  cases r <;> simp [Res.ren]

/-- The conjugate of an admissible allocator is admissible. -/
theorem admAlloc_conj {A : Allocator} (hA : AdmAlloc A) : AdmAlloc (conjA π A) := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w => ?_⟩
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁ : St, σ = State.ren π σ₁ := ⟨_, (st_il hP σ).symm⟩
    obtain ⟨ops₁, rfl⟩ : ∃ o₁ : List MetaOpR, ops = o₁.map (MetaOpR.ren π) := ⟨_, (ops_il hP ops).symm⟩
    rw [conj_mc hP, admissibleMR_ren hP.1 hG]
    exact hA.1 σ₁ p ops₁
  · obtain ⟨σ₁, rfl⟩ : ∃ σ₁ : St, σ = State.ren π σ₁ := ⟨_, (st_il hP σ).symm⟩
    obtain ⟨o₁, rfl⟩ : ∃ o₁ : Nat, o = π o₁ := ⟨_, (il hP o).symm⟩
    obtain ⟨a₁, rfl⟩ : ∃ a₁ : List Val, args = a₁.map (Val.ren π) := ⟨_, (vals_il hP args).symm⟩
    obtain ⟨w₁, rfl⟩ : ∃ w₁ : List (Nat × List Val), w = wren π w₁ := ⟨_, (w_il hP w).symm⟩
    rw [invoke_ren hP.1 hG σ₁ p o₁ a₁ w₁ (A.inv σ₁ p o₁ a₁ w₁) _ (fun _ _ e _ => conj_inv hP σ₁ p o₁ a₁ w₁ e),
      Ne, res_inadm_iff hP hG]
    exact hA.2 σ₁ p o₁ a₁ w₁

theorem outs_ren_ok {σ σ' : St} {Z : List (Nat × List Val × Nat)} {outs : Outs} :
    Res.ren π (.ok σ' Z outs) = .ok (State.ren π σ') (Z.map (Zg π)) (outs.map (renLL π)) := rfl

/-- One commit of `A`, renamed, is a commit of `conjA π A`. -/
theorem runC_conj {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runC mrunR A σ κ = some (σ', outs)) :
    runC mrunR (conjA π A) (State.ren π σ) (Commit.ren π κ) = some (State.ren π σ', outs.map (renLL π)) := by
  cases κ with
  | inv p o args w =>
    simp only [runC] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Commit.ren, runC]
      rw [invoke_ren hP.1 hG σ p o args w (A.inv σ p o args w) _ (fun _ _ e _ => conj_inv hP σ p o args w e), hI]
      rfl
    · cases h
  | mc p ops =>
    simp only [runC] at h
    split at h
    · rename_i σ1 M1 hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Commit.ren, runC, mrunR]
      rw [conj_mc hP, metaCommitR_ren hP.1 hG]
      unfold mrunR at hM
      rw [hM]; rfl
    · cases h

/-- **Closure lemma (frozen run class).** A K-run of `A` renamed by π is a K-run of
`conjA π A` from the renamed initial state. -/
theorem kreach_conj {A : Allocator} {pK : Nat} {VK VK' : List Nat} {σ₀ σ : St}
    (h : KReach mrunR A .frozen pK VK σ₀ σ) :
    KReach mrunR (conjA π A) .frozen pK VK' (State.ren π σ₀) (State.ren π σ) := by
  induction h with
  | refl => exact .refl
  | @step σ1 σ2 κ outs _ _ hr ih =>
    refine .step ih ?_ (runC_conj hP hG hr)
    cases κ with
    | inv => trivial
    | mc => exact Or.inl rfl

end Conj

/-! ## The installation script -/

/-- Every Ident written in a repaired meta-operation (literals, slot keys,
placeholder literals). -/
def opIds : MetaOpR → List Nat
  | .base op => op.litIdents L0
  | .installOpS code sub => Code.idents L0 code ++ subKeys sub ++ subLits sub
  | .installGuardS code sub g => Formula.idents code ++ subKeys sub ++ subLits sub ++ g.lits

def scIds : SCommit → List Nat
  | .mc _ ops => ops.flatMap opIds
  | .inv _ o args w => o :: argIdents args w

/-- **`ScriptFix K π`**: π fixes every Ident written in K's script (literals, batch
slot keys, template slot names). Encoding-level condition, see F-015. -/
def ScriptFix {S : Spec} (K : Tmpl S) (π : Nat → Nat) : Prop :=
  ∀ c ∈ K.script, ∀ x ∈ scIds c, π x = x

def thetaRen (π : Nat → Nat) (θ : Theta) : Theta := θ.map (List.map (Option.map π))

theorem thetaGet_ren (π : Nat → Nat) (θ : Theta) (k j : Nat) :
    thetaGet (thetaRen π θ) k j = (thetaGet θ k j).map π := by
  unfold thetaGet thetaRen
  rw [List.getElem?_map]
  cases θ[k]? with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.bind_some, List.getElem?_map]
    cases l[j]? with
    | none => rfl
    | some x => cases x <;> rfl

theorem instS_ren {π : Nat → Nat} (slots : List (Nat × Nat × Nat)) (θ : Theta) {x : Nat} (hx : π x = x) :
    instS slots (thetaRen π θ) x = π (instS slots θ x) := by
  unfold instS
  cases slots.lookup x with
  | none => exact hx.symm
  | some kj =>
    obtain ⟨k, j⟩ := kj
    simp only [thetaGet_ren]
    cases thetaGet θ k j with
    | none => exact hx.symm
    | some y => rfl

theorem slotsOK_ren (π : Nat → Nat) (slots : List (Nat × Nat × Nat)) (θ : Theta) (ids : List Nat) :
    slotsOK slots (thetaRen π θ) ids = slotsOK slots θ ids := by
  unfold slotsOK
  congr 1; funext x
  cases slots.lookup x with
  | none => rfl
  | some kj => obtain ⟨k, j⟩ := kj; simp [thetaGet_ren]

theorem thetaRen_append (π : Nat → Nat) (θ θ' : Theta) : thetaRen π (θ ++ θ') = thetaRen π θ ++ thetaRen π θ' := by
  simp [thetaRen]

theorem PH.ren_congr' {f g : Nat → Nat} {x : PH} (h : ∀ i ∈ x.lits, f i = g i) : x.ren f = x.ren g := by
  cases x with
  | lit a => simp [PH.ren, h a (by simp [PH.lits])]
  | ph => rfl

theorem MetaOpP.ren_congr' {f g : Nat → Nat} {op : MetaOpP Formula Query} (h : ∀ i ∈ op.litIdents L0, f i = g i) :
    MetaOpP.ren f op = MetaOpP.ren g op := by
  cases op with
  | register => rfl
  | installOp code => simp only [MetaOpP.ren]; rw [Code.ren_congr_idents h]
  | «seal» r o =>
    simp only [MetaOpP.ren]
    rw [PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi])),
      PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi]))]
  | «unseal» r o =>
    simp only [MetaOpP.ren]
    rw [PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi])),
      PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi]))]
  | installGuard code g =>
    simp only [MetaOpP.ren]
    rw [Formula.ren_congr_idents (fun i hi => h i (by simp [MetaOpP.litIdents, hi])),
      PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi]))]
  | removeGuard c => simp only [MetaOpP.ren]; rw [PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi]))]
  | grant b H kind b0 b1 rev =>
    simp only [MetaOpP.ren, MetaOpP.grant.injEq, true_and, and_true]
    exact List.map_congr_left (fun x hx => PH.ren_congr' (fun i hi => h i (by
      simp only [MetaOpP.litIdents, List.mem_flatMap]; exact ⟨x, hx, hi⟩)))
  | revoke g => simp only [MetaOpP.ren]; rw [PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi]))]
  | name s r => simp only [MetaOpP.ren]; rw [PH.ren_congr' (fun i hi => h i (by simp [MetaOpP.litIdents, hi]))]
  | unname => rfl

theorem sub_congr {f g : Nat → Nat} {sub : List (Nat × PH)} (h : ∀ i ∈ subKeys sub ++ subLits sub, f i = g i) :
    sub.map (fun e => (f e.1, e.2.ren f)) = sub.map (fun e => (g e.1, e.2.ren g)) := by
  apply List.map_congr_left
  intro e he
  rw [h e.1 (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)),
    PH.ren_congr' (fun i hi => h i (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hi⟩)))]

theorem MetaOpR.ren_congr' {f g : Nat → Nat} {op : MetaOpR} (h : ∀ i ∈ opIds op, f i = g i) :
    MetaOpR.ren f op = MetaOpR.ren g op := by
  cases op with
  | base op => simp only [MetaOpR.ren]; rw [MetaOpP.ren_congr' h]
  | installOpS code sub =>
    simp only [MetaOpR.ren, opIds] at h ⊢
    rw [Code.ren_congr_idents (fun i hi => h i (by simp [hi])),
      sub_congr (fun i hi => h i (by
        rcases List.mem_append.1 hi with hi | hi
        · exact List.mem_append_left _ (List.mem_append_right _ hi)
        · exact List.mem_append_right _ hi))]
  | installGuardS code sub g =>
    simp only [MetaOpR.ren, opIds] at h ⊢
    rw [Formula.ren_congr_idents (fun i hi => h i (by simp [hi])),
      sub_congr (fun i hi => h i (by
        rcases List.mem_append.1 hi with hi | hi
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hi))
        · exact List.mem_append_left _ (List.mem_append_right _ hi))),
      PH.ren_congr' (fun i hi => h i (by simp [hi]))]

theorem SCommit.ren_comp (f g : Nat → Nat) (c : SCommit) : SCommit.ren g (SCommit.ren f c) = SCommit.ren (g ∘ f) c := by
  cases c with
  | mc p ops => simp [SCommit.ren, List.map_map, Function.comp_def, MetaOpR.ren_comp]
  | inv p o args w => simp [SCommit.ren, List.map_map, Function.comp_def, Val.ren_comp']

theorem Val.ren_congr' {f g : Nat → Nat} {v : Val} (h : ∀ i ∈ v.ident?.toList, f i = g i) : Val.ren f v = Val.ren g v := by
  cases v <;> simp_all [Val.ren, Val.ident?]

theorem SCommit.ren_congr' {f g : Nat → Nat} {c : SCommit} (h : ∀ i ∈ scIds c, f i = g i) :
    SCommit.ren f c = SCommit.ren g c := by
  cases c with
  | mc p ops =>
    simp only [SCommit.ren, scIds] at h ⊢
    congr 1
    exact List.map_congr_left (fun op hop => MetaOpR.ren_congr' (fun i hi => h i (List.mem_flatMap.2 ⟨op, hop, hi⟩)))
  | inv p o args w =>
    simp only [SCommit.ren, scIds, argIdents] at h ⊢
    have hv : ∀ v ∈ args ++ w.flatMap Prod.snd, Val.ren f v = Val.ren g v := fun v hv =>
      Val.ren_congr' (fun i hi => h i (List.mem_cons_of_mem _ (mem_identsOf hv i hi)))
    rw [h o (List.mem_cons_self)]
    congr 1
    · exact List.map_congr_left (fun v hv' => hv v (List.mem_append_left _ hv'))
    · apply List.map_congr_left
      intro e he
      simp only [Prod.mk.injEq, true_and]
      exact List.map_congr_left (fun v hv' => hv v (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hv'⟩)))

theorem scommit_inst_ren {π : Nat → Nat} (slots : List (Nat × Nat × Nat)) (θ : Theta) {c : SCommit}
    (hfix : ∀ x ∈ scIds c, π x = x) :
    SCommit.ren (instS slots (thetaRen π θ)) c = SCommit.ren π (SCommit.ren (instS slots θ) c) := by
  rw [SCommit.ren_comp]
  exact SCommit.ren_congr' (fun i hi => instS_ren slots θ (hfix i hi))

theorem clauseIds_ren (π : Nat → Nat) (Z : List (Nat × List Val × Nat)) (n : Nat) :
    clauseIds (Z.map (Zg π)) n = (clauseIds Z n).map (Option.map π) := by
  unfold clauseIds
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  have : (Z.map (Zg π)).filter (fun e => decide (e.1 = j)) = (Z.filter (fun e => decide (e.1 = j))).map (Zg π) := by
    rw [List.filter_map]; rfl
  simp only [Function.comp_apply, this]
  generalize Z.filter (fun e => decide (e.1 = j)) = l
  rcases l with _ | ⟨e, _ | ⟨e', l⟩⟩ <;> rfl

section Script
variable {π : Nat → Nat} (hP : Perm π) (hG : ∀ i ∈ genesisIds, π i = i)
include hP hG

theorem runScript_conj {A : Allocator} {slots : List (Nat × Nat × Nat)} :
    ∀ (cs : List SCommit) (σ : St) (θ θf : Theta) (σf : St),
    (∀ c ∈ cs, ∀ x ∈ scIds c, π x = x) →
    runScript mrunR A slots σ θ cs = some (θf, σf) →
    runScript mrunR (conjA π A) slots (State.ren π σ) (thetaRen π θ) cs = some (thetaRen π θf, State.ren π σf) := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θf σf _ h
    simp only [runScript, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro σ θ θf σf hfix h
    have hc := hfix c List.mem_cons_self
    have hcs := fun c' hc' => hfix c' (List.mem_cons_of_mem _ hc')
    simp only [runScript] at h ⊢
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
        rw [conj_mc hP]
        unfold mrunR at hM ⊢
        rw [metaCommitR_ren hP.1 hG, hM]
        simp only [MRes.ren]
        have := ih _ _ _ _ hcs h
        rw [thetaRen_append] at this
        unfold mrunR at this
        simpa [thetaRen, List.map_map, Function.comp_def] using this
      · cases h
    | inv p o args w =>
      simp only [SCommit.ren] at h ⊢
      split at h
      · rename_i σ1 Z outs hI
        rw [show List.map (fun e => (e.fst, List.map (Val.ren π) e.snd)) w = wren π w from rfl,
          invoke_ren hP.1 hG σ p o args w (A.inv σ p o args w) _ (fun _ _ e _ => conj_inv hP σ p o args w e), hI]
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

/-- **The script under the conjugate allocator.** -/
theorem instantiate_conj {S : Spec} {K : Tmpl S} {A : Allocator} {Γ : St} (hΓ : State.ren π Γ = Γ)
    (hfix : ScriptFix K π) {θ : Theta} {σ₀ : St} (h : instantiate mrunR Γ K A = some (θ, σ₀)) :
    instantiate mrunR Γ K (conjA π A) = some (thetaRen π θ, State.ren π σ₀) := by
  unfold instantiate at h ⊢
  have := runScript_conj hP hG K.script Γ [] θ σ₀ hfix h
  rw [hΓ] at this
  exact this

end Script

end Quintessence.C44.ThG
