import Quintessence.C412.CoreInv
import Quintessence.C411.ThGRenC
import Quintessence.C45.Acc.SlotAlpha
import Quintessence.C43.EquivMint

/-!
# C-4.12, §4.3 items 26–27 (part 2): MC-T2c, MC-T2b(a), MC-T14′(d) on the L0C machine

Status: **Machine-checked.**

* `metaCommitRL_slot_alphaL` — `metaCommitR5_slot_alpha` **for every logic** (`metaCommitRL L`):
  renaming the slot keys of a batch (ζ fixing its literals) does not change the result.
* `metaCommitRL_renC` — **MC-T2c, meta half, every result**, for `metaCommitRL L0C`
  (C45 `metaCommitR5_ren`, `MRes.ren5`: `install` index lists unrenamed).
* `step_renC`, `steps_renC`, **`reachable_renC`** — MC-T2c `Reachable σ ⇒ Reachable (π·σ)` on
  `C410.Step`/`C410.Reachable` (C45 `step_ren`, `steps_ren`, `reachable_ren`).
* **`mintRenamingRC`** — MC-T2b(a), meta half, `metaCommitRL L0C` (C45 `mintRenamingR5`: equal results).
* **`mintRenamingC`** — MC-T2b(a), invocations, `invoke L0C` (C43 `mintRenaming`; equal results, and
  the `ResEquiv` form `mintRenamingC_equiv`).
* **`fuelMintInvariantC`** — MC-T14′(d) (C43 `FuelMintInvariant`) with `L0C`, C411's `Dep` step functions.
* Non-vacuity: `Cex.reachable_renC_instance` (a reachable state moved by a non-trivial π).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C412

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL)
open Quintessence.C44.ThG (admissibleMR_ren resolveR_ren)
open Quintessence.C45.Acc (MRes.ren5 guardIdx_ren admissibleMR_slot_alpha resolveR_slot_alpha)

/-! ## Slot-key α-renaming, every logic -/

theorem metaCommitRL_slot_alphaL {L : Logic Formula Query} {ζ : Nat → Nat} (hζ : ∀ a b, ζ a = ζ b → a = b)
    (σ : St) (p : Nat) {ops : List MetaOpR} (M : List Nat) (hfix : ∀ x ∈ litsR ops, ζ x = x) :
    metaCommitRL L σ p (ops.map (MetaOpR.ren ζ)) M = metaCommitRL L σ p ops M := by
  unfold metaCommitRL
  rw [admissibleMR_slot_alpha hζ σ M hfix, resolveR_slot_alpha hζ ops M hfix]

/-! ## MC-T2c, meta half, every result, `L0C` -/

section Ren
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem metaCommitRL_renC (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    metaCommitRL L0C (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) =
      MRes.ren5 π (metaCommitRL L0C σ p ops M) := by
  unfold metaCommitRL
  rw [admissibleMR_ren hπ hG, resolveR_ren hπ]
  cases hadm : admissibleMR σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hr : resolveR ops M with
    | error i => rfl
    | ok ops' =>
      simp only [Except.map]
      rw [Quintessence.C45.metaCommit5_eq, Quintessence.C45.metaCommit5_eq,
        Quintessence.C411.ThGC.metaCommit_renC hπ hG]
      cases metaCommit L0C σ p ops' with
      | install C => simp only [MRes.ren, Quintessence.C45.liftIdx, MRes.ren5, guardIdx_ren hπ]
      | _ => rfl

end Ren

/-! ## `reachable_ren` on the L0C machine -/

theorem step_renC {π : Nat → Nat} (hP : PermFixGen π) {σ σ' : St} (h : Quintessence.C410.Step σ σ') :
    Quintessence.C410.Step (State.ren π σ) (State.ren π σ') := by
  have hP' : Perm π := ⟨hP.1, hP.2.1⟩
  cases h with
  | inv p o args w zf Z outs h =>
    have e := Quintessence.C411.Dep.invoke_renC hP.1 hP.2.2 σ p o args w zf
      (fun e => π (zf (Tg (linv π) e)))
      (fun _ _ e _ => by simp only [Quintessence.C44.ThG.T_li hP'])
    rw [h] at e
    exact .inv p (π o) _ _ _ _ _ e
  | mc p ops M h =>
    exact .mc p _ _ (Quintessence.C411.ThGC.metaCommitRL_ok_renC hP.1 hP.2.2 h)

theorem steps_renC {π : Nat → Nat} (hP : PermFixGen π) {σ σ' : St} (h : Quintessence.C410.Steps σ σ') :
    Quintessence.C410.Steps (State.ren π σ) (State.ren π σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (step_renC hP s)

/-- **MC-T2c (`reachable_ren`) on the L0C machine.** -/
theorem reachable_renC {π : Nat → Nat} (hP : PermFixGen π) {σ : St} (h : Quintessence.C410.Reachable σ) :
    Quintessence.C410.Reachable (State.ren π σ) := by
  have := steps_renC hP h
  rwa [Quintessence.C44.ThG.genesis_fix hP.2.2] at this

/-! ## MC-T2b(a) on the L0C machine -/

/-- **MC-T2b(a), meta half, `metaCommitRL L0C`** (C45 `mintRenamingR5`): equal results. -/
theorem mintRenamingRC (ζ : Nat → Nat) (hζ : PermFixGen ζ) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, ζ i = i) :
    metaCommitRL L0C σ p ops (M.map ζ) = MRes.ren5 ζ (metaCommitRL L0C σ p ops M) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hl : ∀ i ∈ litsR ops, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := metaCommitRL_renC hζ.1 hζ.2.2 σ p ops M
  rw [state_fix hA, metaCommitRL_slot_alphaL hζ.1 σ p _ hl] at h
  exact h

/-- The step-6 mint requests over `L0C` are fixed pointwise by ζ. -/
theorem mint_requests_fixedC {ζ : Nat → Nat} (hζ : PermFixGen ζ) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} (hL : ∀ i ∈ live L0 σ.F, ζ i = i) (hai : ∀ i ∈ argIdents args w, ζ i = i)
    {code : Code Formula Query} (hc : findOp σ.F o = some code) :
    ∀ e ∈ Quintessence.C411.Dep.Tof code p args w σ.F, Tg ζ e = e := by
  have hT := Quintessence.C411.Dep.Tof_renC hζ.1 code p args w σ.F
  rw [code_fix_of_findOp hc hL, args_fix hai, wren_fix hai, facts_fix hL] at hT
  exact map_eq_self_of hT.symm

/-- **MC-T2b(a), invocations, `invoke L0C`** (C43 `mintRenaming`): equal results. -/
theorem mintRenamingC (ζ : Nat → Nat) (hP : PermFixGen ζ) (σ : StL) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) (hzf : ∀ e, zf' e = ζ (zf e)) :
    invoke L0C σ p o args w zf' = Res.ren ζ (invoke L0C σ p o args w zf) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ code, findOp σ.F o = some code →
      ∀ e ∈ Quintessence.C411.Dep.Tof code p args w σ.F, zf' (Tg ζ e) = ζ (zf e) := by
    intro code hc e he
    rw [mint_requests_fixedC hP hL hai hc e he, hzf]
  have h := Quintessence.C411.Dep.invoke_renC hP.1 hP.2.2 σ p o args w zf zf' hz
  rw [state_fix hA, ho, args_fix hai, wren_fix hai] at h
  exact h

/-- **MC-T2b(a), invocations, `L0C`, in C43's `MintRenaming` form** (`ResEquiv`). -/
theorem mintRenamingC_equiv (ζ : Nat → Nat) (hP : PermFixGen ζ) (σ : StL) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) (hzf : ∀ e, zf' e = ζ (zf e)) :
    ResEquiv (invoke L0C σ p o args w zf') (Res.ren ζ (invoke L0C σ p o args w zf)) := by
  rw [mintRenamingC ζ hP σ p o args w zf zf' hfix hzf]; exact ResEquiv.refl _

/-! ## MC-T14′(d) on the L0C machine -/

section Fuel
open Quintessence.C411.Dep (Tof FpOf dmOf dpOf BOf VOf)

/-- **MC-T14′(d) statement over `L0C`**: C43's `FuelMintInvariant` with `L0C`, `Dep`'s step functions. -/
def FuelMintInvariantC : Prop :=
  ∀ (ζ : Nat → Nat), PermFixGen ζ → ∀ (σ : StL) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat) (code : Code Formula Query),
    findOp σ.F o = some code →
    (∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) → (∀ e, zf' e = ζ (zf e)) →
    (∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      touches (scope L0C κ) (dmOf code p args w zf' σ.F ++ dpOf code p args w zf' σ.F) =
        touches (scope L0C κ) (dmOf code p args w zf σ.F ++ dpOf code p args w zf σ.F) ∧
      fuel σ.F g (deltaC (scope L0C κ) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F)) =
        fuel σ.F g (deltaC (scope L0C κ) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)) ∧
      L0C.cost κ (conS σ.F (FpOf code p args w zf' σ.F) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F))
          (conParams p o) =
        L0C.cost κ (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F))
          (conParams p o) ∧
      budgetHit L0C σ.F (FpOf code p args w zf' σ.F) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F)
          p o g κ =
        budgetHit L0C σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)
          p o g κ) ∧
    BOf code p o args w zf' σ.F = BOf code p o args w zf σ.F ∧
    VOf code p o args w zf' σ.F = VOf code p o args w zf σ.F

theorem vetoB_subL {L : Logic Formula Query} {F F' dm dp : List FactL} {p o c : Nat}
    (h : c ∈ vetoB L F F' dm dp p o) : ∃ q g κ, Fact.guard c q g κ ∈ F := by
  obtain ⟨q, g, κ, hm, _⟩ := mem_vetoB.1 h
  exact ⟨q, g, κ, hm⟩

theorem vetoV_subL {L : Logic Formula Query} {F F' dm dp : List FactL} {p o c : Nat}
    (h : c ∈ vetoV L F F' dm dp p o) : ∃ q g κ, Fact.guard c q g κ ∈ F := by
  obtain ⟨q, g, κ, hm, _⟩ := mem_vetoV.1 h
  exact ⟨q, g, κ, hm⟩

/-- **MC-T14′(d) on the L0C machine.** -/
theorem fuelMintInvariantC : FuelMintInvariantC := by
  intro ζ hP σ p o args w zf zf' code hc hfix hzf
  have hπ := hP.1
  have hG := hP.2.2
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ e ∈ Tof code p args w σ.F, zf' (Tg ζ e) = ζ (zf e) := by
    intro e he; rw [mint_requests_fixedC hP hL hai hc e he, hzf]
  have hcode := code_fix_of_findOp hc hL
  have hF := facts_fix hL
  have hargs := args_fix hai
  have hw := wren_fix hai
  have hFp := Quintessence.C411.Dep.FpOf_renC hπ code p args w zf zf' σ.F hz
  have hdm := Quintessence.C411.Dep.dmOf_renC hπ code p args w zf zf' σ.F hz
  have hdp := Quintessence.C411.Dep.dpOf_renC hπ code p args w zf zf' σ.F hz
  rw [hcode, hargs, hw, hF] at hFp hdm hdp
  have hcp : renP ζ (conParams p o) = conParams p o := by
    show (⟨[], [], [], .prin p, some (ζ o)⟩ : Params) = _; rw [ho]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro c q g κ hm
    have hid : ∀ i ∈ Fact.idents L0 (Fact.guard c q g κ), ζ i = i :=
      fun i hi => hL i (List.mem_flatMap.2 ⟨_, hm, hi⟩)
    have hκ : Formula.ren ζ κ = κ := Formula.ren_fix (fun i hi => hid i (by simp [Fact.idents, hi]))
    have hg : ζ g = g := hid g (by simp [Fact.idents])
    have hsc : (scope L0C κ).map ζ = scope L0C κ := by
      rw [← Quintessence.C411.Dep.scope_renC hπ hG, hκ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := Quintessence.C411.Dep.touches_renC hπ hG (scope L0C κ)
        (Quintessence.C411.Dep.dmOf code p args w zf σ.F ++ Quintessence.C411.Dep.dpOf code p args w zf σ.F)
      rw [hsc, List.map_append] at this
      rw [hdm, hdp]; exact this
    · have := Quintessence.C411.Dep.deltaC_renC hπ hG (scope L0C κ) (dmOf code p args w zf σ.F)
        (dpOf code p args w zf σ.F)
      rw [hsc] at this
      rw [hdm, hdp, this]
    · have := (Quintessence.C411.Dep.evalC_ren hπ (conS_ren hπ σ.F (FpOf code p args w zf σ.F)
        (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)) κ (conParams p o)).2
      rw [hκ, hF, hcp] at this
      rw [hFp, hdm, hdp]; exact this
    · have := Quintessence.C411.Dep.budgetHit_renC hπ hG σ.F (FpOf code p args w zf σ.F)
        (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F) p o g κ
      rw [hF, ho, hg, hκ] at this
      rw [hFp, hdm, hdp]; exact this
  · have hB := Quintessence.C411.Dep.BOf_renC hπ hG code p o args w zf zf' σ.F hz
    rw [hcode, hargs, hw, hF, ho] at hB
    rw [hB]
    apply nat_fix
    intro c hcB
    obtain ⟨q, g, κ, hm⟩ := vetoB_subL hcB
    exact hL c (List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩)
  · have hV := Quintessence.C411.Dep.VOf_renC hπ hG code p o args w zf zf' σ.F hz
    rw [hcode, hargs, hw, hF, ho] at hV
    rw [hV]
    apply nat_fix
    intro c hcV
    obtain ⟨q, g, κ, hm⟩ := vetoV_subL hcV
    exact hL c (List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩)

end Fuel

end Quintessence.C412
