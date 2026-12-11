import Quintessence.C412.CostInv
import Quintessence.C412.Swap
import Quintessence.C412.CoreRen

/-!
# MC-T14′(d) on the corrected-cost machine `L0E` (row B-T14d, L0E half)

Status: **Machine-checked.** `costC_ren` (exact renaming equivariance of FS-12.7's corrected cost,
from `CostInv.costUC_inv`); the `L0E` forms of step 9's `budgetHit`, `violHit`, `vetoB`, `vetoV`,
`BOf`, `VOf` under renaming; and **`fuelMintInvariantE`**: C43's `FuelMintInvariant` for `L0E`
(touches, fuel, the corrected cost, `budgetHit`, `B`, `V` all unchanged by a renaming of fresh mints).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48

section Exact
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

/-- Exact renaming equivariance of the corrected fuel cost. -/
theorem costC_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (φ : Formula) (P : Params) :
    costC (Formula.ren π φ) S' (renP π P) = costC φ S P := by
  have hSR : SRel π φ.refs S S' := fun r _ => by rw [hS r]; exact SetEq.refl _
  exact costUC_inv hπ (PRel.renP hπ P) hSR 64

variable (hG : ∀ i ∈ genesisIds, π i = i)
include hG

theorem budgetHit_renE (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    budgetHit L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = budgetHit L0E F F' dm dp p o g κ := by
  unfold budgetHit
  rw [scope_L0E, Quintessence.C411.Dep.scope_renC hπ hG, Quintessence.C411.Dep.deltaC_renC hπ hG, fuel_ren hπ,
    show conParams p (π o) = renP π (conParams p o) from rfl, L0E_cost,
    costC_ren hπ (conS_ren hπ F F' dm dp) κ _]
  congr 1
  exact decide_eq_decide.2 (not_congr (self_ren hG hπ g))

theorem violHit_renE (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    violHit L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = violHit L0E F F' dm dp p o g κ := by
  unfold violHit
  rw [budgetHit_renE hπ hG, show conParams p (π o) = renP π (conParams p o) from rfl, L0E_eval,
    (Quintessence.C411.Dep.evalC_ren hπ (conS_ren hπ F F' dm dp) κ _).1]

theorem trig_L0E : trig L0E = trig L0C := trig_costSwap costSwap_L0E_L0C

theorem vetoB_renE (F F' dm dp : List FactL) (p o : Nat) :
    vetoB L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoB L0E F F' dm dp p o).map π := by
  unfold vetoB
  rw [trig_L0E hπ hG, Quintessence.C411.Dep.trig_renC hπ hG, ← trig_L0E hπ hG,
    filter_map_comm (p := fun e => budgetHit L0E F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact budgetHit_renE hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

theorem vetoV_renE (F F' dm dp : List FactL) (p o : Nat) :
    vetoV L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoV L0E F F' dm dp p o).map π := by
  unfold vetoV
  rw [trig_L0E hπ hG, Quintessence.C411.Dep.trig_renC hπ hG, ← trig_L0E hπ hG,
    filter_map_comm (p := fun e => violHit L0E F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact violHit_renE hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

end Exact

section Fuel
open Quintessence.C411.Dep (Tof FpOf dmOf dpOf)

theorem FpOfL_L0E (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (F : List FactL) : FpOfL L0E code p args w zf F = FpOf code p args w zf F :=
  FpOfL_costSwap code p args w zf F costSwap_L0E_L0C
theorem dmOfL_L0E (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (F : List FactL) : dmOfL L0E code p args w zf F = dmOf code p args w zf F :=
  dmOfL_costSwap code p args w zf F costSwap_L0E_L0C
theorem dpOfL_L0E (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (F : List FactL) : dpOfL L0E code p args w zf F = dpOf code p args w zf F :=
  dpOfL_costSwap code p args w zf F costSwap_L0E_L0C

/-- **MC-T14′(d) statement over `L0E`** (C43's `FuelMintInvariant`, corrected cost, `L0E`'s step 9). -/
def FuelMintInvariantE : Prop :=
  ∀ (ζ : Nat → Nat), PermFixGen ζ → ∀ (σ : StL) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat) (code : Code Formula Query),
    findOp σ.F o = some code →
    (∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) → (∀ e, zf' e = ζ (zf e)) →
    (∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      touches (scope L0E κ) (dmOf code p args w zf' σ.F ++ dpOf code p args w zf' σ.F) =
        touches (scope L0E κ) (dmOf code p args w zf σ.F ++ dpOf code p args w zf σ.F) ∧
      fuel σ.F g (deltaC (scope L0E κ) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F)) =
        fuel σ.F g (deltaC (scope L0E κ) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)) ∧
      L0E.cost κ (conS σ.F (FpOf code p args w zf' σ.F) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F))
          (conParams p o) =
        L0E.cost κ (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F))
          (conParams p o) ∧
      budgetHit L0E σ.F (FpOf code p args w zf' σ.F) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F)
          p o g κ =
        budgetHit L0E σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)
          p o g κ) ∧
    BOfL L0E code p o args w zf' σ.F = BOfL L0E code p o args w zf σ.F ∧
    VOfL L0E code p o args w zf' σ.F = VOfL L0E code p o args w zf σ.F

theorem fuelMintInvariantE : FuelMintInvariantE := by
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
  have hC := fuelMintInvariantC ζ hP σ p o args w zf zf' code hc hfix hzf
  refine ⟨?_, ?_, ?_⟩
  · intro c q g κ hm
    obtain ⟨h1, h2, -, -⟩ := hC.1 c q g κ hm
    have hid : ∀ i ∈ Fact.idents L0 (Fact.guard c q g κ), ζ i = i :=
      fun i hi => hL i (List.mem_flatMap.2 ⟨_, hm, hi⟩)
    have hκ : Formula.ren ζ κ = κ := Formula.ren_fix (fun i hi => hid i (by simp [Fact.idents, hi]))
    have hg : ζ g = g := hid g (by simp [Fact.idents])
    rw [scope_L0E]
    refine ⟨h1, h2, ?_, ?_⟩
    · have := costC_ren hπ (conS_ren hπ σ.F (FpOf code p args w zf σ.F)
        (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)) κ (conParams p o)
      rw [hκ, hF, hcp] at this
      rw [L0E_cost, hFp, hdm, hdp]; exact this
    · have := budgetHit_renE hπ hG σ.F (FpOf code p args w zf σ.F)
        (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F) p o g κ
      rw [hF, ho, hg, hκ] at this
      rw [hFp, hdm, hdp]; exact this
  · unfold BOfL
    rw [FpOfL_L0E, dmOfL_L0E, dpOfL_L0E, FpOfL_L0E, dmOfL_L0E, dpOfL_L0E, hFp, hdm, hdp]
    have hB := vetoB_renE hπ hG σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
      (dpOf code p args w zf σ.F) p o
    rw [hF, ho] at hB
    rw [hB]
    apply nat_fix
    intro c hcB
    obtain ⟨q, g, κ, hm⟩ := vetoB_subL hcB
    exact hL c (List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩)
  · unfold VOfL
    rw [FpOfL_L0E, dmOfL_L0E, dpOfL_L0E, FpOfL_L0E, dmOfL_L0E, dpOfL_L0E, hFp, hdm, hdp]
    have hV := vetoV_renE hπ hG σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
      (dpOf code p args w zf σ.F) p o
    rw [hF, ho] at hV
    rw [hV]
    apply nat_fix
    intro c hcV
    obtain ⟨q, g, κ, hm⟩ := vetoV_subL hcV
    exact hL c (List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩)

end Fuel

end Quintessence.C412
