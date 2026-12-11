import Quintessence.C413.DepE
import Quintessence.C411.EquivC
import Quintessence.C412.CoreRen
import Quintessence.C412.VecC
import Quintessence.C412.AccEMach

/-!
# F-026, part 7: MC-T2c and MC-T2b(a) for invocations on the L0E machine (closes L-87)

Status: **Machine-checked.**

`C411.Dep.invoke_renC` (MC-T2c, `invoke L0C`) goes through `budgetHit_renC`, which reads
`L0C.cost = C43.cost` and its renaming invariance. On `L0E` only step 9 changes: the budget test
reads `costC`, whose renaming invariance is F-025's `C412.L0E_cost_inv` (`costUC_inv`). Every
other `*_renC` lemma of `C411.Dep` is about cost-free step functions and is reused verbatim.

* `budgetHit_renE`, `violHit_renE`, `vetoB_renE`, `vetoV_renE`, `BOfE_renE`, `VOfE_renE`;
* **`invoke_renE`** — MC-T2c for invocations on L0E, exact form;
* `step_renE`, `steps_renE`, **`reachable_renE`** — MC-T2c `Reachable σ ⇒ Reachable (π·σ)` on L0E;
* **`mintRenamingE`**, `mintRenamingE_equiv` — MC-T2b(a) for `invoke L0E`;
  `mintRenamingRE` — the meta half (`metaCommitRL L0E = metaCommitRL L0C`);
* non-vacuity: `Cex.reachable_ren_instanceE`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.C413.EquivE

open Quintessence.C43 hiding BOf DepHyp DepHyp0 FpOf HOf IOf P0of P1of Rd_sub_dep Tof VOf Zof admissible_seteq
  delOf delta_head delta_user depOf dmOf dpOf insOf invoke_core invoke_setext live_seteq meetsW meetsW_of_touch
  mem_dmOf mem_dpOf mintLookup_Z opOf_congr outcome_dependence outcome_dependence0 outsOf progS_seteq
  rows_seteq_of scope_sub_dep zsOf
open Quintessence.C48
open Quintessence.C411.Dep
open Quintessence.C412 (L0E costC L0E_cost_inv)
open Quintessence.C413.DepE (BOfE VOfE invoke_coreE)

theorem L0E_eval_eq : L0E.eval = evalC := rfl
theorem scope_L0E_C : scope L0E = scope L0C := rfl
theorem trig_L0E_C : trig L0E = trig L0C := rfl

section Steps2
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem budgetHit_renE (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    budgetHit L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = budgetHit L0E F F' dm dp p o g κ := by
  unfold budgetHit
  have hc : L0E.cost (Formula.ren π κ)
      (conS (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)))
      (conParams p (π o)) = L0E.cost κ (conS F F' dm dp) (conParams p o) :=
    L0E_cost_inv hπ (PRel.renP hπ (conParams p o))
      (fun r _ => by rw [conS_ren hπ F F' dm dp r]; exact SetEq.refl _)
  rw [scope_L0E_C, scope_renC hπ hG, deltaC_renC hπ hG, fuel_ren hπ, hc]
  congr 1
  exact decide_eq_decide.2 (not_congr (self_ren hG hπ g))

theorem violHit_renE (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    violHit L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = violHit L0E F F' dm dp p o g κ := by
  unfold violHit
  rw [budgetHit_renE hπ hG, show conParams p (π o) = renP π (conParams p o) from rfl, L0E_eval_eq,
    (evalC_ren hπ (conS_ren hπ F F' dm dp) κ _).1]

theorem vetoB_renE (F F' dm dp : List FactL) (p o : Nat) :
    vetoB L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoB L0E F F' dm dp p o).map π := by
  unfold vetoB
  rw [trig_L0E_C, trig_renC hπ hG, filter_map_comm (p := fun e => budgetHit L0E F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact budgetHit_renE hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

theorem vetoV_renE (F F' dm dp : List FactL) (p o : Nat) :
    vetoV L0E (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoV L0E F F' dm dp p o).map π := by
  unfold vetoV
  rw [trig_L0E_C, trig_renC hπ hG, filter_map_comm (p := fun e => violHit L0E F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact violHit_renE hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

theorem BOfE_renE (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat) (F : List FactL)
    (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    BOfE (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (BOfE code p o args w zf F).map π := by
  unfold BOfE
  rw [FpOf_renC hπ code p args w zf zf' F hz, dmOf_renC hπ code p args w zf zf' F hz,
    dpOf_renC hπ code p args w zf zf' F hz, vetoB_renE hπ hG]

theorem VOfE_renE (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat) (F : List FactL)
    (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    VOfE (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (VOfE code p o args w zf F).map π := by
  unfold VOfE
  rw [FpOf_renC hπ code p args w zf zf' F hz, dmOf_renC hπ code p args w zf zf' F hz,
    dpOf_renC hπ code p args w zf zf' F hz, vetoV_renE hπ hG]

end Steps2

/-- **MC-T2c for invocations on the L0E machine, exact form.** -/
theorem invoke_renE {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (σ : StL) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hz : ∀ code, findOp σ.F o = some code → ∀ e ∈ Tof code p args w σ.F, zf' (Tg π e) = π (zf e)) :
    invoke L0E (State.ren π σ) p (π o) (args.map (Val.ren π)) (wren π w) zf' =
      Res.ren π (invoke L0E σ p o args w zf) := by
  cases hop : findOp σ.F o with
  | none =>
    have h' : findOp (State.ren π σ).F (π o) = none := by
      simp only [State.ren]; rw [findOp_ren hπ, hop]; rfl
    unfold invoke; rw [h', hop]; rfl
  | some code =>
    have hz' := hz code hop
    have h' : findOp (State.ren π σ).F (π o) = some (Code.ren π code) := by
      simp only [State.ren]; rw [findOp_ren hπ, hop]; rfl
    rw [invoke_coreE code p o args w zf σ hop, invoke_coreE _ p _ _ _ zf' _ h']
    have hA : (argIdents (args.map (Val.ren π)) (wren π w)).all (fun i => decide (i ∈ (State.ren π σ).alloc)) =
        (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) := allA_ren hπ args w σ.alloc
    rw [hA, show (State.ren π σ).F = σ.F.map (Fact.ren π) from rfl]
    rw [wellShaped_ren, tooBig_ren hπ hG, P0_renC,
      show (Code.ren π code).G = code.G.map (fun e => (e.1, Formula.ren π e.2)) from rfl,
      show (Code.ren π code).Rd = code.Rd.map π from rfl,
      firstFail_renC hπ code.G (progS_ren hπ σ.F code.Rd), litsI_ren hπ,
      zsOf_renC hπ code p args w zf zf' σ.F hz', admissible_renC hπ hG,
      HOf_renC hπ hG code p o args w zf zf' σ.F hz', IOf_renC hπ hG code p args w zf zf' σ.F hz',
      BOfE_renE hπ hG code p o args w zf zf' σ.F hz', VOfE_renE hπ hG code p o args w zf zf' σ.F hz',
      FpOf_renC hπ code p args w zf zf' σ.F hz', Zof_renC hπ code p args w zf zf' σ.F hz',
      outsOf_renC hπ code p args w zf zf' σ.F hz',
      show (State.ren π σ).alloc ++ (zsOf code p args w zf σ.F).map π =
        (σ.alloc ++ zsOf code p args w zf σ.F).map π by simp [State.ren], core9_ren]

/-! ## `reachable_ren` and MC-T2b(a) on L0E -/

open Quintessence.C43.P2
open Quintessence.C45.Acc (MRes.ren5)

theorem mcE : Quintessence.C49.metaCommitRL L0E = Quintessence.C49.metaCommitRL L0C :=
  Quintessence.C412.WC.metaCommitRL_L0E

theorem step_renE {π : Nat → Nat} (hP : PermFixGen π) {σ σ' : St} (h : Quintessence.C412.E.Step σ σ') :
    Quintessence.C412.E.Step (State.ren π σ) (State.ren π σ') := by
  have hP' : Perm π := ⟨hP.1, hP.2.1⟩
  cases h with
  | inv p o args w zf Z outs h =>
    have e := invoke_renE hP.1 hP.2.2 σ p o args w zf
      (fun e => π (zf (Tg (linv π) e)))
      (fun _ _ e _ => by simp only [Quintessence.C44.ThG.T_li hP'])
    rw [h] at e
    exact .inv p (π o) _ _ _ _ _ e
  | mc p ops M h =>
    rw [mcE] at h
    exact .mc p _ _ (by rw [mcE]; exact Quintessence.C411.ThGC.metaCommitRL_ok_renC hP.1 hP.2.2 h)

theorem steps_renE {π : Nat → Nat} (hP : PermFixGen π) {σ σ' : St} (h : Quintessence.C412.E.Steps σ σ') :
    Quintessence.C412.E.Steps (State.ren π σ) (State.ren π σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (step_renE hP s)

/-- **MC-T2c (`reachable_ren`) on the L0E machine.** -/
theorem reachable_renE {π : Nat → Nat} (hP : PermFixGen π) {σ : St} (h : Quintessence.C412.E.Reachable σ) :
    Quintessence.C412.E.Reachable (State.ren π σ) := by
  have := steps_renE hP h
  rwa [Quintessence.C44.ThG.genesis_fix hP.2.2] at this

/-- **MC-T2b(a), meta half, `metaCommitRL L0E`**: equal results. -/
theorem mintRenamingRE (ζ : Nat → Nat) (hζ : PermFixGen ζ) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, ζ i = i) :
    Quintessence.C49.metaCommitRL L0E σ p ops (M.map ζ) =
      MRes.ren5 ζ (Quintessence.C49.metaCommitRL L0E σ p ops M) := by
  rw [mcE]; exact Quintessence.C412.mintRenamingRC ζ hζ σ p ops M hfix

/-- **MC-T2b(a), invocations, `invoke L0E`**: equal results. -/
theorem mintRenamingE (ζ : Nat → Nat) (hP : PermFixGen ζ) (σ : StL) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) (hzf : ∀ e, zf' e = ζ (zf e)) :
    invoke L0E σ p o args w zf' = Res.ren ζ (invoke L0E σ p o args w zf) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ code, findOp σ.F o = some code →
      ∀ e ∈ Tof code p args w σ.F, zf' (Tg ζ e) = ζ (zf e) := by
    intro code hc e he
    rw [Quintessence.C412.mint_requests_fixedC hP hL hai hc e he, hzf]
  have h := invoke_renE hP.1 hP.2.2 σ p o args w zf zf' hz
  rw [state_fix hA, ho, args_fix hai, wren_fix hai] at h
  exact h

/-- **MC-T2b(a), invocations, L0E, `ResEquiv` form.** -/
theorem mintRenamingE_equiv (ζ : Nat → Nat) (hP : PermFixGen ζ) (σ : StL) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) (hzf : ∀ e, zf' e = ζ (zf e)) :
    ResEquiv (invoke L0E σ p o args w zf') (Res.ren ζ (invoke L0E σ p o args w zf)) := by
  rw [mintRenamingE ζ hP σ p o args w zf zf' hfix hzf]; exact ResEquiv.refl _

namespace Cex

/-- **`reachable_ren` instance on L0E**: a reachable state moved by a non-trivial π. -/
theorem reachable_ren_instanceE :
    Quintessence.C412.E.Reachable (Quintessence.C44.Acc.σ0 7 8 9 10) ∧
    Quintessence.C412.E.Reachable (State.ren (swapF 7 5000) (Quintessence.C44.Acc.σ0 7 8 9 10)) ∧
    State.ren (swapF 7 5000) (Quintessence.C44.Acc.σ0 7 8 9 10) ≠ Quintessence.C44.Acc.σ0 7 8 9 10 := by
  have hR : Quintessence.C412.E.Reachable (Quintessence.C44.Acc.σ0 7 8 9 10) :=
    Quintessence.C412.E.Steps.single (.mc _ _ _ (by rw [mcE]; exact Quintessence.C412.Cex.kmap_stepC))
  exact ⟨hR, reachable_renE (swapF_perm (by decide) (by decide)) hR,
    (Quintessence.C412.Cex.reachable_ren_instanceC).2.2⟩

end Cex

end Quintessence.C413.EquivE
