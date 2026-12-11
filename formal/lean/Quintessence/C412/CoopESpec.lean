import Quintessence.C412.CoopE

/-!
# FS-12.6 host-charge lemmas for the corrected-charge cost model (rows C-12.6-EXEC, -WORK, -WBITS,
# -OBS; §4.3 item 31)

Status: **Machine-checked.** F-018's `C47.Faith` case lemmas, restated for `workHE`/`wbitsHE`/`obsHE`
(`CoopE.lean`): the guards are evaluated by `evalC` (`execSteps_specC`), each step's charge uses
FS-12.7's corrected `costUC`/`costQUC`, step 9's sets are `BOfL L0E`/`VOfL L0E`, and `wbits_H`
reads `invoke L0E`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C412.CostE

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C45Cost
open Quintessence.C411
open Quintessence.C412

/-- C-12.6-EXEC on the corrected machine: step 5 evaluates guards (by `evalC`) in order, up to and
including the first false one. -/
theorem execSteps_specC (S : Struct) (P : Params) : ∀ G : List (Str × Formula),
    Cost.guardsRunC G S P =
      (G.takeWhile (fun e => evalC e.2 S P)).map Prod.snd ++
        ((G.dropWhile (fun e => evalC e.2 S P)).head?.map Prod.snd).toList
  | [] => rfl
  | (l, g) :: G => by
    simp only [Cost.guardsRunC, List.takeWhile_cons, List.dropWhile_cons]
    by_cases h : evalC g S P = true
    · simp only [h, ite_true, List.map_cons, List.cons_append]
      rw [execSteps_specC S P G]
    · simp [h]

section Work
variable (u : Nat) (utv : Bool) (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat)

/-- C-12.6-WORK, step 1 fails (`unknown`): no step charge. -/
theorem workHE_s1 (h : findOp σ.F o = none) : workHE u utv σ p o args w zf = 0 := by
  unfold workHE; rw [h]

/-- C-12.6-WORK, a step among 2–4 fails: "steps 2–4: `‖args‖_{w_H} + ‖w‖_{w_H} + |Rd|`
… made in full whenever step 2 is executed, whichever of steps 2–4 fails". -/
theorem workHE_s24 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = true) :
    workHE u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length := by
  unfold workHE; rw [hc]; simp only []; rw [if_pos hf]

/-- C-12.6-WORK, step 5 fails: steps 2–4, plus "`E₀^{w_H}` of each guard evaluated". -/
theorem workHE_s5 {code : Code Formula Query} {l : Str} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0C code.G (progS σ.F code.Rd) (Dep.P0of p args w) = some l) :
    workHE u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((Cost.guardsRunC code.G (progS σ.F code.Rd) (Dep.P0of p args w)).map
        (fun g => costUC u g (progS σ.F code.Rd) (Dep.P0of p args w))).sum := by
  unfold workHE; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]

/-- C-12.6-WORK, the step-6 stopping point (an inadmissible choice, not a core
result): steps 2–5 plus "`costQ^{w_H}` of each invention query, plus `|Z|`". -/
theorem workHE_s6 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0C code.G (progS σ.F code.Rd) (Dep.P0of p args w) = none)
    (h6 : (!admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F)) = true) :
    workHE u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((Cost.guardsRunC code.G (progS σ.F code.Rd) (Dep.P0of p args w)).map
        (fun g => costUC u g (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
      ((code.N.map (fun q => costQUC u q (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
        (Dep.Zof code p args w zf σ.F).length) := by
  unfold workHE; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_pos h6]

/-- C-12.6-WORK, step 7 (`sealed`) or step 8 (`dead`) fails: steps 2–6 plus
"`costQ^{w_H}` of each delta query used, plus `Σ_{f ∈ Δ} cells_{w_H}(f)`". -/
theorem workHE_s7 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0C code.G (progS σ.F code.Rd) (Dep.P0of p args w) = none)
    (h6 : (!admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F)) = false)
    (h78 : Dep.HOf code p o args w zf σ.F ≠ [] ∨ Dep.IOf code p args w zf σ.F ≠ []) :
    workHE u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((Cost.guardsRunC code.G (progS σ.F code.Rd) (Dep.P0of p args w)).map
        (fun g => costUC u g (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
      ((code.N.map (fun q => costQUC u q (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
        (Dep.Zof code p args w zf σ.F).length) +
      (((usedE code code.Dl ++ usedE code code.In).map
          (fun e => costQUC u e.2 (progS σ.F code.Rd) (Dep.P1of code p args w zf σ.F))).sum +
        ((Cost.deltaOfC σ p args w zf code).map (cellsF u)).sum) := by
  unfold workHE; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_neg (by simp [h6])]
  rcases h78 with hH | hI
  · rw [if_pos hH]
  · by_cases hH : Dep.HOf code p o args w zf σ.F ≠ []
    · rw [if_pos hH]
    · rw [if_neg hH, if_pos hI]

/-- C-12.6-WORK, step 9 fails (`veto`): steps 2–7 plus "`E₀^{w_H}` of each member of
`𝒢`, except members under grants when `ν = up-to-veto`". -/
theorem workHE_s9 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0C code.G (progS σ.F code.Rd) (Dep.P0of p args w) = none)
    (h6 : (!admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F)) = false)
    (hH : Dep.HOf code p o args w zf σ.F = []) (hI : Dep.IOf code p args w zf σ.F = [])
    (h9 : BOfL L0E code p o args w zf σ.F ≠ [] ∨ VOfL L0E code p o args w zf σ.F ≠ []) :
    workHE u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((Cost.guardsRunC code.G (progS σ.F code.Rd) (Dep.P0of p args w)).map
        (fun g => costUC u g (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
      ((code.N.map (fun q => costQUC u q (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
        (Dep.Zof code p args w zf σ.F).length) +
      (((usedE code code.Dl ++ usedE code code.In).map
          (fun e => costQUC u e.2 (progS σ.F code.Rd) (Dep.P1of code p args w zf σ.F))).sum +
        ((Cost.deltaOfC σ p args w zf code).map (cellsF u)).sum) +
      (((trig L0C σ.F (Dep.dmOf code p args w zf σ.F) (Dep.dpOf code p args w zf σ.F)).filter
          (fun e => !utv || decide (e.2.1 = SELF))).map
        (fun e => costUC u e.2.2 (conS σ.F (Dep.FpOf code p args w zf σ.F) (Dep.dmOf code p args w zf σ.F)
          (Dep.dpOf code p args w zf σ.F)) (conParams p o))).sum := by
  unfold workHE; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_neg (by simp [h6]), if_neg (by simp [hH]), if_neg (by simp [hI]), if_pos h9]

/-- C-12.6-WORK, success: steps 2–9 plus, "on success only: `costQ^{w_H}` of each
output query, plus `Σ_{f ∈ Δ} 2^{arity(f)}`". -/
theorem workHE_s10 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0C code.G (progS σ.F code.Rd) (Dep.P0of p args w) = none)
    (h6 : (!admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F)) = false)
    (hH : Dep.HOf code p o args w zf σ.F = []) (hI : Dep.IOf code p args w zf σ.F = [])
    (hB : BOfL L0E code p o args w zf σ.F = []) (hV : VOfL L0E code p o args w zf σ.F = []) :
    workHE u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((Cost.guardsRunC code.G (progS σ.F code.Rd) (Dep.P0of p args w)).map
        (fun g => costUC u g (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
      ((code.N.map (fun q => costQUC u q (progS σ.F code.Rd) (Dep.P0of p args w))).sum +
        (Dep.Zof code p args w zf σ.F).length) +
      (((usedE code code.Dl ++ usedE code code.In).map
          (fun e => costQUC u e.2 (progS σ.F code.Rd) (Dep.P1of code p args w zf σ.F))).sum +
        ((Cost.deltaOfC σ p args w zf code).map (cellsF u)).sum) +
      (((trig L0C σ.F (Dep.dmOf code p args w zf σ.F) (Dep.dpOf code p args w zf σ.F)).filter
          (fun e => !utv || decide (e.2.1 = SELF))).map
        (fun e => costUC u e.2.2 (conS σ.F (Dep.FpOf code p args w zf σ.F) (Dep.dmOf code p args w zf σ.F)
          (Dep.dpOf code p args w zf σ.F)) (conParams p o))).sum +
      ((code.Out.map (fun q => costQUC u q (progS (Dep.FpOf code p args w zf σ.F) code.Rd)
          (Dep.P1of code p args w zf σ.F))).sum +
        ((Cost.deltaOfC σ p args w zf code).map (fun f => 2 ^ arityF f)).sum) := by
  unfold workHE; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_neg (by simp [h6]), if_neg (by simp [hH]), if_neg (by simp [hI]),
    if_neg (by simp [hB, hV])]

/-- C-12.6-WBITS: "`wbits_H(t) := Σ_{f ∈ Δ⁺} cells_{w_H}(f) + Σ_{f ∈ Δ} 2^{arity(f)} + |Z|`
on success, and `0` on failure" (`Δ⁺`, `Δ` as sets). -/
theorem wbitsHE_spec :
    (∀ code σ' Z outs, findOp σ.F o = some code → invoke L0E σ p o args w zf = .ok σ' Z outs →
      wbitsHE u σ p o args w zf =
        ((dedup (Dep.dpOf code p args w zf σ.F)).map (cellsF u)).sum +
          ((Cost.deltaOfC σ p args w zf code).map (fun f => 2 ^ arityF f)).sum + Z.length) ∧
    ((∀ σ' Z outs, invoke L0E σ p o args w zf ≠ .ok σ' Z outs) → wbitsHE u σ p o args w zf = 0) := by
  refine ⟨fun code σ' Z outs hc hok => ?_, fun hfail => ?_⟩
  · unfold wbitsHE; rw [hc]; simp only []; rw [hok]
  · unfold wbitsHE
    split
    · rfl
    · split
      · rename_i hr; exact absurd hr (hfail _ _ _)
      · rfl


end Work

/-- C-12.6-OBS on the corrected machine (`costQUC`, `evalQC`). -/
theorem obsHE_spec (u : Nat) (q : Query) (d : Dec) (S : Struct) (P : Params) :
    obsHE u q d S P = costQUC u q S P + d.charge u (.rel (evalQC q S P)) := rfl

end Quintessence.C412.CostE
