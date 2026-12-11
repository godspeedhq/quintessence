import Quintessence.C411.EvalC
import Quintessence.C410.Core
import Quintessence.C44.Checks

/-!
# F-024, part 2: Inv-STATE (MC-T5(b), MC-T21(c)) on the corrected machine, read with `evalC`

Status: **Machine-checked.**

F-023 showed (`C410.Cex.inv_state_fails_C`) that Inv-STATE stated with `eval` is false on the
corrected machine, and left OPEN the form read with the machine's own evaluator `evalC` for
**every** guard. That form is proved here:

* `inv_stateCG` — for the logic-generic step relation `StepG L0C` (every admitted invocation and
  every admitted resolved meta-commit, by any principal);
* `inv_stateC`, `inv_state_holdsC` — for C410's `Reachable` (`StepL L0C`), the statements of C44/C45's
  `inv_state`, `inv_state_holds` with `L0C`/`evalC` in place of `L0`/`eval`;
* `holdsC`, `holds_idSC`, `inv_state_holdsC'` — the `holds` form (C44 `inv_state_holds'`);
* non-vacuity: `Cex.inv_stateC_nonvacuous` (F-023's state `sS`, where the `eval` form fails, has an
  installed state constraint and the `evalC` form holds there), `Cex.inv_state_forms_differ`.

The proof is C44's `inv_stateG` with `evalC_congr`/`evalC_params` (`EvalC.lean`) for
`eval_congr`/`eval_params`; `fuel_respected`, `meta_new_guards`, `meta_user`, `invoke_nonuser`
are logic-generic.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C411

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 (St)
open Quintessence.C48
open Quintessence.C44 (StepG StepsG ReachG)

/-- **Inv-STATE (FS-8, MC-T5(b)) for `L0C`, every guard, read with `evalC`.** -/
theorem inv_stateCG {σ : State Formula Query} (hr : ReachG L0C σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      evalC κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', StepsG L0C genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      κ.stateC = true → evalC κ (idS σ'.F) (metaParams q) = true from this σ hr
  intro σ' hs
  induction hs with
  | refl => intro c q g κ hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g κ hm hst
    have hst' := hst
    simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at hst'
    obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := hst'
    cases st with
    | mc p ops M h =>
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst]
        refine (evalC_congr (post_seteq hpost fun x => ?_) (PRel.refl _) 64).1
        exact rows_seteq fun vs => ((meta_user h _ rfl).symm)
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L0C κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev : evalC κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
            (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (conParams p o) = true :=
          (fuel_respected h hold ht).2
        have e1 : evalC κ (idS σ2.F) (metaParams q) =
            evalC κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
          (evalC_congr (S := conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (S' := idS σ2.F)
            (post_seteq hpost fun x => SetEq.refl (rows σ2.F x)) (PRel.refl _) 64).1
        rw [e1, ← evalC_params hprin hinvk _ (P := metaParams q) (P' := conParams p o) rfl rfl rfl]
        exact hev
      · rw [← ih c q g κ hold hst]
        refine (evalC_congr (fun r hr => ?_) (PRel.refl _) 64).1
        have hp := List.all_eq_true.1 hpost r hr
        cases r with
        | post x =>
          have hx : x ∈ scope L0C κ := List.mem_map.2 ⟨_, hr, rfl⟩
          refine rows_seteq fun vs => ⟨fun h1 => ?_, fun h1 => ?_⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

/-- **Inv-STATE (MC-T5(b)) on the corrected machine**, every guard, read with `evalC`. -/
theorem inv_stateC {σ : St} (hr : Quintessence.C410.Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true → evalC κ (idS σ.F) (metaParams q) = true :=
  inv_stateCG (Quintessence.C410.reach_reachG hr)

/-- **MC-T21(c) on the corrected machine**: C44/C45 `inv_state_holds` with `L0C` for `L0`. -/
theorem inv_state_holdsC {σ : St} (hr : Quintessence.C410.Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0C.stateC κ = true) :
    L0C.eval κ (idS σ.F) (metaParams q) = true :=
  inv_stateC hr c q g κ hm hst

/-- `holds` read with the corrected evaluator. -/
def holdsC (c : Formula) (F : List FactL) : Bool := evalC c (Quintessence.C43.P2.postS F) (metaParams 0)

theorem holds_idSC {c : Formula} {F : List FactL} {p : Nat} (h : c.stateC = true) :
    evalC c (idS F) (metaParams p) = holdsC c F := by
  simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := h
  rw [evalC_params hprin hinvk _ (P := metaParams 0) (P' := metaParams p) rfl rfl rfl]
  exact (evalC_congr (S := Quintessence.C43.P2.postS F) (S' := idS F)
    (post_seteq hpost fun x => SetEq.refl _) (PRel.refl _) 64).1

/-- **Inv-STATE, `holds` form (C44/C45 `inv_state_holds'`), on the corrected machine.** -/
theorem inv_state_holdsC' {σ : St} (hr : Quintessence.C410.Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : κ.stateC = true) : holdsC κ σ.F = true := by
  rw [← holds_idSC (p := q) hst]; exact inv_stateC hr c q g κ hm hst

/-- On TC-free formulas the two forms coincide, so the corrected form implies the stated one there. -/
theorem inv_state_tcFree {σ : St} (hr : Quintessence.C410.Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : κ.stateC = true) (htc : tcFree κ = true) :
    eval κ (idS σ.F) (metaParams q) = true := by
  rw [← evalC_eq_of_tcFree htc]; exact inv_stateC hr c q g κ hm hst

namespace Cex

open Quintessence.C410.Cex

/-- **Non-vacuity.** At F-023's state `sS` (corrected-machine reachable), a `self` state
constraint is installed; the `evalC` form holds of it and the `eval` form does not. -/
theorem inv_stateC_nonvacuous :
    Quintessence.C410.Reachable sS ∧ Fact.guard 8 1 SELF κs ∈ sS.F ∧ κs.stateC = true ∧
      evalC κs (idS sS.F) (metaParams 1) = true ∧ eval κs (idS sS.F) (metaParams 1) = false :=
  ⟨sS_reachableC, by simp [sS], κs_facts.1, inv_stateC sS_reachableC 8 1 SELF κs (by simp [sS]) κs_facts.1,
    κs_facts.2.1⟩

/-- The `eval` statement fails, the `evalC` statement holds (both over C410's `Reachable`). -/
theorem inv_state_forms_differ :
    (¬ ∀ σ : St, Quintessence.C410.Reachable σ → ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      eval κ (idS σ.F) (metaParams q) = true) ∧
    (∀ σ : St, Quintessence.C410.Reachable σ → ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      evalC κ (idS σ.F) (metaParams q) = true) :=
  ⟨inv_state_fails_C, fun _ hr => inv_stateC hr⟩

end Cex

end Quintessence.C411
