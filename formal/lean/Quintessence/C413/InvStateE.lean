import Quintessence.C413.PersistE
import Quintessence.C411.InvState

/-!
# F-026, part 6: general Inv-STATE (MC-T5(b), MC-T21(c)) on the L0E machine (closes L-88)

Status: **Machine-checked.** C411's `inv_stateCG` re-run over `StepG L0E`: the proof reads the
logic only through `fuel_respected` (every logic), `meta_new_guards`, `invoke_nonuser` (generic) and
`L.eval = evalC` (true of `L0E`, `C412.L0E_eval`). No cost is read.

* `inv_stateEG`, **`inv_stateE`**, **`inv_state_holdsE`**, `inv_state_holdsE'` (`C411.holdsC` form),
  for **every** state constraint (safe or not) at every L0E-reachable state;
* non-vacuity: `Cex.inv_stateE_nonvacuous` — at `sS` (L0E-reachable through the cow/FM-R run
  `PersistE.Cex.tsysE_run_sS`) a non-TC-free `self` state constraint is installed, the `evalC`
  form holds and the `eval` form fails.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C413

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 (St)
open Quintessence.C48
open Quintessence.C44 (StepG StepsG ReachG)
open Quintessence.C412 (L0E)
open Quintessence.C411 (evalC_congr evalC_params holdsC holds_idSC)

/-- **Inv-STATE (FS-8, MC-T5(b)) for `L0E`, every guard, read with `evalC`.** -/
theorem inv_stateEG {σ : State Formula Query} (hr : ReachG L0E σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      evalC κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', StepsG L0E genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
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
      by_cases ht : touches (scope L0E κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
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
          have hx : x ∈ scope L0E κ := List.mem_map.2 ⟨_, hr, rfl⟩
          refine rows_seteq fun vs => ⟨fun h1 => ?_, fun h1 => ?_⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

/-- **Inv-STATE (MC-T5(b)) on the L0E machine**, every state constraint, read with `evalC`. -/
theorem inv_stateE {σ : St} (hr : Quintessence.C412.E.Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true → evalC κ (idS σ.F) (metaParams q) = true :=
  inv_stateEG (Quintessence.C412.E.reach_reachG hr)

/-- **MC-T21(c) on the L0E machine.** -/
theorem inv_state_holdsE {σ : St} (hr : Quintessence.C412.E.Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0E.stateC κ = true) :
    L0E.eval κ (idS σ.F) (metaParams q) = true :=
  inv_stateE hr c q g κ hm hst

/-- **Inv-STATE, `holds` form, on the L0E machine.** -/
theorem inv_state_holdsE' {σ : St} (hr : Quintessence.C412.E.Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : κ.stateC = true) : holdsC κ σ.F = true := by
  rw [← holds_idSC (p := q) hst]; exact inv_stateE hr c q g κ hm hst

namespace Cex

open Quintessence.C410.Cex (sS κs κs_facts)

theorem sS_reachableE : Quintessence.C412.E.Reachable sS := by
  obtain ⟨d, h⟩ := PersistE.Cex.tsysE_run_sS
  exact (PersistE.persist_safeE Quintessence.C44.Persist.cowSt_correct Quintessence.C44.Persist.cowInit_clean
    Quintessence.C44.Persist.cowInit_recover h).1

/-- **Non-vacuity on L0E.** -/
theorem inv_stateE_nonvacuous :
    Quintessence.C412.E.Reachable sS ∧ Fact.guard 8 1 SELF κs ∈ sS.F ∧ κs.stateC = true ∧
      evalC κs (idS sS.F) (metaParams 1) = true ∧ eval κs (idS sS.F) (metaParams 1) = false :=
  ⟨sS_reachableE, by simp [sS], κs_facts.1, inv_stateE sS_reachableE 8 1 SELF κs (by simp [sS]) κs_facts.1,
    κs_facts.2.1⟩

end Cex

end Quintessence.C413
