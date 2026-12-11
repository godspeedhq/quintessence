import Quintessence.C413.PersistE
import Quintessence.C411.Targets
import Quintessence.C412.VecC

/-!
# F-026, part 5: MC-T8′(b), MC-T8′(g)(ii) on L0E (closes the rest of L-90) and the L-93 vectors on L0E

Status: **Machine-checked.**

* `L0E_local` — FS-4.4 locality of `L0E` (eval: `C411.L0C_local`; cost: the corrected E₀'s
  congruence `C412.costUC_congr`);
* **`foreign_verdict_dependenceE`** — MC-T8′(b) on L0E: verdict **and corrected E₀** (`L0E.cost =
  costC`) depend only on the grant scope;
* **`exposure_boundEG`, `exposure_boundE`** — MC-T8′(g)(ii) on L0E: the summed **corrected** E₀ of
  the triggered member guards is bounded by their fuel (C44 `exposure_boundG`'s proof over
  `StepG L0E`; `fuel_respected` holds for every logic);
* L-93 vectors as closed computations of `invoke L0E` / `metaCommitRL L0E`:
  `Cex.inv_state_attack_blocked_RE` (B-T5c), `Cex.σA_reachable_RE`, `Cex.σB_reachable_RE` (B-T6-chk),
  `Cex.q1_blocked_repairedE` (B-T8e), `Cex.exposure_every_invocation_false_RE` (B-T8g-neg),
  `Cex.fuel_exhaustion_instance_RE`, `Cex.choice_dependence_inadmissibleE` (C-0-ADM-INV),
  `Cex.mint_renaming_checkE`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C413

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C48
open Quintessence.C44 (StepG StepsG ReachG goodG_reachable)
open Quintessence.C412 (L0E costUC_congr)

/-- **FS-4.4 locality of `L0E`** (verdict and corrected E₀). -/
theorem L0E_local : Local L0E := by
  intro κ S S' P h
  refine ⟨(Quintessence.C411.L0C_local κ S S' P h).1, ?_⟩
  exact (costUC_congr (φ := κ) (S := S) (S' := S') (P := P) (P' := P)
    (fun r hr => (h r hr).symm) (PRel.refl P) 64).symm

/-- **MC-T8′(b) on the L0E machine**: two constraint structures agreeing on the grant scope give
the same verdict and the same **corrected** `E₀^{64}`. -/
theorem foreign_verdict_dependenceE {σ : St} (hr : Quintessence.C412.E.Reachable σ) {c q g : Nat}
    {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF) {e : GrantP}
    (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L0E.eval κ S P = L0E.eval κ S' P ∧ L0E.cost κ S P = L0E.cost κ S' P :=
  Quintessence.C44.foreign_verdict_dependenceG L0E_local (Quintessence.C412.E.reach_reachG hr) hm hg hgr P hag

/-- **MC-T8′(g)(ii) exposure bound, admitted invocations, `L0E`** (generic step relation). -/
theorem exposure_boundEG {σ σ' : StL} (hr : ReachG L0E σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0E σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0E.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) := by
  have hG := goodG_reachable hr
  have hsc : scope L0E = scope L0 := Quintessence.C412.WC.scope_L0E
  generalize hdm : σ.F.filter (fun f => decide (f ∉ σ'.F)) = dm
  generalize hdp : σ'.F.filter (fun f => decide (f ∉ σ.F)) = dp
  have memI : ∀ e ∈ memG σ.F dm dp (GK σ.F pK VK),
      (∃ q, Fact.guard e.1 q e.2.1 e.2.2 ∈ σ.F ∧ touches (scope L0 e.2.2) (dm ++ dp) = true) ∧
      e.2.1 ∈ GK σ.F pK VK ∧ e.2.1 ≠ SELF := by
    intro e he
    unfold memG at he
    rw [mem_dedup, List.mem_filter, decide_eq_true_eq] at he
    refine ⟨mem_trig.1 he.1, he.2, fun hs => ?_⟩
    obtain ⟨b, H, k, b0, b1, rev, hf, _⟩ := mem_GK.1 he.2
    have := (hG.subjA _ hf e.2.1 rfl).2
    rw [hs] at this; exact this (by simp [genesisIds, SELF])
  have step1 : ∀ e ∈ memG σ.F dm dp (GK σ.F pK VK),
      L0E.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o) ≤ fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1) := by
    intro e he
    obtain ⟨⟨q, hm, ht⟩, _, hs⟩ := memI e he
    have hfr := (fuel_respected h hm (by rw [hdm, hdp, hsc]; exact ht)).1 hs
    rw [hdm, hdp, hsc] at hfr
    have hd : deltaG σ.F dm dp e.2.1 = deltaC (scope L0 e.2.2) dm dp := by
      unfold deltaG
      cases hfd : (trig L0 σ.F dm dp).find? (fun x => decide (x.2.1 = e.2.1)) with
      | none =>
        exfalso
        exact List.find?_eq_none.1 hfd e (mem_trig.2 ⟨q, hm, ht⟩) (by simp)
      | some e' =>
        have h1 := List.find?_some hfd
        simp only [decide_eq_true_eq] at h1
        obtain ⟨q', hm', _⟩ := mem_trig.1 (List.mem_of_find?_eq_some hfd)
        rw [h1] at hm'
        have := (hG.gpg _ _ _ _ _ _ _ hm' hm hs).2.2
        simp only; rw [this]
    rw [hd]; exact hfr
  calc sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => L0E.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o))
      ≤ sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1)) := by
        exact sumL_mono step1
    _ = sumL ((memG σ.F dm dp (GK σ.F pK VK)).map (fun e => e.2.1)) (fun g => fuel σ.F g (deltaG σ.F dm dp g)) := by
        rw [sumL_map]; rfl
    _ ≤ _ := by
        apply sumL_le_of_subset
        · apply nodup_map_on _ (nodup_dedup _)
          intro x hx y hy hxy
          obtain ⟨⟨q1, hm1, _⟩, _, hs1⟩ := memI x hx
          obtain ⟨⟨q2, hm2, _⟩, _, _⟩ := memI y hy
          rw [hxy] at hm1 hs1
          obtain ⟨e1, _, e3⟩ := hG.gpg _ _ _ _ _ _ _ hm1 hm2 hs1
          obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
          simp only at e1 e3 hxy; subst e1 e3 hxy; rfl
        · exact nodup_dedup _
        · intro g hg
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
          exact (memI e he).2.1

/-- **MC-T8′(g)(ii) on the L0E machine.** -/
theorem exposure_boundE {σ σ' : St} (hr : Quintessence.C412.E.Reachable σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0E σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0E.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) :=
  exposure_boundEG (Quintessence.C412.E.reach_reachG hr) h pK VK

namespace Cex

open Quintessence.C43.P2
open Quintessence.C43.Cex
open Quintessence.C412.Cex (ρ1_stepC e_step0C e_step1C e_step2C s1_stepC)
open Quintessence.C44.Cex (q1SetupR)
open Quintessence.C412.E (Reachable Steps Step)

theorem mcE : Quintessence.C49.metaCommitRL L0E = Quintessence.C49.metaCommitRL L0C :=
  Quintessence.C412.WC.metaCommitRL_L0E

/-- **B-T5c on L0E**: the Inv-STATE attack is vetoed by `invoke L0E`. -/
theorem inv_state_attack_blocked_RE :
    Quintessence.C49.metaCommitRL L0E genesis 1 Quintessence.C44.Cex.setupSR [7, 8, 9] = .ok s1 [7, 8, 9] ∧
    Reachable s1 ∧ invoke L0E s1 2 8 [] [] z10 = .veto [] [9] :=
  ⟨by rw [mcE]; exact s1_stepC, Quintessence.C412.E.Steps.single (.mc 1 _ _ (by rw [mcE]; exact s1_stepC)), rfl⟩

theorem dep_step2E : invoke L0E ρ1 2 10 [] [] z12 = .ok σA [(0, [], 12)] [] := rfl
theorem dep_step3E : invoke L0E σA 3 11 [] [] z12 = .ok σB [] [] := rfl

theorem ρ1_reachable_RE : Reachable ρ1 := Quintessence.C412.E.Steps.single (.mc 1 _ _ (by rw [mcE]; exact ρ1_stepC))
/-- **B-T6-chk on L0E**: `σA`, `σB` are reached by `invoke L0E`. -/
theorem σA_reachable_RE : Reachable σA := Quintessence.C412.E.Reachable.step ρ1_reachable_RE (.inv 2 10 [] [] _ _ _ dep_step2E)
theorem σB_reachable_RE : Reachable σB := Quintessence.C412.E.Reachable.step σA_reachable_RE (.inv 3 11 [] [] _ _ _ dep_step3E)

theorem q1_setup_stepE : Quintessence.C49.metaCommitRL L0E genesis 1 q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] := by
  rw [mcE]; exact Quintessence.C411.Cex.q1_setup_stepC
theorem q1_grant_stepE :
    Quintessence.C49.metaCommitRL L0E Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] := by
  rw [mcE]; exact Quintessence.C411.Cex.q1_grant_stepC
theorem Q1_reachableE : Reachable Q1 :=
  Quintessence.C412.E.Reachable.step (Quintessence.C412.E.Steps.single (.mc 1 _ _ q1_setup_stepE)) (.mc 1 _ _ q1_grant_stepE)

/-- **B-T8e on L0E** (every step by `metaCommitRL L0E` / `invoke L0E`). -/
theorem q1_blocked_repairedE :
    Quintessence.C49.metaCommitRL L0E genesis 1 q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] ∧
    Reachable Q0 ∧ Fact.rel 7 1 .frozen [.int] ∈ Q0.F ∧ Fact.seal 7 9 ∈ Q0.F ∧
    Quintessence.C49.metaCommitRL L0E Q0 1 [.base (.grant 2 [] .transition 100 0 true)] [10] = .unauthorized 0 ∧
    Quintessence.C49.metaCommitRL L0E Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] ∧
    Reachable Q1 ∧
    Quintessence.C49.metaCommitRL L0E Q1 2 [.base (.installGuard noIns (.lit 10))] [11] = .unauthorized 0 ∧
    invoke L0E Q1 3 9 [.int 5] [] z0 = .ok ⟨Q1.F ++ [.user 7 [.int 5]], Q1.alloc⟩ [] [] := by
  obtain ⟨a1, -, a3, a4, a5, -, -, a8, -⟩ := Quintessence.C411.Cex.q1_blocked_repairedC
  exact ⟨q1_setup_stepE, Quintessence.C412.E.Steps.single (.mc 1 _ _ q1_setup_stepE), a3, a4, by rw [mcE]; exact a5,
    q1_grant_stepE, Q1_reachableE, by rw [mcE]; exact a8, rfl⟩

theorem ρE2_reachableE : Reachable ρE2 :=
  Quintessence.C412.E.Reachable.step (Quintessence.C412.E.Reachable.step
    (Quintessence.C412.E.Steps.single (.mc 1 _ _ (by rw [mcE]; exact e_step0C))) (.mc 1 _ _ (by rw [mcE]; exact e_step1C)))
    (.mc 2 _ _ (by rw [mcE]; exact e_step2C))

theorem e_vetoE : invoke L0E ρE2 3 8 [] [] z11 = .veto [10] [] := rfl

/-- **B-T8g-neg on L0E**: an invocation vetoed by a fuel-0 grant's budget (corrected cost). -/
theorem exposure_every_invocation_false_RE :
    Reachable ρE2 ∧ invoke L0E ρE2 3 8 [] [] z11 = .veto [10] [] ∧ GK ρE2.F 1 [7] = [9] :=
  ⟨ρE2_reachableE, e_vetoE, rfl⟩

/-- **B-T14c instance on L0E.** -/
theorem fuel_exhaustion_instance_RE :
    Reachable ρE2 ∧ ∃ B V, invoke L0E ρE2 3 8 [] [] z11 = .veto B V ∧ 10 ∈ B :=
  ⟨ρE2_reachableE, [10], [], e_vetoE, by decide⟩

/-- **C-0-ADM-INV vector on L0E**: choice `12` inadmissible, `13` admitted. -/
theorem choice_dependence_inadmissibleE :
    invoke L0E σC 2 10 [] [] z12 = .inadmissible ∧
    invoke L0E σC 2 10 [] [] z13 = .ok ⟨σC.F ++ [.user 8 [.id 13]], σC.alloc ++ [13]⟩ [(0, [], 13)] [] :=
  ⟨rfl, rfl⟩

/-- **MC-T2b(a) invocation check on L0E.** -/
theorem mint_renaming_checkE :
    State.ren swap1314 σC = σC ∧
    invoke L0E σC 2 10 [] [] (fun _ => 14) = Res.ren swap1314 (invoke L0E σC 2 10 [] [] z13) := ⟨rfl, rfl⟩

end Cex

end Quintessence.C413
