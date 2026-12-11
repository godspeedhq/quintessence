import Quintessence.C411.Setext
import Quintessence.C44.Checks

/-!
# F-024, part 6: the remaining core rows on the corrected machine

Status: **Machine-checked.**

* `foreign_verdict_dependenceC` — **MC-T8′(b)** for `L0C` (C44 `foreign_verdict_dependence_L0`), via
  C44's logic-generic `foreign_verdict_dependenceG` and `L0C_local` (`EvalC.lean`).
* `exposure_boundCG`, `exposure_boundC` — **MC-T8′(g)(ii)** for `L0C`: C44's `exposure_boundG` re-run
  over `StepG L0C` (its proof reads only logic-generic lemmas).
* `atom_illsorted_false_reachableC` (and the `evalDC` form `atom_illsorted_false_reachableDC`) —
  **MC-T25(b)** on a corrected-machine-reachable state.
* `Cex.q1_blocked_repairedC` — **MC-T8′(e)** (R4 Q1) on the corrected machine, every step by
  `metaCommitRL L0C` / `invoke L0C`.
* `Cex.z4_blockedC` — **MC-T21(b)** (R3 Z4) on the corrected machine.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C411

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C48
open Quintessence.C44 (StepG StepsG ReachG goodG_reachable)

/-- **MC-T8′(b) on the corrected machine.** -/
theorem foreign_verdict_dependenceC {σ : St} (hr : Quintessence.C410.Reachable σ) {c q g : Nat}
    {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF) {e : GrantP}
    (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L0C.eval κ S P = L0C.eval κ S' P ∧ L0C.cost κ S P = L0C.cost κ S' P :=
  Quintessence.C44.foreign_verdict_dependenceG L0C_local (Quintessence.C410.reach_reachG hr) hm hg hgr P hag

/-- **MC-T8′(g)(ii) exposure bound, admitted invocations, `L0C`** (generic step relation). -/
theorem exposure_boundCG {σ σ' : StL} (hr : ReachG L0C σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0C σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0C.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) := by
  have hG := goodG_reachable hr
  have hsc : scope L0C = scope L0 := Quintessence.C410.scope_L0C
  have htr : trig L0C = trig L0 := Quintessence.C410.trig_shape Quintessence.C410.sameShape_L0C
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
      L0C.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o) ≤ fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1) := by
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
  calc sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => L0C.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o))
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

/-- **MC-T8′(g)(ii) on the corrected machine** (C410's `Reachable`). -/
theorem exposure_boundC {σ σ' : St} (hr : Quintessence.C410.Reachable σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0C σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0C.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) :=
  exposure_boundCG (Quintessence.C410.reach_reachG hr) h pK VK

/-- **MC-T25(b)** on a corrected-machine-reachable state (`evalD`, as stated in C43/C44). -/
theorem atom_illsorted_false_reachableC {σ : St} (hr : Quintessence.C410.Reachable σ) {D : List Val}
    {N : Nat} {P : Params} {r : Ref} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)}
    {q : Nat} {m : Mode} {ss : List Srt} (hrel : relOf σ.F r.head = some (q, m, ss))
    (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalD D N (stS σ.F) P (.rel r ts) env ρ = false := by
  apply atom_illsorted_false (ss := ss) _ hbad
  intro t ht
  have ht' : Fact.user r.head t ∈ σ.F := mem_rows.1 ht
  obtain ⟨q', m', s', hr', hs'⟩ := Quintessence.C410.inv_type' hr _ _ ht'
  rw [hrel] at hr'; cases hr'; exact hs'

/-- **MC-T25(b)**, the corrected evaluator's atom clause (identical to `evalD`'s). -/
theorem atom_illsorted_false_reachableDC {σ : St} (hr : Quintessence.C410.Reachable σ) {D : List Val}
    {N : Nat} {P : Params} {r : Ref} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)}
    {q : Nat} {m : Mode} {ss : List Srt} (hrel : relOf σ.F r.head = some (q, m, ss))
    (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalDC D N (stS σ.F) P (.rel r ts) env ρ = false :=
  atom_illsorted_false_reachableC (D := D) (N := N) (ρ := ρ) hr hrel hbad

namespace Cex

open Quintessence.C44.Cex (q1SetupR codePutS)
open Quintessence.C43.Cex (Q0 Q1 noIns z0 codePut z4c)

abbrev mcC : St → Nat → List MetaOpR → List Nat → MRes Formula Query := Quintessence.C49.metaCommitRL L0C

theorem q1_setup_stepC : mcC genesis 1 q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] := rfl
theorem q1_grant_stepC : mcC Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] := rfl

theorem Q0_reachableC : Quintessence.C410.Reachable Q0 :=
  Quintessence.C410.Steps.single (.mc 1 _ _ q1_setup_stepC)
theorem Q1_reachableC : Quintessence.C410.Reachable Q1 :=
  Quintessence.C410.Reachable.step Q0_reachableC (.mc 1 _ _ q1_grant_stepC)

/-- **MC-T8′(e) on the corrected machine** (C44's `q1_blocked_repaired` with `metaCommitRL L0C`,
`invoke L0C`). -/
theorem q1_blocked_repairedC :
    mcC genesis 1 q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] ∧
    Quintessence.C410.Reachable Q0 ∧ Fact.rel 7 1 .frozen [.int] ∈ Q0.F ∧ Fact.seal 7 9 ∈ Q0.F ∧
    mcC Q0 1 [.base (.grant 2 [] .transition 100 0 true)] [10] = .unauthorized 0 ∧
    mcC Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] ∧
    Quintessence.C410.Reachable Q1 ∧
    mcC Q1 2 [.base (.installGuard noIns (.lit 10))] [11] = .unauthorized 0 ∧
    invoke L0C Q1 3 9 [.int 5] [] z0 = .ok ⟨Q1.F ++ [.user 7 [.int 5]], Q1.alloc⟩ [] [] :=
  ⟨q1_setup_stepC, Q0_reachableC, by decide, by decide, rfl, q1_grant_stepC, Q1_reachableC, rfl, rfl⟩

/-- R3 Z4's state, reached on the corrected machine (register `V = 7`, then a `kind = state`
grant `8` from 1 to 2 over `{7}`). -/
def z4sC : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] .state 0 0 true], genesisIds ++ [7, 8]⟩

theorem z4_runC :
    mcC genesis 1 [.base (.register [[.ident]] .owner), .base (.grant 2 [.ph 0 0] .state 0 0 true)] [7, 8] =
      .ok z4sC [7, 8] := rfl

/-- **MC-T21(b) on the corrected machine.** `z4c` is not a state constraint, and the grantee's
`installGuard(z4c, 8)` under the `kind = state` grant fails MO5 (`unauthorized 0`). -/
theorem z4_blockedC :
    L0C.stateC z4c = false ∧ Quintessence.C410.Reachable z4sC ∧
    mcC z4sC 2 [.base (.installGuard z4c (.lit 8))] [9] = .unauthorized 0 :=
  ⟨rfl, Quintessence.C410.Steps.single (.mc 1 _ _ z4_runC), rfl⟩

end Cex

end Quintessence.C411
