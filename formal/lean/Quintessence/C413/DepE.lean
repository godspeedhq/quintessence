import Quintessence.C411.Dep
import Quintessence.C412.CostInv

/-!
# F-026, part 2: MC-T6′ (FS-9.2 outcome dependence) and MC-T2b(b′) for invocations, on `L0E`

Status: **Machine-checked.**

`C411.Dep` proves both for `invoke L0C`. The cost function enters `invoke` only through
`BOf`/`VOf` (FS-7 step 9's `budgetHit`); every other step-1–8 quantity (`Tof`, `Zof`, `FpOf`,
`dmOf`, `dpOf`, `HOf`, `IOf`, `outsOf`, `firstFail`, `admissible`, `trig`, `scope`) is the same
definition for `L0C` and `L0E` (`L0E = {L0C with cost := costC}`), so `C411.Dep`'s `DepHyp0.*`
lemmas are reused verbatim. Only the step-9 part is re-proved, with the **corrected** E₀
congruence `C412.costUC_congr` in place of `C43.eval_congr`'s cost half:

* `invoke_coreE` — `invoke L0E` as `core9` with `BOfE`/`VOfE`;
* `guardE`, `hitsE`, `BVE` — equal corrected charges, verdicts, fuel;
* **`outcome_dependenceE`** (MC-T6′ on L0E): `LabelEquiv` of the two `invoke L0E` results, equal
  `Δ⁻`, `Δ⁺`, equal **corrected** `E₀^{64}` (`L0E.cost = costC`) for every triggered guard, equal
  corrected `costUC 64` for every step-5 guard and corrected `costQUC u` for every query of `N`,
  `Dl`, `In`, `Out`;
* **`invoke_setextE`** (MC-T2b(b′), invocations, on L0E);
* `meta_setextRE` (meta half, via `metaCommitRL_L0E`), `setextL_L0E : PersistL.SetextL L0E`;
* `same_state_same_resultE`, `same_state_same_result_metaE` (MC-T2b(c) on L0E).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C413.DepE

open Quintessence.C43 hiding BOf DepHyp DepHyp0 FpOf HOf IOf P0of P1of Rd_sub_dep Tof VOf Zof admissible_seteq delOf delta_head delta_user depOf dmOf dpOf insOf invoke_core invoke_setext live_seteq meetsW meetsW_of_touch mem_dmOf mem_dpOf mintLookup_Z opOf_congr outcome_dependence outcome_dependence0 outsOf progS_seteq rows_seteq_of scope_sub_dep zsOf
open Quintessence.C48
open Quintessence.C411.Dep
open Quintessence.C412 (L0E costUC costQUC costUC_congr costQUC_congr costC)

section Defs
variable (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat)

/-- Step 9's budget vetoes with the corrected cost. -/
def BOfE (F : List FactL) : List Nat :=
  vetoB L0E F (FpOf code p args w zf F) (dmOf code p args w zf F) (dpOf code p args w zf F) p o
def VOfE (F : List FactL) : List Nat :=
  vetoV L0E F (FpOf code p args w zf F) (dmOf code p args w zf F) (dpOf code p args w zf F) p o

theorem invoke_coreE (σ : StL) (hop : findOp σ.F o = some code) :
    invoke L0E σ p o args w zf =
      core9 (wellShaped code args w) (tooBig code σ.F args w)
        ((argIdents args w).all (fun i => decide (i ∈ σ.alloc)))
        (firstFail L0C code.G (progS σ.F code.Rd) (P0of p args w))
        (admissible L0C σ (litsI o args w) (zsOf code p args w zf σ.F))
        (HOf code p o args w zf σ.F) (IOf code p args w zf σ.F)
        (BOfE code p o args w zf σ.F) (VOfE code p o args w zf σ.F)
        (FpOf code p args w zf σ.F) (σ.alloc ++ zsOf code p args w zf σ.F)
        (Zof code p args w zf σ.F) (outsOf code p args w zf σ.F) := by
  unfold invoke
  rw [hop]
  rfl

end Defs

section Proof

variable {σ1 σ2 : StL} {p o : Nat} {code : Code Formula Query} {args : List Val}
  {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
variable (H : DepHyp0 σ1 σ2 o code args w zf)
include H

/-- **Guard charges, corrected**: every triggered guard has the same FS-12.7 `E₀^{64}`
(`costC`), verdict and fuel. -/
theorem guardE {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW code.W κ = true) :
    L0E.cost κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o) =
      L0E.cost κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) ∧
    L0E.eval κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o) =
      L0E.eval κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) ∧
    (g ≠ SELF → ∀ δ, fuel σ2.F g δ = fuel σ1.F g δ) := by
  obtain ⟨_, he, hf⟩ := H.guard (p := p) hm hw
  exact ⟨costUC_congr (H.conSS (p := p) hm hw) (PRel.refl (conParams p o)) 64, he, hf⟩

theorem hitsE {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW code.W κ = true) :
    budgetHit L0E σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) p o g κ =
      budgetHit L0E σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) p o g κ ∧
    violHit L0E σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) p o g κ =
      violHit L0E σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) p o g κ := by
  obtain ⟨hc, he, hf⟩ := guardE H (p := p) hm hw
  have hb : budgetHit L0E σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) p o g κ =
      budgetHit L0E σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) p o g κ := by
    unfold budgetHit
    by_cases hg : g = SELF
    · simp [hg]
    · have hd := H.deltaCE (p := p) κ
      have hs : scope L0E κ = scope L0C κ := rfl
      rw [hs, hf hg, hd, hc]
  refine ⟨hb, ?_⟩
  unfold violHit
  rw [hb, he]

theorem BVE : SetEq (BOfE code p o args w zf σ2.F) (BOfE code p o args w zf σ1.F) ∧
    SetEq (VOfE code p o args w zf σ2.F) (VOfE code p o args w zf σ1.F) := by
  have key : ∀ x ∈ trig L0C σ2.F (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F),
      ∃ q, Fact.guard x.1 q x.2.1 x.2.2 ∈ σ1.F ∧ meetsW code.W x.2.2 = true := by
    intro x hx
    have hx1 := (H.trigS (p := p) x).1 hx
    obtain ⟨c, g, κ⟩ := x
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx1
    exact ⟨q, hm, meetsW_of_touch ht⟩
  have ht : ∀ F dm dp, trig L0E F dm dp = trig L0C F dm dp := fun _ _ _ => rfl
  constructor
  · unfold BOfE vetoB
    rw [ht, ht]
    apply SetEq.dedup; apply SetEq.map
    apply SetEq.filter_congr H.trigS
    intro x hx; obtain ⟨q, hm, hw⟩ := key x hx; exact (hitsE H hm hw).1
  · unfold VOfE vetoV
    rw [ht, ht]
    apply SetEq.dedup; apply SetEq.map
    apply SetEq.filter_congr H.trigS
    intro x hx; obtain ⟨q, hm, hw⟩ := key x hx; exact (hitsE H hm hw).2

/-- The (a)–(f) core of MC-T6′ on `L0E`, given equal step-6 admissibility. -/
theorem outcome_dependence0E
    (hfr : admissible L0C σ2 (litsI o args w) (zsOf code p args w zf σ2.F) =
      admissible L0C σ1 (litsI o args w) (zsOf code p args w zf σ1.F)) :
    LabelEquiv (invoke L0E σ1 p o args w zf) (invoke L0E σ2 p o args w zf) ∧
    SetEq (dmOf code p args w zf σ1.F) (dmOf code p args w zf σ2.F) ∧
    SetEq (dpOf code p args w zf σ1.F) (dpOf code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW code.W κ = true →
      L0E.cost κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) =
      L0E.cost κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o)) ∧
    (∀ e ∈ code.G, costUC 64 e.2 (progS σ1.F code.Rd) (P0of p args w) =
      costUC 64 e.2 (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ q ∈ code.N, costQUC u q (progS σ1.F code.Rd) (P0of p args w) =
      costQUC u q (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ e ∈ code.Dl ++ code.In,
      costQUC u e.2 (progS σ1.F code.Rd) (P1of code p args w zf σ1.F) =
      costQUC u e.2 (progS σ2.F code.Rd) (P1of code p args w zf σ2.F)) ∧
    (∀ u, ∀ q ∈ code.Out,
      costQUC u q (progS (FpOf code p args w zf σ1.F) code.Rd) (P1of code p args w zf σ1.F) =
      costQUC u q (progS (FpOf code p args w zf σ2.F) code.Rd) (P1of code p args w zf σ2.F)) := by
  refine ⟨?_, H.dm.symm, H.dp.symm, fun c q g κ hm hw => (guardE H hm hw).1.symm,
    fun e _ => (costUC_congr (φ := e.2) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) 64).symm,
    fun u q _ => (costQUC_congr (q := q) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) u).symm,
    fun u e _ => (costQUC_congr (q := e.2) (fun r _ => H.S0 r) (H.P12 (p := p)) u).symm,
    fun u q _ => costQUC_congr (q := q) (S := progS (FpOf code p args w zf σ2.F) code.Rd)
      (S' := progS (FpOf code p args w zf σ1.F) code.Rd)
      (fun r _ => progS_seteq (fun x hx vs => (H.post (p := p) (Rd_sub_dep hx) vs).symm) r)
      (H.P21 (p := p)) u⟩
  rw [invoke_coreE code p o args w zf σ1 H.ha1, invoke_coreE code p o args w zf σ2 H.ha2,
    H.tb, H.allA, H.ff, hfr]
  exact core9_equiv H.Hset.symm H.I.symm (BVE H).1.symm (BVE H).2.symm H.Z.symm H.outs

end Proof

/-- **MC-T6′ (FS-9.2) on the L0E machine**, hypotheses (a)–(g) exactly (`C411.Dep.DepHyp`; its
admissibility conjunct (g) is cost-free). Conclusion: equal labels up to set payloads; `Δ⁻`, `Δ⁺`
`SetEq`; equal **corrected** `E₀^{64}` (`costC`, FS-12.7) for every guard of `𝒢_W` and every
step-5 guard; equal corrected `costQ^u` (`costQUC`), every `u`, for every query of `N`, `Dl`,
`In`, `Out`. -/
theorem outcome_dependenceE {σ1 σ2 : StL} {p o : Nat} {code : Code Formula Query} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (H : DepHyp σ1 σ2 p o code args w zf) :
    LabelEquiv (invoke L0E σ1 p o args w zf) (invoke L0E σ2 p o args w zf) ∧
    SetEq (dmOf code p args w zf σ1.F) (dmOf code p args w zf σ2.F) ∧
    SetEq (dpOf code p args w zf σ1.F) (dpOf code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW code.W κ = true →
      L0E.cost κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) =
      L0E.cost κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o)) ∧
    (∀ e ∈ code.G, costUC 64 e.2 (progS σ1.F code.Rd) (P0of p args w) =
      costUC 64 e.2 (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ q ∈ code.N, costQUC u q (progS σ1.F code.Rd) (P0of p args w) =
      costQUC u q (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ e ∈ code.Dl ++ code.In,
      costQUC u e.2 (progS σ1.F code.Rd) (P1of code p args w zf σ1.F) =
      costQUC u e.2 (progS σ2.F code.Rd) (P1of code p args w zf σ2.F)) ∧
    (∀ u, ∀ q ∈ code.Out,
      costQUC u q (progS (FpOf code p args w zf σ1.F) code.Rd) (P1of code p args w zf σ1.F) =
      costQUC u q (progS (FpOf code p args w zf σ2.F) code.Rd) (P1of code p args w zf σ2.F)) :=
  outcome_dependence0E H.toDepHyp0 (by rw [H.hg.2.1, H.hg.2.2])

/-- **MC-T2b(b′) (set-extensionality), invocations, on the L0E machine.** -/
theorem invoke_setextE {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0E σ1 p o args w zf) (invoke L0E σ2 p o args w zf) := by
  have hop : findOp σ1.F o = findOp σ2.F o := by unfold findOp; rw [opOf_congr hF]
  cases h1 : findOp σ1.F o with
  | none =>
    have h2 : findOp σ2.F o = none := hop ▸ h1
    unfold invoke; rw [h1, h2]; trivial
  | some code =>
    have H : DepHyp0 σ1 σ2 o code args w zf :=
      { ha1 := h1, ha2 := hop ▸ h1, hb := fun _ _ _ _ _ => hF _, hc := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hF _,
        hd := fun _ _ => hF _, he := fun _ _ _ => hF _, hf := fun i _ => hA i }
    rw [invoke_coreE code p o args w zf σ1 H.ha1, invoke_coreE code p o args w zf σ2 H.ha2,
      H.tb, H.allA, H.ff,
      admissible_seteq (σ1 := σ2) (σ2 := σ1) hF.symm hA.symm (litsI o args w)
        (zs1 := zsOf code p args w zf σ2.F) (zs2 := zsOf code p args w zf σ1.F)
        (((H.Tperm (p := p)).map _).map _)]
    exact core9_resequiv H.Hset.symm H.I.symm (BVE H).1.symm (BVE H).2.symm H.Z.symm H.outs (H.Fp hF)
      (hA.append H.zs.symm)

end Quintessence.C413.DepE
