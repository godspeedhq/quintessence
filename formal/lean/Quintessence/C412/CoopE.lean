import Quintessence.C412.Swap
import Quintessence.C411.CostKMap
import Quintessence.C49.GradeObs

/-!
# M10-1 / M8-4 / M8-3 on the cost model: the coop host run with FS-12.7's corrected charges

Status: **Machine-checked.**

C411's `coopStepC`/`gradeCoopC` run on `invoke L0C` but charge with `C43.costU`/`costQU` (E10-1).
Here every charge is the corrected one and the host run is the corrected-cost machine:
`workHE` (`costUC`, `costQUC`; step-9 sets `BOfL L0E`, `VOfL L0E`), `wbitsHE` (`invoke L0E`),
`obsHE` (`costQUC`), `coopStepE` (`invoke L0E`), `coopStatesE`, `inducedE`, `evChargesE`,
`coopRecordsE`, `gradeCoopE`, and M8-4's observer `space_H` check on this run: `obsSpaceRecsE`,
`gradeObsSpaceE`, **`gradeCoopSE := gradeCoopE && gradeObsSpaceE`** (`gradeCoopSE_sound`).

* `KTC K F0`: every formula and query the run can charge (τ(o)'s codes, the installed guards, the
  observers) is TC-free. Under `KAgree` and `KTC`, `gradeCoopE = C411.gradeCoopC = C45 gradeCoop`
  and `gradeObsSpaceE = C49.gradeObsSpace` for **every S-run** (`gradeCoopE_eq`, `gradeCoopSE_eq`).
* **`kmap_grade_coop_allE`**: MC-T22(a-coop) **over the corrected-machine class `C411.AdmAllocC`**
  (= `AdmAllocE`, `admAllocE_iff`), instantiated on the corrected machine, checked by `gradeCoopSE`
  (corrected charges, observer `space_H`), `c = 32`; non-vacuity `kmapTA_other_nonvacuousE`.
* **`slowfail_grade_falseE`**, `slowfail_work_violationE`, `slowfail_large_NE`,
  `slowfail_instanceE`: MC-T22(c) on the corrected charges.
* **M8-3 (`CoopT.WK`)**: `CoopTV` (WK on the fact set only), `CoopTV.toCoopT`, `WKBlind`;
  `kmapTA_WKBlind`: `K_map`'s `WK` reads no state (it is empty), so it is a `CoopTV`
  (`kmapTA_eq_view`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C412.CostE

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C45Cost
open Quintessence.C411
open Quintessence.C412

section Charges
variable (u : Nat) (utv : Bool) (σ : St) (p o : Nat) (args : List Val)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

/-- `work_H` over `L0C`. -/
def workHE : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  let s24 := cellsT u args + wCellsU u w + (dedup code.Rd).length
  if !wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then s24 else
  let S := progS σ.F code.Rd
  let P0 := Dep.P0of p args w
  let s5 := ((Cost.guardsRunC code.G S P0).map (fun g => costUC u g S P0)).sum
  match firstFail L0C code.G S P0 with
  | some _ => s24 + s5
  | none =>
  let s6 := (code.N.map (fun q => costQUC u q S P0)).sum + (Dep.Zof code p args w zf σ.F).length
  if !admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F) then s24 + s5 + s6 else
  let P1 := Dep.P1of code p args w zf σ.F
  let Δ := Cost.deltaOfC σ p args w zf code
  let s7 := ((usedE code code.Dl ++ usedE code code.In).map (fun e => costQUC u e.2 S P1)).sum +
    (Δ.map (cellsF u)).sum
  if Dep.HOf code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  if Dep.IOf code p args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  let F' := Dep.FpOf code p args w zf σ.F
  let dm := Dep.dmOf code p args w zf σ.F
  let dp := Dep.dpOf code p args w zf σ.F
  let s9 := (((trig L0C σ.F dm dp).filter (fun e => !utv || decide (e.2.1 = SELF))).map
    (fun e => costUC u e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum
  if BOfL L0E code p o args w zf σ.F ≠ [] ∨ VOfL L0E code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 + s9 else
  let s10 := (code.Out.map (fun q => costQUC u q (progS F' code.Rd) P1)).sum +
    (Δ.map (fun f => 2 ^ arityF f)).sum
  s24 + s5 + s6 + s7 + s9 + s10

/-- `wbits_H` over `L0C`. -/
def wbitsHE : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  match invoke L0E σ p o args w zf with
  | .ok _ Z _ =>
    ((dedup (Dep.dpOf code p args w zf σ.F)).map (cellsF u)).sum +
      ((Cost.deltaOfC σ p args w zf code).map (fun f => 2 ^ arityF f)).sum + Z.length
  | _ => 0

end Charges

/-- `obs_H` over `L0C` (the decoder is charged on `evalQC`'s answer). -/
def obsHE (u : Nat) (q : Query) (d : Dec) (S : Struct) (P : Params) : Nat :=
  costQUC u q S P + d.charge u (.rel (evalQC q S P))

/-! ## The corrected coop host run -/

/-- **One coop event on the corrected machine** (`coopStep` with `invoke L0C`). -/
def coopStepE (K : CoopT) (σ : St) (s : SStep) : St × Bool :=
  match K.tau s.op with
  | some o =>
    match invoke L0E σ K.p o (argVals s) (K.WK σ s.op (argVals s)) zf0 with
    | .ok σ' _ _ => (σ', true)
    | r => (σ, K.labelIn s.op r)
  | none => (σ, (K.obsQ s.op).isSome)

def coopStatesE (K : CoopT) : St → SRun → List St
  | _, [] => []
  | σ, s :: ρ => σ :: coopStatesE K (coopStepE K σ s).1 ρ

def inducedE (K : CoopT) : St → SRun → SRun
  | _, [] => []
  | σ, s :: ρ => (if (coopStepE K σ s).2 then [s] else []) ++ inducedE K (coopStepE K σ s).1 ρ

def evChargesE (K : CoopT) (u : Nat) (σ : St) (s : SStep) : HCharge × Nat × Nat :=
  let a := argVals s
  match K.tau s.op with
  | some o =>
    let w := K.WK σ s.op a
    (⟨workHE u false σ K.p o a w zf0, wbitsHE u σ K.p o a w zf0, spaceH u K.VK (coopStepE K σ s).1.F,
      witH u w⟩, 0, cellsT u a)
  | none =>
    match K.obsQ s.op with
    | some (q, d) => (⟨0, 0, 0, 0⟩, obsHE u q d (progS σ.F K.VK) (obsParams a), cellsT u a)
    | none => (⟨0, 0, 0, 0⟩, 0, 0)

def coopRecordsE (R : RefModel) (K : CoopT) (cw : Nat) (ρ : SRun) : List EvRec :=
  let ρh := inducedE K K.σ₀ ρ
  let w := wRep R ρh
  let u := wH cw w
  let sts := coopStatesE K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStepE K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  ((sts.zip ρ).zip (nH.zip (rs.zip nR))).map fun e =>
    let c := evChargesE K u e.1.1 e.1.2
    ⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, e.2.2.1, min e.2.1 e.2.2.2⟩

/-- **FS-12.9 (μ = wc, χ = coop) on the corrected machine.** -/
def gradeCoopE (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (inducedE K K.σ₀ ρ).length == ρ.length &&
  (coopRecordsE R K cw ρ).all fun e =>
    if e.isObs then decide (e.obs ≤ c * g e.n * (e.r.time + 1))
    else decide (e.h.work ≤ c * g e.n * (e.r.time + 1) ∧ e.h.wbits ≤ c * g e.n * (e.r.wlive + 1) ∧
      e.h.space ≤ c * g e.n * (e.r.space + e.n + 1) ∧ e.h.wit ≤ c * (e.ca + e.r.wlive + 1))


theorem gradeCoopE_sound {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoopE R K cw c g ρ = true) :
    ∀ e ∈ coopRecordsE R K cw ρ, if e.isObs then WCObs c g e.n e.obs e.r else WCInv c g e.n e.ca e.h e.r := by
  intro e he
  simp only [gradeCoopE, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 e he
  unfold WCObs WCInv
  split <;> simp_all

/-! ## M8-4 on the corrected-charge run -/

def obsSpaceRecsE (R : RefModel) (K : CoopT) (cw : Nat) (ρ : SRun) : List (Bool × Nat × StepCharge × Nat) :=
  let ρh := inducedE K K.σ₀ ρ
  let w := wRep R ρh
  let u := wH cw w
  let sts := coopStatesE K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStepE K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  ((sts.zip ρ).zip (nH.zip (rs.zip nR))).map fun e =>
    ((K.tau e.1.2.op).isNone, spaceH u K.VK (coopStepE K e.1.1 e.1.2).1.F, e.2.2.1, min e.2.1 e.2.2.2)

def gradeObsSpaceE (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (obsSpaceRecsE R K cw ρ).all fun e => !e.1 || decide (e.2.1 ≤ c * g e.2.2.2 * (e.2.2.1.space + e.2.2.2 + 1))

/-- **FS-12.9 (μ = wc, χ = coop) on the corrected-cost machine, with corrected charges and the
observer `space_H` check (M8-4).** -/
def gradeCoopSE (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  gradeCoopE R K cw c g ρ && gradeObsSpaceE R K cw c g ρ

theorem gradeCoopSE_sound {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoopSE R K cw c g ρ = true) :
    (∀ e ∈ coopRecordsE R K cw ρ, if e.isObs then WCObs c g e.n e.obs e.r else WCInv c g e.n e.ca e.h e.r) ∧
    (∀ e ∈ obsSpaceRecsE R K cw ρ, e.1 = true → e.2.1 ≤ c * g e.2.2.2 * (e.2.2.1.space + e.2.2.2 + 1)) := by
  simp only [gradeCoopSE, Bool.and_eq_true] at h
  refine ⟨gradeCoopE_sound h.1, fun e he h1 => ?_⟩
  have := List.all_eq_true.1 h.2 e he
  simp only [h1, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  exact this

/-! ## Agreement on TC-free templates -/

/-- Every formula and query of a code is TC-free. -/
structure CTC (code : Code Formula Query) : Prop where
  g : ∀ e ∈ code.G, C48.tcFree e.2 = true
  q : ∀ q ∈ codeQueries code, C48.tcFree q.φ = true

/-- Everything a coop run of `K` (from facts `F0`) can charge is TC-free. -/
structure KTC (K : CoopT) (F0 : List FactL) : Prop where
  ops : ∀ s o, K.tau s = some o → ∀ code, findOp F0 o = some code → CTC code
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F0 → C48.tcFree κ = true
  obs : ∀ s q d, K.obsQ s = some (q, d) → C48.tcFree q.φ = true

theorem guardsRunC_mem {G : List (Str × Formula)} {S : Struct} {P : Params} {g : Formula}
    (h : g ∈ Cost.guardsRunC G S P) : ∃ e ∈ G, e.2 = g := by
  induction G with
  | nil => cases h
  | cons e G ih =>
    obtain ⟨l, φ⟩ := e
    simp only [Cost.guardsRunC] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · obtain ⟨e', he', rfl⟩ := ih h; exact ⟨e', List.mem_cons_of_mem _ he', rfl⟩
    · rw [List.mem_singleton] at h; subst h; exact ⟨_, List.mem_cons_self .., rfl⟩

theorem BOfL_L0E {code : Code Formula Query} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → C48.tcFree κ = true) :
    BOfL L0E code p o args w zf F = BOfL L0C code p o args w zf F := by
  unfold BOfL
  rw [FpOfL_costSwap code p args w zf F costSwap_L0E_L0C, dmOfL_costSwap code p args w zf F costSwap_L0E_L0C,
    dpOfL_costSwap code p args w zf F costSwap_L0E_L0C]
  exact vetoB_costSwap costSwap_L0E_L0C (fun c q g κ hm _ _ => L0E_cost_eq_of_tcFree (hT c q g κ hm) _ _)

theorem VOfL_L0E {code : Code Formula Query} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → C48.tcFree κ = true) :
    VOfL L0E code p o args w zf F = VOfL L0C code p o args w zf F := by
  unfold VOfL
  rw [FpOfL_costSwap code p args w zf F costSwap_L0E_L0C, dmOfL_costSwap code p args w zf F costSwap_L0E_L0C,
    dpOfL_costSwap code p args w zf F costSwap_L0E_L0C]
  exact vetoV_costSwap costSwap_L0E_L0C (fun c q g κ hm _ _ => L0E_cost_eq_of_tcFree (hT c q g κ hm) _ _)

section One
variable {σ : St} {o : Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) (hc : CTC code)
  (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → C48.tcFree κ = true)
include hop hc hT

/-- **Corrected `work_H` = C411's `work_H` on TC-free codes and guards.** -/
theorem workHE_eq (u : Nat) (utv : Bool) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    workHE u utv σ p o args w zf = Cost.workHC u utv σ p o args w zf := by
  have e5 : ∀ S P, (Cost.guardsRunC code.G S P).map (fun g => costUC u g S P) =
      (Cost.guardsRunC code.G S P).map (fun g => costU u g S P) := fun S P =>
    List.map_congr_left (fun g hg => by
      obtain ⟨e, he, rfl⟩ := guardsRunC_mem hg; exact costUC_eq_of_tcFree (hc.g e he) u S P)
  have e6 : ∀ S P, code.N.map (fun q => costQUC u q S P) = code.N.map (fun q => costQU u q S P) := fun S P =>
    List.map_congr_left (fun q hq => costQUC_eq_of_tcFree (hc.q q (by simp [codeQueries, hq])) u S P)
  have e7 : ∀ S P, (usedE code code.Dl ++ usedE code code.In).map (fun e => costQUC u e.2 S P) =
      (usedE code code.Dl ++ usedE code code.In).map (fun e => costQU u e.2 S P) := fun S P =>
    List.map_congr_left (fun e he => by
      apply costQUC_eq_of_tcFree _ u S P
      apply hc.q
      simp only [usedE, List.mem_append, List.mem_filter] at he
      simp only [codeQueries, List.mem_append, List.mem_map]
      rcases he with ⟨he, _⟩ | ⟨he, _⟩
      · exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩))
      · exact Or.inl (Or.inr ⟨e, he, rfl⟩))
  have e9 : ∀ (dm dp : List FactL) (f : Nat × Nat × Formula → Bool) X Pp,
      ((trig L0C σ.F dm dp).filter f).map (fun e => costUC u e.2.2 X Pp) =
      ((trig L0C σ.F dm dp).filter f).map (fun e => costU u e.2.2 X Pp) := fun dm dp f X Pp =>
    List.map_congr_left (fun e he => by
      obtain ⟨q, hm, _⟩ := mem_trig.1 (List.mem_filter.1 he).1
      exact costUC_eq_of_tcFree (hT _ _ _ _ hm) u X Pp)
  have e10 : ∀ S P, code.Out.map (fun q => costQUC u q S P) = code.Out.map (fun q => costQU u q S P) := fun S P =>
    List.map_congr_left (fun q hq => costQUC_eq_of_tcFree (hc.q q (by simp [codeQueries, hq])) u S P)
  unfold workHE Cost.workHC
  rw [hop]
  simp only [e5, e6, e7, e9, e10, BOfL_L0E hT, VOfL_L0E hT]
  rfl

theorem invokeE_eq (p : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    invoke L0E σ p o args w zf = invoke L0C σ p o args w zf :=
  invoke_L0E_of_tcFree hop (fun c q g κ hm _ _ => hT c q g κ hm)

theorem wbitsHE_eq (u : Nat) (p : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    wbitsHE u σ p o args w zf = Cost.wbitsHC u σ p o args w zf := by
  unfold wbitsHE Cost.wbitsHC
  rw [hop, invokeE_eq hop hc hT]
  rfl

end One

section Run
variable {K : CoopT} {F0 : List FactL} (hK : Cost.KAgree K F0) (hX : KTC K F0)
include hK hX

theorem hT_NU {σ : St} (hσ : Cost.NUInv F0 σ) : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → C48.tcFree κ = true :=
  fun c q g κ hm => hX.guards c q g κ ((hσ _ rfl).1 hm)

theorem coopStepE_eq {σ : St} (hσ : Cost.NUInv F0 σ) (s : SStep) : coopStepE K σ s = Cost.coopStepC K σ s := by
  unfold coopStepE Cost.coopStepC
  cases ht : K.tau s.op with
  | none => rfl
  | some o =>
    simp only
    cases hop : findOp σ.F o with
    | none =>
      have e1 : ∀ L : Logic Formula Query, invoke L σ K.p o (argVals s) (K.WK σ s.op (argVals s)) zf0 = .unknown := by
        intro L; unfold invoke; rw [hop]
      rw [e1, e1]
    | some code =>
      have hc := hX.ops _ _ ht code (by rw [← Cost.findOp_NU hσ]; exact hop)
      rw [invokeE_eq hop hc (hT_NU hK hX hσ)]
      rfl

theorem coopStepE_eq0 {σ : St} (hσ : Cost.NUInv F0 σ) (s : SStep) : coopStepE K σ s = coopStep K σ s := by
  rw [coopStepE_eq hK hX hσ, Cost.coopStepC_eq hK hσ]

theorem evChargesE_eq {σ : St} (hσ : Cost.NUInv F0 σ) (u : Nat) (s : SStep) :
    evChargesE K u σ s = Cost.evChargesC K u σ s := by
  unfold evChargesE Cost.evChargesC
  cases ht : K.tau s.op with
  | some o =>
    simp only
    cases hop : findOp σ.F o with
    | none =>
      have e1 : ∀ L : Logic Formula Query, invoke L σ K.p o (argVals s) (K.WK σ s.op (argVals s)) zf0 = .unknown := by
        intro L; unfold invoke; rw [hop]
      simp only [workHE, Cost.workHC, wbitsHE, Cost.wbitsHC, hop, coopStepE_eq hK hX hσ]
    | some code =>
      have hc := hX.ops _ _ ht code (by rw [← Cost.findOp_NU hσ]; exact hop)
      simp only [workHE_eq hop hc (hT_NU hK hX hσ), wbitsHE_eq hop hc (hT_NU hK hX hσ), coopStepE_eq hK hX hσ]
  | none =>
    simp only
    cases ho : K.obsQ s.op with
    | none => rfl
    | some qd =>
      obtain ⟨q, d⟩ := qd
      simp only [obsHE, Cost.obsHC, costQUC_eq_of_tcFree (hX.obs _ q d ho)]

theorem coopStatesE_eq : ∀ (ρ : SRun) (σ : St), Cost.NUInv F0 σ → coopStatesE K σ ρ = coopStates K σ ρ
  | [], _, _ => rfl
  | s :: ρ, σ, hσ => by
    simp only [coopStatesE, coopStates, coopStepE_eq0 hK hX hσ, coopStatesE_eq ρ _ (Cost.coopStep_NU hK hσ s)]

theorem inducedE_eq : ∀ (ρ : SRun) (σ : St), Cost.NUInv F0 σ → inducedE K σ ρ = induced K σ ρ
  | [], _, _ => rfl
  | s :: ρ, σ, hσ => by
    simp only [inducedE, induced, coopStepE_eq0 hK hX hσ, inducedE_eq ρ _ (Cost.coopStep_NU hK hσ s)]

theorem coopRecordsE_eq (R : RefModel) (cw : Nat) (ρ : SRun) :
    coopRecordsE R K cw ρ = coopRecords R K cw ρ := by
  rw [← Cost.coopRecordsC_eq hK]
  unfold coopRecordsE Cost.coopRecordsC
  simp only [inducedE_eq hK hX ρ K.σ₀ hK.init, coopStatesE_eq hK hX ρ K.σ₀ hK.init,
    Cost.inducedC_eq hK ρ K.σ₀ hK.init, Cost.coopStatesC_eq hK ρ K.σ₀ hK.init]
  have hS := Cost.coopStates_NU hK ρ K.σ₀ hK.init
  have e1 : ((coopStates K K.σ₀ ρ).zip ρ).map (fun e => K.aSize (coopStepE K e.1 e.2).1) =
      ((coopStates K K.σ₀ ρ).zip ρ).map (fun e => K.aSize (Cost.coopStepC K e.1 e.2).1) :=
    Cost.map_zip_congr hK (fun x hx y => by simp only [coopStepE_eq hK hX (hS x hx)])
  rw [e1]
  apply List.map_congr_left
  intro e he
  have hx : e.1.1 ∈ coopStates K K.σ₀ ρ := (List.of_mem_zip (List.of_mem_zip he).1).1
  simp only [evChargesE_eq hK hX (hS _ hx)]

/-- **The corrected-charge coop check is the Model-C4.5 one on TC-free templates**, every S-run. -/
theorem gradeCoopE_eq (R : RefModel) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) :
    gradeCoopE R K cw c g ρ = gradeCoop R K cw c g ρ := by
  unfold gradeCoopE gradeCoop
  rw [inducedE_eq hK hX ρ K.σ₀ hK.init, coopRecordsE_eq hK hX]

theorem obsSpaceRecsE_eq (R : RefModel) (cw : Nat) (ρ : SRun) :
    obsSpaceRecsE R K cw ρ = Quintessence.C49.obsSpaceRecs R K cw ρ := by
  unfold obsSpaceRecsE Quintessence.C49.obsSpaceRecs
  simp only [inducedE_eq hK hX ρ K.σ₀ hK.init, coopStatesE_eq hK hX ρ K.σ₀ hK.init]
  have hS := Cost.coopStates_NU hK ρ K.σ₀ hK.init
  have e1 : ((coopStates K K.σ₀ ρ).zip ρ).map (fun e => K.aSize (coopStepE K e.1 e.2).1) =
      ((coopStates K K.σ₀ ρ).zip ρ).map (fun e => K.aSize (coopStep K e.1 e.2).1) :=
    Cost.map_zip_congr hK (fun x hx y => by simp only [coopStepE_eq0 hK hX (hS x hx)])
  rw [e1]
  apply List.map_congr_left
  intro e he
  have hx : e.1.1 ∈ coopStates K K.σ₀ ρ := (List.of_mem_zip (List.of_mem_zip he).1).1
  simp only [coopStepE_eq0 hK hX (hS _ hx)]

theorem gradeCoopSE_eq (R : RefModel) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) :
    gradeCoopSE R K cw c g ρ = Quintessence.C49.gradeCoopS R K cw c g ρ := by
  unfold gradeCoopSE Quintessence.C49.gradeCoopS gradeObsSpaceE Quintessence.C49.gradeObsSpace
  rw [gradeCoopE_eq hK hX, obsSpaceRecsE_eq hK hX]

end Run

end Quintessence.C412.CostE
