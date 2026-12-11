import Quintessence.C411.Dep
import Quintessence.C45Cost.KMap
import Quintessence.C410.Congr

/-!
# F-024, part 7a: the χ = coop cost model over the corrected machine (`L0C`)

Status: **Definitions + machine-checked agreement lemmas.**

C45Cost's host charges and coop host run are hard-wired to `L0` (`invoke L0` in `coopStep` and
`wbitsH`; `firstFail L0`, `eval` in `guardsRun`, C43's `Tof`/`FpOf`/… (over `L0`) in `workH`;
`evalQ` in `obsH`). Here every one of them is restated over `L0C` (`C411.Dep`'s `L0C` copies of
`Tof`, `FpOf`, …): `guardsRunC`, `deltaOfC`, `workHC`, `wbitsHC`, `obsHC`, `evChargesC`,
**`coopStepC`**, `coopStatesC`, `inducedC`, `coopRecordsC`, `gradeCoopC`.

Agreement (`gradeCoopC_eq`, `coopStatesC_eq`, `inducedC_eq`, `coopRecordsC_eq`, `coopStepC_eq_run`):
for every `CoopT` K whose installed non-user facts `F0` (every coop state has exactly those,
`NUInv`, since a coop run consists of K's own invocations, which change only user facts) give
`τ(o)` a code with agreeing guards and queries (`CAgree`), whose guards all agree, and whose
observer queries agree, the corrected and the Model-C4.5 cost runs coincide **for every S-run ρ**
(no run-class restriction).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C411.Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C45Cost
open Quintessence.C410 (sameShape_L0C admissible_shape vetoB_shape trig_shape vetoV_congrD findSome?_congr
  flatMap_congr')

/-! ## Corrected charges -/

def guardsRunC (G : List (Str × Formula)) (S : Struct) (P : Params) : List Formula :=
  match G with
  | [] => []
  | (_, g) :: G' => if evalC g S P then g :: guardsRunC G' S P else [g]

section Charges
variable (u : Nat) (utv : Bool) (σ : St) (p o : Nat) (args : List Val)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

def deltaOfC (code : Code Formula Query) : List FactL :=
  dedup (Dep.dmOf code p args w zf σ.F ++ Dep.dpOf code p args w zf σ.F)

/-- `work_H` over `L0C`. -/
def workHC : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  let s24 := cellsT u args + wCellsU u w + (dedup code.Rd).length
  if !wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then s24 else
  let S := progS σ.F code.Rd
  let P0 := Dep.P0of p args w
  let s5 := ((guardsRunC code.G S P0).map (fun g => costU u g S P0)).sum
  match firstFail L0C code.G S P0 with
  | some _ => s24 + s5
  | none =>
  let s6 := (code.N.map (fun q => costQU u q S P0)).sum + (Dep.Zof code p args w zf σ.F).length
  if !admissible L0C σ (litsI o args w) (Dep.zsOf code p args w zf σ.F) then s24 + s5 + s6 else
  let P1 := Dep.P1of code p args w zf σ.F
  let Δ := deltaOfC σ p args w zf code
  let s7 := ((usedE code code.Dl ++ usedE code code.In).map (fun e => costQU u e.2 S P1)).sum +
    (Δ.map (cellsF u)).sum
  if Dep.HOf code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  if Dep.IOf code p args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  let F' := Dep.FpOf code p args w zf σ.F
  let dm := Dep.dmOf code p args w zf σ.F
  let dp := Dep.dpOf code p args w zf σ.F
  let s9 := (((trig L0C σ.F dm dp).filter (fun e => !utv || decide (e.2.1 = SELF))).map
    (fun e => costU u e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum
  if Dep.BOf code p o args w zf σ.F ≠ [] ∨ Dep.VOf code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 + s9 else
  let s10 := (code.Out.map (fun q => costQU u q (progS F' code.Rd) P1)).sum +
    (Δ.map (fun f => 2 ^ arityF f)).sum
  s24 + s5 + s6 + s7 + s9 + s10

/-- `wbits_H` over `L0C`. -/
def wbitsHC : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  match invoke L0C σ p o args w zf with
  | .ok _ Z _ =>
    ((dedup (Dep.dpOf code p args w zf σ.F)).map (cellsF u)).sum +
      ((deltaOfC σ p args w zf code).map (fun f => 2 ^ arityF f)).sum + Z.length
  | _ => 0

end Charges

/-- `obs_H` over `L0C` (the decoder is charged on `evalQC`'s answer). -/
def obsHC (u : Nat) (q : Query) (d : Dec) (S : Struct) (P : Params) : Nat :=
  costQU u q S P + d.charge u (.rel (evalQC q S P))

/-! ## The corrected coop host run -/

/-- **One coop event on the corrected machine** (`coopStep` with `invoke L0C`). -/
def coopStepC (K : CoopT) (σ : St) (s : SStep) : St × Bool :=
  match K.tau s.op with
  | some o =>
    match invoke L0C σ K.p o (argVals s) (K.WK σ s.op (argVals s)) zf0 with
    | .ok σ' _ _ => (σ', true)
    | r => (σ, K.labelIn s.op r)
  | none => (σ, (K.obsQ s.op).isSome)

def coopStatesC (K : CoopT) : St → SRun → List St
  | _, [] => []
  | σ, s :: ρ => σ :: coopStatesC K (coopStepC K σ s).1 ρ

def inducedC (K : CoopT) : St → SRun → SRun
  | _, [] => []
  | σ, s :: ρ => (if (coopStepC K σ s).2 then [s] else []) ++ inducedC K (coopStepC K σ s).1 ρ

def evChargesC (K : CoopT) (u : Nat) (σ : St) (s : SStep) : HCharge × Nat × Nat :=
  let a := argVals s
  match K.tau s.op with
  | some o =>
    let w := K.WK σ s.op a
    (⟨workHC u false σ K.p o a w zf0, wbitsHC u σ K.p o a w zf0, spaceH u K.VK (coopStepC K σ s).1.F,
      witH u w⟩, 0, cellsT u a)
  | none =>
    match K.obsQ s.op with
    | some (q, d) => (⟨0, 0, 0, 0⟩, obsHC u q d (progS σ.F K.VK) (obsParams a), cellsT u a)
    | none => (⟨0, 0, 0, 0⟩, 0, 0)

def coopRecordsC (R : RefModel) (K : CoopT) (cw : Nat) (ρ : SRun) : List EvRec :=
  let ρh := inducedC K K.σ₀ ρ
  let w := wRep R ρh
  let u := wH cw w
  let sts := coopStatesC K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStepC K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  ((sts.zip ρ).zip (nH.zip (rs.zip nR))).map fun e =>
    let c := evChargesC K u e.1.1 e.1.2
    ⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, e.2.2.1, min e.2.1 e.2.2.2⟩

/-- **FS-12.9 (μ = wc, χ = coop) on the corrected machine.** -/
def gradeCoopC (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (inducedC K K.σ₀ ρ).length == ρ.length &&
  (coopRecordsC R K cw ρ).all fun e =>
    if e.isObs then decide (e.obs ≤ c * g e.n * (e.r.time + 1))
    else decide (e.h.work ≤ c * g e.n * (e.r.time + 1) ∧ e.h.wbits ≤ c * g e.n * (e.r.wlive + 1) ∧
      e.h.space ≤ c * g e.n * (e.r.space + e.n + 1) ∧ e.h.wit ≤ c * (e.ca + e.r.wlive + 1))

theorem gradeCoopC_sound {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoopC R K cw c g ρ = true) :
    ∀ e ∈ coopRecordsC R K cw ρ, if e.isObs then WCObs c g e.n e.obs e.r else WCInv c g e.n e.ca e.h e.r := by
  intro e he
  simp only [gradeCoopC, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 e he
  unfold WCObs WCInv
  split <;> simp_all

/-! ## Agreement for one code -/

/-- Every guard and query of a code has the same verdict/answer under `L0C` and `L0`. -/
structure CAgree (code : Code Formula Query) : Prop where
  g : ∀ e ∈ code.G, AgreeF0 e.2
  q : ∀ q ∈ codeQueries code, AgreeQ q

section One
variable {code : Code Formula Query} (hC : CAgree code) {F : List FactL}
  (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → AgreeF0 κ)
  (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
include hC

theorem CAgree.mr (S : Struct) (P : Params) : mintReqs L0C code.N S P = mintReqs L0 code.N S P := by
  unfold mintReqs; congr 2
  apply List.map_congr_left; intro e he
  rw [show L0C.evalQ e.1 S P = L0.evalQ e.1 S P from
    hC.q e.1 (by simp [codeQueries, List.fst_mem_of_mem_zipIdx he]) S P]

theorem CAgree.dfDl (S : Struct) (P : Params) : deltaFacts L0C code code.Dl S P = deltaFacts L0 code code.Dl S P := by
  unfold deltaFacts
  apply flatMap_congr'; intro e he
  rw [show L0C.evalQ e.2 S P = L0.evalQ e.2 S P from hC.q e.2 (by
    simp only [codeQueries, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨e, (List.mem_filter.1 he).1, rfl⟩))) S P]

theorem CAgree.dfIn (S : Struct) (P : Params) : deltaFacts L0C code code.In S P = deltaFacts L0 code code.In S P := by
  unfold deltaFacts
  apply flatMap_congr'; intro e he
  rw [show L0C.evalQ e.2 S P = L0.evalQ e.2 S P from hC.q e.2 (by
    simp only [codeQueries, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨e, (List.mem_filter.1 he).1, rfl⟩)) S P]

theorem CAgree.ff (S : Struct) (P : Params) : firstFail L0C code.G S P = firstFail L0 code.G S P := by
  unfold firstFail; apply findSome?_congr; intro e he
  rw [show L0C.eval e.2 S P = L0.eval e.2 S P from hC.g e he S P]

theorem CAgree.gr (S : Struct) (P : Params) : guardsRunC code.G S P = guardsRun code.G S P := by
  have : ∀ G : List (Str × Formula), (∀ e ∈ G, AgreeF0 e.2) → guardsRunC G S P = guardsRun G S P := by
    intro G
    induction G with
    | nil => intro _; rfl
    | cons e G ih =>
      intro h
      obtain ⟨l, g⟩ := e
      have hg : evalC g S P = eval g S P := h (l, g) (by simp) S P
      simp only [guardsRunC, guardsRun, hg, ih (fun e he => h e (by simp [he]))]
  exact this code.G hC.g

theorem Tof_eqC : Dep.Tof code p args w F = Tof code p args w F := by
  unfold Dep.Tof Tof; rw [hC.mr]; rfl

theorem Zof_eqC : Dep.Zof code p args w zf F = Zof code p args w zf F := by
  unfold Dep.Zof Zof; rw [Tof_eqC hC]

theorem zsOf_eqC : Dep.zsOf code p args w zf F = zsOf code p args w zf F := by
  unfold Dep.zsOf zsOf; rw [Zof_eqC hC]

theorem P1of_eqC : Dep.P1of code p args w zf F = P1of code p args w zf F := by
  unfold Dep.P1of P1of; rw [Zof_eqC hC]; rfl

theorem FpOf_eqC : Dep.FpOf code p args w zf F = FpOf code p args w zf F := by
  unfold Dep.FpOf FpOf Dep.delOf delOf Dep.insOf insOf
  rw [P1of_eqC hC, hC.dfDl, hC.dfIn]

theorem dmOf_eqC : Dep.dmOf code p args w zf F = dmOf code p args w zf F := by
  unfold Dep.dmOf dmOf; rw [FpOf_eqC hC]

theorem dpOf_eqC : Dep.dpOf code p args w zf F = dpOf code p args w zf F := by
  unfold Dep.dpOf dpOf; rw [FpOf_eqC hC]

theorem HOf_eqC : Dep.HOf code p o args w zf F = HOf code p o args w zf F := by
  unfold Dep.HOf HOf; rw [dmOf_eqC hC, dpOf_eqC hC]

theorem IOf_eqC : Dep.IOf code p args w zf F = IOf code p args w zf F := by
  unfold Dep.IOf IOf; rw [dpOf_eqC hC, zsOf_eqC hC]

theorem BOf_eqC : Dep.BOf code p o args w zf F = BOf code p o args w zf F := by
  unfold Dep.BOf BOf; rw [FpOf_eqC hC, dmOf_eqC hC, dpOf_eqC hC, vetoB_shape sameShape_L0C]

include hT in
theorem VOf_eqC : Dep.VOf code p o args w zf F = VOf code p o args w zf F := by
  unfold Dep.VOf VOf; rw [FpOf_eqC hC, dmOf_eqC hC, dpOf_eqC hC]
  unfold dmOf dpOf FpOf delOf insOf
  exact vetoV_congrD (fun c q g κ hm _ => hT c q g κ hm)

theorem deltaOf_eqC (σ : St) (hF : σ.F = F) :
    deltaOfC σ p args w zf code = deltaOf σ p args w zf code := by
  subst hF; unfold deltaOfC deltaOf; rw [dmOf_eqC hC, dpOf_eqC hC]

end One

theorem P0of_eqC (p : Nat) (args : List Val) (w : List (Nat × List Val)) :
    Dep.P0of p args w = P0of p args w := rfl

/-- `workH` over `L0C` equals `workH` for an agreeing code at an agreeing state. -/
theorem workHC_eq {σ : St} {o : Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hC : CAgree code) (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → AgreeF0 κ)
    (u : Nat) (utv : Bool) (p : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    workHC u utv σ p o args w zf = workH u utv σ p o args w zf := by
  unfold workHC workH
  rw [hop]
  simp only [hC.gr, hC.ff, Zof_eqC hC, zsOf_eqC hC, P1of_eqC hC, deltaOf_eqC hC p args w zf σ rfl,
    HOf_eqC hC, IOf_eqC hC, FpOf_eqC hC, dmOf_eqC hC, dpOf_eqC hC, BOf_eqC hC, VOf_eqC hC hT,
    admissible_shape sameShape_L0C, trig_shape sameShape_L0C, P0of_eqC]
  rfl

theorem invoke_eqC {σ : St} {o : Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hC : CAgree code) (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → AgreeF0 κ)
    (p : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    invoke L0C σ p o args w zf = invoke L0 σ p o args w zf :=
  Quintessence.C410.invoke_congr hop (fun e he S P _ => hC.g e he S P) hC.q (fun c q g κ hm _ => hT c q g κ hm)

theorem wbitsHC_eq {σ : St} {o : Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hC : CAgree code) (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → AgreeF0 κ)
    (u : Nat) (p : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    wbitsHC u σ p o args w zf = wbitsH u σ p o args w zf := by
  unfold wbitsHC wbitsH
  rw [hop]
  simp only [invoke_eqC hop hC hT, dpOf_eqC hC, deltaOf_eqC hC p args w zf σ rfl]
  rfl

/-! ## Agreement along every coop run -/

/-- The non-user facts of `σ` are those of `F0` (as sets). -/
def NUInv (F0 : List FactL) (σ : St) : Prop := ∀ f : FactL, f.isUser = false → (f ∈ σ.F ↔ f ∈ F0)

theorem findOp_NU {F0 : List FactL} {σ : St} (h : NUInv F0 σ) (o : Nat) : findOp σ.F o = findOp F0 o := by
  unfold findOp opOf
  congr 1
  apply uniq?_congr
  intro x
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨f, ?_, he⟩
    cases f <;> simp at he <;> exact (h _ rfl).1 hf
  · rintro ⟨f, hf, he⟩
    refine ⟨f, ?_, he⟩
    cases f <;> simp at he <;> exact (h _ rfl).2 hf

/-- The data making the corrected and the Model-C4.5 cost runs coincide. -/
structure KAgree (K : CoopT) (F0 : List FactL) : Prop where
  init : NUInv F0 K.σ₀
  ops : ∀ s o, K.tau s = some o → ∃ code, findOp F0 o = some code ∧ CAgree code
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F0 → AgreeF0 κ
  obs : ∀ s q d, K.obsQ s = some (q, d) → AgreeQ q

section Run
variable {K : CoopT} {F0 : List FactL} (hK : KAgree K F0)
include hK

theorem KAgree.hT {σ : St} (hσ : NUInv F0 σ) : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → AgreeF0 κ :=
  fun c q g κ hm => hK.guards c q g κ ((hσ _ rfl).1 hm)

theorem coopStepC_eq {σ : St} (hσ : NUInv F0 σ) (s : SStep) : coopStepC K σ s = coopStep K σ s := by
  unfold coopStepC coopStep
  cases ht : K.tau s.op with
  | none => rfl
  | some o =>
    obtain ⟨code, hop, hC⟩ := hK.ops _ _ ht
    simp only
    rw [invoke_eqC (by rw [findOp_NU hσ]; exact hop) hC (hK.hT hσ)]
    rfl

theorem coopStep_NU {σ : St} (hσ : NUInv F0 σ) (s : SStep) : NUInv F0 (coopStep K σ s).1 := by
  unfold coopStep
  cases K.tau s.op with
  | none => exact hσ
  | some o =>
    simp only
    split
    · rename_i σ' Z outs hI
      intro f hf
      exact ((invoke_nonuser hI hf).trans (hσ f hf))
    · exact hσ

theorem evChargesC_eq {σ : St} (hσ : NUInv F0 σ) (u : Nat) (s : SStep) :
    evChargesC K u σ s = evCharges K u σ s := by
  unfold evChargesC evCharges
  cases ht : K.tau s.op with
  | some o =>
    obtain ⟨code, hop, hC⟩ := hK.ops _ _ ht
    have hop' : findOp σ.F o = some code := by rw [findOp_NU hσ]; exact hop
    simp only [workHC_eq hop' hC (hK.hT hσ), wbitsHC_eq hop' hC (hK.hT hσ), coopStepC_eq hK hσ]
  | none =>
    simp only
    cases ho : K.obsQ s.op with
    | none => rfl
    | some qd =>
      obtain ⟨q, d⟩ := qd
      simp only [obsHC, obsH]
      rw [show evalQC q _ _ = evalQ q _ _ from hK.obs _ q d ho _ _]

theorem coopStatesC_eq : ∀ (ρ : SRun) (σ : St), NUInv F0 σ → coopStatesC K σ ρ = coopStates K σ ρ
  | [], _, _ => rfl
  | s :: ρ, σ, hσ => by
    simp only [coopStatesC, coopStates, coopStepC_eq hK hσ, coopStatesC_eq ρ _ (coopStep_NU hK hσ s)]

theorem inducedC_eq : ∀ (ρ : SRun) (σ : St), NUInv F0 σ → inducedC K σ ρ = induced K σ ρ
  | [], _, _ => rfl
  | s :: ρ, σ, hσ => by
    simp only [inducedC, induced, coopStepC_eq hK hσ, inducedC_eq ρ _ (coopStep_NU hK hσ s)]

theorem coopStates_NU : ∀ (ρ : SRun) (σ : St), NUInv F0 σ → ∀ x ∈ coopStates K σ ρ, NUInv F0 x
  | [], _, _, x, hx => by simp [coopStates] at hx
  | s :: ρ, σ, hσ, x, hx => by
    simp only [coopStates, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hσ
    · exact coopStates_NU ρ _ (coopStep_NU hK hσ s) x hx

theorem map_zip_congr {α β γ : Type} {l1 : List α} {l2 : List β} {f g : α × β → γ}
    (h : ∀ x ∈ l1, ∀ y, f (x, y) = g (x, y)) : (l1.zip l2).map f = (l1.zip l2).map g := by
  apply List.map_congr_left
  intro e he
  obtain ⟨x, y⟩ := e
  exact h x (List.of_mem_zip he).1 y

theorem coopRecordsC_eq (R : RefModel) (cw : Nat) (ρ : SRun) :
    coopRecordsC R K cw ρ = coopRecords R K cw ρ := by
  unfold coopRecordsC coopRecords
  simp only [inducedC_eq hK ρ K.σ₀ hK.init, coopStatesC_eq hK ρ K.σ₀ hK.init]
  have hS := coopStates_NU hK ρ K.σ₀ hK.init
  have e1 : ((coopStates K K.σ₀ ρ).zip ρ).map (fun e => K.aSize (coopStepC K e.1 e.2).1) =
      ((coopStates K K.σ₀ ρ).zip ρ).map (fun e => K.aSize (coopStep K e.1 e.2).1) :=
    map_zip_congr hK (fun x hx y => by simp only [coopStepC_eq hK (hS x hx)])
  rw [e1]
  apply List.map_congr_left
  intro e he
  have hx : e.1.1 ∈ coopStates K K.σ₀ ρ := (List.of_mem_zip (List.of_mem_zip he).1).1
  simp only [evChargesC_eq hK (hS _ hx)]

/-- **The corrected coop cost check is the Model-C4.5 one**, for every S-run. -/
theorem gradeCoopC_eq (R : RefModel) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) :
    gradeCoopC R K cw c g ρ = gradeCoop R K cw c g ρ := by
  unfold gradeCoopC gradeCoop
  rw [inducedC_eq hK ρ K.σ₀ hK.init, coopRecordsC_eq hK]

end Run

end Quintessence.C411.Cost
