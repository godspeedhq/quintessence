import Quintessence.C5.KMapAcc5
import Quintessence.C412.CoopEKMap

/-!
# RC-22 (1/2): FS-12.6/FS-12.9 on C-5's machine — host charges over `invoke (L5 H E₅)`, the coop grade with the additive input allowance

Status: **Machine-checked** (phase 13). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-22, Δ7
(FS-12.9's additive allowance `c·‖ā_t‖_{w_H}`; `obs_H` charges `‖in(ā)‖`), FS-12.6. C-4.12
originals: `C412/CoopE.lean` (`workHE`, `wbitsHE`, `coopStepE`, `gradeCoopSE`).

**C-5's charges** (`LK H = L5 H E₅^{64}`, charged at `u = w_H` by `costU5 u H` / `costQU5 u H`):
* `workH5` — FS-12.6 `work_H` over C-5's `invoke` (steps 2–4 charge `‖args‖_u = inAllow u args`,
  which counts every tuple of a `Rel` argument; steps 5–10 as C-4.12 with E₅);
* `wbitsH5`, `spaceH5`, `witH` (unchanged), `obsH` (`Cost5.obsH`: `‖in(ā)‖ + costQ + dec`);
* `CoopT5` — a coop template on C-5 (`inp` gives `in(ā)` as C-5 argument values), `coopStep5`
  (host run `invoke (LK H)`), `coopStates5`, `induced5`, `evCharges5`, `coopRecords5`;
* **`gradeCoop5`** — FS-12.9 (μ = wc, χ = coop) with Δ7's **additive** allowance on `work_H` and
  `obs_H` (`… ≤ c·g(n)·(time_R + 1) + c·‖ā_t‖_{w_H}`), A6-w with `‖ā_t‖`, and M8-4's observer
  `space_H` check, in one pass (`gradeCoop5_sound`).

**Transfer from C-4.12** (`E5 H := embL0E H E₅`): for an atom-argument template whose `W_K` reads no
state, `upK` is its embedding; per event the post-state is the embedding (`coopStep5_up`, by
`invoke_up_L0E5`), `work_H`, `wbits_H`, `space_H`, `wit_H` are **equal** (`workH5_up`, `wbitsH5_up`,
`spaceH5_up`), `‖ā‖_u = cells_u(ā)` (`inAllow_up`), and `obs_H` gains exactly `‖ā‖_u`
(`obsH_up`); hence `coopRecords5_up`, and **`gradeCoop5_of_SE`**: `gradeCoopSE` (C-4.12, corrected
charges) ⇒ `gradeCoop5` for every `c ≥ 1` (left-hand sides equal or `+‖ā‖`, right-hand sides
`+ c·‖ā‖`). Consumers: `Coop5KMap.lean`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup cellsT cellsV SELF)
open Quintessence.C45Cost (SStep SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0 wCellsU witH)
open Quintessence.C5.KM (LK)

abbrev E5 (H : Str → Str) : Emb C412.L0E (LK H) := embL0E H (cost5 H) (cost5_up H)

/-! ## FS-12.6 host charges on C-5 -/

def cellsF5 (u : Nat) : Fact Formula Query → Nat
  | .user _ vs => cellsT u vs
  | _ => 0

def arityF5 : Fact Formula Query → Nat
  | .user _ vs => vs.length
  | _ => 0

def guardsRun5 (L : Logic5 Formula Query) : List (Str × Formula) → Struct → Params → List Formula
  | [], _, _ => []
  | (_, g) :: G', S, P => if L.eval g S P then g :: guardsRun5 L G' S P else [g]

def usedE5 (code : Code Formula Query) (E : List (Nat × Query)) : List (Nat × Query) :=
  E.filter (fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd))

section Charges
variable (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula Query) (p o : Nat) (args : List AVal)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

def deltaOf5 (code : Code Formula Query) : List (Fact Formula Query) :=
  dedup (dmOf (LK H) code p args w zf σ.F ++ dpOf (LK H) code p args w zf σ.F)

/-- **FS-12.6 `work_H` on C-5** (`L5 H E₅`, charged at `u`). Steps 2–4 charge
`‖args‖_u + ‖w‖_u + |Rd|` with `‖args‖_u = inAllow u args` (Δ1: a `Rel` argument is charged
`1 + Σ` its tuples' cells). -/
def workH5 : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  let s24 := inAllow u args + wCellsU u w + (dedup code.Rd).length
  if !wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then s24 else
  let S := progS σ.F code.Rd
  let P0 := P0of p args w
  let s5 := ((guardsRun5 (LK H) code.G S P0).map (fun g => costU5 u H g S P0)).sum
  match firstFail (LK H) code.G S P0 with
  | some _ => s24 + s5
  | none =>
  let s6 := (code.N.map (fun q => costQU5 u H q S P0)).sum + (Zof (LK H) code p args w zf σ.F).length
  if !admissible (LK H) σ (litsI o args w) (zsOf (LK H) code p args w zf σ.F) then s24 + s5 + s6 else
  let P1 := P1of (LK H) code p args w zf σ.F
  let Δ := deltaOf5 H σ p args w zf code
  let s7 := ((usedE5 code code.Dl ++ usedE5 code code.In).map (fun e => costQU5 u H e.2 S P1)).sum +
    (Δ.map (cellsF5 u)).sum
  if HOf (LK H) code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  if IOf (LK H) code p args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  let F' := FpOf (LK H) code p args w zf σ.F
  let dm := dmOf (LK H) code p args w zf σ.F
  let dp := dpOf (LK H) code p args w zf σ.F
  let s9 := (((trig (LK H) σ.F dm dp).filter (fun e => !utv || decide (e.2.1 = SELF))).map
    (fun e => costU5 u H e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum
  if BOf (LK H) code p o args w zf σ.F ≠ [] ∨ VOf (LK H) code p o args w zf σ.F ≠ [] then
    s24 + s5 + s6 + s7 + s9 else
  let s10 := (code.Out.map (fun q => costQU5 u H q (progS F' code.Rd) P1)).sum +
    (Δ.map (fun f => 2 ^ arityF5 f)).sum
  s24 + s5 + s6 + s7 + s9 + s10

/-- **FS-12.6 `wbits_H` on C-5.** -/
def wbitsH5 : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  match invoke (LK H) σ p o args w zf with
  | .ok _ Z _ =>
    ((dedup (dpOf (LK H) code p args w zf σ.F)).map (cellsF5 u)).sum +
      ((deltaOf5 H σ p args w zf code).map (fun f => 2 ^ arityF5 f)).sum + Z.length
  | _ => 0

end Charges

/-- **FS-12.6 `space_H` on C-5.** -/
def spaceH5 (u : Nat) (VK : List Nat) (F : List (Fact Formula Query)) : Nat :=
  ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ VK)))).map
    (fun f => cellsF5 u f + 2 ^ arityF5 f)).sum

/-! ## The coop run on C-5 -/

/-- A coop template on C-5: `inp o ā` is `in(ā)` as C-5 argument values. -/
structure CoopT5 where
  σ₀ : State Formula Query
  p : Nat
  tau : Nat → Option Nat
  obsQ : Nat → Option (Query × C43.P2.Dec)
  inp : Nat → List Val → List AVal
  WK : State Formula Query → Nat → List Val → List (Nat × List Val)
  VK : List Nat
  aSize : State Formula Query → Nat
  labelIn : Nat → Res Formula Query → Bool

section Run
variable (H : Str → Str)

def coopStep5 (K : CoopT5) (σ : State Formula Query) (s : SStep) : State Formula Query × Bool :=
  match K.tau s.op with
  | some o =>
    match invoke (LK H) σ K.p o (K.inp s.op (argVals s)) (K.WK σ s.op (argVals s)) zf0 with
    | .ok σ' _ _ => (σ', true)
    | r => (σ, K.labelIn s.op r)
  | none => (σ, (K.obsQ s.op).isSome)

def coopStates5 (K : CoopT5) : State Formula Query → SRun → List (State Formula Query)
  | _, [] => []
  | σ, s :: ρ => σ :: coopStates5 K (coopStep5 H K σ s).1 ρ

def induced5 (K : CoopT5) : State Formula Query → SRun → SRun
  | _, [] => []
  | σ, s :: ρ => (if (coopStep5 H K σ s).2 then [s] else []) ++ induced5 K (coopStep5 H K σ s).1 ρ

/-- One honest event: (charges, `obs_H`, `‖ā‖_u`). `obs_H` is `Cost5.obsH`, which charges
`‖in(ā)‖_u`, the observer query under E₅, and the decoder on the answer. -/
def evCharges5 (K : CoopT5) (u : Nat) (σ : State Formula Query) (s : SStep) : HCharge × Nat × Nat :=
  let a := argVals s
  match K.tau s.op with
  | some o =>
    let w := K.WK σ s.op a
    (⟨workH5 u H false σ K.p o (K.inp s.op a) w zf0, wbitsH5 u H σ K.p o (K.inp s.op a) w zf0,
      spaceH5 u K.VK (coopStep5 H K σ s).1.F, witH u w⟩, 0, inAllow u (K.inp s.op a))
  | none =>
    match K.obsQ s.op with
    | some (q, d) =>
      (⟨0, 0, 0, 0⟩,
        obsH u H q (progS σ.F K.VK) (K.inp s.op a)
          (d.charge u (.rel ((LK H).evalQ q (progS σ.F K.VK) ⟨K.inp s.op a, [], [], .prin 0, none⟩))),
        inAllow u (K.inp s.op a))
    | none => (⟨0, 0, 0, 0⟩, 0, 0)

/-- Per-event record on C-5: as C-4.5's `EvRec`, plus the observer's post-state `space_H` (M8-4). -/
structure EvRec5 where
  isObs : Bool
  h : HCharge
  obs : Nat
  ca : Nat
  osp : Nat
  r : StepCharge
  n : Nat

/-- The record of one event `((σ, s), (n^H, (r, n^R)))`. -/
def rec5 (K : CoopT5) (u : Nat) (e : (State Formula Query × SStep) × (Nat × (StepCharge × Nat))) : EvRec5 :=
  let c := evCharges5 H K u e.1.1 e.1.2
  ⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, spaceH5 u K.VK (coopStep5 H K e.1.1 e.1.2).1.F, e.2.2.1,
    min e.2.1 e.2.2.2⟩

def coopRecords5 (R : RefModel) (K : CoopT5) (cw : Nat) (ρ : SRun) : List EvRec5 :=
  let ρh := induced5 H K K.σ₀ ρ
  let w := wRep R ρh
  let u := wH cw w
  let sts := coopStates5 H K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStep5 H K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  ((sts.zip ρ).zip (nH.zip (rs.zip nR))).map (rec5 H K u)

/-- FS-12.9 (μ = wc) for one record, **with Δ7's additive input allowance** `c·‖ā_t‖`. -/
def recOK5 (c : Nat) (g : Nat → Nat) (e : EvRec5) : Bool :=
  if e.isObs then
    decide (e.obs ≤ c * g e.n * (e.r.time + 1) + c * e.ca ∧ e.osp ≤ c * g e.n * (e.r.space + e.n + 1))
  else
    decide (e.h.work ≤ c * g e.n * (e.r.time + 1) + c * e.ca ∧ e.h.wbits ≤ c * g e.n * (e.r.wlive + 1) ∧
      e.h.space ≤ c * g e.n * (e.r.space + e.n + 1) ∧ e.h.wit ≤ c * (e.ca + e.r.wlive + 1))

/-- **FS-12.9 (μ = wc, χ = coop) on C-5's machine**, Δ7 allowance, M8-4 observer `space_H`. -/
def gradeCoop5 (R : RefModel) (K : CoopT5) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (induced5 H K K.σ₀ ρ).length == ρ.length && (coopRecords5 H R K cw ρ).all (recOK5 c g)

theorem gradeCoop5_sound {R : RefModel} {K : CoopT5} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop5 H R K cw c g ρ = true) :
    (induced5 H K K.σ₀ ρ).length = ρ.length ∧ ∀ e ∈ coopRecords5 H R K cw ρ,
      if e.isObs then e.obs ≤ c * g e.n * (e.r.time + 1) + c * e.ca ∧ e.osp ≤ c * g e.n * (e.r.space + e.n + 1)
      else e.h.work ≤ c * g e.n * (e.r.time + 1) + c * e.ca ∧ e.h.wbits ≤ c * g e.n * (e.r.wlive + 1) ∧
        e.h.space ≤ c * g e.n * (e.r.space + e.n + 1) ∧ e.h.wit ≤ c * (e.ca + e.r.wlive + 1) := by
  simp only [gradeCoop5, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun e he => ?_⟩
  have := h.2 e he
  unfold recOK5 at this
  split <;> simp_all

end Run

/-! ## Transfer: the embedding of C-4.12's charges -/

section Up
variable (H : Str → Str)

@[simp] theorem inAllow_up (u : Nat) (args : List Val) : inAllow u (args.map AVal.atom) = cellsT u args := by
  simp [inAllow, cellsT, cellsA, List.map_map, Function.comp_def]

@[simp] theorem cellsF5_up (u : Nat) (f : C43.Fact C43.Formula C43.Query) :
    cellsF5 u ((E5 H).factUp f) = C45Cost.cellsF u f := by cases f <;> rfl

@[simp] theorem arityF5_up (f : C43.Fact C43.Formula C43.Query) :
    arityF5 ((E5 H).factUp f) = C45Cost.arityF f := by cases f <;> rfl

theorem guardsRun5_up (G : List (Str × C43.Formula)) (S : Struct) (P : C43.Params) :
    guardsRun5 (LK H) (G.map (fun g => (g.1, Formula.up g.2))) S (Params.up P) =
      (C411.Cost.guardsRunC G S P).map Formula.up := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨l, φ⟩ := g
    have he : (LK H).eval (Formula.up φ) S (Params.up P) = C48.evalC φ S P := (E5 H).eval φ S P
    simp only [List.map_cons, guardsRun5, C411.Cost.guardsRunC, he, ih]
    split <;> rfl

section Dep
variable (code : C43.Code C43.Formula C43.Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat) (F : List C43.FactL)


theorem P0of_up : P0of p (args.map AVal.atom) w = Params.up (C411.Dep.P0of p args w) := rfl

theorem Tof_up : Tof (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w (F.map (E5 H).factUp) = C411.Dep.Tof code p args w F := by
  unfold Tof C411.Dep.Tof
  rw [Emb.codeUp_Rd, (E5 H).progS_up, P0of_up, (E5 H).mintReqs_up]
  rfl

theorem Zof_up : Zof (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = C411.Dep.Zof code p args w zf F := by
  unfold Zof C411.Dep.Zof; rw [Tof_up]

theorem zsOf_up : zsOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = C411.Dep.zsOf code p args w zf F := by
  unfold zsOf C411.Dep.zsOf; rw [Zof_up]

theorem P1of_up : P1of (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = Params.up (C411.Dep.P1of code p args w zf F) := by
  unfold P1of C411.Dep.P1of; rw [Zof_up]; rfl

theorem delOf_up : delOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = (C411.Dep.delOf code p args w zf F).map (E5 H).factUp := by
  unfold delOf C411.Dep.delOf
  rw [Emb.codeUp_Dl, Emb.codeUp_Rd, (E5 H).progS_up, P1of_up, (E5 H).deltaFacts_up]
  rfl

theorem insOf_up : insOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = (C411.Dep.insOf code p args w zf F).map (E5 H).factUp := by
  unfold insOf C411.Dep.insOf
  rw [Emb.codeUp_In, Emb.codeUp_Rd, (E5 H).progS_up, P1of_up, (E5 H).deltaFacts_up]
  rfl

theorem FpOf_up : FpOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = (C411.Dep.FpOf code p args w zf F).map (E5 H).factUp := by
  unfold FpOf C411.Dep.FpOf
  rw [delOf_up, insOf_up, (E5 H).applyΔ_up]

theorem dmOf_up : dmOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = (C411.Dep.dmOf code p args w zf F).map (E5 H).factUp := by
  unfold dmOf C411.Dep.dmOf
  rw [FpOf_up, filter_notMem_map (E5 H).factUp_inj]

theorem dpOf_up : dpOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = (C411.Dep.dpOf code p args w zf F).map (E5 H).factUp := by
  unfold dpOf C411.Dep.dpOf
  rw [FpOf_up, filter_notMem_map (E5 H).factUp_inj]

theorem HOf_up : HOf (LK H) ((E5 H).codeUp code) p o (args.map AVal.atom) w zf (F.map (E5 H).factUp) = C411.Dep.HOf code p o args w zf F := by
  unfold HOf C411.Dep.HOf
  rw [dmOf_up, dpOf_up, ← List.map_append, List.map_map, (E5 H).head_up_fun]
  simp only [(E5 H).sealedBy_up]

theorem IOf_up : IOf (LK H) ((E5 H).codeUp code) p (args.map AVal.atom) w zf (F.map (E5 H).factUp) = C411.Dep.IOf code p args w zf F := by
  unfold IOf C411.Dep.IOf
  rw [dpOf_up, List.flatMap_map, zsOf_up, Emb.codeUp_Rd, (E5 H).liveRd_up]
  simp only [(E5 H).vals_up]

theorem BOf_up : BOf (LK H) ((E5 H).codeUp code) p o (args.map AVal.atom) w zf (F.map (E5 H).factUp) = C412.BOfL C412.L0E code p o args w zf F := by
  unfold BOf C412.BOfL
  rw [FpOf_up, dmOf_up, dpOf_up, (E5 H).vetoB_up]
  rfl

theorem VOf_up : VOf (LK H) ((E5 H).codeUp code) p o (args.map AVal.atom) w zf (F.map (E5 H).factUp) = C412.VOfL C412.L0E code p o args w zf F := by
  unfold VOf C412.VOfL
  rw [FpOf_up, dmOf_up, dpOf_up, (E5 H).vetoV_up]
  rfl

theorem deltaOf5_up (σ : C43.State C43.Formula C43.Query) :
    deltaOf5 H ((E5 H).stUp σ) p (args.map AVal.atom) w zf ((E5 H).codeUp code) = (C411.Cost.deltaOfC σ p args w zf code).map (E5 H).factUp := by
  unfold deltaOf5 C411.Cost.deltaOfC
  rw [Emb.stUp_F, dmOf_up, dpOf_up, ← List.map_append, C43.dedup_map (E5 H).factUp_inj]

end Dep

theorem sum_cellsF5_up (u : Nat) (l : List C43.FactL) :
    ((l.map (E5 H).factUp).map (cellsF5 u)).sum = (l.map (C45Cost.cellsF u)).sum := by
  rw [List.map_map]; congr 1; apply List.map_congr_left; intro f _; exact cellsF5_up H u f

theorem sum_arity_up (l : List C43.FactL) :
    ((l.map (E5 H).factUp).map (fun f => 2 ^ arityF5 f)).sum = (l.map (fun f => 2 ^ C45Cost.arityF f)).sum := by
  rw [List.map_map]; congr 1; apply List.map_congr_left; intro f _; simp [arityF5_up]

/-- **`work_H` is unchanged** on embedded states and atom arguments (every `u`, `H`, ν). -/
theorem workH5_up (u : Nat) (utv : Bool) (σ : C43.State C43.Formula C43.Query) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    workH5 u H utv ((E5 H).stUp σ) p o (args.map AVal.atom) w zf = C412.CostE.workHE u utv σ p o args w zf := by
  unfold workH5 C412.CostE.workHE
  rw [Emb.stUp_F, (E5 H).findOp_up]
  cases hop : C43.findOp σ.F o with
  | none => rfl
  | some code =>
    have hG : ∀ S P, ((guardsRun5 (LK H) ((E5 H).codeUp code).G S (Params.up P)).map
        (fun g => costU5 u H g S (Params.up P))).sum =
        ((C411.Cost.guardsRunC code.G S P).map (fun g => C412.costUC u g S P)).sum := by
      intro S P
      have := guardsRun5_up H code.G S P
      simp only [Emb.codeUp, E5, embL0E] at this ⊢
      rw [this, List.map_map]
      congr 1; apply List.map_congr_left; intro g _; exact costU5_up u H g S P
    have hF : ∀ S P, firstFail (LK H) ((E5 H).codeUp code).G S (Params.up P) = C43.firstFail C48.L0C code.G S P :=
      fun S P => (E5 H).firstFail_up code S P
    have hN : ∀ S P, (((E5 H).codeUp code).N.map (fun q => costQU5 u H q S (Params.up P))).sum =
        (code.N.map (fun q => C412.costQUC u q S P)).sum := by
      intro S P
      simp only [Emb.codeUp, E5, embL0E, List.map_map]
      congr 1; apply List.map_congr_left; intro q _; exact costQU5_up u H q S P
    have hA : ∀ ls zs, admissible (LK H) ((E5 H).stUp σ) ls zs = C43.admissible C48.L0C σ ls zs :=
      fun ls zs => (E5 H).admissible_up σ ls zs
    have hU : ∀ S P, ((usedE5 ((E5 H).codeUp code) ((E5 H).codeUp code).Dl ++
        usedE5 ((E5 H).codeUp code) ((E5 H).codeUp code).In).map (fun e => costQU5 u H e.2 S (Params.up P))).sum =
        ((C45Cost.usedE code code.Dl ++ C45Cost.usedE code code.In).map (fun e => C412.costQUC u e.2 S P)).sum := by
      intro S P
      simp only [usedE5, C45Cost.usedE, Emb.codeUp, E5, embL0E, List.map_append]
      rw [List.filter_map, List.filter_map]
      simp only [List.map_map, Function.comp_def, costQU5_up]
      rfl
    have h9 : ∀ (F' dm dp : List C43.FactL) (f : Nat × Nat × C43.Formula → Bool)
        (f5 : Nat × Nat × Formula → Bool), (∀ x, f5 (x.1, x.2.1, Formula.up x.2.2) = f x) →
        (((trig (LK H) (σ.F.map (E5 H).factUp) (dm.map (E5 H).factUp) (dp.map (E5 H).factUp)).filter f5).map
          (fun e => costU5 u H e.2.2 (conS (σ.F.map (E5 H).factUp) (F'.map (E5 H).factUp)
            (dm.map (E5 H).factUp) (dp.map (E5 H).factUp)) (conParams p o))).sum =
        (((C43.trig C48.L0C σ.F dm dp).filter f).map
          (fun e => C412.costUC u e.2.2 (C43.conS σ.F F' dm dp) (C43.conParams p o))).sum := by
      intro F' dm dp f f5 hf
      rw [(E5 H).trig_up, (E5 H).conS_up, Emb.conParams_up]
      congr 1
      exact filter_map_comp _ _ _ _ _ _ hf (fun x => costU5_up u H x.2.2 _ _)
    have h10 : ∀ S P, (((E5 H).codeUp code).Out.map (fun q => costQU5 u H q S (Params.up P))).sum =
        (code.Out.map (fun q => C412.costQUC u q S P)).sum := by
      intro S P
      simp only [Emb.codeUp, E5, embL0E, List.map_map]
      congr 1; apply List.map_congr_left; intro q _; exact costQU5_up u H q S P
    simp only [Option.map_some, (E5 H).wellShaped_up, (E5 H).tooBig_up, Emb.argIdents_up, Emb.stUp_alloc,
      inAllow_up, Emb.codeUp_Rd, (E5 H).progS_up, P0of_up, hG, hF, hN, hA, Emb.litsI_up, Zof_up, zsOf_up,
      P1of_up, hU, deltaOf5_up, sum_cellsF5_up, sum_arity_up, HOf_up, IOf_up, BOf_up, VOf_up, FpOf_up,
      dmOf_up, dpOf_up, h10]
    rw [h9 _ _ _ (fun e => !utv || decide (e.2.1 = SELF)) _ (fun x => rfl)]
    split
    · rfl
    cases hff : C43.firstFail C48.L0C code.G (C43.progS σ.F code.Rd) (C411.Dep.P0of p args w) with
    | some l => simp only [hff]
    | none =>
      simp only [hff]
      repeat' split
      all_goals first | rfl | contradiction | omega | done

/-- **`wbits_H` is unchanged.** -/
theorem wbitsH5_up (u : Nat) (σ : C43.State C43.Formula C43.Query) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    wbitsH5 u H ((E5 H).stUp σ) p o (args.map AVal.atom) w zf = C412.CostE.wbitsHE u σ p o args w zf := by
  unfold wbitsH5 C412.CostE.wbitsHE
  rw [invoke_up_L0E5]
  rw [Emb.stUp_F, (E5 H).findOp_up]
  cases hop : C43.findOp σ.F o with
  | none => rfl
  | some code =>
    simp only [Option.map_some]
    cases C43.invoke C412.L0E σ p o args w zf with
    | ok σ' Z outs =>
      simp only [Emb.resUp, dpOf_up, deltaOf5_up, C43.dedup_map (E5 H).factUp_inj, sum_cellsF5_up, sum_arity_up]
    | _ => rfl

/-- **`space_H` is unchanged.** -/
theorem spaceH5_up (u : Nat) (VK : List Nat) (F : List C43.FactL) :
    spaceH5 u VK (F.map (E5 H).factUp) = C45Cost.spaceH u VK F := by
  unfold spaceH5 C45Cost.spaceH
  rw [List.filter_map]
  have hp : ((fun f : Fact Formula Query => f.isUser && decide (f.head ∈ VK)) ∘ (E5 H).factUp) =
      (fun f => f.isUser && decide (f.head ∈ VK)) := by
    funext f; simp
  rw [hp, C43.dedup_map (E5 H).factUp_inj, List.map_map]
  congr 1; apply List.map_congr_left; intro f _
  simp only [Function.comp_apply, cellsF5_up, arityF5_up]

/-! ## The embedded coop template -/

/-- The C-5 coop template of a C-4.12 one (atom arguments; `W_K` read at σ₀). -/
def upK (K : C45Cost.CoopT) (aS : State Formula Query → Nat) (lab : Nat → Res Formula Query → Bool) : CoopT5 where
  σ₀ := (E5 H).stUp K.σ₀
  p := K.p
  tau := K.tau
  obsQ := fun o => (K.obsQ o).map (fun x => (Query.up x.1, x.2))
  inp := fun _ a => a.map AVal.atom
  WK := fun _ o a => K.WK K.σ₀ o a
  VK := K.VK
  aSize := aS
  labelIn := lab

/-- The hypotheses of the transfer: `W_K` reads no state, `aSize` and the label set are those of
the C-4.12 template on embedded states and results. -/
structure UpOK (K : C45Cost.CoopT) (aS : State Formula Query → Nat) (lab : Nat → Res Formula Query → Bool) : Prop where
  wk : ∀ σ o a, K.WK σ o a = K.WK K.σ₀ o a
  as : ∀ σ, aS ((E5 H).stUp σ) = K.aSize σ
  lab : ∀ o r, lab o ((E5 H).resUp r) = K.labelIn o r

section Tr
variable {H} {K : C45Cost.CoopT} {aS : State Formula Query → Nat} {lab : Nat → Res Formula Query → Bool}
  (hU : UpOK H K aS lab)
include hU

theorem coopStep5_up (σ : C43.State C43.Formula C43.Query) (s : SStep) :
    coopStep5 H (upK H K aS lab) ((E5 H).stUp σ) s =
      ((E5 H).stUp (C412.CostE.coopStepE K σ s).1, (C412.CostE.coopStepE K σ s).2) := by
  unfold coopStep5 C412.CostE.coopStepE
  simp only [upK]
  cases K.tau s.op with
  | none => simp only [Option.isSome_map]
  | some o =>
    simp only
    rw [invoke_up_L0E5, ← hU.wk σ]
    cases C43.invoke C412.L0E σ K.p o (argVals s) (K.WK σ s.op (argVals s)) C45Cost.zf0 with
    | ok σ' Z outs => rfl
    | unknown => exact congrArg _ (hU.lab s.op .unknown)
    | malformed => exact congrArg _ (hU.lab s.op .malformed)
    | tooLarge => exact congrArg _ (hU.lab s.op .tooLarge)
    | forged => exact congrArg _ (hU.lab s.op .forged)
    | fail l => exact congrArg _ (hU.lab s.op (.fail l))
    | inadmissible => exact congrArg _ (hU.lab s.op .inadmissible)
    | sealed X => exact congrArg _ (hU.lab s.op (.sealed X))
    | dead X => exact congrArg _ (hU.lab s.op (.dead X))
    | veto B V => exact congrArg _ (hU.lab s.op (.veto B V))

theorem coopStates5_up : ∀ (ρ : SRun) (σ : C43.State C43.Formula C43.Query),
    coopStates5 H (upK H K aS lab) ((E5 H).stUp σ) ρ = (C412.CostE.coopStatesE K σ ρ).map (E5 H).stUp
  | [], _ => rfl
  | s :: ρ, σ => by
    simp only [coopStates5, C412.CostE.coopStatesE, coopStep5_up hU, List.map_cons, coopStates5_up ρ]

theorem induced5_up : ∀ (ρ : SRun) (σ : C43.State C43.Formula C43.Query),
    induced5 H (upK H K aS lab) ((E5 H).stUp σ) ρ = C412.CostE.inducedE K σ ρ
  | [], _ => rfl
  | s :: ρ, σ => by
    simp only [induced5, C412.CostE.inducedE, coopStep5_up hU, induced5_up ρ]

/-- **Per-event charges**: `work_H`, `wbits_H`, `space_H`, `wit_H` and `‖ā‖` are C-4.12's;
`obs_H` is C-4.12's plus `‖in(ā)‖_u` at an observer call. -/
theorem evCharges5_up (u : Nat) (σ : C43.State C43.Formula C43.Query) (s : SStep) :
    (evCharges5 H (upK H K aS lab) u ((E5 H).stUp σ) s).1 = (C412.CostE.evChargesE K u σ s).1 ∧
    (evCharges5 H (upK H K aS lab) u ((E5 H).stUp σ) s).2.2 = (C412.CostE.evChargesE K u σ s).2.2 ∧
    (evCharges5 H (upK H K aS lab) u ((E5 H).stUp σ) s).2.1 = (C412.CostE.evChargesE K u σ s).2.1 +
      (if (K.tau s.op).isNone then (C412.CostE.evChargesE K u σ s).2.2 else 0) := by
  unfold evCharges5 C412.CostE.evChargesE
  rw [coopStep5_up hU σ s]
  simp only [upK]
  cases ht : K.tau s.op with
  | some o =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, inAllow_up]
    rw [hU.wk σ, workH5_up, wbitsH5_up, spaceH5_up]
    exact ⟨rfl, trivial, trivial⟩
  | none =>
    cases ho : K.obsQ s.op with
    | none => simp
    | some qd =>
      obtain ⟨q, d⟩ := qd
      simp only [Option.map_some, Option.isNone_none, ↓reduceIte, inAllow_up]
      refine ⟨trivial, trivial, ?_⟩
      unfold obsH C412.CostE.obsHE
      rw [(E5 H).progS_up, inAllow_up]
      have e1 : costQU5 u H (Query.up q) (C43.progS σ.F K.VK) ⟨(argVals s).map AVal.atom, [], [], .prin 0, none⟩ =
          C412.costQUC u q (C43.progS σ.F K.VK) (C43.P2.obsParams (argVals s)) :=
        costQU5_up u H q _ (C43.P2.obsParams (argVals s))
      have e2 : (LK H).evalQ (Query.up q) (C43.progS σ.F K.VK) ⟨(argVals s).map AVal.atom, [], [], .prin 0, none⟩ =
          C48.evalQC q (C43.progS σ.F K.VK) (C43.P2.obsParams (argVals s)) :=
        (E5 H).evalQ q _ (C43.P2.obsParams (argVals s))
      rw [e1, e2]
      omega

/-- C-4.12's event list, as inside `coopRecordsE` and `obsSpaceRecsE`. -/
def ZE (R : RefModel) (K : C45Cost.CoopT) (cw : Nat) (ρ : SRun) :
    List ((C43.State C43.Formula C43.Query × SStep) × (Nat × (StepCharge × Nat))) :=
  let ρh := C412.CostE.inducedE K K.σ₀ ρ
  let w := wRep R ρh
  let sts := C412.CostE.coopStatesE K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (C412.CostE.coopStepE K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  (sts.zip ρ).zip (nH.zip (rs.zip nR))

theorem coopRecords5_up (R : RefModel) (cw : Nat) (ρ : SRun) :
    coopRecords5 H R (upK H K aS lab) cw ρ = (ZE R K cw ρ).map (fun z =>
      rec5 H (upK H K aS lab) (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) (((E5 H).stUp z.1.1, z.1.2), z.2)) := by
  have h0 : (upK H K aS lab).σ₀ = (E5 H).stUp K.σ₀ := rfl
  have ha : (upK H K aS lab).aSize = aS := rfl
  have e1 : ((fun e : State Formula Query × SStep => aS (coopStep5 H (upK H K aS lab) e.1 e.2).1) ∘
      Prod.map (E5 H).stUp id) = (fun e => K.aSize (C412.CostE.coopStepE K e.1 e.2).1) := by
    funext e
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, coopStep5_up hU, hU.as]
  unfold coopRecords5 ZE
  rw [h0, coopStates5_up hU, induced5_up hU, ha, hU.as]
  dsimp only
  rw [List.zip_map_left, List.map_map, e1, List.zip_map_left, List.map_map]
  rfl

/-- **RC-22 (a-coop) transfer**: C-4.12's coop check with corrected charges and the observer
`space_H` (`gradeCoopSE`) implies C-5's (`gradeCoop5`, Δ7 allowance) for every `c ≥ 1`. -/
theorem gradeCoop5_of_SE {R : RefModel} {cw c : Nat} {g : Nat → Nat} {ρ : SRun} (hc : 1 ≤ c)
    (h : C412.CostE.gradeCoopSE R K cw c g ρ = true) :
    gradeCoop5 H R (upK H K aS lab) cw c g ρ = true := by
  simp only [C412.CostE.gradeCoopSE, C412.CostE.gradeCoopE, C412.CostE.gradeObsSpaceE, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hrec⟩, hsp⟩ := h
  have h0 : (upK H K aS lab).σ₀ = (E5 H).stUp K.σ₀ := rfl
  unfold gradeCoop5
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨by rw [h0, induced5_up hU]; exact hlen, ?_⟩
  intro e he
  rw [coopRecords5_up hU] at he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  have h1 := hrec _ (List.mem_map_of_mem (f := fun e =>
    let c := C412.CostE.evChargesE K (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) e.1.1 e.1.2
    (⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, e.2.2.1, min e.2.1 e.2.2.2⟩ : C45Cost.EvRec)) hz)
  have h2 := hsp _ (List.mem_map_of_mem (f := fun e =>
    ((K.tau e.1.2.op).isNone,
      C45Cost.spaceH (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) K.VK (C412.CostE.coopStepE K e.1.1 e.1.2).1.F,
      e.2.2.1, min e.2.1 e.2.2.2)) hz)
  obtain ⟨eh, eca, eobs⟩ := evCharges5_up hU (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) z.1.1 z.1.2
  unfold rec5 recOK5
  simp only [eh, eca, eobs, coopStep5_up hU, Emb.stUp_F, spaceH5_up]
  simp only at h1 h2
  simp only [upK]
  have hca := Nat.le_mul_of_pos_left
    (C412.CostE.evChargesE K (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) z.fst.fst z.fst.snd).2.2 hc
  by_cases hb : (K.tau z.1.2.op).isNone = true
  · simp only [hb, ↓reduceIte, decide_eq_true_eq, Bool.not_true, Bool.false_or] at h1 h2 ⊢
    exact ⟨Nat.add_le_add h1 hca, h2⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, decide_eq_true_eq] at h1 ⊢
    exact ⟨Nat.le_add_right_of_le h1.1, h1.2⟩

end Tr

end Up

end Quintessence.C5.Coop
