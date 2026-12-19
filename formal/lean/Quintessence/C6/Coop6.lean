import Quintessence.C6.Core6
import Quintessence.C5.Coop5KMap

/-!
# C-6 M6-5 (1/2): FS-12.6/FS-12.9 on Core6 — host charges over `invoke (L6 H E₆)` and the coop grade

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3; Δ-A1 "read E₅ as E₆
everywhere", FS-12.6; FS-12.9 as C-5.6, A6-w unchanged: draft 3 moved draft 2's Δ-K9 `wout_R` to the
ledger), §3.3 RC-22, model plan M6-5. C-5 originals: `C5/Coop5.lean`,
`C5/Coop5KMap.lean`.

* `Mor.Tof_up` … `Mor.VOf_up` — FS-7's step functions are natural under every core morphism.
* **Core6's charges** (`L6K H = L6 H E₆^{64}`, charged at `u = w_H` by `costU6 u H`/`costQU6 u H`):
  `workH6`, `wbitsH6`, `spaceH6`, `obsH6`; the coop run `CoopT6`, `coopStep6`, `induced6`,
  `coopRecords6` (records of C-5's type `EvRec5`); **`gradeCoop6`** — FS-12.9 (μ = wc, χ = coop) with
  C-5.6 Δ7's additive allowance, A6-w and M8-4's observer `space_H` (C-5's per-record check `recOK5`).
* Transfer C-5 → Core6 through `mor56`: `workH6_up`, `wbitsH6_up`, `spaceH6_up`, `evCharges6_up`
  (**equal**, every `u`, ν, `Rel` arguments included), `coopRecords6_up` (the record lists are
  equal), **`gradeCoop6_up`**: `gradeCoop6 (upK6 K) = gradeCoop5 K`.
* Consumers: `Coop6KMap.lean` (`kmap_grade_coop6`, `slowfail_grade_false6`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct dedup cellsT cellsV SELF)
open Quintessence.C5

/-! ## FS-7's step functions under a core morphism -/

namespace Mor
variable {Fm Qm Fm' Qm' : Type} [DecidableEq Fm] [DecidableEq Qm] [DecidableEq Fm'] [DecidableEq Qm']
  {L : Logic5 Fm Qm} {L' : Logic5 Fm' Qm'} (e : Mor L L')
  (code : Code Fm Qm) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat) (F : List (Fact Fm Qm))

theorem Tof_up : Tof L' (e.codeUp code) p args w (F.map e.factUp) = Tof L code p args w F := by
  unfold Tof; rw [codeUp_Rd, e.progS_up, e.mintReqs_up]

theorem Zof_up : Zof L' (e.codeUp code) p args w zf (F.map e.factUp) = Zof L code p args w zf F := by
  unfold Zof; rw [e.Tof_up]

theorem zsOf_up : zsOf L' (e.codeUp code) p args w zf (F.map e.factUp) = zsOf L code p args w zf F := by
  unfold zsOf; rw [e.Zof_up]

theorem P1of_up : P1of L' (e.codeUp code) p args w zf (F.map e.factUp) = P1of L code p args w zf F := by
  unfold P1of; rw [e.Zof_up]

theorem delOf_up : delOf L' (e.codeUp code) p args w zf (F.map e.factUp) = (delOf L code p args w zf F).map e.factUp := by
  unfold delOf; rw [codeUp_Rd, e.progS_up, e.P1of_up, codeUp_Dl, e.deltaFacts_up]

theorem insOf_up : insOf L' (e.codeUp code) p args w zf (F.map e.factUp) = (insOf L code p args w zf F).map e.factUp := by
  unfold insOf; rw [codeUp_Rd, e.progS_up, e.P1of_up, codeUp_In, e.deltaFacts_up]

theorem FpOf_up : FpOf L' (e.codeUp code) p args w zf (F.map e.factUp) = (FpOf L code p args w zf F).map e.factUp := by
  unfold FpOf; rw [e.delOf_up, e.insOf_up, e.applyΔ_up]

theorem dmOf_up : dmOf L' (e.codeUp code) p args w zf (F.map e.factUp) = (dmOf L code p args w zf F).map e.factUp := by
  unfold dmOf; rw [e.FpOf_up, filter_notMem_map e.factUp_inj]

theorem dpOf_up : dpOf L' (e.codeUp code) p args w zf (F.map e.factUp) = (dpOf L code p args w zf F).map e.factUp := by
  unfold dpOf; rw [e.FpOf_up, filter_notMem_map e.factUp_inj]

theorem HOf_up : HOf L' (e.codeUp code) p o args w zf (F.map e.factUp) = HOf L code p o args w zf F := by
  unfold HOf
  rw [e.dmOf_up, e.dpOf_up, ← List.map_append, List.map_map, e.head_up_fun]
  simp only [e.sealedBy_up]

theorem IOf_up : IOf L' (e.codeUp code) p args w zf (F.map e.factUp) = IOf L code p args w zf F := by
  unfold IOf
  rw [e.dpOf_up, List.flatMap_map, e.zsOf_up, codeUp_Rd, e.liveRd_up]
  simp only [e.vals_up]

theorem BOf_up : BOf L' (e.codeUp code) p o args w zf (F.map e.factUp) = BOf L code p o args w zf F := by
  unfold BOf; rw [e.FpOf_up, e.dmOf_up, e.dpOf_up, e.vetoB_up]

theorem VOf_up : VOf L' (e.codeUp code) p o args w zf (F.map e.factUp) = VOf L code p o args w zf F := by
  unfold VOf; rw [e.FpOf_up, e.dmOf_up, e.dpOf_up, e.vetoV_up]

end Mor

namespace Coop

open Quintessence.C45Cost (SStep SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0 wCellsU witH)
open Quintessence.C5.Coop

/-- Core6's logic: L₆ with the fuel cost E₆^{64}. -/
abbrev L6K (H : Str → Str) : Logic5 Formula6 Query6 := L6 H (cost6 H)

abbrev M6 (H : Str → Str) : Mor (KM.LK H) (L6K H) := mor56 H

/-! ## FS-12.6 host charges on Core6 -/

def cellsF6 (u : Nat) : Fact Formula6 Query6 → Nat
  | .user _ vs => cellsT u vs
  | _ => 0

def arityF6 : Fact Formula6 Query6 → Nat
  | .user _ vs => vs.length
  | _ => 0

def guardsRun6 (L : Logic5 Formula6 Query6) : List (Str × Formula6) → Struct → Params → List Formula6
  | [], _, _ => []
  | (_, g) :: G', S, P => if L.eval g S P then g :: guardsRun6 L G' S P else [g]

def usedE6 (code : Code Formula6 Query6) (E : List (Nat × Query6)) : List (Nat × Query6) :=
  E.filter (fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd))

section Charges
variable (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula6 Query6) (p o : Nat) (args : List AVal)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

def deltaOf6 (code : Code Formula6 Query6) : List (Fact Formula6 Query6) :=
  dedup (dmOf (L6K H) code p args w zf σ.F ++ dpOf (L6K H) code p args w zf σ.F)

/-- **FS-12.6 `work_H` on Core6** (`L6 H E₆`, charged at `u` with `costU6 u`, `costQU6 u`). -/
def workH6 : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  let s24 := inAllow u args + wCellsU u w + (dedup code.Rd).length
  if !wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then s24 else
  let S := progS σ.F code.Rd
  let P0 := P0of p args w
  let s5 := ((guardsRun6 (L6K H) code.G S P0).map (fun g => costU6 u H g S P0)).sum
  match firstFail (L6K H) code.G S P0 with
  | some _ => s24 + s5
  | none =>
  let s6 := (code.N.map (fun q => costQU6 u H q S P0)).sum + (Zof (L6K H) code p args w zf σ.F).length
  if !admissible (L6K H) σ (litsI o args w) (zsOf (L6K H) code p args w zf σ.F) then s24 + s5 + s6 else
  let P1 := P1of (L6K H) code p args w zf σ.F
  let Δ := deltaOf6 H σ p args w zf code
  let s7 := ((usedE6 code code.Dl ++ usedE6 code code.In).map (fun e => costQU6 u H e.2 S P1)).sum +
    (Δ.map (cellsF6 u)).sum
  if HOf (L6K H) code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  if IOf (L6K H) code p args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  let F' := FpOf (L6K H) code p args w zf σ.F
  let dm := dmOf (L6K H) code p args w zf σ.F
  let dp := dpOf (L6K H) code p args w zf σ.F
  let s9 := (((trig (L6K H) σ.F dm dp).filter (fun e => !utv || decide (e.2.1 = SELF))).map
    (fun e => costU6 u H e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum
  if BOf (L6K H) code p o args w zf σ.F ≠ [] ∨ VOf (L6K H) code p o args w zf σ.F ≠ [] then
    s24 + s5 + s6 + s7 + s9 else
  let s10 := (code.Out.map (fun q => costQU6 u H q (progS F' code.Rd) P1)).sum +
    (Δ.map (fun f => 2 ^ arityF6 f)).sum
  s24 + s5 + s6 + s7 + s9 + s10

/-- **FS-12.6 `wbits_H` on Core6** (unchanged by Δ-K9). -/
def wbitsH6 : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  match invoke (L6K H) σ p o args w zf with
  | .ok _ Z _ =>
    ((dedup (dpOf (L6K H) code p args w zf σ.F)).map (cellsF6 u)).sum +
      ((deltaOf6 H σ p args w zf code).map (fun f => 2 ^ arityF6 f)).sum + Z.length
  | _ => 0

end Charges

/-- **FS-12.6 `space_H` on Core6.** -/
def spaceH6 (u : Nat) (VK : List Nat) (F : List (Fact Formula6 Query6)) : Nat :=
  ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ VK)))).map
    (fun f => cellsF6 u f + 2 ^ arityF6 f)).sum

/-- FS-12.6 `obs_H` on Core6: `‖in(ā)‖ + costQ₆^{w_H} + dec`. -/
def obsH6 (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (args : List AVal) (dec : Nat) : Nat :=
  inAllow u args + costQU6 u H q S ⟨args, [], [], .prin 0, none⟩ + dec

/-! ## The coop run on Core6 -/

structure CoopT6 where
  σ₀ : State Formula6 Query6
  p : Nat
  tau : Nat → Option Nat
  obsQ : Nat → Option (Query6 × C43.P2.Dec)
  inp : Nat → List Val → List AVal
  WK : State Formula6 Query6 → Nat → List Val → List (Nat × List Val)
  VK : List Nat
  aSize : State Formula6 Query6 → Nat
  labelIn : Nat → Res Formula6 Query6 → Bool

section Run
variable (H : Str → Str)

def coopStep6 (K : CoopT6) (σ : State Formula6 Query6) (s : SStep) : State Formula6 Query6 × Bool :=
  match K.tau s.op with
  | some o =>
    match invoke (L6K H) σ K.p o (K.inp s.op (argVals s)) (K.WK σ s.op (argVals s)) zf0 with
    | .ok σ' _ _ => (σ', true)
    | r => (σ, K.labelIn s.op r)
  | none => (σ, (K.obsQ s.op).isSome)

def coopStates6 (K : CoopT6) : State Formula6 Query6 → SRun → List (State Formula6 Query6)
  | _, [] => []
  | σ, s :: ρ => σ :: coopStates6 K (coopStep6 H K σ s).1 ρ

def induced6 (K : CoopT6) : State Formula6 Query6 → SRun → SRun
  | _, [] => []
  | σ, s :: ρ => (if (coopStep6 H K σ s).2 then [s] else []) ++ induced6 K (coopStep6 H K σ s).1 ρ

def evCharges6 (K : CoopT6) (u : Nat) (σ : State Formula6 Query6) (s : SStep) : HCharge × Nat × Nat :=
  let a := argVals s
  match K.tau s.op with
  | some o =>
    let w := K.WK σ s.op a
    (⟨workH6 u H false σ K.p o (K.inp s.op a) w zf0, wbitsH6 u H σ K.p o (K.inp s.op a) w zf0,
      spaceH6 u K.VK (coopStep6 H K σ s).1.F, witH u w⟩, 0, inAllow u (K.inp s.op a))
  | none =>
    match K.obsQ s.op with
    | some (q, d) =>
      (⟨0, 0, 0, 0⟩,
        obsH6 u H q (progS σ.F K.VK) (K.inp s.op a)
          (d.charge u (.rel ((L6K H).evalQ q (progS σ.F K.VK) ⟨K.inp s.op a, [], [], .prin 0, none⟩))),
        inAllow u (K.inp s.op a))
    | none => (⟨0, 0, 0, 0⟩, 0, 0)

def rec6 (K : CoopT6) (u : Nat) (e : (State Formula6 Query6 × SStep) × (Nat × (StepCharge × Nat))) : EvRec5 :=
  let c := evCharges6 H K u e.1.1 e.1.2
  ⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, spaceH6 u K.VK (coopStep6 H K e.1.1 e.1.2).1.F, e.2.2.1,
    min e.2.1 e.2.2.2⟩

/-- The event list of a coop run (as inside `coopRecords5`). -/
def Z6 (R : RefModel) (K : CoopT6) (ρ : SRun) :
    List ((State Formula6 Query6 × SStep) × (Nat × (StepCharge × Nat))) :=
  let ρh := induced6 H K K.σ₀ ρ
  let w := wRep R ρh
  let sts := coopStates6 H K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStep6 H K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  (sts.zip ρ).zip (nH.zip (rs.zip nR))

def coopRecords6 (R : RefModel) (K : CoopT6) (cw : Nat) (ρ : SRun) : List EvRec5 :=
  (Z6 H R K ρ).map (rec6 H K (wH cw (wRep R (induced6 H K K.σ₀ ρ))))

/-- **FS-12.9 (μ = wc, χ = coop) on Core6**: C-5's per-record check (`recOK5`: Δ7 allowance, A6-w,
M8-4 observer `space_H`) on Core6's records. -/
def gradeCoop6 (R : RefModel) (K : CoopT6) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (induced6 H K K.σ₀ ρ).length == ρ.length && (coopRecords6 H R K cw ρ).all (recOK5 c g)

theorem gradeCoop6_sound {R : RefModel} {K : CoopT6} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop6 H R K cw c g ρ = true) :
    (induced6 H K K.σ₀ ρ).length = ρ.length ∧ ∀ e ∈ coopRecords6 H R K cw ρ,
      if e.isObs then e.obs ≤ c * g e.n * (e.r.time + 1) + c * e.ca ∧ e.osp ≤ c * g e.n * (e.r.space + e.n + 1)
      else e.h.work ≤ c * g e.n * (e.r.time + 1) + c * e.ca ∧ e.h.wbits ≤ c * g e.n * (e.r.wlive + 1) ∧
        e.h.space ≤ c * g e.n * (e.r.space + e.n + 1) ∧ e.h.wit ≤ c * (e.ca + e.r.wlive + 1) := by
  simp only [gradeCoop6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun e he => ?_⟩
  have := h.2 e he
  unfold recOK5 at this
  split <;> simp_all

end Run

/-! ## Transfer C-5 → Core6 -/

section Up
variable (H : Str → Str)

@[simp] theorem cellsF6_up (u : Nat) (f : Fact Formula Query) : cellsF6 u ((M6 H).factUp f) = cellsF5 u f := by
  cases f <;> rfl

@[simp] theorem arityF6_up (f : Fact Formula Query) : arityF6 ((M6 H).factUp f) = arityF5 f := by
  cases f <;> rfl

theorem guardsRun6_up (G : List (Str × Formula)) (S : Struct) (P : Params) :
    guardsRun6 (L6K H) (G.map (fun g => (g.1, Formula6.up g.2))) S P = (guardsRun5 (KM.LK H) G S P).map Formula6.up := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨l, φ⟩ := g
    have he : (L6K H).eval (Formula6.up φ) S P = (KM.LK H).eval φ S P := (M6 H).eval φ S P
    simp only [List.map_cons, guardsRun6, guardsRun5, he, ih]
    split <;> rfl

theorem deltaOf6_up (σ : State Formula Query) (p : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (code : Code Formula Query) :
    deltaOf6 H ((M6 H).stUp σ) p args w zf ((M6 H).codeUp code) = (deltaOf5 H σ p args w zf code).map (M6 H).factUp := by
  unfold deltaOf6 deltaOf5
  rw [Mor.stUp_F, (M6 H).dmOf_up, (M6 H).dpOf_up, ← List.map_append, C43.dedup_map (M6 H).factUp_inj]

theorem sum_cellsF6_up (u : Nat) (l : List (Fact Formula Query)) :
    ((l.map (M6 H).factUp).map (cellsF6 u)).sum = (l.map (cellsF5 u)).sum := by
  rw [List.map_map]; congr 1; apply List.map_congr_left; intro f _; exact cellsF6_up H u f

theorem sum_arity6_up (l : List (Fact Formula Query)) :
    ((l.map (M6 H).factUp).map (fun f => 2 ^ arityF6 f)).sum = (l.map (fun f => 2 ^ arityF5 f)).sum := by
  rw [List.map_map]; congr 1; apply List.map_congr_left; intro f _; simp [arityF6_up]

/-- **`work_H` on Core6 equals C-5's** on embedded states, for every argument list (atoms and `Rel`
values), every `u`, ν and allocator choice. -/
theorem workH6_up (u : Nat) (utv : Bool) (σ : State Formula Query) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    workH6 u H utv ((M6 H).stUp σ) p o args w zf = workH5 u H utv σ p o args w zf := by
  unfold workH6 workH5
  rw [Mor.stUp_F, (M6 H).findOp_up]
  cases hop : findOp σ.F o with
  | none => rfl
  | some code =>
    have hG : ∀ S P, ((guardsRun6 (L6K H) ((M6 H).codeUp code).G S P).map (fun g => costU6 u H g S P)).sum =
        ((guardsRun5 (KM.LK H) code.G S P).map (fun g => costU5 u H g S P)).sum := by
      intro S P
      have := guardsRun6_up H code.G S P
      simp only [Mor.codeUp, M6, mor56] at this ⊢
      rw [this, List.map_map]
      congr 1; apply List.map_congr_left; intro g _; exact costU6_up u H g S P
    have hF : ∀ S P, firstFail (L6K H) ((M6 H).codeUp code).G S P = firstFail (KM.LK H) code.G S P :=
      fun S P => (M6 H).firstFail_up code S P
    have hN : ∀ S P, (((M6 H).codeUp code).N.map (fun q => costQU6 u H q S P)).sum =
        (code.N.map (fun q => costQU5 u H q S P)).sum := by
      intro S P
      simp only [Mor.codeUp, M6, mor56, List.map_map]
      congr 1; apply List.map_congr_left; intro q _; exact costQU6_up u H q S P
    have hA : ∀ ls zs, admissible (L6K H) ((M6 H).stUp σ) ls zs = admissible (KM.LK H) σ ls zs :=
      fun ls zs => (M6 H).admissible_up σ ls zs
    have hU : ∀ S P, ((usedE6 ((M6 H).codeUp code) ((M6 H).codeUp code).Dl ++
        usedE6 ((M6 H).codeUp code) ((M6 H).codeUp code).In).map (fun e => costQU6 u H e.2 S P)).sum =
        ((usedE5 code code.Dl ++ usedE5 code code.In).map (fun e => costQU5 u H e.2 S P)).sum := by
      intro S P
      simp only [usedE6, usedE5, Mor.codeUp, M6, mor56, List.map_append]
      rw [List.filter_map, List.filter_map]
      simp only [List.map_map, Function.comp_def, costQU6_up]
      rfl
    have h9 : ∀ (F' dm dp : List (Fact Formula Query)) (f : Nat × Nat × Formula → Bool)
        (f6 : Nat × Nat × Formula6 → Bool), (∀ x, f6 (x.1, x.2.1, Formula6.up x.2.2) = f x) →
        (((trig (L6K H) (σ.F.map (M6 H).factUp) (dm.map (M6 H).factUp) (dp.map (M6 H).factUp)).filter f6).map
          (fun e => costU6 u H e.2.2 (conS (σ.F.map (M6 H).factUp) (F'.map (M6 H).factUp)
            (dm.map (M6 H).factUp) (dp.map (M6 H).factUp)) (conParams p o))).sum =
        (((trig (KM.LK H) σ.F dm dp).filter f).map
          (fun e => costU5 u H e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum := by
      intro F' dm dp f f6 hf
      rw [(M6 H).trig_up, (M6 H).conS_up]
      congr 1
      exact filter_map_comp _ _ _ _ _ _ hf (fun x => costU6_up u H x.2.2 _ _)
    have h10 : ∀ S P, (((M6 H).codeUp code).Out.map (fun q => costQU6 u H q S P)).sum =
        (code.Out.map (fun q => costQU5 u H q S P)).sum := by
      intro S P
      simp only [Mor.codeUp, M6, mor56, List.map_map]
      congr 1; apply List.map_congr_left; intro q _; exact costQU6_up u H q S P
    simp only [Option.map_some, (M6 H).wellShaped_up, (M6 H).tooBig_up, Mor.stUp_alloc,
      Mor.codeUp_Rd, (M6 H).progS_up, hG, hF, hN, hA, (M6 H).Zof_up, (M6 H).zsOf_up,
      (M6 H).P1of_up, hU, deltaOf6_up, sum_cellsF6_up, sum_arity6_up, (M6 H).HOf_up, (M6 H).IOf_up,
      (M6 H).BOf_up, (M6 H).VOf_up, (M6 H).FpOf_up, (M6 H).dmOf_up, (M6 H).dpOf_up, h10]
    rw [h9 _ _ _ (fun e => !utv || decide (e.2.1 = SELF)) _ (fun x => rfl)]
    split
    · rfl
    cases hff : firstFail (KM.LK H) code.G (progS σ.F code.Rd) (P0of p args w) with
    | some l => simp only [hff]
    | none =>
      simp only [hff]
      repeat' split
      all_goals first | rfl | contradiction | omega | done

/-- **`wbits_H` on Core6 equals C-5's.** -/
theorem wbitsH6_up (u : Nat) (σ : State Formula Query) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    wbitsH6 u H ((M6 H).stUp σ) p o args w zf = wbitsH5 u H σ p o args w zf := by
  unfold wbitsH6 wbitsH5
  rw [invoke_up_C56]
  rw [Mor.stUp_F, (M6 H).findOp_up]
  cases hop : findOp σ.F o with
  | none => rfl
  | some code =>
    simp only [Option.map_some]
    cases invoke (KM.LK H) σ p o args w zf with
    | ok σ' Z outs =>
      simp only [Mor.resUp, (M6 H).dpOf_up, deltaOf6_up, C43.dedup_map (M6 H).factUp_inj, sum_cellsF6_up,
        sum_arity6_up]
    | _ => rfl

/-- **`space_H` on Core6 equals C-5's.** -/
theorem spaceH6_up (u : Nat) (VK : List Nat) (F : List (Fact Formula Query)) :
    spaceH6 u VK (F.map (M6 H).factUp) = spaceH5 u VK F := by
  unfold spaceH6 spaceH5
  rw [List.filter_map]
  have hp : ((fun f : Fact Formula6 Query6 => f.isUser && decide (f.head ∈ VK)) ∘ (M6 H).factUp) =
      (fun f => f.isUser && decide (f.head ∈ VK)) := by
    funext f; simp
  rw [hp, C43.dedup_map (M6 H).factUp_inj, List.map_map]
  congr 1; apply List.map_congr_left; intro f _
  simp only [Function.comp_apply, cellsF6_up, arityF6_up]

/-- C-5's event list (as inside `coopRecords5`). -/
def Z5 (R : RefModel) (K : CoopT5) (ρ : SRun) :
    List ((State Formula Query × SStep) × (Nat × (StepCharge × Nat))) :=
  let ρh := induced5 H K K.σ₀ ρ
  let w := wRep R ρh
  let sts := coopStates5 H K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStep5 H K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  (sts.zip ρ).zip (nH.zip (rs.zip nR))

/-! ## The embedded coop template -/

/-- The Core6 coop template of a C-5 one (`W_K` read at σ₀). -/
def upK6 (K : CoopT5) (aS : State Formula6 Query6 → Nat) (lab : Nat → Res Formula6 Query6 → Bool) : CoopT6 where
  σ₀ := (M6 H).stUp K.σ₀
  p := K.p
  tau := K.tau
  obsQ := fun o => (K.obsQ o).map (fun x => (Query6.up x.1, x.2))
  inp := K.inp
  WK := fun _ o a => K.WK K.σ₀ o a
  VK := K.VK
  aSize := aS
  labelIn := lab

structure UpOK6 (K : CoopT5) (aS : State Formula6 Query6 → Nat) (lab : Nat → Res Formula6 Query6 → Bool) : Prop where
  wk : ∀ σ o a, K.WK σ o a = K.WK K.σ₀ o a
  as : ∀ σ, aS ((M6 H).stUp σ) = K.aSize σ
  lab : ∀ o r, lab o ((M6 H).resUp r) = K.labelIn o r

section Tr
variable {H} {K : CoopT5} {aS : State Formula6 Query6 → Nat} {lab : Nat → Res Formula6 Query6 → Bool}
  (hU : UpOK6 H K aS lab)
include hU

theorem coopStep6_up (σ : State Formula Query) (s : SStep) :
    coopStep6 H (upK6 H K aS lab) ((M6 H).stUp σ) s =
      ((M6 H).stUp (coopStep5 H K σ s).1, (coopStep5 H K σ s).2) := by
  unfold coopStep6 coopStep5
  simp only [upK6]
  cases K.tau s.op with
  | none => simp only [Option.isSome_map]
  | some o =>
    simp only
    rw [invoke_up_C56, ← hU.wk σ]
    cases invoke (KM.LK H) σ K.p o (K.inp s.op (argVals s)) (K.WK σ s.op (argVals s)) zf0 with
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

theorem coopStates6_up : ∀ (ρ : SRun) (σ : State Formula Query),
    coopStates6 H (upK6 H K aS lab) ((M6 H).stUp σ) ρ = (coopStates5 H K σ ρ).map (M6 H).stUp
  | [], _ => rfl
  | s :: ρ, σ => by
    simp only [coopStates6, coopStates5, coopStep6_up hU, List.map_cons, coopStates6_up ρ]

theorem induced6_up : ∀ (ρ : SRun) (σ : State Formula Query),
    induced6 H (upK6 H K aS lab) ((M6 H).stUp σ) ρ = induced5 H K σ ρ
  | [], _ => rfl
  | s :: ρ, σ => by
    simp only [induced6, induced5, coopStep6_up hU, induced6_up ρ]

/-- **Per-event charges on Core6 are C-5's**, all of them (`obs_H` included). -/
theorem evCharges6_up (u : Nat) (σ : State Formula Query) (s : SStep) :
    evCharges6 H (upK6 H K aS lab) u ((M6 H).stUp σ) s = evCharges5 H K u σ s := by
  unfold evCharges6 evCharges5
  rw [coopStep6_up hU σ s]
  simp only [upK6]
  cases ht : K.tau s.op with
  | some o =>
    simp only
    rw [hU.wk σ, workH6_up, wbitsH6_up, spaceH6_up]
  | none =>
    cases ho : K.obsQ s.op with
    | none => rfl
    | some qd =>
      obtain ⟨q, d⟩ := qd
      simp only [Option.map_some]
      unfold obsH6 obsH
      rw [(M6 H).progS_up, costQU6_up]
      have e2 : (L6K H).evalQ (Query6.up q) (progS σ.F K.VK) ⟨K.inp s.op (argVals s), [], [], .prin 0, none⟩ =
          (KM.LK H).evalQ q (progS σ.F K.VK) ⟨K.inp s.op (argVals s), [], [], .prin 0, none⟩ :=
        (M6 H).evalQ q _ _
      rw [e2]

omit hU in
theorem coopRecords5_Z (R : RefModel) (K : CoopT5) (cw : Nat) (ρ : SRun) :
    coopRecords5 H R K cw ρ = (Z5 H R K ρ).map (rec5 H K (wH cw (wRep R (induced5 H K K.σ₀ ρ)))) := rfl

theorem Z6_up (R : RefModel) (ρ : SRun) :
    Z6 H R (upK6 H K aS lab) ρ = (Z5 H R K ρ).map (fun z => (((M6 H).stUp z.1.1, z.1.2), z.2)) := by
  have h0 : (upK6 H K aS lab).σ₀ = (M6 H).stUp K.σ₀ := rfl
  have ha : (upK6 H K aS lab).aSize = aS := rfl
  have e1 : ((fun e : State Formula6 Query6 × SStep => aS (coopStep6 H (upK6 H K aS lab) e.1 e.2).1) ∘
      Prod.map (M6 H).stUp id) = (fun e => K.aSize (coopStep5 H K e.1 e.2).1) := by
    funext e
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, coopStep6_up hU, hU.as]
  unfold Z6 Z5
  rw [h0, coopStates6_up hU, induced6_up hU, ha, hU.as]
  dsimp only
  rw [List.zip_map_left, List.map_map, e1, List.zip_map_left]
  rfl

/-- **Records on Core6 are C-5's records** (equal lists). -/
theorem coopRecords6_up (R : RefModel) (cw : Nat) (ρ : SRun) :
    coopRecords6 H R (upK6 H K aS lab) cw ρ = coopRecords5 H R K cw ρ := by
  have h0 : (upK6 H K aS lab).σ₀ = (M6 H).stUp K.σ₀ := rfl
  unfold coopRecords6
  rw [coopRecords5_Z, Z6_up hU, h0, induced6_up hU, List.map_map]
  apply List.map_congr_left
  intro z _
  obtain ⟨⟨σ, s⟩, rest⟩ := z
  simp only [Function.comp_apply, rec6, rec5, evCharges6_up hU, coopStep6_up hU, Mor.stUp_F, spaceH6_up]
  rfl

/-- **Core6's coop grade is C-5's** on embedded templates. -/
theorem gradeCoop6_up {R : RefModel} {cw c : Nat} {g : Nat → Nat} {ρ : SRun} :
    gradeCoop6 H R (upK6 H K aS lab) cw c g ρ = gradeCoop5 H R K cw c g ρ := by
  have h0 : (upK6 H K aS lab).σ₀ = (M6 H).stUp K.σ₀ := rfl
  unfold gradeCoop6 gradeCoop5
  rw [coopRecords6_up hU, h0, induced6_up hU]

end Tr

end Up

end Coop

end Quintessence.C6
