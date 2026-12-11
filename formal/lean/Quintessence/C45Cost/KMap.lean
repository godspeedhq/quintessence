import Quintessence.C45Cost.RHash
import Quintessence.C44.Accommodation.KMapInvoke

/-!
# FS-12.9 χ = coop host runs, and `K_map` against `R_hash` (MC-T22(a), F-016)

Status: **Definition + machine-checked concrete runs.**

* `CoopT`: the data of a template that the coop cost check reads (C-12.9-COOP for
  templates whose `rz` maps every admitted honest invocation of `τ(o)` to `(o, ā)`,
  which holds for `K_map`, `K_blob`, `K_junk`, `K_slowfail`): the installed state
  `σ₀`, `τ`, the observer queries and decoders, `W_K`, `V_K`, `α`'s size, and the
  label test `⋃_ℓ λ_o(ℓ) ∪ Λ_w`.
* `coopStates`: the host run of FS-12.12 without the driver commit (S_KV has no
  entity, so `m = 0` and the driver commit is `register([])`, which changes no
  charge); `induced`: FS-12.12's `ρ̂` (admitted steps, failed honest steps whose
  label is listed, observer calls).
* `gradeCoop R K cw c g ρ`: **every** honest event of the coop run of `ρ`
  satisfies FS-12.9 (μ = wc), with `w := wRep R ρ̂` (the D1 repair),
  `w_H := c_w·w`, `n_{t̂} := min(n^H, n^R)` (FS-12.4).
* `KMapT`: `K_map` instantiated at the allocator choice `[7, 8, 9, 10]`
  (`Acc.σ0 7 8 9 10`, the state `Acc.script_run` gives for that choice).
-/

set_option maxRecDepth 100000

namespace Quintessence.C45Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc (σ0 qGetM qKeysM)

/-- Cost-relevant template data for χ = coop. -/
structure CoopT where
  σ₀ : St
  p : Nat
  tau : Nat → Option Nat
  obsQ : Nat → Option (Query × Dec)
  WK : St → Nat → List Val → List (Nat × List Val)
  VK : List Nat
  aSize : St → Nat
  /-- the failure label is in `⋃_ℓ λ_o(ℓ) ∪ Λ_w` -/
  labelIn : Nat → Res Formula Query → Bool

def argVals (s : SStep) : List Val := s.args.filterMap (fun a => match a with | .val v => some v | _ => none)

def zf0 : Nat × List Val → Nat := fun _ => 0

/-- One coop event: the host state after it, whether it realises an induced step. -/
def coopStep (K : CoopT) (σ : St) (s : SStep) : St × Bool :=
  match K.tau s.op with
  | some o =>
    match invoke L0 σ K.p o (argVals s) (K.WK σ s.op (argVals s)) zf0 with
    | .ok σ' _ _ => (σ', true)
    | r => (σ, K.labelIn s.op r)
  | none => (σ, (K.obsQ s.op).isSome)

/-- The pre-states of the honest events of the coop run of `ρ`. -/
def coopStates (K : CoopT) : St → SRun → List St
  | _, [] => []
  | σ, s :: ρ => σ :: coopStates K (coopStep K σ s).1 ρ

/-- **FS-12.12 `ρ̂`** of the coop run. -/
def induced (K : CoopT) : St → SRun → SRun
  | _, [] => []
  | σ, s :: ρ => (if (coopStep K σ s).2 then [s] else []) ++ induced K (coopStep K σ s).1 ρ

/-- One honest event, at word size `u`: (charges, observer charge, `cells_u(ā)`, `n^H`). -/
def evCharges (K : CoopT) (u : Nat) (σ : St) (s : SStep) : HCharge × Nat × Nat :=
  let a := argVals s
  match K.tau s.op with
  | some o =>
    let w := K.WK σ s.op a
    (⟨workH u false σ K.p o a w zf0, wbitsH u σ K.p o a w zf0, spaceH u K.VK (coopStep K σ s).1.F,
      witH u w⟩, 0, cellsT u a)
  | none =>
    match K.obsQ s.op with
    | some (q, d) => (⟨0, 0, 0, 0⟩, obsH u q d (progS σ.F K.VK) (obsParams a), cellsT u a)
    | none => (⟨0, 0, 0, 0⟩, 0, 0)

def prefMax : Nat → List Nat → List Nat
  | _, [] => []
  | m, x :: xs => max m x :: prefMax (max m x) xs

/-- The per-event record of a coop run: charges, `R`'s charges at `t̂`, and `n_{t̂}`. -/
structure EvRec where
  isObs : Bool
  h : HCharge
  obs : Nat
  ca : Nat
  r : StepCharge
  n : Nat
  deriving DecidableEq, Repr

def coopRecords (R : RefModel) (K : CoopT) (cw : Nat) (ρ : SRun) : List EvRec :=
  let ρh := induced K K.σ₀ ρ
  let w := wRep R ρh
  let u := wH cw w
  let sts := coopStates K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStep K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  -- every event of a K_map/K_blob coop run realises an induced step, so indexes agree
  ((sts.zip ρ).zip (nH.zip (rs.zip nR))).map fun e =>
    let c := evCharges K u e.1.1 e.1.2
    ⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, e.2.2.1, min e.2.1 e.2.2.2⟩

/-- **FS-12.9 (μ = wc, χ = coop) on the coop run of `ρ`**, as a decidable check. -/
def gradeCoop (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (induced K K.σ₀ ρ).length == ρ.length &&
  (coopRecords R K cw ρ).all fun e =>
    if e.isObs then decide (e.obs ≤ c * g e.n * (e.r.time + 1))
    else decide (e.h.work ≤ c * g e.n * (e.r.time + 1) ∧ e.h.wbits ≤ c * g e.n * (e.r.wlive + 1) ∧
      e.h.space ≤ c * g e.n * (e.r.space + e.n + 1) ∧ e.h.wit ≤ c * (e.ca + e.r.wlive + 1))

theorem gradeCoop_sound {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop R K cw c g ρ = true) :
    ∀ e ∈ coopRecords R K cw ρ, if e.isObs then WCObs c g e.n e.obs e.r else WCInv c g e.n e.ca e.h e.r := by
  intro e he
  simp only [gradeCoop, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 e he
  unfold WCObs WCInv
  split <;> simp_all

/-! ## `K_map` -/

def kvSizeF (F : List FactL) (m : Nat) : Nat :=
  ((dedup (rows F m)).map (fun t => 1 + (t.map (cellsV 64)).sum)).sum

/-- `K_map` at the allocator choice `[7, 8, 9, 10]`: `put ↦ 8`, `remove ↦ 9`,
`get ↦ Q_get`, `keys ↦ Q_keys` (decoder `proj`), `W_K ≡ ∅`, `V_K = {7}`,
`λ_remove(absent) = {fail("absent")}`, `Λ_w = {malformed}`. -/
def KMapT : CoopT where
  σ₀ := σ0 7 8 9 10
  p := 2
  tau := fun o => if o = 0 then some 8 else if o = 1 then some 9 else none
  obsQ := fun o => if o = 2 then some (qGetM 7, .proj 0) else if o = 3 then some (qKeysM 7, .proj 0) else none
  WK := fun _ _ _ => []
  VK := [7]
  aSize := fun σ => kvSizeF σ.F 7
  labelIn := fun o r => match r with
    | .fail l => decide (o = 1 ∧ l = KMapRun.absentL)
    | .malformed => true
    | _ => false

def sv (s : Str) : SArg := .val (.str s)
def putS (k v : Str) : SStep := ⟨0, [sv k, sv v]⟩
def remS (k : Str) : SStep := ⟨1, [sv k]⟩
def getS (k : Str) : SStep := ⟨2, [sv k]⟩
def keysS : SStep := ⟨3, []⟩

/-- A run exercising every operation and observer, including a failed `remove`
and an overwrite. -/
def ρ1 : SRun :=
  [putS [97] [120], putS [98, 98] [121, 121, 121, 121], putS [97] [122, 122], remS [99], remS [97],
   getS [98, 98], keysS, putS [99] [118]]

/-- **MC-T22(a) on `ρ₁` [MC]**: every honest event of the coop run of `ρ₁` (puts, an
overwrite, a failed and a successful `remove`, `get`, `keys`) satisfies the five
FS-12.9 inequalities with `g ≡ 1`, `c_w = 1`, `c = 12`. -/
theorem kmap_grade_ρ1 : gradeCoop RHash KMapT 1 12 (fun _ => 1) ρ1 = true := by decide

/-- The exact per-event host charges `(work, wbits, space, wit)` on `ρ₁` (at
`w = wRep = 11`), against `R_hash`'s `time` (see F-016 §5). -/
theorem kmap_work_ρ1 :
    (coopRecords RHash KMapT 1 ρ1).map (fun e => (e.h.work, e.obs, e.r.time)) =
      [(30, 0, 3), (41, 0, 6), (42, 0, 4), (6, 0, 2), (25, 0, 4), (0, 11, 6), (0, 8, 3), (30, 0, 3)] := by
  decide

end Quintessence.C45Cost
