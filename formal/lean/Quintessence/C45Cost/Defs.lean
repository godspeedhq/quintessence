import Quintessence.C44.Model
import Quintessence.C43.Phase2.Specs
import Quintessence.C43.Dependence

/-!
# C-4.5 FS-12: the cost apparatus on Model-C4.4 (F-016)

Status: **Definition.** A model of `foundations/candidates/C-4.5.md` FS-12.2–FS-12.6,
FS-12.9 and FS-12.12, on top of Model-C4.4's `invoke L0` (FS-7) and the C43 E₀
table (`costU`, `costQU`, FS-12.7, unchanged). Each definition quotes its clause.

Part-A rows encoded here (C-4.5 §4.0): C-12.2-RUN (`ERef`, `SArg`, `SStep`, `SRun`),
C-12.3-BITS (`bitsRun`), C-12.3-W (`TR`, `WRhoSpec`, `wRep`, `wH`), C-12.5
(`StepCharge`), C-12.1-RAM (`RefModel`, **w-indexed**, see below), C-12.6-EXEC
(`guardsRun`, the step structure of `workH`), C-12.6-WORK/WBITS/SPACE/WIT/OBS
(`workH`, `wbitsH`, `spaceH`, `witH`, `obsH`), C-12.9-WC (`WCInv`, `WCObs`).

## Forced readings (recorded in F-016 §2)

* **R-W (word size).** FS-12.3 defines `w_ρ := ⌈log₂(2 + |ρ|_bits + T_R(ρ))⌉` and
  says "R runs with `w = w_ρ`". An annotated reference's charges depend on `w`
  (§3.6 `R_hash`: `cells_w`), so `T_R(ρ)` is a function of `w` and FS-12.3 is the
  fixed-point equation `WRhoSpec`. `RefModel.exec` therefore takes `w`. (Part-A
  row C-12.1-RAM's `exec : SRun → List StepCharge` has no `w`: it cannot express
  `R_hash`.) `WordSize.lean` shows the equation can have **no** solution.
* **R-24.** "steps 2–4: `‖args‖ + ‖w‖ + |Rd|`" is charged once whenever step 2 is
  executed. `|Rd|` is the number of distinct heads of `Rd`.
* **R-Δ.** `Δ = Δ⁻ ∪ Δ⁺` as a set (`dedup`).
* **R-SP.** `space_H(t)` reads `F_t` as the state **after** event `t` (as
  `space_R(ρ̂, t̂)` is read at boundary `t̂`).
-/

set_option linter.unusedVariables false

namespace Quintessence.C45Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## FS-12.2 S-runs -/

/-- FS-12.2 entity references: `ret(t′, path)`, `init(e)`, `fresh(k)`. -/
inductive ERef where
  | ret (t : Nat) (path : List Nat)
  | init (e : Nat)
  | fresh (k : Nat)
  deriving DecidableEq, Repr

/-- An argument position: a storable value, or an entity reference. -/
inductive SArg where
  | val (v : Val)
  | ent (r : ERef)
  deriving DecidableEq, Repr

/-- One step `(o_t, ā_t)` of an S-run (`op` indexes operations and observers). -/
structure SStep where
  op : Nat
  args : List SArg
  deriving DecidableEq, Repr

/-- "An **S-run** is a finite sequence `ρ = (o₁, ā₁), …, (o_k, ā_k)`". -/
abbrev SRun := List SStep

/-! ## FS-12.3 `|ρ|_bits` -/

/-- "`c(v) := cells₆₄(v)` for a value; `c(ret(t′, path)) := 2 + |path|`;
`c(init(e)) := 1`; `c(fresh(k)) := 1`." -/
def cArg : SArg → Nat
  | .val v => cellsV 64 v
  | .ent (.ret _ path) => 2 + path.length
  | .ent (.init _) => 1
  | .ent (.fresh _) => 1

def stepBits (s : SStep) : Nat := 2 + (s.args.map cArg).sum

/-- "**`|ρ|_bits := 64·Σ_t (2 + Σ_{a ∈ ā_t} c(a))`**". -/
def bitsRun (ρ : SRun) : Nat := 64 * (ρ.map stepBits).sum

/-! ## FS-12.1 / FS-12.5 annotated references -/

/-- FS-12.5 per-step reference charges, plus the `abs_R`-size (FS-12.4 `n^R`). -/
structure StepCharge where
  time : Nat
  wlive : Nat
  space : Nat
  absSize : Nat
  deriving DecidableEq, Repr

/-- FS-12.1 "An *annotated reference* for S is a deterministic function that maps
each S-run to an S-execution, with exact per-step values `time_R`, `wlive_R`,
`space_R` and `abs_R`-sizes". Indexed by the word size `w` (reading R-W). -/
structure RefModel where
  exec : Nat → SRun → List StepCharge

/-- "`T_R(ρ) := Σ_t time_R(ρ, t)`", at word size `w`. -/
def TR (R : RefModel) (ρ : SRun) (w : Nat) : Nat := ((R.exec w ρ).map StepCharge.time).sum

/-- The quantity under the logarithm, `2 + |ρ|_bits + T_R(ρ)`, at word size `w`. -/
def Xw (R : RefModel) (ρ : SRun) (w : Nat) : Nat := 2 + bitsRun ρ + TR R ρ w

/-- **FS-12.3 as written**: "`w_ρ := ⌈log₂(2 + |ρ|_bits + T_R(ρ))⌉` … R runs with
`w = w_ρ`". A word size `w` satisfies the clause iff it is a fixed point. -/
def WRhoSpec (R : RefModel) (ρ : SRun) (w : Nat) : Prop := w = clog2 (Xw R ρ w)

/-- Bounded search for the first `w ≥ start` with `p w` (fuel `n`). -/
def firstFrom (p : Nat → Bool) : Nat → Nat → Nat
  | 0, w => w
  | n + 1, w => if p w then w else firstFrom p n (w + 1)

/-- "`2 + |ρ|_bits + T_R(ρ) ≤ 2^w`" at word size `w`. -/
def fitsW (R : RefModel) (ρ : SRun) (w : Nat) : Bool := decide (Xw R ρ w ≤ 2 ^ w)

/-- **Repair (F-016 D1)**: `w_ρ := the least w ≥ 1 with 2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`. -/
def wRep (R : RefModel) (ρ : SRun) : Nat := firstFrom (fitsW R ρ) (Xw R ρ 1) 1

/-- "The host's word size is `w_H := c_w·w_ρ`". -/
def wH (cw w : Nat) : Nat := cw * w

/-- A reference whose total time does not increase with the word size. -/
def Antitone (R : RefModel) : Prop := ∀ ρ w w', 1 ≤ w → w ≤ w' → TR R ρ w' ≤ TR R ρ w

/-! ## FS-12.6 host charges at an honest event (in `u = w_H` cells) -/

/-- `cells_u` of a fact `h(v̄)` is `cells_u(v̄)` (FS-1.4); only user facts occur in
an invocation's `Δ`. -/
def cellsF (u : Nat) : FactL → Nat
  | .user _ vs => cellsT u vs
  | _ => 0

def arityF : FactL → Nat
  | .user _ vs => vs.length
  | _ => 0

/-- "`‖w‖_{w_H} := Σ_{(j, t̄) ∈ w} cells_{w_H}(t̄)`" (the witness as a set). -/
def wCellsU (u : Nat) (w : List (Nat × List Val)) : Nat := ((dedup w).map (fun e => cellsT u e.2)).sum

/-- "Step 5 evaluates guards in order, up to and including the first false one." -/
def guardsRun (G : List (Str × Formula)) (S : Struct) (P : Params) : List Formula :=
  match G with
  | [] => []
  | (_, g) :: G' => if eval g S P then g :: guardsRun G' S P else [g]

/-- The delta entries step 7 uses: "Entries whose head is not in `W ∩ Rd` are ignored". -/
def usedE (code : Code Formula Query) (E : List (Nat × Query)) : List (Nat × Query) :=
  E.filter (fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd))

section Charges
variable (u : Nat) (utv : Bool) (σ : St) (p o : Nat) (args : List Val)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

/-- `Δ` as a set. -/
def deltaOf (code : Code Formula Query) : List FactL :=
  dedup (dmOf code p args w zf σ.F ++ dpOf code p args w zf σ.F)

/-- **`work_H(t)`**: "the sum over the executed steps of: steps 2–4:
`‖args‖_{w_H} + ‖w‖_{w_H} + |Rd|`; step 5: `E₀^{w_H}` of each guard evaluated;
step 6: `costQ^{w_H}` of each invention query, plus `|Z|`; step 7: `costQ^{w_H}` of
each delta query used, plus `Σ_{f ∈ Δ} cells_{w_H}(f)`; step 9: `E₀^{w_H}` of each
member of `𝒢`, except members under grants when `ν = up-to-veto`; step 10, on
success only: `costQ^{w_H}` of each output query, plus `Σ_{f ∈ Δ} 2^{arity(f)}`."
`utv = true` is `ν = up-to-veto`. -/
def workH : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  let s24 := cellsT u args + wCellsU u w + (dedup code.Rd).length
  if !wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then s24 else
  let S := progS σ.F code.Rd
  let P0 := P0of p args w
  let s5 := ((guardsRun code.G S P0).map (fun g => costU u g S P0)).sum
  match firstFail L0 code.G S P0 with
  | some _ => s24 + s5
  | none =>
  let s6 := (code.N.map (fun q => costQU u q S P0)).sum + (Zof code p args w zf σ.F).length
  if !admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) then s24 + s5 + s6 else
  let P1 := P1of code p args w zf σ.F
  let Δ := deltaOf σ p args w zf code
  let s7 := ((usedE code code.Dl ++ usedE code code.In).map (fun e => costQU u e.2 S P1)).sum +
    (Δ.map (cellsF u)).sum
  if HOf code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  if IOf code p args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 else
  let F' := FpOf code p args w zf σ.F
  let dm := dmOf code p args w zf σ.F
  let dp := dpOf code p args w zf σ.F
  let s9 := (((trig L0 σ.F dm dp).filter (fun e => !utv || decide (e.2.1 = SELF))).map
    (fun e => costU u e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum
  if BOf code p o args w zf σ.F ≠ [] ∨ VOf code p o args w zf σ.F ≠ [] then s24 + s5 + s6 + s7 + s9 else
  let s10 := (code.Out.map (fun q => costQU u q (progS F' code.Rd) P1)).sum +
    (Δ.map (fun f => 2 ^ arityF f)).sum
  s24 + s5 + s6 + s7 + s9 + s10

/-- **`wbits_H(t)`** "`:= Σ_{f ∈ Δ⁺} cells_{w_H}(f) + Σ_{f ∈ Δ} 2^{arity(f)} + |Z|` on
success, and `0` on failure." -/
def wbitsH : Nat :=
  match findOp σ.F o with
  | none => 0
  | some code =>
  match invoke L0 σ p o args w zf with
  | .ok _ Z _ =>
    ((dedup (dpOf code p args w zf σ.F)).map (cellsF u)).sum +
      ((deltaOf σ p args w zf code).map (fun f => 2 ^ arityF f)).sum + Z.length
  | _ => 0

/-- **`wit_H(t)`** "`:= Σ_{(j, t̄) ∈ w} cells_{w_H}(t̄)`". -/
def witH : Nat := wCellsU u w

end Charges

/-- **`space_H(t)`** "`:= Σ_{f ∈ F_t|V_K} (cells_{w_H}(f) + 2^{arity(f)})`". -/
def spaceH (u : Nat) (VK : List Nat) (F : List FactL) : Nat :=
  ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ VK)))).map
    (fun f => cellsF u f + 2 ^ arityF f)).sum

/-- **`obs_H(q, t)`** "`:= costQ^{w_H}(Q_q) +` the charge of `dec_q`". -/
def obsH (u : Nat) (q : Query) (d : Dec) (S : Struct) (P : Params) : Nat :=
  costQU u q S P + d.charge u (.rel (evalQ q S P))

/-! ## FS-12.9 worst-case inequalities -/

/-- The host charges of one honest invocation. -/
structure HCharge where
  work : Nat
  wbits : Nat
  space : Nat
  wit : Nat
  deriving DecidableEq, Repr

/-- **FS-12.9 (μ = wc), one honest invocation**: "`work_H(t) ≤ c·g(n)·(time_R + 1)`;
`wbits_H(t) ≤ c·g(n)·(wlive_R + 1)`; `space_H(t) ≤ c·g(n)·(space_R + n + 1)`;
**A6-w:** `wit_H(t) ≤ c·(cells_{w_H}(ā_t) + wlive_R + 1)`". `ca` is `cells_{w_H}(ā_t)`. -/
def WCInv (c : Nat) (g : Nat → Nat) (n ca : Nat) (h : HCharge) (r : StepCharge) : Prop :=
  h.work ≤ c * g n * (r.time + 1) ∧ h.wbits ≤ c * g n * (r.wlive + 1) ∧
  h.space ≤ c * g n * (r.space + n + 1) ∧ h.wit ≤ c * (ca + r.wlive + 1)

/-- **A6-w** alone. -/
def A6w (c ca : Nat) (h : HCharge) (r : StepCharge) : Prop := h.wit ≤ c * (ca + r.wlive + 1)

/-- **FS-12.9 (μ = wc), one honest observer call**: "`obs_H(q, t) ≤ c·g(n)·(time_R + 1)`". -/
def WCObs (c : Nat) (g : Nat → Nat) (n obs : Nat) (r : StepCharge) : Prop :=
  obs ≤ c * g n * (r.time + 1)

/-! ## `clog2` and the search, basic lemmas -/

theorem clog2_le_iff {x k : Nat} : clog2 x ≤ k ↔ x ≤ 2 ^ k := by
  unfold clog2
  by_cases hx : x ≤ 1
  · simp only [hx, ite_true, Nat.zero_le, true_iff]
    exact Nat.le_trans hx (Nat.one_le_two_pow)
  · simp only [hx, ite_false]
    have h0 : x - 1 ≠ 0 := by omega
    rw [Nat.add_one_le_iff, Nat.log2_lt h0]
    omega

theorem clog2_mono {x y : Nat} (h : x ≤ y) : clog2 x ≤ clog2 y :=
  clog2_le_iff.2 (Nat.le_trans h (clog2_le_iff.1 (Nat.le_refl _)))

theorem firstFrom_spec (p : Nat → Bool) :
    ∀ (n s : Nat), (∃ v, s ≤ v ∧ v ≤ s + n ∧ p v = true) →
      p (firstFrom p n s) = true ∧ s ≤ firstFrom p n s ∧ ∀ v, s ≤ v → v < firstFrom p n s → p v = false
  | 0, s, ⟨v, h1, h2, hv⟩ => by
    have : v = s := by omega
    subst this
    exact ⟨hv, Nat.le_refl _, fun v' a b => by simp [firstFrom] at b; omega⟩
  | n + 1, s, ⟨v, h1, h2, hv⟩ => by
    unfold firstFrom
    by_cases hs : p s = true
    · rw [if_pos hs]
      exact ⟨hs, Nat.le_refl _, fun v' a b => by omega⟩
    · rw [if_neg hs]
      have hne : v ≠ s := fun e => hs (e ▸ hv)
      obtain ⟨a, b, c⟩ := firstFrom_spec p n (s + 1) ⟨v, by omega, by omega, hv⟩
      refine ⟨a, by omega, fun v' hv1 hv2 => ?_⟩
      by_cases e : v' = s
      · subst e; simpa using hs
      · exact c v' (by omega) hv2

/-- **The repaired word size is well defined for every antitone reference**: it is
the least `w ≥ 1` with `2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`. -/
theorem wRep_spec (R : RefModel) (hR : Antitone R) (ρ : SRun) :
    1 ≤ wRep R ρ ∧ Xw R ρ (wRep R ρ) ≤ 2 ^ wRep R ρ ∧
      ∀ v, 1 ≤ v → v < wRep R ρ → ¬ Xw R ρ v ≤ 2 ^ v := by
  have hex : ∃ v, 1 ≤ v ∧ v ≤ 1 + Xw R ρ 1 ∧ fitsW R ρ v = true := by
    refine ⟨Xw R ρ 1, by unfold Xw; omega, by omega, ?_⟩
    unfold fitsW
    simp only [decide_eq_true_eq]
    have h1 : TR R ρ (Xw R ρ 1) ≤ TR R ρ 1 := hR ρ 1 _ (Nat.le_refl _) (by unfold Xw; omega)
    have h2 : Xw R ρ 1 < 2 ^ Xw R ρ 1 := Nat.lt_two_pow_self
    unfold Xw at *
    omega
  obtain ⟨a, b, c⟩ := firstFrom_spec (fitsW R ρ) (Xw R ρ 1) 1 hex
  unfold wRep
  refine ⟨b, by simpa [fitsW] using a, fun v hv1 hv2 => ?_⟩
  have := c v hv1 hv2
  simpa [fitsW] using this

/-- If FS-12.3's fixed point exists for an antitone reference, it is unique: the
defect D1 is one of **existence**. -/
theorem wRhoSpec_unique (R : RefModel) (hR : Antitone R) (ρ : SRun) {w w' : Nat}
    (h : WRhoSpec R ρ w) (h' : WRhoSpec R ρ w') : w = w' := by
  unfold WRhoSpec at h h'
  have pos : ∀ v, v = clog2 (Xw R ρ v) → 1 ≤ v := by
    intro v hv
    have : 2 ≤ Xw R ρ v := by unfold Xw; omega
    have : ¬ clog2 (Xw R ρ v) ≤ 0 := by rw [clog2_le_iff]; simp; omega
    omega
  have p1 := pos w h
  have p2 := pos w' h'
  rcases Nat.lt_trichotomy w w' with hl | he | hg
  · have m : Xw R ρ w' ≤ Xw R ρ w := by
      have := hR ρ w w' p1 (Nat.le_of_lt hl); unfold Xw; omega
    have := clog2_mono m; omega
  · exact he
  · have m : Xw R ρ w ≤ Xw R ρ w' := by
      have := hR ρ w' w p2 (Nat.le_of_lt hg); unfold Xw; omega
    have := clog2_mono m; omega

end Quintessence.C45Cost
