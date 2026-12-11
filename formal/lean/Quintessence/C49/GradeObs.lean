import Quintessence.C49.KMapAlloc

/-!
# M8-4: `gradeCoop` with the observer `space_H` inequality (C-4.8 §4 preamble; row C-12.9-WC)

Status: **Definition + machine-checked.**

FS-12.9 (as amended by C-4.6 X14) reads `space_H(t) ≤ c·g(n)·(space_R(ρ̂, t̂) + n + 1)`
at **every** honest event, observer calls included. F-016's `gradeCoop` checks `space_H`
at invocation events only (F-020 finding; model edit M8-4). Here:

* `obsSpaceRecs`, `gradeObsSpace`: the missing inequality, on the same per-event zip as
  `coopRecords` (pre-state, step, `n_{t̂}`, `R`'s charges at `t̂`), with `space_H` read on
  the state **after** the event (reading R-SP of F-016; an observer call leaves it unchanged).
* `gradeCoopS := gradeCoop && gradeObsSpace`: FS-12.9 (μ = wc, χ = coop) with the observer
  `space_H` check (**M8-4 done**). `gradeCoopS_sound` unfolds it into `WCInv`/`WCObs` plus
  the observer space inequality.
* `kmap_grade_coopS`: MC-T22(a-coop) re-proved under `gradeCoopS`, for every allocator
  choice satisfying FS-0's side conditions; `kmap_grade_coopS_all`: for every admissible
  allocator. Same constant `c = 32`.
* Non-vacuity: `gradeObsSpace` has content: at `c = 0` it fails on F-016's run `ρ₁`
  (`obsSpace_ρ1_c0`), because an observer event follows non-empty `Map` state.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.C49
open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C45Cost
open Quintessence.C47Cost

/-- Per-event observer-space records: (is observer, `space_H` after the event,
`R`'s charges at `t̂`, `n_{t̂}`), on `coopRecords`' zip. -/
def obsSpaceRecs (R : RefModel) (K : CoopT) (cw : Nat) (ρ : SRun) : List (Bool × Nat × StepCharge × Nat) :=
  let ρh := induced K K.σ₀ ρ
  let w := wRep R ρh
  let u := wH cw w
  let sts := coopStates K K.σ₀ ρ
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (sts.zip ρ |>.map (fun e => K.aSize (coopStep K e.1 e.2).1))
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  ((sts.zip ρ).zip (nH.zip (rs.zip nR))).map fun e =>
    ((K.tau e.1.2.op).isNone, spaceH u K.VK (coopStep K e.1.1 e.1.2).1.F, e.2.2.1, min e.2.1 e.2.2.2)

/-- **FS-12.9's `space_H` inequality at honest observer events.** -/
def gradeObsSpace (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (obsSpaceRecs R K cw ρ).all fun e => !e.1 || decide (e.2.1 ≤ c * g e.2.2.2 * (e.2.2.1.space + e.2.2.2 + 1))

/-- **M8-4: FS-12.9 (μ = wc, χ = coop) with observer `space_H`.** -/
def gradeCoopS (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  gradeCoop R K cw c g ρ && gradeObsSpace R K cw c g ρ

theorem gradeCoopS_sound {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoopS R K cw c g ρ = true) :
    (∀ e ∈ coopRecords R K cw ρ, if e.isObs then WCObs c g e.n e.obs e.r else WCInv c g e.n e.ca e.h e.r) ∧
    (∀ e ∈ obsSpaceRecs R K cw ρ, e.1 = true → e.2.1 ≤ c * g e.2.2.2 * (e.2.2.1.space + e.2.2.2 + 1)) := by
  simp only [gradeCoopS, Bool.and_eq_true] at h
  refine ⟨gradeCoop_sound h.1, fun e he ho => ?_⟩
  have := List.all_eq_true.1 h.2 e he
  simp [ho] at this
  exact this

theorem gradeCoopS_gradeCoop {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoopS R K cw c g ρ = true) : gradeCoop R K cw c g ρ = true := by
  simp only [gradeCoopS, Bool.and_eq_true] at h; exact h.1

section Param
variable {m o1 o2 c : Nat}

theorem kmap_obsSpaceA (hg0 : Gd m o1 o2 c) (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    gradeObsSpace RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true := by
  have hind : induced (KMapTA m o1 o2 c) (KMapTA m o1 o2 c).σ₀ ρ = ρ :=
    induced_eqA ρ (σK0A m o1 o2 c) [] (hi_initA hg0) sim_initA hρ
  have hsp := kmap_space_coopA hg0 cw hcw ρ hρ
  unfold gradeObsSpace
  rw [List.all_eq_true]
  intro e he
  unfold obsSpaceRecs at he
  simp only [hind] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  have hx' := mem_zip4 _ _ _ _ x hx
  have hb := hsp _ hx'
  have hVK : (KMapTA m o1 o2 c).VK = [m] := rfl
  simp only [hVK, Nat.mul_one, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  right
  simp only [cMap] at hb ⊢
  omega

/-- **MC-T22(a-coop) under M8-4** (every allocator choice with FS-0's side conditions):
`gradeCoopS`, i.e. F-016's check plus observer `space_H`, holds at `c = 32` for every
`c_w ≥ 1` and every S-run of `S_KV`. -/
theorem kmap_grade_coopS (hg0 : Gd m o1 o2 c) (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    gradeCoopS RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true := by
  simp only [gradeCoopS, Bool.and_eq_true]
  exact ⟨kmap_grade_coopA hg0 cw hcw ρ hρ, kmap_obsSpaceA hg0 cw hcw ρ hρ⟩

end Param

/-- **MC-T22(a-coop) under M8-4, for every admissible allocator.** -/
theorem kmap_grade_coopS_all {A : Allocator} (hA : AdmAlloc A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      instantiate Quintessence.C45.mrun5 genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) ∧
      (KMapTA m o1 o2 c).σ₀ = σ0 m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, KVStep s) →
        gradeCoopS RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true := by
  obtain ⟨m, o1, o2, c, hg, hI, hσ, _⟩ := kmap_grade_coop_all hA
  exact ⟨m, o1, o2, c, hg, hI, hσ, fun cw hcw ρ hρ => kmap_grade_coopS hg cw hcw ρ hρ⟩

/-- F-020's instance (`KMapT`, allocator choice `[7, 8, 9, 10]`) under M8-4. -/
theorem kmap_grade_coopS_7 (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    gradeCoopS RHash7 KMapT cw cMap (fun _ => 1) ρ = true := by
  rw [← kmapTA_7]; exact kmap_grade_coopS (by unfold Gd; decide) cw hcw ρ hρ

/-- Non-vacuity of the new check: at `c = 0` the observer `space_H` inequality fails on
`ρ₁` (its `get` follows two `put`s), while F-016's `gradeCoop` already fails too — the
observer check alone is shown to have content. -/
theorem obsSpace_ρ1_c0 : gradeObsSpace RHash7 KMapT 1 0 (fun _ => 1) ρ1 = false := by decide

/-- …and at `c = 32` it passes (an instance of `kmap_obsSpaceA`). -/
theorem obsSpace_ρ1 : gradeObsSpace RHash7 KMapT 1 cMap (fun _ => 1) ρ1 = true := by decide

end Quintessence.C49
