import Quintessence.C6.NcTau6

/-!
# F-85: FS-12.1's run-length test (Fix 99) on the C-6 grade checks

Status: **Machine-checked.** Spec: C-6.4 Δ-K3 (Fix 99), C-6.5 Δ-K3 note (V20-E6), C-6.6 §0.7 C6-FT.

FS-12.1 (Fix 99): "R implements S" is applied to whole induced runs, and R's execution has exactly one
step charge per induced step, `|exec_R(ρ̂)| = |ρ̂|`. A reference with fewer step charges has **failed**.

The committed checks do not test this: `gradeCoop6` pairs records by `zip` (`Z6`), which truncates,
and `gradeNc6` reads the reference charges with `getD`, which fills in zero charges. Neither file is
changed here (their transfer theorems from C-5 stand). Instead:

* `RunLenOK R ρh`: the explicit length test, at the word size R runs with (`wRep R ρh`).
* `gradeCoop6L`, `gradeNc6L`: the C-6 grade checks with the length test added. These are the faithful
  checks of FS-12.9 under Fix 99.
* `nilRef` (a reference with no step charges) shows the gap: `coopRecords6_nilRef` (truncation: no
  records at all), `gradeCoop6_nilRef` (the old check reduces to the host-side length test), and
  `gradeCoop6L_nilRef`, `gradeNc6L_nilRef` (the new checks fail on every non-empty induced run).
* `runLen_rhash7`: the reference of the positive grades passes the test on every run, so
  **`kmap_grade_coop6L`** and **`kmap_grade_nc6L`** hold with the faithful checks.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Str)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C45Cost (SStep SRun RefModel StepCharge wRep)

/-- **FS-12.1 run length (Fix 99)**: R's execution of the induced run `ρh`, at the word size R runs
with, has exactly one step charge per induced step. -/
def RunLenOK (R : RefModel) (ρh : SRun) : Bool :=
  (R.exec (wRep R ρh) ρh).length == ρh.length

theorem runLenOK_iff (R : RefModel) (ρh : SRun) :
    RunLenOK R ρh = true ↔ (R.exec (wRep R ρh) ρh).length = ρh.length := by
  simp [RunLenOK]

variable (H : Str → Str)

/-- **FS-12.9 (μ = wc, χ = coop) with Fix 99's length test.** -/
def gradeCoop6L (R : RefModel) (K : CoopT6) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  RunLenOK R (induced6 H K K.σ₀ ρ) && gradeCoop6 H R K cw c g ρ

/-- **FS-12.9 (μ = wc, χ = nc) with Fix 99's length test.** -/
def gradeNc6L (R : RefModel) (K : NcT6) (cw c : Nat) (g : Nat → Nat) (evs : List NcEv) : Bool :=
  RunLenOK R (ncInduced6 H K K.σ₀ evs) && gradeNc6 H R K cw c g evs

theorem gradeCoop6L_sound {R : RefModel} {K : CoopT6} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop6L H R K cw c g ρ = true) :
    (R.exec (wRep R (induced6 H K K.σ₀ ρ)) (induced6 H K K.σ₀ ρ)).length = (induced6 H K K.σ₀ ρ).length ∧
      gradeCoop6 H R K cw c g ρ = true := by
  simp only [gradeCoop6L, Bool.and_eq_true] at h
  exact ⟨(runLenOK_iff _ _).1 h.1, h.2⟩

theorem gradeNc6L_sound {R : RefModel} {K : NcT6} {cw c : Nat} {g : Nat → Nat} {evs : List NcEv}
    (h : gradeNc6L H R K cw c g evs = true) :
    (R.exec (wRep R (ncInduced6 H K K.σ₀ evs)) (ncInduced6 H K K.σ₀ evs)).length =
        (ncInduced6 H K K.σ₀ evs).length ∧
      gradeNc6 H R K cw c g evs = true := by
  simp only [gradeNc6L, Bool.and_eq_true] at h
  exact ⟨(runLenOK_iff _ _).1 h.1, h.2⟩

/-! ## The gap: a reference with no step charges -/

/-- A reference that produces no step charges at all. -/
def nilRef : RefModel := ⟨fun _ _ => []⟩

/-- `Z6`'s `zip` truncates: with `nilRef` a coop run has **no** records. -/
theorem coopRecords6_nilRef (K : CoopT6) (cw : Nat) (ρ : SRun) :
    coopRecords6 H nilRef K cw ρ = [] := by
  simp [coopRecords6, Z6, nilRef]

/-- So the committed coop check accepts `nilRef` whenever the host side has the right length. -/
theorem gradeCoop6_nilRef (K : CoopT6) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) :
    gradeCoop6 H nilRef K cw c g ρ = ((induced6 H K K.σ₀ ρ).length == ρ.length) := by
  simp [gradeCoop6, coopRecords6_nilRef]

/-- **Fix 99**: the coop check with the length test rejects `nilRef` on every non-empty induced run. -/
theorem gradeCoop6L_nilRef (K : CoopT6) (cw c : Nat) (g : Nat → Nat) (ρ : SRun)
    (hne : induced6 H K K.σ₀ ρ ≠ []) : gradeCoop6L H nilRef K cw c g ρ = false := by
  have h0 : RunLenOK nilRef (induced6 H K K.σ₀ ρ) = false := by
    cases h : induced6 H K K.σ₀ ρ with
    | nil => exact absurd h hne
    | cons s l => simp [RunLenOK, nilRef]
  simp [gradeCoop6L, h0]

/-- **Fix 99**: the nc check with the length test rejects `nilRef` on every non-empty induced run. -/
theorem gradeNc6L_nilRef (K : NcT6) (cw c : Nat) (g : Nat → Nat) (evs : List NcEv)
    (hne : ncInduced6 H K K.σ₀ evs ≠ []) : gradeNc6L H nilRef K cw c g evs = false := by
  have h0 : RunLenOK nilRef (ncInduced6 H K K.σ₀ evs) = false := by
    cases h : ncInduced6 H K K.σ₀ evs with
    | nil => exact absurd h hne
    | cons s l => simp [RunLenOK, nilRef]
  simp [gradeNc6L, h0]

/-! ## The positive grades meet the length test -/

/-- The reference of the positive grades (`RHash7`) has one step charge per step, on every run. -/
theorem runLen_rhash7 (ρh : SRun) : RunLenOK C47Cost.RHash7 ρh = true := by
  simp [RunLenOK, C47Cost.RHash7, rh7Exec_length]

/-- **`kmap_grade_coop6` with Fix 99's length test.** -/
theorem kmap_grade_coop6L {A : Alloc5 Formula6 Query6} (hA : Adm5 (L6K H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) (A.mc genesis C44.Acc.pK (script6 H)) =
        .ok (σK6 H m o1 o2 c) [m, o1, o2, c] ∧
      (KMapT6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, C47Cost.KVStep s) →
        gradeCoop6L H C47Cost.RHash7 (KMapT6 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) ρ = true := by
  obtain ⟨m, o1, o2, c, hg, h1, h2, h3⟩ := kmap_grade_coop6 H hA
  refine ⟨m, o1, o2, c, hg, h1, h2, fun cw hcw ρ hρ => ?_⟩
  simp [gradeCoop6L, runLen_rhash7, h3 cw hcw ρ hρ]

/-- **`kmap_grade_nc6` with Fix 99's length test** (and A2's τ-clause, F-86). -/
theorem kmap_grade_nc6L {A : Alloc5 Formula6 Query6} (hA : Adm5 (L6K H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) (A.mc genesis C44.Acc.pK (script6 H)) =
        .ok (σK6 H m o1 o2 c) [m, o1, o2, c] ∧
      (KMapNc6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c ∧
      RzTau6 (KMapNc6 H m o1 o2 c) C47Cost.KVStep ∧
      ∀ cw, 1 ≤ cw → ∀ evs : List NcEv, (∀ s, NcEv.honest s ∈ evs → C47Cost.KVStep s) →
        gradeNc6L H C47Cost.RHash7 (KMapNc6 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) evs = true := by
  obtain ⟨m, o1, o2, c, hg, h1, h2, ht, h3⟩ := kmap_grade_nc6_tau H hA
  refine ⟨m, o1, o2, c, hg, h1, h2, ht, fun cw hcw evs hh => ?_⟩
  simp [gradeNc6L, runLen_rhash7, h3 cw hcw evs hh]

/-! ## The negative grades stay false with the length test -/

theorem gradeCoop6L_of_false {R : RefModel} {K : CoopT6} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop6 H R K cw c g ρ = false) : gradeCoop6L H R K cw c g ρ = false := by
  simp [gradeCoop6L, h]

theorem gradeNc6L_of_false {R : RefModel} {K : NcT6} {cw c : Nat} {g : Nat → Nat} {evs : List NcEv}
    (h : gradeNc6 H R K cw c g evs = false) : gradeNc6L H R K cw c g evs = false := by
  simp [gradeNc6L, h]

/-- **MC-T22(c)** with Fix 99's length test (χ = coop). -/
theorem slowfail_grade_false6L (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * C43.cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeCoop6L H C47Cost.RHash7 (KSFT6 H) cw c (fun _ => 1) (C47Cost.ρSF ps kstar) = false :=
  gradeCoop6L_of_false H (slowfail_grade_false6 H cw c hcw ps hnd kstar hks hN)

/-- **MC-T22(c-nc)** with Fix 99's length test (χ = nc). -/
theorem slowfail_grade_false_nc6L (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * C43.cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeNc6L H C47Cost.RHash7 (KSFNc6 H) cw c (fun _ => 1) ((C47Cost.ρSF ps kstar).map .honest) = false :=
  gradeNc6L_of_false H (slowfail_grade_false_nc6 H cw c hcw ps hnd kstar hks hN)

end Quintessence.C6.Coop
