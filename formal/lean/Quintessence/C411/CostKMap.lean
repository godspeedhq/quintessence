import Quintessence.C411.CostDefs
import Quintessence.C49.KMapAlloc
import Quintessence.C47Cost.Slowfail
import Quintessence.C410.KMap

/-!
# F-024, part 7b: MC-T22(a-coop) for every allocator and MC-T22(c) on the corrected machine

Status: **Machine-checked.**

* `kmapTA_agree`, `ksft_agree`: `K_map` (every `Gd` allocator choice) and `K_slowfail` satisfy
  `KAgree` (their codes' guards/queries, their `T_KV`, and their observers are TC-free or
  `safe`), so `gradeCoopC = gradeCoop`, `coopStatesC = coopStates`, `coopStepC = coopStep` on
  every coop state, for every S-run.
* **`kmap_grade_coop_allC`** — F-022's `kmap_grade_coop_all` with `L0 → L0C` (instantiation on the
  corrected machine, `gradeCoopC`, `coopStatesC`, `coopStepC`).
* **`slowfail_work_violationC`, `slowfail_grade_falseC`, `slowfail_large_NC`** — MC-T22(c) with
  `L0 → L0C`; `slowfail_instanceC`, `slowfail_instance_kmapC`, `kmapTA_other_nonvacuousC`:
  non-vacuity (the check passes and fails on concrete runs).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C411.Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C44.Acc
open Quintessence.C45Cost
open Quintessence.C47Cost
open Quintessence.C49 (KMapTA kmap_grade_coopA kmap_space_coopA findOp_FK1 findOp_FK2 instantiateL
  metaCommitRL)

/-! ## The agreement data -/

theorem agreeF0_of_tcFree {φ : Formula} (h : tcFree φ = true) : AgreeF0 φ :=
  fun S P => evalC_eq_of_tcFree h S P

theorem cAgree_of {code : Code Formula Query} (hg : code.G.all (fun e => tcFree e.2) = true)
    (hq : (codeQueries code).all (fun q => tcFree q.φ) = true) : CAgree code where
  g := fun e he => agreeF0_of_tcFree (List.all_eq_true.1 hg e he)
  q := fun q hq' => agreeQ_of_tcFree (List.all_eq_true.1 hq q hq')

theorem cAgree_put (m : Nat) : CAgree (codePutM m) := cAgree_of rfl rfl

theorem cAgree_remove (m : Nat) : CAgree (codeRemoveM m) := cAgree_of rfl rfl

theorem cAgree_removeSF (m : Nat) : CAgree (codeRemoveSF m) := cAgree_of rfl rfl

theorem kmapTA_agree {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) : KAgree (KMapTA m o1 o2 c) (FK m o1 o2 c) where
  init := fun f _ => Iff.rfl
  ops := by
    intro s o ht
    simp only [KMapTA] at ht
    split at ht
    · cases ht; exact ⟨_, findOp_FK1 hg, cAgree_put m⟩
    · split at ht
      · cases ht; exact ⟨_, findOp_FK2 hg, cAgree_remove m⟩
      · cases ht
  guards := by
    intro c' q g κ hm
    simp only [FK, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hm
    obtain ⟨-, -, -, rfl⟩ := Fact.guard.inj hm
    exact agreeF0_of_safe rfl
  obs := by
    intro s q d ho
    simp only [KMapTA] at ho
    split at ho
    · cases ho; exact agreeQ_of_tcFree rfl
    · split at ho
      · cases ho; exact agreeQ_of_tcFree rfl
      · cases ho

theorem ksft_agree : KAgree KSFT FKsf where
  init := fun f _ => Iff.rfl
  ops := by
    intro s o ht
    simp only [KSFT, KMapT] at ht
    split at ht
    · cases ht; exact ⟨_, by decide, cAgree_put 7⟩
    · split at ht
      · cases ht; exact ⟨_, by decide, cAgree_removeSF 7⟩
      · cases ht
  guards := by
    intro c' q g κ hm
    simp only [FKsf, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hm
    obtain ⟨-, -, -, rfl⟩ := Fact.guard.inj hm
    exact agreeF0_of_safe rfl
  obs := by
    intro s q d ho
    simp only [KSFT, KMapT] at ho
    split at ho
    · cases ho; exact agreeQ_of_tcFree rfl
    · split at ho
      · cases ho; exact agreeQ_of_tcFree rfl
      · cases ho

/-! ## MC-T22(a-coop), every allocator, on the corrected machine -/

/-- **F-022's `kmap_grade_coop_all` with `L0 → L0C`.** For every admissible allocator `A`,
`K_map`'s script instantiates **on the corrected machine** at some choice `[m, o₁, o₂, c]`
(`Gd`), and the corrected coop cost check (`gradeCoopC`, whose host run is `coopStepC`, i.e.
`invoke L0C`) holds from `σ₀(A)` for every `c_w ≥ 1` and every S-run of `S_KV`, with `c = 32`;
observer `space_H` is bounded by `3·space_R`. -/
theorem kmap_grade_coop_allC {A : Allocator} (hA : AdmAlloc A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      instantiateL L0C (metaCommitRL L0C) genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) ∧
      (KMapTA m o1 o2 c).σ₀ = σ0 m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, KVStep s) →
        gradeCoopC RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true ∧
        ∀ y ∈ ((coopStatesC (KMapTA m o1 o2 c) (KMapTA m o1 o2 c).σ₀ ρ).zip ρ).zip (RHash7.exec (wRep RHash7 ρ) ρ),
          spaceH (wH cw (wRep RHash7 ρ)) [m] (coopStepC (KMapTA m o1 o2 c) y.1.1 y.1.2).1.F ≤ 3 * y.2.space := by
  obtain ⟨m, o1, o2, c, hg, _, hI⟩ := Quintessence.C410.Acc.instantiateC_KMap hA
  have hK := kmapTA_agree hg
  refine ⟨m, o1, o2, c, hg, hI, rfl, fun cw hcw ρ hρ => ⟨?_, ?_⟩⟩
  · rw [gradeCoopC_eq hK]; exact kmap_grade_coopA hg cw hcw ρ hρ
  · intro y hy
    rw [coopStatesC_eq hK ρ _ hK.init] at hy
    have hσ : NUInv (FK m o1 o2 c) y.1.1 :=
      coopStates_NU hK ρ _ hK.init _ (List.of_mem_zip (List.of_mem_zip hy).1).1
    rw [coopStepC_eq hK hσ]
    exact kmap_space_coopA hg cw hcw ρ hρ y hy

/-- Non-vacuity on the corrected machine: at `[20, 21, 22, 23]` F-016's `ρ₁` passes at `c = 32`
and fails at `c = 0`. -/
theorem kmapTA_other_nonvacuousC :
    Gd 20 21 22 23 ∧ gradeCoopC RHash7 (KMapTA 20 21 22 23) 1 cMap (fun _ => 1) ρ1 = true ∧
      gradeCoopC RHash7 (KMapTA 20 21 22 23) 1 0 (fun _ => 1) ρ1 = false := by
  have hg : Gd 20 21 22 23 := by unfold Gd; decide
  obtain ⟨h1, h2, h3⟩ := Quintessence.C49.kmapTA_other_nonvacuous
  exact ⟨h1, by rw [gradeCoopC_eq (kmapTA_agree hg)]; exact h2, by rw [gradeCoopC_eq (kmapTA_agree hg)]; exact h3⟩

/-! ## MC-T22(c) (`K_slowfail`) on the corrected machine -/

/-- **MC-T22(c), symbolic over all `N`, with `L0 → L0C`.** -/
theorem slowfail_work_violationC (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    inducedC KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar ∧
      ∃ e ∈ coopRecordsC RHash7 KSFT cw (ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1) := by
  rw [inducedC_eq ksft_agree _ _ ksft_agree.init, coopRecordsC_eq ksft_agree]
  exact slowfail_work_violation cw c hcw ps hnd kstar hks hN

theorem slowfail_grade_falseC (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeCoopC RHash7 KSFT cw c (fun _ => 1) (ρSF ps kstar) = false := by
  rw [gradeCoopC_eq ksft_agree]; exact slowfail_grade_false cw c hcw ps hnd kstar hks hN

theorem slowfail_large_NC (cw c : Nat) (hcw : 1 ≤ cw) (kstar : Str) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (hks : kstar ∉ ps.map Prod.fst)
    (hlen : c * (2 + cellsV 1 (.str kstar)) ≤ ps.length) :
    gradeCoopC RHash7 KSFT cw c (fun _ => 1) (ρSF ps kstar) = false := by
  rw [gradeCoopC_eq ksft_agree]; exact slowfail_large_N cw c hcw kstar ps hnd hks hlen

/-- `K_slowfail`'s script commits on the corrected machine too, with result `σsf`. -/
theorem scriptSF_runC :
    (match metaCommitRL L0C genesis pK scriptSF [7, 8, 9, 10] with
      | .ok σ M => decide (σ.F = σsf.F ∧ σ.alloc = σsf.alloc ∧ M = [7, 8, 9, 10])
      | _ => false) = true := by decide

/-- Non-vacuity: a concrete instance fails on `K_slowfail` and passes on `K_map`. -/
theorem slowfail_instanceC : gradeCoopC RHash7 KSFT 1 1 (fun _ => 1) (ρSF [([97], [98])] [99]) = false :=
  slowfail_grade_falseC 1 1 (Nat.le_refl 1) [([97], [98])] (by decide) [99] (by decide) (by decide)

theorem slowfail_instance_kmapC : gradeCoopC RHash7 KMapT 1 cMap (fun _ => 1) (ρSF [([97], [98])] [99]) = true := by
  rw [← Quintessence.C49.kmapTA_7, gradeCoopC_eq (kmapTA_agree (by unfold Gd; decide))]
  exact slowfail_instance_kmap

end Quintessence.C411.Cost
