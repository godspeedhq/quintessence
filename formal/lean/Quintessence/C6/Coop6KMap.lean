import Quintessence.C6.Coop6

/-!
# C-6 M6-5 (1/2, cont.): MC-T22(a-coop) for `K_map` and MC-T22(c) for `K_slowfail` on Core6

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) §3.3 RC-22 (coop:
"mech."), model plan M6-5. C-5 originals: `C5/Coop5KMap.lean`.

* `script6`, `σK6`, `mc_script6` — `K_map`'s batch commits on Core6 (`metaCommitP (L6 H E₆)`) for
  **every** admissible mint choice, with post-state `σK6 = mor56.stUp σK5`; `instantiate_KMap6` for
  every allocator of FS-0's class `Adm5 (L6 H E₆)`.
* **`kmap_grade_coop6`** — MC-T22(a-coop) on Core6: for every allocator of `Adm5 (L6 H E₆)`, the
  batch commits to `σK6`, and `gradeCoop6` (FS-12.9 χ = coop, μ = wc, Δ7 allowance, A6-w, M8-4
  observer `space_H`, E₆ charges at `w_H`) holds from σ₀ for every `c_w ≥ 1` and every S-run of
  `S_KV`, with `c = 32`. `kmap_coop6_nonvacuous`: F-016's ρ₁ passes at 32 and fails at 0.
* **`slowfail_work_violation6`**, **`slowfail_grade_false6`**, `slowfail_large_N6`,
  `slowfail_instance6`, `scriptSF_run6` — MC-T22(c) on Core6 with the allowance: the last
  `remove(k*)` violates `work_H ≤ c·(time_R + 1) + c·‖ā_t‖` once `c·(3 + 2·cells₁(k*)) < (N+1)⁶`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup cellsT cellsV SELF)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C45Cost (SStep SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0)

theorem genesis_up (H : Str → Str) :
    (M6 H).stUp (genesis : State Formula Query) = (genesis : State Formula6 Query6) := rfl

theorem admissibleMP_up (H : Str → Str) (σ : State Formula Query) (ops : List (MetaOpP Formula Query))
    (M : List Nat) :
    admissibleMP (L6K H) ((M6 H).stUp σ) (ops.map (M6 H).mopPUp) M = admissibleMP (KM.LK H) σ ops M := by
  unfold admissibleMP
  rw [(M6 H).litsP_up, (M6 H).admissible_up, List.map_map]
  simp only [Function.comp_def, (M6 H).nMints_up]

/-! ## `K_map` on Core6 -/

def script6 (H : Str → Str) : List (MetaOpP Formula6 Query6) := KM.script5.map (M6 H).mopPUp

def σK6 (H : Str → Str) (m o1 o2 c : Nat) : State Formula6 Query6 := (M6 H).stUp (KM.σK5 m o1 o2 c)

/-- **`K_map`'s batch commits on Core6 for every admissible choice.** -/
theorem mc_script6 (H : Str → Str) {M : List Nat}
    (hM : admissibleMP (L6K H) genesis (script6 H) M = true) :
    ∃ m o1 o2 c, M = [m, o1, o2, c] ∧ C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) M = .ok (σK6 H m o1 o2 c) M := by
  rw [script6, ← genesis_up, admissibleMP_up] at hM
  obtain ⟨m, o1, o2, c, rfl, hg, h⟩ := KM.mc_script5 H hM
  refine ⟨m, o1, o2, c, rfl, hg, ?_⟩
  rw [script6, ← genesis_up, metaCommitP_up_C56, h]
  rfl

/-- For every allocator of FS-0's class on Core6, `K_map`'s batch commits to `σK6`. -/
theorem instantiate_KMap6 (H : Str → Str) {A : Alloc5 Formula6 Query6} (hA : Adm5 (L6K H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) (A.mc genesis C44.Acc.pK (script6 H)) =
        .ok (σK6 H m o1 o2 c) [m, o1, o2, c] := by
  obtain ⟨m, o1, o2, c, hM, hg, h⟩ := mc_script6 H (hA.1 genesis C44.Acc.pK (script6 H))
  refine ⟨m, o1, o2, c, hg, ?_⟩
  rw [h, hM]

def kvSize6 (F : List (Fact Formula6 Query6)) (m : Nat) : Nat :=
  ((dedup (rows F m)).map (fun t => 1 + (t.map (cellsV 64)).sum)).sum

def kLab6 : Nat → Res Formula6 Query6 → Bool := fun o r => match r with
  | .fail l => decide (o = 1 ∧ l = C43.P2.KMapRun.absentL)
  | .malformed => true
  | _ => false

/-- **`K_map`'s coop data on Core6** at the allocator choice `[m, o₁, o₂, c]`. -/
def KMapT6 (H : Str → Str) (m o1 o2 c : Nat) : CoopT6 :=
  upK6 H (KMapT5 H m o1 o2 c) (fun σ => kvSize6 σ.F m) kLab6

theorem kmapT6_ok (H : Str → Str) (m o1 o2 c : Nat) :
    UpOK6 H (KMapT5 H m o1 o2 c) (fun σ => kvSize6 σ.F m) kLab6 where
  wk := fun _ _ _ => rfl
  as := fun σ => by
    show kvSize6 (σ.F.map (M6 H).factUp) m = kvSize5 σ.F m
    unfold kvSize6 kvSize5; rw [(M6 H).rows_up]
  lab := fun o r => by cases r <;> rfl

theorem kmapT6_σ₀ (H : Str → Str) (m o1 o2 c : Nat) : (KMapT6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c := rfl

/-- **MC-T22(a-coop) on Core6**: for every allocator of FS-0's class on `L6 H E₆^{64}`, `K_map`'s batch
commits to `σK6`, and Core6's coop check holds from it for every `c_w ≥ 1` and every S-run of
`S_KV`, with `c = 32`. -/
theorem kmap_grade_coop6 (H : Str → Str) {A : Alloc5 Formula6 Query6} (hA : Adm5 (L6K H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) (A.mc genesis C44.Acc.pK (script6 H)) =
        .ok (σK6 H m o1 o2 c) [m, o1, o2, c] ∧
      (KMapT6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, C47Cost.KVStep s) →
        gradeCoop6 H C47Cost.RHash7 (KMapT6 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) ρ = true := by
  obtain ⟨m, o1, o2, c, hg, hI⟩ := instantiate_KMap6 H hA
  refine ⟨m, o1, o2, c, hg, hI, rfl, fun cw hcw ρ hρ => ?_⟩
  rw [KMapT6, gradeCoop6_up (kmapT6_ok H m o1 o2 c)]
  apply gradeCoop5_of_SE (kmapT5_ok H m o1 o2 c) (by decide)
  rw [C412.CostE.gradeCoopSE_eq (C411.Cost.kmapTA_agree hg) (C412.CostE.kmapTA_ktc hg)]
  exact C49.kmap_grade_coopS hg cw hcw ρ hρ

/-- Non-vacuity on Core6: F-016's `ρ₁` passes at `c = 32` and fails at `c = 0`. -/
theorem kmap_coop6_nonvacuous (H : Str → Str) :
    gradeCoop6 H C47Cost.RHash7 (KMapT6 H 20 21 22 23) 1 C47Cost.cMap (fun _ => 1) C45Cost.ρ1 = true ∧
    gradeCoop6 H C47Cost.RHash7 (KMapT6 H 20 21 22 23) 1 0 (fun _ => 1) C45Cost.ρ1 = false := by
  rw [KMapT6, gradeCoop6_up (kmapT6_ok H 20 21 22 23), gradeCoop6_up (kmapT6_ok H 20 21 22 23)]
  exact (kmap_coop5_nonvacuous H).2

/-! ## `K_slowfail` on Core6 -/

def σsf6 (H : Str → Str) : State Formula6 Query6 := (M6 H).stUp (σsf5 H)

/-- **`K_slowfail`'s script commits on Core6** with post-state `σsf6`. -/
theorem scriptSF_run6 (H : Str → Str) :
    metaCommitP (L6K H) genesis C44.Acc.pK
        ((C47Cost.scriptSF.map (E5 H).mopRUp).map (M6 H).mopPUp) [7, 8, 9, 10] =
      .ok (σsf6 H) [7, 8, 9, 10] := by
  rw [← genesis_up, metaCommitP_up_C56, scriptSF_run5]
  rfl

def KSFT6 (H : Str → Str) : CoopT6 := upK6 H (KSFT5 H) (fun σ => kvSize6 σ.F 7) kLab6

theorem ksft6_ok (H : Str → Str) : UpOK6 H (KSFT5 H) (fun σ => kvSize6 σ.F 7) kLab6 where
  wk := fun _ _ _ => rfl
  as := fun σ => by
    show kvSize6 (σ.F.map (M6 H).factUp) 7 = kvSize5 σ.F 7
    unfold kvSize6 kvSize5; rw [(M6 H).rows_up]
  lab := fun o r => by cases r <;> rfl

theorem ksft6_σ₀ (H : Str → Str) : (KSFT6 H).σ₀ = σsf6 H := rfl

/-- **MC-T22(c) on Core6 with the allowance**: the run is fully induced, and its last event violates
`work_H ≤ c·(time_R + 1) + c·‖ā_t‖` once `c·(3 + 2·cells₁(k*)) < (N+1)⁶`. -/
theorem slowfail_work_violation6 (H : Str → Str) (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    induced6 H (KSFT6 H) (KSFT6 H).σ₀ (C47Cost.ρSF ps kstar) = C47Cost.ρSF ps kstar ∧
      ∃ e ∈ coopRecords6 H C47Cost.RHash7 (KSFT6 H) cw (C47Cost.ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1) + c * e.ca := by
  obtain ⟨hind, hex⟩ := slowfail_work_violation5 H cw c hcw ps hnd kstar hks hN
  refine ⟨?_, ?_⟩
  · show induced6 H (KSFT6 H) ((M6 H).stUp (KSFT5 H).σ₀) _ = _
    rw [KSFT6, induced6_up (ksft6_ok H)]; exact hind
  · rw [KSFT6, coopRecords6_up (ksft6_ok H)]; exact hex

theorem slowfail_grade_false6 (H : Str → Str) (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeCoop6 H C47Cost.RHash7 (KSFT6 H) cw c (fun _ => 1) (C47Cost.ρSF ps kstar) = false := by
  rw [KSFT6, gradeCoop6_up (ksft6_ok H)]
  exact slowfail_grade_false5 H cw c hcw ps hnd kstar hks hN

theorem slowfail_large_N6 (H : Str → Str) (cw c : Nat) (hcw : 1 ≤ cw) (kstar : Str) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (hks : kstar ∉ ps.map Prod.fst)
    (hlen : c * (3 + 2 * cellsV 1 (.str kstar)) ≤ ps.length) :
    gradeCoop6 H C47Cost.RHash7 (KSFT6 H) cw c (fun _ => 1) (C47Cost.ρSF ps kstar) = false := by
  rw [KSFT6, gradeCoop6_up (ksft6_ok H)]
  exact slowfail_large_N5 H cw c hcw kstar ps hnd hks hlen

theorem slowfail_instance6 (H : Str → Str) :
    gradeCoop6 H C47Cost.RHash7 (KSFT6 H) 1 1 (fun _ => 1) (C47Cost.ρSF [([97], [98])] [99]) = false := by
  rw [KSFT6, gradeCoop6_up (ksft6_ok H)]
  exact slowfail_instance5 H

end Quintessence.C6.Coop
