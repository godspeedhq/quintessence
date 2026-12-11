import Quintessence.C412.CoopE
import Quintessence.C412.AccEAlloc

/-!
# MC-T22(a-coop) and (c) on the corrected machine, corrected charges, `AdmAllocC`, M8-4 (§4.3 item 24)

Status: **Machine-checked.**

* `kmapTA_ktc`, `ksft_ktc`: everything `K_map` (every `Gd` choice) and `K_slowfail` can charge is
  TC-free (so `gradeCoopSE = C49.gradeCoopS`, `CoopE.lean`).
* **`kmap_grade_coop_allE`**: for every allocator of **`C411.AdmAllocC`** (the FS-0 class of the
  corrected machine; `= AdmAllocE`, `Swap.admAllocE_iff`), `K_map`'s script instantiates **on the
  corrected-cost machine** (`instantiateL L0E (metaCommitRL L0E)`) at some `Gd` choice, and the
  coop cost check **with FS-12.7's corrected charges and M8-4's observer `space_H` inequality**
  (`gradeCoopSE`, host run `invoke L0E`) holds from `σ₀(A)` for every `c_w ≥ 1` and every S-run of
  `S_KV`, with `c = 32`. Non-vacuity: `kmapTA_other_nonvacuousE` (passes at 32, fails at 0), and the
  class is non-empty (`C411.admAllocC_A0C`).
* **`slowfail_grade_falseE`**, `slowfail_work_violationE`, `slowfail_large_NE`, `slowfail_instanceE`,
  `slowfail_instance_kmapE`: MC-T22(c) under the same check.
* **M8-3, `CoopT.WK`**: `CoopTV` (a coop template whose `WK` takes the fact set only), `CoopTV.toCoopT`,
  `WKFactOnly K` (`K.WK` factors through `σ.F`); `kmapTA_WKFactOnly`, `kmapTA_view`: `K_map`'s (and
  `K_slowfail`'s) `WK` reads no state.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C412.CostE

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C44.Acc
open Quintessence.C45Cost
open Quintessence.C47Cost
open Quintessence.C49 (KMapTA kmap_grade_coopA kmap_space_coopA findOp_FK1 findOp_FK2 instantiateL metaCommitRL)

theorem ctc_of {code : Code Formula Query} (hg : code.G.all (fun e => C48.tcFree e.2) = true)
    (hq : (codeQueries code).all (fun q => C48.tcFree q.φ) = true) : CTC code where
  g := fun e he => List.all_eq_true.1 hg e he
  q := fun q hq' => List.all_eq_true.1 hq q hq'

theorem kmapTA_ktc {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) : KTC (KMapTA m o1 o2 c) (FK m o1 o2 c) where
  ops := by
    intro s o ht code hop
    simp only [KMapTA] at ht
    split at ht
    · cases ht; rw [findOp_FK1 hg] at hop; cases hop; exact ctc_of rfl rfl
    · split at ht
      · cases ht; rw [findOp_FK2 hg] at hop; cases hop; exact ctc_of rfl rfl
      · cases ht
  guards := by
    intro c' q g κ hm
    simp only [FK, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hm
    obtain ⟨-, -, -, rfl⟩ := Fact.guard.inj hm
    rfl
  obs := by
    intro s q d ho
    simp only [KMapTA] at ho
    split at ho
    · cases ho; rfl
    · split at ho
      · cases ho; rfl
      · cases ho

theorem ksft_ktc : KTC KSFT FKsf where
  ops := by
    intro s o ht code hop
    simp only [KSFT, KMapT] at ht
    split at ht
    · cases ht
      have : findOp FKsf 8 = some (codePutM 7) := by decide
      rw [this] at hop; cases hop; exact ctc_of rfl rfl
    · split at ht
      · cases ht
        have : findOp FKsf 9 = some (codeRemoveSF 7) := by decide
        rw [this] at hop; cases hop; exact ctc_of rfl rfl
      · cases ht
  guards := by
    intro c' q g κ hm
    simp only [FKsf, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hm
    obtain ⟨-, -, -, rfl⟩ := Fact.guard.inj hm
    rfl
  obs := by
    intro s q d ho
    simp only [KSFT, KMapT] at ho
    split at ho
    · cases ho; rfl
    · split at ho
      · cases ho; rfl
      · cases ho

/-- **MC-T22(a-coop) on the corrected machine (§4.3 item 24).** Allocator class `C411.AdmAllocC`;
instantiation on `L0E`; check `gradeCoopSE` (corrected charges, host run `invoke L0E`, observer
`space_H`); every `c_w ≥ 1`, every S-run of `S_KV`; `c = 32`. -/
theorem kmap_grade_coop_allE {A : Allocator} (hA : Quintessence.C411.AdmAllocC A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      instantiateL L0E (metaCommitRL L0E) genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) ∧
      (KMapTA m o1 o2 c).σ₀ = σ0 m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, KVStep s) →
        gradeCoopSE RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true := by
  obtain ⟨m, o1, o2, c, hg, _, hI⟩ := Quintessence.C412.E.Acc.instantiateCE_KMap hA
  refine ⟨m, o1, o2, c, hg, hI, rfl, fun cw hcw ρ hρ => ?_⟩
  rw [gradeCoopSE_eq (Quintessence.C411.Cost.kmapTA_agree hg) (kmapTA_ktc hg)]
  exact Quintessence.C49.kmap_grade_coopS hg cw hcw ρ hρ

/-- The same, with the class written as the corrected-cost machine's own (`AdmAllocE`). -/
theorem kmap_grade_coop_allE' {A : Allocator} (hA : AdmAllocE A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      instantiateL L0E (metaCommitRL L0E) genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) ∧
      (KMapTA m o1 o2 c).σ₀ = σ0 m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, KVStep s) →
        gradeCoopSE RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true :=
  kmap_grade_coop_allE ((admAllocE_iff A).1 hA)

/-- Non-vacuity: at `[20, 21, 22, 23]` F-016's `ρ₁` passes at `c = 32` and fails at `c = 0`. -/
theorem kmapTA_other_nonvacuousE :
    Gd 20 21 22 23 ∧ gradeCoopSE RHash7 (KMapTA 20 21 22 23) 1 cMap (fun _ => 1) ρ1 = true ∧
      gradeCoopSE RHash7 (KMapTA 20 21 22 23) 1 0 (fun _ => 1) ρ1 = false := by
  have hg : Gd 20 21 22 23 := by unfold Gd; decide
  have e := gradeCoopSE_eq (Quintessence.C411.Cost.kmapTA_agree hg) (kmapTA_ktc hg)
  refine ⟨hg, by rw [e]; exact Quintessence.C49.kmap_grade_coopS hg 1 (Nat.le_refl 1) ρ1 ρ1_kv, ?_⟩
  rw [e]
  simp only [Quintessence.C49.gradeCoopS, Bool.and_eq_false_iff]
  exact Or.inl Quintessence.C49.kmapTA_other_nonvacuous.2.2

/-! ## MC-T22(c) -/

theorem slowfail_work_violationE (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    inducedE KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar ∧
      ∃ e ∈ coopRecordsE RHash7 KSFT cw (ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1) := by
  rw [inducedE_eq Quintessence.C411.Cost.ksft_agree ksft_ktc _ _ Quintessence.C411.Cost.ksft_agree.init, coopRecordsE_eq Quintessence.C411.Cost.ksft_agree ksft_ktc]
  exact slowfail_work_violation cw c hcw ps hnd kstar hks hN

theorem slowfail_grade_falseE (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeCoopSE RHash7 KSFT cw c (fun _ => 1) (ρSF ps kstar) = false := by
  rw [gradeCoopSE_eq Quintessence.C411.Cost.ksft_agree ksft_ktc]
  simp only [Quintessence.C49.gradeCoopS, Bool.and_eq_false_iff]
  exact Or.inl (slowfail_grade_false cw c hcw ps hnd kstar hks hN)

theorem slowfail_large_NE (cw c : Nat) (hcw : 1 ≤ cw) (kstar : Str) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (hks : kstar ∉ ps.map Prod.fst)
    (hlen : c * (2 + cellsV 1 (.str kstar)) ≤ ps.length) :
    gradeCoopSE RHash7 KSFT cw c (fun _ => 1) (ρSF ps kstar) = false := by
  rw [gradeCoopSE_eq Quintessence.C411.Cost.ksft_agree ksft_ktc]
  simp only [Quintessence.C49.gradeCoopS, Bool.and_eq_false_iff]
  exact Or.inl (slowfail_large_N cw c hcw kstar ps hnd hks hlen)

theorem slowfail_instanceE : gradeCoopSE RHash7 KSFT 1 1 (fun _ => 1) (ρSF [([97], [98])] [99]) = false :=
  slowfail_grade_falseE 1 1 (Nat.le_refl 1) [([97], [98])] (by decide) [99] (by decide) (by decide)

theorem slowfail_instance_kmapE : gradeCoopE RHash7 KMapT 1 cMap (fun _ => 1) (ρSF [([97], [98])] [99]) = true := by
  rw [← Quintessence.C49.kmapTA_7, gradeCoopE_eq (Quintessence.C411.Cost.kmapTA_agree (by unfold Gd; decide)) (kmapTA_ktc (by unfold Gd; decide)),
    Quintessence.C49.kmapTA_7]
  exact slowfail_instance_kmap

/-- S-KSLOW: `K_slowfail`'s script runs on the corrected-cost machine to `σsf` (meta-commits never
read cost, `metaCommitRL_L0E`). -/
theorem scriptSF_runE :
    (match metaCommitRL L0E genesis pK scriptSF [7, 8, 9, 10] with
      | .ok σ M => decide (σ.F = σsf.F ∧ σ.alloc = σsf.alloc ∧ M = [7, 8, 9, 10])
      | _ => false) = true := by
  rw [Quintessence.C412.metaCommitRL_L0E]; exact Quintessence.C411.Cost.scriptSF_runC

/-! ## M8-3: `CoopT.WK` on the fact set -/

/-- A coop template whose witness function reads the **fact set only** (M8-3). -/
structure CoopTV where
  σ₀ : St
  p : Nat
  tau : Nat → Option Nat
  obsQ : Nat → Option (Query × Dec)
  WKF : List FactL → Nat → List Val → List (Nat × List Val)
  VK : List Nat
  aSize : St → Nat
  labelIn : Nat → Res Formula Query → Bool

/-- The view template as a cost-model template (`WK σ := WKF σ.F`). -/
def CoopTV.toCoopT (K : CoopTV) : CoopT where
  σ₀ := K.σ₀
  p := K.p
  tau := K.tau
  obsQ := K.obsQ
  WK := fun σ => K.WKF σ.F
  VK := K.VK
  aSize := K.aSize
  labelIn := K.labelIn

/-- `K.WK` reads only the fact set (in particular not `Alloc`). -/
def WKFactOnly (K : CoopT) : Prop := ∀ σ σ' : St, σ.F = σ'.F → K.WK σ = K.WK σ'

theorem toCoopT_WKFactOnly (K : CoopTV) : WKFactOnly K.toCoopT := by
  intro σ σ' h; simp only [CoopTV.toCoopT, h]

/-- A fact-only `WK` comes from a view template. -/
theorem WKFactOnly_view {K : CoopT} (h : WKFactOnly K) :
    ∃ KV : CoopTV, KV.toCoopT = K := by
  refine ⟨⟨K.σ₀, K.p, K.tau, K.obsQ, fun F => K.WK ⟨F, []⟩, K.VK, K.aSize, K.labelIn⟩, ?_⟩
  cases K with
  | mk σ₀ p tau obsQ WK VK aSize labelIn =>
    simp only [CoopTV.toCoopT, CoopT.mk.injEq, true_and, and_true]
    funext σ
    exact (h σ ⟨σ.F, []⟩ rfl).symm

/-- **`K_map`'s (every `Gd` choice) `WK` reads no state.** -/
theorem kmapTA_WKFactOnly (m o1 o2 c : Nat) : WKFactOnly (KMapTA m o1 o2 c) := fun _ _ _ => rfl
theorem kmapT_WKFactOnly : WKFactOnly KMapT := fun _ _ _ => rfl
theorem ksft_WKFactOnly : WKFactOnly KSFT := fun _ _ _ => rfl

theorem kmapTA_view (m o1 o2 c : Nat) : ∃ KV : CoopTV, KV.toCoopT = KMapTA m o1 o2 c :=
  WKFactOnly_view (kmapTA_WKFactOnly m o1 o2 c)

end Quintessence.C412.CostE
