import Quintessence.C5.Coop5

/-!
# RC-22 (2/2): MC-T22(a-coop) for `K_map` and MC-T22(c) for `K_slowfail` on C-5, with Δ7's allowance

Status: **Machine-checked** (phase 13). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-22
("mech. for (a); (c) must re-show the violation with the allowance"). C-4.12 originals:
`C412/CoopEKMap.lean` (`kmap_grade_coop_allE`, `slowfail_grade_falseE`), `C47Cost/Slowfail.lean`.

* `KMapT5 H m o1 o2 c` — `K_map`'s coop data on C-5 (host run `invoke (L5 H E₅)`, `aSize` read
  from C-5 rows, `λ_remove(absent)`, `Λ_w = {malformed}`); `kmapT5_ok` (the transfer hypotheses).
* **`kmap_grade_coop5`** — MC-T22(a-coop) on C-5: for **every allocator of FS-0's class `Adm5`**,
  `K_map` instantiates on `L5 H E₅` (`instantiate_KMap5`, σ₀ = `σK5 M`), its operation map is
  `KMap5`'s τ, and **`gradeCoop5`** (FS-12.9 with the additive allowance, corrected E₅ charges,
  A6-w, M8-4's observer `space_H`) holds for every `c_w ≥ 1` and every S-run of `S_KV`, `c = 32`.
  Non-vacuity: `kmap_coop5_nonvacuous` (F-016's ρ₁ passes at 32 and fails at 0 on C-5).
* `K_slowfail` on C-5: `codeRemoveSF5` (the embedded `γ`-guarded `remove`), `σsf5`, the script
  commits on C-5 (`scriptSF_run5`), `KSFT5`.
* **`slowfail_work_violation5`**, **`slowfail_grade_false5`**, `slowfail_large_N5`,
  `slowfail_instance5` — MC-T22(c) **re-shown with the allowance**: the last `remove(k*)` event
  violates `work_H ≤ c·(time_R + 1) + c·‖ā_t‖` as soon as `c·(3 + 2·cells₁(k*)) < (N+1)⁶`
  (C-4.12's hypothesis was `c·(2 + cells₁(k*)) < (N+1)⁶`; the extra `c·(1 + cells₁(k*))` is
  the allowance at `‖(k*)‖ ≤ 1 + cells₁(k*)`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ## A C-4.12-side lemma: the violating event of `K_slowfail` together with its `‖ā‖` -/

namespace Quintessence.C5X.SlowfailCa

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C45Cost
open Quintessence.C47Cost

/-- `slowfail_work_violation` (C-4.7) with the event's argument size `ca` exposed: the violated
inequality is the allowance form `work ≤ c·(time + 1) + c·ca`. -/
theorem slowfail_work_violation_ca (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    induced KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar ∧
      ∃ e ∈ coopRecords RHash7 KSFT cw (ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1) + c * e.ca := by
  generalize hw : wRep RHash7 (ρSF ps kstar) = w
  have h1 : 1 ≤ w := hw ▸ (wRep7_spec _).1
  obtain ⟨⟨F', al'⟩, mR', hI', hS', hall, _, hg', hmem, hind⟩ :=
    run_sf w kstar ps σsf [] hisf_init simsf_init hnd hks rfl
  refine ⟨hind, ?_⟩
  unfold coopRecords
  have hind' : induced KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar := hind
  simp only [hind', hw]
  obtain ⟨b, d, hx⟩ := mem_zip4_rev _
    (prefMax (KSFT.aSize KSFT.σ₀) (((coopStates KSFT KSFT.σ₀ (ρSF ps kstar)).zip (ρSF ps kstar)).map
      (fun e => KSFT.aSize (coopStep KSFT e.1 e.2).1)))
    (RHash7.exec w (ρSF ps kstar)) (prefMax 0 ((RHash7.exec w (ρSF ps kstar)).map StepCharge.absSize))
    (by rw [prefMax_length, List.length_map]; exact Nat.le_refl _)
    (by rw [prefMax_length, List.length_map]; exact Nat.le_refl _) _ hmem
  refine ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, rfl, ?_⟩
  simp only
  have hab : ∀ x, [Val.str kstar, x] ∉ rows F' 7 := by
    intro x hx
    have := mem_kvGetR.2 ((hS'.mem _ _).1 hx)
    rw [hg'] at this; simp at this
  have ev : (evCharges KSFT (wH cw w) ⟨F', al'⟩ (remS kstar)).1.work =
      workH (wH cw w) false ⟨F', al'⟩ 2 9 [.str kstar] [] zf0 := rfl
  have eca : (evCharges KSFT (wH cw w) ⟨F', al'⟩ (remS kstar)).2.2 = 1 + cellsV (wH cw w) (.str kstar) := by
    show cellsT (wH cw w) [.str kstar] = _
    simp [cellsT]
  have hr : (rh7Step w mR' (remS kstar)).1.time = 1 + cellsV w (.str kstar) := by
    simp only [rh7Step, remS, sv, rhStep, hg']
  rw [ev, eca, hr]
  have hW := workH_rem_sf_ge hI' (wH cw w) al' kstar
  have hG := gamma_ge (wH cw w) (progS F' [7]) (P0of 2 [.str kstar] []) kstar rfl (by simpa [progS] using hab)
  have hL := domS_gamma_len (progS F' [7]) (P0of 2 [.str kstar] []) kstar rfl (ps.map Prod.fst) hnd hks
    (by
      intro a ha
      obtain ⟨⟨a', b'⟩, hp, rfl⟩ := List.mem_map.1 ha
      exact ⟨b', by simpa [progS] using (hS'.mem _ _).2 (hall _ hp)⟩)
  rw [List.length_map] at hL
  have hp := Nat.pow_le_pow_left hL 6
  have hc1 := cellsV_anti (.str kstar) (Nat.le_refl 1) h1
  have hwH : 1 ≤ wH cw w := by unfold wH; exact Nat.mul_le_mul hcw h1
  have hc2 := cellsV_anti (.str kstar) (Nat.le_refl 1) hwH
  have : c * (1 + cellsV w (.str kstar) + 1) + c * (1 + cellsV (wH cw w) (.str kstar)) ≤
      c * (3 + 2 * cellsV 1 (.str kstar)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.mul_one]
  exact Nat.not_le.2 (Nat.lt_of_le_of_lt this (Nat.lt_of_lt_of_le hN (Nat.le_trans hp (Nat.le_trans hG hW))))

end Quintessence.C5X.SlowfailCa

namespace Quintessence.C5.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup cellsT cellsV SELF)
open Quintessence.C45Cost (SStep SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0 wCellsU witH)
open Quintessence.C5.KM

/-! ## The reverse transfer at `c = 0` (for non-vacuity) -/

section Rev
variable {H : Str → Str} {K : C45Cost.CoopT} {aS : State Formula Query → Nat} {lab : Nat → Res Formula Query → Bool}
  (hU : UpOK H K aS lab)
include hU

/-- Every C-4.12 record has a C-5 record with the same `isObs`, `work_H`, `‖ā‖`, `R`-charges and
`n`; at an observer call C-5's `obs_H` is C-4.12's plus `‖ā‖`. -/
theorem rec_up_mem {R : RefModel} {cw : Nat} {ρ : SRun} {e : C45Cost.EvRec}
    (he : e ∈ C412.CostE.coopRecordsE R K cw ρ) :
    ∃ e5 ∈ coopRecords5 H R (upK H K aS lab) cw ρ, e5.isObs = e.isObs ∧ e5.h = e.h ∧ e5.ca = e.ca ∧
      e5.r = e.r ∧ e5.n = e.n ∧ e5.obs = e.obs + (if e.isObs then e.ca else 0) := by
  have hR : C412.CostE.coopRecordsE R K cw ρ = (ZE R K cw ρ).map (fun e =>
      let c := C412.CostE.evChargesE K (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) e.1.1 e.1.2
      (⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, e.2.2.1, min e.2.1 e.2.2.2⟩ : C45Cost.EvRec)) := rfl
  rw [hR] at he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  refine ⟨_, by rw [coopRecords5_up hU]; exact List.mem_map_of_mem hz, ?_⟩
  obtain ⟨eh, eca, eobs⟩ := evCharges5_up hU (wH cw (wRep R (C412.CostE.inducedE K K.σ₀ ρ))) z.1.1 z.1.2
  unfold rec5
  simp only [eh, eca, eobs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

/-- At `c = 0` the C-5 check implies C-4.12's (`gradeCoopE`). -/
theorem gradeCoopE_of_5_zero {R : RefModel} {cw : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop5 H R (upK H K aS lab) cw 0 g ρ = true) : C412.CostE.gradeCoopE R K cw 0 g ρ = true := by
  obtain ⟨hlen, hall⟩ := gradeCoop5_sound H h
  have h0 : (upK H K aS lab).σ₀ = (E5 H).stUp K.σ₀ := rfl
  rw [h0, induced5_up hU] at hlen
  unfold C412.CostE.gradeCoopE
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨hlen, fun e he => ?_⟩
  obtain ⟨e5, he5, hob, hh, hca, hr, hn, hobs⟩ := rec_up_mem hU he
  have := hall e5 he5
  rw [hob, hh, hca, hr, hn, hobs] at this
  simp only [Nat.zero_mul, Nat.zero_add] at this ⊢
  split
  · rename_i hb; simp only [hb, ↓reduceIte] at this; simp only [decide_eq_true_eq]; omega
  · rename_i hb; simp only [hb, Bool.false_eq_true, ↓reduceIte] at this; simp only [decide_eq_true_eq]; exact this

end Rev

/-! ## `K_map` on C-5 -/

def kvSize5 (F : List (Fact Formula Query)) (m : Nat) : Nat :=
  ((dedup (rows F m)).map (fun t => 1 + (t.map (cellsV 64)).sum)).sum

def kLab5 : Nat → Res Formula Query → Bool := fun o r => match r with
  | .fail l => decide (o = 1 ∧ l = C43.P2.KMapRun.absentL)
  | .malformed => true
  | _ => false

/-- **`K_map`'s coop data on C-5** at the allocator choice `[m, o₁, o₂, c]`. -/
def KMapT5 (H : Str → Str) (m o1 o2 c : Nat) : CoopT5 :=
  upK H (C49.KMapTA m o1 o2 c) (fun σ => kvSize5 σ.F m) kLab5

theorem kmapT5_ok (H : Str → Str) (m o1 o2 c : Nat) :
    UpOK H (C49.KMapTA m o1 o2 c) (fun σ => kvSize5 σ.F m) kLab5 where
  wk := fun _ _ _ => rfl
  as := fun σ => by
    show kvSize5 (σ.F.map (E5 H).factUp) m = C45Cost.kvSizeF σ.F m
    unfold kvSize5 C45Cost.kvSizeF; rw [(E5 H).rows_up]
  lab := fun o r => by cases r <;> rfl

theorem kmapT5_σ₀ (H : Str → Str) (m o1 o2 c : Nat) : (KMapT5 H m o1 o2 c).σ₀ = σK5 m o1 o2 c := rfl

/-- `put ↦ τ(put)`, `remove ↦ τ(remove)` of `KMap5` at θ = [[m, o₁, o₂, c]]; observers `get`, `keys`
are the embedded `Q_get`, `Q_keys` on `Map = m`. -/
theorem kmapT5_tau (H : Str → Str) (m o1 o2 c : Nat) :
    (KMapT5 H m o1 o2 c).tau 0 = some ((KMap5 H).tau (thK5 m o1 o2 c) .put) ∧
    (KMapT5 H m o1 o2 c).tau 1 = some ((KMap5 H).tau (thK5 m o1 o2 c) .remove) ∧
    (KMapT5 H m o1 o2 c).obsQ 2 = some (Query.up (C44.Acc.qGetM m), .proj 0) ∧
    (KMapT5 H m o1 o2 c).obsQ 3 = some (Query.up (C44.Acc.qKeysM m), .proj 0) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **MC-T22(a-coop) on C-5 (RC-22)**: for every allocator of FS-0's class `Adm5`, `K_map`
instantiates on `L5 H E₅^{64}` with σ₀ = `σK5 M`, and C-5's coop check — FS-12.9 with Δ7's
additive allowance, E₅ charges at `w_H`, A6-w, M8-4 observer `space_H` — holds from σ₀ for every
`c_w ≥ 1` and every S-run of `S_KV`, with `c = 32`. -/
theorem kmap_grade_coop5 (H : Str → Str) {A : Alloc5 Formula Query} (hA : Adm5 (LK H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      instantiate5 (LK H) genesis (KMap5 H).toTmpl5 A = some (thK5 m o1 o2 c, σK5 m o1 o2 c) ∧
      (KMapT5 H m o1 o2 c).σ₀ = σK5 m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, C47Cost.KVStep s) →
        gradeCoop5 H C47Cost.RHash7 (KMapT5 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) ρ = true := by
  obtain ⟨m, o1, o2, c, hg, hI⟩ := instantiate_KMap5 H hA
  refine ⟨m, o1, o2, c, hg, hI, rfl, fun cw hcw ρ hρ => ?_⟩
  apply gradeCoop5_of_SE (kmapT5_ok H m o1 o2 c) (by decide)
  rw [C412.CostE.gradeCoopSE_eq (C411.Cost.kmapTA_agree hg) (C412.CostE.kmapTA_ktc hg)]
  exact C49.kmap_grade_coopS hg cw hcw ρ hρ

/-- Non-vacuity on C-5: at `[20, 21, 22, 23]` F-016's `ρ₁` passes C-5's check at `c = 32` and fails
it at `c = 0`. -/
theorem kmap_coop5_nonvacuous (H : Str → Str) :
    C44.Acc.Gd 20 21 22 23 ∧
    gradeCoop5 H C47Cost.RHash7 (KMapT5 H 20 21 22 23) 1 C47Cost.cMap (fun _ => 1) C45Cost.ρ1 = true ∧
    gradeCoop5 H C47Cost.RHash7 (KMapT5 H 20 21 22 23) 1 0 (fun _ => 1) C45Cost.ρ1 = false := by
  have hg : C44.Acc.Gd 20 21 22 23 := by unfold C44.Acc.Gd; decide
  have e := C412.CostE.gradeCoopSE_eq (C411.Cost.kmapTA_agree hg) (C412.CostE.kmapTA_ktc hg)
  refine ⟨hg, gradeCoop5_of_SE (kmapT5_ok H 20 21 22 23) (by decide) ?_, ?_⟩
  · rw [e]; exact C49.kmap_grade_coopS hg 1 (Nat.le_refl 1) C45Cost.ρ1 C47Cost.ρ1_kv
  · apply Bool.eq_false_iff.2
    intro h
    have h' := gradeCoopE_of_5_zero (kmapT5_ok H 20 21 22 23) h
    rw [C412.CostE.gradeCoopE_eq (C411.Cost.kmapTA_agree hg) (C412.CostE.kmapTA_ktc hg)] at h'
    rw [C49.kmapTA_other_nonvacuous.2.2] at h'
    exact Bool.false_ne_true h'

/-! ## `K_slowfail` on C-5 -/

/-- `K_slowfail`'s `remove` code on C-5 (guard `γ`, label `absent`), the embedding of C-4.7's. -/
def codeRemoveSF5 (H : Str → Str) : Code Formula Query := (E5 H).codeUp (C47Cost.codeRemoveSF 7)

/-- σ₀ of `K_slowfail` on C-5 (allocator choice `[7, 8, 9, 10]`). -/
def σsf5 (H : Str → Str) : State Formula Query := (E5 H).stUp C47Cost.σsf

theorem σsf5_op (H : Str → Str) : findOp (σsf5 H).F 9 = some (codeRemoveSF5 H) := by
  unfold σsf5 codeRemoveSF5
  rw [Emb.stUp_F, (E5 H).findOp_up]
  rfl

/-- **`K_slowfail`'s script commits on C-5** (as an embedded repaired batch) with post-state `σsf5`. -/
theorem scriptSF_run5 (H : Str → Str) :
    metaCommitP (LK H) genesis C44.Acc.pK (C47Cost.scriptSF.map (E5 H).mopRUp) [7, 8, 9, 10] =
      .ok (σsf5 H) [7, 8, 9, 10] := by
  have h := metaCommitR_up_L0E5 H C43.genesis C44.Acc.pK C47Cost.scriptSF [7, 8, 9, 10]
  have hr := C412.CostE.scriptSF_runE
  have e0 : (E5 H).stUp (C43.genesis : C43.State C43.Formula C43.Query) = genesis := rfl
  rw [e0] at h
  rw [h]
  revert hr
  cases C49.metaCommitRL C412.L0E C43.genesis C44.Acc.pK C47Cost.scriptSF [7, 8, 9, 10] with
  | ok σ M =>
    intro hr
    simp only [decide_eq_true_eq] at hr
    obtain ⟨hF, hal, rfl⟩ := hr
    obtain ⟨F, al⟩ := σ
    simp only at hF hal
    subst hF hal
    rfl
  | _ => intro hr; simp at hr

def KSFT5 (H : Str → Str) : CoopT5 := upK H C47Cost.KSFT (fun σ => kvSize5 σ.F 7) kLab5

theorem ksft5_ok (H : Str → Str) : UpOK H C47Cost.KSFT (fun σ => kvSize5 σ.F 7) kLab5 where
  wk := fun _ _ _ => rfl
  as := fun σ => by
    show kvSize5 (σ.F.map (E5 H).factUp) 7 = C45Cost.kvSizeF σ.F 7
    unfold kvSize5 C45Cost.kvSizeF; rw [(E5 H).rows_up]
  lab := fun o r => by cases r <;> rfl

theorem ksft5_σ₀ (H : Str → Str) : (KSFT5 H).σ₀ = σsf5 H := rfl

/-- **MC-T22(c) on C-5 with the allowance (RC-22)**: for every `c_w ≥ 1` and every `c`, the coop run
of `N` `put`s with distinct keys followed by `remove(k*)` of an absent key is fully induced on C-5's
machine, and its last event violates `work_H ≤ c·(time_R + 1) + c·‖ā_t‖` once
`c·(3 + 2·cells₁(k*)) < (N+1)⁶`. -/
theorem slowfail_work_violation5 (H : Str → Str) (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    induced5 H (KSFT5 H) (KSFT5 H).σ₀ (C47Cost.ρSF ps kstar) = C47Cost.ρSF ps kstar ∧
      ∃ e ∈ coopRecords5 H C47Cost.RHash7 (KSFT5 H) cw (C47Cost.ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1) + c * e.ca := by
  have hU := ksft5_ok H
  obtain ⟨hind, e, he, hob, hw⟩ := Quintessence.C5X.SlowfailCa.slowfail_work_violation_ca cw c hcw ps hnd kstar hks hN
  have hK := C411.Cost.ksft_agree
  have hX := C412.CostE.ksft_ktc
  refine ⟨?_, ?_⟩
  · show induced5 H (KSFT5 H) ((E5 H).stUp C47Cost.KSFT.σ₀) _ = _
    rw [KSFT5, induced5_up hU, C412.CostE.inducedE_eq hK hX _ _ hK.init]; exact hind
  · rw [← C412.CostE.coopRecordsE_eq hK hX] at he
    obtain ⟨e5, he5, h1, h2, h3, h4, h5, -⟩ := rec_up_mem hU he
    exact ⟨e5, he5, by rw [h1, hob], by rw [h2, h3, h4, h5]; exact hw⟩

theorem slowfail_grade_false5 (H : Str → Str) (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeCoop5 H C47Cost.RHash7 (KSFT5 H) cw c (fun _ => 1) (C47Cost.ρSF ps kstar) = false := by
  obtain ⟨_, e, he, hob, hw⟩ := slowfail_work_violation5 H cw c hcw ps hnd kstar hks hN
  apply Bool.eq_false_iff.2
  intro hg
  have := (gradeCoop5_sound H hg).2 e he
  rw [hob] at this
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  exact hw this.1

/-- "For all large `N`" on C-5: `N ≥ c·(3 + 2·cells₁(k*))` distinct keys suffice. -/
theorem slowfail_large_N5 (H : Str → Str) (cw c : Nat) (hcw : 1 ≤ cw) (kstar : Str) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (hks : kstar ∉ ps.map Prod.fst)
    (hlen : c * (3 + 2 * cellsV 1 (.str kstar)) ≤ ps.length) :
    gradeCoop5 H C47Cost.RHash7 (KSFT5 H) cw c (fun _ => 1) (C47Cost.ρSF ps kstar) = false := by
  apply slowfail_grade_false5 H cw c hcw ps hnd kstar hks
  have : ps.length + 1 ≤ (ps.length + 1) ^ 6 := by
    have := Nat.pow_le_pow_right (n := ps.length + 1) (by omega) (show 1 ≤ 6 by omega)
    simpa using this
  omega

theorem slowfail_instance5 (H : Str → Str) :
    gradeCoop5 H C47Cost.RHash7 (KSFT5 H) 1 1 (fun _ => 1) (C47Cost.ρSF [([97], [98])] [99]) = false :=
  slowfail_grade_false5 H 1 1 (Nat.le_refl 1) [([97], [98])] (by decide) [99] (by decide) (by decide)

end Quintessence.C5.Coop
