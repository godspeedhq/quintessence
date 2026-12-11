import Quintessence.C44.Accommodation2.TRAcc

/-!
# `K_tr`: history-based allocators and non-vacuity (F-015, MC-T24)

Status: **Machine-checked.**

* `acc_tr_hist : AccH .frozen .strict .strict genesis STR` — MC-T24 with FS-0's
  history-based allocators (`HAllocator`, `runScriptH`, `KReachH`, `A2On`, `A5On`),
  from the same choice-free cores as `acc_tr`.
* `tr_nonvacuous`: `AdmAlloc Alloc0`; under **every** admissible allocator the script
  succeeds, and a run by principal 2 (not `p_K`) reaches a state where a fresh node `x`
  is the first child of the root `z` (`Child(z, 0, x)`); at `σ₁` the A3(b) failure branch
  is live (`deleteLeaf(z)` fails with `isRoot` for every principal and choice).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc (HAllocator HAdm runScriptH KReachH AccH admC_of_runCH steps_of_kreachH
  admC_of_runC steps_of_kreach)
open Quintessence.C44.Acc2

/-! ## History-based allocators -/

theorem instantiateH_KTR {A : HAllocator} (hA : HAdm A) :
    ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z h₀,
      GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc ∧
      metaCommitR genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      (∃ zf, invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf =
        .ok (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) [(0, [], z)] []) ∧
      runScriptH A trSlots [] genesis [] KTR.script =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z, h₀) := by
  have hadm := hA.1 [] genesis pK batchTR
  obtain ⟨hnd, h7, hl⟩ := adm_genesis hadm
  rw [nMints_batch] at hl
  match hM : A.mc [] genesis pK batchTR, hl, hnd, h7, hadm with
  | [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8], _, hnd, h7, hadm =>
    have hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := ⟨hnd, h7, rfl⟩
    have hrun := tr_installR hadm
    have hne := hA.2 ([] ++ [(genesis, Commit.mc pK batchTR)]) (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
    have hinv := tr_init_all hg hne
    refine ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, _,
      ([] ++ [(genesis, Commit.mc pK batchTR)] ++ [(σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8, Commit.inv pK oI [] [])] :
        List (St × Commit)),
      hg, init_fresh hg hne, hrun, ⟨_, hinv⟩, ?_⟩
    simp only [KTR, runScriptH, slots_ok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren1]
    show (match metaCommitR genesis pK batchTR (A.mc [] genesis pK batchTR) with
      | .ok σ' M => runScriptH A trSlots ([] ++ [(genesis, Commit.mc pK batchTR)]) σ' ([] ++ [M.map some])
          [.inv pK SINIT [] []]
      | _ => none) = _
    rw [hM, hrun]
    simp only [runScriptH]
    rw [show slotsOK trSlots ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some])
        (SCommit.idents (.inv pK SINIT [] [])) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    show (match invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv ([] ++ [(genesis, Commit.mc pK batchTR)]) (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) with
      | .ok σ' Z _ => runScriptH A trSlots
          ([] ++ [(genesis, Commit.mc pK batchTR)] ++ [(σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8, Commit.inv pK oI [] [])]) σ'
          ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some] ++
            [clauseIds Z (((findOp (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F oI).map
              (fun (c : Code Formula Query) => c.N.length)).getD 0)]) []
      | _ => none) = _
    rw [hinv, findOp_init hg]
    rfl

/-- **MC-T24 with FS-0's history-based allocators.** -/
theorem acc_tr_hist : AccH .frozen .strict .strict genesis STR := by
  refine ⟨KTR, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, h₀, hg, hz, hrun, ⟨zf, hinv⟩, hI⟩ :=
    instantiateH_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  refine ⟨thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
    h₀, hI, ?_⟩
  have hsub : ∀ σ, (∃ h, KReachH A .frozen KTR.pK (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
      h₀ (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) h σ) →
      Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ :=
    fun σ ⟨_, hk⟩ => steps_of_kreachH hk
  refine ⟨a0_tr hg hz, a1_core hg hr1 hsub hz, ?_, a3_core hg hr1 hsub, a4_core hg hr1 hsub, ?_,
    fun _ => ⟨t1_core hg hr1 hsub, t2_tr⟩, fun _ => by rw [vs_KTR]; exact SetEq.refl _, lam_KTR⟩
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a2_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a5_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)

/-! ## Non-vacuity -/

/-- The `∀A` of `acc_tr` is not vacuous; under **every** admissible allocator a run by
principal 2 (not `p_K`) inserts a fresh node `x` as the first child of the root `z`; and
at `σ₁` the A3(b) failure branch is live (`deleteLeaf(z)` fails with `isRoot`). -/
theorem tr_nonvacuous :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
      instantiate mrunR genesis KTR A =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) ∧
      (∃ σ₂ x, KReach mrunR A .frozen KTR.pK (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
          (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ₂ ∧
        x ∈ STR.ents (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ₂) ∧
        [Val.id z, .int 0, .id x] ∈ KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ₂ CHILD) ∧
      (∀ p zf, invoke L0 (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) p oD [.id z] [] zf = .fail isRootL) := by
  refine ⟨admAlloc_A0, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ := instantiate_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
  have hK0 := (trinv hg hr1 (Steps.refl _)).K
  have hzN : isN (rows (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F n) z :=
    ⟨[], by rw [mem_rows]; simp [σ1tr]⟩
  have hzR : [Val.id z] ∈ rows (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F r := by
    rw [mem_rows]; simp [σ1tr]
  have hza : z ∈ (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).alloc := by simp [σ1tr]
  refine ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hI, ?_, fun p zf =>
    invoke_del_fail p z zf hK0 hza (by rw [guards_del p z hK0, if_neg (not_not_intro hzN), if_pos hzR])⟩
  -- `insertChild(z, 0, "a")` by principal 2
  obtain ⟨zf1, hzf1⟩ : ∃ f, f = A.inv (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) 2 oS (aI z 0 [97]) [] :=
    ⟨_, rfl⟩
  have hb : (0 : Int) ≤ 0 ∧ ((0 : Int) = 0 ∨ occ (rows (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F c) z (0 - 1)) :=
    ⟨Int.le_refl 0, Or.inl rfl⟩
  have hadm : admissible L0 (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) (litsI oS (aI z 0 [97]) [])
      [zf1 (0, [])] = true := by
    cases h : admissible L0 (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) (litsI oS (aI z 0 [97]) []) [zf1 (0, [])]
    · have := invoke_ins_inadm 2 z 0 [97] zf1 hK0 hzN hb hza h
      rw [hzf1] at this
      exact absurd this (hA.2 _ 2 oS (aI z 0 [97]) [])
    · rfl
  have h1 := invoke_ins_ok 2 z 0 [97] zf1 hK0 hzN hb hza hadm
  refine ⟨⟨FpOf (codeIns n c) 2 (aI z 0 [97]) [] zf1 (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F,
      (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).alloc ++ [zf1 (0, [])]⟩, zf1 (0, []),
    .step .refl trivial (κ := .inv 2 oS (aI z 0 [97]) []) (outs := [[[.id (zf1 (0, []))]]]) ?_, ?_, ?_⟩
  · show (match invoke L0 (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) 2 oS (aI z 0 [97]) []
        (A.inv (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) 2 oS (aI z 0 [97]) []) with
      | .ok σ' _ outs => some (σ', outs) | _ => none) = _
    rw [← hzf1, h1]
  · show zf1 (0, []) ∈ entsTR _
    rw [mem_entsTR, alphaN]
    exact ⟨_, (rows_ins_n 2 z 0 [97] zf1 hK0).2 (Or.inr rfl)⟩
  · rw [alphaC, rows_ins_c 2 z 0 [97] zf1 hK0]
    exact List.mem_append_right _ (List.mem_singleton_self _)

end Quintessence.C44.AccTR
