import Quintessence.C44.Accommodation2.TBAcc

/-!
# `acc_tb`: `A^{frozen, transparent, strict}(F₄.₄, M, σ_g, S_TB)` via `K_tb` (F-015)

Status: **Machine-checked.**

* `acc_tb : Acc mrunR .frozen .transparent .strict genesis STB` (every admissible
  state-based allocator) and `acc_tb_hist : AccH …` (FS-0 history-based allocators);
  κ is transparent, **not** strictly transparent: `V_K = {Row, Total} ≠ V_S = {Row}`
  (the maintained `Total` head is template state outside `η(τ_S)`).
* `tb_nonvacuous`: `AdmAlloc Alloc0`; under every admissible allocator a non-owner's
  `insert("k", 5)` reaches a state with a fresh entity and `Total = 5`; at `σ₀` the
  failure branch (`update` of an absent entity) is live.
* FS-13 obligations for `S_TB`: `STB_total`, `STB_detFail`, `STB_entsOK`,
  `STB_closedA`, `STB_permClosed`.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

/-- **`acc_tb`**: `S_TB` (with the maintained `Total`) is accommodated by `K_tb` on
Model-C4.4, for every admissible allocator; frozen, transparent, strict. -/
theorem acc_tb : Acc mrunR .frozen .transparent .strict genesis STB := by
  refine ⟨KTB, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiate_KTB hA
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := Steps.single (.mc pK _ _ hrun)
  have hsub : ∀ σ, KReach mrunR A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3)) (σTB R T oI oU oD g1 g2 g3) σ →
      R0 R T oI oU oD g1 g2 g3 σ := fun σ h => steps_of_kreach h
  refine ⟨thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, hI, a0_tb hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4_core hg hr0 hsub, ?_, fun _ => ⟨t1_core hg hr0 hsub, t2_tb⟩, (by intro h; cases h), lam_tb⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

theorem instantiateH_KTB {A : HAllocator} (hA : HAdm A) :
    ∃ R T oI oU oD g1 g2 g3, GdTB [R, T, oI, oU, oD, g1, g2, g3] ∧
      metaCommitR genesis pK scriptTB [R, T, oI, oU, oD, g1, g2, g3] =
        .ok (σTB R T oI oU oD g1 g2 g3) [R, T, oI, oU, oD, g1, g2, g3] ∧
      runScriptH A tslots [] genesis [] KTB.script =
        some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, [(genesis, .mc pK scriptTB)]) := by
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hM, hg, hrun⟩ := script_runTB (hA.1 [] genesis pK scriptTB)
  refine ⟨R, T, oI, oU, oD, g1, g2, g3, hM ▸ hg, hM ▸ hrun, ?_⟩
  simp only [KTB, runScriptH, slots_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren]
  rw [hrun, hM]
  rfl

/-- **`acc_tb` with FS-0's history-based allocators.** -/
theorem acc_tb_hist : AccH .frozen .transparent .strict genesis STB := by
  refine ⟨KTB, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiateH_KTB hA
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := Steps.single (.mc pK _ _ hrun)
  refine ⟨thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, _, hI, ?_⟩
  have hsub : ∀ σ, (∃ h, KReachH A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3))
      [(genesis, .mc pK scriptTB)] (σTB R T oI oU oD g1 g2 g3) h σ) → R0 R T oI oU oD g1 g2 g3 σ :=
    fun σ ⟨_, hk⟩ => steps_of_kreachH hk
  refine ⟨a0_tb hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub, a4_core hg hr0 hsub, ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_tb⟩, (by intro h; cases h), lam_tb⟩
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)

/-- `V_K ≠ V_S`: the template is transparent but **not** strictly transparent. -/
theorem tb_not_strict {R T oI oU oD g1 g2 g3 : Nat} (hRT : R ≠ T) :
    ¬ SetEq (KTB.VKθ (thT R T oI oU oD g1 g2 g3)) (KTB.VS (thT R T oI oU oD g1 g2 g3)) := by
  intro h
  rw [VK_eq, VS_eq] at h
  have := (h T).1 (by simp)
  simp at this; exact hRT this.symm

/-! ## Non-vacuity -/

theorem invoke_ins_inadm {R T oI oU oD : Nat} {F : List FactL} (hK : TF R T oI oU oD F) (alloc : List Nat)
    (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat)
    (hnk : ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R)
    (hadm : admissible L0 ⟨F, alloc⟩ (litsI oI [.str k, .int d] []) [zf (0, [])] = false) :
    invoke L0 ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .inadmissible := by
  apply invoke_eq_inadm hK.opI rfl (tooBig_zero rfl F) (by simp [argIdents, Val.ident?])
  · have : eval (gDupF R) (progS F [R, T]) (P0of p [.str k, .int d] []) = true :=
      (eval_gDup_iff P0_args0).2 (by rw [progS_R]; exact hnk)
    simp [firstFail, codeIns, L0, this]
  · rw [zs_ins]; exact hadm

theorem tb_nonvacuous :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ R T oI oU oD g1 g2 g3,
      instantiate mrunR genesis KTB A = some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3) ∧
      (∃ σ₁ z, KReach mrunR A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3)) (σTB R T oI oU oD g1 g2 g3) σ₁ ∧
        z ∈ STB.ents (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ₁) ∧
        [Val.id z, .str [107], .int 5] ∈ KTB.alpha (thT R T oI oU oD g1 g2 g3) σ₁ ROW ∧
        [Val.int 5] ∈ rows σ₁.F T) ∧
      (∀ p zf, invoke L0 (σTB R T oI oU oD g1 g2 g3) p oU [.id R, .int 0] [] zf = .fail absentL) := by
  refine ⟨admAlloc_A0, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiate_KTB hA
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := Steps.single (.mc pK _ _ hrun)
  obtain ⟨_, hK0, _, _⟩ := tinv hg hr0 (Steps.refl _)
  have hempty : rows (σTB R T oI oU oD g1 g2 g3).F R = [] := by simp [σTB, FTB, rows]
  refine ⟨R, T, oI, oU, oD, g1, g2, g3, hI, ?_, fun p zf => ?_⟩
  · obtain ⟨zf1, hzf1⟩ : ∃ f, f = A.inv (σTB R T oI oU oD g1 g2 g3) 2 oI [.str [107], .int 5] [] := ⟨_, rfl⟩
    have hnk : ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧
        [r, .str [107], v] ∈ rows (σTB R T oI oU oD g1 g2 g3).F R := by rw [hempty]; simp
    have hadm : admissible L0 ⟨(σTB R T oI oU oD g1 g2 g3).F, (σTB R T oI oU oD g1 g2 g3).alloc⟩
        (litsI oI [.str [107], .int 5] []) [zf1 (0, [])] = true := by
      cases h : admissible L0 ⟨(σTB R T oI oU oD g1 g2 g3).F, (σTB R T oI oU oD g1 g2 g3).alloc⟩
          (litsI oI [.str [107], .int 5] []) [zf1 (0, [])]
      · have := invoke_ins_inadm hK0 _ 2 [107] 5 zf1 hnk h
        rw [hzf1] at this
        exact absurd this (hA.2 _ 2 oI [.str [107], .int 5] [])
      · rfl
    have h1 := invoke_ins 2 [107] 5 zf1 _ hK0 _ hnk hadm
    obtain ⟨σ1, hσ1⟩ : ∃ s : St, s = ⟨FpOf (codeIns R T) 2 [.str [107], .int 5] [] zf1 (σTB R T oI oU oD g1 g2 g3).F,
        (σTB R T oI oU oD g1 g2 g3).alloc ++ [zf1 (0, [])]⟩ := ⟨_, rfl⟩
    rw [← hσ1] at h1
    have hk1 : KReach mrunR A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3)) (σTB R T oI oU oD g1 g2 g3) σ1 :=
      .step .refl trivial (κ := .inv 2 oI [.str [107], .int 5] []) (outs := [[[.id (zf1 (0, []))]]]) (by
        show (match invoke L0 (σTB R T oI oU oD g1 g2 g3) 2 oI [.str [107], .int 5] []
            (A.inv (σTB R T oI oU oD g1 g2 g3) 2 oI [.str [107], .int 5] []) with
          | .ok σ' _ outs => some (σ', outs) | _ => none) = _
        rw [← hzf1]
        show (match invoke L0 ⟨(σTB R T oI oU oD g1 g2 g3).F, (σTB R T oI oU oD g1 g2 g3).alloc⟩ 2 oI
            [.str [107], .int 5] [] zf1 with
          | .ok σ' _ outs => some (σ', outs) | _ => none) = _
        rw [h1])
    have hrow : [Val.id (zf1 (0, [])), .str [107], .int 5] ∈ rows σ1.F R := by
      rw [hσ1]; exact (rowsR_ins 2 [107] 5 zf1 _ hK0 _).2 (Or.inr rfl)
    refine ⟨σ1, zf1 (0, []), hk1, ?_, hrow, ?_⟩
    · exact mem_tbEnts.2 ⟨_, hrow, rfl⟩
    · rw [hσ1]
      refine (rowsT_ins 2 [107] 5 zf1 _ hK0 _).2 ?_
      rw [hempty, sumSet_nil]; rfl
  · have hR : R ∈ (σTB R T oI oU oD g1 g2 g3).alloc := by simp [σTB]
    exact invoke_upd_absent p R zf _ hK0 _ 0 hR (by rw [hempty]; simp)

/-! ## FS-13 obligations for `S_TB` -/

section Obl
variable {s : SSt}

theorem sigma_typed (hs : STB.Sigma s) : Typ3 (s ROW) := fun t ht =>
  typ3_of (by simpa [STB] using hs.2.1 ROW (by simp [STB]) t ht)

theorem sigma_fn (hs : STB.Sigma s) : Fn1s (s ROW) :=
  eval_inv1F_iff.1 (hs.2.2 (inv1F .pre ROW) (by simp [STB]))

theorem sigma_key (hs : STB.Sigma s) : Key2s (s ROW) :=
  eval_inv2F_iff.1 (hs.2.2 (inv2F .pre ROW) (by simp [STB]))

theorem sigma_of {s' : SSt} (h0 : ∀ r, r ≠ ROW → s' r = []) (hT : Typ3 (s' ROW)) (hf : Fn1s (s' ROW))
    (hk : Key2s (s' ROW)) : STB.Sigma s' := by
  refine ⟨fun r hr => h0 r (by simpa [STB] using hr), fun r hr t ht => ?_, fun I hI => ?_⟩
  · have hr' : r = ROW := by simpa [STB] using hr
    subst hr'
    obtain ⟨i, a, b, rfl⟩ := hT t ht
    rfl
  · simp only [STB, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl
    · exact eval_inv1F_iff.2 hf
    · exact eval_inv2F_iff.2 hk

theorem head_unique (hs : STB.Sigma s) {x : Nat} {k : Val} {v0 : Val} (hp : [.id x, k, v0] ∈ s ROW) {t : List Val}
    (ht : t ∈ s ROW) : t.head? = some (.id x) ↔ t = [.id x, k, v0] := by
  obtain ⟨i, a, b, rfl⟩ := sigma_typed hs t ht
  obtain ⟨i', a', b', e⟩ := sigma_typed hs _ hp
  simp only [List.cons.injEq, Val.id.injEq] at e
  obtain ⟨rfl, rfl, rfl, _⟩ := e
  constructor
  · intro h
    simp only [List.head?_cons, Option.some.injEq, Val.id.injEq] at h; subst h
    obtain ⟨e1, e2⟩ := sigma_fn hs _ _ _ _ _ rfl rfl rfl rfl rfl ht hp
    rw [e1, e2]
  · intro h; simp at h; rw [h.1]; rfl

theorem fresh_ent (s : SSt) : sumN (tbEnts s) + 1 ∉ tbEnts s := fun h => by
  have := le_sumN h; omega

theorem STB_total : STB.total := by
  intro s hs o arg hsort
  cases o with
  | insert =>
    obtain ⟨k, d, rfl⟩ := args_si hsort
    by_cases hd : ∃ r v', [r, Val.str k, v'] ∈ s ROW
    · exact ⟨_, .str k, .int d, rfl, Or.inl ⟨hd, rfl⟩⟩
    · refine ⟨_, .str k, .int d, rfl, Or.inr ⟨hd, sumN (tbEnts s) + 1,
        fun q => if q = ROW then s ROW ++ [[.id (sumN (tbEnts s) + 1), .str k, .int d]] else s q,
        fresh_ent s, rfl, fun t => ?_, fun q hq => ?_⟩⟩
      · simp
      · simp only [hq, ↓reduceIte]; exact SetEq.refl _
  | update =>
    obtain ⟨x, d, rfl⟩ := args_ii hsort
    by_cases hp : ∃ k v0, [Val.id x, k, v0] ∈ s ROW
    · obtain ⟨k, v0, hm⟩ := hp
      refine ⟨_, .id x, .int d, rfl, Or.inr ⟨⟨k, v0, hm⟩,
        fun q => if q = ROW then (s ROW).filter (fun t => decide (t.head? ≠ some (.id x))) ++ [[.id x, k, .int d]]
          else s q, rfl, fun t => ?_, fun q hq => ?_⟩⟩
      · simp only [↓reduceIte, List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        apply or_congr Iff.rfl
        constructor
        · rintro rfl; exact ⟨k, v0, hm, rfl⟩
        · rintro ⟨k', v', hm', rfl⟩
          have := (head_unique hs hm hm').1 rfl
          simp only [List.cons.injEq] at this
          rw [this.2.1]
      · simp only [hq, ↓reduceIte]; exact SetEq.refl _
    · exact ⟨_, .id x, .int d, rfl, Or.inl ⟨hp, rfl⟩⟩
  | delete =>
    obtain ⟨x, rfl⟩ := args_i hsort
    by_cases hp : ∃ k v0, [Val.id x, k, v0] ∈ s ROW
    · refine ⟨_, .id x, rfl, Or.inr ⟨hp,
        fun q => if q = ROW then (s ROW).filter (fun t => decide (t.head? ≠ some (.id x))) else s q,
        rfl, fun t => ?_, fun q hq => ?_⟩⟩
      · simp
      · simp only [hq, ↓reduceIte]; exact SetEq.refl _
    · exact ⟨_, .id x, rfl, Or.inl ⟨hp, rfl⟩⟩

theorem STB_detFail : STB.detFail := by
  intro s o arg ℓ out hf ho
  cases o with
  | insert =>
    obtain ⟨k, v, he, h⟩ := hf
    obtain ⟨k', v', he', h'⟩ := ho
    rw [he] at he'; simp only [List.cons.injEq, and_true] at he'; obtain ⟨rfl, rfl⟩ := he'
    rcases h with ⟨hd, e⟩ | ⟨_, _, _, _, h, _⟩
    · injection e with e; subst e
      rcases h' with ⟨_, rfl⟩ | ⟨hn, _⟩
      · rfl
      · exact absurd hd hn
    · cases h
  | update =>
    obtain ⟨x, v, he, h⟩ := hf
    obtain ⟨x', v', he', h'⟩ := ho
    rw [he] at he'; simp only [List.cons.injEq, and_true] at he'; obtain ⟨rfl, rfl⟩ := he'
    rcases h with ⟨ha, e⟩ | ⟨_, _, h, _⟩
    · injection e with e; subst e
      rcases h' with ⟨_, rfl⟩ | ⟨hp, _⟩
      · rfl
      · exact absurd hp ha
    · cases h
  | delete =>
    obtain ⟨x, he, h⟩ := hf
    obtain ⟨x', he', h'⟩ := ho
    rw [he] at he'; simp only [List.cons.injEq, and_true] at he'; subst he'
    rcases h with ⟨ha, e⟩ | ⟨_, _, h, _⟩
    · injection e with e; subst e
      rcases h' with ⟨_, rfl⟩ | ⟨hp, _⟩
      · rfl
      · exact absurd hp ha
    · cases h

theorem STB_entsOK : STB.entsOK := by
  intro s hs r hr t ht i hi
  have hr' : r = ROW := by simpa [STB] using hr
  subst hr'
  obtain ⟨i', a, b, rfl⟩ := sigma_typed hs t ht
  simp at hi; subst hi
  exact mem_tbEnts.2 ⟨_, ht, rfl⟩

theorem STB_closedA : STB.closedA := by
  intro s hs o arg hsort s' ret hop
  have hT := sigma_typed hs
  have hF := sigma_fn hs
  have hKy := sigma_key hs
  have h0 : ∀ r, r ≠ ROW → s r = [] := fun r hr => hs.1 r (by simpa [STB] using hr)
  cases o with
  | insert =>
    obtain ⟨k, d, rfl⟩ := args_si hsort
    obtain ⟨k', v', he, h⟩ := hop
    simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
    rcases h with ⟨_, h⟩ | ⟨hnd, r, s'', hr, hout, hm, hq⟩
    · cases h
    cases hout
    have hrow : ∀ t ∈ s ROW, Val.id r ∉ t := by
      intro t ht hi
      obtain ⟨i, a, b, rfl⟩ := hT t ht
      simp at hi; subst hi
      exact hr (mem_tbEnts.2 ⟨_, ht, rfl⟩)
    have hT' : Typ3 (s' ROW) := by
      intro t ht
      rcases (hm t).1 ht with h | rfl
      · exact hT t h
      · exact ⟨_, _, _, rfl⟩
    refine sigma_of (fun q hq0 => setEq_nil ((hq q hq0).trans (by rw [h0 q hq0]; exact SetEq.refl _))) hT' ?_ ?_
    · apply fn_of_typ hT'
      intro i a b a' b' e1 e2
      rcases (hm _).1 e1 with e1 | e1 <;> rcases (hm _).1 e2 with e2 | e2
      · obtain ⟨x1, y1⟩ := hF _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2
        simp at x1 y1; exact ⟨x1, y1⟩
      · simp only [List.cons.injEq, Val.id.injEq] at e2; exact absurd (by rw [e2.1]; simp) (hrow _ e1)
      · simp only [List.cons.injEq, Val.id.injEq] at e1; exact absurd (by rw [e1.1]; simp) (hrow _ e2)
      · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, Val.int.injEq] at e1 e2
        exact ⟨e1.2.1.trans e2.2.1.symm, e1.2.2.1.trans e2.2.2.1.symm⟩
    · apply key_of_typ hT'
      intro i i' a b b' e1 e2
      rcases (hm _).1 e1 with e1 | e1 <;> rcases (hm _).1 e2 with e2 | e2
      · have := hKy _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2; simpa using this
      · simp only [List.cons.injEq, Val.str.injEq] at e2; rw [e2.2.1] at e1; exact absurd ⟨_, _, e1⟩ hnd
      · simp only [List.cons.injEq, Val.str.injEq] at e1; rw [e1.2.1] at e2; exact absurd ⟨_, _, e2⟩ hnd
      · simp only [List.cons.injEq, Val.id.injEq] at e1 e2; rw [e1.1, e2.1]
  | update =>
    obtain ⟨x, d, rfl⟩ := args_ii hsort
    obtain ⟨x', v', he, h⟩ := hop
    simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
    rcases h with ⟨_, h⟩ | ⟨⟨k0, v0, hp⟩, s'', hout, hm, hq⟩
    · cases h
    cases hout
    obtain ⟨i0, a0, b0, e0⟩ := hT _ hp
    simp only [List.cons.injEq, Val.id.injEq] at e0
    obtain ⟨rfl, rfl, rfl, _⟩ := e0
    have hm' : ∀ t, t ∈ s' ROW ↔ (t ∈ s ROW ∧ t.head? ≠ some (.id x)) ∨ t = [.id x, .str a0, .int d] := by
      intro t
      rw [hm]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨k, v, hk, rfl⟩
        have := (head_unique hs hp hk).1 rfl
        simp only [List.cons.injEq] at this
        rw [this.2.1]
      · rintro rfl; exact ⟨_, _, hp, rfl⟩
    have hT' : Typ3 (s' ROW) := by
      intro t ht
      rcases (hm' t).1 ht with ⟨h, _⟩ | rfl
      · exact hT t h
      · exact ⟨_, _, _, rfl⟩
    refine sigma_of (fun q hq0 => setEq_nil ((hq q hq0).trans (by rw [h0 q hq0]; exact SetEq.refl _))) hT' ?_ ?_
    · apply fn_of_typ hT'
      intro i a b a' b' e1 e2
      rcases (hm' _).1 e1 with ⟨e1, n1⟩ | e1 <;> rcases (hm' _).1 e2 with ⟨e2, n2⟩ | e2
      · obtain ⟨x1, y1⟩ := hF _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2
        simp at x1 y1; exact ⟨x1, y1⟩
      · simp only [List.cons.injEq, Val.id.injEq] at e2; rw [e2.1] at n1; exact absurd rfl n1
      · simp only [List.cons.injEq, Val.id.injEq] at e1; rw [e1.1] at n2; exact absurd rfl n2
      · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, Val.int.injEq] at e1 e2
        exact ⟨e1.2.1.trans e2.2.1.symm, e1.2.2.1.trans e2.2.2.1.symm⟩
    · apply key_of_typ hT'
      intro i i' a b b' e1 e2
      rcases (hm' _).1 e1 with ⟨e1, n1⟩ | e1 <;> rcases (hm' _).1 e2 with ⟨e2, n2⟩ | e2
      · have := hKy _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2; simpa using this
      · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq] at e2
        rw [e2.2.1] at e1
        have := hKy _ _ _ _ _ rfl rfl rfl rfl rfl e1 hp
        simp at this; rw [this] at n1; exact absurd rfl n1
      · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq] at e1
        rw [e1.2.1] at e2
        have := hKy _ _ _ _ _ rfl rfl rfl rfl rfl e2 hp
        simp at this; rw [this] at n2; exact absurd rfl n2
      · simp only [List.cons.injEq, Val.id.injEq] at e1 e2; rw [e1.1, e2.1]
  | delete =>
    obtain ⟨x, rfl⟩ := args_i hsort
    obtain ⟨x', he, h⟩ := hop
    simp only [List.cons.injEq, and_true] at he; subst he
    rcases h with ⟨_, h⟩ | ⟨_, s'', hout, hm, hq⟩
    · cases h
    cases hout
    have hT' : Typ3 (s' ROW) := fun t ht => hT t ((hm t).1 ht).1
    refine sigma_of (fun q hq0 => setEq_nil ((hq q hq0).trans (by rw [h0 q hq0]; exact SetEq.refl _))) hT'
      (fun r k v k' v' a b c d e h1 h2 => hF r k v k' v' a b c d e ((hm _).1 h1).1 ((hm _).1 h2).1)
      (fun r r' k v v' a b c d e h1 h2 => hKy r r' k v v' a b c d e ((hm _).1 h1).1 ((hm _).1 h2).1)

theorem STB_permClosed : STB.permClosed := by
  intro π hπ s hs
  have hT := sigma_typed hs
  have hren : ∀ t, t ∈ (s.ren π) ROW ↔ ∃ u ∈ s ROW, t = u.map (Val.ren π) := by
    intro t; show t ∈ renLL π (s ROW) ↔ _
    unfold renLL; rw [List.mem_map]
    exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, he.symm⟩, fun ⟨u, hu, he⟩ => ⟨u, hu, he.symm⟩⟩
  have hmem : ∀ i k v, [Val.id i, .str k, .int v] ∈ (s.ren π) ROW ↔
      ∃ i0, π i0 = i ∧ [Val.id i0, .str k, .int v] ∈ s ROW := by
    intro i k v
    rw [hren]
    constructor
    · rintro ⟨u, hu, he⟩
      obtain ⟨i0, a, b, rfl⟩ := hT u hu
      simp [Val.ren] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨i0, rfl, hu⟩
    · rintro ⟨i0, rfl, hu⟩
      exact ⟨_, hu, by simp [Val.ren]⟩
  have hT' : Typ3 ((s.ren π) ROW) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := (hren t).1 ht
    obtain ⟨i0, a, b, rfl⟩ := hT u hu
    exact ⟨π i0, a, b, by simp [Val.ren]⟩
  refine sigma_of (fun r hr => ?_) hT' ?_ ?_
  · show renLL π (s r) = []
    rw [hs.1 r (by simpa [STB] using hr)]; rfl
  · apply fn_of_typ hT'
    intro i a b a' b' e1 e2
    obtain ⟨i1, rfl, h1⟩ := (hmem _ _ _).1 e1
    obtain ⟨i2, he, h2⟩ := (hmem _ _ _).1 e2
    have := hπ _ _ he; subst this
    obtain ⟨x1, y1⟩ := sigma_fn hs _ _ _ _ _ rfl rfl rfl rfl rfl h1 h2
    simp at x1 y1; exact ⟨x1, y1⟩
  · apply key_of_typ hT'
    intro i i' a b b' e1 e2
    obtain ⟨i1, rfl, h1⟩ := (hmem _ _ _).1 e1
    obtain ⟨i2, rfl, h2⟩ := (hmem _ _ _).1 e2
    have := sigma_key hs _ _ _ _ _ rfl rfl rfl rfl rfl h1 h2
    simp at this; rw [this]

end Obl

end Quintessence.C44.Acc2
