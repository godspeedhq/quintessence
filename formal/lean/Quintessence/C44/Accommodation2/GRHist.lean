import Quintessence.C44.Accommodation2.GRAcc

/-!
# `K_gr`: history-based allocators, MC-T20's extra clauses, non-vacuity (F-015)

Status: **Machine-checked.**

* `acc_gr_hist : AccH .frozen .strict .strict genesis SGR` — MC-T20 with FS-0's
  history-based allocators (`HAllocator`, `runScriptH`, `KReachH`, `A2On`, `A5On` of
  F-013), from the same choice-free cores.
* `gr_absent` (MC-T20's extra clauses): at **every** K-reachable state (every allocator,
  every principal, every allocator choice), for every allocated Ident `x ∉ ents`
  (in particular `K`'s own head Idents, `gr_heads_not_ents`): `removeVertex(x)`,
  `addEdge(x, l, y)` and `addEdge(y, l, x)` fail with `λ(absent)` = `fail("absent")`
  for every allocator choice `zf`; `label(x) = ∅` and `outEdges(x) = ∅` (the
  observers' queries return no rows).
* `gr_nonvacuous`: `AdmAlloc Alloc0`; under **every** admissible allocator the script
  succeeds and a run (principal 2, not `p_K`) reaches a state with a vertex and an
  edge (a self-loop on the vertex minted by `addVertex`); at `σ₀` the failure branch of
  A3(b) is live (`removeVertex(Vtx)` fails with `absent`).
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccGR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc (pK HAllocator HAdm runScriptH KReachH AccH admC_of_runCH steps_of_kreachH
  admC_of_runC steps_of_kreach)
open Quintessence.C44.Acc2

/-! ## History-based allocators -/

theorem instantiateH_KGr {A : HAllocator} (hA : HAdm A) :
    ∃ v e aV rV aE rE c1 c2, GdG v e aV rV aE rE c1 c2 ∧
      metaCommitR genesis pK scriptG [v, e, aV, rV, aE, rE, c1, c2] =
        .ok (σG v e aV rV aE rE c1 c2) [v, e, aV, rV, aE, rE, c1, c2] ∧
      runScriptH A gslots [] genesis [] KGr.script =
        some (thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, [(genesis, .mc pK scriptG)]) := by
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hM, hg, hrun⟩ := scriptG_run (hA.1 [] genesis pK scriptG)
  refine ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hM ▸ hrun, ?_⟩
  simp only [KGr, runScriptH, slots_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren]
  rw [hrun, hM]
  rfl

/-- **MC-T20 with FS-0's history-based allocators.** -/
theorem acc_gr_hist : AccH .frozen .strict .strict genesis SGR := by
  refine ⟨KGr, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiateH_KGr hA
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := Steps.single (.mc pK _ _ hrun)
  refine ⟨thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, _, hI, ?_⟩
  have hsub : ∀ σ, (∃ h, KReachH A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2))
      [(genesis, .mc pK scriptG)] (σG v e aV rV aE rE c1 c2) h σ) → R0 v e aV rV aE rE c1 c2 σ :=
    fun σ ⟨_, hk⟩ => steps_of_kreachH hk
  refine ⟨a0_gr hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub, a4_core hg hr0 hsub, ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_gr⟩, fun _ => strict_gr, lam_gr⟩
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)

/-! ## MC-T20's extra clauses -/

section Absent
variable {v e aV rV aE rE c1 c2 : Nat} (hg : GdG v e aV rV aE rE c1 c2)
  (hr0 : Reachable (σG v e aV rV aE rE c1 c2))
include hg hr0

/-- **MC-T20 (absent-entity clauses), choice-free form**: on every state reachable from
`σ₀` by admitted commits, for every allocated `x ∉ ents`. -/
theorem absent_core {σ : St} (hs : R0 v e aV rV aE rE c1 c2 σ) {x : Nat} (hx : x ∈ σ.alloc)
    (hn : x ∉ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ)) :
    (∀ p zf, invoke L0 σ p (KGr.inst (thG v e aV rV aE rE c1 c2) (KGr.tau .removeVertex)) [.id x] [] zf =
      .fail absentL) ∧
    (∀ p l y zf, y ∈ σ.alloc →
      invoke L0 σ p (KGr.inst (thG v e aV rV aE rE c1 c2) (KGr.tau .addEdge)) [.id x, .str l, .id y] [] zf =
        .fail absentL ∧
      invoke L0 σ p (KGr.inst (thG v e aV rV aE rE c1 c2) (KGr.tau .addEdge)) [.id y, .str l, .id x] [] zf =
        .fail absentL) ∧
    evalQ (Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .label))
      (progS σ.F (KGr.VKθ (thG v e aV rV aE rE c1 c2))) (obsParams [.id x]) = [] ∧
    evalQ (Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .outEdges))
      (progS σ.F (KGr.VKθ (thG v e aV rV aE rE c1 c2))) (obsParams [.id x]) = [] := by
  have hK := (ginv hg hr0 hs).K
  have hp : ¬ ∃ l, [Val.id x, l] ∈ rows σ.F v := fun h => hn ((ents_alpha hK).2 h)
  refine ⟨fun p zf => invoke_remV_absent p x zf hK hp hx,
    fun p l y zf hy => ⟨invoke_addE_absent p x y l zf hK (fun h => hp h.1) hx hy,
      invoke_addE_absent p y x l zf hK (fun h => hp h.2) hy hx⟩, ?_, ?_⟩
  · rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .label) = qLabel v from rfl, VK_eq]
    apply List.eq_nil_iff_forall_not_mem.2
    intro t ht
    obtain ⟨l, _, hm, _, _⟩ := mem_qLabel.1 ht
    rw [progS_v hK.ve] at hm
    exact hp ⟨l, by simpa [obsParams] using hm⟩
  · rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .outEdges) = qOutE e from rfl, VK_eq]
    apply List.eq_nil_iff_forall_not_mem.2
    intro t ht
    obtain ⟨l, w, hl, hw, hm, _, _⟩ := mem_qOutE.1 ht
    rw [progS_e] at hm
    obtain ⟨⟨a, _, h1⟩, _⟩ := hK.ends (.id x) l w rfl hl hw (by simpa [obsParams] using hm)
    exact hp ⟨a, h1⟩

/-- `K`'s own head Idents are never vertices (they are registered relations). -/
theorem heads_not_ents {σ : St} (hs : R0 v e aV rV aE rE c1 c2 σ) :
    ∀ h ∈ KGr.VKθ (thG v e aV rV aE rE c1 c2), h ∉ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) := by
  have hS := ginv hg hr0 hs
  intro h hh hin
  obtain ⟨l, hl⟩ := (ents_alpha hS.K).1 hin
  rw [VK_eq] at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact vnorel hg hr0 hs _ l hl _ _ _ _ (frozen_steps hr0 relV0 hs).1 rfl
  · exact vnorel hg hr0 hs _ l hl _ _ _ _ (frozen_steps hr0 relE0 hs).1 rfl

theorem heads_alloc {σ : St} (hs : R0 v e aV rV aE rE c1 c2 σ) :
    ∀ h ∈ KGr.VKθ (thG v e aV rV aE rE c1 c2), h ∈ σ.alloc := by
  have hS := ginv hg hr0 hs
  intro h hh
  rw [VK_eq] at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact ((inv_meta.1 _ hS.R).1 _ _ _ _ (frozen_steps hr0 relV0 hs).1).2
  · exact ((inv_meta.1 _ hS.R).1 _ _ _ _ (frozen_steps hr0 relE0 hs).1).2

end Absent

/-- **MC-T20, absent-entity clauses**, for every admissible allocator and every
K-reachable state (`Runs_frozen`); `K`'s head Idents are allocated non-entities. -/
theorem gr_absent {A : Allocator} (hA : AdmAlloc A) :
    ∃ θ σ₀, instantiate mrunR genesis KGr A = some (θ, σ₀) ∧
      ∀ σ, KReach mrunR A .frozen KGr.pK (KGr.VKθ θ) σ₀ σ →
        (∀ h ∈ KGr.VKθ θ, h ∈ σ.alloc ∧ h ∉ SGR.ents (KGr.alpha θ σ)) ∧
        ∀ x ∈ σ.alloc, x ∉ SGR.ents (KGr.alpha θ σ) →
          (∀ p zf, invoke L0 σ p (KGr.inst θ (KGr.tau .removeVertex)) [.id x] [] zf = .fail absentL) ∧
          (∀ p l y zf, y ∈ σ.alloc →
            invoke L0 σ p (KGr.inst θ (KGr.tau .addEdge)) [.id x, .str l, .id y] [] zf = .fail absentL ∧
            invoke L0 σ p (KGr.inst θ (KGr.tau .addEdge)) [.id y, .str l, .id x] [] zf = .fail absentL) ∧
          evalQ (Query.ren (KGr.inst θ) (KGr.Q .label)) (progS σ.F (KGr.VKθ θ)) (obsParams [.id x]) = [] ∧
          evalQ (Query.ren (KGr.inst θ) (KGr.Q .outEdges)) (progS σ.F (KGr.VKθ θ)) (obsParams [.id x]) = [] := by
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiate_KGr hA
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := Steps.single (.mc pK _ _ hrun)
  refine ⟨_, _, hI, fun σ hk => ?_⟩
  have hs : R0 v e aV rV aE rE c1 c2 σ := steps_of_kreach hk
  exact ⟨fun h hh => ⟨heads_alloc hg hr0 hs h hh, heads_not_ents hg hr0 hs h hh⟩,
    fun x hx hn => absent_core hg hr0 hs hx hn⟩

/-! ## Non-vacuity -/

/-- The `∀A` of `acc_gr` is not vacuous; under **every** admissible allocator a run by
principal 2 (not `p_K`) reaches a state with a vertex `z` and an edge `(z, "x", z)`; and
at `σ₀` the A3(b) failure branch is live. -/
theorem gr_nonvacuous :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ v e aV rV aE rE c1 c2,
      instantiate mrunR genesis KGr A = some (thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2) ∧
      (∃ σ₂ z, KReach mrunR A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2)) (σG v e aV rV aE rE c1 c2) σ₂ ∧
        z ∈ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ₂) ∧
        [Val.id z, .str [120], .id z] ∈ KGr.alpha (thG v e aV rV aE rE c1 c2) σ₂ EDGE) ∧
      (∀ p zf, invoke L0 (σG v e aV rV aE rE c1 c2) p rV [.id v] [] zf = .fail absentL) := by
  refine ⟨admAlloc_A0, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiate_KGr hA
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := Steps.single (.mc pK _ _ hrun)
  have hd := (gd_ne hg).2
  have hK0 := (ginv hg hr0 (Steps.refl _)).K
  have h7 := hg.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h7
  refine ⟨v, e, aV, rV, aE, rE, c1, c2, hI, ?_,
    fun p zf => invoke_remV_absent p v zf hK0 (by simp [σG, FG, rows]) (by simp [σG])⟩
  -- step 1: `addVertex("a")` by principal 2
  obtain ⟨zf1, hzf1⟩ : ∃ f, f = A.inv (σG v e aV rV aE rE c1 c2) 2 aV [.str [97]] [] := ⟨_, rfl⟩
  have hadm : admissible L0 (σG v e aV rV aE rE c1 c2) (litsI aV [.str [97]] []) [zf1 (0, [])] = true := by
    cases h : admissible L0 (σG v e aV rV aE rE c1 c2) (litsI aV [.str [97]] []) [zf1 (0, [])]
    · have := invoke_addV_inadm 2 [97] zf1 hK0 h
      rw [hzf1] at this
      exact absurd this (hA.2 _ 2 aV [.str [97]] [])
    · rfl
  have h1 := invoke_addV 2 [97] zf1 hK0 hadm
  obtain ⟨σ1, hσ1⟩ : ∃ s : St, s = ⟨FpOf (codeAddV v) 2 [.str [97]] [] zf1 (σG v e aV rV aE rE c1 c2).F,
      (σG v e aV rV aE rE c1 c2).alloc ++ [zf1 (0, [])]⟩ := ⟨_, rfl⟩
  rw [← hσ1] at h1
  have hk1 : KReach mrunR A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2)) (σG v e aV rV aE rE c1 c2) σ1 :=
    .step .refl trivial (κ := .inv 2 aV [.str [97]] []) (outs := [[[.id (zf1 (0, []))]]]) (by
      show (match invoke L0 (σG v e aV rV aE rE c1 c2) 2 aV [.str [97]] []
          (A.inv (σG v e aV rV aE rE c1 c2) 2 aV [.str [97]] []) with
        | .ok σ' _ outs => some (σ', outs) | _ => none) = _
      rw [← hzf1, h1])
  have hK1 := (ginv hg hr0 (steps_of_kreach hk1)).K
  have hzv : [Val.id (zf1 (0, [])), .str [97]] ∈ rows σ1.F v := by
    rw [hσ1]; exact (rows_addV_v 2 [97] zf1).2 (Or.inr rfl)
  have hza : zf1 (0, []) ∈ σ1.alloc := by rw [hσ1]; simp
  -- step 2: `addEdge(z, "x", z)` by principal 2
  obtain ⟨zf2, hzf2⟩ : ∃ f, f = A.inv σ1 2 aE [.id (zf1 (0, [])), .str [120], .id (zf1 (0, []))] [] := ⟨_, rfl⟩
  have h2 := invoke_addE_ok 2 (zf1 (0, [])) (zf1 (0, [])) [120] zf2 hK1 ⟨⟨_, hzv⟩, ⟨_, hzv⟩⟩ hza hza
  refine ⟨⟨FpOf (codeAddE v e) 2 [.id (zf1 (0, [])), .str [120], .id (zf1 (0, []))] [] zf2 σ1.F, σ1.alloc ++ []⟩,
    zf1 (0, []), .step hk1 trivial (κ := .inv 2 aE [.id (zf1 (0, [])), .str [120], .id (zf1 (0, []))] [])
      (outs := []) ?_, ?_, ?_⟩
  · show (match invoke L0 σ1 2 aE [.id (zf1 (0, [])), .str [120], .id (zf1 (0, []))] []
        (A.inv σ1 2 aE [.id (zf1 (0, [])), .str [120], .id (zf1 (0, []))] []) with
      | .ok σ' _ outs => some (σ', outs) | _ => none) = _
    rw [← hzf2, h2]
  · show zf1 (0, []) ∈ gEnts _
    rw [mem_gEnts, alphaV]
    exact ⟨_, (rows_addE_v 2 _ _ [120] zf2 hK1.ve).2 hzv, rfl⟩
  · rw [alphaE]
    exact (rows_addE_e 2 _ _ [120] zf2).2 (Or.inr rfl)

end Quintessence.C44.AccGR
