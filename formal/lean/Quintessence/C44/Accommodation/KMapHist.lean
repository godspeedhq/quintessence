import Quintessence.C44.Accommodation.KMapAcc

/-!
# `K_map`: history-based allocators (R6 S10), `S_KV` obligations, non-vacuity (F-013)

Status: **Machine-checked.**

## History-based allocators (FS-0; R6 S10, row C-0-ALLOC)

FS-0: "An **allocator** is any function from (history, commit, `k`) to an admissible
choice." `Framework.Allocator` (used by `Acc`) is a function of the current state
only. `HAllocator` below is a function of the **history** (the list of earlier
`(state, commit)` pairs, the script's included) as well. `AccH` is FS-14's
correctness relation with `∀A` over history-based allocators (`runScriptH`,
`KReachH`, `A2On`, `A5On`). `acc_kv_kmap_hist : AccH … SKV`.

Both `acc_kv_kmap` and `acc_kv_kmap_hist` are corollaries of conditions proved over
the choice-free relations (`C44.Steps σ₀`, `AdmC`), so for `K_map` no correspondence
lemma between the two allocator classes is needed. The general implication
(`acc_alloc_history`: for every template, `Acc ⇒ AccH`) is **not** proved here.

## `S_KV` (§3.1) obligations

* `SKV_not_closed`: F-011's `Spec.closed` (FS-13 "Closure") is **false** for `S_KV`
  as encoded, because it quantifies over all argument lists, not over `Arg_o`
  (`put(int 0, int 0)` from `∅` leaves `Σ_KV`). FS-13 states closure for
  `(s, arg) ∈ Σ_S × Arg_o`. Minimal repair: `Spec.closedA` adds the premise
  `sortsMatch (argS o) arg` (as `Spec.total` already has). `SKV_closedA` proves it.
* `SKV_entsOK`, `SKV_permClosed`: the other FS-13 obligations.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## FS-14 conditions over an arbitrary commit relation -/

section On
variable {S : Spec} (K : Tmpl S)

/-- A2 with the run class given as a commit relation `R σ κ σ′ outs`. -/
def A2On (θ : Theta) (R : St → Commit → St → Outs → Prop) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, R σ κ σ' outs →
    (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
    (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
        (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
    (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg))

/-- A5 with the run class given as a commit relation. -/
def A5On (θ : Theta) (R : St → Commit → St → Outs → Prop) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, R σ κ σ' outs →
    ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
      ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
        SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s'

/-- `A2` is `A2On` for the state-based run class (definitional). -/
theorem A2_iff_On (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) :
    A2 K θ mr A τ reach ↔
      A2On K θ (fun σ κ σ' outs => allowedC τ K.pK (K.VKθ θ) σ κ ∧ runC mr A σ κ = some (σ', outs)) reach :=
  ⟨fun h σ hσ κ σ' outs hR => h σ hσ κ σ' outs hR.1 hR.2,
   fun h σ hσ κ σ' outs h1 h2 => h σ hσ κ σ' outs ⟨h1, h2⟩⟩

end On

/-! ## History-based allocators -/

abbrev Hist := List (St × Commit)

/-- **FS-0 allocator**: a function of the history, the current state and the commit. -/
structure HAllocator where
  mc : Hist → St → Nat → List MetaOpR → List Nat
  inv : Hist → St → Nat → Nat → List Val → List (Nat × List Val) → (Nat × List Val → Nat)

def HAdm (A : HAllocator) : Prop :=
  (∀ h σ p ops, admissibleMR σ ops (A.mc h σ p ops) = true) ∧
  ∀ h σ p o args w, invoke L0 σ p o args w (A.inv h σ p o args w) ≠ .inadmissible

def runCH (A : HAllocator) (h : Hist) (σ : St) : Commit → Option (St × Outs)
  | .inv p o args w => match invoke L0 σ p o args w (A.inv h σ p o args w) with
    | .ok σ' _ outs => some (σ', outs)
    | _ => none
  | .mc p ops => match metaCommitR σ p ops (A.mc h σ p ops) with
    | .ok σ' _ => some (σ', [])
    | _ => none

/-- K-reachable states with their histories. -/
inductive KReachH (A : HAllocator) (τ : Mode) (pK : Nat) (VK : List Nat) (h₀ : Hist) (σ₀ : St) :
    Hist → St → Prop
  | refl : KReachH A τ pK VK h₀ σ₀ h₀ σ₀
  | step {h : Hist} {σ σ' : St} {κ : Commit} {outs : Outs} : KReachH A τ pK VK h₀ σ₀ h σ →
      allowedC τ pK VK σ κ → runCH A h σ κ = some (σ', outs) → KReachH A τ pK VK h₀ σ₀ (h ++ [(σ, κ)]) σ'

/-- FS-11.1 instantiation under a history-based allocator (the history grows with
each script commit). -/
def runScriptH (A : HAllocator) (slots : List (Nat × Nat × Nat)) :
    Hist → St → Theta → List SCommit → Option (Theta × St × Hist)
  | h, σ, θ, [] => some (θ, σ, h)
  | h, σ, θ, c :: cs =>
    if !slotsOK slots θ c.idents then none else
    match SCommit.ren (instS slots θ) c with
    | .mc p ops => match metaCommitR σ p ops (A.mc h σ p ops) with
      | .ok σ' M => runScriptH A slots (h ++ [(σ, .mc p ops)]) σ' (θ ++ [M.map some]) cs
      | _ => none
    | .inv p o args w => match invoke L0 σ p o args w (A.inv h σ p o args w) with
      | .ok σ' Z _ => runScriptH A slots (h ++ [(σ, .inv p o args w)]) σ'
          (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
      | _ => none

/-- **FS-14 correctness relation with FS-0's history-based allocators.** -/
def AccH (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : HAllocator, HAdm A →
    ∃ θ σ₀ h₀, runScriptH A K.slots [] Γ [] K.script = some (θ, σ₀, h₀) ∧
      let reach : St → Prop := fun σ => ∃ h, KReachH A τ K.pK (K.VKθ θ) h₀ σ₀ h σ
      let R : St → Commit → St → Outs → Prop := fun σ κ σ' outs =>
        allowedC τ K.pK (K.VKθ θ) σ κ ∧ ∃ h, KReachH A τ K.pK (K.VKθ θ) h₀ σ₀ h σ ∧ runCH A h σ κ = some (σ', outs)
      A0 K θ Γ σ₀ τ ν ∧ A1 K θ Γ reach ∧ A2On K θ R reach ∧ A3 K θ ν reach ∧ A4 K θ reach ∧
      A5On K θ R reach ∧
      (κ ≠ .opaque → T1 K θ reach ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

theorem admC_of_runCH {A : HAllocator} {h : Hist} {σ σ' : St} {κ : Commit} {outs : Outs}
    (hr : runCH A h σ κ = some (σ', outs)) : AdmC σ κ σ' outs := by
  cases κ with
  | inv p o args w =>
    simp only [runCH] at hr
    split at hr
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact ⟨_, Z, hI⟩
    · cases hr
  | mc p ops =>
    simp only [runCH] at hr
    split at hr
    · rename_i σ1 M1 hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨_, _, _, hM', _⟩ := metaCommitR_ok hM
      subst hM'
      exact ⟨⟨_, hM⟩, rfl⟩
    · cases hr

theorem steps_of_kreachH {A : HAllocator} {τ : Mode} {p : Nat} {VK : List Nat} {h₀ h : Hist} {σ₀ σ : St}
    (hk : KReachH A τ p VK h₀ σ₀ h σ) : Steps σ₀ σ := by
  induction hk with
  | refl => exact .refl _
  | step _ _ hr ih => exact .tail ih (step_of_admC (admC_of_runCH hr))

theorem instantiateH_KMap {A : HAllocator} (hA : HAdm A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      metaCommitR genesis pK KMapRun.script [m, o1, o2, c] = .ok (σ0 m o1 o2 c) [m, o1, o2, c] ∧
      runScriptH A kslots [] genesis [] KMap.script =
        some (thK m o1 o2 c, σ0 m o1 o2 c, [(genesis, .mc pK KMapRun.script)]) := by
  obtain ⟨m, o1, o2, c, hM, g1, g2, g3, g4, hd, hrun⟩ := script_run (hA.1 [] genesis pK KMapRun.script)
  refine ⟨m, o1, o2, c, ⟨⟨g1, g2, g3, g4⟩, hd⟩, hM ▸ hrun, ?_⟩
  simp only [KMap, runScriptH, slots_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren]
  rw [hrun, hM]
  rfl

/-- **MC-T12′ with FS-0's history-based allocators.** -/
theorem acc_kv_kmap_hist : AccH .frozen .strict .strict genesis SKV := by
  refine ⟨KMap, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateH_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := Steps.single (.mc pK _ _ hrun)
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, _, hI, ?_⟩
  have hsub : ∀ σ, (∃ h, KReachH A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c))
      [(genesis, .mc pK KMapRun.script)] (σ0 m o1 o2 c) h σ) → R0 m o1 o2 c σ :=
    fun σ ⟨_, hk⟩ => steps_of_kreachH hk
  refine ⟨a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub, a4_core hg hr0 hsub, ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs ⟨_, h, _, hr⟩
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runCH hr)
  · intro σ _ κ σ' outs _ e he
    simp [SKV] at he

/-! ## `S_KV` obligations (FS-13, §3 conventions) -/

/-- FS-13 Closure as stated: "every success outcome `(s′, ret)` [of `(s, arg) ∈ Σ_S ×
Arg_o`] has `s′ ∈ Σ_S`" (argument domain included). -/
def _root_.Quintessence.C43.P2.Spec.closedA (S : Spec) : Prop :=
  ∀ s, S.Sigma s → ∀ o arg, sortsMatch (S.argS o) arg = true → ∀ s' ret, S.ops o s arg (.ok s' ret) → S.Sigma s'

theorem SKV_sigma_empty : SKV.Sigma (fun _ => []) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro r _ t ht; cases ht
  intro I hI
  have hI' : I = invKV := by simpa [SKV] using hI
  subst hI'
  exact eval_invKV_of (h := MAPR) (fun a b b' h1 _ => by cases h1)

/-- **Counterexample: F-011's `Spec.closed` is false for `S_KV`** (it ignores `Arg_o`). -/
theorem SKV_not_closed : ¬ SKV.closed := by
  intro h
  have := h _ SKV_sigma_empty .put [.int 0, .int 0] _ _ (kvPut_spec _ (.int 0) (.int 0))
  have h2 := this.2.1 MAPR (by simp [SKV]) [.int 0, .int 0] (by simp [kvPut, MAPR])
  simp [SKV, sortsMatch, MAPR, Val.srt?] at h2

theorem setEq_nil {l : List (List Val)} (h : SetEq l []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd ((h a).1 (by simp)) (by simp)

theorem sigma_typed {s : SSt} (hs : SKV.Sigma s) : ∀ t ∈ s MAPR, ∃ a b, t = [Val.str a, Val.str b] := by
  intro t ht
  have := hs.2.1 MAPR (by simp [SKV]) t ht
  simp only [SKV, MAPR, ↓reduceIte] at this
  obtain ⟨a, b, rfl⟩ := args2 this
  exact ⟨a, b, rfl⟩

theorem sigma_func {s : SSt} (hs : SKV.Sigma s) : ∀ a b b', [a, b] ∈ s MAPR → [a, b'] ∈ s MAPR → b = b' := by
  intro a b b' h1 h2
  have hI := hs.2.2 invKV (by simp [SKV])
  obtain ⟨x, y, e1⟩ := sigma_typed hs _ h1
  obtain ⟨x', y', e2⟩ := sigma_typed hs _ h2
  simp only [List.cons.injEq, and_true] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨_, rfl⟩ := e2
  exact eval_invKV_imp (h := MAPR) hI rfl rfl rfl h1 h2

/-- **FS-13 Closure for `S_KV`** (repaired statement). -/
theorem SKV_closedA : SKV.closedA := by
  intro s hs o arg hsort s' ret hop
  have hT := sigma_typed hs
  have hF := sigma_func hs
  -- the shape of `s′` for both operations
  have key : (∀ r, r ≠ MAPR → s' r = []) ∧ (∀ t ∈ s' MAPR, ∃ a b, t = [Val.str a, Val.str b]) ∧
      (∀ a b b', [a, b] ∈ s' MAPR → [a, b'] ∈ s' MAPR → b = b') := by
    cases o with
    | put =>
      obtain ⟨k, v, rfl⟩ := args2 hsort
      obtain ⟨k', v', he, s'', hout, hm, hr⟩ := hop
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      cases hout
      refine ⟨fun r hr' => setEq_nil ((hr r hr').trans (by rw [hs.1 r (by simpa [SKV] using hr')]; exact SetEq.refl _)),
        fun t ht => ?_, fun a b b' h1 h2 => ?_⟩
      · rcases (hm t).1 ht with ⟨h, _⟩ | rfl
        · exact hT t h
        · exact ⟨k, v, rfl⟩
      · rcases (hm _).1 h1 with ⟨h1, n1⟩ | e1 <;> rcases (hm _).1 h2 with ⟨h2, n2⟩ | e2
        · exact hF a b b' h1 h2
        · simp at e2; obtain ⟨rfl, rfl⟩ := e2; simp at n1
        · simp at e1; obtain ⟨rfl, rfl⟩ := e1; simp at n2
        · simp at e1 e2; rw [e1.2, e2.2]
    | remove =>
      obtain ⟨k, rfl⟩ := args1 hsort
      obtain ⟨k', he, h⟩ := hop
      simp only [List.cons.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨_, s'', hout, hm, hr⟩
      · cases h
      · cases hout
        refine ⟨fun r hr' => setEq_nil ((hr r hr').trans (by rw [hs.1 r (by simpa [SKV] using hr')]; exact SetEq.refl _)),
          fun t ht => hT t ((hm t).1 ht).1, fun a b b' h1 h2 => hF a b b' ((hm _).1 h1).1 ((hm _).1 h2).1⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨fun r hr => k1 r (by simpa [SKV] using hr), fun r hr t ht => ?_, fun I hI => ?_⟩
  · have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    obtain ⟨a, b, rfl⟩ := k2 t ht
    rfl
  · have hI' : I = invKV := by simpa [SKV] using hI
    subst hI'
    exact eval_invKV_of (h := MAPR) k3

theorem SKV_entsOK : SKV.entsOK := by
  intro s hs r hr t ht i hi
  have hr' : r = MAPR := by simpa [SKV] using hr
  subst hr'
  obtain ⟨a, b, rfl⟩ := sigma_typed hs t ht
  simp at hi

theorem SKV_permClosed : SKV.permClosed := by
  intro π hπ s hs
  have hfix : SSt.ren π s = s := by
    funext r
    by_cases hr : r = MAPR
    · subst hr
      show renLL π (s MAPR) = s MAPR
      unfold renLL
      conv => rhs; rw [← List.map_id (s MAPR)]
      apply List.map_congr_left
      intro t ht
      obtain ⟨a, b, rfl⟩ := sigma_typed hs t ht
      rfl
    · show renLL π (s r) = s r
      rw [hs.1 r (by simpa [SKV] using hr)]; rfl
  rw [hfix]; exact hs

/-! ## Non-vacuity -/

/-- The `∀A` of `acc_kv_kmap` is not vacuous, and under **every** admissible allocator
the template reaches a state where the map is non-empty (by a `put` of principal 2,
an arbitrary non-owner), and at `σ₀` the failure branch of A3(b) is live (`remove`
of an absent key fails with `absent`). -/
theorem kmap_nonvacuous :
    AdmAlloc Alloc0 ∧
    ∀ A, AdmAlloc A → ∃ m o1 o2 c, instantiate mrunR genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) ∧
      (∃ σ₁, KReach mrunR A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ₁ ∧
        [.str [107], .str [118]] ∈ KMap.alpha (thK m o1 o2 c) σ₁ MAPR) ∧
      (∀ zf, invoke L0 (σ0 m o1 o2 c) 2 o2 [.str [107]] [] zf = .fail KMapRun.absentL) := by
  refine ⟨admAlloc_A0, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiate_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := Steps.single (.mc pK _ _ hrun)
  obtain ⟨_, hK, _, _⟩ := kinv hr0 (Steps.refl _)
  refine ⟨m, o1, o2, c, hI, ?_, fun zf => invoke_remove_absent 2 [107] zf _ hK _ (by simp [σ0, FK, rows])⟩
  have hput := invoke_put 2 [107] [118] (A.inv (σ0 m o1 o2 c) 2 o1 [.str [107], .str [118]] []) _ hK
    (genesisIds ++ [m, o1, o2, c])
  refine ⟨⟨FpOf (codePutM m) 2 [.str [107], .str [118]] []
      (A.inv (σ0 m o1 o2 c) 2 o1 [.str [107], .str [118]] []) (σ0 m o1 o2 c).F,
      genesisIds ++ [m, o1, o2, c] ++ []⟩,
    .step .refl trivial (κ := .inv 2 o1 [.str [107], .str [118]] []) (outs := []) ?_, ?_⟩
  · show (match invoke L0 (σ0 m o1 o2 c) 2 o1 [.str [107], .str [118]] []
        (A.inv (σ0 m o1 o2 c) 2 o1 [.str [107], .str [118]] []) with
      | .ok σ' _ outs => some (σ', outs) | _ => none) = _
    have e : invoke L0 (σ0 m o1 o2 c) = invoke L0 ⟨(σ0 m o1 o2 c).F, genesisIds ++ [m, o1, o2, c]⟩ := rfl
    rw [e, hput]
  · show [.str [107], .str [118]] ∈ (if MAPR = MAPR then rows _ m else [])
    simp only [↓reduceIte]
    exact (rows_put hK [107] [118] _ _).2 (Or.inr rfl)

end Quintessence.C44.Acc
