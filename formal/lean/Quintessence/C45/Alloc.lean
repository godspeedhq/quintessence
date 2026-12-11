import Quintessence.C45.Responses
import Quintessence.C45.Persist
import Quintessence.C44.Accommodation.KMapHist

/-!
# E-Alloc on Model-C4.5 and the F-013 accommodation ported (F-014)

Status: **Machine-checked**, except `acc_alloc_history` (OPEN, see F-014).

* **`state_alloc_realises`** (C-4.5 §1.2 E-Alloc, core lemma): every finite run
  from any state σ₀ in which each commit is admitted with an admissible choice of
  its own is the run of some state-based `Allocator A` with `AdmAlloc A` (on
  `mrun5`). Route: induction on the run, overriding `A` at the first state; the
  override is never consulted again because the first commit mints an Ident `z ∉
  Alloc_σ₀` and every later state has `z ∈ Alloc` (the `Alloc`-growth argument).
  A commit with no mint needs no override (`invoke_zf_congr`; an admissible
  meta-commit mint list of length 0 is `[]`).
* **`acc_kv_kmap5`**: F-013's `acc_kv_kmap` on Model-C4.5 (`AccR mrun5`), through
  `accR_mrun5_iff` and `accR_frozen_iff`.
* **`runCH5_eq`**: F-013's history-allocator run (`runCH`, over `metaCommitR`) is
  unchanged on Model-C4.5, so `acc_kv_kmap_hist` (`AccH`) is a statement about
  Model-C4.5 as it stands.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C45

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## Runs with explicit choices -/

/-- A choice for one commit. -/
inductive Ch where
  | inv (zf : Nat × List Val → Nat)
  | mc (M : List Nat)

/-- One commit with an explicit choice; `some σ′` iff admitted with an admissible choice. -/
def runWith (σ : St) : Commit → Ch → Option St
  | .inv p o args w, .inv zf => match invoke L0 σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops, .mc M => if admissibleMR σ ops M = true then
      (match metaCommitR5 σ p ops M with
        | .ok σ' _ => some σ'
        | _ => none)
    else none
  | _, _ => none

/-- A finite run from σ₀ with explicit (history-dependent, arbitrary) admissible choices. -/
inductive ChRun : St → List (Commit × Ch) → St → Prop
  | nil (σ : St) : ChRun σ [] σ
  | cons {σ σ1 σf : St} {κ : Commit} {c : Ch} {l : List (Commit × Ch)} :
      runWith σ κ c = some σ1 → ChRun σ1 l σf → ChRun σ ((κ, c) :: l) σf

/-- The run of a state-based allocator on Model-C4.5. -/
def runA (A : Allocator) : St → List Commit → Option St
  | σ, [] => some σ
  | σ, κ :: cs => match runC mrun5 A σ κ with
    | some (σ', _) => runA A σ' cs
    | none => none

/-! ## Helper facts -/

theorem mc5_ok_M {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (hm : metaCommitR5 σ p ops M = .ok σ' M') : M' = M := by
  have hm44 := metaCommitR5_ok_iff.1 hm
  have : C44.Persist.result (.mc p ops M) σ = some σ' := by simp [C44.Persist.result, hm44]
  have h2 := C44.Persist.result_mc_iff.1 this
  rw [hm44] at h2; cases h2; rfl

theorem runC_step {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runC mrun5 A σ κ = some (σ', outs)) : Step σ σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runC] at h
    split at h
    · rename_i hi; cases h; exact .inv p o args w _ _ _ hi
    · cases h
  | mc p ops =>
    simp only [runC, mrun5] at h
    split at h
    · rename_i hm; cases h; have := mc5_ok_M hm; subst this; exact .mc p ops _ hm
    · cases h

theorem runA_congr {A A' : Allocator} (P : St → Prop)
    (hag : ∀ s, P s → A.mc s = A'.mc s ∧ A.inv s = A'.inv s)
    (hP : ∀ s s', P s → Step s s' → P s') :
    ∀ (cs : List Commit) (σ : St), P σ → runA A σ cs = runA A' σ cs
  | [], σ, _ => rfl
  | κ :: cs, σ, hσ => by
    have hr : runC mrun5 A σ κ = runC mrun5 A' σ κ := by
      obtain ⟨h1, h2⟩ := hag σ hσ
      cases κ <;> simp only [runC, h1, h2]
    simp only [runA, hr]
    split
    · rename_i σ' outs heq
      exact runA_congr P hag hP cs σ' (hP σ σ' hσ (runC_step heq))
    · rfl

theorem invoke_ok_alloc {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    σ'.alloc = σ.alloc ++ zsOf code p args w zf σ.F ∧
      admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = true := by
  have hc := invoke_core code p o args w zf σ hop
  rw [h] at hc
  refine ⟨(core9_ok hc.symm).1, ?_⟩
  cases hfr : admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F)
  · exfalso
    rw [hfr] at hc
    unfold core9 at hc
    repeat' split at hc
    all_goals first | (cases hc; done) | simp_all
  · rfl

/-! ## `state_alloc_realises` -/

open Classical in
/-- **`state_alloc_realises` (C-4.5 §1.2 E-Alloc).** For every state σ₀ and every
finite run from σ₀ in which each commit is admitted with an admissible choice
(choices arbitrary: they may depend on the whole history), there is a state-based
allocator `A` with `AdmAlloc A` whose Model-C4.5 run from σ₀ on the same commits
produces the same final state (and, by induction, the same intermediate states). -/
theorem state_alloc_realises {σ₀ σf : St} {l : List (Commit × Ch)} (h : ChRun σ₀ l σf) :
    ∃ A : Allocator, AdmAlloc A ∧ runA A σ₀ (l.map Prod.fst) = some σf := by
  induction h with
  | nil σ => exact ⟨Alloc0, admAlloc_A0, rfl⟩
  | @cons σ σ1 σf κ c l hrun _ ih =>
    obtain ⟨A', hA', hrA'⟩ := ih
    have hmono : ∀ z, (∀ s s', z ∈ s.alloc → Step s s' → z ∈ s'.alloc) :=
      fun z s s' hz hs => Persist.step_alloc_mono hs z hz
    cases κ with
    | inv p o args w =>
      cases c with
      | mc M => simp [runWith] at hrun
      | inv zf =>
        simp only [runWith] at hrun
        split at hrun
        · rename_i σ1' Z outs hi
          cases hrun
          cases hop : findOp σ.F o with
          | none =>
            have : invoke L0 σ p o args w zf = .unknown := by unfold invoke; rw [hop]
            rw [this] at hi; cases hi
          | some code =>
            obtain ⟨hal, hadm⟩ := invoke_ok_alloc hop hi
            by_cases hT : Tof code p args w σ.F = []
            · -- no mints: A' itself works
              have hcg : invoke L0 σ p o args w (A'.inv σ p o args w) = invoke L0 σ p o args w zf :=
                invoke_zf_congr hop (fun e he => by rw [hT] at he; cases he)
              refine ⟨A', hA', ?_⟩
              simp only [List.map_cons, runA, runC, hcg, hi]
              exact hrA'
            · -- some mint z: override at σ
              obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hT
              have hz0 : zf e0 ∈ zsOf code p args w zf σ.F := by rw [zsOf_eq]; exact List.mem_map.2 ⟨e0, he0, rfl⟩
              have hzn : zf e0 ∉ σ.alloc := ((admissible_iff.1 hadm).2 _ hz0).1
              have hz1 : zf e0 ∈ σ1.alloc := by rw [hal]; exact List.mem_append_right _ hz0
              let A : Allocator :=
                { mc := A'.mc
                  inv := fun s p' o' args' w' => if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf
                    else A'.inv s p' o' args' w' }
              refine ⟨A, ⟨hA'.1, fun s p' o' args' w' => ?_⟩, ?_⟩
              · show invoke L0 s p' o' args' w' (if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf
                  else A'.inv s p' o' args' w') ≠ .inadmissible
                split
                · rename_i hh; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh; rw [hi]; intro hc; cases hc
                · exact hA'.2 s p' o' args' w'
              · have hfirst : runC mrun5 A σ (.inv p o args w) = some (σ1, outs) := by
                  show (match invoke L0 σ p o args w (if σ = σ ∧ p = p ∧ o = o ∧ args = args ∧ w = w then zf
                    else A'.inv σ p o args w) with | .ok σ' _ outs => some (σ', outs) | _ => none) = _
                  rw [if_pos ⟨rfl, rfl, rfl, rfl, rfl⟩, hi]
                simp only [List.map_cons, runA, hfirst]
                rw [runA_congr (A := A) (A' := A') (fun s => zf e0 ∈ s.alloc) (fun s hs => ⟨rfl, ?_⟩)
                  (fun s s' hs hst => hmono _ s s' hs hst) _ σ1 hz1]
                · exact hrA'
                · funext p' o' args' w'
                  show (if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf else A'.inv s p' o' args' w') = _
                  rw [if_neg (by rintro ⟨rfl, -⟩; exact hzn hs)]
        · cases hrun
    | mc p ops =>
      cases c with
      | inv zf => simp [runWith] at hrun
      | mc M =>
        simp only [runWith] at hrun
        split at hrun
        · rename_i hadm
          split at hrun
          · rename_i σ1' M' hm
            cases hrun
            have hMM : M' = M := mc5_ok_M hm
            subst hMM
            by_cases hM : M' = []
            · subst hM
              have hlen := (admissibleMR_iff.1 hadm).2
              have hA'0 : A'.mc σ p ops = [] := by
                have := (admissibleMR_iff.1 (hA'.1 σ p ops)).2
                rw [← hlen] at this
                exact List.eq_nil_of_length_eq_zero (by simpa using this)
              refine ⟨A', hA', ?_⟩
              simp only [List.map_cons, runA, runC, mrun5, hA'0, hm]
              exact hrA'
            · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hM
              obtain ⟨_, hmint⟩ := minted_once_meta hm
              obtain ⟨hzn, hz1⟩ := hmint z hz
              let A : Allocator :=
                { mc := fun s p' ops' => if s = σ ∧ p' = p ∧ ops' = ops then M' else A'.mc s p' ops'
                  inv := A'.inv }
              refine ⟨A, ⟨fun s p' ops' => ?_, hA'.2⟩, ?_⟩
              · show admissibleMR s ops' (if s = σ ∧ p' = p ∧ ops' = ops then M' else A'.mc s p' ops') = true
                split
                · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact hadm
                · exact hA'.1 s p' ops'
              · have hfirst : runC mrun5 A σ (.mc p ops) = some (σ1, []) := by
                  show (match mrun5 σ p ops (if σ = σ ∧ p = p ∧ ops = ops then M' else A'.mc σ p ops) with
                    | .ok σ' _ => some (σ', []) | _ => none) = _
                  rw [if_pos ⟨rfl, rfl, rfl⟩]
                  simp only [mrun5, hm]
                simp only [List.map_cons, runA, hfirst]
                rw [runA_congr (A := A) (A' := A') (fun s => z ∈ s.alloc) (fun s hs => ⟨?_, rfl⟩)
                  (fun s s' hs hst => hmono _ s s' hs hst) _ σ1 hz1]
                · exact hrA'
                · funext p' ops'
                  show (if s = σ ∧ p' = p ∧ ops' = ops then M' else A'.mc s p' ops') = _
                  rw [if_neg (by rintro ⟨rfl, -⟩; exact hzn hs)]
          · cases hrun
        · cases hrun

/-! ## F-013 ported to Model-C4.5 -/

/-- **`acc_kv_kmap5`**: F-013's positive accommodation of the KV map, on Model-C4.5
(`AccR mrun5`, resolved owner-mode exclusions; frozen mode). -/
theorem acc_kv_kmap5 : AccR mrun5 .frozen .strict .strict genesis SKV :=
  accR_mrun5_iff.2 (accR_frozen_iff.2 C44.Acc.acc_kv_kmap)

/-- The history-allocator run of F-013 on Model-C4.5 meta-commits. -/
def runCH5 (A : C44.Acc.HAllocator) (h : C44.Acc.Hist) (σ : St) : Commit → Option (St × Outs)
  | .inv p o args w => match invoke L0 σ p o args w (A.inv h σ p o args w) with
    | .ok σ' _ outs => some (σ', outs)
    | _ => none
  | .mc p ops => match metaCommitR5 σ p ops (A.mc h σ p ops) with
    | .ok σ' _ => some (σ', [])
    | _ => none

/-- **`runCH5_eq`**: F-013's `runCH` is Model-C4.5's history run. -/
theorem runCH5_eq (A : C44.Acc.HAllocator) (h : C44.Acc.Hist) (σ : St) (κ : Commit) :
    runCH5 A h σ κ = C44.Acc.runCH A h σ κ := by
  cases κ with
  | inv => rfl
  | mc p ops => exact match_ok_eq σ p ops (A.mc h σ p ops) (fun a _ => some (a, [])) none

/-- F-013's history-form accommodation and the closure repair, re-exported for Model-C4.5. -/
theorem acc_kv_kmap_hist5 : C44.Acc.AccH .frozen .strict .strict genesis SKV ∧ SKV.closedA ∧
    C44.Acc.KMap.slotsDisjoint :=
  ⟨C44.Acc.acc_kv_kmap_hist, C44.Acc.SKV_closedA, Cex.kmap_slotsDisjoint⟩

end Quintessence.C45
