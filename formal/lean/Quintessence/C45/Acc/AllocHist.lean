import Quintessence.C45.Acc.Defs

/-!
# E-Alloc: `acc_alloc_history` on Model-C4.5 (F-017)

Status: **Machine-checked.**

**`acc_alloc_history`** (C-4.6 §1.2 E-Alloc, B-ALLOC): for every Γ, S, τ, κ, ν,
`AccR mrun5 τ κ ν Γ S → AccHR τ κ ν Γ S`. That is, if a template satisfies A0–A5
(and T1, T2, `V_K = V_S` as κ requires) under every admissible state-based
allocator, the **same template** satisfies them under every admissible FS-0
history-based allocator, for **every** τ (owner mode with the resolved exclusions
evaluated at the history allocator's own choice). Frozen corollary:
`acc_alloc_history_frozen : AccR mrun5 .frozen … → C44.Acc.AccH .frozen …` (F-013's
relation).

Route (C-4.6 §1.2): each conjunct is a statement about one finite run from Γ (the
script, then a K-run, then possibly one more commit, or a failing script commit);
`realise` turns the history allocator's choices on that run into a state-based
admissible allocator that makes the same choices on it (the `mint_pre_unique` /
`Alloc`-growth argument of `state_alloc_realises`, strengthened to keep every
intermediate choice and one extra choice at the end); the `∀A` hypothesis is used at
that allocator.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C45.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc (HAllocator HAdm Hist A2On A5On)

/-! ## Events and their realisation by a state-based allocator -/

/-- An event: a state, a commit and an explicit choice. -/
abbrev Ev := St × Commit × Ch

/-- `A` makes the event's choice (for invocations: up to the requests actually made). -/
def Realises (A : Allocator) : Ev → Prop
  | (σ, .inv p o args w, .inv zf) => invoke L0 σ p o args w (A.inv σ p o args w) = invoke L0 σ p o args w zf
  | (σ, .mc p ops, .mc M) => A.mc σ p ops = M
  | _ => True

/-- The choice is admissible (FS-0). -/
def AdmEv : Ev → Prop
  | (σ, .inv p o args w, .inv zf) => invoke L0 σ p o args w zf ≠ .inadmissible
  | (σ, .mc _ ops, .mc M) => admissibleMR σ ops M = true
  | _ => False

/-- A finite run of admitted events, recording every intermediate state. -/
inductive Chain : St → List Ev → St → Prop
  | nil (σ : St) : Chain σ [] σ
  | cons {σ σ1 σf : St} {κ : Commit} {c : Ch} {l : List Ev} :
      runWith σ κ c = some σ1 → Chain σ1 l σf → Chain σ ((σ, κ, c) :: l) σf

theorem Chain.append {a b c : St} {l1 l2 : List Ev} (h1 : Chain a l1 b) (h2 : Chain b l2 c) :
    Chain a (l1 ++ l2) c := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr (ih h2)

theorem runWith_step {σ σ1 : St} {κ : Commit} {c : Ch} (h : runWith σ κ c = some σ1) : Step σ σ1 := by
  cases κ with
  | inv p o args w =>
    cases c with
    | mc => simp [runWith] at h
    | inv zf =>
      simp only [runWith] at h
      split at h
      · rename_i hi; cases h; exact .inv p o args w _ _ _ hi
      · cases h
  | mc p ops =>
    cases c with
    | inv => simp [runWith] at h
    | mc M =>
      simp only [runWith] at h
      split at h
      · split at h
        · rename_i hm; cases h; have := mc5_ok_M hm; subst this; exact .mc p ops _ hm
        · cases h
      · cases h

theorem Chain.steps {σ σf : St} {l : List Ev} (h : Chain σ l σf) :
    (∀ e ∈ l, Steps σ e.1) ∧ Steps σ σf := by
  induction h with
  | nil σ => exact ⟨fun e he => by simp at he, .refl _⟩
  | @cons σ σ1 σf κ c l hr _ ih =>
    have s1 : Steps σ σ1 := .single (runWith_step hr)
    refine ⟨fun e he => ?_, s1.trans ih.2⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact .refl _
    · exact s1.trans (ih.1 e he)

theorem steps_alloc_mono {σ σ' : St} (h : Steps σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun x hx => hx
  | tail _ s ih => exact fun x hx => Persist.step_alloc_mono s x (ih x hx)

theorem realises_congr {A A' : Allocator} {e : Ev} (h1 : A.mc e.1 = A'.mc e.1) (h2 : A.inv e.1 = A'.inv e.1)
    (h : Realises A' e) : Realises A e := by
  obtain ⟨σ, κ, c⟩ := e
  cases κ with
  | inv p o args w =>
    cases c with
    | inv zf => simp only [Realises] at h ⊢; rw [h2]; exact h
    | mc => trivial
  | mc p ops =>
    cases c with
    | mc M => simp only [Realises] at h ⊢; rw [h1]; exact h
    | inv => trivial

open Classical in
/-- Override an allocator at one state and one commit. -/
noncomputable def overrideAt (A : Allocator) (σ : St) : Commit → Ch → Allocator
  | .inv p o args w, .inv zf =>
    { mc := A.mc
      inv := fun s p' o' args' w' => if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf
        else A.inv s p' o' args' w' }
  | .mc p ops, .mc M =>
    { mc := fun s p' ops' => if s = σ ∧ p' = p ∧ ops' = ops then M else A.mc s p' ops'
      inv := A.inv }
  | _, _ => A

open Classical in
theorem overrideAt_away {A : Allocator} {σ s : St} (κ : Commit) (c : Ch) (hs : s ≠ σ) :
    (overrideAt A σ κ c).mc s = A.mc s ∧ (overrideAt A σ κ c).inv s = A.inv s := by
  cases κ <;> cases c <;> simp only [overrideAt] <;> refine ⟨?_, ?_⟩ <;> (try rfl) <;> funext <;>
    simp [hs]

open Classical in
theorem overrideAt_adm {A : Allocator} (hA : AdmAlloc A) {e : Ev} (he : AdmEv e) :
    AdmAlloc (overrideAt A e.1 e.2.1 e.2.2) := by
  obtain ⟨σ, κ, c⟩ := e
  cases κ with
  | inv p o args w =>
    cases c with
    | inv zf =>
      refine ⟨hA.1, fun s p' o' args' w' => ?_⟩
      show invoke L0 s p' o' args' w' (if s = σ ∧ p' = p ∧ o' = o ∧ args' = args ∧ w' = w then zf
        else A.inv s p' o' args' w') ≠ .inadmissible
      split
      · rename_i hh; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh; exact he
      · exact hA.2 s p' o' args' w'
    | mc => exact he.elim
  | mc p ops =>
    cases c with
    | mc M =>
      refine ⟨fun s p' ops' => ?_, hA.2⟩
      show admissibleMR s ops' (if s = σ ∧ p' = p ∧ ops' = ops then M else A.mc s p' ops') = true
      split
      · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact he
      · exact hA.1 s p' ops'
    | inv => exact he.elim

open Classical in
theorem overrideAt_realises (A : Allocator) (e : Ev) : Realises (overrideAt A e.1 e.2.1 e.2.2) e := by
  obtain ⟨σ, κ, c⟩ := e
  cases κ with
  | inv p o args w =>
    cases c with
    | inv zf =>
      show invoke L0 σ p o args w (if σ = σ ∧ p = p ∧ o = o ∧ args = args ∧ w = w then zf
        else A.inv σ p o args w) = _
      rw [if_pos ⟨rfl, rfl, rfl, rfl, rfl⟩]
    | mc => trivial
  | mc p ops =>
    cases c with
    | mc M =>
      show (if σ = σ ∧ p = p ∧ ops = ops then M else A.mc σ p ops) = M
      rw [if_pos ⟨rfl, rfl, rfl⟩]
    | inv => trivial

/-- **Realisation** (the strengthened E-Alloc core lemma): every finite run of
admitted events with admissible (arbitrary, history-dependent) choices is made, choice
for choice, by some admissible state-based allocator, which moreover agrees at the
final state with any given admissible base allocator. -/
theorem realise {σ σf : St} {l : List Ev} (h : Chain σ l σf) (Ab : Allocator) (hAb : AdmAlloc Ab) :
    ∃ A, AdmAlloc A ∧ (∀ e ∈ l, Realises A e) ∧ A.mc σf = Ab.mc σf ∧ A.inv σf = Ab.inv σf := by
  induction h with
  | nil σ => exact ⟨Ab, hAb, fun e he => by simp at he, rfl, rfl⟩
  | @cons σ σ1 σf κ c l hrun hch ih =>
    obtain ⟨A', hA', hR', hf1, hf2⟩ := ih
    have hst := hch.steps
    -- an override at σ is harmless if a fresh Ident `z ∉ σ.alloc` is in `σ1.alloc`
    have away : ∀ z, z ∉ σ.alloc → z ∈ σ1.alloc → ∀ (A : Allocator),
        (∀ s, s ≠ σ → A.mc s = A'.mc s ∧ A.inv s = A'.inv s) →
        (∀ e ∈ l, Realises A e) ∧ A.mc σf = Ab.mc σf ∧ A.inv σf = Ab.inv σf := by
      intro z hz hz1 A hA
      have hne : ∀ s, Steps σ1 s → s ≠ σ := fun s hs e => hz (e ▸ steps_alloc_mono hs z hz1)
      refine ⟨fun e he => ?_, ?_, ?_⟩
      · obtain ⟨a1, a2⟩ := hA e.1 (hne _ (hst.1 e he))
        exact realises_congr a1 a2 (hR' e he)
      · rw [(hA σf (hne _ hst.2)).1, hf1]
      · rw [(hA σf (hne _ hst.2)).2, hf2]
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
            · refine ⟨A', hA', fun e he => ?_, hf1, hf2⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact invoke_zf_congr hop (fun e he => by rw [hT] at he; cases he)
              · exact hR' e he
            · obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hT
              have hz0 : zf e0 ∈ zsOf code p args w zf σ.F := by
                rw [zsOf_eq]; exact List.mem_map.2 ⟨e0, he0, rfl⟩
              have hzn : zf e0 ∉ σ.alloc := ((admissible_iff.1 hadm).2 _ hz0).1
              have hz1 : zf e0 ∈ σ1.alloc := by rw [hal]; exact List.mem_append_right _ hz0
              let A := overrideAt A' σ (.inv p o args w) (.inv zf)
              have hadmE : AdmEv (σ, .inv p o args w, .inv zf) := by
                show invoke L0 σ p o args w zf ≠ .inadmissible; rw [hi]; intro h; cases h
              obtain ⟨h1, h2, h3⟩ := away (zf e0) hzn hz1 A (fun s hs => overrideAt_away _ _ hs)
              refine ⟨A, overrideAt_adm hA' hadmE, fun e he => ?_, h2, h3⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact overrideAt_realises A' (σ, .inv p o args w, .inv zf)
              · exact h1 e he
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
              refine ⟨A', hA', fun e he => ?_, hf1, hf2⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact hA'0
              · exact hR' e he
            · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hM
              obtain ⟨hzn, hz1⟩ := (minted_once_meta hm).2 z hz
              let A := overrideAt A' σ (.mc p ops) (.mc M')
              obtain ⟨h1, h2, h3⟩ := away z hzn hz1 A (fun s hs => overrideAt_away _ _ hs)
              refine ⟨A, overrideAt_adm hA' (e := (σ, .mc p ops, .mc M')) hadm, fun e he => ?_, h2, h3⟩
              rcases List.mem_cons.1 he with rfl | he
              · exact overrideAt_realises A' (σ, .mc p ops, .mc M')
              · exact h1 e he
          · cases hrun
        · cases hrun

/-! ## History allocators: their choices as events -/

/-- The history allocator's choice for κ at (h, σ). -/
def chOf (A : HAllocator) (h : Hist) (σ : St) : Commit → Ch
  | .inv p o args w => .inv (A.inv h σ p o args w)
  | .mc p ops => .mc (A.mc h σ p ops)

theorem admEv_chOf {A : HAllocator} (hA : HAdm A) (h : Hist) (σ : St) (κ : Commit) :
    AdmEv (σ, κ, chOf A h σ κ) := by
  cases κ with
  | inv p o args w => exact hA.2 h σ p o args w
  | mc p ops => exact hA.1 h σ p ops

theorem runWith_of_runCH5 {A : HAllocator} (hA : HAdm A) {h : Hist} {σ σ' : St} {κ : Commit} {outs : Outs}
    (hr : runCH5 A h σ κ = some (σ', outs)) : runWith σ κ (chOf A h σ κ) = some σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runCH5] at hr
    simp only [runWith, chOf]
    split at hr
    · rename_i σ1 Z o1 hi; cases hr; simp [hi]
    · cases hr
  | mc p ops =>
    simp only [runCH5] at hr
    simp only [runWith, chOf, hA.1 h σ p ops, ↓reduceIte]
    split at hr
    · rename_i σ1 M hi; cases hr; simp [hi]
    · cases hr

theorem runC_of_realises {A : Allocator} {Ah : HAllocator} {h : Hist} {σ : St} {κ : Commit}
    (hR : Realises A (σ, κ, chOf Ah h σ κ)) : runC mrun5 A σ κ = runCH5 Ah h σ κ := by
  cases κ with
  | inv p o args w =>
    simp only [Realises, chOf] at hR
    show (match invoke L0 σ p o args w (A.inv σ p o args w) with
      | .ok σ' _ outs => some (σ', outs) | _ => none) = _
    rw [hR]; rfl
  | mc p ops =>
    simp only [Realises, chOf] at hR
    show (match metaCommitR5 σ p ops (A.mc σ p ops) with
      | .ok σ' _ => some (σ', []) | _ => none) = _
    rw [hR]; rfl

theorem allowedCR_of_realises {A : Allocator} {Ah : HAllocator} {h : Hist} {σ : St} {κ : Commit}
    {τ : Mode} {pK : Nat} {VK : List Nat}
    (hR : Realises A (σ, κ, chOf Ah h σ κ)) (hal : allowedCRH τ pK VK Ah h σ κ) : allowedCR τ pK VK A σ κ := by
  cases κ with
  | inv => trivial
  | mc p ops =>
    simp only [Realises, chOf] at hR
    simp only [allowedCRH] at hal
    simp only [allowedCR, hR]
    exact hal

/-- A K-run of a history allocator is a chain of its own choices, and every
state-based allocator making those choices has the same K-run. -/
theorem kreachHR_chain {Ah : HAllocator} (hAh : HAdm Ah) {τ : Mode} {pK : Nat} {VK : List Nat}
    {h₀ h : Hist} {σ₀ σ : St} (hk : KReachHR Ah τ pK VK h₀ σ₀ h σ) :
    ∃ evs, Chain σ₀ evs σ ∧ ∀ A, (∀ e ∈ evs, Realises A e) → KReachR mrun5 A τ pK VK σ₀ σ := by
  induction hk with
  | refl => exact ⟨[], .nil _, fun A _ => .refl⟩
  | @step h σ σ' κ outs _ hal hr ih =>
    obtain ⟨evs, hch, hK⟩ := ih
    refine ⟨evs ++ [(σ, κ, chOf Ah h σ κ)], hch.append (.cons (runWith_of_runCH5 hAh hr) (.nil _)), fun A hA => ?_⟩
    have hRe : Realises A (σ, κ, chOf Ah h σ κ) := hA _ (List.mem_append_right _ (List.mem_singleton_self _))
    exact .step (hK A (fun e he => hA e (List.mem_append_left _ he))) (allowedCR_of_realises hRe hal)
      (by rw [runC_of_realises hRe]; exact hr)

/-- A successful history-allocator script run is a chain, reproduced by every
state-based allocator making its choices. -/
theorem script_some {Ah : HAllocator} (hAh : HAdm Ah) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta) {θ' : Theta} {σ' : St} {h' : Hist},
      runScriptH5 Ah slots h σ θ cs = some (θ', σ', h') →
      ∃ evs, Chain σ evs σ' ∧ ∀ A, (∀ e ∈ evs, Realises A e) → runScript mrun5 A slots σ θ cs = some (θ', σ') := by
  intro cs
  induction cs with
  | nil =>
    intro h σ θ θ' σ' h' hr
    simp only [runScriptH5, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨[], .nil _, fun A _ => rfl⟩
  | cons c cs ih =>
    intro h σ θ θ' σ' h' hr
    simp only [runScriptH5] at hr
    split at hr
    · cases hr
    · rename_i hsl
      generalize hc : SCommit.ren (instS slots θ) c = c' at hr
      cases c' with
      | mc p ops =>
        simp only at hr
        split at hr
        · rename_i σ1 M hm
          obtain ⟨evs, hch, hA⟩ := ih _ _ _ hr
          have hMe : M = Ah.mc h σ p ops := mc5_ok_M hm
          have hrw : runWith σ (.mc p ops) (.mc (Ah.mc h σ p ops)) = some σ1 := by
            simp only [runWith, hAh.1 h σ p ops, ↓reduceIte, hm]
          refine ⟨(σ, .mc p ops, .mc (Ah.mc h σ p ops)) :: evs, .cons hrw hch, fun A hR => ?_⟩
          have h0 : A.mc σ p ops = Ah.mc h σ p ops := hR _ List.mem_cons_self
          simp only [runScript, hsl, ↓reduceIte, hc]
          show (match mrun5 σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [h0]
          show (match metaCommitR5 σ p ops (Ah.mc h σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [hm]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he))
        · cases hr
      | inv p o args w =>
        simp only at hr
        split at hr
        · rename_i σ1 Z outs hi
          obtain ⟨evs, hch, hA⟩ := ih _ _ _ hr
          have hrw : runWith σ (.inv p o args w) (.inv (Ah.inv h σ p o args w)) = some σ1 := by
            simp only [runWith, hi]
          refine ⟨(σ, .inv p o args w, .inv (Ah.inv h σ p o args w)) :: evs, .cons hrw hch, fun A hR => ?_⟩
          have h0 : invoke L0 σ p o args w (A.inv σ p o args w) = invoke L0 σ p o args w (Ah.inv h σ p o args w) :=
            hR _ List.mem_cons_self
          simp only [runScript, hsl, ↓reduceIte, hc]
          rw [h0, hi]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he))
        · cases hr

/-- A failing history-allocator script run: a chain, then at most one admissible
failing commit; every state-based allocator making those choices fails too. -/
theorem script_none {Ah : HAllocator} (hAh : HAdm Ah) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (h : Hist) (σ : St) (θ : Theta),
      runScriptH5 Ah slots h σ θ cs = none →
      ∃ evs σf, Chain σ evs σf ∧ ∃ ex : Option (Commit × Ch), (∀ x ∈ ex, AdmEv (σf, x.1, x.2)) ∧
        ∀ A, (∀ e ∈ evs, Realises A e) → (∀ x ∈ ex, Realises A (σf, x.1, x.2)) →
          runScript mrun5 A slots σ θ cs = none := by
  intro cs
  induction cs with
  | nil => intro h σ θ hr; cases hr
  | cons c cs ih =>
    intro h σ θ hr
    simp only [runScriptH5] at hr
    by_cases hsl : (!slotsOK slots θ c.idents) = true
    · refine ⟨[], σ, .nil _, none, fun x hx => by simp at hx, fun A _ _ => ?_⟩
      simp only [runScript, hsl, ↓reduceIte]
    · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hr
      generalize hc : SCommit.ren (instS slots θ) c = c' at hr
      cases c' with
      | mc p ops =>
        simp only at hr
        cases hm : metaCommitR5 σ p ops (Ah.mc h σ p ops) with
        | ok σ1 M =>
          rw [hm] at hr
          simp only at hr
          obtain ⟨evs, σf, hch, ex, hex, hA⟩ := ih _ _ _ hr
          have hMe : M = Ah.mc h σ p ops := mc5_ok_M hm
          have hrw : runWith σ (.mc p ops) (.mc (Ah.mc h σ p ops)) = some σ1 := by
            simp only [runWith, hAh.1 h σ p ops, ↓reduceIte, hm]
          refine ⟨(σ, .mc p ops, .mc (Ah.mc h σ p ops)) :: evs, σf, .cons hrw hch, ex, hex, fun A hR hX => ?_⟩
          have h0 : A.mc σ p ops = Ah.mc h σ p ops := hR _ List.mem_cons_self
          simp only [runScript, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          show (match mrun5 σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [h0]
          show (match metaCommitR5 σ p ops (Ah.mc h σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [hm]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he)) hX
        | _ =>
          refine ⟨[], σ, .nil _, some (.mc p ops, .mc (Ah.mc h σ p ops)),
            fun x hx => by simp at hx; subst hx; exact hAh.1 h σ p ops, fun A _ hX => ?_⟩
          have h0 : A.mc σ p ops = Ah.mc h σ p ops := hX _ rfl
          simp only [runScript, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          show (match mrun5 σ p ops (A.mc σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [h0]
          show (match metaCommitR5 σ p ops (Ah.mc h σ p ops) with
            | .ok σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs | _ => none) = _
          rw [hm]
      | inv p o args w =>
        simp only at hr
        cases hi : invoke L0 σ p o args w (Ah.inv h σ p o args w) with
        | ok σ1 Z outs =>
          rw [hi] at hr
          simp only at hr
          obtain ⟨evs, σf, hch, ex, hex, hA⟩ := ih _ _ _ hr
          have hrw : runWith σ (.inv p o args w) (.inv (Ah.inv h σ p o args w)) = some σ1 := by
            simp only [runWith, hi]
          refine ⟨(σ, .inv p o args w, .inv (Ah.inv h σ p o args w)) :: evs, σf, .cons hrw hch, ex, hex,
            fun A hR hX => ?_⟩
          have h0 : invoke L0 σ p o args w (A.inv σ p o args w) = invoke L0 σ p o args w (Ah.inv h σ p o args w) :=
            hR _ List.mem_cons_self
          simp only [runScript, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          rw [h0, hi]
          exact hA A (fun e he => hR e (List.mem_cons_of_mem _ he)) hX
        | _ =>
          refine ⟨[], σ, .nil _, some (.inv p o args w, .inv (Ah.inv h σ p o args w)),
            fun x hx => by simp at hx; subst hx; exact hAh.2 h σ p o args w, fun A _ hX => ?_⟩
          have h0 : invoke L0 σ p o args w (A.inv σ p o args w) = invoke L0 σ p o args w (Ah.inv h σ p o args w) :=
            hX _ rfl
          simp only [runScript, hsl, Bool.false_eq_true, ↓reduceIte, hc]
          rw [h0, hi]

/-! ## `acc_alloc_history` -/

section Main
variable {S : P2.Spec} {K : Tmpl S} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St}

/-- The script under any admissible history allocator runs (from the `∀A` hypothesis). -/
theorem script_runs (hK : AccRK mrun5 τ κ ν Γ S K) {Ah : HAllocator} (hAh : HAdm Ah) :
    ∃ θ σ₀ h₀, runScriptH5 Ah K.slots [] Γ [] K.script = some (θ, σ₀, h₀) := by
  cases hs : runScriptH5 Ah K.slots [] Γ [] K.script with
  | some r => exact ⟨r.1, r.2.1, r.2.2, rfl⟩
  | none =>
    exfalso
    obtain ⟨evs, σf, hch, ex, hex, hA⟩ := script_none hAh K.slots K.script [] Γ [] hs
    cases ex with
    | none =>
      obtain ⟨A, hAd, hR, -⟩ := realise hch Alloc0 admAlloc_A0
      obtain ⟨θ, σ₀, hI, -⟩ := hK A hAd
      have := hA A hR (fun x hx => by simp at hx)
      unfold instantiate at hI; rw [this] at hI; cases hI
    | some x =>
      have hx : AdmEv (σf, x.1, x.2) := hex x rfl
      obtain ⟨A, hAd, hR, hm, hi⟩ := realise hch _ (overrideAt_adm admAlloc_A0 hx)
      have hRx : Realises A (σf, x.1, x.2) :=
        realises_congr hm hi (overrideAt_realises Alloc0 (σf, x.1, x.2))
      obtain ⟨θ, σ₀, hI, -⟩ := hK A hAd
      have := hA A hR (fun y hy => by simp at hy; subst hy; exact hRx)
      unfold instantiate at hI; rw [this] at hI; cases hI

/-- Every K-reachable state of a history allocator, with one further admissible
choice at it, is K-reachable under an admissible state-based allocator with the same
instantiation and that choice. -/
theorem reach_realised {Ah : HAllocator} (hAh : HAdm Ah) {θ : Theta} {σ₀ : St} {h₀ : Hist}
    (hs : runScriptH5 Ah K.slots [] Γ [] K.script = some (θ, σ₀, h₀))
    {h : Hist} {σ : St} (hk : KReachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀ h σ) (x : Commit × Ch)
    (hx : AdmEv (σ, x.1, x.2)) :
    ∃ A, AdmAlloc A ∧ instantiate mrun5 Γ K A = some (θ, σ₀) ∧
      KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀ σ ∧ Realises A (σ, x.1, x.2) := by
  obtain ⟨evs0, hch0, hA0⟩ := script_some hAh K.slots K.script [] Γ [] hs
  obtain ⟨evs1, hch1, hA1⟩ := kreachHR_chain hAh hk
  obtain ⟨A, hAd, hR, hm, hi⟩ := realise (hch0.append hch1) _ (overrideAt_adm admAlloc_A0 hx)
  refine ⟨A, hAd, hA0 A (fun e he => hR e (List.mem_append_left _ he)),
    hA1 A (fun e he => hR e (List.mem_append_right _ he)),
    realises_congr hm hi (overrideAt_realises Alloc0 (σ, x.1, x.2))⟩

/-- A dummy admissible event at any state (used when no further choice is needed). -/
theorem admEv_dummy (σ : St) : AdmEv (σ, .inv 0 0 [] [], .inv (Alloc0.inv σ 0 0 [] [])) :=
  admAlloc_A0.2 σ 0 0 [] []

/-- **`acc_alloc_history`** (C-4.6 §1.2 E-Alloc; B-ALLOC). For every τ, κ, ν, Γ and
S: if a template K satisfies FS-14's conditions under every admissible state-based
allocator (Model-C4.5), it satisfies them under every admissible FS-0
history-based allocator. -/
theorem accRK_accHR (hK : AccRK mrun5 τ κ ν Γ S K) :
    ∀ Ah : HAllocator, HAdm Ah →
      ∃ θ σ₀ h₀, runScriptH5 Ah K.slots [] Γ [] K.script = some (θ, σ₀, h₀) ∧
        A0 K θ Γ σ₀ τ ν ∧
        A1 K θ Γ (reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) ∧
        A2On K θ (stepHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) (reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) ∧
        A3 K θ ν (reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) ∧
        A4 K θ (reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) ∧
        A5On K θ (stepHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) (reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) ∧
        (κ ≠ .opaque → T1 K θ (reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀) ∧ T2 K θ σ₀) ∧
        (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
        K.lamDisjoint := by
  intro Ah hAh
  obtain ⟨θ, σ₀, h₀, hs⟩ := script_runs hK hAh
  -- the conditions under a realising allocator, with the instantiation matched
  have get : ∀ A, AdmAlloc A → instantiate mrun5 Γ K A = some (θ, σ₀) →
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀) ∧
      A2R K θ mrun5 A τ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀) ∧
      A4 K θ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀) ∧
      A5R K θ mrun5 A τ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint := by
    intro A hA hI
    obtain ⟨θ', σ', hI', rest⟩ := hK A hA
    rw [hI] at hI'
    simp only [Option.some.injEq, Prod.mk.injEq] at hI'
    obtain ⟨rfl, rfl⟩ := hI'
    exact rest
  -- one realising allocator for the script alone
  obtain ⟨As, hAs, hIs, -, -⟩ := reach_realised (τ := τ) hAh hs .refl (.inv 0 0 [] [], .inv (Alloc0.inv σ₀ 0 0 [] [])) (admEv_dummy σ₀)
  obtain ⟨g0, g1, -, -, -, -, g7, g8, g9⟩ := get As hAs hIs
  -- a realising allocator for each reachable state
  have atR : ∀ σ, reachHR Ah τ K.pK (K.VKθ θ) h₀ σ₀ σ → ∃ A, AdmAlloc A ∧
      instantiate mrun5 Γ K A = some (θ, σ₀) ∧ KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀ σ := by
    rintro σ ⟨h, hk⟩
    obtain ⟨A, hA, hI, hk', -⟩ := reach_realised hAh hs hk (.inv 0 0 [] [], .inv (Alloc0.inv σ 0 0 [] [])) (admEv_dummy σ)
    exact ⟨A, hA, hI, hk'⟩
  -- and for each step
  have atS : ∀ σ κ' σ' outs, stepHR Ah τ K.pK (K.VKθ θ) h₀ σ₀ σ κ' σ' outs → ∃ A, AdmAlloc A ∧
      instantiate mrun5 Γ K A = some (θ, σ₀) ∧ KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀ σ ∧
      allowedCR τ K.pK (K.VKθ θ) A σ κ' ∧ runC mrun5 A σ κ' = some (σ', outs) := by
    rintro σ κ' σ' outs ⟨h, hk, hal, hr⟩
    obtain ⟨A, hA, hI, hk', hRe⟩ := reach_realised hAh hs hk (κ', chOf Ah h σ κ') (admEv_chOf hAh h σ κ')
    exact ⟨A, hA, hI, hk', allowedCR_of_realises hRe hal, by rw [runC_of_realises hRe]; exact hr⟩
  refine ⟨θ, σ₀, h₀, hs, g0, ?_, ?_, ?_, ?_, ?_, ?_, g8, g9⟩
  · refine ⟨g1.local_, fun σ hσ => ?_, g1.equiv, fun σ hσ => ?_⟩
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact (get A hA hI).2.1.defined σ hk
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact (get A hA hI).2.1.ents σ hk
  · intro σ hσ κ' σ' outs hR
    obtain ⟨A, hA, hI, hk, hal, hr⟩ := atS σ κ' σ' outs hR
    exact (get A hA hI).2.2.1 σ hk κ' σ' outs hal hr
  · intro σ hσ
    obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
    exact (get A hA hI).2.2.2.1 σ hk
  · intro σ hσ
    obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
    exact (get A hA hI).2.2.2.2.1 σ hk
  · intro σ hσ κ' σ' outs hR
    obtain ⟨A, hA, hI, hk, hal, hr⟩ := atS σ κ' σ' outs hR
    exact (get A hA hI).2.2.2.2.2.1 σ hk κ' σ' outs hal hr
  · intro hκ
    obtain ⟨t1, t2⟩ := g7 hκ
    refine ⟨⟨t1.inj, t1.sub, fun σ hσ => ?_, fun E j hE => ⟨(t1.ent E j hE).1, fun σ hσ => ?_⟩, t1.entNeeded⟩, t2⟩
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact ((get A hA hI).2.2.2.2.2.2.1 hκ).1.rel σ hk
    · obtain ⟨A, hA, hI, hk⟩ := atR σ hσ
      exact (((get A hA hI).2.2.2.2.2.2.1 hκ).1.ent E j hE).2 σ hk

end Main

/-- **`acc_alloc_history`** (C-4.6 §1.2 E-Alloc; B-ALLOC), every τ, κ, ν, Γ, S, on
Model-C4.5. -/
theorem acc_alloc_history {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccR mrun5 τ κ ν Γ S → AccHR τ κ ν Γ S := by
  rintro ⟨K, hK⟩
  exact ⟨K, accRK_accHR hK⟩

/-- Frozen corollary in F-013's relation (`AccH`, Model-C4.4 history runs). -/
theorem acc_alloc_history_frozen {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccR mrun5 .frozen κ ν Γ S → C44.Acc.AccH .frozen κ ν Γ S :=
  fun h => accHR_frozen_iff.1 (acc_alloc_history h)

/-- Model-C4.4 form: `Acc mrunR .frozen ⇒ AccH .frozen` (F-013's open `Acc ⇒ AccH`). -/
theorem acc_alloc_history_c44_frozen {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    P2.Acc mrunR .frozen κ ν Γ S → C44.Acc.AccH .frozen κ ν Γ S :=
  fun h => acc_alloc_history_frozen (accR_mrun5_iff.2 (accR_frozen_iff.2 h))

end Quintessence.C45.Acc
