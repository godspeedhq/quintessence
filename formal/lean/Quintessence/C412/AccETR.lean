import Quintessence.C412.AccEMach
import Quintessence.C44.Accommodation2.TRAcc
import Quintessence.C48.PortTR

/-!
# M10-1 transfer: S_TR on the corrected-cost machine `L0E` (C-4.10's L0E′)

Status: **Machine-checked.** Mechanical port of `C410/TR.lean` with `L0E` for `L0E` (C412/AccEMach.lean's
machine lemmas). The template invocations equal `invoke L0` because the template's guards are
`self` (no cost-dependent budget veto) and TC-agreeing. The original module doc follows.


# C-4.10 transfer: `S_TR` / `K_tr` on the corrected machine (`AccRE`, F-023)

Status: **Machine-checked.**

`K_tr` is the one template that genuinely uses TC: `Inv_TR(8)` (a `self` guard over `Node`)
and `move`'s `cycle` code guard `gCyc` (start `$1`). Both are `safe` (F-021), so they agree
under `L0E` and `L0` (`gCyc` on `Asig`-matching arguments, which `invoke` checks first).

* `inv_state_holds` (here): **Inv-STATE on the corrected machine for agreeing guards.** C44's
  `inv_stateG` is stated for `L0` only; on `L0E`-reachable states the `L0` form fails in general
  (a guard admitted by `evalC` need not hold under `eval`), but for a guard that agrees
  (`AgreeF0`) it holds — re-proved here over `StepsG L0E`. This is what `tf_of` needs (the
  template's eight guards, all `safe`).
* `vetoV_sound` (here): the `L0E` violation check enforces every triggered agreeing own guard.
* `invC_tr`: on `TF` states, `invoke L0E = invoke L0` for `init`, `insertChild`, `deleteLeaf`,
  `move`; the C44 invocation lemmas are wrapped (`invoke_ins_ok`, …).
* `trinv`, `tr_effect`, `a1_core` … `t1_core`: C44's proofs re-run on the corrected machine.
* **`acc_trRE : AccRE .frozen .strict .strict genesis STR`** — MC-T24 on the corrected machine.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C412.E.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc2 hiding a1_core a2_core a3_core a4_core a5_core absentL alpha_seq alphaO alphaR codeDel
  codeIns ents_alpha gd_ne invoke_ins_inadm RS rz_inv rz_mc SR t1_core TF Tof_ins TS VK_eq VS_eq
open Quintessence.C44.AccTR
open Quintessence.C44.Acc (rows_setEq)
open Quintessence.C48
open Quintessence.C412 (L0E L0E_eval)
open Quintessence.C412.WC (L0E_qsound live_L0E scope_L0E applyOps_L0E metaCommit_L0E metaCommitRL_L0E)
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)

/-! ## Machine lemmas used by the TR proofs (corrected machine) -/

theorem inv_meta :
    (∀ σ : St, Reachable σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
      (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L0 code, isMetaHead x = false) ∧
      (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false)) ∧
    (∀ (σ σ' : St) (p : Nat) (ops : List MetaOpR) (M M' : List Nat),
      metaCommitR σ p ops M = .ok σ' M' → ∀ f : FactL, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ (σ σ' : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L0E σ p o args w zf = .ok σ' Z outs → ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) := by
  refine ⟨fun σ h => ?_, fun _ _ _ _ _ _ h f hf => by obtain ⟨_, _, h, _⟩ := metaCommitR_ok h; exact meta_user h f hf,
   fun _ _ _ _ _ _ _ _ _ h g hg => invoke_nonuser h hg⟩
  have := Quintessence.C44.MetaInv_reachableG (reach_reachG h)
  rw [scope_L0E] at this
  exact this

theorem inv_fresh_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M') :
    ∀ z ∈ M', z ∉ live L0 σ.F ∧ z ∉ σ.alloc := by
  obtain ⟨_, _, _, rfl, hadm⟩ := metaCommitR_ok h
  intro z hz
  have := ((admissibleMR_iff.1 hadm).1.2) z hz
  exact ⟨this.2.1, this.1⟩

theorem rel_new_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M) {r q : Nat} {m : Mode} {s : List Srt}
    (hr : Fact.rel r q m s ∈ σ'.F) : Fact.rel r q m s ∈ σ.F ∨ r ∈ M := by
  obtain ⟨ops', _, hmc, _, _⟩ := metaCommitR_ok h
  obtain ⟨ws, hws, rfl, hM, _⟩ := metaCommit_ok hmc
  have key := applyOps_mem (p := p)
    (P := fun ws => ∀ r q m s, Fact.rel r q m s ∈ ws.F → Fact.rel r q m s ∈ σ.F ∨ r ∈ ops'.flatMap MetaOp.mints)
    ops' (fun ws op ws' hop hP h1 => by
      intro r q m s hr
      rcases applyOp_new h1 _ hr with h2 | h2
      · exact hP _ _ _ _ h2
      · refine Or.inr (List.mem_flatMap.2 ⟨op, hop, ?_⟩)
        cases op with
        | register rs sorts mode =>
          simp only [opFacts, List.mem_map] at h2
          obtain ⟨e, he, he'⟩ := h2
          simp only [Fact.rel.injEq] at he'
          obtain ⟨rfl, -, -, -⟩ := he'
          exact (List.of_mem_zip he).1
        | _ => simp [opFacts] at h2)
    ops' (fun _ h => h) ⟨σ.F, σ.alloc, [], []⟩ 0 ws (fun r q m s h => Or.inl h) (by rw [← applyOps_L0E]; exact hws) r q m s hr
  rw [hM]; exact key

theorem guard_persist {σ₀ σ : St} (hr0 : Reachable σ₀) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ₀.F) (hs : Steps σ₀ σ) {c q : Nat} {κ : Formula}
    (hg : Fact.guard c q SELF κ ∈ σ₀.F) (hsc : h ∈ scope L0 κ) : Fact.guard c q SELF κ ∈ σ.F := by
  induction hs with
  | refl => exact hg
  | @tail σ1 σ2 hs1 st ih =>
    have hR1 := reachable_steps hr0 hs1
    have hrel1 := (frozen_steps hr0 hrel hs1).1
    exact ((inv_frozen hR1 st hrel1).2.1 c q κ hsc).2 ih

/-- **Inv-STATE on the corrected machine, for guards whose verdict agrees** (`AgreeF0`). -/
theorem inv_state_agree {σ : St} (hr : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true → AgreeF0 κ →
      eval κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', StepsG L0E genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      κ.stateC = true → AgreeF0 κ → eval κ (idS σ'.F) (metaParams q) = true from this σ (reach_reachG hr)
  intro σ' hs
  induction hs with
  | refl => intro c q g κ hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g κ hm hst hag
    have hst' := hst
    simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at hst'
    obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := hst'
    cases st with
    | mc p ops M h =>
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst hag]
        refine (eval_congr (post_seteq hpost fun x => ?_) (PRel.refl _) 64).1
        exact rows_seteq fun vs => ((meta_user h _ rfl).symm)
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        exact (hag _ _).symm.trans hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L0 κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev := (fuel_respected h hold (by rw [scope_L0E]; exact ht)).2
        rw [show L0E.eval κ _ _ = L0.eval κ _ _ from hag _ _] at hev
        have e1 : eval κ (idS σ2.F) (metaParams q) =
            eval κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
          (eval_congr (S := conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (S' := idS σ2.F)
            (post_seteq hpost fun x => SetEq.refl (rows σ2.F x)) (PRel.refl _) 64).1
        rw [e1, ← eval_params hprin hinvk _ (P := metaParams q) (P' := conParams p o) rfl rfl rfl]
        exact hev
      · rw [← ih c q g κ hold hst hag]
        refine (eval_congr (fun r hr => ?_) (PRel.refl _) 64).1
        have hp := List.all_eq_true.1 hpost r hr
        cases r with
        | post x =>
          have hx : x ∈ scope L0 κ := List.mem_map.2 ⟨_, hr, rfl⟩
          refine rows_seteq fun vs => ⟨fun h1 => ?_, fun h1 => ?_⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

theorem inv_state_holds {σ : St} (hr : Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true)
    (hag : AgreeF0 κ := by exact agreeF0_of_safe rfl) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  inv_state_agree hr c q g κ hm hst hag

/-- The corrected violation check enforces every triggered own guard that agrees. -/
theorem vetoV_sound {F F' dm dp : List FactL} {p o : Nat} (hV : vetoV L0E F F' dm dp p o = [])
    {c q : Nat} {κ : Formula} (hm : Fact.guard c q SELF κ ∈ F) (ht : touches (scope L0 κ) (dm ++ dp) = true)
    (hag : AgreeF0 κ := by exact agreeF0_of_safe rfl) :
    eval κ (conS F F' dm dp) (conParams p o) = true := by
  refine Classical.byContradiction fun hn => ?_
  have hx : (c, SELF, κ) ∈ (trig L0E F dm dp).filter (fun e => violHit L0E F F' dm dp p o e.2.1 e.2.2) := by
    refine List.mem_filter.2 ⟨mem_trig.2 ⟨q, hm, by rw [scope_L0E]; exact ht⟩, ?_⟩
    unfold violHit
    rw [show L0E.eval κ _ _ = L0.eval κ _ _ from hag _ _]
    simp [budgetHit, L0, hn]
  have : c ∈ vetoV L0E F F' dm dp p o := by
    unfold vetoV; rw [mem_dedup]; exact List.mem_map.2 ⟨_, hx, rfl⟩
  rw [hV] at this; cases this

/-! ## `invoke L0E = invoke L0` for `K_tr`'s operations on `TF` states -/

theorem grd_agree {n r c : Nat} : ∀ κ ∈ grdTR n r c, AgreeF0 κ := by
  intro κ hκ
  simp only [grdTR, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact agreeF0_of_safe rfl

theorem tr_hT {n r c oI oS oD oM : Nat} {F : List FactL} (hK : TF n r c oI oS oD oM F) {W : List Nat}
    (hW : ∀ x ∈ W, x = n ∨ x = r ∨ x = c) :
    ∀ c' q g κ, Fact.guard c' q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → AgreeF0 κ := by
  intro c' q g κ hm ⟨x, hx, hxW⟩
  have : n ∈ scope L0 κ ∨ r ∈ scope L0 κ ∨ c ∈ scope L0 κ := by
    rcases hW x hxW with rfl | rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  exact grd_agree κ (hK.guards c' q g κ hm this).2

/-- Every guard over `Node`, `Root`, `Child` is `self` (no cost-dependent budget). -/
theorem tr_hS {n r c oI oS oD oM : Nat} {F : List FactL} (hK : TF n r c oI oS oD oM F) {W : List Nat}
    (hW : ∀ x ∈ W, x = n ∨ x = r ∨ x = c) :
    ∀ c' q g κ, Fact.guard c' q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → g = SELF := by
  intro c' q g κ hm ⟨x, hx, hxW⟩
  have : n ∈ scope L0 κ ∨ r ∈ scope L0 κ ∨ c ∈ scope L0 κ := by
    rcases hW x hxW with rfl | rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  exact (hK.guards c' q g κ hm this).1

theorem invC_tr {n r c oI oS oD oM : Nat} {σ : St} (hK : TF n r c oI oS oD oM σ.F) {o : Nat}
    (ho : o = oI ∨ o = oS ∨ o = oD ∨ o = oM) {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} :
    invoke L0E σ p o args w zf = invoke L0 σ p o args w zf := by
  rcases ho with rfl | rfl | rfl | rfl
  · exact invoke_congr_ok hK.opI rfl (tr_hT hK (by intro x hx; simp [codeInit] at hx; rcases hx with h | h <;> simp [h])) (tr_hS hK (by intro x hx; simp [codeInit] at hx; rcases hx with h | h <;> simp [h]))
  · exact invoke_congr_ok hK.opS rfl (tr_hT hK (by intro x hx; simp [codeIns] at hx; rcases hx with h | h <;> simp [h])) (tr_hS hK (by intro x hx; simp [codeIns] at hx; rcases hx with h | h <;> simp [h]))
  · exact invoke_congr_ok hK.opD rfl (tr_hT hK (by intro x hx; simp [codeDel] at hx; rcases hx with h | h <;> simp [h])) (tr_hS hK (by intro x hx; simp [codeDel] at hx; rcases hx with h | h <;> simp [h]))
  · exact invoke_congr_ok hK.opM rfl (tr_hT hK (by intro x hx; simp [codeMv] at hx; simp [hx])) (tr_hS hK (by intro x hx; simp [codeMv] at hx; simp [hx]))

theorem init_no_ok {n r c oI oS oD oM z : Nat} {σ σ' : St} (hK : TF n r c oI oS oD oM σ.F)
    (hz : [Val.id z] ∈ rows σ.F r) {gR : Nat} (hg : Fact.guard gR pK SELF (TRoot r) ∈ σ.F)
    {p : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p oI args w zf = .ok σ' Z outs) : False := by
  rw [invC_tr hK (by simp)] at h
  exact C44.AccTR.init_no_ok hK hz hg h

section Wrap
variable {n r c oI oS oD oM : Nat} {σ : St}

theorem invoke_del_ok (p x : Nat) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hx : isN (rows σ.F n) x) (hxR : [Val.id x] ∉ rows σ.F r)
    (hleaf : ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c) (hxa : x ∈ σ.alloc) :
    invoke L0E σ p oD (aD x) [] zf = .ok ⟨FpOf (codeDel n r c) p (aD x) [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_del_ok p x zf hK hx hxR hleaf hxa

theorem invoke_del_fail (p x : Nat) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hxa : x ∈ σ.alloc) {l : Str}
    (hf : firstFail L0 (codeDel n r c).G (progS σ.F (codeDel n r c).Rd) (P0of p (aD x) []) = some l) :
    invoke L0E σ p oD (aD x) [] zf = .fail l := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_del_fail p x zf hK hxa hf

theorem invoke_ins_ok (q p : Nat) (i : Int) (l : Str) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hp : isN (rows σ.F n) p)
    (hb : 0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) p (i - 1))) (hpa : p ∈ σ.alloc)
    (hadm : admissible L0 σ (litsI oS (aI p i l) []) [zf (0, [])] = true) :
    invoke L0E σ q oS (aI p i l) [] zf =
      .ok ⟨FpOf (codeIns n c) q (aI p i l) [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ [(0, [], zf (0, []))]
        [[[.id (zf (0, []))]]] := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_ins_ok q p i l zf hK hp hb hpa hadm

theorem invoke_ins_inadm (q p : Nat) (i : Int) (l : Str) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hp : isN (rows σ.F n) p)
    (hb : 0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) p (i - 1))) (hpa : p ∈ σ.alloc)
    (hadm : admissible L0 σ (litsI oS (aI p i l) []) [zf (0, [])] = false) :
    invoke L0E σ q oS (aI p i l) [] zf = .inadmissible := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_ins_inadm q p i l zf hK hp hb hpa hadm

theorem invoke_ins_fail (q p : Nat) (i : Int) (l : Str) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hpa : p ∈ σ.alloc) {ℓ : Str}
    (hf : firstFail L0 (codeIns n c).G (progS σ.F (codeIns n c).Rd) (P0of q (aI p i l) []) = some ℓ) :
    invoke L0E σ q oS (aI p i l) [] zf = .fail ℓ := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_ins_fail q p i l zf hK hpa hf

theorem invoke_mv_ok (q x p : Nat) (i : Int) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hx : isN (rows σ.F n) x) (hpN : isN (rows σ.F n) p)
    (hxR : [Val.id x] ∉ rows σ.F r) (hcyc : ¬ (p = x ∨ AncR (rows σ.F c) p x)) (hb : MvPos (rows σ.F c) x p i)
    (hxa : x ∈ σ.alloc) (hpa : p ∈ σ.alloc) :
    invoke L0E σ q oM (aM x p i) [] zf = .ok ⟨FpOf (codeMv n r c) q (aM x p i) [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_mv_ok q x p i zf hK hx hpN hxR hcyc hb hxa hpa

theorem invoke_mv_fail (q x p : Nat) (i : Int) (zf : Nat × List Val → Nat) (hK : TF n r c oI oS oD oM σ.F)
    (hxa : x ∈ σ.alloc) (hpa : p ∈ σ.alloc) {ℓ : Str}
    (hf : firstFail L0 (codeMv n r c).G (progS σ.F (codeMv n r c).Rd) (P0of q (aM x p i) []) = some ℓ) :
    invoke L0E σ q oM (aM x p i) [] zf = .fail ℓ := by
  rw [invC_tr hK (by simp)]; exact C44.AccTR.invoke_mv_fail q x p i zf hK hxa hpa hf

end Wrap

theorem invoke_eq_malformed {code : Code Formula Query} {σ : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (hop : findOp σ.F o = some code) (hw : wellShaped code args w = false) :
    invoke L0E σ p o args w zf = .malformed := by
  unfold invoke; rw [hop]; simp only [hw, Bool.not_false, ↓reduceIte]

/-! ## C44's run invariant and conditions, re-run on the corrected machine -/

/-! ## `Root` is unchanged by every admitted invocation -/

theorem root_step {n r c oI oS oD oM z gR : Nat} {σ σ' : St} (hK : TF n r c oI oS oD oM σ.F)
    (hz : [Val.id z] ∈ rows σ.F r) (hg : Fact.guard gR pK SELF (TRoot r) ∈ σ.F) (hty' : TyR (rows σ'.F r))
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p o args w zf = .ok σ' Z outs) (t : List Val) :
    t ∈ rows σ'.F r ↔ t ∈ rows σ.F r := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  refine Classical.byContradiction fun hc => ?_
  have hmem : Fact.user r t ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
    by_cases h1 : Fact.user r t ∈ σ.F
    · have h2 : Fact.user r t ∉ σ'.F := fun h2 => hc ⟨fun _ => mem_rows.2 h1, fun _ => mem_rows.2 h2⟩
      exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
    · have h2 : Fact.user r t ∈ σ'.F := Classical.byContradiction fun h2 =>
        hc ⟨fun h3 => absurd (mem_rows.1 h3) h2, fun h3 => absurd (mem_rows.1 h3) h1⟩
      exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
  have ht : touches (scope L0 (TRoot r)) (σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
      σ'.F.filter (fun f => decide (f ∉ σ.F))) = true :=
    touches_iff.2 ⟨_, hmem, by simp [scope, L0, TRoot, Formula.refs, Ref.head, Fact.head]⟩
  have hev := vetoV_sound hI.hV hg ht
  rcases eval_TRoot.1 hev with h1 | h1
  · exact h1 ⟨z, hz⟩
  · rcases List.mem_append.1 hmem with hd | hd
    · obtain ⟨x, rfl⟩ := hK.T.tyR t (mem_rows.2 (List.mem_filter.1 hd).1)
      exact h1 ⟨x, Or.inr (mem_rows.2 hd)⟩
    · obtain ⟨x, rfl⟩ := hty' t (mem_rows.2 (List.mem_filter.1 hd).1)
      exact h1 ⟨x, Or.inl (mem_rows.2 hd)⟩

/-! ## Typing on reachable states -/

section Typ
variable {σ : St} (hR : Reachable σ)
include hR

theorem typedN {n : Nat} (hrel : Fact.rel n pK .frozen [.ident, .str] ∈ σ.F) : TyN (rows σ.F n) := by
  apply tyN_iff.1
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR n t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  exact h2

theorem typedR {r : Nat} (hrel : Fact.rel r pK .frozen [.ident] ∈ σ.F) : TyR (rows σ.F r) := by
  apply tyR_iff.1
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR r t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  exact h2

theorem typedC {c : Nat} (hrel : Fact.rel c pK .frozen [.ident, .int, .ident] ∈ σ.F) : TyC (rows σ.F c) := by
  apply tyC_iff.1
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR c t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  exact h2

end Typ

/-! ## The run invariant from `σ₁` -/

/-- The run state predicate. -/
structure TS (n r c oI oS oD oM gR z : Nat) (σ : St) : Prop where
  R : Reachable σ
  K : TF n r c oI oS oD oM σ.F
  root : ∀ t, t ∈ rows σ.F r ↔ t = [.id z]
  gR : Fact.guard gR pK SELF (TRoot r) ∈ σ.F
  sn : ∀ o, Fact.seal n o ∈ σ.F → o = oI ∨ o = oS ∨ o = oD
  sr : ∀ o, Fact.seal r o ∈ σ.F → o = oI
  sc : ∀ o, Fact.seal c o ∈ σ.F → o = oS ∨ o = oD ∨ o = oM

section Run
variable {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat}

abbrev S1 (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat) : St := σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z

theorem gd_ne (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)) :
    n ≠ r ∧ n ≠ c ∧ r ≠ c ∧ oI ≠ oS ∧ oI ≠ oD ∧ oI ≠ oM ∧ oS ≠ oD ∧ oS ≠ oM ∧ oD ≠ oM := by
  have h := hg.1
  obtain ⟨a1, h⟩ := List.nodup_cons.1 h
  obtain ⟨a2, h⟩ := List.nodup_cons.1 h
  obtain ⟨a3, h⟩ := List.nodup_cons.1 h
  obtain ⟨a4, h⟩ := List.nodup_cons.1 h
  obtain ⟨a5, h⟩ := List.nodup_cons.1 h
  obtain ⟨a6, h⟩ := List.nodup_cons.1 h
  exact ⟨fun e => a1 (by simp [e]), fun e => a1 (by simp [e]), fun e => a2 (by simp [e]),
    fun e => a4 (by simp [e]), fun e => a4 (by simp [e]), fun e => a4 (by simp [e]),
    fun e => a5 (by simp [e]), fun e => a5 (by simp [e]), fun e => a6 (by simp [e])⟩

theorem s1_mem {f : FactL} (hf : f ∈ FKtr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) :
    f ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F := List.mem_append_left _ hf

theorem rows_s1 (hnr : n ≠ r) (t : List Val) :
    t ∈ rows (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F r ↔ t = [.id z] := by
  rw [mem_rows]; simp [σ1tr, FKtr, hnr, Ne.symm hnr]

theorem tf_of (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
    (hr1 : Reachable (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z)) {σ : St}
    (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ)
    (hroot : ∀ t, t ∈ rows σ.F r ↔ t = [.id z]) : TS n r c oI oS oD oM gR z σ := by
  obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
  have hR := reachable_steps hr1 hs
  have hU := inv_uniq hR
  have relN : Fact.rel n pK .frozen [.ident, .str] ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F :=
    s1_mem (by simp [FKtr])
  have relR : Fact.rel r pK .frozen [.ident] ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F :=
    s1_mem (by simp [FKtr])
  have relC : Fact.rel c pK .frozen [.ident, .int, .ident] ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F :=
    s1_mem (by simp [FKtr])
  obtain ⟨hrelN, hsealN⟩ := frozen_steps hr1 relN hs
  obtain ⟨hrelR, hsealR⟩ := frozen_steps hr1 relR hs
  obtain ⟨hrelC, hsealC⟩ := frozen_steps hr1 relC hs
  have gp : ∀ {g : Nat} {κ : Formula}, Fact.guard g pK SELF κ ∈ FKtr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 →
      n ∈ scope L0 κ → Fact.guard g pK SELF κ ∈ σ.F :=
    fun hm hsc => guard_persist hr1 relN hs (s1_mem hm) hsc
  have gpr : ∀ {g : Nat} {κ : Formula}, Fact.guard g pK SELF κ ∈ FKtr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 →
      r ∈ scope L0 κ → Fact.guard g pK SELF κ ∈ σ.F :=
    fun hm hsc => guard_persist hr1 relR hs (s1_mem hm) hsc
  have hgR : Fact.guard gR pK SELF (TRoot r) ∈ σ.F :=
    gpr (by simp [FKtr]) (by simp [scope, L0, TRoot, Formula.refs, Ref.head])
  have e1 := inv_state_holds hR (gp (g := g1) (κ := I1 .post n r c) (by simp [FKtr])
    (by simp [scope, L0, I1, imp, Formula.refs, Ref.head])) rfl
  have e3 := inv_state_holds hR (gp (g := g3) (κ := I3 .post n r c) (by simp [FKtr])
    (by simp [scope, L0, I3, imp, exNode, Formula.refs, Ref.head])) rfl
  have e4 := inv_state_holds hR (gp (g := g4) (κ := I4 .post n r c) (by simp [FKtr])
    (by simp [scope, L0, I4, imp, exNode, Formula.refs, Ref.head])) rfl
  have e5 := inv_state_holds hR (gp (g := g5) (κ := I5 .post n r c) (by simp [FKtr])
    (by simp [scope, L0, I5, imp, exNode, Formula.refs, Ref.head])) rfl
  have e6 := inv_state_holds hR (guard_persist hr1 relC hs (s1_mem (f := Fact.guard g6 pK SELF (I6 .post n r c)) (by simp [FKtr]))
    (by simp [scope, L0, I6, imp, Formula.refs, Ref.head])) rfl
  have e7 := inv_state_holds hR (guard_persist hr1 relC hs (s1_mem (f := Fact.guard g7 pK SELF (I7 .post n r c)) (by simp [FKtr]))
    (by simp [scope, L0, I7, imp, Formula.refs, Ref.head])) rfl
  have e8 := inv_state_holds hR (gp (g := g8) (κ := I8 .post n r c) (by simp [FKtr])
    (by simp [scope, L0, I8, imp, exNode, anc, Formula.refs, Ref.head])) rfl
  have tN := typedN hR hrelN
  have tR := typedR hR hrelR
  have tC := typedC hR hrelC
  have e2 : eval (I2 .post n r c) (idS σ.F) (metaParams pK) = true := by
    rw [eval_I2]
    show Sem2 (rows σ.F r)
    refine ⟨⟨z, (hroot _).2 rfl⟩, fun x y hx hy => ?_⟩
    have h1 := (hroot _).1 hx; have h2 := (hroot _).1 hy
    simp only [List.cons.injEq, Val.id.injEq, and_true] at h1 h2
    rw [h1, h2]
  have hT : TInv (rows σ.F n) (rows σ.F r) (rows σ.F c) :=
    (evals_iff (mk := .post) (S := idS σ.F) (P := metaParams pK) tN tR tC).1 ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
  have hguard : ∀ c' q g κ, Fact.guard c' q g κ ∈ σ.F → (n ∈ scope L0 κ ∨ r ∈ scope L0 κ ∨ c ∈ scope L0 κ) →
      g = SELF ∧ κ ∈ grdTR n r c := by
    intro c' q g κ hm hsc
    have key : ∀ {h a : Nat} {s : List Srt}, Fact.rel h a .frozen s ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F →
        h ∈ scope L0 κ → g = SELF ∧ κ ∈ grdTR n r c := by
      intro h a s hrel hh
      rcases frozen_noninterference hr1 hrel hs c' q g κ hm hh with ⟨hg', h0⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩
      · refine ⟨hg', ?_⟩
        simp [σ1tr, FKtr] at h0
        rcases h0 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [grdTR]
      · simp [σ1tr, FKtr] at h0
    rcases hsc with h | h | h
    · exact key relN h
    · exact key relR h
    · exact key relC h
  have sv : ∀ {h o : Nat}, Fact.seal h o ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F →
      Fact.seal h o ∈ FKtr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 := by
    intro h o hm
    simp only [σ1tr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact hm
    · cases hm
    · cases hm
  refine ⟨hR, ⟨hnr, hnc, hrc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT, hguard⟩, hroot, hgR, ?_, ?_, ?_⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (s1_mem (by simp [FKtr]))⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (s1_mem (by simp [FKtr]))⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (s1_mem (by simp [FKtr]))⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (s1_mem (by simp [FKtr]))⟩
  · exact (hsealN oS).2 (s1_mem (by simp [FKtr]))
  · exact (hsealC oS).2 (s1_mem (by simp [FKtr]))
  · exact (hsealN oD).2 (s1_mem (by simp [FKtr]))
  · exact (hsealC oD).2 (s1_mem (by simp [FKtr]))
  · exact (hsealC oM).2 (s1_mem (by simp [FKtr]))
  · intro o ho
    have := sv ((hsealN o).1 ho)
    simp [FKtr, hnr, hnc] at this
    omega
  · intro o ho
    have := sv ((hsealR o).1 ho)
    simp [FKtr, hnr, hrc, Ne.symm hnr] at this
    omega
  · intro o ho
    have := sv ((hsealC o).1 ho)
    simp [FKtr, hnc, hrc, Ne.symm hnc, Ne.symm hrc] at this
    omega

theorem root_inv (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
    (hr1 : Reachable (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z)) {σ : St}
    (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) : ∀ t, t ∈ rows σ.F r ↔ t = [.id z] := by
  induction hs with
  | refl => exact rows_s1 (gd_ne hg).1
  | @tail σa σb hs1 st ih =>
    have hS := tf_of hg hr1 hs1 ih
    cases st with
    | inv p o args w zf Z outs h =>
      have hRb : Reachable σb := hS.R.step (.inv p o args w zf Z outs h)
      have relR : Fact.rel r pK .frozen [.ident] ∈ (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F :=
        s1_mem (by simp [FKtr])
      have hrel := (frozen_steps hr1 relR (hs1.tail (.inv p o args w zf Z outs h))).1
      intro t
      exact (root_step hS.K ((ih _).2 rfl) hS.gR (typedR hRb hrel) h t).trans (ih t)
    | mc p ops M h =>
      intro t
      rw [mem_rows, meta_rows h r t, ← mem_rows]
      exact ih t

/-- **The run invariant.** -/
theorem trinv (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
    (hr1 : Reachable (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z)) {σ : St}
    (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) : TS n r c oI oS oD oM gR z σ :=
  tf_of hg hr1 hs (root_inv hg hr1 hs)

end Run


/-! ## Effect of an admitted invocation -/

section Effect
variable {n r c oI oS oD oM gR z : Nat} {σ σ' : St}

theorem core9_ok2 {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat} {F' : List FactL}
    {alloc : List Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {Z' : List (Nat × List Val × Nat)} {outs' : Outs}
    (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .ok σ' Z' outs') :
    allA = true ∧ ff = none ∧ fr = true := by
  unfold core9 at h
  cases wsh <;> simp at h
  cases tb <;> simp at h
  cases allA <;> simp at h
  cases ff <;> simp at h
  cases fr <;> simp at h
  exact ⟨rfl, rfl, rfl⟩

theorem userU {h o : Nat} (hso : ∀ o', Fact.seal h o' ∈ σ.F → o' ≠ o)
    {p : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (hI : invoke L0E σ p o args w zf = .ok σ' Z outs) (t : List Val) :
    Fact.user h t ∈ σ'.F ↔ Fact.user h t ∈ σ.F := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok hI
  refine Classical.byContradiction fun hc => ?_
  have hmem : Fact.user h t ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
    by_cases h1 : Fact.user h t ∈ σ.F
    · have h2 : Fact.user h t ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
      exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
    · have h2 : Fact.user h t ∈ σ'.F := Classical.byContradiction fun h2 =>
        hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
      exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
  have := hI.hsealed _ hmem
  simp only [sealedBy, Fact.head] at this
  exact hso o (of_decide_eq_true this) rfl

/-- **Effect of an admitted invocation** on a state satisfying the invariant. -/
theorem tr_effect (hS : TS n r c oI oS oD oM gR z σ)
    (hd : oI ≠ oS ∧ oI ≠ oD ∧ oI ≠ oM ∧ oS ≠ oD ∧ oS ≠ oM ∧ oD ≠ oM)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    (o = oS ∧ ∃ q i l, args = aI q i l ∧ w = [] ∧ isN (rows σ.F n) q ∧
      (0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) q (i - 1))) ∧ q ∈ σ.alloc ∧ zf (0, []) ∉ σ.alloc ∧
      σ' = ⟨FpOf (codeIns n c) p (aI q i l) [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ ∧ outs = [[[.id (zf (0, []))]]]) ∨
    (o = oD ∧ ∃ x, args = aD x ∧ w = [] ∧ isN (rows σ.F n) x ∧ [Val.id x] ∉ rows σ.F r ∧
      (∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c) ∧ x ∈ σ.alloc ∧
      σ' = ⟨FpOf (codeDel n r c) p (aD x) [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = oM ∧ ∃ x q i, args = aM x q i ∧ w = [] ∧ isN (rows σ.F n) x ∧ isN (rows σ.F n) q ∧
      [Val.id x] ∉ rows σ.F r ∧ ¬ (q = x ∨ AncR (rows σ.F c) q x) ∧ MvPos (rows σ.F c) x q i ∧
      x ∈ σ.alloc ∧ q ∈ σ.alloc ∧
      σ' = ⟨FpOf (codeMv n r c) p (aM x q i) [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o ≠ oS ∧ o ≠ oD ∧ o ≠ oM ∧ (∀ t, Fact.user n t ∈ σ'.F ↔ Fact.user n t ∈ σ.F) ∧
      (∀ t, Fact.user r t ∈ σ'.F ↔ Fact.user r t ∈ σ.F) ∧
      (∀ t, Fact.user c t ∈ σ'.F ↔ Fact.user c t ∈ σ.F)) := by
  have hK := hS.K
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  by_cases e0 : o = oI
  · subst e0
    exact (init_no_ok hK ((hS.root _).2 rfl) hS.gR h).elim
  by_cases e1 : o = oS
  · subst e1
    obtain ⟨hs, rfl⟩ := shapeW rfl (wellShaped_of_okG hK.opS h)
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hs
    obtain ⟨q, rfl⟩ := trSrtId ha
    obtain ⟨i, rfl⟩ := trSrtInt hb
    obtain ⟨l, rfl⟩ := trSrtStr hc
    have h0 := h
    rw [invC_tr hK (by simp)] at h0
    rw [invoke_core (codeIns n c) p o _ [] zf σ hK.opS] at h0
    obtain ⟨hA, hF, hadm⟩ := core9_ok2 h0
    have hq : q ∈ σ.alloc := by simpa [argIdents, Val.ident?] using hA
    rw [guards_ins p q i l hK] at hF
    by_cases hp : isN (rows σ.F n) q
    · rw [if_neg (not_not_intro hp)] at hF
      by_cases hb : 0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) q (i - 1))
      · rw [zsOf_ins] at hadm
        rw [invoke_ins_ok p q i l zf hK hp hb hq hadm] at h
        injection h with h1 _ h3
        exact Or.inl ⟨rfl, q, i, l, rfl, rfl, hp, hb, hq, ((admissible_iff.1 hadm).2 _ (by simp)).1, h1.symm, h3.symm⟩
      · rw [if_pos hb] at hF; cases hF
    · rw [if_pos hp] at hF; cases hF
  by_cases e2 : o = oD
  · subst e2
    obtain ⟨hs, rfl⟩ := shapeW rfl (wellShaped_of_okG hK.opD h)
    obtain ⟨a, rfl, ha⟩ := trSm1 hs
    obtain ⟨x, rfl⟩ := trSrtId ha
    have h0 := h
    rw [invC_tr hK (by simp)] at h0
    rw [invoke_core (codeDel n r c) p o _ [] zf σ hK.opD] at h0
    obtain ⟨hA, hF, -⟩ := core9_ok2 h0
    have hx : x ∈ σ.alloc := by simpa [argIdents, Val.ident?] using hA
    rw [guards_del p x hK] at hF
    by_cases h1 : isN (rows σ.F n) x
    · rw [if_neg (not_not_intro h1)] at hF
      by_cases h2 : [Val.id x] ∈ rows σ.F r
      · rw [if_pos h2] at hF; cases hF
      · rw [if_neg h2] at hF
        by_cases h3 : ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c
        · rw [invoke_del_ok p x zf hK h1 h2 h3 hx] at h
          injection h with h4 _ h6
          exact Or.inr (Or.inl ⟨rfl, x, rfl, rfl, h1, h2, h3, hx, h4.symm, h6.symm⟩)
        · rw [if_pos h3] at hF; cases hF
    · rw [if_pos h1] at hF; cases hF
  by_cases e3 : o = oM
  · subst e3
    obtain ⟨hs, rfl⟩ := shapeW rfl (wellShaped_of_okG hK.opM h)
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hs
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨q, rfl⟩ := trSrtId hb
    obtain ⟨i, rfl⟩ := trSrtInt hc
    have h0 := h
    rw [invC_tr hK (by simp)] at h0
    rw [invoke_core (codeMv n r c) p o _ [] zf σ hK.opM] at h0
    obtain ⟨hA, hF, -⟩ := core9_ok2 h0
    have hxq : x ∈ σ.alloc ∧ q ∈ σ.alloc := by simpa [argIdents, Val.ident?] using hA
    rw [guards_mv p x q i hK] at hF
    by_cases h1 : isN (rows σ.F n) x ∧ isN (rows σ.F n) q
    · rw [if_neg (not_not_intro h1)] at hF
      by_cases h2 : [Val.id x] ∈ rows σ.F r
      · rw [if_pos h2] at hF; cases hF
      · rw [if_neg h2] at hF
        by_cases h3 : (q = x ∨ AncR (rows σ.F c) q x)
        · rw [if_pos h3] at hF; cases hF
        · rw [if_neg h3] at hF
          by_cases h4 : MvPos (rows σ.F c) x q i
          · rw [invoke_mv_ok p x q i zf hK h1.1 h1.2 h2 h3 h4 hxq.1 hxq.2] at h
            injection h with h5 _ h7
            exact Or.inr (Or.inr (Or.inl ⟨rfl, x, q, i, rfl, rfl, h1.1, h1.2, h2, h3, h4, hxq.1, hxq.2,
              h5.symm, h7.symm⟩))
          · rw [if_pos h4] at hF; cases hF
    · rw [if_pos h1] at hF; cases hF
  refine Or.inr (Or.inr (Or.inr ⟨e1, e2, e3, userU ?_ h, userU ?_ h, userU ?_ h⟩))
  · intro o' ho' he; subst he
    rcases hS.sn _ ho' with h' | h' | h'
    · exact e0 h'
    · exact e1 h'
    · exact e2 h'
  · intro o' ho' he; subst he
    exact e0 (hS.sr _ ho')
  · intro o' ho' he; subst he
    rcases hS.sc _ ho' with h' | h' | h'
    · exact e1 h'
    · exact e2 h'
    · exact e3 h'

end Effect


/-! ## The conditions -/

section Core
variable {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat} (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
  (hr1 : Reachable (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z))
include hg hr1


theorem hd6 : oI ≠ oS ∧ oI ≠ oD ∧ oI ≠ oM ∧ oS ≠ oD ∧ oS ≠ oM ∧ oD ≠ oM := by
  obtain ⟨_, _, _, h⟩ := gd_ne hg; exact h

/-- `Node` rows after an admitted invocation: old rows, or the newly minted node. -/
theorem rowsN_step {σ σ' : St} (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs}
    (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    ∀ t ∈ rows σ'.F n, t ∈ rows σ.F n ∨ ∃ l, t = [.id (zf (0, [])), .str l] ∧ zf (0, []) ∉ σ.alloc := by
  have hS := trinv hg hr1 hs
  have hK := hS.K
  intro t ht
  rcases tr_effect hS (hd6 hg hr1) h with ⟨_, q, i, l, _, _, _, _, _, hz, rfl, _⟩ |
    ⟨_, x, _, _, hx, hxR, _, _, rfl, _⟩ | ⟨_, x, q, i, _, _, hx, _, hxR, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, hn, _, _⟩
  · rcases (rows_ins_n p q i l zf hK).1 ht with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨l, h1, hz⟩
  · obtain ⟨p0, i0, hp⟩ := parOf_exists hK.T hx hxR
    exact Or.inl ((rows_del_n p x zf hK hp).1 ht).1
  · obtain ⟨p0, i0, hp⟩ := parOf_exists hK.T hx hxR
    exact Or.inl ((rows_mv_o p x q i zf hK hp hK.nc).1 ht)
  · exact Or.inl (mem_rows.2 ((hn t).1 (mem_rows.1 ht)))

/-- No node Ident is ever a registered head (A1(iv)). -/
theorem nnorel (hz : z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc) {σ : St} (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) :
    ∀ x l, [Val.id x, l] ∈ rows σ.F n → ∀ r' q m s, Fact.rel r' q m s ∈ σ.F → r' ≠ x := by
  obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
  induction hs with
  | refl =>
    intro x l hx r' q m s hr
    have hx' : x = z := by
      rw [mem_rows] at hx
      simp [σ1tr, FKtr, hnr] at hx
      exact hx.1
    subst hx'
    have : r' = n ∨ r' = r ∨ r' = c := by
      simp [σ1tr, FKtr] at hr
      rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    intro he; subst he
    apply hz
    show _ ∈ genesisIds ++ [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]
    rcases this with h | h | h <;> rw [h] <;> simp
  | @tail σ1 σ2 hs1 st ih =>
    have hS := trinv hg hr1 hs1
    intro x l hx r' q m s hr
    cases st with
    | inv p o args w zf Z outs h =>
      have hr1' : Fact.rel r' q m s ∈ σ1.F := (inv_meta.2.2 _ _ _ _ _ _ _ _ _ h _ rfl).1 hr
      rcases rowsN_step hg hr1 hs1 h _ hx with h1 | ⟨l', h1, hz'⟩
      · exact ih x l h1 r' q m s hr1'
      · simp only [List.cons.injEq, Val.id.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        intro hrx; subst hrx
        exact hz' ((inv_meta.1 _ hS.R).1 _ _ _ _ hr1').2
    | mc p ops M h =>
      have hx1 : [Val.id x, l] ∈ rows σ1.F n := mem_rows.2 ((meta_rows h n _).1 (mem_rows.1 hx))
      rcases rel_new_meta h hr with hr1' | hM
      · exact ih x l hx1 r' q m s hr1'
      · intro hrx; subst hrx
        have hxa := inv_id hS.R r' (live_of_row' (mem_rows.1 hx1) (by simp))
        exact (inv_fresh_meta h r' hM).2 hxa

theorem sigma_alpha {σ : St} (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) : STR.Sigma (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) :=
  sigma_iff.2 ⟨fun k h0 h1 h2 => alphaO σ h0 h1 h2, (trinv hg hr1 hs).K.T⟩

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = none → SEq (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ)) ∧
    (∀ o arg, KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, STR.ops o (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) arg (.ok s' ret) ∧ SEq s' (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') ∧
        (KTR.IsTau (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) κ o arg → OutEq ((KTR.decO o).runO outs) ret)) ∧
    (∀ o arg, KTR.IsTau (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) κ o arg → KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  have hS := trinv hg hr1 hs
  have hK := hS.K
  obtain ⟨hnr, hnc, hrc, d1, d2, d3, d4, d5, d6⟩ := gd_ne hg
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    refine ⟨fun _ => alpha_seq (rows_setEq (meta_rows h n)) (rows_setEq (meta_rows h r))
      (rows_setEq (meta_rows h c)), fun o arg h => (by rw [rz_mc] at h; cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    have htau : ∀ o' arg, KTR.IsTau (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (.inv p o args w) o' arg → KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ (.inv p o args w) = some (o', arg) := by
      rintro o' arg ⟨p', w', he⟩
      simp only [Commit.inv.injEq] at he
      obtain ⟨_, ho, ha, _⟩ := he
      subst ha
      rw [rz_inv]
      cases o'
      · have ho' : o = oS := ho; rw [ho', if_pos rfl]
      · have ho' : o = oD := ho; rw [ho', if_neg (Ne.symm d4), if_pos rfl]
      · have ho' : o = oM := ho; rw [ho', if_neg (Ne.symm d5), if_neg (Ne.symm d6), if_pos rfl]
    refine ⟨?_, ?_, htau⟩
    · intro hrz
      rcases tr_effect hS ⟨d1, d2, d3, d4, d5, d6⟩ h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨n1, n2, n3, hn, hr, hc⟩
      · rw [rz_inv] at hrz; simp at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d4] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d5, Ne.symm d6] at hrz
      · exact alpha_seq (rows_setEq hn) (rows_setEq hr) (rows_setEq hc)
    · intro o' arg hrz
      rcases tr_effect hS ⟨d1, d2, d3, d4, d5, d6⟩ h with
        ⟨ho, q, i, l, rfl, rfl, hp, hb, hq, hz, rfl, rfl⟩ |
        ⟨ho, x, rfl, rfl, hx, hxR, hleaf, hxa, rfl, rfl⟩ |
        ⟨ho, x, q, i, rfl, rfl, hx, hq, hxR, hcyc, hb, hxa, hqa, rfl, rfl⟩ | ⟨n1, n2, n3, _, _, _⟩
      · subst o; rw [rz_inv] at hrz; simp at hrz; obtain ⟨rfl, rfl⟩ := hrz
        have hzn : zf (0, []) ∉ entsTR (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) := by
          rw [ents_alpha hK.T.tyN]
          rintro ⟨l', hl'⟩
          exact hz (inv_id hS.R _ (live_of_row' (mem_rows.1 hl') (by simp)))
        refine ⟨by simp [argIds, Val.ident?, hq], _, .val (.id (zf (0, []))),
          ⟨q, i, l, rfl, Or.inr (Or.inr ⟨(ents_alpha hK.T.tyN).2 hp, (ins_iff hK.T.ci).2 hb, _, _, hzn, rfl,
            ?_⟩)⟩, SEq.refl _, fun _ => rfl⟩
        refine seq_upd2 (fun t => ?_) (fun t => ?_) (fun t => ?_) (alphaO_seq)
        · rw [alphaN, alphaN, rows_ins_n p q i l zf hK, List.mem_append, List.mem_singleton]
        · rw [alphaR, alphaR]; exact rows_ins_o p q i l zf hK (Ne.symm hnr) hrc
        · rw [alphaC, alphaC]; exact rows_ins_c p q i l zf hK
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d4] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T hx hxR
        refine ⟨by simpa [argIds, Val.ident?] using hxa, _, .unit,
          ⟨x, rfl, Or.inr (Or.inr (Or.inr ⟨(ents_alpha hK.T.tyN).2 hx, hxR, (leaf_iff hK.T.ci.ty).2 hleaf, _, rfl,
            ?_⟩))⟩, SEq.refl _, fun _ => rfl⟩
        refine seq_upd2 (fun t => ?_) (fun t => ?_) (fun t => ?_) (alphaO_seq)
        · rw [alphaN, alphaN, rows_del_n p x zf hK hpo, List.mem_filter]
          simp
        · rw [alphaR, alphaR]; exact rows_del_o p x zf hK hpo (Ne.symm hnr) hrc
        · rw [alphaC, alphaC]; exact rows_del_c p x zf hK hpo
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d5, Ne.symm d6] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T hx hxR
        refine ⟨by simp [argIds, Val.ident?, hxa, hqa], _, .unit,
          ⟨x, q, i, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨(ents_alpha hK.T.tyN).2 hx, (ents_alpha hK.T.tyN).2 hq,
            hxR, hcyc, (mv_iff hK.T.ci hpo).2 hb, _, rfl, ?_⟩)))⟩, SEq.refl _, fun _ => rfl⟩
        refine seq_upd1 (fun t => ?_) (fun t => ?_) (fun t => ?_) (alphaO_seq)
        · rw [alphaN, alphaN]; exact rows_mv_o p x q i zf hK hpo hnc
        · rw [alphaR, alphaR]; exact rows_mv_o p x q i zf hK hpo hrc
        · rw [alphaC, alphaC]; exact rows_mv_c p x q i zf hK hpo
      · rw [rz_inv] at hrz; simp [n1, n2, n3] at hrz

/-- **A5** (new entities only by `insertChild`), from A2. -/
theorem a5_core : ∀ σ, Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    ∀ x ∈ STR.ents (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ'), x ∉ STR.ents (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) →
      ∃ o arg s' ret, KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = some (o, arg) ∧ STR.ops o (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) arg (.ok s' ret) ∧
        SEq s' (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') ∧ x ∈ STR.ents s' := by
  intro σ hs κ σ' outs hκ x hx hn
  obtain ⟨h1, h2, _⟩ := a2_core hg hr1 σ hs κ σ' outs hκ
  cases hrz : KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ with
  | none => exact absurd ((ents_seqT (h1 hrz)).1 hx) hn
  | some oa =>
    obtain ⟨o, arg⟩ := oa
    obtain ⟨_, s', ret, hop, hseq, _⟩ := h2 o arg hrz
    exact ⟨o, arg, s', ret, rfl, hop, hseq, (ents_seqT hseq).2 hx⟩

variable {reach : St → Prop} (hR : ∀ σ, reach σ → Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3L KTR L0E (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) .strict reach := by
  intro σ hs o arg hsort hids
  have hS := trinv hg hr1 (hR σ hs)
  have hK := hS.K
  rw [show KTR.WK (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ o arg = [] from rfl, show KTR.inp o arg = arg from rfl]
  have hmal : ∀ {code : Code Formula Query} {o' : Nat}, findOp σ.F o' = some code → code.Wsig = [] →
      ∀ p x w zf, invoke L0E σ p o' arg (x :: w) zf = .malformed :=
    fun hop hW p x w zf => invoke_eq_malformed hop (ws_falseT hW)
  -- the failure half, from a fixed failing result on `w = []`
  have hfail : ∀ {code : Code Formula Query} {o' : Nat} {lbl : Str} (ℓ : Nat), findOp σ.F o' = some code →
      code.Wsig = [] → KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o) = o' → KTR.lam o ℓ (.fail lbl) →
      (∀ p zf, invoke L0E σ p o' arg [] zf = .fail lbl) →
      (∀ p w zf, invoke L0E σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg w zf = .inadmissible ∨
        KTR.lam o ℓ (invoke L0E σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg w zf) ∨
        KTR.LamW (invoke L0E σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg w zf)) ∧
      (∀ p zf, invoke L0E σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg [] zf = .inadmissible ∨
        KTR.lam o ℓ (invoke L0E σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg [] zf)) := by
    intro code o' lbl ℓ hop hW he hl hf'
    rw [he]
    refine ⟨fun p w zf => ?_, fun p zf => Or.inr (by rw [hf' p zf]; exact hl)⟩
    cases w with
    | nil => exact Or.inr (Or.inl (by rw [hf' p zf]; exact hl))
    | cons y w => exact Or.inr (Or.inr (by rw [hmal hop hW p y w zf]; rfl))
  cases o with
  | insertChild =>
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hsort
    obtain ⟨q, rfl⟩ := trSrtId ha
    obtain ⟨i, rfl⟩ := trSrtInt hb
    obtain ⟨l, rfl⟩ := trSrtStr hc
    have hq : q ∈ σ.alloc := hids q (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨q', i', l', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hp, hb, _⟩
      · cases h
      · cases h
      · have hp' := (ents_alpha hK.T.tyN).1 hp
        have hb' := (ins_iff hK.T.ci).1 hb
        cases hadm : admissible L0 σ (litsI oS (aI q i l) []) [zf (0, [])]
        · exact Or.inr (Or.inl (invoke_ins_inadm p q i l zf hK hp' hb' hq hadm))
        · exact Or.inl ⟨_, _, _, invoke_ins_ok p q i l zf hK hp' hb' hq hadm⟩
    · obtain ⟨q', i', l', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨hp, hl⟩ | ⟨hp, hb, hl⟩ | ⟨_, _, _, _, _, h, _⟩
      · cases hl
        have hp' : ¬ isN (rows σ.F n) q := fun h => hp ((ents_alpha hK.T.tyN).2 h)
        exact hfail absentF hK.opS rfl rfl rfl fun p zf => invoke_ins_fail p q i l zf hK hq
          (by rw [guards_ins p q i l hK, if_pos hp'])
      · cases hl
        have hp' := (ents_alpha hK.T.tyN).1 hp
        have hb' : ¬ (0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) q (i - 1))) := fun h => (ins_iff hK.T.ci).2 h hb
        exact hfail badPosF hK.opS rfl rfl rfl fun p zf => invoke_ins_fail p q i l zf hK hq
          (by rw [guards_ins p q i l hK, if_neg (not_not_intro hp'), if_pos hb'])
      · cases h
  | deleteLeaf =>
    obtain ⟨a, rfl, ha⟩ := trSm1 hsort
    obtain ⟨x, rfl⟩ := trSrtId ha
    have hx : x ∈ σ.alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h1, h2, h3, _⟩
      · cases h
      · cases h
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_del_ok p x zf hK ((ents_alpha hK.T.tyN).1 h1) h2
          ((leaf_iff hK.T.ci.ty).1 h3) hx⟩
    · obtain ⟨x', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨h1, hl⟩ | ⟨h1, h2, hl⟩ | ⟨h1, h2, h3, hl⟩ | ⟨_, _, _, _, h, _⟩
      · cases hl
        have h1' : ¬ isN (rows σ.F n) x := fun h => h1 ((ents_alpha hK.T.tyN).2 h)
        exact hfail absentF hK.opD rfl rfl rfl fun p zf => invoke_del_fail p x zf hK hx
          (by rw [guards_del p x hK, if_pos h1'])
      · cases hl
        have h1' := (ents_alpha hK.T.tyN).1 h1
        exact hfail isRootF hK.opD rfl rfl rfl fun p zf => invoke_del_fail p x zf hK hx
          (by rw [guards_del p x hK, if_neg (not_not_intro h1'), if_pos (show [Val.id x] ∈ rows σ.F r from h2)])
      · cases hl
        have h1' := (ents_alpha hK.T.tyN).1 h1
        have h3' : ¬ ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c := fun h =>
          (Nat.pos_iff_ne_zero.1 h3) ((leaf_iff hK.T.ci.ty).2 h)
        exact hfail notLeafF hK.opD rfl rfl rfl fun p zf => invoke_del_fail p x zf hK hx
          (by rw [guards_del p x hK, if_neg (not_not_intro h1'), if_neg (show [Val.id x] ∉ rows σ.F r from h2), if_pos h3'])
      · cases h
  | move =>
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hsort
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨q, rfl⟩ := trSrtId hb
    obtain ⟨i, rfl⟩ := trSrtInt hc
    have hx : x ∈ σ.alloc := hids x (by simp [argIds, Val.ident?])
    have hq : q ∈ σ.alloc := hids q (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', q', i', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨h1, h2, h3, h4, h5, _⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · have h1' := (ents_alpha hK.T.tyN).1 h1
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T h1' h3
        exact Or.inl ⟨_, _, _, invoke_mv_ok p x q i zf hK h1' ((ents_alpha hK.T.tyN).1 h2) h3 h4
          ((mv_iff hK.T.ci hpo).1 h5) hx hq⟩
    · obtain ⟨x', q', i', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨h1, hl⟩ | ⟨h1, h2, h3, hl⟩ | ⟨h1, h2, h3, h4, hl⟩ | ⟨h1, h2, h3, h4, h5, hl⟩ |
        ⟨_, _, _, _, _, _, h, _⟩
      · cases hl
        have h1' : ¬ (isN (rows σ.F n) x ∧ isN (rows σ.F n) q) := fun h =>
          h1 ⟨(ents_alpha hK.T.tyN).2 h.1, (ents_alpha hK.T.tyN).2 h.2⟩
        exact hfail absentF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_pos h1'])
      · cases hl
        have h1' : isN (rows σ.F n) x ∧ isN (rows σ.F n) q :=
          ⟨(ents_alpha hK.T.tyN).1 h1, (ents_alpha hK.T.tyN).1 h2⟩
        exact hfail isRootF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_neg (not_not_intro h1'), if_pos (show [Val.id x] ∈ rows σ.F r from h3)])
      · cases hl
        have h1' : isN (rows σ.F n) x ∧ isN (rows σ.F n) q :=
          ⟨(ents_alpha hK.T.tyN).1 h1, (ents_alpha hK.T.tyN).1 h2⟩
        exact hfail cycleF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_neg (not_not_intro h1'), if_neg (show [Val.id x] ∉ rows σ.F r from h3), if_pos (show (q = x ∨ AncR (rows σ.F c) q x) from h4)])
      · cases hl
        have h1' : isN (rows σ.F n) x ∧ isN (rows σ.F n) q :=
          ⟨(ents_alpha hK.T.tyN).1 h1, (ents_alpha hK.T.tyN).1 h2⟩
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T h1'.1 h3
        have h5' : ¬ MvPos (rows σ.F c) x q i := fun h => (mv_iff hK.T.ci hpo).2 h h5
        exact hfail badPosF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_neg (not_not_intro h1'), if_neg (show [Val.id x] ∉ rows σ.F r from h3), if_neg (show ¬ (q = x ∨ AncR (rows σ.F c) q x) from h4), if_pos h5'])
      · cases h

/-- **A4** (`children`, `label`, `parent`). -/
theorem a4_core : A4 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) reach := by
  intro σ hs q arg hsort hids
  have hK := (trinv hg hr1 (hR σ hs)).K
  obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
  rw [VK_eq, show KTR.inpQ q arg = arg from rfl]
  obtain ⟨a, rfl, ha⟩ := trSm1 hsort
  obtain ⟨x, rfl⟩ := trSrtId ha
  have pc : progS σ.F [n, r, c] (.pre c) = rows σ.F c := by simp [progS]
  have pn : progS σ.F [n, r, c] (.pre n) = rows σ.F n := by simp [progS]
  cases q with
  | children =>
    rw [show Query.ren (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (KTR.Q .children) = qCh c from rfl]
    have hTy : TyC (progS σ.F [n, r, c] (.pre c)) := by rw [pc]; exact hK.T.ci.ty
    have hmem := fun t => mem_qCh (P := obsParams [.id x]) rfl hTy (t := t)
    rw [pc] at hmem
    show OutEq ((Dec.seq 0).runQ _) _
    rw [obs_children hK.T.ci.ty hK.T.ci hmem]
    rfl
  | label =>
    rw [show Query.ren (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (KTR.Q .label) = AccGR.qLabel n from rfl,
      show ∀ R, (KTR.decQ .label).runQ R = .set (dedup R) from fun _ => rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, AccGR.mem_qLabel, pn]
    show _ ↔ t ∈ dedup ((KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ NODE).filterMap _)
    rw [mem_dedup, alphaN, List.mem_filterMap]
    simp only [obsParams, List.getD_cons_zero]
    constructor
    · rintro ⟨l, _, hm, rfl, _⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨rw, hrw, he⟩
      obtain ⟨i, l, rfl⟩ := hK.T.tyN rw hrw
      simp only at he
      split at he
      · rename_i hix
        cases he
        refine ⟨.str l, rfl, by rw [← hix]; exact hrw, rfl, rfl⟩
      · cases he
  | parent =>
    rw [show Query.ren (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (KTR.Q .parent) = qPar c from rfl,
      show ∀ R, (KTR.decQ .parent).runQ R = .set (dedup R) from fun _ => rfl]
    show SetEq _ _
    intro t
    have hTy : TyC (progS σ.F [n, r, c] (.pre c)) := by rw [pc]; exact hK.T.ci.ty
    rw [mem_dedup, mem_qPar (P := obsParams [.id x]) rfl hTy, pc]
    show _ ↔ t ∈ dedup ((KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ CHILD).filterMap _)
    rw [mem_dedup, alphaC, List.mem_filterMap]
    simp only [List.getD_cons_zero]
    constructor
    · rintro ⟨p, j, hm, rfl⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨rw, hrw, he⟩
      obtain ⟨p, j, y, rfl⟩ := hK.T.ci.ty rw hrw
      simp only at he
      split at he
      · rename_i hix
        cases he
        simp only [Val.id.injEq] at hix
        subst hix
        exact ⟨p, j, hrw, rfl⟩
      · cases he

/-- **A1** (i)–(iv). -/
theorem a1_core (hz : z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc) : A1 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) genesis reach where
  local_ := by
    intro σ σ' h
    exact (alpha_seq (fun t => (h n (by simp [VK_eq]) t).symm) (fun t => (h r (by simp [VK_eq]) t).symm)
      (fun t => (h c (by simp [VK_eq]) t).symm)).symm
  defined := fun σ hs => sigma_alpha hg hr1 (hR σ hs)
  equiv := by
    intro π hP hfix σ k
    show SetEq (if k = NODE then rows (σ.F.map (Fact.ren π)) (π n)
        else if k = ROOT then rows (σ.F.map (Fact.ren π)) (π r)
        else if k = CHILD then rows (σ.F.map (Fact.ren π)) (π c) else [])
      (renLL π (if k = NODE then rows σ.F n else if k = ROOT then rows σ.F r
        else if k = CHILD then rows σ.F c else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · split
      · rw [rows_ren hP.1]; exact SetEq.refl _
      · split
        · rw [rows_ren hP.1]; exact SetEq.refl _
        · exact SetEq.refl _
  ents := by
    intro σ hs x hx
    have hs' := hR σ hs
    have hS := trinv hg hr1 hs'
    obtain ⟨l, hl⟩ := mem_entsTR.1 hx
    refine ⟨⟨n, by simp [VK_eq], _, hl, by simp⟩, ?_⟩
    cases hrel : relOf σ.F x with
    | none => rfl
    | some qms =>
      obtain ⟨q, m, s⟩ := qms
      exact absurd rfl (nnorel hg hr1 hz hs' x l hl x q m s ((relOf_iff (inv_uniq hS.R)).1 hrel))

/-- **T1** (`η = id` on `τ_TR`, entity column `(Node, 0)`). -/
theorem t1_core : T1 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) reach where
  inj := by
    rw [VS_eq]; obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
    simp [hnr, hnc, hrc]
  sub := by rw [VS_eq, VK_eq]; intro h hh; exact hh
  rel := by
    intro σ _ k hk
    simp only [STR, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact SetEq.refl _
  ent := by
    intro E j h
    simp only [KTR, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [STR], fun σ hs x => ?_⟩
    have hK := (trinv hg hr1 (hR σ hs)).K
    show x ∈ entsTR _ ↔ _
    rw [mem_entsTR, alphaN]
    constructor
    · rintro ⟨l, hl⟩; exact ⟨_, hl, rfl⟩
    · rintro ⟨vs, hv, he⟩
      obtain ⟨a, l, rfl⟩ := hK.T.tyN vs hv
      simp at he; subst he
      exact ⟨_, hv⟩
  entNeeded := fun _ => rfl

end Core


/-! ## The script on the corrected machine, and MC-T24 -/

theorem hT0 {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat} :
    ∀ c' q g κ, Fact.guard c' q g κ ∈ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F →
      (∃ x ∈ scope L0 κ, x ∈ (codeInit n r).W) → AgreeF0 κ := by
  intro c' q g κ hm _
  simp only [σ0tr, FKtr, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Fact.guard.injEq] at hm
  rcases hm with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ |
    ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> exact agreeF0_of_safe rfl

/-- Every guard of σ₀ is `self` (the template's own eight). -/
theorem hS0 {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat} :
    ∀ c' q g κ, Fact.guard c' q g κ ∈ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F →
      (∃ x ∈ scope L0 κ, x ∈ (codeInit n r).W) → g = SELF := by
  intro c' q g κ hm _
  simp only [σ0tr, FKtr, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Fact.guard.injEq] at hm
  rcases hm with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ |
    ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> rfl

theorem instantiateC_KTR {A : Allocator} (hA : AdmAlloc A) :
    ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
      GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc ∧
      metaCommitRL L0E genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      invoke L0E (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) =
        .ok (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) [(0, [], z)] [] ∧
      instantiateL L0E (metaCommitRL L0E) genesis KTR A =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) := by
  have hadm := hA.1 genesis pK batchTR
  obtain ⟨hnd, h7, hl⟩ := adm_genesis hadm
  rw [nMints_batch] at hl
  match hM : A.mc genesis pK batchTR, hl, hnd, h7, hadm with
  | [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8], _, hnd, h7, hadm =>
    have hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := ⟨hnd, h7, rfl⟩
    have hrun := tr_installR hadm
    have hrunC : metaCommitRL L0E genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := by
      rw [metaCommitRL_congr (resolve_batchTR n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)
          (ktr_tcAgree n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).1,
        Quintessence.C49.metaCommitRL_L0, Quintessence.C45.metaCommitR5_eq, hrun]
      simp only [Quintessence.C45.liftIdxR, resolve_batchTR, Quintessence.C45.liftIdx]
    have hne := hA.2 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
    have hinv := tr_init_all hg hne
    have hcong : ∀ zf, invoke L0E (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf =
        invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf :=
      fun zf => invoke_congr_ok (findOp_init hg) rfl hT0 hS0
    refine ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, _, hg, init_fresh hg hne, hrunC,
      by rw [hcong]; exact hinv, ?_⟩
    unfold instantiateL
    simp only [KTR, runScriptL, slots_ok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren1]
    rw [hM, hrunC]
    simp only [runScriptL]
    rw [show slotsOK trSlots ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some])
        (SCommit.idents (.inv pK SINIT [] [])) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    show (match invoke L0E (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) with
      | .ok σ' Z _ => runScriptL L0E (metaCommitRL L0E) A trSlots σ'
          ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some] ++
            [clauseIds Z (((findOp (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F oI).map
              (fun (c : Code Formula Query) => c.N.length)).getD 0)]) []
      | _ => none) = _
    rw [hcong, hinv, findOp_init hg]
    rfl

/-- **MC-T24 on the corrected machine** (`AccRE`): `S_TR` is accommodated by `K_tr`, frozen,
strictly transparent, strict, Γ = σ_g, every admissible allocator. -/
theorem acc_trRE : AccRE .frozen .strict .strict genesis STR := by
  refine ⟨KTR, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ := instantiateC_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KTR.pK
      (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
      (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ →
      Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ := fun σ h => steps_of_kreach h
  refine ⟨thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
    hI, a0_tr hg hz, a1_core hg hr1 hsub hz, ?_, a3_core hg hr1 hsub,
    a4L_of_a4 ((ktr_tcAgree n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).2.1 _) (a4_core hg hr1 hsub), ?_,
    fun _ => ⟨t1_core hg hr1 hsub, t2_tr⟩, fun _ => by rw [vs_KTR]; exact SetEq.refl _, lam_KTR⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.AccTR
