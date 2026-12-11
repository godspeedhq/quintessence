import Quintessence.C412.AccEMach
import Quintessence.C44.Accommodation2.GRHist
import Quintessence.C45.Acc.Port

/-!
# M10-1 transfer: S_GR on the corrected-cost machine `L0E` (C-4.10's L0E′)

Status: **Machine-checked.** Mechanical port of `C410/GR.lean` with `L0E` for `L0E` (C412/AccEMach.lean's
machine lemmas). The template invocations equal `invoke L0` because the template's guards are
`self` (no cost-dependent budget veto) and TC-agreeing. The original module doc follows.


# C-4.10 transfer: `S_GR` / `K_gr` on the corrected machine (`AccRE`, F-023)

Status: **Machine-checked.**

* `invC_gr`: on every state satisfying `GF` (C44's state invariant), an invocation of one of
  `K_gr`'s four operations has the same result under `L0E` as under `L0` (`invoke_congr`: the
  codes are TC-free/safe, and the only guards over `V`, `E` are `K_gr`'s own `C1`, `C2`, TC-free).
  The C44 invocation lemmas are restated for `invoke L0E` from it.
* `inv_stateC` / `inv_state_holds` (restricted Inv-STATE on the corrected machine): every installed
  **TC-free** state constraint holds (under `eval`) on every `L0E`-reachable state. C44's
  `inv_stateG` is stated for `L0` only; `ginv` needs it for `C1`, `C2` (both TC-free).
* `ginv`, `gr_effect`, `rowsV_step`, `vnorel`, `a2_core` … `t1_core`: C44's proofs re-run over
  the corrected machine's `Steps` (every commit by any principal, including foreign guard
  installations whose TC verdict differs).
* **`acc_grRE : AccRE .frozen .strict .strict genesis SGR`** — MC-T20 on the corrected machine.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412.E.AccGR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 (StepsG MetaInv_reachableG)
open Quintessence.C44.Acc (pK srt_str rows_setEq)
open Quintessence.C44.Acc2 hiding a1_core a2_core a3_core a4_core a5_core absentL alpha_seq alphaO domS_id
  ents_alpha ents_seq evalQ_qNew gd_ne qNew qOutZ R0 rz_inv rz_mc script_ren sigma_fn sigma_of slots_ok t1_core
  user_unchanged VK_eq VS_eq ws_false
open Quintessence.C44.AccGR
open Quintessence.C48
open Quintessence.C412 (L0E L0E_eval)
open Quintessence.C412.WC (L0E_qsound live_L0E scope_L0E applyOps_L0E metaCommit_L0E metaCommitRL_L0E)
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)

/-! ## Corrected-machine versions of the C44 meta-commit lemmas used by `K_gr` -/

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
  rw [applyOps_L0E] at hws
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
    ops' (fun _ h => h) ⟨σ.F, σ.alloc, [], []⟩ 0 ws (fun r q m s h => Or.inl h) hws r q m s hr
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

/-- The parts of MC-T1(a) used here, on the corrected machine. -/
theorem inv_meta :
    (∀ σ : St, Reachable σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧ True) ∧ True ∧
    (∀ (σ σ' : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L0E σ p o args w zf = .ok σ' Z outs → ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) :=
  ⟨fun _ h => ⟨(MetaInv_reachableG (reach_reachG h)).1, trivial⟩, trivial,
   fun _ _ _ _ _ _ _ _ _ h g hg => invoke_nonuser h hg⟩

/-- **Inv-STATE for TC-free constraints on the corrected machine.** Every installed state
constraint `κ` with `tcFree κ` holds (under `eval`, equivalently `evalC`) on the identity
transition with its installer as principal, on every `L0E`-reachable state. -/
theorem inv_stateC {σ : St} (hr : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true → tcFree κ = true →
      eval κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', StepsG L0E genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      κ.stateC = true → tcFree κ = true → eval κ (idS σ'.F) (metaParams q) = true from this σ (reach_reachG hr)
  intro σ' hs
  induction hs with
  | refl => intro c q g κ hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g κ hm hst htc
    have hst' := hst
    simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at hst'
    obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := hst'
    cases st with
    | mc p ops M h =>
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst htc]
        refine (eval_congr (post_seteq hpost fun x => ?_) (PRel.refl _) 64).1
        exact rows_seteq fun vs => ((meta_user h _ rfl).symm)
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        rw [L0E_eval, evalC_eq_of_tcFree htc] at hev
        exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L0 κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev := (fuel_respected h hold (by rw [scope_L0E]; exact ht)).2
        rw [L0E_eval, evalC_eq_of_tcFree htc] at hev
        have e1 : eval κ (idS σ2.F) (metaParams q) =
            eval κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
          (eval_congr (S := conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (S' := idS σ2.F)
            (post_seteq hpost fun x => SetEq.refl (rows σ2.F x)) (PRel.refl _) 64).1
        rw [e1, ← eval_params hprin hinvk _ (P := metaParams q) (P' := conParams p o) rfl rfl rfl]
        exact hev
      · rw [← ih c q g κ hold hst htc]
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
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true) (htc : tcFree κ = true) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  inv_stateC hr c q g κ hm hst htc

/-! ## `invoke L0E = invoke L0` on `GF` states -/

section Cong
variable {v e aV rV aE rE : Nat} {σ : St}

theorem gr_hT (hK : GF v e aV rV aE rE σ.F) {W : List Nat} (hW : ∀ x ∈ W, x = v ∨ x = e) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ W) → AgreeF0 κ := by
  intro c q g κ hm ⟨x, hx, hxW⟩
  have hsc : v ∈ scope L0 κ ∨ e ∈ scope L0 κ := by
    rcases hW x hxW with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  rcases (hK.guards c q g κ hm hsc).2 with rfl | rfl <;> exact agreeF0_of_safe rfl

/-- Every guard over `V`, `E` is `self` (no cost-dependent budget). -/
theorem gr_hS (hK : GF v e aV rV aE rE σ.F) {W : List Nat} (hW : ∀ x ∈ W, x = v ∨ x = e) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ W) → g = SELF := by
  intro c q g κ hm ⟨x, hx, hxW⟩
  have hsc : v ∈ scope L0 κ ∨ e ∈ scope L0 κ := by
    rcases hW x hxW with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  exact (hK.guards c q g κ hm hsc).1

theorem invC_gr (hK : GF v e aV rV aE rE σ.F) {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} (ho : o = aV ∨ o = rV ∨ o = aE ∨ o = rE) :
    invoke L0E σ p o args w zf = invoke L0 σ p o args w zf := by
  rcases ho with rfl | rfl | rfl | rfl
  · exact invoke_congr_ok hK.opAV rfl (gr_hT hK (by intro x hx; simp [codeAddV] at hx; exact Or.inl hx)) (gr_hS hK (by intro x hx; simp [codeAddV] at hx; exact Or.inl hx))
  · exact invoke_congr_ok hK.opRV rfl (gr_hT hK (by intro x hx; simp [codeRemV] at hx; exact hx)) (gr_hS hK (by intro x hx; simp [codeRemV] at hx; exact hx))
  · exact invoke_congr_ok hK.opAE rfl (gr_hT hK (by intro x hx; simp [codeAddE] at hx; exact Or.inr hx)) (gr_hS hK (by intro x hx; simp [codeAddE] at hx; exact Or.inr hx))
  · exact invoke_congr_ok hK.opRE rfl (gr_hT hK (by intro x hx; simp [codeRemE] at hx; exact Or.inr hx)) (gr_hS hK (by intro x hx; simp [codeRemE] at hx; exact Or.inr hx))

variable (p : Nat)

theorem invoke_addV (l : Str) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hadm : admissible L0 σ (litsI aV [.str l] []) [zf (0, [])] = true) :
    invoke L0E σ p aV [.str l] [] zf =
      .ok ⟨FpOf (codeAddV v) p [.str l] [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ [(0, [], zf (0, []))]
        [[[.id (zf (0, []))]]] := by
  rw [invC_gr hK (Or.inl rfl)]; exact C44.AccGR.invoke_addV p l zf hK hadm

theorem invoke_addV_inadm (l : Str) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hadm : admissible L0 σ (litsI aV [.str l] []) [zf (0, [])] = false) :
    invoke L0E σ p aV [.str l] [] zf = .inadmissible := by
  rw [invC_gr hK (Or.inl rfl)]; exact C44.AccGR.invoke_addV_inadm p l zf hK hadm

theorem invoke_remV_present (x : Nat) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hp : ∃ l, [Val.id x, l] ∈ rows σ.F v) (hx : x ∈ σ.alloc) :
    invoke L0E σ p rV [.id x] [] zf =
      .ok ⟨FpOf (codeRemV v e) p [.id x] [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  rw [invC_gr hK (Or.inr (Or.inl rfl))]; exact C44.AccGR.invoke_remV_present p x zf hK hp hx

theorem invoke_remV_absent (x : Nat) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hp : ¬ ∃ l, [Val.id x, l] ∈ rows σ.F v) (hx : x ∈ σ.alloc) :
    invoke L0E σ p rV [.id x] [] zf = .fail absentL := by
  rw [invC_gr hK (Or.inr (Or.inl rfl))]; exact C44.AccGR.invoke_remV_absent p x zf hK hp hx

theorem invoke_addE_ok (a b : Nat) (l : Str) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hp : (∃ l, [Val.id a, l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b, l] ∈ rows σ.F v))
    (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0E σ p aE [.id a, .str l, .id b] [] zf =
      .ok ⟨FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  rw [invC_gr hK (Or.inr (Or.inr (Or.inl rfl)))]; exact C44.AccGR.invoke_addE_ok p a b l zf hK hp ha hb

theorem invoke_addE_absent (a b : Nat) (l : Str) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hp : ¬ ((∃ l, [Val.id a, l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b, l] ∈ rows σ.F v)))
    (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0E σ p aE [.id a, .str l, .id b] [] zf = .fail absentL := by
  rw [invC_gr hK (Or.inr (Or.inr (Or.inl rfl)))]; exact C44.AccGR.invoke_addE_absent p a b l zf hK hp ha hb

theorem invoke_remE_present (a b : Nat) (l : Str) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hp : [Val.id a, .str l, .id b] ∈ rows σ.F e) (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0E σ p rE [.id a, .str l, .id b] [] zf =
      .ok ⟨FpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  rw [invC_gr hK (Or.inr (Or.inr (Or.inr rfl)))]; exact C44.AccGR.invoke_remE_present p a b l zf hK hp ha hb

theorem invoke_remE_absent (a b : Nat) (l : Str) (zf : Nat × List Val → Nat) (hK : GF v e aV rV aE rE σ.F)
    (hp : [Val.id a, .str l, .id b] ∉ rows σ.F e) (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0E σ p rE [.id a, .str l, .id b] [] zf = .fail absentL := by
  rw [invC_gr hK (Or.inr (Or.inr (Or.inr rfl)))]; exact C44.AccGR.invoke_remE_absent p a b l zf hK hp ha hb

end Cong

theorem invoke_eq_malformed {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : wellShaped code args w = false) :
    invoke L0E σ p o args w zf = .malformed := by
  unfold invoke; rw [hop]; simp only [h, Bool.not_false, ↓reduceIte]

/-- Admitted invocations carry only allocated Idents (any logic). -/
theorem argIds_of_ok {L : Logic Formula Query} {σ σ' : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs}
    {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
  by_cases hA : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true
  · exact hA
  · exfalso
    rw [Bool.not_eq_true] at hA
    unfold invoke at h
    rw [hop] at h
    simp only [hA, Bool.not_false, ↓reduceIte] at h
    split at h
    · cases h
    · split at h <;> cases h

/-! ## C44's run invariant and conditions, re-run on the corrected machine -/

section Inv
variable {v e aV rV aE rE c1 c2 : Nat}

theorem gd_ne (hg : GdG v e aV rV aE rE c1 c2) :
    v ≠ e ∧ aV ≠ rV ∧ aV ≠ aE ∧ aV ≠ rE ∧ rV ≠ aE ∧ rV ≠ rE ∧ aE ≠ rE := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 hg.1
  obtain ⟨_, h4⟩ := List.nodup_cons.1 h2
  obtain ⟨h5, h6⟩ := List.nodup_cons.1 h4
  obtain ⟨h7, h8⟩ := List.nodup_cons.1 h6
  obtain ⟨h9, _⟩ := List.nodup_cons.1 h8
  refine ⟨fun h => h1 (by simp [h]), fun h => h5 (by simp [h]), fun h => h5 (by simp [h]), fun h => h5 (by simp [h]),
    fun h => h7 (by simp [h]), fun h => h7 (by simp [h]), fun h => h9 (by simp [h])⟩

theorem relV0 : Fact.rel v pK .frozen [.ident, .str] ∈ (σG v e aV rV aE rE c1 c2).F := by simp [σG, FG]
theorem relE0 : Fact.rel e pK .frozen [.ident, .str, .ident] ∈ (σG v e aV rV aE rE c1 c2).F := by
  simp [σG, FG]

theorem typedV {σ : St} (hR : Reachable σ) (hrel : Fact.rel v pK .frozen [.ident, .str] ∈ σ.F) :
    ∀ t ∈ rows σ.F v, ∃ i l, t = [Val.id i, Val.str l] := by
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR v t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  match t, h2 with
  | [a, b], h2 =>
    simp [sortsMatch] at h2
    obtain ⟨i, rfl⟩ := srt_id h2.1
    obtain ⟨l, rfl⟩ := srt_str h2.2
    exact ⟨i, l, rfl⟩
  | [], h2 => simp [sortsMatch] at h2
  | [_], h2 => simp [sortsMatch] at h2
  | _ :: _ :: _ :: _, h2 => simp [sortsMatch] at h2

theorem typedE {σ : St} (hR : Reachable σ) (hrel : Fact.rel e pK .frozen [.ident, .str, .ident] ∈ σ.F) :
    ∀ t ∈ rows σ.F e, ∃ i l j, t = [Val.id i, Val.str l, Val.id j] := by
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR e t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 h2
  obtain ⟨i, rfl⟩ := srt_id ha
  obtain ⟨l, rfl⟩ := srt_str hb
  obtain ⟨j, rfl⟩ := srt_id hc
  exact ⟨i, l, j, rfl⟩

/-- The run state predicate. -/
structure GS (v e aV rV aE rE : Nat) (σ : St) : Prop where
  R : Reachable σ
  K : GF v e aV rV aE rE σ.F
  sv : ∀ o, Fact.seal v o ∈ σ.F → o = aV ∨ o = rV
  se : ∀ o, Fact.seal e o ∈ σ.F → o = rV ∨ o = aE ∨ o = rE

/-- **The run invariant.** -/
theorem ginv (hg : GdG v e aV rV aE rE c1 c2) (hr0 : Reachable (σG v e aV rV aE rE c1 c2)) {σ : St}
    (hs : Steps (σG v e aV rV aE rE c1 c2) σ) : GS v e aV rV aE rE σ := by
  obtain ⟨hve, -⟩ := gd_ne hg
  have hR := reachable_steps hr0 hs
  obtain ⟨hrelV, hsealV⟩ := frozen_steps hr0 relV0 hs
  obtain ⟨hrelE, hsealE⟩ := frozen_steps hr0 relE0 hs
  have hU := inv_uniq hR
  have hsv : ∀ o, Fact.seal v o ∈ σ.F → o = aV ∨ o = rV := by
    intro o ho
    have := (hsealV o).1 ho
    simp [σG, FG] at this
    rcases this with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    all_goals exact absurd h hve
  have hse : ∀ o, Fact.seal e o ∈ σ.F → o = rV ∨ o = aE ∨ o = rE := by
    intro o ho
    have := (hsealE o).1 ho
    simp [σG, FG] at this
    rcases this with ⟨h, _⟩ | ⟨h, _⟩ | h | h | h
    · exact absurd h (Ne.symm hve)
    · exact absurd h (Ne.symm hve)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hg1 : Fact.guard c1 pK SELF (c1F (.post v)) ∈ σ.F :=
    guard_persist hr0 relV0 hs (by simp [σG, FG]) (by simp [scope, L0, c1F, Formula.refs, Ref.head])
  have hg2 : Fact.guard c2 pK SELF (c2F (.post v) (.post e)) ∈ σ.F :=
    guard_persist hr0 relV0 hs (by simp [σG, FG]) (by simp [scope, L0, c2F, Formula.refs, Ref.head])
  have hguard : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (v ∈ scope L0 κ ∨ e ∈ scope L0 κ) →
      g = SELF ∧ (κ = c1F (.post v) ∨ κ = c2F (.post v) (.post e)) := by
    intro c q g κ hm hsc
    have key : ∀ {h a : Nat} {s : List Srt}, Fact.rel h a .frozen s ∈ (σG v e aV rV aE rE c1 c2).F →
        h ∈ scope L0 κ → g = SELF ∧ (κ = c1F (.post v) ∨ κ = c2F (.post v) (.post e)) := by
      intro h a s hrel hh
      rcases frozen_noninterference hr0 hrel hs c q g κ hm hh with ⟨hg', h0⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩
      · simp [σG, FG] at h0
        rcases h0 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact ⟨hg', Or.inl rfl⟩
        · exact ⟨hg', Or.inr rfl⟩
      · simp [σG, FG] at h0
    rcases hsc with h | h
    · exact key relV0 h
    · exact key relE0 h
  refine ⟨hR, ⟨hve, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, typedV hR hrelV, typedE hR hrelE, hguard, ?_, ?_⟩,
    hsv, hse⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σG, FG])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σG, FG])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σG, FG])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σG, FG])⟩
  · exact (hsealV aV).2 (by simp [σG, FG])
  · exact (hsealV rV).2 (by simp [σG, FG])
  · exact (hsealE rV).2 (by simp [σG, FG])
  · exact (hsealE aE).2 (by simp [σG, FG])
  · exact (hsealE rE).2 (by simp [σG, FG])
  · exact eval_c1.1 (inv_state_holds hR hg1 rfl rfl)
  · exact eval_c2.1 (inv_state_holds hR hg2 rfl rfl)

end Inv

/-! ## Effect of an admitted invocation -/

section Effect
variable {v e aV rV aE rE : Nat} {σ σ' : St}

theorem user_unchanged {h o : Nat} (hso : ∀ o', Fact.seal h o' ∈ σ.F → o' ≠ o)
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
theorem gr_effect (hS : GS v e aV rV aE rE σ) (hd : aV ≠ rV ∧ aV ≠ aE ∧ aV ≠ rE ∧ rV ≠ aE ∧ rV ≠ rE ∧ aE ≠ rE)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    (o = aV ∧ ∃ l, args = [.str l] ∧ w = [] ∧ zf (0, []) ∉ σ.alloc ∧
      σ' = ⟨FpOf (codeAddV v) p [.str l] [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ ∧ outs = [[[.id (zf (0, []))]]]) ∨
    (o = rV ∧ ∃ x, args = [.id x] ∧ w = [] ∧ x ∈ σ.alloc ∧ (∃ l, [Val.id x, l] ∈ rows σ.F v) ∧
      σ' = ⟨FpOf (codeRemV v e) p [.id x] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = aE ∧ ∃ a l b, args = [.id a, .str l, .id b] ∧ w = [] ∧ a ∈ σ.alloc ∧ b ∈ σ.alloc ∧
      ((∃ l, [Val.id a, l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b, l] ∈ rows σ.F v)) ∧
      σ' = ⟨FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = rE ∧ ∃ a l b, args = [.id a, .str l, .id b] ∧ w = [] ∧ a ∈ σ.alloc ∧ b ∈ σ.alloc ∧
      [Val.id a, .str l, .id b] ∈ rows σ.F e ∧
      σ' = ⟨FpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o ≠ aV ∧ o ≠ rV ∧ o ≠ aE ∧ o ≠ rE ∧ (∀ t, Fact.user v t ∈ σ'.F ↔ Fact.user v t ∈ σ.F) ∧
      (∀ t, Fact.user e t ∈ σ'.F ↔ Fact.user e t ∈ σ.F)) := by
  have hK := hS.K
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  by_cases e1 : o = aV
  · subst e1
    obtain ⟨hs, rfl⟩ := shape_w rfl (wellShaped_of_okG hK.opAV h)
    obtain ⟨a, rfl, ha⟩ := sm1 hs
    obtain ⟨l, rfl⟩ := srt_str ha
    cases hadm : admissible L0 σ (litsI o [.str l] []) [zf (0, [])]
    · rw [invoke_addV_inadm p l zf hK hadm] at h; cases h
    · rw [invoke_addV p l zf hK hadm] at h
      injection h with h1 _ h3
      exact Or.inl ⟨rfl, l, rfl, rfl, ((admissible_iff.1 hadm).2 _ (by simp)).1, h1.symm, h3.symm⟩
  by_cases e2 : o = rV
  · subst e2
    obtain ⟨hs, rfl⟩ := shape_w rfl (wellShaped_of_okG hK.opRV h)
    obtain ⟨a, rfl, ha⟩ := sm1 hs
    obtain ⟨x, rfl⟩ := srt_id ha
    have hx : x ∈ σ.alloc := by
      have := argIds_of_ok hK.opRV h; simpa [argIdents, Val.ident?] using this
    by_cases hp : ∃ l, [Val.id x, l] ∈ rows σ.F v
    · rw [invoke_remV_present p x zf hK hp hx] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inl ⟨rfl, x, rfl, rfl, hx, hp, h1.symm, h3.symm⟩)
    · rw [invoke_remV_absent p x zf hK hp hx] at h; cases h
  by_cases e3 : o = aE
  · subst e3
    obtain ⟨hs, rfl⟩ := shape_w rfl (wellShaped_of_okG hK.opAE h)
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hs
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    have hab : a' ∈ σ.alloc ∧ b' ∈ σ.alloc := by
      have := argIds_of_ok hK.opAE h; simpa [argIdents, Val.ident?] using this
    by_cases hp : (∃ l, [Val.id a', l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b', l] ∈ rows σ.F v)
    · rw [invoke_addE_ok p a' b' l zf hK hp hab.1 hab.2] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inr (Or.inl ⟨rfl, a', l, b', rfl, rfl, hab.1, hab.2, hp, h1.symm, h3.symm⟩))
    · rw [invoke_addE_absent p a' b' l zf hK hp hab.1 hab.2] at h; cases h
  by_cases e4 : o = rE
  · subst e4
    obtain ⟨hs, rfl⟩ := shape_w rfl (wellShaped_of_okG hK.opRE h)
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hs
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    have hab : a' ∈ σ.alloc ∧ b' ∈ σ.alloc := by
      have := argIds_of_ok hK.opRE h; simpa [argIdents, Val.ident?] using this
    by_cases hp : [Val.id a', .str l, .id b'] ∈ rows σ.F e
    · rw [invoke_remE_present p a' b' l zf hK hp hab.1 hab.2] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a', l, b', rfl, rfl, hab.1, hab.2, hp, h1.symm, h3.symm⟩)))
    · rw [invoke_remE_absent p a' b' l zf hK hp hab.1 hab.2] at h; cases h
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3, e4, user_unchanged ?_ h, user_unchanged ?_ h⟩)))
  · intro o' ho' he; subst he
    rcases hS.sv o' ho' with h' | h'
    · exact e1 h'
    · exact e2 h'
  · intro o' ho' he; subst he
    rcases hS.se o' ho' with h' | h' | h'
    · exact e2 h'
    · exact e3 h'
    · exact e4 h'

/-- Vertex rows after an admitted invocation: old rows, or the newly minted vertex. -/
theorem rowsV_step (hS : GS v e aV rV aE rE σ) (hd : aV ≠ rV ∧ aV ≠ aE ∧ aV ≠ rE ∧ rV ≠ aE ∧ rV ≠ rE ∧ aE ≠ rE)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    ∀ t ∈ rows σ'.F v, t ∈ rows σ.F v ∨ ∃ l, t = [.id (zf (0, [])), .str l] ∧ zf (0, []) ∉ σ.alloc := by
  intro t ht
  rcases gr_effect hS hd h with ⟨_, l, _, _, hz, rfl, _⟩ | ⟨_, x, _, _, _, _, rfl, _⟩ |
    ⟨_, a, l, b, _, _, _, _, _, rfl, _⟩ | ⟨_, a, l, b, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, hv, _⟩
  · rcases (rows_addV_v p l zf).1 ht with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨l, h1, hz⟩
  · exact Or.inl ((rows_remV_v p x zf hS.K).1 ht).1
  · exact Or.inl ((rows_addE_v p a b l zf hS.K.ve).1 ht)
  · exact Or.inl ((rows_remE_v p a b l zf hS.K.ve).1 ht)
  · exact Or.inl (mem_rows.2 ((hv t).1 (mem_rows.1 ht)))

end Effect

/-! ## No vertex is a registered head -/

theorem vnorel {v e aV rV aE rE c1 c2 : Nat} (hg : GdG v e aV rV aE rE c1 c2)
    (hr0 : Reachable (σG v e aV rV aE rE c1 c2)) {σ : St} (hs : Steps (σG v e aV rV aE rE c1 c2) σ) :
    ∀ x l, [Val.id x, l] ∈ rows σ.F v → ∀ r q m s, Fact.rel r q m s ∈ σ.F → r ≠ x := by
  obtain ⟨_, hd⟩ := gd_ne hg
  induction hs with
  | refl => intro x l h; simp [σG, FG, rows] at h
  | @tail σ1 σ2 hs1 st ih =>
    have hS := ginv hg hr0 hs1
    intro x l hx r q m s hr
    cases st with
    | inv p o args w zf Z outs h =>
      have hr1 : Fact.rel r q m s ∈ σ1.F := (inv_meta.2.2 _ _ _ _ _ _ _ _ _ h _ rfl).1 hr
      rcases rowsV_step hS hd h _ hx with h1 | ⟨l', h1, hz⟩
      · exact ih x l h1 r q m s hr1
      · simp only [List.cons.injEq, Val.id.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        intro hrx; subst hrx
        exact hz ((inv_meta.1 _ hS.R).1 _ _ _ _ hr1).2
    | mc p ops M h =>
      have hx1 : [Val.id x, l] ∈ rows σ1.F v := mem_rows.2 ((meta_rows h v _).1 (mem_rows.1 hx))
      rcases rel_new_meta h hr with hr1 | hM
      · exact ih x l hx1 r q m s hr1
      · intro hrx; subst hrx
        have hxa := inv_id hS.R r (live_of_row (mem_rows.1 hx1) (by simp))
        exact (inv_fresh_meta h r hM).2 hxa


section Core
variable {v e aV rV aE rE c1 c2 : Nat} (hg : GdG v e aV rV aE rE c1 c2)
  (hr0 : Reachable (σG v e aV rV aE rE c1 c2))
include hg hr0

abbrev R0 (v e aV rV aE rE c1 c2 : Nat) : St → Prop := fun σ => Steps (σG v e aV rV aE rE c1 c2) σ

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, R0 v e aV rV aE rE c1 c2 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = none →
      SEq (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') (KGr.alpha (thG v e aV rV aE rE c1 c2) σ)) ∧
    (∀ o arg, KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, SGR.ops o (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) arg (.ok s' ret) ∧
        SEq s' (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') ∧
        (KGr.IsTau (thG v e aV rV aE rE c1 c2) κ o arg → OutEq ((KGr.decO o).runO outs) ret)) ∧
    (∀ o arg, KGr.IsTau (thG v e aV rV aE rE c1 c2) κ o arg →
      KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  have hS := ginv hg hr0 hs
  have hK := hS.K
  obtain ⟨hve, d1, d2, d3, d4, d5, d6⟩ := gd_ne hg
  have hd : aV ≠ rV ∧ aV ≠ aE ∧ aV ≠ rE ∧ rV ≠ aE ∧ rV ≠ rE ∧ aE ≠ rE := ⟨d1, d2, d3, d4, d5, d6⟩
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    refine ⟨fun _ => alpha_seq (rows_setEq (meta_rows h v)) (rows_setEq (meta_rows h e)),
      fun o arg h => (by rw [rz_mc] at h; cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    -- the reverse clause (`IsTau ⇒ rz`), for every case
    have htau : ∀ o' arg, KGr.IsTau (thG v e aV rV aE rE c1 c2) (.inv p o args w) o' arg →
        KGr.rz (thG v e aV rV aE rE c1 c2) σ (.inv p o args w) = some (o', arg) := by
      rintro o' arg ⟨p', w', he⟩
      simp only [Commit.inv.injEq] at he
      obtain ⟨_, ho, ha, _⟩ := he
      subst ha
      rw [rz_inv]
      cases o'
      · have ho' : o = aV := ho; rw [ho', if_pos rfl]
      · have ho' : o = rV := ho; rw [ho', if_neg (Ne.symm d1), if_pos rfl]
      · have ho' : o = aE := ho; rw [ho', if_neg (Ne.symm d2), if_neg (Ne.symm d4), if_pos rfl]
      · have ho' : o = rE := ho; rw [ho', if_neg (Ne.symm d3), if_neg (Ne.symm d5), if_neg (Ne.symm d6), if_pos rfl]
    refine ⟨?_, ?_, htau⟩
    · intro hrz
      rcases gr_effect hS hd h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨n1, n2, n3, n4, hv, he⟩
      · rw [rz_inv] at hrz; simp at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d1] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d4] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d3, Ne.symm d5, Ne.symm d6] at hrz
      · exact alpha_seq (rows_setEq hv) (rows_setEq he)
    · intro o' arg hrz
      rcases gr_effect hS hd h with ⟨ho, l, rfl, rfl, hz, rfl, rfl⟩ |
        ⟨ho, x, rfl, rfl, hx, hp, rfl, rfl⟩ | ⟨ho, a, l, b, rfl, rfl, ha, hb, hp, rfl, rfl⟩ |
        ⟨ho, a, l, b, rfl, rfl, ha, hb, hp, rfl, rfl⟩ | ⟨n1, n2, n3, n4, _, _⟩
      · subst o; rw [rz_inv] at hrz; simp at hrz; obtain ⟨rfl, rfl⟩ := hrz
        have hzn : zf (0, []) ∉ gEnts (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) := by
          rw [ents_alpha hK]
          rintro ⟨l', hl'⟩
          exact hz (inv_id hS.R _ (live_of_row (mem_rows.1 hl') (by simp)))
        refine ⟨by simp [argIds, Val.ident?], _, .val (.id (zf (0, []))),
          ⟨l, rfl, _, hzn, _, rfl, fun t => ?_, fun r hr => ?_⟩, SEq.refl _, fun _ => rfl⟩
        · rw [alphaV, alphaV]; exact rows_addV_v p l zf
        · simp only [List.mem_singleton] at hr
          by_cases h1 : r = EDGE
          · subst h1; rw [alphaE, alphaE]; exact fun t => rows_addV_e p l zf hK.ve
          · rw [alphaO _ hr h1, alphaO _ hr h1]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d1] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simpa [argIds, Val.ident?] using hx, _, .unit,
          ⟨x, rfl, Or.inr ⟨(ents_alpha hK).2 hp, _, rfl, fun t => ?_, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · rw [alphaV, alphaV]; exact rows_remV_v p x zf hK
        · rw [alphaE, alphaE]; exact rows_remV_e p x zf hK
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [alphaO _ hr.1 hr.2, alphaO _ hr.1 hr.2]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d4] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simp [argIds, Val.ident?, ha, hb], _, .unit,
          ⟨a, l, b, rfl, Or.inr ⟨(ents_alpha hK).2 hp.1, (ents_alpha hK).2 hp.2, _, rfl, fun t => ?_,
            fun r hr => ?_⟩⟩, SEq.refl _, fun _ => rfl⟩
        · rw [alphaE, alphaE]; exact rows_addE_e p a b l zf
        · simp only [List.mem_singleton] at hr
          by_cases h1 : r = VTX
          · subst h1; rw [alphaV, alphaV]; exact fun t => rows_addE_v p a b l zf hK.ve
          · rw [alphaO _ h1 hr, alphaO _ h1 hr]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d3, Ne.symm d5, Ne.symm d6] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simp [argIds, Val.ident?, ha, hb], _, .unit,
          ⟨a, l, b, rfl, Or.inr ⟨by rw [alphaE]; exact hp, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · rw [alphaE, alphaE]; exact rows_remE p a b l zf
        · simp only [List.mem_singleton] at hr
          by_cases h1 : r = VTX
          · subst h1; rw [alphaV, alphaV]; exact fun t => rows_remE_v p a b l zf hK.ve
          · rw [alphaO _ h1 hr, alphaO _ h1 hr]; exact SetEq.refl _
      · rw [rz_inv] at hrz; simp [n1, n2, n3, n4] at hrz

/-- **A5** (new entities only by `addVertex`), from A2: `ents` is `SEq`-invariant. -/
theorem a5_core : ∀ σ, R0 v e aV rV aE rE c1 c2 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    ∀ x ∈ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ'), x ∉ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) →
      ∃ o arg s' ret, KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = some (o, arg) ∧
        SGR.ops o (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) arg (.ok s' ret) ∧
        SEq s' (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') ∧ x ∈ SGR.ents s' := by
  intro σ hs κ σ' outs hκ x hx hn
  obtain ⟨h1, h2, _⟩ := a2_core hg hr0 σ hs κ σ' outs hκ
  cases hrz : KGr.rz (thG v e aV rV aE rE c1 c2) σ κ with
  | none => exact absurd ((ents_seq (h1 hrz)).1 hx) hn
  | some oa =>
    obtain ⟨o, arg⟩ := oa
    obtain ⟨_, s', ret, hop, hseq, _⟩ := h2 o arg hrz
    exact ⟨o, arg, s', ret, rfl, hop, hseq, (ents_seq hseq).2 hx⟩

variable {reach : St → Prop} (hR : ∀ σ, reach σ → R0 v e aV rV aE rE c1 c2 σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3L KGr L0E (thG v e aV rV aE rE c1 c2) .strict reach := by
  intro σ hs o arg hsort hids
  have hS := ginv hg hr0 (hR σ hs)
  have hK := hS.K
  have hsig : SGR.Sigma (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) := sigma_of
    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact alphaO σ hr.1 hr.2)
    hK.typV hK.typE hK.fn hK.ends
  rw [show KGr.WK (thG v e aV rV aE rE c1 c2) σ o arg = [] from rfl,
    show KGr.inp o arg = arg from rfl]
  -- malformed for any non-empty witness list
  have hmal : ∀ {code : Code Formula Query} {o' : Nat}, findOp σ.F o' = some code → code.Wsig = [] →
      ∀ p x w zf, invoke L0E σ p o' arg (x :: w) zf = .malformed :=
    fun hop hW p x w zf => invoke_eq_malformed hop (ws_false hW)
  cases o with
  | addVertex =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨l, rfl⟩ := srt_str ha
    refine ⟨fun _ p _ zf => ?_, fun ℓ hf => ?_⟩
    · cases hadm : admissible L0 σ (litsI aV [.str l] []) [zf (0, [])]
      · exact Or.inr (Or.inl (invoke_addV_inadm p l zf hK hadm))
      · exact Or.inl ⟨_, _, _, invoke_addV p l zf hK hadm⟩
    · obtain ⟨_, _, _, _, _, h, _⟩ := hf; cases h
  | removeVertex =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    have hx : x ∈ σ.alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨hx', _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remV_present p x zf hK ((ents_alpha hK).1 hx') hx⟩
    · obtain ⟨x', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨hab, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf' : ∀ p zf, invoke L0E σ p rV [.id x] [] zf = .fail absentL :=
          fun p zf => invoke_remV_absent p x zf hK (fun h => hab ((ents_alpha hK).2 h)) hx
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf' p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf' p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opRV rfl p y w zf))
      · cases h
  | addEdge =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hsort
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    have ha' : a' ∈ σ.alloc := hids a' (by simp [argIds, Val.ident?])
    have hb' : b' ∈ σ.alloc := hids b' (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨_, _, _, he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨h1, h2, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_addE_ok p a' b' l zf hK ⟨(ents_alpha hK).1 h1, (ents_alpha hK).1 h2⟩ ha' hb'⟩
    · obtain ⟨_, _, _, he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨hab, hl⟩ | ⟨_, _, _, h, _⟩
      · cases hl
        have hf' : ∀ p zf, invoke L0E σ p aE [.id a', .str l, .id b'] [] zf = .fail absentL :=
          fun p zf => invoke_addE_absent p a' b' l zf hK
            (fun h => hab ⟨(ents_alpha hK).2 h.1, (ents_alpha hK).2 h.2⟩) ha' hb'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf' p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf' p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opAE rfl p y w zf))
      · cases h
  | removeEdge =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hsort
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    have ha' : a' ∈ σ.alloc := hids a' (by simp [argIds, Val.ident?])
    have hb' : b' ∈ σ.alloc := hids b' (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨_, _, _, he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨h1, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remE_present p a' b' l zf hK (by rw [alphaE] at h1; exact h1) ha' hb'⟩
    · obtain ⟨_, _, _, he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨hab, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf' : ∀ p zf, invoke L0E σ p rE [.id a', .str l, .id b'] [] zf = .fail absentL :=
          fun p zf => invoke_remE_absent p a' b' l zf hK (by rw [alphaE] at hab; exact hab) ha' hb'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf' p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf' p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opRE rfl p y w zf))
      · cases h

/-- **A4** (`vertices`, `label`, `outEdges`). -/
theorem a4_core : A4 KGr (thG v e aV rV aE rE c1 c2) reach := by
  intro σ hs q arg hsort hids
  have hK := (ginv hg hr0 (hR σ hs)).K
  rw [VK_eq, show ∀ R, (KGr.decQ q).runQ R = .set (dedup R) from fun _ => rfl,
    show KGr.inpQ q arg = arg from rfl]
  cases q with
  | vertices =>
    rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .vertices) = qVerts v from rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, mem_qVerts, progS_v hK.ve]
    show _ ↔ t ∈ (gEnts _).map _
    rw [List.mem_map]
    constructor
    · rintro ⟨y, l, hy, hl, hm, rfl⟩
      obtain ⟨i, rfl⟩ := srt_id hy
      exact ⟨i, (ents_alpha hK).2 ⟨l, hm⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨l, hl⟩ := (ents_alpha hK).1 hi
      obtain ⟨_, l', he⟩ := hK.typV _ hl
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, _⟩ := he
      exact ⟨_, _, rfl, rfl, hl, rfl⟩
  | label =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .label) = qLabel v from rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, mem_qLabel, progS_v hK.ve]
    show _ ↔ t ∈ (KGr.alpha (thG v e aV rV aE rE c1 c2) σ VTX).filterMap _
    rw [alphaV, List.mem_filterMap]
    simp only [obsParams, List.getD_cons_zero]
    constructor
    · rintro ⟨l, _, hm, rfl, _⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨r, hr, he⟩
      obtain ⟨i, l, rfl⟩ := hK.typV r hr
      simp only [List.getD_cons_zero, List.getD_cons_succ] at he
      split at he
      · rename_i hix
        cases he
        refine ⟨.str l, rfl, by rw [← hix]; exact hr, rfl, rfl⟩
      · cases he
  | outEdges =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .outEdges) = qOutE e from rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, mem_qOutE, progS_e]
    show _ ↔ t ∈ (KGr.alpha (thG v e aV rV aE rE c1 c2) σ EDGE).filterMap _
    rw [alphaE, List.mem_filterMap]
    simp only [obsParams, List.getD_cons_zero]
    constructor
    · rintro ⟨l, w, _, _, hm, rfl, _⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨r, hr, he⟩
      obtain ⟨i, l, j, rfl⟩ := hK.typE r hr
      simp only [List.getD_cons_zero, List.getD_cons_succ] at he
      split at he
      · rename_i hix
        cases he
        refine ⟨.str l, .id j, rfl, rfl, by rw [← hix]; exact hr, rfl, rfl⟩
      · cases he

/-- **A1** (i)–(iv). -/
theorem a1_core : A1 KGr (thG v e aV rV aE rE c1 c2) genesis reach where
  local_ := by
    intro σ σ' h
    exact (alpha_seq (fun t => (h v (by simp [VK_eq]) t).symm) (fun t => (h e (by simp [VK_eq]) t).symm)).symm
  defined := by
    intro σ hs
    have hK := (ginv hg hr0 (hR σ hs)).K
    exact sigma_of
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact alphaO σ hr.1 hr.2)
      hK.typV hK.typE hK.fn hK.ends
  equiv := by
    intro π hP hfix σ r
    show SetEq (if r = VTX then rows (σ.F.map (Fact.ren π)) (π v)
        else if r = EDGE then rows (σ.F.map (Fact.ren π)) (π e) else [])
      (renLL π (if r = VTX then rows σ.F v else if r = EDGE then rows σ.F e else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · split
      · rw [rows_ren hP.1]; exact SetEq.refl _
      · exact SetEq.refl _
  ents := by
    intro σ hs x hx
    have hs' := hR σ hs
    have hS := ginv hg hr0 hs'
    obtain ⟨l, hl⟩ := (ents_alpha hS.K).1 hx
    refine ⟨⟨v, by simp [VK_eq], _, hl, by simp⟩, ?_⟩
    cases hrel : relOf σ.F x with
    | none => rfl
    | some qms =>
      obtain ⟨q, m, s⟩ := qms
      exact absurd rfl (vnorel hg hr0 hs' x l hl x q m s ((relOf_iff (inv_uniq hS.R)).1 hrel))

/-- **T1** (`η(Vtx) = Vtx`, `η(Edge) = Edge`, entity column `(Vtx, 0)`). -/
theorem t1_core : T1 KGr (thG v e aV rV aE rE c1 c2) reach where
  inj := by rw [VS_eq]; simp [(gd_ne hg).1]
  sub := by rw [VS_eq, VK_eq]; intro h hh; exact hh
  rel := by
    intro σ _ r hr
    simp only [SGR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact SetEq.refl _
    · exact SetEq.refl _
  ent := by
    intro E j h
    simp only [KGr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [SGR], fun σ _ x => ?_⟩
    show x ∈ gEnts _ ↔ _
    rw [mem_gEnts, alphaV]
    rfl
  entNeeded := fun _ => rfl

end Core


/-! ## MC-T20 on the corrected machine -/

theorem instantiateL_KGr_eq {A : Allocator} (hA : AdmAlloc A) :
    instantiateL L0E (metaCommitRL L0E) genesis KGr A = instantiateL L0 (metaCommitRL L0) genesis KGr A := by
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hM, -⟩ := scriptG_run (hA.1 genesis pK scriptG)
  unfold instantiateL
  apply runScriptL_mc1 slots_ok script_ren
  rw [hM]
  exact metaCommitRL_congr (resolve_scriptG v e aV rV aE rE c1 c2) (kgr_tcAgree v e aV rV aE rE c1 c2).1

theorem instantiateC_KGr {A : Allocator} (hA : AdmAlloc A) :
    ∃ v e aV rV aE rE c1 c2, GdG v e aV rV aE rE c1 c2 ∧
      P2.metaCommitR genesis pK scriptG [v, e, aV, rV, aE, rE, c1, c2] =
        .ok (σG v e aV rV aE rE c1 c2) [v, e, aV, rV, aE, rE, c1, c2] ∧
      instantiateL L0E (metaCommitRL L0E) genesis KGr A =
        some (thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2) := by
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := C44.AccGR.instantiate_KGr hA
  refine ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, ?_⟩
  rw [instantiateL_KGr_eq hA, Quintessence.C49.instantiateL_L0]
  show instantiate Quintessence.C45.mrun5 genesis KGr A = _
  rw [Quintessence.C45.instantiate_mrun5]
  exact hI

theorem kgr_r0 {v e aV rV aE rE c1 c2 : Nat}
    (hrun : P2.metaCommitR genesis pK scriptG [v, e, aV, rV, aE, rE, c1, c2] =
      .ok (σG v e aV rV aE rE c1 c2) [v, e, aV, rV, aE, rE, c1, c2]) :
    Reachable (σG v e aV rV aE rE c1 c2) := by
  refine Steps.single (.mc pK scriptG [v, e, aV, rV, aE, rE, c1, c2] ?_)
  show metaCommitRL L0E genesis pK scriptG [v, e, aV, rV, aE, rE, c1, c2] = _
  rw [metaCommitRL_congr (resolve_scriptG v e aV rV aE rE c1 c2) (kgr_tcAgree v e aV rV aE rE c1 c2).1,
    Quintessence.C49.metaCommitRL_L0, Quintessence.C45.metaCommitR5_eq, hrun]
  simp only [Quintessence.C45.liftIdxR, resolve_scriptG, Quintessence.C45.liftIdx]

/-- **MC-T20 on the corrected machine** (`AccRE`): `S_GR` is accommodated by `K_gr`, frozen,
strictly transparent, strict, Γ = σ_g, every admissible allocator. -/
theorem acc_grRE : AccRE .frozen .strict .strict genesis SGR := by
  refine ⟨KGr, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiateC_KGr hA
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := kgr_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2))
      (σG v e aV rV aE rE c1 c2) σ → R0 v e aV rV aE rE c1 c2 σ := fun σ h => steps_of_kreach h
  refine ⟨thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, hI, a0_gr hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((kgr_tcAgree v e aV rV aE rE c1 c2).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_gr⟩, fun _ => strict_gr, lam_gr⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.AccGR
