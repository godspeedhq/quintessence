import Quintessence.C412.AccEMach
import Quintessence.C44.Accommodation2.TBMain
import Quintessence.C45.Acc.Port

/-!
# M10-1 transfer: S_TB / K_tb on the corrected-cost machine `L0E` (C-4.10's L0E′)

Status: **Machine-checked.** Mechanical port of `C410/TB.lean` with `L0E` for `L0E` (C412/AccEMach.lean's
machine lemmas). The template invocations equal `invoke L0` because the template's guards are
`self` (no cost-dependent budget veto) and TC-agreeing. The original module doc follows.


# C-4.10 transfer: `S_TB` / `K_tb` on the corrected machine (`AccRE`, F-023)

Status: **Machine-checked.**

* `invC_I`, `invC_U`, `invC_D`: on every state satisfying `TF` (C44's `K_tb` invariant),
  `invoke L0E = invoke L0` for `insert`/`update`/`delete` (`invoke_congr`: the codes are
  TC-free; the guards over `R`, `T` are `K_tb`'s own `C1`, `C2`, `C_tot`, TC-free).
* `inv_state_holdsA`: **Inv-STATE on the corrected machine for TC-agreeing guards** (C44's
  `inv_state_holds` is stated for `L0` only, and fails verbatim on the corrected machine for
  a guard whose verdict differs: `C410/Core.lean`, `Cex.inv_state_fails_C`). `tinv` uses it for
  `C1`, `C2`, `C_tot`, which are TC-free.
* `tinv`, `tb_effect`, `rid`, `a2_core`, `a5_core`, `a3_core`, `a4_core`, `a1_core`, `t1_core`:
  C44's proofs re-run over the corrected machine.
* **`acc_tbRE : AccRE .frozen .transparent .strict genesis STB`** — MC-T23 on the corrected machine.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412.E.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc
open Quintessence.C44.Acc2
open Quintessence.C48
open Quintessence.C412 (L0E L0E_eval)
open Quintessence.C412.WC (L0E_qsound live_L0E scope_L0E applyOps_L0E metaCommit_L0E metaCommitRL_L0E)
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)

/-! ## Shadowed core lemmas used by the `K_tb` proofs -/

/-- Inv-META, first part, on the corrected machine (C44 `inv_meta.1`). -/
theorem inv_meta : (∀ σ : St, Reachable σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false)) ∧ True :=
  ⟨fun _ h => let H := Quintessence.C44.MetaInv_reachableG (reach_reachG h); ⟨H.1, H.2.1⟩, trivial⟩

/-- **Inv-STATE on the corrected machine, for guards whose verdict agrees under `L0E` and `L0`**:
every such installed state constraint holds (under `eval`) on the identity transition. -/
theorem inv_state_agree {σ : St} (hr : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true → AgreeF0 κ →
      eval κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', Steps genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      κ.stateC = true → AgreeF0 κ → eval κ (idS σ'.F) (metaParams q) = true from this σ hr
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
      obtain ⟨ops', _, h, _⟩ := metaCommitR_ok h
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst hag]
        refine (eval_congr (post_seteq hpost fun x => ?_) (PRel.refl _) 64).1
        exact rows_seteq fun vs => ((meta_user h _ rfl).symm)
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        rw [show L0E.eval κ _ _ = L0.eval κ _ _ from hag _ _] at hev; exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L0 κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev := (fuel_respected h hold (by rw [scope_L0E]; exact ht)).2
        have e1 : eval κ (idS σ2.F) (metaParams q) =
            eval κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
          (eval_congr (S := conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (S' := idS σ2.F)
            (post_seteq hpost fun x => SetEq.refl (rows σ2.F x)) (PRel.refl _) 64).1
        rw [e1, ← eval_params hprin hinvk _ (P := metaParams q) (P' := conParams p o) rfl rfl rfl]
        rw [show L0E.eval κ _ _ = L0.eval κ _ _ from hag _ _] at hev; exact hev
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

theorem inv_state_holdsA {σ : St} (hr : Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true) (hag : AgreeF0 κ) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  inv_state_agree hr c q g κ hm hst hag

/-! ## `invoke L0E = invoke L0` on `TF` states -/

theorem tb_hT {R T oI oU oD : Nat} {F : List FactL} (hK : TF R T oI oU oD F) (W : List Nat)
    (hW : ∀ x ∈ W, x = R ∨ x = T) :
    ∀ c q g κ, Fact.guard c q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → AgreeF0 κ := by
  intro c q g κ hm ⟨x, hx, hxW⟩
  have hsc : R ∈ scope L0 κ ∨ T ∈ scope L0 κ := by
    rcases hW x hxW with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  rcases (hK.guards c q g κ hm hsc).2 with rfl | rfl | rfl <;> exact agreeF0_of_safe rfl

/-- Every guard over `R`, `T` is `self` (no cost-dependent budget). -/
theorem tb_hS {R T oI oU oD : Nat} {F : List FactL} (hK : TF R T oI oU oD F) (W : List Nat)
    (hW : ∀ x ∈ W, x = R ∨ x = T) :
    ∀ c q g κ, Fact.guard c q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → g = SELF := by
  intro c q g κ hm ⟨x, hx, hxW⟩
  have hsc : R ∈ scope L0 κ ∨ T ∈ scope L0 κ := by
    rcases hW x hxW with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  exact (hK.guards c q g κ hm hsc).1

section InvC
variable {R T oI oU oD : Nat} {F : List FactL} (hK : TF R T oI oU oD F) (alloc : List Nat) (p : Nat)
  (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
include hK

theorem invC_I : invoke L0E ⟨F, alloc⟩ p oI args w zf = invoke L0 ⟨F, alloc⟩ p oI args w zf :=
  invoke_congr_ok hK.opI rfl (tb_hT hK _ (by intro x hx; simpa [codeIns] using hx)) (tb_hS hK _ (by intro x hx; simpa [codeIns] using hx))
theorem invC_U : invoke L0E ⟨F, alloc⟩ p oU args w zf = invoke L0 ⟨F, alloc⟩ p oU args w zf :=
  invoke_congr_ok hK.opU rfl (tb_hT hK _ (by intro x hx; simpa [codeUpd] using hx)) (tb_hS hK _ (by intro x hx; simpa [codeUpd] using hx))
theorem invC_D : invoke L0E ⟨F, alloc⟩ p oD args w zf = invoke L0 ⟨F, alloc⟩ p oD args w zf :=
  invoke_congr_ok hK.opD rfl (tb_hT hK _ (by intro x hx; simpa [codeDel] using hx)) (tb_hS hK _ (by intro x hx; simpa [codeDel] using hx))

end InvC

section InvL
variable {R T oI oU oD : Nat} {F : List FactL} {k0 : Str} {v0 : Int}

theorem invoke_ins (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat) (F : List FactL)
    (hK : TF R T oI oU oD F) (alloc : List Nat)
    (hnk : ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R)
    (hadm : admissible L0 ⟨F, alloc⟩ (litsI oI [.str k, .int d] []) [zf (0, [])] = true) :
    invoke L0E ⟨F, alloc⟩ p oI [.str k, .int d] [] zf =
      .ok ⟨FpOf (codeIns R T) p [.str k, .int d] [] zf F, alloc ++ [zf (0, [])]⟩
        [(0, [], zf (0, []))] [[[.id (zf (0, []))]]] := by
  rw [invC_I hK]; exact C44.Acc2.invoke_ins p k d zf F hK alloc hnk hadm

theorem invoke_upd (p x : Nat) (zf : Nat × List Val → Nat) (F : List FactL) (hK : TF R T oI oU oD F)
    (alloc : List Nat) (d : Int) (hx : x ∈ alloc) (hp : [.id x, .str k0, .int v0] ∈ rows F R) :
    invoke L0E ⟨F, alloc⟩ p oU [.id x, .int d] [] zf =
      .ok ⟨FpOf (codeUpd R T) p [.id x, .int d] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invC_U hK]; exact C44.Acc2.invoke_upd p x zf F hK alloc d hx hp

theorem invoke_del (p x : Nat) (zf : Nat × List Val → Nat) (F : List FactL) (hK : TF R T oI oU oD F)
    (alloc : List Nat) (hx : x ∈ alloc) (hp : [.id x, .str k0, .int v0] ∈ rows F R) :
    invoke L0E ⟨F, alloc⟩ p oD [.id x] [] zf =
      .ok ⟨FpOf (codeDel R T) p [.id x] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invC_D hK]; exact C44.Acc2.invoke_del p x zf F hK alloc hx hp

theorem invoke_upd_absent (p x : Nat) (zf : Nat × List Val → Nat) (F : List FactL) (hK : TF R T oI oU oD F)
    (alloc : List Nat) (d : Int) (hx : x ∈ alloc) (hp : ¬ ∃ k v, [.id x, k, v] ∈ rows F R) :
    invoke L0E ⟨F, alloc⟩ p oU [.id x, .int d] [] zf = .fail absentL := by
  rw [invC_U hK]; exact C44.Acc2.invoke_upd_absent p x zf F hK alloc d hx hp

theorem invoke_del_absent (p x : Nat) (zf : Nat × List Val → Nat) (F : List FactL) (hK : TF R T oI oU oD F)
    (alloc : List Nat) (hx : x ∈ alloc) (hp : ¬ ∃ k v, [.id x, k, v] ∈ rows F R) :
    invoke L0E ⟨F, alloc⟩ p oD [.id x] [] zf = .fail absentL := by
  rw [invC_D hK]; exact C44.Acc2.invoke_del_absent p x zf F hK alloc hx hp

theorem invoke_ins_dup (hK : TF R T oI oU oD F) (alloc : List Nat)
    (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat)
    (hdup : ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R) :
    invoke L0E ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .fail dupL := by
  rw [invC_I hK]; exact C44.Acc2.invoke_ins_dup hK alloc p k d zf hdup

theorem invoke_ins_any (hK : TF R T oI oU oD F) (alloc : List Nat)
    (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat)
    (hnk : ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R) :
    (∃ σ' Z outs, invoke L0E ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .ok σ' Z outs) ∨
      invoke L0E ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .inadmissible := by
  rw [invC_I hK]; exact C44.Acc2.invoke_ins_any hK alloc p k d zf hnk

end InvL

theorem invoke_eq_malformed {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : wellShaped code args w = false) :
    invoke L0E σ p o args w zf = .malformed := by
  unfold invoke; rw [hop]; simp only [h, Bool.not_false, ↓reduceIte]

/-! ## C44's `K_tb` run invariant and conditions, re-run on the corrected machine -/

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

theorem sorted_of {σ : St} (hR : Reachable σ) {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    ∀ t ∈ rows σ.F h, sortsMatch s t = true := by
  intro t ht
  obtain ⟨q, mo, s', h1, h2⟩ := inv_type' hR h t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  exact h2

section Run
variable {R T oI oU oD g1 g2 g3 : Nat}

theorem guard_FTB {c q g : Nat} {κ : Formula} :
    Fact.guard c q g κ ∈ FTB R T oI oU oD g1 g2 g3 →
      (g = SELF ∧ κ = C1 R) ∨ (g = SELF ∧ κ = C2 R) ∨ (g = SELF ∧ κ = cTotF R T) := by
  intro h
  simp only [FTB, List.mem_cons, List.not_mem_nil, or_false, Fact.guard.injEq, reduceCtorEq, false_or] at h
  rcases h with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem grant_FTB {g a b : Nat} {H : List Nat} {k : Kind} {b0 b1 : Nat} {rev : Bool} :
    Fact.grant g a b H k b0 b1 rev ∉ FTB R T oI oU oD g1 g2 g3 := by
  simp only [FTB, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, not_false_eq_true]

abbrev σ0T (R T oI oU oD g1 g2 g3 : Nat) : St := σTB R T oI oU oD g1 g2 g3

theorem relR0 : Fact.rel R pK .frozen [.ident, .str, .int] ∈ (σ0T R T oI oU oD g1 g2 g3).F := by simp only [σTB, FTB, List.mem_cons, true_or, or_true]
theorem relT0 : Fact.rel T pK .frozen [.int] ∈ (σ0T R T oI oU oD g1 g2 g3).F := by simp only [σTB, FTB, List.mem_cons, true_or, or_true]

theorem R_in_C1 : R ∈ scope L0 (C1 R) := by simp [scope, L0, C1, inv1F, at3, Formula.refs, Ref.head]
theorem R_in_C2 : R ∈ scope L0 (C2 R) := by simp [scope, L0, C2, inv2F, at3, Formula.refs, Ref.head]
theorem R_in_cTot : R ∈ scope L0 (cTotF R T) := by simp [scope, L0, cTotF, at1, at3, Formula.refs, Ref.head]

theorem gd_ne (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3]) :
    R ≠ T ∧ oI ≠ oU ∧ oI ≠ oD ∧ oU ≠ oD := by
  have h := hg.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.2.2.1.1, h.2.2.1.2.1, h.2.2.2.1.1⟩

/-- **The run invariant.** -/
theorem tinv (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3]) (hr0 : Reachable (σ0T R T oI oU oD g1 g2 g3)) {σ : St}
    (hs : Steps (σ0T R T oI oU oD g1 g2 g3) σ) :
    Reachable σ ∧ TF R T oI oU oD σ.F ∧
      (∀ o, Fact.seal R o ∈ σ.F → o = oI ∨ o = oU ∨ o = oD) ∧
      (∀ o, Fact.seal T o ∈ σ.F → o = oI ∨ o = oU ∨ o = oD) := by
  have hR := reachable_steps hr0 hs
  obtain ⟨hrR, hsR⟩ := frozen_steps hr0 relR0 hs
  obtain ⟨hrT, hsT⟩ := frozen_steps hr0 relT0 hs
  have hU := inv_uniq hR
  obtain ⟨hRT, _, _, _⟩ := gd_ne hg
  have hg1 : Fact.guard g1 pK SELF (C1 R) ∈ σ.F :=
    guard_persist hr0 relR0 hs (by simp only [σTB, FTB, List.mem_cons, true_or, or_true]) R_in_C1
  have hg2 : Fact.guard g2 pK SELF (C2 R) ∈ σ.F :=
    guard_persist hr0 relR0 hs (by simp only [σTB, FTB, List.mem_cons, true_or, or_true]) R_in_C2
  have hg3 : Fact.guard g3 pK SELF (cTotF R T) ∈ σ.F :=
    guard_persist hr0 relR0 hs (by simp only [σTB, FTB, List.mem_cons, true_or, or_true]) R_in_cTot
  have typR : Typ3 (rows σ.F R) := fun t ht => typ3_of (sorted_of hR hrR t ht)
  have typT : Typ1 (rows σ.F T) := fun t ht => typ1_of (sorted_of hR hrT t ht)
  refine ⟨hR, ⟨hRT, ?_, ?_, ?_, ?_, ?_, ?_, typR, typT, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp only [σTB, FTB, List.mem_cons, true_or, or_true])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp only [σTB, FTB, List.mem_cons, true_or, or_true])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp only [σTB, FTB, List.mem_cons, true_or, or_true])⟩
  · exact ⟨(hsR oI).2 (by simp only [σTB, FTB, List.mem_cons, true_or, or_true]), (hsT oI).2 (by simp only [σTB, FTB, List.mem_cons, true_or, or_true])⟩
  · exact ⟨(hsR oU).2 (by simp only [σTB, FTB, List.mem_cons, true_or, or_true]), (hsT oU).2 (by simp only [σTB, FTB, List.mem_cons, true_or, or_true])⟩
  · exact ⟨(hsR oD).2 (by simp only [σTB, FTB, List.mem_cons, true_or, or_true]), (hsT oD).2 (by simp only [σTB, FTB, List.mem_cons, true_or, or_true])⟩
  · intro c q g κ hm hsc
    have key : ∀ {h a : Nat} {s : List Srt}, Fact.rel h a .frozen s ∈ (σ0T R T oI oU oD g1 g2 g3).F →
        h ∈ scope L0 κ → g = SELF ∧ (κ = C1 R ∨ κ = C2 R ∨ κ = cTotF R T) := by
      intro h a s hrel hh
      rcases frozen_noninterference hr0 hrel hs c q g κ hm hh with ⟨hgs, h0⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩
      · rcases guard_FTB h0 with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact ⟨hgs, Or.inl e⟩
        · exact ⟨hgs, Or.inr (Or.inl e)⟩
        · exact ⟨hgs, Or.inr (Or.inr e)⟩
      · exact absurd h0 grant_FTB
    rcases hsc with h | h
    · exact key relR0 h
    · exact key relT0 h
  · exact eval_inv1F_iff.1 (inv_state_holdsA hR hg1 (stateC_C1 R) (agreeF0_of_safe rfl))
  · exact eval_inv2F_iff.1 (inv_state_holdsA hR hg2 (stateC_C2 R) (agreeF0_of_safe rfl))
  · exact (eval_cTot_iff (S := idS σ.F) typR typT).1 (inv_state_holdsA hR hg3 (stateC_cTot R T) (agreeF0_of_safe rfl))
  · intro o ho
    have := (hsR o).1 ho
    simp [σTB, FTB, hRT] at this
    exact this
  · intro o ho
    have := (hsT o).1 ho
    simp [σTB, FTB, Ne.symm hRT] at this
    exact this

end Run


theorem allA_of_ok {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
  unfold invoke at h; rw [hop] at h
  cases e : (argIdents args w).all (fun i => decide (i ∈ σ.alloc))
  · cases hw : wellShaped code args w <;> cases ht : tooBig code σ.F args w <;> simp [hw, ht, e] at h
  · rfl

theorem user_unchanged {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs} {h : Nat}
    (hso : ∀ o', Fact.seal h o' ∈ σ.F → o' ≠ o) (hI : invoke L0E σ p o args w zf = .ok σ' Z outs) (t : List Val) :
    Fact.user h t ∈ σ'.F ↔ Fact.user h t ∈ σ.F := by
  obtain ⟨code, del, ins, hO⟩ := invoke_ok hI
  refine Classical.byContradiction fun hc => ?_
  have hmem : Fact.user h t ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
    by_cases h1 : Fact.user h t ∈ σ.F
    · have h2 : Fact.user h t ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
      exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
    · have h2 : Fact.user h t ∈ σ'.F := Classical.byContradiction fun h2 =>
        hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
      exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
  have := hO.hsealed _ hmem
  simp only [sealedBy, decide_eq_true_eq] at this
  exact hso o this rfl

/-- Invocations never change `REL` facts. -/
theorem rel_invoke {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs}
    (hI : invoke L0E σ p o args w zf = .ok σ' Z outs) {r q : Nat} {m : Mode} {s : List Srt} :
    Fact.rel r q m s ∈ σ'.F ↔ Fact.rel r q m s ∈ σ.F := by
  obtain ⟨code, del, ins, hO⟩ := invoke_ok hI
  rw [hO.hF, mem_applyΔ]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · have := (hO.ins_user _ h).1; simp [Fact.isUser] at this
  · intro h
    refine Or.inl ⟨h, fun hd => ?_⟩
    have := (hO.del_user _ hd).1; simp [Fact.isUser] at this

/-- **Effect of an admitted invocation** on a state satisfying the run invariant. -/
theorem tb_effect {R T oI oU oD : Nat} {σ σ' : St} (hK : TF R T oI oU oD σ.F)
    (hsR : ∀ o, Fact.seal R o ∈ σ.F → o = oI ∨ o = oU ∨ o = oD)
    (hsT : ∀ o, Fact.seal T o ∈ σ.F → o = oI ∨ o = oU ∨ o = oD)
    (hne : oI ≠ oU ∧ oI ≠ oD ∧ oU ≠ oD)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    (o = oI ∧ ∃ k d, args = [.str k, .int d] ∧ w = [] ∧
        (¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows σ.F R) ∧
        admissible L0 σ (litsI oI [.str k, .int d] []) [zf (0, [])] = true ∧
        σ' = ⟨FpOf (codeIns R T) p [.str k, .int d] [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ ∧
        outs = [[[.id (zf (0, []))]]]) ∨
    (o = oU ∧ ∃ x d k0 v0, args = [.id x, .int d] ∧ w = [] ∧ x ∈ σ.alloc ∧
        [.id x, .str k0, .int v0] ∈ rows σ.F R ∧
        σ' = ⟨FpOf (codeUpd R T) p [.id x, .int d] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = oD ∧ ∃ x k0 v0, args = [.id x] ∧ w = [] ∧ x ∈ σ.alloc ∧
        [.id x, .str k0, .int v0] ∈ rows σ.F R ∧
        σ' = ⟨FpOf (codeDel R T) p [.id x] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o ≠ oI ∧ o ≠ oU ∧ o ≠ oD ∧ (∀ t, Fact.user R t ∈ σ'.F ↔ Fact.user R t ∈ σ.F) ∧
      (∀ t, Fact.user T t ∈ σ'.F ↔ Fact.user T t ∈ σ.F)) := by
  obtain ⟨F, alloc⟩ := σ
  obtain ⟨n12, n13, n23⟩ := hne
  by_cases e1 : o = oI
  · subst e1
    obtain ⟨hsm, rfl⟩ := shape_of rfl (wellShaped_of_okG hK.opI h)
    obtain ⟨k, d, rfl⟩ := args_si hsm
    by_cases hdup : ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R
    · rw [invoke_ins_dup hK alloc p k d zf hdup] at h; cases h
    cases hadm : admissible L0 ⟨F, alloc⟩ (litsI o [.str k, .int d] []) [zf (0, [])]
    · have hi : invoke L0E ⟨F, alloc⟩ p o [.str k, .int d] [] zf = .inadmissible := by
        rw [invC_I hK]
        apply invoke_eq_inadm hK.opI rfl (tooBig_zero rfl F) (by simp [argIdents, Val.ident?])
        · have : eval (gDupF R) (progS F [R, T]) (P0of p [.str k, .int d] []) = true :=
            (eval_gDup_iff P0_args0).2 (by rw [progS_R]; exact hdup)
          simp [firstFail, codeIns, L0, this]
        · rw [zs_ins]; exact hadm
      rw [hi] at h; cases h
    · rw [invoke_ins p k d zf F hK alloc hdup hadm] at h
      injection h with h1 _ h3
      exact Or.inl ⟨rfl, k, d, rfl, rfl, hdup, hadm, h1.symm, h3.symm⟩
  by_cases e2 : o = oU
  · subst e2
    obtain ⟨hsm, rfl⟩ := shape_of rfl (wellShaped_of_okG hK.opU h)
    obtain ⟨x, d, rfl⟩ := args_ii hsm
    have hx : x ∈ alloc := by
      have := allA_of_ok hK.opU h
      simpa [argIdents, Val.ident?] using this
    by_cases hp : ∃ k v, [.id x, k, v] ∈ rows F R
    · obtain ⟨k, v, hm⟩ := hp
      obtain ⟨i, a, b, he⟩ := hK.typR _ hm
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, rfl, _⟩ := he
      rw [invoke_upd p x zf F hK alloc d hx hm] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inl ⟨rfl, x, d, a, b, rfl, rfl, hx, hm, h1.symm, h3.symm⟩)
    · rw [invoke_upd_absent p x zf F hK alloc d hx hp] at h; cases h
  by_cases e3 : o = oD
  · subst e3
    obtain ⟨hsm, rfl⟩ := shape_of rfl (wellShaped_of_okG hK.opD h)
    obtain ⟨x, rfl⟩ := args_i hsm
    have hx : x ∈ alloc := by
      have := allA_of_ok hK.opD h
      simpa [argIdents, Val.ident?] using this
    by_cases hp : ∃ k v, [.id x, k, v] ∈ rows F R
    · obtain ⟨k, v, hm⟩ := hp
      obtain ⟨i, a, b, he⟩ := hK.typR _ hm
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, rfl, _⟩ := he
      rw [invoke_del p x zf F hK alloc hx hm] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inr (Or.inl ⟨rfl, x, a, b, rfl, rfl, hx, hm, h1.symm, h3.symm⟩))
    · rw [invoke_del_absent p x zf F hK alloc hx hp] at h; cases h
  refine Or.inr (Or.inr (Or.inr ⟨e1, e2, e3, user_unchanged (fun o' ho' e => ?_) h,
    user_unchanged (fun o' ho' e => ?_) h⟩))
  · subst e; rcases hsR _ ho' with h | h | h <;> simp_all
  · subst e; rcases hsT _ ho' with h | h | h <;> simp_all


section Rid
variable {R T oI oU oD g1 g2 g3 : Nat}

theorem rid (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3]) (hr0 : Reachable (σ0T R T oI oU oD g1 g2 g3)) {σ : St}
    (hs : Steps (σ0T R T oI oU oD g1 g2 g3) σ) :
    ∀ t ∈ rows σ.F R, ∀ i, Val.id i ∈ t → ∀ q m s, Fact.rel i q m s ∉ σ.F := by
  induction hs with
  | refl => intro t ht; simp [σTB, FTB, rows] at ht
  | @tail σ1 σ2 hs1 st ih =>
    obtain ⟨hR1, hK, hsR, hsT⟩ := tinv hg hr0 hs1
    obtain ⟨_, n12, n13, n23⟩ := gd_ne hg
    cases st with
    | inv p o args w zf Z outs h =>
      have hrel := fun {i q m s} => rel_invoke (r := i) (q := q) (m := m) (s := s) h
      rcases tb_effect hK hsR hsT ⟨n12, n13, n23⟩ h with
        ⟨_, k, d, _, _, _, hadm, he, _⟩ | ⟨_, x, d, k0, v0, _, _, _, hp, he, _⟩ |
        ⟨_, x, k0, v0, _, _, _, hp, he, _⟩ | ⟨_, _, _, hu, _⟩
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        rw [he] at ht
        rcases (rowsR_ins p k d zf σ1.F hK t).1 ht with ht | rfl
        · exact ih t ht i hi q m s hm
        · simp at hi; subst hi
          exact (adm_one hadm).1 ((inv_meta.1 σ1 hR1).1 _ _ _ _ hm).2
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        rw [he] at ht
        rcases (rowsR_upd p x zf σ1.F hK hp d t).1 ht with ⟨ht, _⟩ | rfl
        · exact ih t ht i hi q m s hm
        · simp at hi; rw [hi] at hm
          exact ih _ hp x (by simp) q m s hm
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        rw [he] at ht
        exact ih t ((rowsR_del p x zf σ1.F hK t).1 ht).1 i hi q m s hm
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        exact ih t (mem_rows.2 ((hu t).1 (mem_rows.1 ht))) i hi q m s hm
    | mc p ops M h =>
      intro t ht i hi q m s hm
      have ht1 : t ∈ rows σ1.F R := mem_rows.2 ((meta_rows h R t).1 (mem_rows.1 ht))
      rcases rel_new_meta h hm with h1 | h1
      · exact ih t ht1 i hi q m s h1
      · obtain ⟨_, _, _, _, hadm⟩ := metaCommitR_ok h
        exact ((admissibleMR_iff.1 hadm).1.2 i h1).2.1 (mem_live_row ht1 hi)

end Rid


section Core
variable {R T oI oU oD g1 g2 g3 : Nat} (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3])
  (hr0 : Reachable (σ0T R T oI oU oD g1 g2 g3))
include hg hr0

abbrev R0 (R T oI oU oD g1 g2 g3 : Nat) : St → Prop := fun σ => Steps (σ0T R T oI oU oD g1 g2 g3) σ

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, R0 R T oI oU oD g1 g2 g3 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = none →
      SEq (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ)) ∧
    (∀ o arg, KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, STB.ops o (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) arg (.ok s' ret) ∧
        SEq s' (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') ∧
        (KTB.IsTau (thT R T oI oU oD g1 g2 g3) κ o arg → OutEq ((KTB.decO o).runO outs) ret)) ∧
    (∀ o arg, KTB.IsTau (thT R T oI oU oD g1 g2 g3) κ o arg →
      KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  obtain ⟨hR, hK, hsR, hsT⟩ := tinv hg hr0 hs
  obtain ⟨hRT, d1, d2, d3⟩ := gd_ne hg
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    exact ⟨fun _ => alpha_seq (rows_setEq (meta_rows h R)),
      fun o arg h => (by rw [C44.Acc2.rz_mc] at h; cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    have htau : ∀ o' arg, KTB.IsTau (thT R T oI oU oD g1 g2 g3) (.inv p o args w) o' arg →
        KTB.rz (thT R T oI oU oD g1 g2 g3) σ (.inv p o args w) = some (o', arg) := by
      rintro o' arg ⟨p', w', he⟩
      simp only [Commit.inv.injEq] at he
      obtain ⟨_, ho, ha, _⟩ := he
      subst ha
      rw [C44.Acc2.rz_inv]
      cases o'
      · have ho' : o = oI := ho; rw [ho', if_pos rfl]
      · have ho' : o = oU := ho; rw [ho', if_neg (Ne.symm d1), if_pos rfl]
      · have ho' : o = oD := ho; rw [ho', if_neg (Ne.symm d2), if_neg (Ne.symm d3), if_pos rfl]
    refine ⟨?_, ?_, htau⟩
    · intro hrz
      rcases tb_effect hK hsR hsT ⟨d1, d2, d3⟩ h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨n1, n2, n3, hu, _⟩
      · rw [C44.Acc2.rz_inv] at hrz; simp at hrz
      · rw [C44.Acc2.rz_inv] at hrz; simp [Ne.symm d1] at hrz
      · rw [C44.Acc2.rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d3] at hrz
      · exact alpha_seq (rows_setEq hu)
    · intro o' arg hrz
      rcases tb_effect hK hsR hsT ⟨d1, d2, d3⟩ h with ⟨ho, k, d, rfl, rfl, hnk, hadm, rfl, rfl⟩ |
        ⟨ho, x, d, k0, v0, rfl, rfl, hx, hp, rfl, rfl⟩ | ⟨ho, x, k0, v0, rfl, rfl, hx, hp, rfl, rfl⟩ |
        ⟨n1, n2, n3, _, _⟩
      · subst o; rw [C44.Acc2.rz_inv] at hrz; simp at hrz; obtain ⟨rfl, rfl⟩ := hrz
        have hzn : zf (0, []) ∉ tbEnts (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) := by
          rw [ents_alpha rfl hK.typR]
          rintro ⟨k', v', hm⟩
          exact (adm_one hadm).2 (mem_live_row hm (by simp))
        refine ⟨by simp [argIds, Val.ident?], _, .val (.id (zf (0, []))),
          ⟨.str k, .int d, rfl, Or.inr ⟨(nodup_srt hK.typR).1 hnk, _, _, hzn, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · exact rowsR_ins p k d zf σ.F hK t
        · rw [alphaO _ hr, alphaO _ hr]; exact SetEq.refl _
      · subst o; rw [C44.Acc2.rz_inv] at hrz; simp [Ne.symm d1] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simpa [argIds, Val.ident?] using hx, _, .unit,
          ⟨.id x, .int d, rfl, Or.inr ⟨⟨_, _, hp⟩, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · show t ∈ rows _ R ↔ _
          rw [rowsR_upd p x zf σ.F hK hp d t]
          apply or_congr Iff.rfl
          constructor
          · rintro rfl; exact ⟨_, _, hp, rfl⟩
          · rintro ⟨k, v, hm, rfl⟩
            have := (head_x_iff x σ.F hK hp hm).1 rfl
            simp only [List.cons.injEq] at this
            rw [this.2.1]
        · rw [alphaO _ hr, alphaO _ hr]; exact SetEq.refl _
      · subst o; rw [C44.Acc2.rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d3] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simpa [argIds, Val.ident?] using hx, _, .unit,
          ⟨.id x, rfl, Or.inr ⟨⟨_, _, hp⟩, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · exact rowsR_del p x zf σ.F hK t
        · rw [alphaO _ hr, alphaO _ hr]; exact SetEq.refl _
      · rw [C44.Acc2.rz_inv] at hrz; simp [n1, n2, n3] at hrz

/-- **A5** from A2 (`ents` is `SEq`-invariant). -/
theorem a5_core : ∀ σ, R0 R T oI oU oD g1 g2 g3 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    ∀ x ∈ STB.ents (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ'), x ∉ STB.ents (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) →
      ∃ o arg s' ret, KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = some (o, arg) ∧
        STB.ops o (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) arg (.ok s' ret) ∧
        SEq s' (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') ∧ x ∈ STB.ents s' := by
  intro σ hs κ σ' outs hκ x hx hn
  obtain ⟨h1, h2, _⟩ := a2_core hg hr0 σ hs κ σ' outs hκ
  cases hrz : KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ with
  | none => exact absurd ((ents_seq (h1 hrz)).1 hx) hn
  | some oa =>
    obtain ⟨o, arg⟩ := oa
    obtain ⟨_, s', ret, hop, hseq, _⟩ := h2 o arg hrz
    exact ⟨o, arg, s', ret, rfl, hop, hseq, (ents_seq hseq).2 hx⟩

variable {reach : St → Prop} (hR : ∀ σ, reach σ → R0 R T oI oU oD g1 g2 g3 σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3L KTB L0E (thT R T oI oU oD g1 g2 g3) .strict reach := by
  intro σ hs o arg hsort hids
  obtain ⟨_, hK, _, _⟩ := tinv hg hr0 (hR σ hs)
  obtain ⟨F, alloc⟩ := σ
  rw [show KTB.WK (thT R T oI oU oD g1 g2 g3) ⟨F, alloc⟩ o arg = [] from rfl, show KTB.inp o arg = arg from rfl]
  have hmal : ∀ {code : Code Formula Query} {o' : Nat}, findOp F o' = some code → code.Wsig = [] →
      ∀ p x w zf, invoke L0E ⟨F, alloc⟩ p o' arg (x :: w) zf = .malformed :=
    fun hop hW p x w zf => invoke_eq_malformed (σ := ⟨F, alloc⟩) hop (ws_false hW)
  cases o with
  | insert =>
    obtain ⟨k, d, rfl⟩ := args_si hsort
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨k', d', he, h⟩ := hok
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨hnk, _⟩
      · cases h
      rcases invoke_ins_any hK alloc p k d zf ((nodup_srt hK.typR).2 hnk) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨k', d', he, h⟩ := hf
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨hdup, hl⟩ | ⟨_, _, _, _, h, _⟩
      · cases hl
        have hdup' : ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R :=
          Classical.byContradiction fun hc => (nodup_srt hK.typR).1 hc hdup
        have hf : ∀ p zf, invoke L0E ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .fail dupL :=
          fun p zf => invoke_ins_dup hK alloc p k d zf hdup'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons x w => exact Or.inr (Or.inr (hmal hK.opI rfl p x w zf))
      · cases h
  | update =>
    obtain ⟨x, d, rfl⟩ := args_ii hsort
    have hx : x ∈ alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', d', he, h⟩ := hok
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨⟨k, v, hm⟩, _⟩
      · cases h
      obtain ⟨i, a, b, e⟩ := hK.typR _ hm
      simp only [List.cons.injEq] at e; obtain ⟨_, rfl, rfl, _⟩ := e
      exact Or.inl ⟨_, _, _, invoke_upd p x zf F hK alloc d hx hm⟩
    · obtain ⟨x', d', he, h⟩ := hf
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf : ∀ p zf, invoke L0E ⟨F, alloc⟩ p oU [.id x, .int d] [] zf = .fail absentL :=
          fun p zf => invoke_upd_absent p x zf F hK alloc d hx habs
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opU rfl p y w zf))
      · cases h
  | delete =>
    obtain ⟨x, rfl⟩ := args_i hsort
    have hx : x ∈ alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', he, h⟩ := hok
      simp only [List.cons.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨⟨k, v, hm⟩, _⟩
      · cases h
      obtain ⟨i, a, b, e⟩ := hK.typR _ hm
      simp only [List.cons.injEq] at e; obtain ⟨_, rfl, rfl, _⟩ := e
      exact Or.inl ⟨_, _, _, invoke_del p x zf F hK alloc hx hm⟩
    · obtain ⟨x', he, h⟩ := hf
      simp only [List.cons.injEq, and_true] at he; subst he
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf : ∀ p zf, invoke L0E ⟨F, alloc⟩ p oD [.id x] [] zf = .fail absentL :=
          fun p zf => invoke_del_absent p x zf F hK alloc hx habs
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opD rfl p y w zf))
      · cases h

/-- **A4** (`lookup`, `total`). -/
theorem a4_core : A4 KTB (thT R T oI oU oD g1 g2 g3) reach := by
  intro σ hs q arg hsort hids
  obtain ⟨_, hK, _, _⟩ := tinv hg hr0 (hR σ hs)
  cases q with
  | lookup =>
    have : ∃ k : Str, arg = [.str k] := by
      match arg, hsort with
      | [a], h =>
        simp [STB, sortsMatch] at h
        obtain ⟨k, rfl⟩ := srt_str h
        exact ⟨k, rfl⟩
      | [], h => simp [STB, sortsMatch] at h
      | _ :: _ :: _, h => simp [STB, sortsMatch] at h
    obtain ⟨k, rfl⟩ := this
    rw [show Query.ren (KTB.inst (thT R T oI oU oD g1 g2 g3)) (KTB.Q .lookup) = qLookup R from rfl, C44.Acc2.VK_eq]
    show SetEq (dedup _) (tbLookup (.str k) (rows σ.F R))
    intro t
    rw [mem_dedup, tbLookup, mem_dedup, mem_qLookup (k := k) rfl, List.mem_filterMap]
    constructor
    · rintro ⟨r, v, _, _, hm, rfl⟩
      refine ⟨[r, .str k, v], by simpa [progS] using hm, by simp⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨i, a, b, rfl⟩ := hK.typR u hu
      simp only at he
      split at he
      · rename_i hak
        cases he
        refine ⟨.id i, .int b, rfl, rfl, ?_, rfl⟩
        rw [← hak]; simpa [progS] using hu
      · cases he
  | total =>
    have harg : arg = [] := by
      cases arg with
      | nil => rfl
      | cons a l => simp [STB, sortsMatch] at hsort
    subst harg
    rw [show Query.ren (KTB.inst (thT R T oI oU oD g1 g2 g3)) (KTB.Q .total) = qTotal T from rfl, C44.Acc2.VK_eq]
    have hmem : ∀ t, t ∈ evalQ (qTotal T) (progS σ.F [R, T]) (obsParams (KTB.inpQ .total [])) ↔
        t = [.int (sumSet vOf (rows σ.F R))] := by
      intro t
      rw [mem_qTotal, progS_T]
      constructor
      · rintro ⟨z, hz, rfl⟩; rw [(totOr0_iff hK.typT hK.tot z).1 hz]
      · rintro rfl; exact ⟨_, (totOr0_iff hK.typT hK.tot _).2 rfl, rfl⟩
    show OutEq (Dec.runQ .single (evalQ (qTotal T) (progS σ.F [R, T]) (obsParams (KTB.inpQ .total []))))
      (.val (.int (sumSet vOf (rows σ.F R))))
    simp only [Dec.runQ, Dec.run, dedup_single hmem, DV.toOut]
    rfl

/-- **A1** (i)–(iv). -/
theorem a1_core : A1 KTB (thT R T oI oU oD g1 g2 g3) genesis reach where
  local_ := by
    intro σ σ' h r
    by_cases h0 : r = ROW
    · subst h0; exact h R (by simp [C44.Acc2.VK_eq])
    · rw [alphaO _ h0, alphaO _ h0]; exact SetEq.refl _
  defined := by
    intro σ hs
    obtain ⟨_, hK, _, _⟩ := tinv hg hr0 (hR σ hs)
    refine ⟨fun r hr => alphaO σ (by simpa [STB] using hr), fun r hr t ht => ?_, fun I hI => ?_⟩
    · have hr' : r = ROW := by simpa [STB] using hr
      subst hr'
      obtain ⟨i, a, b, rfl⟩ := hK.typR t ht
      rfl
    · simp only [STB, List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl
      · exact eval_inv1F_iff.2 hK.fn
      · exact eval_inv2F_iff.2 hK.key
  equiv := by
    intro π hP hfix σ r
    show SetEq (if r = ROW then rows (σ.F.map (Fact.ren π)) (π R) else [])
      (renLL π (if r = ROW then rows σ.F R else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · exact SetEq.refl _
  ents := by
    intro σ hs e he
    have hst := hR σ hs
    obtain ⟨_, hK, _, _⟩ := tinv hg hr0 hst
    obtain ⟨k, v, hm⟩ := (ents_alpha rfl hK.typR).1 he
    refine ⟨⟨R, by simp [C44.Acc2.VK_eq], _, hm, by simp⟩, ?_⟩
    cases hr : relOf σ.F e with
    | none => rfl
    | some x => exact absurd (relOf_mem hr) (rid hg hr0 hst _ hm e (by simp) _ _ _)

/-- **T1** (`η(Row) = Row`, entity column `(Row, 0)`). -/
theorem t1_core : T1 KTB (thT R T oI oU oD g1 g2 g3) reach where
  inj := by rw [C44.Acc2.VS_eq]; simp
  sub := by rw [C44.Acc2.VS_eq, C44.Acc2.VK_eq]; intro h hh; simp at hh; simp [hh]
  rel := by
    intro σ _ r hr
    have hr' : r = ROW := by simpa [STB] using hr
    subst hr'
    exact SetEq.refl _
  ent := by
    intro E j h
    simp only [KTB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [STB], fun σ _ x => mem_tbEnts⟩
  entNeeded := fun _ => rfl

end Core


/-! ## MC-T23 on the corrected machine -/

theorem instantiateL_KTB_eq {A : Allocator} (hA : AdmAlloc A) :
    instantiateL L0E (metaCommitRL L0E) genesis KTB A = instantiateL L0 (metaCommitRL L0) genesis KTB A := by
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hM, -⟩ := script_runTB (hA.1 genesis pK scriptTB)
  unfold instantiateL
  apply runScriptL_mc1 C44.Acc2.slots_ok C44.Acc2.script_ren
  rw [hM]
  exact metaCommitRL_congr (resolve_scriptTB R T oI oU oD g1 g2 g3) (ktb_tcAgree R T oI oU oD g1 g2 g3).1

theorem tb_r0 {R T oI oU oD g1 g2 g3 : Nat}
    (hrun : P2.metaCommitR genesis pK scriptTB [R, T, oI, oU, oD, g1, g2, g3] =
      .ok (σTB R T oI oU oD g1 g2 g3) [R, T, oI, oU, oD, g1, g2, g3]) :
    Reachable (σTB R T oI oU oD g1 g2 g3) := by
  refine Steps.single (.mc pK scriptTB [R, T, oI, oU, oD, g1, g2, g3] ?_)
  show metaCommitRL L0E genesis pK scriptTB [R, T, oI, oU, oD, g1, g2, g3] = _
  rw [metaCommitRL_congr (resolve_scriptTB R T oI oU oD g1 g2 g3) (ktb_tcAgree R T oI oU oD g1 g2 g3).1,
    Quintessence.C49.metaCommitRL_L0, Quintessence.C45.metaCommitR5_eq, hrun]
  simp only [Quintessence.C45.liftIdxR, resolve_scriptTB, Quintessence.C45.liftIdx]

/-- **MC-T23 on the corrected machine** (`AccRE`): `S_TB` is accommodated by `K_tb`; frozen,
transparent, strict, Γ = σ_g, every admissible allocator. -/
theorem acc_tbRE : AccRE .frozen .transparent .strict genesis STB := by
  refine ⟨KTB, fun A hA => ?_⟩
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, hrun, hI⟩ := instantiate_KTB hA
  have hI' : instantiateL L0E (metaCommitRL L0E) genesis KTB A =
      some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3) := by
    rw [instantiateL_KTB_eq hA, Quintessence.C49.instantiateL_L0]
    show instantiate Quintessence.C45.mrun5 genesis KTB A = _
    rw [Quintessence.C45.instantiate_mrun5]; exact hI
  have hr0 : Reachable (σTB R T oI oU oD g1 g2 g3) := tb_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KTB.pK (KTB.VKθ (thT R T oI oU oD g1 g2 g3))
      (σTB R T oI oU oD g1 g2 g3) σ → R0 R T oI oU oD g1 g2 g3 σ := fun σ h => steps_of_kreach h
  refine ⟨thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3, hI', a0_tb hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4L_of_a4 ((ktb_tcAgree R T oI oU oD g1 g2 g3).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_tb⟩, (by intro h; cases h), lam_tb⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C412.E.Acc2
