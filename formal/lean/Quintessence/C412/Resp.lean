import Quintessence.C412.Gen
import Quintessence.C411.EquivC
import Quintessence.C411.ThGRenC
import Quintessence.C411.AllocHist
import Quintessence.C45.Responses
import Quintessence.C45.Acc.SlotAlpha
import Quintessence.C45.Acc.Observer

/-!
# C-4.12: MC-T28 (released responses) on the corrected machine (`invoke L0C`, `metaCommitRL L0C`)

Status: **Machine-checked.**

C45's `Responses.lean`, `Acc/SlotAlpha.lean` (meta half) and `Acc/Observer.lean` re-run over the
corrected machine. The logic enters through `C411.Dep.invoke_core`, `C411.Dep.invoke_renC` (exact
`L0C` invocation equivariance), `C411.ThGC.metaCommit_renC`, `C411.Dep.evalQC_ren`; everything
else is C43/C45's logic-free material.

* `mintRenamingC` — MC-T2b(a) for `invoke L0C` (equal results), used by the relabelling;
* `invoke_label_genericC`, `invoke_fail_label_boundC`;
* **`resp_idents_allocC`** (MC-T28(a), invocations, `C410.Reachable`),
  **`resp_idents_alloc_metaC`** (meta-commits, every state);
* **`fail_label_choice_indepC`** (MC-T28(b), invocations, `Gen ⊆ Alloc`);
* `metaCommitRL_renC`, `mintRenamingRC`, **`fail_label_choice_indep_metaC`** (MC-T28(b), meta);
* **`obs_idents_allocC`**, `obs_idents_alloc_stC` (MC-T28(a) observer clause, repaired, `evalQC`);
* vectors `Cex.install_label_indicesC`, `Cex.s1_no_remintC` (MC-T28(c)) and
  `Cex.observer_repaired_instanceC`, `Cex.fail_meta_instanceC` (non-vacuity).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C412.Resp

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  minted_once_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48
open Quintessence.C45 (le_foldr_max exists_fresh valIds_ren lrel_seteq_mem head_mem_idents op_idents_live
  permOf permOf_fix permOf_perm permOf_map ren_fail_fix resEquiv_fail resEquiv_fail' ren_isFail
  resEquiv_fail_symm resEquiv_fail_trans respOf respOfI Resp MResp valIds)
open Quintessence.C45.Acc (MRes.ren5 ren5_fail ren5_isFail permOf_onto)
open Quintessence.C410 (Reachable Steps)

/-! ## MC-T2b(a) for `invoke L0C` -/

theorem mint_requests_fixedC {ζ : Nat → Nat} (hζ : PermFixGen ζ) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} (hL : ∀ i ∈ live L0 σ.F, ζ i = i) (hai : ∀ i ∈ argIdents args w, ζ i = i)
    {code : Code Formula Query} (hc : findOp σ.F o = some code) :
    ∀ e ∈ C411.Dep.Tof code p args w σ.F, Tg ζ e = e := by
  have hT := C411.Dep.Tof_renC hζ.1 code p args w σ.F
  rw [code_fix_of_findOp hc hL, args_fix hai, wren_fix hai, facts_fix hL] at hT
  exact map_eq_self_of hT.symm

/-- **MC-T2b(a), invocations, on `L0C`**: the two results are equal. -/
theorem mintRenamingC (ζ : Nat → Nat) (hP : PermFixGen ζ) (σ : StL) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) (hzf : ∀ e, zf' e = ζ (zf e)) :
    invoke L0C σ p o args w zf' = Res.ren ζ (invoke L0C σ p o args w zf) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ code, findOp σ.F o = some code → ∀ e ∈ C411.Dep.Tof code p args w σ.F,
      zf' (Tg ζ e) = ζ (zf e) := by
    intro code hc e he
    rw [mint_requests_fixedC hP hL hai hc e he, hzf]
  have h := C411.Dep.invoke_renC hP.1 hP.2.2 σ p o args w zf zf' hz
  rw [state_fix hA, ho, args_fix hai, wren_fix hai] at h
  exact h

/-! ## Direct bounds -/

theorem HOf_liveC {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) :
    ∀ x ∈ C411.Dep.HOf code p o args w zf σ.F, x ∈ live L0 σ.F := by
  intro x hx
  unfold C411.Dep.HOf at hx
  obtain ⟨hx, _⟩ := List.mem_filter.1 (mem_dedup.1 hx)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 hf with hf | hf
  · exact List.mem_flatMap.2 ⟨f, (List.mem_filter.1 hf).1, head_mem_idents f⟩
  · obtain ⟨hf1, hf2⟩ := List.mem_filter.1 hf
    unfold C411.Dep.FpOf at hf1
    rcases mem_applyΔ.1 hf1 with ⟨h1, _⟩ | h1
    · exact absurd h1 (by simpa using hf2)
    · unfold C411.Dep.insOf at h1
      obtain ⟨e, _, hw, _, vs, _, rfl⟩ := mem_deltaFacts.1 h1
      exact (op_idents_live hop).2 _ hw

theorem vetoB_subL {L : Logic Formula Query} {F F' dm dp : List FactL} {p o c : Nat}
    (h : c ∈ vetoB L F F' dm dp p o) : ∃ q g κ, Fact.guard c q g κ ∈ F := by
  unfold vetoB at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_dedup.1 h)
  obtain ⟨q, hq, _⟩ := mem_trig.1 (List.mem_filter.1 he).1
  exact ⟨q, _, _, hq⟩

theorem vetoV_subL {L : Logic Formula Query} {F F' dm dp : List FactL} {p o c : Nat}
    (h : c ∈ vetoV L F F' dm dp p o) : ∃ q g κ, Fact.guard c q g κ ∈ F := by
  unfold vetoV at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_dedup.1 h)
  obtain ⟨q, hq, _⟩ := mem_trig.1 (List.mem_filter.1 he).1
  exact ⟨q, _, _, hq⟩

theorem veto_liveL {L : Logic Formula Query} {F F' dm dp : List FactL} {p o c : Nat}
    (h : c ∈ vetoB L F F' dm dp p o ∨ c ∈ vetoV L F F' dm dp p o) : c ∈ live L0 F := by
  obtain ⟨q, g, κ, hm⟩ : ∃ q g κ, Fact.guard c q g κ ∈ F := by
    rcases h with h | h
    · exact vetoB_subL h
    · exact vetoV_subL h
  exact List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩

theorem IOf_not_zsC {σ : St} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} :
    ∀ x ∈ C411.Dep.IOf code p args w zf σ.F, x ∉ C411.Dep.zsOf code p args w zf σ.F := by
  intro x hx
  unfold C411.Dep.IOf at hx
  have := (List.mem_filter.1 (mem_dedup.1 hx)).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-! ## Genericity -/

/-- **`invoke_label_generic` on `L0C`.** -/
theorem invoke_label_genericC (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (code : Code Formula Query) (hop : findOp σ.F o = some code) :
    ∀ x ∈ (respOfI (invoke L0C σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w ++ C411.Dep.zsOf code p args w zf σ.F := by
  intro x hx
  refine Classical.byContradiction (fun hxA => ?_)
  generalize hr : invoke L0C σ p o args w zf = r at hx
  generalize hA : genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w ++
    C411.Dep.zsOf code p args w zf σ.F = A at hxA
  obtain ⟨y, hy⟩ := exists_fresh (A ++ (respOfI r).idents ++ [x])
  have hyA : y ∉ A := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyr : y ∉ (respOfI r).idents := fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
  have hxg : x ∉ genesisIds := fun h => hxA (by rw [← hA]; simp [h])
  have hyg : y ∉ genesisIds := fun h => hyA (by rw [← hA]; simp [h])
  have hfixA : ∀ i ∈ A, swapF x y i = i := by
    intro i hi
    have h1 : i ≠ x := fun e => hxA (e ▸ hi)
    have h2 : i ≠ y := fun e => hyA (e ▸ hi)
    simp [swapF, h1, h2]
  have hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, swapF x y i = i := by
    intro i hi; apply hfixA; rw [← hA]; simp only [List.mem_append] at hi ⊢
    rcases hi with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
  have hm0 := mintRenamingC (swapF x y) (swapF_perm hxg hyg) σ p o args w zf (fun e => swapF x y (zf e))
    hfix (fun e => rfl)
  have hm : ResEquiv (invoke L0C σ p o args w (fun e => swapF x y (zf e)))
      (Res.ren (swapF x y) (invoke L0C σ p o args w zf)) := by rw [hm0]; exact ResEquiv.refl _
  have hc : invoke L0C σ p o args w (fun e => swapF x y (zf e)) = r := by
    rw [← hr]; refine C411.Hist.invoke_zf_congrC hop (fun e he => ?_)
    apply hfixA
    rw [← hA]
    refine List.mem_append_right _ ?_
    rw [C411.Hist.zsOf_eqC]; exact List.mem_map.2 ⟨e, he, rfl⟩
  rw [hc, hr] at hm
  simp only [Res.ren, ResEquiv] at hm
  have hxy : swapF x y x = y := by simp [swapF]
  apply hyr
  cases r with
  | ok σ' Z outs =>
    obtain ⟨_, _, hZ, ho⟩ := hm
    simp only [respOfI, Resp.idents, List.mem_append, List.mem_flatMap] at hx ⊢
    rcases hx with ⟨e, he, hxe⟩ | ⟨R, hR, vs, hvs, hxv⟩
    · have he' := (hZ _).2 (List.mem_map.2 ⟨e, he, rfl⟩)
      refine Or.inl ⟨_, he', ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hxe ⊢
      rcases hxe with h | h
      · have := valIds_ren (ζ := swapF x y) h; rw [hxy] at this; exact Or.inl this
      · exact Or.inr (by rw [← h, hxy])
    · have hR' := (lrel_seteq_mem ho R hR _).2 (List.mem_map.2 ⟨vs, hvs, rfl⟩)
      have := valIds_ren (ζ := swapF x y) hxv; rw [hxy] at this
      exact Or.inr ⟨R, hR, _, hR', this⟩
  | sealed H =>
    simp only [respOfI, Resp.idents] at hx ⊢
    exact (hm _).2 (List.mem_map.2 ⟨x, hx, hxy⟩)
  | dead I =>
    simp only [respOfI, Resp.idents] at hx ⊢
    exact (hm _).2 (List.mem_map.2 ⟨x, hx, hxy⟩)
  | veto B V =>
    obtain ⟨hB, hV⟩ := hm
    simp only [respOfI, Resp.idents, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl ((hB _).2 (List.mem_map.2 ⟨x, h, hxy⟩))
    · exact Or.inr ((hV _).2 (List.mem_map.2 ⟨x, h, hxy⟩))
  | _ => simp [respOfI, Resp.idents] at hx

/-- Failure labels in every state, on `L0C`. -/
theorem invoke_fail_label_boundC (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (hf : (respOfI (invoke L0C σ p o args w zf)).isFail = true) :
    ∀ x ∈ (respOfI (invoke L0C σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
  intro x hx
  cases hop : findOp σ.F o with
  | none =>
    have : invoke L0C σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    rw [this] at hx; simp [respOfI, Resp.idents] at hx
  | some code =>
    have hg := invoke_label_genericC σ p o args w zf code hop x hx
    have hcore := C411.Dep.invoke_core code p o args w zf σ hop
    cases hr : invoke L0C σ p o args w zf with
    | ok => rw [hr] at hf; simp [respOfI, Resp.isFail] at hf
    | sealed H =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      rw [C45.core9_sealed hcore.symm] at hx
      simp only [List.mem_append]; exact Or.inl (Or.inr (HOf_liveC hop x hx))
    | veto B V =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      obtain ⟨rfl, rfl⟩ := C45.core9_veto hcore.symm
      simp only [List.mem_append]
      exact Or.inl (Or.inr (veto_liveL (List.mem_append.1 hx)))
    | dead I =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      have hI := C45.core9_dead hcore.symm
      have hz := IOf_not_zsC (σ := σ) x (hI ▸ hx)
      rcases List.mem_append.1 hg with h | h
      · exact h
      · exact absurd h hz
    | _ => rw [hr] at hx; simp [respOfI, Resp.idents] at hx

/-! ## MC-T28(a) -/

/-- **MC-T28(a), invocations, on the corrected machine.** -/
theorem resp_idents_allocC {σ : St} (hR : Reachable σ) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    (∀ x ∈ (respOfI (invoke L0C σ p o args w zf)).idents,
      (respOfI (invoke L0C σ p o args w zf)).isFail = true → x ∈ σ.alloc) ∧
    (∀ σ' Z outs, invoke L0C σ p o args w zf = .ok σ' Z outs →
      ∀ x ∈ (respOfI (invoke L0C σ p o args w zf)).idents, x ∈ σ'.alloc) := by
  have hG := Quintessence.C410.good_of_reach hR
  cases hop : findOp σ.F o with
  | none =>
    have : invoke L0C σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    rw [this]; exact ⟨fun x hx => by simp [respOfI, Resp.idents] at hx, fun _ _ _ h => by cases h⟩
  | some code =>
    have hcore := C411.Dep.invoke_core code p o args w zf σ hop
    have hbase : ∀ x ∈ (respOfI (invoke L0C σ p o args w zf)).idents,
        x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w → x ∈ σ.alloc := by
      intro x hx hxA
      have hall : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
        rw [hcore] at hx; exact C45.core9_allA (List.ne_nil_of_mem hx)
      simp only [List.mem_append] at hxA
      rcases hxA with ((h | h) | h) | h
      · exact hG.gen x h
      · exact h
      · exact Quintessence.C410.inv_id hR x h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Quintessence.C410.inv_id hR _ (op_idents_live hop).1
        · simpa using List.all_eq_true.1 hall x h
    refine ⟨fun x hx hf => hbase x hx (invoke_fail_label_boundC σ p o args w zf hf x hx), ?_⟩
    intro σ' Z outs hok x hx
    have hg := invoke_label_genericC σ p o args w zf code hop x hx
    have hal := (C45.core9_ok (hok ▸ hcore).symm).1
    rw [hal]
    rcases List.mem_append.1 hg with h | h
    · exact List.mem_append_left _ (hbase x hx h)
    · exact List.mem_append_right _ h

/-- **MC-T28(a), meta-commits, on the corrected machine**: failure labels carry no Ident; an
`ok(M)` response's Idents are in `Alloc_σ′`. Every state. -/
theorem resp_idents_alloc_metaC (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    (∀ x ∈ (respOf (Quintessence.C410.metaCommitR σ p ops M)).idents,
      (respOf (Quintessence.C410.metaCommitR σ p ops M)).isFail = true → False) ∧
    (∀ σ' M', Quintessence.C410.metaCommitR σ p ops M = .ok σ' M' →
      ∀ x ∈ (respOf (Quintessence.C410.metaCommitR σ p ops M)).idents, x ∈ σ'.alloc) := by
  refine ⟨fun x hx hf => ?_, fun σ' M' h x hx => ?_⟩
  · cases hr : Quintessence.C410.metaCommitR σ p ops M <;> rw [hr] at hx hf <;>
      simp [respOf, MResp.idents, MResp.isFail] at hx hf
  · rw [h] at hx
    exact ((C411.Persist.minted_once_metaC h).2 x hx).2

/-! ## MC-T28(b), invocations -/

/-- The choice is admissible (FS-0) for a corrected-machine invocation. -/
def AdmChoiceC (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) : Prop :=
  ∀ code, findOp σ.F o = some code →
    admissible L0C σ (litsI o args w) (C411.Dep.zsOf code p args w zf σ.F) = true

theorem admissible_iffC {σ : St} {ls zs : List Nat} :
    admissible L0C σ ls zs = true ↔ zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc ∧ z ∉ live L0 σ.F ∧ z ∉ ls := by
  rw [admissible_iff, Quintessence.C410.live_L0C]

theorem relabelC {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    {zf g : Nat × List Val → Nat}
    (hadm : admissible L0C σ (litsI o args w) (C411.Dep.zsOf code p args w zf σ.F) = true)
    (hgN : ((C411.Dep.Tof code p args w σ.F).map g).Nodup)
    (hgA : ∀ e ∈ C411.Dep.Tof code p args w σ.F, g e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w)
    (hgz : ∀ e ∈ C411.Dep.Tof code p args w σ.F, ∀ e' ∈ C411.Dep.Tof code p args w σ.F, zf e ≠ g e')
    (hf : (respOfI (invoke L0C σ p o args w zf)).isFail = true) :
    ResEquiv (invoke L0C σ p o args w g) (invoke L0C σ p o args w zf) := by
  let T := C411.Dep.Tof code p args w σ.F
  obtain ⟨hN, hA⟩ := admissible_iffC.1 hadm
  rw [C411.Hist.zsOf_eqC] at hN hA
  have hzA : ∀ e ∈ T, zf e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
    intro e he h
    obtain ⟨h1, h2, h3⟩ := hA _ (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only [List.mem_append] at h
    rcases h with (h | h) | h <;> contradiction
  let ζ := permOf (T.map zf) (T.map g)
  have hP : PermFixGen ζ := permOf_perm _ _
    (fun a ha h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact hzA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
    (fun b hb h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact hgA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
  have hfixA : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i := by
    intro i hi
    refine permOf_fix _ _ _ (fun h => ?_) (fun h => ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hzA e he hi
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hgA e he hi
  have hm := mintRenamingC ζ hP σ p o args w zf (fun e => ζ (zf e)) hfixA (fun _ => rfl)
  have hc : invoke L0C σ p o args w (fun e => ζ (zf e)) = invoke L0C σ p o args w g :=
    C411.Hist.invoke_zf_congrC hop (fun e he => permOf_map T zf g hN hgN hgz e he)
  rw [hc, ren_fail_fix hf (fun x hx => hfixA x ?_)] at hm
  · rw [hm]; exact ResEquiv.refl _
  · have := invoke_fail_label_boundC σ p o args w zf hf x hx
    simp only [List.mem_append] at this ⊢
    rcases this with ((h | h) | h) | h
    · exact Or.inl (Or.inl (hGA _ h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **MC-T28(b), invocations, on the corrected machine.** For every state with `Gen ⊆ Alloc` and two
admissible choices: if the first gives a failure, the second gives the same failure (`ResEquiv`). -/
theorem fail_label_choice_indepC {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p o : Nat)
    (args : List Val) (w : List (Nat × List Val)) {zf zf' : Nat × List Val → Nat}
    (h1 : AdmChoiceC σ p o args w zf) (h2 : AdmChoiceC σ p o args w zf')
    (hf : (respOfI (invoke L0C σ p o args w zf)).isFail = true) :
    ResEquiv (invoke L0C σ p o args w zf') (invoke L0C σ p o args w zf) := by
  cases hop : findOp σ.F o with
  | none =>
    have e1 : invoke L0C σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    have e2 : invoke L0C σ p o args w zf' = .unknown := by unfold invoke; rw [hop]
    rw [e1, e2]; trivial
  | some code =>
    let T := C411.Dep.Tof code p args w σ.F
    have hT : T.Nodup := by
      have := (admissible_iffC.1 (h1 code hop)).1
      rw [C411.Hist.zsOf_eqC] at this
      exact (List.pairwise_map.1 this).imp (fun h e => h (by rw [e]))
    let B := σ.alloc ++ live L0 σ.F ++ litsI o args w ++ T.map zf ++ T.map zf'
    let N0 := B.foldr max 0 + 1
    have hB : ∀ a ∈ B, a < N0 := fun a ha => by
      have := le_foldr_max B a ha; simp only [N0]; omega
    let g : Nat × List Val → Nat := fun e => N0 + T.idxOf e
    have hgN : (T.map g).Nodup := nodup_map_idxOf N0 hT
    have hgB : ∀ e ∈ T, g e ∉ B := fun e _ h => by have := hB _ h; simp only [g] at this; omega
    have hgA : ∀ e ∈ T, g e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w :=
      fun e he h => hgB e he (List.mem_append_left _ (List.mem_append_left _ h))
    have hgz : ∀ (z : Nat × List Val → Nat), (∀ e ∈ T, z e ∈ B) → ∀ e ∈ T, ∀ e' ∈ T, z e ≠ g e' :=
      fun z hz e he e' he' h => hgB e' he' (h ▸ hz e he)
    have r1 := relabelC hGA hop (h1 code hop) hgN hgA
      (hgz zf (fun e he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))) hf
    have hf' : (respOfI (invoke L0C σ p o args w zf')).isFail = true := by
      have hfg := resEquiv_fail r1 hf
      let ζ := permOf (T.map zf') (T.map g)
      refine Classical.byContradiction (fun hn => ?_)
      have hok : (respOfI (invoke L0C σ p o args w zf')).isFail = false := by simpa using hn
      obtain ⟨hN', hA'⟩ := admissible_iffC.1 (h2 code hop)
      rw [C411.Hist.zsOf_eqC] at hN' hA'
      have hzA : ∀ e ∈ T, zf' e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
        intro e he h
        obtain ⟨a1, a2, a3⟩ := hA' _ (List.mem_map.2 ⟨e, he, rfl⟩)
        simp only [List.mem_append] at h
        rcases h with (h | h) | h <;> contradiction
      have hP : PermFixGen ζ := permOf_perm _ _
        (fun a ha h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
          exact hzA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
        (fun b hb h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          exact hgA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
      have hfixA : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i := by
        intro i hi
        refine permOf_fix _ _ _ (fun h => ?_) (fun h => ?_)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hzA e he hi
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hgA e he hi
      have hm := mintRenamingC ζ hP σ p o args w zf' (fun e => ζ (zf' e)) hfixA (fun _ => rfl)
      rw [C411.Hist.invoke_zf_congrC hop (fun e he => permOf_map T zf' g hN' hgN
        (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) e he)] at hm
      have := resEquiv_fail' (by rw [hm]; exact ResEquiv.refl _ : ResEquiv (invoke L0C σ p o args w g)
        (Res.ren ζ (invoke L0C σ p o args w zf'))) hfg
      rw [ren_isFail] at this
      rw [this] at hok; cases hok
    have r2 := relabelC hGA hop (h2 code hop) hgN hgA
      (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) hf'
    exact resEquiv_fail_trans (resEquiv_fail_symm r2 (resEquiv_fail r2 hf')) r1 (resEquiv_fail r1 hf)

/-! ## MC-T28(b), meta-commits -/

section MetaRen
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

/-- **MC-T2c for the corrected machine's meta-commit**, every result (`MRes.ren5`: `install`
index lists are not renamed). -/
theorem metaCommitRL_renC (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    Quintessence.C410.metaCommitR (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) =
      MRes.ren5 π (Quintessence.C410.metaCommitR σ p ops M) := by
  show Quintessence.C49.metaCommitRL L0C _ _ _ _ = MRes.ren5 π (Quintessence.C49.metaCommitRL L0C σ p ops M)
  unfold Quintessence.C49.metaCommitRL
  rw [C44.ThG.admissibleMR_ren hπ hG, C44.ThG.resolveR_ren hπ]
  cases admissibleMR σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases resolveR ops M with
    | error i => rfl
    | ok ops' =>
      simp only [Except.map]
      rw [C45.metaCommit5_eq, C45.metaCommit5_eq, C411.ThGC.metaCommit_renC hπ hG σ p ops']
      cases metaCommit L0C σ p ops' with
      | install C => simp only [MRes.ren, C45.liftIdx, MRes.ren5, C45.Acc.guardIdx_ren hπ]
      | _ => rfl

end MetaRen

/-- **MC-T2b(a), meta half, on the corrected machine**: equal results. -/
theorem mintRenamingRC (ζ : Nat → Nat) (hζ : PermFixGen ζ) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, ζ i = i) :
    Quintessence.C410.metaCommitR σ p ops (M.map ζ) = MRes.ren5 ζ (Quintessence.C410.metaCommitR σ p ops M) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hl : ∀ i ∈ litsR ops, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := metaCommitRL_renC hζ.1 hζ.2.2 σ p ops M
  have hs : Quintessence.C410.metaCommitR σ p (ops.map (MetaOpR.ren ζ)) (M.map ζ) =
      Quintessence.C410.metaCommitR σ p ops (M.map ζ) := by
    show Quintessence.C49.metaCommitRL L0C _ _ _ _ = Quintessence.C49.metaCommitRL L0C _ _ _ _
    unfold Quintessence.C49.metaCommitRL
    rw [C45.Acc.admissibleMR_slot_alpha hζ.1 σ _ hl, C45.Acc.resolveR_slot_alpha hζ.1 ops _ hl]
  rw [state_fix hA, hs] at h
  exact h

theorem relabel_metaC {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat) {ops : List MetaOpR}
    {M L : List Nat} (hadm : admissibleMR σ ops M = true) (hL : L.Nodup) (hlen : M.length = L.length)
    (hLf : ∀ b ∈ L, b ∉ σ.alloc ++ live L0 σ.F ++ litsR ops) (hd : ∀ a ∈ M, ∀ b ∈ L, a ≠ b) :
    Quintessence.C410.metaCommitR σ p ops L =
      MRes.ren5 (permOf M L) (Quintessence.C410.metaCommitR σ p ops M) := by
  obtain ⟨⟨hN, hA⟩, -⟩ := admissibleMR_iff.1 hadm
  have hP : PermFixGen (permOf M L) := permOf_perm _ _
    (fun a ha hg => (hA a ha).1 (hGA _ hg))
    (fun b hb hg => hLf b hb (List.mem_append_left _ (List.mem_append_left _ (hGA _ hg))))
  have hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, permOf M L i = i := by
    intro i hi
    refine permOf_fix _ _ _ (fun h => ?_) (fun h => hLf i h hi)
    obtain ⟨a1, a2, a3⟩ := hA i h
    simp only [List.mem_append] at hi
    rcases hi with (h' | h') | h' <;> contradiction
  have := mintRenamingRC (permOf M L) hP σ p ops M hfix
  rwa [permOf_onto hN hL hlen hd] at this

/-- **MC-T28(b), meta half, on the corrected machine**: two admissible mint lists give the
**same** failure. -/
theorem fail_label_choice_indep_metaC {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat)
    (ops : List MetaOpR) {M M' : List Nat} (h1 : admissibleMR σ ops M = true) (h2 : admissibleMR σ ops M' = true)
    (hf : (respOf (Quintessence.C410.metaCommitR σ p ops M)).isFail = true) :
    Quintessence.C410.metaCommitR σ p ops M' = Quintessence.C410.metaCommitR σ p ops M := by
  obtain ⟨⟨hN1, hA1⟩, hl1⟩ := admissibleMR_iff.1 h1
  obtain ⟨⟨hN2, hA2⟩, hl2⟩ := admissibleMR_iff.1 h2
  let B := σ.alloc ++ live L0 σ.F ++ litsR ops ++ M ++ M'
  let N0 := B.foldr max 0 + 1
  have hB : ∀ a ∈ B, a < N0 := fun a ha => by
    have := le_foldr_max B a ha; simp only [N0]; omega
  let L := (List.range M.length).map (N0 + ·)
  have hLN : L.Nodup := List.pairwise_map.2 (List.nodup_range.imp (fun hab e => hab (by omega)))
  have hLge : ∀ b ∈ L, N0 ≤ b := fun b hb => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb; omega
  have hLB : ∀ b ∈ L, b ∉ B := fun b hb h => by have := hB b h; have := hLge b hb; omega
  have hLf : ∀ b ∈ L, b ∉ σ.alloc ++ live L0 σ.F ++ litsR ops :=
    fun b hb h => hLB b hb (List.mem_append_left _ (List.mem_append_left _ h))
  have hlen1 : M.length = L.length := by simp [L]
  have hlen2 : M'.length = L.length := by simp [L]; omega
  have r1 := relabel_metaC hGA p h1 hLN hlen1 hLf
    (fun a ha b hb e => hLB b hb (e ▸ List.mem_append_left _ (List.mem_append_right _ ha)))
  have r2 := relabel_metaC hGA p h2 hLN hlen2 hLf
    (fun a ha b hb e => hLB b hb (e ▸ List.mem_append_right _ ha))
  rw [ren5_fail hf] at r1
  rw [r1] at r2
  have hf' : (respOf (Quintessence.C410.metaCommitR σ p ops M')).isFail = true := by
    rw [← ren5_isFail (ζ := permOf M' L), ← r2]; exact hf
  rw [r2, ren5_fail hf']

/-! ## MC-T28(a), observer clause (repaired), read with `evalQC` -/

theorem gen_allocC {σ : St} (hR : Reachable σ) : ∀ i ∈ genesisIds, i ∈ σ.alloc := by
  have : ∀ σ1 σ2 : St, Steps σ1 σ2 → (∀ i ∈ genesisIds, i ∈ σ1.alloc) → ∀ i ∈ genesisIds, i ∈ σ2.alloc := by
    intro σ1 σ2 h h0
    induction h with
    | refl => exact h0
    | tail _ s ih => exact fun i hi => C411.Persist.step_alloc_monoC s i (ih i hi)
  exact this _ _ hR (fun i hi => hi)

theorem evalQC_idents_closed {S : Struct} {P : Params} {q : Query} {D : List Nat}
    (hGD : ∀ i ∈ genesisIds, i ∈ D)
    (hS : ∀ π : Nat → Nat, PermFixGen π → (∀ i ∈ D, π i = i) → ∀ r, S (r.ren π) = renLL π (S r))
    (hP : ∀ π : Nat → Nat, (∀ i ∈ D, π i = i) → renP π P = P)
    (hq : ∀ i ∈ Query.idents q, i ∈ D) :
    ∀ t ∈ evalQC q S P, ∀ x ∈ valIds t, x ∈ D := by
  intro t ht x hx
  refine Classical.byContradiction (fun hxD => ?_)
  obtain ⟨y, hy⟩ := exists_fresh (D ++ (evalQC q S P).flatMap valIds ++ [x])
  have hyD : y ∉ D := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyA : y ∉ (evalQC q S P).flatMap valIds :=
    fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
  have hπ : PermFixGen (swapF x y) :=
    swapF_perm (fun h => hxD (hGD _ h)) (fun h => hyD (hGD _ h))
  have hfix : ∀ i ∈ D, swapF x y i = i := by
    intro i hi
    have h1 : i ≠ x := fun e => hxD (e ▸ hi)
    have h2 : i ≠ y := fun e => hyD (e ▸ hi)
    simp [swapF, h1, h2]
  have key := C411.Dep.evalQC_ren hπ.1 (hS _ hπ hfix) q P
  have hqf : Query.ren (swapF x y) q = q := by
    rw [Query.ren_congr_idents (g := @_root_.id Nat) (fun i hi => hfix i (hq i hi)), Query.ren_id]
  rw [hqf, hP _ hfix] at key
  have hmem : t.map (Val.ren (swapF x y)) ∈ evalQC q S P := by
    rw [key]; exact List.mem_map.2 ⟨t, ht, rfl⟩
  have hyv : swapF x y x ∈ valIds (t.map (Val.ren (swapF x y))) := valIds_ren hx
  have hsx : swapF x y x = y := by simp [swapF]
  rw [hsx] at hyv
  exact hyA (List.mem_flatMap.2 ⟨_, hmem, hyv⟩)

theorem facts_fix_allocC {σ : St} (hR : Reachable σ) {π : Nat → Nat} (hfix : ∀ i ∈ σ.alloc, π i = i) :
    σ.F.map (Fact.ren π) = σ.F :=
  facts_fix (fun i hi => hfix i (Quintessence.C410.inv_id hR i hi))

/-- **MC-T28(a), observer clause (repaired), on the corrected machine** (`evalQC`, observer
context `progS σ.F H`, `H ⊆ Alloc_σ`). -/
theorem obs_idents_allocC {σ : St} (hR : Reachable σ) (H : List Nat) (hH : ∀ h ∈ H, h ∈ σ.alloc)
    (q : Query) (args : List Val)
    (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (ha : ∀ i ∈ argIds args, i ∈ σ.alloc) :
    ∀ t ∈ evalQC q (progS σ.F H) (obsParams args), ∀ x ∈ valIds t, x ∈ σ.alloc := by
  refine evalQC_idents_closed (gen_allocC hR) (fun π hπ hfix r => ?_) (fun π hfix => ?_) hq
  · have h := progS_ren hπ.1 σ.F H r
    rwa [facts_fix_allocC hR hfix, nat_fix (fun i hi => hfix i (hH i hi))] at h
  · exact C45.Acc.renP_obs_fix 0 (fun i hi => hfix i (ha i hi))

/-- The plain-structure form, any principal, on the corrected machine. -/
theorem obs_idents_alloc_stC {σ : St} (hR : Reachable σ) (q : Query) (args : List Val) (p : Nat)
    (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (ha : ∀ i ∈ argIds args, i ∈ σ.alloc) :
    ∀ t ∈ evalQC q (stS σ.F) ⟨args, [], [], .prin p, none⟩, ∀ x ∈ valIds t, x ∈ σ.alloc := by
  refine evalQC_idents_closed (gen_allocC hR) (fun π hπ hfix r => ?_) (fun π hfix => ?_) hq
  · have h := rows_ren hπ.1 σ.F r.head
    rw [facts_fix_allocC hR hfix] at h
    show rows σ.F (r.ren π).head = renLL π (rows σ.F r.head)
    cases r <;> exact h
  · exact C45.Acc.renP_obs_fix p (fun i hi => hfix i (ha i hi))

/-! ## Vectors (MC-T28(c)) and non-vacuity, on the corrected machine -/

namespace Cex

open Quintessence.C45.Cex (kappa1 kappa2)

/-- **`install_label_indices` on the corrected machine**: R6 §3.1's batch fails the installation
check with `install([1])` (an operation index), and the response carries no Ident. -/
theorem install_label_indicesC :
    admissibleMR genesis kappa1 [7, 8] = true ∧
    Quintessence.C410.metaCommitR genesis 1 kappa1 [7, 8] = .install [1] ∧
    respOf (Quintessence.C410.metaCommitR genesis 1 kappa1 [7, 8]) = .install [1] ∧
    (respOf (Quintessence.C410.metaCommitR genesis 1 kappa1 [7, 8])).idents = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`s1_no_remint` on the corrected machine.** -/
theorem s1_no_remintC :
    admissibleMR genesis kappa2 [8] = true ∧
    Quintessence.C410.metaCommitR genesis 2 kappa2 [8] = .ok ⟨[.rel 8 2 .owner [.int]], genesisIds ++ [8]⟩ [8] ∧
    (∀ i ∈ (respOf (Quintessence.C410.metaCommitR genesis 1 kappa1 [7, 8])).idents,
      i ∉ (respOf (Quintessence.C410.metaCommitR genesis 2 kappa2 [8])).idents) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi; simp [install_label_indicesC.2.2.2] at hi

/-- Non-vacuity of `fail_label_choice_indep_metaC`: at `genesis` (`Gen ⊆ Alloc`), `kappa1` with the
two admissible lists `[7, 8]` and `[9, 10]` fails, and the two results are equal. -/
theorem fail_meta_instanceC :
    (∀ i ∈ genesisIds, i ∈ (genesis : St).alloc) ∧ admissibleMR genesis kappa1 [7, 8] = true ∧
    admissibleMR genesis kappa1 [9, 10] = true ∧
    (respOf (Quintessence.C410.metaCommitR genesis 1 kappa1 [7, 8])).isFail = true ∧
    Quintessence.C410.metaCommitR genesis 1 kappa1 [9, 10] = Quintessence.C410.metaCommitR genesis 1 kappa1 [7, 8] := by
  refine ⟨fun i hi => hi, rfl, rfl, by rw [install_label_indicesC.2.1]; rfl, ?_⟩
  exact fail_label_choice_indep_metaC (fun i hi => hi) 1 kappa1 rfl rfl (by rw [install_label_indicesC.2.1]; rfl)

/-- Non-vacuity of `obs_idents_allocC`: at the reachable `genesis`, the answer to `qConstA`
contains the Ident `1`, placed in `Alloc` by the theorem. -/
theorem observer_repaired_instanceC :
    Reachable genesis ∧ (∀ i ∈ Query.idents C45.Acc.Cex.qConstA, i ∈ (genesis : St).alloc) ∧
    [Val.id 1] ∈ evalQC C45.Acc.Cex.qConstA (stS (genesis : St).F) ⟨[], [], [], .prin 1, none⟩ := by
  refine ⟨Quintessence.C410.reachable_genesis, by decide, by decide⟩

end Cex

end Quintessence.C412.Resp
