import Quintessence.C413.HistE
import Quintessence.C413.TargetsE
import Quintessence.C413.EquivE
import Quintessence.C412.Resp

/-!
# F-026, part 9: MC-T28 (released responses) on the L0E machine (closes L-92)

Status: **Machine-checked.** `C412.Resp`'s invocation half and observer clause re-run with
`invoke L0E`: the logic enters through `DepE.invoke_coreE`, `EquivE.invoke_renE` (exact L0E
invocation equivariance, corrected cost), `HistE.invoke_zf_congrE`; the veto labels are
`vetoB L0E`/`vetoV L0E`, handled by the logic-generic `veto_liveL`. The meta half is
`metaCommitRL L0E = metaCommitRL L0C` (`C412.WC.metaCommitRL_L0E`).

* `mintRenamingE` (local copy), `invoke_label_genericE`, `invoke_fail_label_boundE`;
* **`resp_idents_allocE`** (MC-T28(a), invocations, L0E-reachable), **`resp_idents_alloc_metaE`**;
* **`fail_label_choice_indepE`** (MC-T28(b), invocations, `Gen ⊆ Alloc`; includes budget
  vetoes under the corrected cost), `relabelE`; **`fail_label_choice_indep_metaE`**;
* **`obs_idents_allocE`**, `obs_idents_alloc_stE` (MC-T28(a) observer clause, repaired);
* non-vacuity: `Cex.fail_inv_instanceE` (a budget veto at the L0E-reachable `ρE2` has the same
  failure for two admissible choices), `Cex.observer_repaired_instanceE`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C413.RespE

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  minted_once_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48
open Quintessence.C45 (le_foldr_max exists_fresh valIds_ren lrel_seteq_mem head_mem_idents op_idents_live
  permOf permOf_fix permOf_perm permOf_map ren_fail_fix resEquiv_fail resEquiv_fail' ren_isFail
  resEquiv_fail_symm resEquiv_fail_trans respOf respOfI Resp MResp valIds)
open Quintessence.C45.Acc (MRes.ren5 ren5_fail ren5_isFail permOf_onto)
open Quintessence.C412.E (Reachable Steps)
open Quintessence.C412 (L0E)

/-! ## MC-T2b(a) for `invoke L0E` -/

theorem mint_requests_fixedE {ζ : Nat → Nat} (hζ : PermFixGen ζ) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} (hL : ∀ i ∈ live L0 σ.F, ζ i = i) (hai : ∀ i ∈ argIdents args w, ζ i = i)
    {code : Code Formula Query} (hc : findOp σ.F o = some code) :
    ∀ e ∈ C411.Dep.Tof code p args w σ.F, Tg ζ e = e := by
  have hT := C411.Dep.Tof_renC hζ.1 code p args w σ.F
  rw [code_fix_of_findOp hc hL, args_fix hai, wren_fix hai, facts_fix hL] at hT
  exact map_eq_self_of hT.symm

/-- **MC-T2b(a), invocations, on `L0E`**: the two results are equal. -/
theorem mintRenamingE (ζ : Nat → Nat) (hP : PermFixGen ζ) (σ : StL) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) (hzf : ∀ e, zf' e = ζ (zf e)) :
    invoke L0E σ p o args w zf' = Res.ren ζ (invoke L0E σ p o args w zf) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ code, findOp σ.F o = some code → ∀ e ∈ C411.Dep.Tof code p args w σ.F,
      zf' (Tg ζ e) = ζ (zf e) := by
    intro code hc e he
    rw [mint_requests_fixedE hP hL hai hc e he, hzf]
  have h := Quintessence.C413.EquivE.invoke_renE hP.1 hP.2.2 σ p o args w zf zf' hz
  rw [state_fix hA, ho, args_fix hai, wren_fix hai] at h
  exact h

/-! ## Direct bounds -/

theorem HOf_liveE {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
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

theorem IOf_not_zsE {σ : St} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} :
    ∀ x ∈ C411.Dep.IOf code p args w zf σ.F, x ∉ C411.Dep.zsOf code p args w zf σ.F := by
  intro x hx
  unfold C411.Dep.IOf at hx
  have := (List.mem_filter.1 (mem_dedup.1 hx)).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-! ## Genericity -/

/-- **`invoke_label_generic` on `L0E`.** -/
theorem invoke_label_genericE (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (code : Code Formula Query) (hop : findOp σ.F o = some code) :
    ∀ x ∈ (respOfI (invoke L0E σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w ++ C411.Dep.zsOf code p args w zf σ.F := by
  intro x hx
  refine Classical.byContradiction (fun hxA => ?_)
  generalize hr : invoke L0E σ p o args w zf = r at hx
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
  have hm0 := mintRenamingE (swapF x y) (swapF_perm hxg hyg) σ p o args w zf (fun e => swapF x y (zf e))
    hfix (fun e => rfl)
  have hm : ResEquiv (invoke L0E σ p o args w (fun e => swapF x y (zf e)))
      (Res.ren (swapF x y) (invoke L0E σ p o args w zf)) := by rw [hm0]; exact ResEquiv.refl _
  have hc : invoke L0E σ p o args w (fun e => swapF x y (zf e)) = r := by
    rw [← hr]; refine Quintessence.C413.HistE.invoke_zf_congrE hop (fun e he => ?_)
    apply hfixA
    rw [← hA]
    refine List.mem_append_right _ ?_
    rw [Quintessence.C413.HistE.zsOf_eqE]; exact List.mem_map.2 ⟨e, he, rfl⟩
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

/-- Failure labels in every state, on `L0E`. -/
theorem invoke_fail_label_boundE (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (hf : (respOfI (invoke L0E σ p o args w zf)).isFail = true) :
    ∀ x ∈ (respOfI (invoke L0E σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
  intro x hx
  cases hop : findOp σ.F o with
  | none =>
    have : invoke L0E σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    rw [this] at hx; simp [respOfI, Resp.idents] at hx
  | some code =>
    have hg := invoke_label_genericE σ p o args w zf code hop x hx
    have hcore := Quintessence.C413.DepE.invoke_coreE code p o args w zf σ hop
    cases hr : invoke L0E σ p o args w zf with
    | ok => rw [hr] at hf; simp [respOfI, Resp.isFail] at hf
    | sealed H =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      rw [C45.core9_sealed hcore.symm] at hx
      simp only [List.mem_append]; exact Or.inl (Or.inr (HOf_liveE hop x hx))
    | veto B V =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      obtain ⟨rfl, rfl⟩ := C45.core9_veto hcore.symm
      simp only [List.mem_append]
      exact Or.inl (Or.inr (veto_liveL (List.mem_append.1 hx)))
    | dead I =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      have hI := C45.core9_dead hcore.symm
      have hz := IOf_not_zsE (σ := σ) x (hI ▸ hx)
      rcases List.mem_append.1 hg with h | h
      · exact h
      · exact absurd h hz
    | _ => rw [hr] at hx; simp [respOfI, Resp.idents] at hx

/-! ## MC-T28(a) -/

/-- **MC-T28(a), invocations, on the corrected machine.** -/
theorem resp_idents_allocE {σ : St} (hR : Reachable σ) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    (∀ x ∈ (respOfI (invoke L0E σ p o args w zf)).idents,
      (respOfI (invoke L0E σ p o args w zf)).isFail = true → x ∈ σ.alloc) ∧
    (∀ σ' Z outs, invoke L0E σ p o args w zf = .ok σ' Z outs →
      ∀ x ∈ (respOfI (invoke L0E σ p o args w zf)).idents, x ∈ σ'.alloc) := by
  have hG := Quintessence.C412.E.good_of_reach hR
  cases hop : findOp σ.F o with
  | none =>
    have : invoke L0E σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    rw [this]; exact ⟨fun x hx => by simp [respOfI, Resp.idents] at hx, fun _ _ _ h => by cases h⟩
  | some code =>
    have hcore := Quintessence.C413.DepE.invoke_coreE code p o args w zf σ hop
    have hbase : ∀ x ∈ (respOfI (invoke L0E σ p o args w zf)).idents,
        x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w → x ∈ σ.alloc := by
      intro x hx hxA
      have hall : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
        rw [hcore] at hx; exact C45.core9_allA (List.ne_nil_of_mem hx)
      simp only [List.mem_append] at hxA
      rcases hxA with ((h | h) | h) | h
      · exact hG.gen x h
      · exact h
      · exact Quintessence.C412.E.inv_id hR x h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Quintessence.C412.E.inv_id hR _ (op_idents_live hop).1
        · simpa using List.all_eq_true.1 hall x h
    refine ⟨fun x hx hf => hbase x hx (invoke_fail_label_boundE σ p o args w zf hf x hx), ?_⟩
    intro σ' Z outs hok x hx
    have hg := invoke_label_genericE σ p o args w zf code hop x hx
    have hal := (C45.core9_ok (hok ▸ hcore).symm).1
    rw [hal]
    rcases List.mem_append.1 hg with h | h
    · exact List.mem_append_left _ (hbase x hx h)
    · exact List.mem_append_right _ h

/-! ## MC-T28(b), invocations -/

/-- The choice is admissible (FS-0) for a corrected-machine invocation. -/
def AdmChoiceE (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) : Prop :=
  ∀ code, findOp σ.F o = some code →
    admissible L0C σ (litsI o args w) (C411.Dep.zsOf code p args w zf σ.F) = true

theorem admissible_iffE {σ : St} {ls zs : List Nat} :
    admissible L0C σ ls zs = true ↔ zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc ∧ z ∉ live L0 σ.F ∧ z ∉ ls := by
  rw [admissible_iff, Quintessence.C410.live_L0C]

theorem relabelE {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    {zf g : Nat × List Val → Nat}
    (hadm : admissible L0C σ (litsI o args w) (C411.Dep.zsOf code p args w zf σ.F) = true)
    (hgN : ((C411.Dep.Tof code p args w σ.F).map g).Nodup)
    (hgA : ∀ e ∈ C411.Dep.Tof code p args w σ.F, g e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w)
    (hgz : ∀ e ∈ C411.Dep.Tof code p args w σ.F, ∀ e' ∈ C411.Dep.Tof code p args w σ.F, zf e ≠ g e')
    (hf : (respOfI (invoke L0E σ p o args w zf)).isFail = true) :
    ResEquiv (invoke L0E σ p o args w g) (invoke L0E σ p o args w zf) := by
  let T := C411.Dep.Tof code p args w σ.F
  obtain ⟨hN, hA⟩ := admissible_iffE.1 hadm
  rw [Quintessence.C413.HistE.zsOf_eqE] at hN hA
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
  have hm := mintRenamingE ζ hP σ p o args w zf (fun e => ζ (zf e)) hfixA (fun _ => rfl)
  have hc : invoke L0E σ p o args w (fun e => ζ (zf e)) = invoke L0E σ p o args w g :=
    Quintessence.C413.HistE.invoke_zf_congrE hop (fun e he => permOf_map T zf g hN hgN hgz e he)
  rw [hc, ren_fail_fix hf (fun x hx => hfixA x ?_)] at hm
  · rw [hm]; exact ResEquiv.refl _
  · have := invoke_fail_label_boundE σ p o args w zf hf x hx
    simp only [List.mem_append] at this ⊢
    rcases this with ((h | h) | h) | h
    · exact Or.inl (Or.inl (hGA _ h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **MC-T28(b), invocations, on the corrected machine.** For every state with `Gen ⊆ Alloc` and two
admissible choices: if the first gives a failure, the second gives the same failure (`ResEquiv`). -/
theorem fail_label_choice_indepE {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p o : Nat)
    (args : List Val) (w : List (Nat × List Val)) {zf zf' : Nat × List Val → Nat}
    (h1 : AdmChoiceE σ p o args w zf) (h2 : AdmChoiceE σ p o args w zf')
    (hf : (respOfI (invoke L0E σ p o args w zf)).isFail = true) :
    ResEquiv (invoke L0E σ p o args w zf') (invoke L0E σ p o args w zf) := by
  cases hop : findOp σ.F o with
  | none =>
    have e1 : invoke L0E σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    have e2 : invoke L0E σ p o args w zf' = .unknown := by unfold invoke; rw [hop]
    rw [e1, e2]; trivial
  | some code =>
    let T := C411.Dep.Tof code p args w σ.F
    have hT : T.Nodup := by
      have := (admissible_iffE.1 (h1 code hop)).1
      rw [Quintessence.C413.HistE.zsOf_eqE] at this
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
    have r1 := relabelE hGA hop (h1 code hop) hgN hgA
      (hgz zf (fun e he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))) hf
    have hf' : (respOfI (invoke L0E σ p o args w zf')).isFail = true := by
      have hfg := resEquiv_fail r1 hf
      let ζ := permOf (T.map zf') (T.map g)
      refine Classical.byContradiction (fun hn => ?_)
      have hok : (respOfI (invoke L0E σ p o args w zf')).isFail = false := by simpa using hn
      obtain ⟨hN', hA'⟩ := admissible_iffE.1 (h2 code hop)
      rw [Quintessence.C413.HistE.zsOf_eqE] at hN' hA'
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
      have hm := mintRenamingE ζ hP σ p o args w zf' (fun e => ζ (zf' e)) hfixA (fun _ => rfl)
      rw [Quintessence.C413.HistE.invoke_zf_congrE hop (fun e he => permOf_map T zf' g hN' hgN
        (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) e he)] at hm
      have := resEquiv_fail' (by rw [hm]; exact ResEquiv.refl _ : ResEquiv (invoke L0E σ p o args w g)
        (Res.ren ζ (invoke L0E σ p o args w zf'))) hfg
      rw [ren_isFail] at this
      rw [this] at hok; cases hok
    have r2 := relabelE hGA hop (h2 code hop) hgN hgA
      (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) hf'
    exact resEquiv_fail_trans (resEquiv_fail_symm r2 (resEquiv_fail r2 hf')) r1 (resEquiv_fail r1 hf)

/-! ## MC-T28(a), observer clause (repaired), read with `evalQC` -/

theorem gen_allocE {σ : St} (hR : Reachable σ) : ∀ i ∈ genesisIds, i ∈ σ.alloc := by
  have : ∀ σ1 σ2 : St, Steps σ1 σ2 → (∀ i ∈ genesisIds, i ∈ σ1.alloc) → ∀ i ∈ genesisIds, i ∈ σ2.alloc := by
    intro σ1 σ2 h h0
    induction h with
    | refl => exact h0
    | tail _ s ih => exact fun i hi => Quintessence.C413.PersistL.stepL_alloc_mono s i (ih i hi)
  exact this _ _ hR (fun i hi => hi)

theorem evalQC_idents_closedE {S : Struct} {P : Params} {q : Query} {D : List Nat}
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

theorem facts_fix_allocE {σ : St} (hR : Reachable σ) {π : Nat → Nat} (hfix : ∀ i ∈ σ.alloc, π i = i) :
    σ.F.map (Fact.ren π) = σ.F :=
  facts_fix (fun i hi => hfix i (Quintessence.C412.E.inv_id hR i hi))

/-- **MC-T28(a), observer clause (repaired), on the corrected machine** (`evalQC`, observer
context `progS σ.F H`, `H ⊆ Alloc_σ`). -/
theorem obs_idents_allocE {σ : St} (hR : Reachable σ) (H : List Nat) (hH : ∀ h ∈ H, h ∈ σ.alloc)
    (q : Query) (args : List Val)
    (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (ha : ∀ i ∈ argIds args, i ∈ σ.alloc) :
    ∀ t ∈ evalQC q (progS σ.F H) (obsParams args), ∀ x ∈ valIds t, x ∈ σ.alloc := by
  refine evalQC_idents_closedE (gen_allocE hR) (fun π hπ hfix r => ?_) (fun π hfix => ?_) hq
  · have h := progS_ren hπ.1 σ.F H r
    rwa [facts_fix_allocE hR hfix, nat_fix (fun i hi => hfix i (hH i hi))] at h
  · exact C45.Acc.renP_obs_fix 0 (fun i hi => hfix i (ha i hi))

/-- The plain-structure form, any principal, on the corrected machine. -/
theorem obs_idents_alloc_stE {σ : St} (hR : Reachable σ) (q : Query) (args : List Val) (p : Nat)
    (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (ha : ∀ i ∈ argIds args, i ∈ σ.alloc) :
    ∀ t ∈ evalQC q (stS σ.F) ⟨args, [], [], .prin p, none⟩, ∀ x ∈ valIds t, x ∈ σ.alloc := by
  refine evalQC_idents_closedE (gen_allocE hR) (fun π hπ hfix r => ?_) (fun π hfix => ?_) hq
  · have h := rows_ren hπ.1 σ.F r.head
    rw [facts_fix_allocE hR hfix] at h
    show rows σ.F (r.ren π).head = renLL π (rows σ.F r.head)
    cases r <;> exact h
  · exact C45.Acc.renP_obs_fix p (fun i hi => hfix i (ha i hi))

/-! ## Meta half, from `metaCommitRL L0E = metaCommitRL L0C` -/

theorem mcE : Quintessence.C49.metaCommitRL L0E = Quintessence.C49.metaCommitRL L0C :=
  Quintessence.C412.WC.metaCommitRL_L0E

theorem mcE_at {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat} :
    Quintessence.C412.E.metaCommitR σ p ops M = Quintessence.C410.metaCommitR σ p ops M := by
  show Quintessence.C49.metaCommitRL L0E σ p ops M = _; rw [mcE]

/-- **MC-T28(a), meta-commits, on L0E** (every state). -/
theorem resp_idents_alloc_metaE (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    (∀ x ∈ (respOf (Quintessence.C412.E.metaCommitR σ p ops M)).idents,
      (respOf (Quintessence.C412.E.metaCommitR σ p ops M)).isFail = true → False) ∧
    (∀ σ' M', Quintessence.C412.E.metaCommitR σ p ops M = .ok σ' M' →
      ∀ x ∈ (respOf (Quintessence.C412.E.metaCommitR σ p ops M)).idents, x ∈ σ'.alloc) := by
  rw [mcE_at]; exact Quintessence.C412.Resp.resp_idents_alloc_metaC σ p ops M

/-- **MC-T28(b), meta half, on L0E.** -/
theorem fail_label_choice_indep_metaE {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat)
    (ops : List MetaOpR) {M M' : List Nat} (h1 : admissibleMR σ ops M = true) (h2 : admissibleMR σ ops M' = true)
    (hf : (respOf (Quintessence.C412.E.metaCommitR σ p ops M)).isFail = true) :
    Quintessence.C412.E.metaCommitR σ p ops M' = Quintessence.C412.E.metaCommitR σ p ops M := by
  rw [mcE_at] at hf ⊢; rw [mcE_at]
  exact Quintessence.C412.Resp.fail_label_choice_indep_metaC hGA p ops h1 h2 hf

namespace Cex

open Quintessence.C43.Cex

/-- Non-vacuity of `fail_label_choice_indepE` on a **budget veto** (where L0C and L0E can
differ): at the L0E-reachable `ρE2`, `invoke L0E ρE2 3 8 [] [] z11` is vetoed by guard `10`'s
budget under the corrected cost. -/
theorem fail_inv_instanceE :
    Reachable ρE2 ∧ (∀ i ∈ genesisIds, i ∈ ρE2.alloc) ∧
    invoke L0E ρE2 3 8 [] [] z11 = .veto [10] [] ∧
    (respOfI (invoke L0E ρE2 3 8 [] [] z11)).isFail = true := by
  refine ⟨Quintessence.C413.Cex.ρE2_reachableE, gen_allocE Quintessence.C413.Cex.ρE2_reachableE,
    Quintessence.C413.Cex.e_vetoE, ?_⟩
  rw [Quintessence.C413.Cex.e_vetoE]; rfl

/-- Non-vacuity of `obs_idents_allocE` at the L0E-reachable `genesis`. -/
theorem observer_repaired_instanceE :
    Reachable genesis ∧ (∀ i ∈ Query.idents C45.Acc.Cex.qConstA, i ∈ (genesis : P2.St).alloc) ∧
    [Val.id 1] ∈ evalQC C45.Acc.Cex.qConstA (stS (genesis : P2.St).F) ⟨[], [], [], .prin 1, none⟩ :=
  ⟨Quintessence.C412.E.reachable_genesis, (Quintessence.C412.Resp.Cex.observer_repaired_instanceC).2⟩

end Cex

end Quintessence.C413.RespE
