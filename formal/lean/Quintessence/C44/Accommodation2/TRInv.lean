import Quintessence.C44.Accommodation2.TRInvoke
import Quintessence.C44.Accommodation2.TRTmpl

/-!
# `K_tr`: the run invariant from `σ₁`, for every admitted commit by any principal (F-015, MC-T24)

Status: **Machine-checked.** Over Model-C4.4's own step relation `Steps σ₁ σ` (every
admitted commit, any principal, any admissible choice):

* `root_step`: an admitted invocation never changes `Root` while `T_root` guards it
  (a changed `Root` row would put `Root^ins`/`Root^del` next to a non-empty `Root`);
* `init_no_ok`: after `σ₁`, `init` is never admitted (it inserts a fresh `Root` row);
* `trinv`: on every reachable state, `TS`: reachability, `TF` (programs installed and
  sealed, own guards only, and `Inv_TR` holds on the rows — clauses (1), (3)–(8) from the
  state constraints via `inv_state_holds`, clause (2) from `Root = {z}`), and the seals
  on `Node`/`Root`/`Child` name only the template's programs;
* `tr_effect`: an admitted invocation is `insertChild`, `deleteLeaf` or `move` (with its
  post-state) or leaves `Node`, `Root`, `Child` unchanged.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc2

/-! ## Generic: an admitted invocation satisfies every triggered own guard -/

theorem vetoV_sound {F F' dm dp : List FactL} {p o : Nat} (hV : vetoV L0 F F' dm dp p o = [])
    {c q : Nat} {κ : Formula} (hm : Fact.guard c q SELF κ ∈ F) (ht : touches (scope L0 κ) (dm ++ dp) = true) :
    eval κ (conS F F' dm dp) (conParams p o) = true := by
  refine Classical.byContradiction fun hn => ?_
  have hx : (c, SELF, κ) ∈ (trig L0 F dm dp).filter (fun e => violHit L0 F F' dm dp p o e.2.1 e.2.2) :=
    List.mem_filter.2 ⟨mem_trig.2 ⟨q, hm, ht⟩, by simp [violHit, budgetHit, L0, hn]⟩
  have : c ∈ vetoV L0 F F' dm dp p o := by
    unfold vetoV; rw [mem_dedup]; exact List.mem_map.2 ⟨_, hx, rfl⟩
  rw [hV] at this; cases this

theorem core9_ok {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat} {F' : List FactL}
    {alloc : List Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))} {σ' : St}
    {Z' : List (Nat × List Val × Nat)} {outs' : Outs}
    (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .ok σ' Z' outs') :
    fr = true ∧ V = [] ∧ σ'.F = F' := by
  unfold core9 at h
  cases wsh <;> simp at h
  cases tb <;> simp at h
  cases allA <;> simp at h
  cases ff <;> simp at h
  cases fr <;> simp at h
  by_cases h1 : H = [] <;> simp [h1] at h
  by_cases h2 : I = [] <;> simp [h2] at h
  by_cases h3 : B = [] <;> by_cases h4 : V = [] <;> simp [h3, h4] at h
  obtain ⟨rfl, -, -⟩ := h
  exact ⟨rfl, h4, rfl⟩

theorem shapeW {code : Code Formula Query} {args : List Val} {w : List (Nat × List Val)}
    (hW : code.Wsig = []) (h : wellShaped code args w = true) : sortsMatch code.Asig args = true ∧ w = [] := by
  simp only [wellShaped, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases w with
  | nil => rfl
  | cons e _ => have := h.2 e (by simp); simp [hW] at this

/-! ## `init` is never admitted while a root exists -/

theorem Tof_init_gen {n r p : Nat} {args : List Val} {F : List FactL} :
    Tof (codeInit n r) p args [] F = [(0, [])] := by
  have hq : ∀ S P, evalQ (⟨[], [], AccTR.tt⟩ : Query) S P = [[]] := by
    intro S P; rw [AccGR.evalQ_closed rfl]; simp [AccTR.tt, iV, evalD, evalT, noBot] <;> rfl
  simp [Tof, mintReqs, codeInit, List.zipIdx, dedup, hq, Val.isBot]

theorem evalQ_initR {S : Struct} {P : Params} {z : Nat} (hm : P.minted = [(0, [], z)]) :
    evalQ ⟨[], [.mint 0 []], AccTR.tt⟩ S P = [[.id z]] := by
  rw [AccGR.evalQ_closed rfl]
  simp [AccTR.tt, iV, evalD, evalT, noBot, AccGR.mintLookup0 hm, Val.isBot]

theorem init_no_ok {n r c oI oS oD oM z : Nat} {σ σ' : St} (hK : TF n r c oI oS oD oM σ.F)
    (hz : [Val.id z] ∈ rows σ.F r) {gR : Nat} (hg : Fact.guard gR pK SELF (TRoot r) ∈ σ.F)
    {p : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p oI args w zf = .ok σ' Z outs) : False := by
  have hws := Acc.wellShaped_of_ok hK.opI h
  obtain ⟨_, rfl⟩ : sortsMatch (codeInit n r).Asig args = true ∧ w = [] := shapeW rfl hws
  rw [invoke_core (codeInit n r) p oI args [] zf σ hK.opI] at h
  obtain ⟨hadm, hV, -⟩ := core9_ok h
  have hZ : Zof (codeInit n r) p args [] zf σ.F = [(0, [], zf (0, []))] := by simp [Zof, Tof_init_gen]
  have hzs : zsOf (codeInit n r) p args [] zf σ.F = [zf (0, [])] := by simp [zsOf, hZ]
  rw [hzs] at hadm
  have hzl : zf (0, []) ∉ live L0 σ.F := ((admissible_iff.1 hadm).2 _ (by simp)).2.1
  have hins : Fact.user r [.id (zf (0, []))] ∈ insOf (codeInit n r) p args [] zf σ.F := by
    unfold insOf
    rw [mem_deltaFacts]
    refine ⟨(r, ⟨[], [.mint 0 []], AccTR.tt⟩), by simp [codeInit], by simp [codeInit], by simp [codeInit], _, ?_, rfl⟩
    show _ ∈ evalQ (⟨[], [.mint 0 []], AccTR.tt⟩ : Query) (progS σ.F (codeInit n r).Rd)
      (P1of (codeInit n r) p args [] zf σ.F)
    rw [evalQ_initR hZ]; simp
  have hnot : Fact.user r [.id (zf (0, []))] ∉ σ.F := fun hm => hzl (live_of_row' hm (by simp))
  have hdp : Fact.user r [.id (zf (0, []))] ∈ dpOf (codeInit n r) p args [] zf σ.F := by
    unfold dpOf FpOf
    exact List.mem_filter.2 ⟨mem_applyΔ.2 (Or.inr hins), by simpa using hnot⟩
  have ht : touches (scope L0 (TRoot r)) (dmOf (codeInit n r) p args [] zf σ.F ++
      dpOf (codeInit n r) p args [] zf σ.F) = true :=
    touches_iff.2 ⟨_, List.mem_append_right _ hdp, by simp [scope, L0, TRoot, Formula.refs, Ref.head, Fact.head]⟩
  have hev := vetoV_sound hV hg ht
  rcases eval_TRoot.1 hev with h1 | h1
  · exact h1 ⟨z, hz⟩
  · exact h1 ⟨zf (0, []), Or.inl (mem_rows.2 hdp)⟩

/-! ## `Root` is unchanged by every admitted invocation -/

theorem root_step {n r c oI oS oD oM z gR : Nat} {σ σ' : St} (hK : TF n r c oI oS oD oM σ.F)
    (hz : [Val.id z] ∈ rows σ.F r) (hg : Fact.guard gR pK SELF (TRoot r) ∈ σ.F) (hty' : TyR (rows σ'.F r))
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p o args w zf = .ok σ' Z outs) (t : List Val) :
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
      rw [mem_rows, Acc.meta_rows h r t, ← mem_rows]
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
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (hI : invoke L0 σ p o args w zf = .ok σ' Z outs) (t : List Val) :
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
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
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
    obtain ⟨hs, rfl⟩ := shapeW rfl (Acc.wellShaped_of_ok hK.opS h)
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hs
    obtain ⟨q, rfl⟩ := trSrtId ha
    obtain ⟨i, rfl⟩ := trSrtInt hb
    obtain ⟨l, rfl⟩ := trSrtStr hc
    have h0 := h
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
    obtain ⟨hs, rfl⟩ := shapeW rfl (Acc.wellShaped_of_ok hK.opD h)
    obtain ⟨a, rfl, ha⟩ := trSm1 hs
    obtain ⟨x, rfl⟩ := trSrtId ha
    have h0 := h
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
    obtain ⟨hs, rfl⟩ := shapeW rfl (Acc.wellShaped_of_ok hK.opM h)
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hs
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨q, rfl⟩ := trSrtId hb
    obtain ⟨i, rfl⟩ := trSrtInt hc
    have h0 := h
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

end Quintessence.C44.AccTR
