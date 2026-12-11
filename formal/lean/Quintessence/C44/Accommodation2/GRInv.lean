import Quintessence.C44.Accommodation2.GRInvoke

/-!
# `K_gr`: the run invariant from `σ₀`, for every admitted commit by any principal (F-015)

Status: **Machine-checked.** Stated over Model-C4.4's own step relation
`C44.Steps σ₀ σ` (every admitted commit, any principal, any admissible choice), so it
covers every state-based and every history-based allocator.

* `ginv`: on every state reachable from `σG`: reachability, `GF` (programs installed
  and sealed, typed rows, only the own guards `C1`/`C2` on `Vtx`/`Edge`, and both
  constraints hold — `Fn1` from `C1`, `EndsOK` from `C2`, via `inv_state_holds`), and
  `SEAL(Vtx, ·)`/`SEAL(Edge, ·)` name only the template's programs.
* `gr_effect`: an admitted invocation is one of the four programs (with its post-state)
  or leaves `F|Vtx` and `F|Edge` unchanged.
* `vnorel`: no vertex Ident is ever a registered head (A1(iv)).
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
open Quintessence.C44.Acc (pK srt_str)
open Quintessence.C44.Acc2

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
  · exact eval_c1.1 (inv_state_holds hR hg1 rfl)
  · exact eval_c2.1 (inv_state_holds hR hg2 rfl)

end Inv

/-! ## Effect of an admitted invocation -/

section Effect
variable {v e aV rV aE rE : Nat} {σ σ' : St}

theorem user_unchanged {h o : Nat} (hso : ∀ o', Fact.seal h o' ∈ σ.F → o' ≠ o)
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
theorem gr_effect (hS : GS v e aV rV aE rE σ) (hd : aV ≠ rV ∧ aV ≠ aE ∧ aV ≠ rE ∧ rV ≠ aE ∧ rV ≠ rE ∧ aE ≠ rE)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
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
    obtain ⟨hs, rfl⟩ := shape_w rfl (Acc.wellShaped_of_ok hK.opAV h)
    obtain ⟨a, rfl, ha⟩ := sm1 hs
    obtain ⟨l, rfl⟩ := srt_str ha
    cases hadm : admissible L0 σ (litsI o [.str l] []) [zf (0, [])]
    · rw [invoke_addV_inadm p l zf hK hadm] at h; cases h
    · rw [invoke_addV p l zf hK hadm] at h
      injection h with h1 _ h3
      exact Or.inl ⟨rfl, l, rfl, rfl, ((admissible_iff.1 hadm).2 _ (by simp)).1, h1.symm, h3.symm⟩
  by_cases e2 : o = rV
  · subst e2
    obtain ⟨hs, rfl⟩ := shape_w rfl (Acc.wellShaped_of_ok hK.opRV h)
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
    obtain ⟨hs, rfl⟩ := shape_w rfl (Acc.wellShaped_of_ok hK.opAE h)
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
    obtain ⟨hs, rfl⟩ := shape_w rfl (Acc.wellShaped_of_ok hK.opRE h)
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
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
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
      have hx1 : [Val.id x, l] ∈ rows σ1.F v := mem_rows.2 ((Acc.meta_rows h v _).1 (mem_rows.1 hx))
      rcases rel_new_meta h hr with hr1 | hM
      · exact ih x l hx1 r q m s hr1
      · intro hrx; subst hrx
        have hxa := inv_id hS.R r (live_of_row (mem_rows.1 hx1) (by simp))
        exact (inv_fresh_meta h r hM).2 hxa

end Quintessence.C44.AccGR
