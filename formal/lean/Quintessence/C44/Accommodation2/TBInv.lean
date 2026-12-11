import Quintessence.C44.Accommodation2.TBInvoke

/-!
# `K_tb`: the run invariant from `σ₀(A)`, over every admitted commit (F-015)

Status: **Machine-checked.** Stated over Model-C4.4's `C44.Steps σ₀ σ` (every
admitted commit by any principal with any admissible choice), so it covers every
state-based and history-based allocator.

* `tinv`: `TF` holds on every reachable state (programs, seals, typing, own guards
  only, and the three constraints — these via `inv_state_holds`, MC-T8);
* `tb_effect`: an admitted invocation is `insert` (fresh entity), `update`/`delete` of
  a present row, or leaves `F|Row`, `F|Total` unchanged;
* `rid`: row entities are never registered heads (needed for A1(iv)).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

theorem typ3_of {t : List Val} (h : sortsMatch [.ident, .str, .int] t = true) :
    ∃ i k v, t = [Val.id i, .str k, .int v] := by
  match t, h with
  | [a, b, c], h =>
    simp [sortsMatch] at h
    obtain ⟨i, rfl⟩ := srt_id h.1
    obtain ⟨k, rfl⟩ := srt_str h.2.1
    obtain ⟨v, rfl⟩ := srt_int h.2.2
    exact ⟨i, k, v, rfl⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | [_, _], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem typ1_of {t : List Val} (h : sortsMatch [.int] t = true) : ∃ z, t = [Val.int z] := by
  match t, h with
  | [a], h =>
    simp [sortsMatch] at h
    obtain ⟨z, rfl⟩ := srt_int h
    exact ⟨z, rfl⟩
  | [], h => simp [sortsMatch] at h
  | _ :: _ :: _, h => simp [sortsMatch] at h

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
  · exact eval_inv1F_iff.1 (inv_state_holds hR hg1 (stateC_C1 R))
  · exact eval_inv2F_iff.1 (inv_state_holds hR hg2 (stateC_C2 R))
  · exact (eval_cTot_iff (S := idS σ.F) typR typT).1 (inv_state_holds hR hg3 (stateC_cTot R T))
  · intro o ho
    have := (hsR o).1 ho
    simp [σTB, FTB, hRT] at this
    exact this
  · intro o ho
    have := (hsT o).1 ho
    simp [σTB, FTB, Ne.symm hRT] at this
    exact this

end Run

/-! ## Effect of an admitted invocation -/

theorem allA_of_ok {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
  rw [invoke_core code p o args w zf σ hop] at h
  cases e : (argIdents args w).all (fun i => decide (i ∈ σ.alloc))
  · rw [e] at h
    unfold core9 at h
    cases hw : wellShaped code args w <;> cases ht : tooBig code σ.F args w <;> simp [hw, ht] at h
  · rfl

theorem user_unchanged {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs} {h : Nat}
    (hso : ∀ o', Fact.seal h o' ∈ σ.F → o' ≠ o) (hI : invoke L0 σ p o args w zf = .ok σ' Z outs) (t : List Val) :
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
    (hI : invoke L0 σ p o args w zf = .ok σ' Z outs) {r q : Nat} {m : Mode} {s : List Srt} :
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
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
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
    obtain ⟨hsm, rfl⟩ := shape_of rfl (wellShaped_of_ok hK.opI h)
    obtain ⟨k, d, rfl⟩ := args_si hsm
    by_cases hdup : ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R
    · rw [invoke_ins_dup hK alloc p k d zf hdup] at h; cases h
    cases hadm : admissible L0 ⟨F, alloc⟩ (litsI o [.str k, .int d] []) [zf (0, [])]
    · have hi : invoke L0 ⟨F, alloc⟩ p o [.str k, .int d] [] zf = .inadmissible := by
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
    obtain ⟨hsm, rfl⟩ := shape_of rfl (wellShaped_of_ok hK.opU h)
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
    obtain ⟨hsm, rfl⟩ := shape_of rfl (wellShaped_of_ok hK.opD h)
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

end Quintessence.C44.Acc2
