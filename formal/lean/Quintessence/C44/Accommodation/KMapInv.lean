import Quintessence.C44.Accommodation.KMapInvoke

/-!
# `K_map`: the run invariant from `σ₀`, for every admitted commit by any principal (F-013)

Status: **Machine-checked.** Everything here is stated over Model-C4.4's own step
relation `C44.Steps σ₀ σ` (every admitted commit, any principal, **any admissible
choice**), not over the commits of one allocator. So it covers every state-based
and every history-based allocator (R6 S10; see `KMapAcc.lean`).

* `kinv`: on every state reachable from `σ0 m o₁ o₂ c`: Model-C4.4 reachability,
  `KF m o₁ o₂`, `REL[m]` frozen, and `SEAL(m, o)` only for `o ∈ {o₁, o₂}`.
* `inv_effect`: an admitted invocation is `put(k, v)` (post-state `mem_put`), a
  `remove(k)` of a present key (`mem_remove`), or leaves `F|m` unchanged.
* `func_inv`: the rows of `m` are functional (`Inv_KV`) on every such state.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-- Side conditions on the allocator's choice for the script (from FS-0 admissibility). -/
def Gd (m o1 o2 c : Nat) : Prop :=
  (7 ≤ m ∧ 7 ≤ o1 ∧ 7 ≤ o2 ∧ 7 ≤ c) ∧ (m ≠ o1 ∧ m ≠ o2 ∧ m ≠ c ∧ o1 ≠ o2 ∧ o1 ≠ c ∧ o2 ≠ c)

/-- Functional rows (`Inv_KV` on `F|m`). -/
def Fn (m : Nat) (F : List FactL) : Prop := ∀ a b b', [a, b] ∈ rows F m → [a, b'] ∈ rows F m → b = b'

theorem rel0 (m o1 o2 c : Nat) : Fact.rel m pK .frozen [.str, .str] ∈ (σ0 m o1 o2 c).F := by simp [σ0, FK]

theorem typed_of {σ : St} (hR : Reachable σ) {m : Nat} (hrel : Fact.rel m pK .frozen [.str, .str] ∈ σ.F) :
    ∀ t ∈ rows σ.F m, ∃ a b, t = [Val.str a, Val.str b] := by
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR m t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  obtain ⟨a, b, rfl⟩ := kvArgs2 h2
  simp [sortsMatch] at h2
  obtain ⟨a', rfl⟩ := srt_str h2.1
  obtain ⟨b', rfl⟩ := srt_str h2.2
  exact ⟨a', b', rfl⟩

/-- **The run invariant.** -/
theorem kinv {m o1 o2 c : Nat} (hr0 : Reachable (σ0 m o1 o2 c)) {σ : St} (hs : Steps (σ0 m o1 o2 c) σ) :
    Reachable σ ∧ KF m o1 o2 σ.F ∧ Fact.rel m pK .frozen [.str, .str] ∈ σ.F ∧
      (∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) := by
  have hR := reachable_steps hr0 hs
  obtain ⟨hrel, hseal⟩ := frozen_steps hr0 (rel0 m o1 o2 c) hs
  have hU := inv_uniq hR
  refine ⟨hR, ⟨?_, ?_, ?_, ?_, typed_of hR hrel, ?_⟩, hrel, ?_⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σ0, FK])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σ0, FK])⟩
  · exact (hseal o1).2 (by simp [σ0, FK])
  · exact (hseal o2).2 (by simp [σ0, FK])
  · intro c' q g κ hm hsc
    rcases frozen_noninterference hr0 (rel0 m o1 o2 c) hs c' q g κ hm hsc with ⟨hg, h0⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩
    · simp [σ0, FK] at h0
      exact ⟨hg, h0.2.2.2⟩
    · simp [σ0, FK] at h0
  · intro o ho
    have := (hseal o).1 ho
    simp [σ0, FK] at this
    exact this

theorem mem_rows_iff_head {a k : Str} {b : Str} :
    (¬ ∃ x, [Val.str a, Val.str b] = [Val.str k, x]) ↔ [Val.str a, Val.str b].head? ≠ some (Val.str k) := by
  simp

/-- **Effect of an admitted invocation** on a state satisfying the invariant. -/
theorem inv_effect {m o1 o2 : Nat} {σ σ' : St} (hK : KF m o1 o2 σ.F)
    (hso : ∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) (h12 : o1 ≠ o2)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    (o = o1 ∧ ∃ k v, args = [.str k, .str v] ∧ w = [] ∧
        σ' = ⟨FpOf (codePutM m) p [.str k, .str v] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = o2 ∧ ∃ k, args = [.str k] ∧ w = [] ∧ (∃ x, [.str k, x] ∈ rows σ.F m) ∧
        σ' = ⟨FpOf (codeRemoveM m) p [.str k] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o ≠ o1 ∧ o ≠ o2 ∧ ∀ t, Fact.user m t ∈ σ'.F ↔ Fact.user m t ∈ σ.F) := by
  obtain ⟨F, alloc⟩ := σ
  by_cases e1 : o = o1
  · subst e1
    obtain ⟨⟨k, v, rfl⟩, rfl⟩ := shape_put (wellShaped_of_ok hK.op1 h)
    rw [invoke_put p k v zf F hK alloc] at h
    injection h with h1 _ h3
    exact Or.inl ⟨rfl, k, v, rfl, rfl, h1.symm, h3.symm⟩
  by_cases e2 : o = o2
  · subst e2
    obtain ⟨⟨k, rfl⟩, rfl⟩ := shape_remove (wellShaped_of_ok hK.op2 h)
    by_cases hp : ∃ x, [.str k, x] ∈ rows F m
    · rw [invoke_remove_present p k zf F hK alloc hp] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inl ⟨rfl, k, rfl, rfl, hp, h1.symm, h3.symm⟩)
    · rw [invoke_remove_absent p k zf F hK alloc hp] at h; cases h
  refine Or.inr (Or.inr ⟨e1, e2, fun t => ?_⟩)
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  refine Classical.byContradiction fun hc => ?_
  have hmem : Fact.user m t ∈ F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ F)) := by
    by_cases h1 : Fact.user m t ∈ F
    · have h2 : Fact.user m t ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
      exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
    · have h2 : Fact.user m t ∈ σ'.F := Classical.byContradiction fun h2 =>
        hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
      exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
  have := hI.hsealed _ hmem
  simp only [sealedBy, decide_eq_true_eq] at this
  rcases hso o this with h | h
  · exact e1 h
  · exact e2 h

/-- Rows of `m` after `put(k, v)`. -/
theorem rows_put {m o1 o2 p : Nat} {F : List FactL} (hK : KF m o1 o2 F) (k v : Str) (zf : Nat × List Val → Nat)
    (t : List Val) : t ∈ rows (FpOf (codePutM m) p [.str k, .str v] [] zf F) m ↔
      (t ∈ rows F m ∧ t.head? ≠ some (.str k)) ∨ t = [.str k, .str v] := by
  rw [mem_rows, mem_put p k v zf F hK, mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, ?_⟩
      obtain ⟨a, b, rfl⟩ := hK.typed _ (mem_rows.2 h1)
      intro hh
      simp at hh; subst hh
      exact h2 ⟨.str b, rfl⟩
    · simp at h; exact Or.inr h
  · rintro (⟨h1, h2⟩ | rfl)
    · refine Or.inl ⟨h1, ?_⟩
      rintro ⟨x, hx⟩
      simp at hx; subst hx; simp at h2
    · exact Or.inr rfl

/-- Rows of `m` after `remove(k)`. -/
theorem rows_remove {m o1 o2 p : Nat} {F : List FactL} (hK : KF m o1 o2 F) (k : Str) (zf : Nat × List Val → Nat)
    (t : List Val) : t ∈ rows (FpOf (codeRemoveM m) p [.str k] [] zf F) m ↔
      t ∈ rows F m ∧ t.head? ≠ some (.str k) := by
  rw [mem_rows, mem_remove p k zf F hK, mem_rows]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨a, b, rfl⟩ := hK.typed _ (mem_rows.2 h1)
    intro hh
    simp at hh; subst hh
    exact h2 ⟨.str b, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨x, hx⟩
    simp at hx; subst hx; simp at h2

theorem meta_rows {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M) (m : Nat) (t : List Val) :
    Fact.user m t ∈ σ'.F ↔ Fact.user m t ∈ σ.F := by
  obtain ⟨ops', _, h1, _⟩ := metaCommitR_ok h
  exact meta_user h1 _ rfl

/-- **`Inv_KV` on every state reachable from `σ₀`.** -/
theorem func_inv {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) (hr0 : Reachable (σ0 m o1 o2 c)) {σ : St}
    (hs : Steps (σ0 m o1 o2 c) σ) : Fn m σ.F := by
  induction hs with
  | refl => intro a b b' h; simp [σ0, FK, rows] at h
  | @tail σ1 σ2 hs1 st ih =>
    obtain ⟨_, hK, _, hso⟩ := kinv hr0 hs1
    have h12 : o1 ≠ o2 := hg.2.2.2.2.1
    cases st with
    | inv p o args w zf Z outs h =>
      rcases inv_effect hK hso h12 h with ⟨_, k, v, _, _, rfl, _⟩ | ⟨_, k, _, _, _, rfl, _⟩ | ⟨_, _, he⟩
      · intro a b b' h1 h2
        rw [rows_put hK] at h1 h2
        rcases h1 with ⟨h1, n1⟩ | h1 <;> rcases h2 with ⟨h2, n2⟩ | h2
        · exact ih a b b' h1 h2
        · simp at h2; obtain ⟨rfl, rfl⟩ := h2; simp at n1
        · simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp at n2
        · simp at h1 h2; rw [h1.2, h2.2]
      · intro a b b' h1 h2
        rw [rows_remove hK] at h1 h2
        exact ih a b b' h1.1 h2.1
      · intro a b b' h1 h2
        exact ih a b b' (mem_rows.2 ((he _).1 (mem_rows.1 h1))) (mem_rows.2 ((he _).1 (mem_rows.1 h2)))
    | mc p ops M h =>
      intro a b b' h1 h2
      exact ih a b b' (mem_rows.2 ((meta_rows h m _).1 (mem_rows.1 h1)))
        (mem_rows.2 ((meta_rows h m _).1 (mem_rows.1 h2)))

end Quintessence.C44.Acc
