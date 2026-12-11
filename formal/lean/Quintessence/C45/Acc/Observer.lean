import Quintessence.C45.Acc.Defs

/-!
# MC-T28(a), observer clause, repaired (F-017)

Status: **Machine-checked.**

C-4.6 X1 repaired MC-T28(a)'s observer clause by adding the premise
`idents(Q) ⊆ Alloc_σ` (without it the clause is false: F-014's
`C45.Cex.observer_const_not_alloc`). The repaired clause is proved here
(`obs_idents_alloc`, B-T28a-obs): for every reachable σ, every query Q and arguments
with `idents(Q) ∪ idents(args) ⊆ Alloc_σ`, every Ident in the answer
`evalQ(Q, S, args)` is in `Alloc_σ`. It is proved for the observer-context
structure `progS σ.F H` (A4's form, any `H ⊆ Alloc_σ`, e.g. `V_K[θ]`) and for the
plain state structure `stS σ.F` with any principal (the counterexample's form).

Route (C-4.6 X1): `evalQ_ren` with a fresh Ident. If `x ∉ Alloc` occurred in the
answer, the transposition `π = (x y)` with `y` fresh fixes `Alloc ⊇ live(F) ∪
idents(Q) ∪ idents(args)`, so it fixes the structure, the query and the parameters;
by exact equivariance the answer is π-closed, so `y` would occur in it too —
contradicting freshness.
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

/-- Every genesis Ident is allocated in every reachable state (Model-C4.5). -/
theorem gen_alloc_of_steps {σ σ' : St} (h : Steps σ σ') (h0 : ∀ i ∈ genesisIds, i ∈ σ.alloc) :
    ∀ i ∈ genesisIds, i ∈ σ'.alloc := by
  induction h with
  | refl => exact h0
  | tail _ s ih => exact fun i hi => Persist.step_alloc_mono s i (ih i hi)

theorem gen_alloc {σ : St} (hR : Reachable σ) : ∀ i ∈ genesisIds, i ∈ σ.alloc :=
  gen_alloc_of_steps hR (fun i hi => hi)

/-- **Core lemma**: an answer computed on a structure and parameters fixed by every
permutation fixing `D ⊇ Gen ∪ idents(Q)` names only Idents of `D`. -/
theorem evalQ_idents_closed {S : Struct} {P : Params} {q : Query} {D : List Nat}
    (hGD : ∀ i ∈ genesisIds, i ∈ D)
    (hS : ∀ π : Nat → Nat, PermFixGen π → (∀ i ∈ D, π i = i) → ∀ r, S (r.ren π) = renLL π (S r))
    (hP : ∀ π : Nat → Nat, (∀ i ∈ D, π i = i) → renP π P = P)
    (hq : ∀ i ∈ Query.idents q, i ∈ D) :
    ∀ t ∈ evalQ q S P, ∀ x ∈ valIds t, x ∈ D := by
  intro t ht x hx
  refine Classical.byContradiction (fun hxD => ?_)
  obtain ⟨y, hy⟩ := exists_fresh (D ++ (evalQ q S P).flatMap valIds ++ [x])
  have hyD : y ∉ D := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyA : y ∉ (evalQ q S P).flatMap valIds := fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
  have hyx : y ≠ x := fun h => hy (List.mem_append_right _ (by simp [h]))
  have hπ : PermFixGen (swapF x y) :=
    swapF_perm (fun h => hxD (hGD _ h)) (fun h => hyD (hGD _ h))
  have hfix : ∀ i ∈ D, swapF x y i = i := by
    intro i hi
    have h1 : i ≠ x := fun e => hxD (e ▸ hi)
    have h2 : i ≠ y := fun e => hyD (e ▸ hi)
    simp [swapF, h1, h2]
  have key := evalQ_ren hπ.1 (hS _ hπ hfix) q P
  have hqf : Query.ren (swapF x y) q = q := by
    rw [Query.ren_congr_idents (g := @_root_.id Nat) (fun i hi => hfix i (hq i hi)), Query.ren_id]
  rw [hqf, hP _ hfix] at key
  have hmem : t.map (Val.ren (swapF x y)) ∈ evalQ q S P := by
    rw [key]; exact List.mem_map.2 ⟨t, ht, rfl⟩
  have hyv : swapF x y x ∈ valIds (t.map (Val.ren (swapF x y))) := valIds_ren hx
  have hsx : swapF x y x = y := by simp [swapF]
  rw [hsx] at hyv
  exact hyA (List.mem_flatMap.2 ⟨_, hmem, hyv⟩)

theorem facts_fix_alloc {σ : St} (hR : Reachable σ) {π : Nat → Nat} (hfix : ∀ i ∈ σ.alloc, π i = i) :
    σ.F.map (Fact.ren π) = σ.F :=
  facts_fix (fun i hi => hfix i (inv_id hR i hi))

theorem renP_obs_fix {π : Nat → Nat} {args : List Val} (p : Nat) (h : ∀ i ∈ argIds args, π i = i) :
    renP π (⟨args, [], [], .prin p, none⟩ : Params) = ⟨args, [], [], .prin p, none⟩ := by
  have ha : args.map (Val.ren π) = args := by
    refine (List.map_congr_left (fun v hv => ?_)).trans (List.map_id args)
    cases v with
    | id i =>
      show Val.id (π i) = Val.id i
      rw [h i (List.mem_filterMap.2 ⟨.id i, hv, rfl⟩)]
    | _ => rfl
  simp only [renP, ha, List.map_nil, Option.map_none]
  rfl

/-- **MC-T28(a), observer clause, repaired (`obs_idents_alloc`), observer context.**
For every reachable σ, every `H ⊆ Alloc_σ` (e.g. `V_K[θ]`), every query Q and
arguments with `idents(Q) ∪ idents(args) ⊆ Alloc_σ`: every Ident in the answer
`evalQ(Q, progS σ.F H, args)` is in `Alloc_σ`. -/
theorem obs_idents_alloc {σ : St} (hR : Reachable σ) (H : List Nat) (hH : ∀ h ∈ H, h ∈ σ.alloc)
    (q : Query) (args : List Val)
    (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (ha : ∀ i ∈ argIds args, i ∈ σ.alloc) :
    ∀ t ∈ evalQ q (progS σ.F H) (obsParams args), ∀ x ∈ valIds t, x ∈ σ.alloc := by
  refine evalQ_idents_closed (gen_alloc hR) (fun π hπ hfix r => ?_) (fun π hfix => ?_) hq
  · have h := progS_ren hπ.1 σ.F H r
    rwa [facts_fix_alloc hR hfix, nat_fix (fun i hi => hfix i (hH i hi))] at h
  · exact renP_obs_fix 0 (fun i hi => hfix i (ha i hi))

/-- **MC-T28(a), observer clause, repaired, on the plain state structure** (the form
of F-014's counterexample), any principal. -/
theorem obs_idents_alloc_st {σ : St} (hR : Reachable σ) (q : Query) (args : List Val) (p : Nat)
    (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (ha : ∀ i ∈ argIds args, i ∈ σ.alloc) :
    ∀ t ∈ evalQ q (stS σ.F) ⟨args, [], [], .prin p, none⟩, ∀ x ∈ valIds t, x ∈ σ.alloc := by
  refine evalQ_idents_closed (gen_alloc hR) (fun π hπ hfix r => ?_) (fun π hfix => ?_) hq
  · have h := rows_ren hπ.1 σ.F r.head
    rw [facts_fix_alloc hR hfix] at h
    show rows σ.F (r.ren π).head = renLL π (rows σ.F r.head)
    cases r <;> exact h
  · exact renP_obs_fix p (fun i hi => hfix i (ha i hi))

namespace Cex

/-- A query whose output is the allocated genesis Ident `1`. -/
def qConstA : Query := ⟨[], [.const (.id 1)], .eq (.const (.int 0)) (.const (.int 0))⟩

/-- **Non-vacuity of the repaired clause**: at the reachable `genesis`, the premise
`idents(Q) ⊆ Alloc` holds for `qConstA`, and the answer contains an Ident (`1`), which
the theorem places in `Alloc`. The unrepaired counterexample (`qConst`, Ident `999`)
violates exactly the added premise. -/
theorem observer_repaired_instance :
    Reachable genesis ∧ (∀ i ∈ Query.idents qConstA, i ∈ (genesis : St).alloc) ∧
    [Val.id 1] ∈ evalQ qConstA (stS (genesis : St).F) ⟨[], [], [], .prin 1, none⟩ ∧
    ¬ (∀ i ∈ Query.idents C45.Cex.qConst, i ∈ (genesis : St).alloc) := by
  refine ⟨reachable_genesis, by decide, by decide, by decide⟩

end Cex

end Quintessence.C45.Acc
