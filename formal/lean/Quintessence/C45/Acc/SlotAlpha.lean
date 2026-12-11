import Quintessence.C45.Acc.Defs
import Quintessence.C44.Accommodation2.ThGKV

/-!
# `resolveR_slot_alpha` and the meta-commit halves of MC-T2b(a), MC-T2c, MC-T28(b) (F-017)

Status: **Machine-checked.**

* **`resolveR_slot_alpha`** (C-4.4 §1.6 N7; C-4.6 row C-6-PH-CODE, B-PH): placeholder
  resolution is invariant under every injective renaming ζ of Idents that fixes the
  batch's literals `litsR ops` — so ζ may move slot names (batch-slot keys), together
  with their occurrences inside codes and constraints:
  `resolveR (ops.map (MetaOpR.ren ζ)) M = resolveR ops M`.
  Corollaries `metaCommitR_slot_alpha`, `metaCommitR5_slot_alpha`.
* **MC-T2c, meta half, on Model-C4.5** (`metaCommitR5_ren`, B-T2c-meta): for every
  injective π fixing `Gen`, every state, batch and mint list,
  `metaCommitR5 (π·σ) p (π·ops) (π·M) = MRes.ren5 π (metaCommitR5 σ p ops M)`, where
  `MRes.ren5` renames `ok` payloads and leaves the `install` **index** list unchanged
  (C-4.5 S1). Covers every result (ok and each failure). Route: F-015's
  `metaCommitR_ren` and `guardIdx_ren`.
* **`reachable_ren`** (B-T2c-reach): `Reachable σ → Reachable (π·σ)` for every
  permutation π fixing `Gen`, on Model-C4.5.
* **MC-T2b(a), meta half** (`mintRenamingR`, Model-C4.4; `mintRenamingR5`,
  Model-C4.5; B-T2b-a-meta): for every state σ, batch, mint list M and permutation ζ
  fixing `Gen ∪ Alloc ∪ live(F) ∪ lits(κ)`: the result with `ζ(M)` **equals** the
  ζ-image of the result with M. This is where `resolveR_slot_alpha` is needed: ζ may
  move slot names, so `ζ·ops ≠ ops` (vector `Cex.mint_renaming_repaired`).
* **MC-T28(b), meta half** (`fail_label_choice_indep_meta`, B-T28b-meta): on every
  state with `Gen ⊆ Alloc` (every reachable state), two admissible mint lists give the
  same failure, with **equal** payload, if either gives a failure.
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

/-! ## `resolveR_slot_alpha` -/

section Alpha
variable {ζ : Nat → Nat}

/-- Renaming the keys of a substitution. -/
def rkeys (ζ : Nat → Nat) (rs : List (Nat × Nat)) : List (Nat × Nat) := rs.map (fun e => (ζ e.1, e.2))

theorem resSub_keys (prev : List (List Nat)) : ∀ sub : List (Nat × PH),
    resSub prev (sub.map (fun e => (ζ e.1, e.2))) = (resSub prev sub).map (rkeys ζ)
  | [] => rfl
  | e :: sub => by
    have ih := resSub_keys prev sub
    unfold resSub at ih ⊢
    simp only [List.map_cons, List.mapM_cons]
    cases PH.res prev e.2 with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih]
      cases List.mapM (fun e => (PH.res prev e.2).map (fun y => (e.1, y))) sub <;> rfl

theorem resSub_fst (prev : List (List Nat)) : ∀ (sub : List (Nat × PH)) (rs : List (Nat × Nat)),
    resSub prev sub = some rs → rs.map Prod.fst = subKeys sub
  | [], rs, h => by
    simp only [resSub, List.mapM_nil] at h
    cases h; rfl
  | e :: sub, rs, h => by
    have ih := resSub_fst prev sub
    unfold resSub at h ih
    simp only [List.mapM_cons] at h
    cases hy : PH.res prev e.2 with
    | none => simp [hy] at h
    | some y =>
      cases hr : List.mapM (fun e => (PH.res prev e.2).map (fun y => (e.1, y))) sub with
      | none => simp [hy, hr] at h
      | some rs' =>
        simp only [hy, hr, Option.map_some] at h
        have h' : some ((e.1, y) :: rs') = some rs := h
        cases h'
        simp only [List.map_cons, subKeys] at ih ⊢
        rw [ih rs' hr]

theorem lookup_rkeys (hζ : ∀ a b, ζ a = ζ b → a = b) (rs : List (Nat × Nat)) (x : Nat) :
    (rkeys ζ rs).lookup (ζ x) = rs.lookup x := by
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : x = a
    · subst h; simp [rkeys, List.lookup]
    · have h' : (ζ x == ζ a) = false := by simpa using fun e => h (hζ _ _ e)
      have h'' : (x == a) = false := by simpa using h
      simp only [rkeys, List.map_cons, List.lookup, h', h''] at ih ⊢
      exact ih

theorem lookup_none_not_mem {rs : List (Nat × Nat)} {x : Nat} (h : rs.lookup x = none) :
    x ∉ rs.map Prod.fst := by
  induction rs with
  | nil => simp
  | cons e rs ih =>
    obtain ⟨a, b⟩ := e
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h
    · have h'' : (x == a) = false := by simpa using hx
      simp only [List.lookup, h''] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hx, ih h⟩

theorem substF_rkeys (hζ : ∀ a b, ζ a = ζ b → a = b) (rs : List (Nat × Nat)) (x : Nat)
    (hx : x ∉ rs.map Prod.fst → ζ x = x) : substF (rkeys ζ rs) (ζ x) = substF rs x := by
  unfold substF
  rw [lookup_rkeys hζ]
  cases h : rs.lookup x with
  | some y => rfl
  | none => exact hx (lookup_none_not_mem h)

theorem subst_comp_eq (hζ : ∀ a b, ζ a = ζ b → a = b) {rs : List (Nat × Nat)} {sub : List (Nat × PH)}
    (hk : rs.map Prod.fst = subKeys sub) {ids : List Nat}
    (hfix : ∀ i ∈ ids.filter (fun x => !decide (x ∈ subKeys sub)), ζ i = i) :
    ∀ i ∈ ids, (substF (rkeys ζ rs) ∘ ζ) i = substF rs i := by
  intro i hi
  refine substF_rkeys hζ rs i (fun hn => hfix i (List.mem_filter.2 ⟨hi, ?_⟩))
  rw [hk] at hn
  simpa using hn

theorem sub_ren_fix {sub : List (Nat × PH)} (h : ∀ i ∈ subLits sub, ζ i = i) :
    sub.map (fun e => (ζ e.1, e.2.ren ζ)) = sub.map (fun e => (ζ e.1, e.2)) := by
  refine List.map_congr_left (fun e he => ?_)
  rw [PH.ren_fix (fun i hi => h i (List.mem_flatMap.2 ⟨e, he, hi⟩))]

theorem resolveOneR_slot_alpha (hζ : ∀ a b, ζ a = ζ b → a = b) (prev : List (List Nat)) (mine : List Nat)
    (op : MetaOpR) (hfix : ∀ i ∈ op.litIdents, ζ i = i) :
    resolveOneR prev mine (MetaOpR.ren ζ op) = resolveOneR prev mine op := by
  cases op with
  | base op =>
    show resolveOne prev mine (MetaOpP.ren ζ op) = resolveOne prev mine op
    rw [MetaOpP.ren_fix hfix]
  | installOpS code sub =>
    have hs : ∀ i ∈ subLits sub, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
    have hc : ∀ i ∈ (code.idents L0).filter (fun x => !decide (x ∈ subKeys sub)), ζ i = i :=
      fun i hi => hfix i (List.mem_append_left _ hi)
    show resolveOneR prev mine (.installOpS (Code.ren ζ code) (sub.map (fun e => (ζ e.1, e.2.ren ζ)))) = _
    rw [sub_ren_fix hs]
    rcases mine with _ | ⟨o, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOneR, resSub_keys]
      cases hr : resSub prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.map_some, Code.ren_comp]
        rw [Code.ren_congr_idents (subst_comp_eq hζ (resSub_fst prev sub rs hr) hc)]
    · rfl
  | installGuardS code sub g =>
    have hs : ∀ i ∈ subLits sub, ζ i = i :=
      fun i hi => hfix i (List.mem_append_left _ (List.mem_append_right _ hi))
    have hc : ∀ i ∈ (Formula.idents code).filter (fun x => !decide (x ∈ subKeys sub)), ζ i = i :=
      fun i hi => hfix i (List.mem_append_left _ (List.mem_append_left _ hi))
    have hg : g.ren ζ = g := PH.ren_fix (fun i hi => hfix i (List.mem_append_right _ hi))
    show resolveOneR prev mine (.installGuardS (Formula.ren ζ code) (sub.map (fun e => (ζ e.1, e.2.ren ζ))) (g.ren ζ)) = _
    rw [sub_ren_fix hs, hg]
    rcases mine with _ | ⟨c, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOneR, resSub_keys]
      cases hr : resSub prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.map_some, Option.bind_some, Formula.ren_comp]
        rw [Formula.ren_congr_idents (subst_comp_eq hζ (resSub_fst prev sub rs hr) hc)]
    · rfl

theorem resolveGoR_slot_alpha (hζ : ∀ a b, ζ a = ζ b → a = b) :
    ∀ (ops : List MetaOpR) (prev : List (List Nat)) (i : Nat) (M : List Nat), (∀ x ∈ litsR ops, ζ x = x) →
      resolveGoR prev i (ops.map (MetaOpR.ren ζ)) M = resolveGoR prev i ops M
  | [], _, _, _, _ => rfl
  | op :: ops, prev, i, M, hfix => by
    have h1 : ∀ x ∈ op.litIdents, ζ x = x := fun x hx => hfix x (List.mem_append_left _ hx)
    have h2 : ∀ x ∈ litsR ops, ζ x = x := fun x hx => hfix x (List.mem_append_right _ hx)
    simp only [List.map_cons, resolveGoR, C44.ThG.nMintsR_ren, resolveOneR_slot_alpha hζ _ _ op h1,
      resolveGoR_slot_alpha hζ ops _ _ _ h2]

/-- **`resolveR_slot_alpha`** (C-4.4 §1.6 N7): resolution is invariant under every
injective renaming of Idents that fixes the batch's literals; in particular under
renaming the slot names apart, with their occurrences inside codes. -/
theorem resolveR_slot_alpha (hζ : ∀ a b, ζ a = ζ b → a = b) (ops : List MetaOpR) (M : List Nat)
    (hfix : ∀ x ∈ litsR ops, ζ x = x) :
    resolveR (ops.map (MetaOpR.ren ζ)) M = resolveR ops M :=
  resolveGoR_slot_alpha hζ ops [] 0 M hfix

theorem litsR_fix (hζ : ∀ a b, ζ a = ζ b → a = b) {ops : List MetaOpR} (hfix : ∀ x ∈ litsR ops, ζ x = x) :
    litsR (ops.map (MetaOpR.ren ζ)) = litsR ops := by
  rw [C44.ThG.litsR_ren hζ, nat_fix hfix]

theorem admissibleMR_slot_alpha (hζ : ∀ a b, ζ a = ζ b → a = b) (σ : St) {ops : List MetaOpR} (M : List Nat)
    (hfix : ∀ x ∈ litsR ops, ζ x = x) :
    admissibleMR σ (ops.map (MetaOpR.ren ζ)) M = admissibleMR σ ops M := by
  unfold admissibleMR
  rw [litsR_fix hζ hfix, List.map_map]
  simp only [Function.comp_def, C44.ThG.nMintsR_ren]

theorem metaCommitR_slot_alpha (hζ : ∀ a b, ζ a = ζ b → a = b) (σ : St) (p : Nat) {ops : List MetaOpR}
    (M : List Nat) (hfix : ∀ x ∈ litsR ops, ζ x = x) :
    metaCommitR σ p (ops.map (MetaOpR.ren ζ)) M = metaCommitR σ p ops M := by
  unfold metaCommitR
  rw [admissibleMR_slot_alpha hζ σ M hfix, resolveR_slot_alpha hζ ops M hfix]

theorem metaCommitR5_slot_alpha (hζ : ∀ a b, ζ a = ζ b → a = b) (σ : St) (p : Nat) {ops : List MetaOpR}
    (M : List Nat) (hfix : ∀ x ∈ litsR ops, ζ x = x) :
    metaCommitR5 σ p (ops.map (MetaOpR.ren ζ)) M = metaCommitR5 σ p ops M := by
  unfold metaCommitR5
  rw [admissibleMR_slot_alpha hζ σ M hfix, resolveR_slot_alpha hζ ops M hfix]

end Alpha

/-! ## MC-T2c, meta half, on Model-C4.5 -/

/-- Renaming of a Model-C4.5 meta-commit result: `ok` payloads are renamed; the
`install` payload is a list of operation **indices** and is not (C-4.5 S1). -/
def MRes.ren5 (π : Nat → Nat) : MRes Formula Query → MRes Formula Query
  | .ok σ M => .ok (State.ren π σ) (M.map π)
  | r => r

section Ren
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem guardIdx_ren (C : List Nat) : ∀ (i : Nat) (ops : List (MetaOp Formula Query)),
    guardIdx (C.map π) i (ops.map (MetaOp.ren π)) = guardIdx C i ops
  | _, [] => rfl
  | i, op :: ops => by
    have ih := guardIdx_ren C (i + 1) ops
    cases op with
    | installGuard c code g =>
      simp only [List.map_cons, MetaOp.ren, guardIdx, ih, mem_mapπ_iff hπ]
    | _ => simp only [List.map_cons, MetaOp.ren, guardIdx, ih]

variable (hG : ∀ i ∈ genesisIds, π i = i)
include hG

/-- **MC-T2c for Model-C4.5 meta-commits (`metaCommitR5_ren`)**, every state, every
batch, every result (ok and every failure). -/
theorem metaCommitR5_ren (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    metaCommitR5 (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) = MRes.ren5 π (metaCommitR5 σ p ops M) := by
  rw [metaCommitR5_eq, metaCommitR5_eq, C44.ThG.metaCommitR_ren hπ hG]
  unfold liftIdxR
  rw [C44.ThG.resolveR_ren hπ]
  cases hr : resolveR ops M with
  | error i =>
    simp only [Except.map]
    have e : metaCommitR σ p ops M = (if !admissibleMR σ ops M then .inadmissible else .unauthorized i) := by
      unfold metaCommitR; rw [hr]
    rw [e]; split <;> rfl
  | ok ops' =>
    simp only [Except.map]
    cases metaCommitR σ p ops M with
    | install C => simp only [MRes.ren, liftIdx, MRes.ren5, guardIdx_ren hπ]
    | _ => rfl

end Ren

/-- **MC-T2c, meta half, in C-4.5's `MResEquiv` form** (`coreEquivariantR`). -/
theorem coreEquivariantR (π : Nat → Nat) (hP : PermFixGen π) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) :
    metaCommitR5 (State.ren π σ) p (ops.map (MetaOpR.ren π)) (M.map π) = MRes.ren5 π (metaCommitR5 σ p ops M) :=
  metaCommitR5_ren hP.1 hP.2.2 σ p ops M

/-! ## `reachable_ren` (B-T2c-reach) -/

theorem step_ren {π : Nat → Nat} (hP : PermFixGen π) {σ σ' : St} (h : Step σ σ') :
    Step (State.ren π σ) (State.ren π σ') := by
  have hP' : Perm π := ⟨hP.1, hP.2.1⟩
  cases h with
  | inv p o args w zf Z outs h =>
    have e := invoke_ren hP.1 hP.2.2 σ p o args w zf (fun e => π (zf (Tg (linv π) e)))
      (fun _ _ e _ => by simp only [C44.ThG.T_li hP'])
    rw [h] at e
    exact .inv p (π o) _ _ _ _ _ e
  | mc p ops M h =>
    have e := metaCommitR5_ren hP.1 hP.2.2 σ p ops M
    rw [h] at e
    exact .mc p _ _ e

theorem steps_ren {π : Nat → Nat} (hP : PermFixGen π) {σ σ' : St} (h : Steps σ σ') :
    Steps (State.ren π σ) (State.ren π σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (step_ren hP s)

/-- **`reachable_ren`** (MC-T2c, `Reachable σ ⇒ Reachable (π·σ)`), Model-C4.5. -/
theorem reachable_ren {π : Nat → Nat} (hP : PermFixGen π) {σ : St} (h : Reachable σ) :
    Reachable (State.ren π σ) := by
  have := steps_ren hP h
  rwa [C44.ThG.genesis_fix hP.2.2] at this

/-! ## MC-T2b(a), meta half -/

/-- **MC-T2b(a) for repaired meta-commits, Model-C4.4 (`mintRenamingR`)**: the
statement `MintRenamingMeta` of Model-C4.3 with `metaCommitR` and `litsR`. The
results are **equal**. -/
theorem mintRenamingR (ζ : Nat → Nat) (hζ : PermFixGen ζ) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, ζ i = i) :
    metaCommitR σ p ops (M.map ζ) = MRes.ren ζ (metaCommitR σ p ops M) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hl : ∀ i ∈ litsR ops, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := C44.ThG.metaCommitR_ren hζ.1 hζ.2.2 σ p ops M
  rw [state_fix hA, metaCommitR_slot_alpha hζ.1 σ p _ hl] at h
  exact h

theorem mintRenamingR_equiv (ζ : Nat → Nat) (hζ : PermFixGen ζ) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, ζ i = i) :
    MResEquiv (metaCommitR σ p ops (M.map ζ)) (MRes.ren ζ (metaCommitR σ p ops M)) := by
  rw [mintRenamingR ζ hζ σ p ops M hfix]; exact MResEquiv.refl _

/-- **MC-T2b(a), meta half, Model-C4.5 (`mintRenamingR5`)**: equal results, the
`install` index list unchanged. -/
theorem mintRenamingR5 (ζ : Nat → Nat) (hζ : PermFixGen ζ) (σ : St) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) (hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsR ops, ζ i = i) :
    metaCommitR5 σ p ops (M.map ζ) = MRes.ren5 ζ (metaCommitR5 σ p ops M) := by
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hl : ∀ i ∈ litsR ops, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have h := metaCommitR5_ren hζ.1 hζ.2.2 σ p ops M
  rw [state_fix hA, metaCommitR5_slot_alpha hζ.1 σ p _ hl] at h
  exact h

/-! ## MC-T28(b), meta half -/

theorem ren5_fail {ζ : Nat → Nat} {r : MRes Formula Query} (hf : (respOf r).isFail = true) :
    MRes.ren5 ζ r = r := by
  cases r <;> simp_all [respOf, MResp.isFail, MRes.ren5]

theorem ren5_isFail {ζ : Nat → Nat} {r : MRes Formula Query} :
    (respOf (MRes.ren5 ζ r)).isFail = (respOf r).isFail := by
  cases r <;> rfl

/-- A product of transpositions maps a list onto a disjoint list of the same length. -/
theorem permOf_onto {M L : List Nat} (hM : M.Nodup) (hL : L.Nodup) (hlen : M.length = L.length)
    (hd : ∀ a ∈ M, ∀ b ∈ L, a ≠ b) : M.map (permOf M L) = L := by
  let T := M.zip L
  have h1 : T.map Prod.fst = M := List.map_fst_zip (by omega)
  have h2 : T.map Prod.snd = L := List.map_snd_zip (by omega)
  have hm := permOf_map T Prod.fst Prod.snd (by rw [h1]; exact hM) (by rw [h2]; exact hL)
    (fun e he e' he' => hd _ (List.of_mem_zip he).1 _ (List.of_mem_zip he').2)
  rw [h1, h2] at hm
  calc M.map (permOf M L) = (T.map Prod.fst).map (permOf M L) := by rw [h1]
    _ = T.map Prod.snd := by rw [List.map_map]; exact List.map_congr_left (fun e he => hm e he)
    _ = L := h2

/-- Relabelling an admissible mint list onto a canonical fresh list `L`. -/
theorem relabel_meta {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat) {ops : List MetaOpR}
    {M L : List Nat} (hadm : admissibleMR σ ops M = true) (hL : L.Nodup) (hlen : M.length = L.length)
    (hLf : ∀ b ∈ L, b ∉ σ.alloc ++ live L0 σ.F ++ litsR ops) (hd : ∀ a ∈ M, ∀ b ∈ L, a ≠ b) :
    metaCommitR5 σ p ops L = MRes.ren5 (permOf M L) (metaCommitR5 σ p ops M) := by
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
  have := mintRenamingR5 (permOf M L) hP σ p ops M hfix
  rwa [permOf_onto hN hL hlen hd] at this

/-- **MC-T28(b), meta half (`fail_label_choice_indep_meta`)**: for every state with
`Gen ⊆ Alloc` and two admissible mint lists, if the result with the first is a
failure, the result with the second is the **same** failure (equal `unauthorized(i)`
and equal `install(I)` index lists). -/
theorem fail_label_choice_indep_meta {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat)
    (ops : List MetaOpR) {M M' : List Nat} (h1 : admissibleMR σ ops M = true) (h2 : admissibleMR σ ops M' = true)
    (hf : (respOf (metaCommitR5 σ p ops M)).isFail = true) :
    metaCommitR5 σ p ops M' = metaCommitR5 σ p ops M := by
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
  have r1 := relabel_meta hGA p h1 hLN hlen1 hLf
    (fun a ha b hb e => hLB b hb (e ▸ List.mem_append_left _ (List.mem_append_right _ ha)))
  have r2 := relabel_meta hGA p h2 hLN hlen2 hLf
    (fun a ha b hb e => hLB b hb (e ▸ List.mem_append_right _ ha))
  rw [ren5_fail hf] at r1
  rw [r1] at r2
  have hf' : (respOf (metaCommitR5 σ p ops M')).isFail = true := by
    rw [← ren5_isFail (ζ := permOf M' L), ← r2]; exact hf
  rw [r2, ren5_fail hf']

/-! ## Vectors -/

namespace Cex

/-- **`Cex.mint_renaming_repaired`** (C-4.6 B-T2b-a-meta): `K_map`'s repaired batch
(the map head as placeholder `#(0,0)` inside `code_put`, slot key `1000`), at
`genesis`, under two admissible mint lists related by `ζ = (7 1000)`. ζ fixes
`Gen ∪ Alloc ∪ live(F) ∪ lits(κ)` but moves the slot name `1000`, so `ζ·ops ≠ ops`
(F-009's `ζ·κ = κ` route does not apply) and `resolveR_slot_alpha` is used. Both
results are `ok`, and the second is the ζ-image of the first. -/
theorem mint_renaming_repaired :
    PermFixGen (swapF 7 1000) ∧
    (∀ i ∈ (genesis : St).alloc ++ live L0 (genesis : St).F ++ litsR KMapRun.script, swapF 7 1000 i = i) ∧
    KMapRun.script.map (MetaOpR.ren (swapF 7 1000)) ≠ KMapRun.script ∧
    admissibleMR genesis KMapRun.script [7, 8, 9, 10] = true ∧
    admissibleMR genesis KMapRun.script [1000, 8, 9, 10] = true ∧
    (∃ σ', metaCommitR5 genesis C44.Acc.pK KMapRun.script [7, 8, 9, 10] = .ok σ' [7, 8, 9, 10]) ∧
    metaCommitR5 genesis C44.Acc.pK KMapRun.script [1000, 8, 9, 10] =
      MRes.ren5 (swapF 7 1000) (metaCommitR5 genesis C44.Acc.pK KMapRun.script [7, 8, 9, 10]) := by
  have hP : PermFixGen (swapF 7 1000) := swapF_perm (by decide) (by decide)
  have hfix : ∀ i ∈ (genesis : St).alloc ++ live L0 (genesis : St).F ++ litsR KMapRun.script,
      swapF 7 1000 i = i := by decide
  have hok := C44.Acc.instantiate_KMap (A := Alloc0) admAlloc_A0
  refine ⟨hP, hfix, fun h => ?_, by decide, by decide, ?_, ?_⟩
  · have := congrArg (List.flatMap MetaOpR.subKeysOf) h
    revert this; decide
  · obtain ⟨m, o1, o2, c, -, hrun, hI⟩ := hok
    have hI0 : instantiate mrunR genesis C44.Acc.KMap Alloc0 = some (C44.Acc.thK 7 8 9 10, C44.Acc.σ0 7 8 9 10) :=
      C44.ThG.alloc0_kmap
    rw [hI0] at hI
    simp only [Option.some.injEq, Prod.mk.injEq] at hI
    obtain ⟨hθ, -⟩ := hI
    simp only [C44.Acc.thK, List.cons.injEq, Option.some.injEq, and_true] at hθ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hθ
    exact ⟨_, metaCommitR5_ok_iff.2 hrun⟩
  · have := mintRenamingR5 (swapF 7 1000) hP genesis C44.Acc.pK KMapRun.script [7, 8, 9, 10] hfix
    exact this

end Cex

end Quintessence.C45.Acc
