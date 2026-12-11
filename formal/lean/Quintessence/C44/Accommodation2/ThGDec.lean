import Quintessence.C44.Accommodation2.ThGRen

/-!
# Th-G (F-015): decoders commute with injective renaming

Status: **Machine-checked.** `Dec.run_ren`: every FS-11.2 decoder commutes with
an injective Ident renaming (exactly, as lists): `dedup`, `mergeSort` (keys are
`Int`/`Str` columns, invariant under renaming, `ltV_ren`), `groupBy`, `colDistinct`.
Plus `OutEq` algebra (symm/trans/ren).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.ThG

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

def DV.ren (π : Nat → Nat) : DV → DV
  | .rels Rs => .rels (Rs.map (renLL π))
  | .rel R => .rel (renLL π R)
  | .out o => .out (SOut.ren π o)

theorem toInt_ren (π : Nat → Nat) (v : Val) : (Val.ren π v).toInt = v.toInt := by cases v <;> rfl

theorem eraseIdx_map' {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp only [List.map_cons, List.eraseIdx_cons_succ, eraseIdx_map' f l i]

theorem getD_rels (π : Nat → Nat) : ∀ (Rs : List (List (List Val))) (k : Nat),
    (Rs.map (renLL π)).getD k [] = renLL π (Rs.getD k [])
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: Rs, k + 1 => by simp only [List.map_cons, List.getD_cons_succ, getD_rels π Rs k]

section D
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem valren_inj : ∀ a b : Val, Val.ren π a = Val.ren π b → a = b := ren_inj hπ

theorem renLL_dedup (R : List (List Val)) : dedup (renLL π R) = renLL π (dedup R) :=
  dedup_map (renL_inj hπ) R

theorem colDistinct_ren (col : Nat) (R : List (List Val)) :
    colDistinct col (renLL π R) = colDistinct col R := by
  unfold colDistinct
  apply decide_eq_decide.2
  unfold renLL
  rw [List.map_map]
  have : (R.map ((fun t => t.getD col Val.bot) ∘ List.map (Val.ren π))) =
      (R.map (fun t => t.getD col Val.bot)).map (Val.ren π) := by
    rw [List.map_map]; apply List.map_congr_left; intro t _
    exact getD_ren t col
  rw [this, nodup_map_inj (valren_inj hπ)]

omit hπ in
theorem keys_ren (ks : List Nat) (t : List Val) :
    ks.map (fun k => (t.map (Val.ren π)).getD k .bot) = (ks.map (fun k => t.getD k .bot)).map (Val.ren π) := by
  rw [List.map_map]; apply List.map_congr_left; intro k _; exact getD_ren t k

theorem groupBy_ren (ks : List Nat) (R : List (List Val)) :
    groupBy ks (renLL π R) = (groupBy ks R).map (fun e => (e.1.map (Val.ren π), renLL π e.2)) := by
  unfold groupBy
  have hk : (renLL π R).map (fun t => ks.map (fun k => t.getD k .bot)) =
      (R.map (fun t => ks.map (fun k => t.getD k .bot))).map (List.map (Val.ren π)) := by
    unfold renLL; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro t _
    simp only [Function.comp_apply, keys_ren]
  rw [hk, dedup_map (renL_inj hπ), List.map_map, List.map_map]
  apply List.map_congr_left
  intro key _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  unfold renLL
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : (List.filter ((fun t => decide (ks.map (fun k => t.getD k .bot) = key.map (Val.ren π))) ∘
      List.map (Val.ren π)) R) = R.filter (fun t => decide (ks.map (fun k => t.getD k .bot) = key)) := by
    apply List.filter_congr; intro t _
    simp only [Function.comp_apply, keys_ren]
    exact decide_eq_decide.2 ⟨renL_inj hπ _ _, fun h => by rw [h]⟩
  rw [hf]
  apply List.map_congr_left; intro t _
  simp only [Function.comp_apply, List.length_map, List.map_map]
  apply List.map_congr_left; intro i _
  exact getD_ren t i

theorem Dec.run_ren : ∀ (d : Dec) (x : DV), d.run (DV.ren π x) = DV.ren π (d.run x)
  | .unit, _ => rfl
  | .out k, .rels Rs => by simp only [DV.ren, Dec.run, getD_rels]
  | .out k, .rel R => rfl
  | .out k, .out o => rfl
  | .set, .rel R => by simp only [DV.ren, Dec.run, renLL_dedup hπ, SOut.ren]
  | .set, .rels _ => rfl
  | .set, .out _ => rfl
  | .proj i, .rel R => by
    simp only [DV.ren, Dec.run, SOut.ren]
    have : (renLL π R).map (fun t => [t.getD i .bot]) = renLL π (R.map (fun t => [t.getD i .bot])) := by
      unfold renLL; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro t _
      simp only [Function.comp_apply, List.map_cons, List.map_nil]
      rw [getD_ren]
    rw [this, renLL_dedup hπ]
  | .proj _, .rels _ => rfl
  | .proj _, .out _ => rfl
  | .single, .rel R => by
    simp only [DV.ren, Dec.run, renLL_dedup hπ]
    unfold renLL
    rcases dedup R with _ | ⟨t, _ | ⟨t2, rest⟩⟩
    · rfl
    · rcases t with _ | ⟨v, _ | ⟨v2, ts⟩⟩ <;> simp only [List.map_cons, List.map_nil] <;> rfl
    · rcases t with _ | ⟨v, _ | ⟨v2, ts⟩⟩ <;> simp only [List.map_cons, List.map_nil] <;> rfl
  | .single, .rels _ => rfl
  | .single, .out _ => rfl
  | .bool, .rel R => by
    simp only [DV.ren, Dec.run, SOut.ren, renLL, List.isEmpty_map]; rfl
  | .bool, .rels _ => rfl
  | .bool, .out _ => rfl
  | .seq pos, .rel R => by
    simp only [DV.ren, Dec.run, renLL_dedup hπ, colDistinct_ren hπ]
    have hm : (renLL π (dedup R)).mergeSort (fun a b => decide (intKey pos a ≤ intKey pos b)) =
        renLL π ((dedup R).mergeSort (fun a b => decide (intKey pos a ≤ intKey pos b))) := by
      unfold renLL
      refine (List.map_mergeSort (fun a _ b _ => ?_)).symm
      show decide (intKey pos a ≤ intKey pos b) =
        decide (intKey pos (a.map (Val.ren π)) ≤ intKey pos (b.map (Val.ren π)))
      unfold intKey; rw [getD_ren, getD_ren, toInt_ren, toInt_ren]
    split
    · simp only [SOut.ren, DV.ren]
      rw [hm]
      unfold renLL
      rw [List.map_map, List.map_map]
      congr 3
      funext t
      exact eraseIdx_map' _ t pos
    · rfl
  | .seq _, .rels _ => rfl
  | .seq _, .out _ => rfl
  | .sort col, .rel R => by
    simp only [DV.ren, Dec.run, renLL_dedup hπ, colDistinct_ren hπ]
    have hm : (renLL π (dedup R)).mergeSort (keyLe col) = renLL π ((dedup R).mergeSort (keyLe col)) := by
      unfold renLL
      refine (List.map_mergeSort (fun a _ b _ => ?_)).symm
      show keyLe col a b = keyLe col (a.map (Val.ren π)) (b.map (Val.ren π))
      unfold keyLe; rw [getD_ren, getD_ren, ltV_ren]
    split
    · simp only [SOut.ren, DV.ren]
      rw [hm]
    · rfl
  | .sort _, .rels _ => rfl
  | .sort _, .out _ => rfl
  | .nestMap ks, .rel R => by
    simp only [DV.ren, Dec.run, renLL_dedup hπ, groupBy_ren hπ, SOut.ren, List.map_map]
  | .nestMap _, .rels _ => rfl
  | .nestMap _, .out _ => rfl
  | .nestSet ks, .rel R => by
    simp only [DV.ren, Dec.run, renLL_dedup hπ, groupBy_ren hπ, SOut.ren, List.map_map]
    congr 2
    unfold renLL
    rw [List.map_map]
    apply List.map_congr_left; intro e _
    simp [List.map_flatten]
  | .nestSet _, .rels _ => rfl
  | .nestSet _, .out _ => rfl
  | .comp d2 d1, x => by
    simp only [Dec.run]
    rw [Dec.run_ren d1 x, Dec.run_ren d2]

theorem Dec.runQ_ren (d : Dec) (R : List (List Val)) : d.runQ (renLL π R) = SOut.ren π (d.runQ R) := by
  unfold Dec.runQ
  rw [show DV.rel (renLL π R) = DV.ren π (.rel R) from rfl, Dec.run_ren hπ]
  cases d.run (.rel R) <;> rfl

end D

/-! ## `OutEq` algebra -/

theorem OutEq.symm {a b : SOut} (h : OutEq a b) : OutEq b a := by
  cases a <;> cases b <;> simp_all [OutEq] <;> exact SetEq.symm h

theorem OutEq.trans {a b c : SOut} (h1 : OutEq a b) (h2 : OutEq b c) : OutEq a c := by
  cases a <;> cases b <;> cases c <;> simp_all [OutEq] <;> exact SetEq.trans h1 h2

theorem OutEq.ren (π : Nat → Nat) {a b : SOut} (h : OutEq a b) : OutEq (SOut.ren π a) (SOut.ren π b) := by
  cases a <;> cases b <;> simp_all [OutEq, SOut.ren] <;> exact SetEq.map _ h

end Quintessence.C44.ThG
