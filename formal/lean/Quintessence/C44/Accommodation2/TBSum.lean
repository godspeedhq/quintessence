import Quintessence.C44.Accommodation2.TBEval

/-!
# `K_tb`: the `Total` constraint `C_tot` (with its L₀ `sum` term), evaluated symbolically (F-015)

Status: **Machine-checked.** On every structure whose `Row^post` rows are
`(Ident, Str, Int)` triples and whose `Total^post` rows are `(Int)` singletons,
`C_tot` holds iff (no rows and no total) or the total is the unique `Total` value and
equals `Σ_{t ∈ set(Row)} val(t)` (`sumSet vOf`). The sum is over the local domain's
sorted triples, which are duplicate-free, so it equals the sum over the set of rows.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc

theorem nodup_flatMap_cons {α : Type} : ∀ {l : List α} {L : List (List α)}, l.Nodup → L.Nodup →
    (l.flatMap (fun v => L.map (v :: ·))).Nodup
  | [], _, _, _ => List.nodup_nil
  | v :: l, L, hl, hL => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b h e => h (List.cons.inj e).2) hL, nodup_flatMap_cons hl.2 hL, ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨t', _, e⟩ := List.mem_map.1 hb
    have := (List.cons.inj e).1
    subst this
    exact hl.1 hw

theorem domS_nodup {D : List Val} {N : Nat} {s : Srt} (hs : s ≠ .num) (hD : D.Nodup) : (domS D N s).Nodup := by
  unfold domS
  rw [if_neg hs]
  exact hD.sublist List.filter_sublist

theorem tuples_nodup {D : List Val} {N : Nat} (hD : D.Nodup) :
    ∀ ss : List Srt, (∀ s ∈ ss, s ≠ .num) → (tuples D N ss).Nodup
  | [], _ => by simp [tuples]
  | s :: ss, h => by
    simp only [tuples]
    exact nodup_flatMap_cons (domS_nodup (h s (by simp)) hD)
      (tuples_nodup hD ss (fun s' hs' => h s' (by simp [hs'])))

/-- Typed `Row` rows: `(Ident, Str, Int)` triples. -/
def Typ3 (X : List (List Val)) : Prop := ∀ t ∈ X, ∃ i k v, t = [Val.id i, .str k, .int v]
/-- Typed `Total` rows: `(Int)` singletons. -/
def Typ1 (X : List (List Val)) : Prop := ∀ t ∈ X, ∃ z, t = [Val.int z]

theorem sum_rows {D : List Val} {N : Nat} {S : Struct} {P : Params} {R : Nat} {env : Nat → Val}
    (hD : D.Nodup) (hR : Typ3 (S (.post R))) (hDR : ∀ t ∈ S (.post R), ∀ v ∈ t, v ∈ D) :
    sumI ((tuples D N [.ident, .str, .int]).map (fun a =>
      if evalD D N S P (at3 .post R (.var 0) (.var 1) (.var 2)) (bindL env [0, 1, 2] a) ρ0
      then (evalT P (bindL env [0, 1, 2] a) (.var 2)).toInt else 0)) = sumSet vOf (S (.post R)) := by
  have hc : (tuples D N [.ident, .str, .int]).map (fun a =>
      if evalD D N S P (at3 .post R (.var 0) (.var 1) (.var 2)) (bindL env [0, 1, 2] a) ρ0
      then (evalT P (bindL env [0, 1, 2] a) (.var 2)).toInt else 0) =
      (tuples D N [.ident, .str, .int]).map (fun a => if decide (a ∈ S (.post R)) then vOf a else 0) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨a0, h0, a1, h1, a2, h2, rfl⟩ := tuples_three.1 ha
    obtain ⟨i, rfl⟩ := srt_id (domS_id.1 h0).2
    obtain ⟨k, rfl⟩ := srt_str (domS_str.1 h1).2
    obtain ⟨z, rfl⟩ := srt_int (domS_int.1 h2).2
    simp [at3, evalD, atomIn, bindL, setE, evalT, noBot, Val.isBot, vOf, Val.toInt]
  rw [hc, sumI_map_ite]
  unfold sumSet
  apply sumI_perm
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup ((tuples_nodup hD _ (by decide)).sublist List.filter_sublist) (nodup_dedup _)).2
  intro a
  rw [List.mem_filter, mem_dedup, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨i, k, v, rfl⟩ := hR _ h
    exact tuples_three.2 ⟨.id i, domS_id.2 ⟨hDR _ h _ (by simp), rfl⟩, .str k, domS_str.2 ⟨hDR _ h _ (by simp), rfl⟩,
      .int v, domS_int.2 ⟨hDR _ h _ (by simp), rfl⟩, rfl⟩

section CTot
variable {D : List Val} {N : Nat} {S : Struct} {P : Params} {R T : Nat}

theorem evalD_conj_eq (A B : Formula) (env ρ) : evalD D N S P (.conj A B) env ρ = (evalD D N S P A env ρ && evalD D N S P B env ρ) := rfl
theorem evalD_disj_eq (A B : Formula) (env ρ) : evalD D N S P (.disj A B) env ρ = (evalD D N S P A env ρ || evalD D N S P B env ρ) := rfl
theorem evalD_neg_eq (A : Formula) (env ρ) : evalD D N S P (.neg A) env ρ = !evalD D N S P A env ρ := rfl
theorem evalD_ex_eq (x : Nat) (s : Srt) (A : Formula) (env ρ) : evalD D N S P (.ex x s A) env ρ = (domS D N s).any (fun v => evalD D N S P A (setE env x v) ρ) := rfl

theorem evalD_someRow (env : Nat → Val) (ρ) (hR : Typ3 (S (.post R))) (hDR : ∀ t ∈ S (.post R), ∀ v ∈ t, v ∈ D) :
    evalD D N S P (.ex 0 .ident (.ex 1 .str (.ex 2 .int (at3 .post R (.var 0) (.var 1) (.var 2))))) env ρ = true ↔
      S (.post R) ≠ [] := by
  simp only [at3, evalD, List.any_eq_true, List.map, evalT, atomIn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, b, _, c, _, _, hm⟩ he
    rw [he] at hm; simp at hm
  · intro hne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨i, k, w, rfl⟩ := hR t ht
    refine ⟨.id i, domS_id.2 ⟨hDR _ ht _ (by simp), rfl⟩, .str k, domS_str.2 ⟨hDR _ ht _ (by simp), rfl⟩,
      .int w, domS_int.2 ⟨hDR _ ht _ (by simp), rfl⟩, ?_, ?_⟩
    · simp [setE, noBot, Val.isBot]
    · simpa [setE] using ht

theorem evalD_someTot (env : Nat → Val) (ρ) (hT : Typ1 (S (.post T))) (hDT : ∀ z, [Val.int z] ∈ S (.post T) → Val.int z ∈ D) :
    evalD D N S P (.ex 3 .int (at1 .post T (.var 3))) env ρ = true ↔ S (.post T) ≠ [] := by
  simp only [at1, evalD, List.any_eq_true, List.map, evalT, atomIn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, _, hm⟩ he
    rw [he] at hm; simp at hm
  · intro hne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨z, rfl⟩ := hT t ht
    refine ⟨.int z, domS_int.2 ⟨hDT z ht, rfl⟩, ?_, ?_⟩
    · simp [setE, noBot, Val.isBot]
    · simpa [setE] using ht

theorem evalD_totBody (env : Nat → Val) (ρ) {x : Val} (hx : x.srt? = some .int) (hDn : D.Nodup)
    (hR : Typ3 (S (.post R))) (hDR : ∀ t ∈ S (.post R), ∀ v ∈ t, v ∈ D)
    (hDT : ∀ z, [Val.int z] ∈ S (.post T) → Val.int z ∈ D) :
    evalD D N S P (.conj (at1 .post T (.var 3))
      (.conj (.all 4 .int (.disj (.neg (at1 .post T (.var 4))) (.eq (.var 4) (.var 3))))
        (.sum (.var 3) [(0, .ident), (1, .str), (2, .int)] (.var 2) (at3 .post R (.var 0) (.var 1) (.var 2)))))
      (setE env 3 x) ρ = true ↔
      ∃ z, x = .int z ∧ [Val.int z] ∈ S (.post T) ∧ (∀ z', [Val.int z'] ∈ S (.post T) → z' = z) ∧
        z = sumSet vOf (S (.post R)) := by
  obtain ⟨z, rfl⟩ := srt_int hx
  have hs := sum_rows (N := N) (P := P) (env := setE env 3 (.int z)) (S := S) (R := R) hDn hR hDR
  have e1 : evalD D N S P (at1 .post T (.var 3)) (setE env 3 (.int z)) ρ = true ↔ [Val.int z] ∈ S (.post T) := by
    simp [at1, evalD, atomIn, evalT, setE, noBot, Val.isBot]
  have e2 : evalD D N S P (.all 4 .int (.disj (.neg (at1 .post T (.var 4))) (.eq (.var 4) (.var 3))))
      (setE env 3 (.int z)) ρ = true ↔ ∀ z', [Val.int z'] ∈ S (.post T) → z' = z := by
    simp only [at1, evalD, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.map, evalT, atomIn,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro H z' hz'
      have := H (.int z') (domS_int.2 ⟨hDT z' hz', rfl⟩)
      simpa [setE, noBot, Val.isBot, hz'] using this
    · intro H y hy
      obtain ⟨w, rfl⟩ := srt_int (domS_int.1 hy).2
      by_cases hw : [Val.int w] ∈ S (.post T)
      · have := H w hw; subst this
        right; simp [setE, Val.isBot]
      · left; right; simpa [setE] using hw
  have e3 : evalD D N S P (.sum (.var 3) [(0, .ident), (1, .str), (2, .int)] (.var 2)
      (at3 .post R (.var 0) (.var 1) (.var 2))) (setE env 3 (.int z)) ρ = true ↔ z = sumSet vOf (S (.post R)) := by
    have hρ : ∀ a, evalD D N S P (at3 .post R (.var 0) (.var 1) (.var 2)) (bindL (setE env 3 (.int z)) [0, 1, 2] a) ρ =
        evalD D N S P (at3 .post R (.var 0) (.var 1) (.var 2)) (bindL (setE env 3 (.int z)) [0, 1, 2] a) ρ0 := by
      intro a; simp [at3, evalD]
    simp only [evalD, List.map, hρ]
    rw [hs]
    simp [evalT, setE]
  rw [evalD_conj_eq, Bool.and_eq_true, evalD_conj_eq, Bool.and_eq_true, e1, e2, e3]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨z, rfl, a, b, c⟩
  · rintro ⟨z', e, a, b, c⟩; cases e; exact ⟨a, b, c⟩

theorem evalD_cTot_iff (hDn : D.Nodup) (hR : Typ3 (S (.post R))) (hT : Typ1 (S (.post T)))
    (hDR : ∀ t ∈ S (.post R), ∀ v ∈ t, v ∈ D) (hDT : ∀ z, [Val.int z] ∈ S (.post T) → Val.int z ∈ D) :
    evalD D N S P (cTotF R T) env0 ρ0 = true ↔ (S (.post R) = [] ∧ S (.post T) = []) ∨
      ∃ z, [Val.int z] ∈ S (.post T) ∧ (∀ z', [Val.int z'] ∈ S (.post T) → z' = z) ∧
        z = sumSet vOf (S (.post R)) := by
  have hA := evalD_someRow (N := N) (P := P) env0 ρ0 hR hDR
  have hB := evalD_someTot (N := N) (P := P) (T := T) env0 ρ0 hT hDT
  unfold cTotF
  rw [evalD_disj_eq, evalD_conj_eq, evalD_neg_eq, evalD_neg_eq, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.not_eq_true', evalD_ex_eq 3 .int (.conj _ _), List.any_eq_true]
  apply or_congr
  · rw [← Bool.not_eq_true, ← Bool.not_eq_true (evalD D N S P (Formula.ex 3 _ _) _ _), hA, hB]
    simp
  · constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨z, e, a, b, c⟩ := (evalD_totBody env0 ρ0 (domS_int.1 hx).2 hDn hR hDR hDT).1 h
      exact ⟨z, a, b, c⟩
    · rintro ⟨z, a, b, c⟩
      exact ⟨.int z, domS_int.2 ⟨hDT z a, rfl⟩, (evalD_totBody env0 ρ0 rfl hDn hR hDR hDT).2 ⟨z, rfl, a, b, c⟩⟩

end CTot

theorem eval_cTot_iff {R T : Nat} {S : Struct} {P : Params} (hR : Typ3 (S (.post R))) (hT : Typ1 (S (.post T))) :
    eval (cTotF R T) S P = true ↔ (S (.post R) = [] ∧ S (.post T) = []) ∨
      ∃ z, [Val.int z] ∈ S (.post T) ∧ (∀ z', [Val.int z'] ∈ S (.post T) → z' = z) ∧
        z = sumSet vOf (S (.post R)) := by
  have rR : Ref.post R ∈ (cTotF R T).refs := by simp [cTotF, at1, at3, Formula.refs]
  have rT : Ref.post T ∈ (cTotF R T).refs := by simp [cTotF, at1, at3, Formula.refs]
  have hDR : ∀ t ∈ S (.post R), ∀ v ∈ t, v ∈ dom (cTotF R T) [] S P := by
    intro t ht v hv
    obtain ⟨i, k, w, rfl⟩ := hR t ht
    exact mem_dom_of_row rR ht hv (by simp at hv; rcases hv with rfl | rfl | rfl <;> rfl)
  have hDT : ∀ z, [Val.int z] ∈ S (.post T) → Val.int z ∈ dom (cTotF R T) [] S P :=
    fun z hz => mem_dom_of_row rT hz (by simp) rfl
  exact evalD_cTot_iff (nodup_dedup _) hR hT hDR hDT

end Quintessence.C44.Acc2
