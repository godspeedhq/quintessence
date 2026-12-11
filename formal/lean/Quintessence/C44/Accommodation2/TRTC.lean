import Quintessence.C44.Accommodation2.TRClose

/-!
# L₀'s `TC` is the transitive closure (F-015, MC-T24)

Status: **Machine-checked.** C-4.3-TC (`evalD_tc`) gives only the evaluator's clause
("the path characterisation is not proved here"). This file proves it:

* `ifp_inv`, `ifp_closed`: the IFP iteration with fuel `|cands| + 1` ends in a
  closed stage, and every stage satisfies any invariant preserved by one round;
* `tc_iff`: `b ∈ tcReach cands edge s ↔ TCP cands edge s b` (a path of `edge` steps
  from `s` whose every node after `s` is a candidate);
* `tc_anc`: for typed `Child` rows contained in the local domain, `TC(x, r)` over the
  edge `∃i. Child(b, i, a)` is exactly `AncR C x r`.

It also has the sorted-domain quantifier lemmas (`fa_id`, `ex_id`, …) used by every
symbolic evaluation of the template.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## Sorted local-domain quantifiers -/

section Dom
variable {D : List Val} {N : Nat} {P : Val → Prop}

theorem fa_id : (∀ v, v ∈ domS D N .ident → P v) ↔ ∀ a, Val.id a ∈ D → P (.id a) := by
  constructor
  · intro h a ha; exact h _ (by simp [domS, ha, Val.srt?])
  · intro h v hv; simp [domS] at hv; cases v <;> simp [Val.srt?] at hv; exact h _ hv
theorem fa_str : (∀ v, v ∈ domS D N .str → P v) ↔ ∀ a, Val.str a ∈ D → P (.str a) := by
  constructor
  · intro h a ha; exact h _ (by simp [domS, ha, Val.srt?])
  · intro h v hv; simp [domS] at hv; cases v <;> simp [Val.srt?] at hv; exact h _ hv
theorem fa_int : (∀ v, v ∈ domS D N .int → P v) ↔ ∀ a, Val.int a ∈ D → P (.int a) := by
  constructor
  · intro h a ha; exact h _ (by simp [domS, ha, Val.srt?])
  · intro h v hv; simp [domS] at hv; cases v <;> simp [Val.srt?] at hv; exact h _ hv
theorem ex_id : (∃ v, v ∈ domS D N .ident ∧ P v) ↔ ∃ a, Val.id a ∈ D ∧ P (.id a) := by
  constructor
  · rintro ⟨v, hv, h⟩; simp [domS] at hv; cases v <;> simp [Val.srt?] at hv; exact ⟨_, hv, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨_, by simp [domS, ha, Val.srt?], h⟩
theorem ex_str : (∃ v, v ∈ domS D N .str ∧ P v) ↔ ∃ a, Val.str a ∈ D ∧ P (.str a) := by
  constructor
  · rintro ⟨v, hv, h⟩; simp [domS] at hv; cases v <;> simp [Val.srt?] at hv; exact ⟨_, hv, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨_, by simp [domS, ha, Val.srt?], h⟩
theorem ex_int : (∃ v, v ∈ domS D N .int ∧ P v) ↔ ∃ a, Val.int a ∈ D ∧ P (.int a) := by
  constructor
  · rintro ⟨v, hv, h⟩; simp [domS] at hv; cases v <;> simp [Val.srt?] at hv; exact ⟨_, hv, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨_, by simp [domS, ha, Val.srt?], h⟩

theorem mem_tuples_id {a : List Val} : a ∈ tuples D N [.ident] ↔ ∃ x, Val.id x ∈ D ∧ a = [Val.id x] := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨v, hv, b, rfl, rfl⟩
    simp [domS] at hv; cases v <;> simp [Val.srt?] at hv
    exact ⟨_, hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, by simp [domS, hx, Val.srt?], _, rfl, rfl⟩

end Dom

/-! ## IFP iteration -/

section Ifp
variable (cands : List (List Val)) (step : List (List Val) → List Val → Bool)

theorem ifp_inv (P : List (List Val) → Prop)
    (h : ∀ X, P X → P (X ++ cands.filter (fun a => !decide (a ∈ X) && step X a))) :
    ∀ n X d, P X → P ((ifpIter cands step n X).getLastD d)
  | 0, X, d, hX => by simpa [ifpIter] using hX
  | n + 1, X, d, hX => by
    simp only [ifpIter]
    split
    · simpa using hX
    · rw [List.getLastD_cons]; exact ifp_inv P h n _ _ (h X hX)

theorem len_filter_le {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, q a = true → p a = true) →
    (l.filter q).length ≤ (l.filter p).length
  | [], _ => by simp
  | b :: l, h1 => by
    have ih := len_filter_le (l := l) (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
    by_cases hq : q b = true
    · simp only [List.filter_cons, hq, h1 b List.mem_cons_self hq, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.not_eq_true] at hq
      simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte]
      split <;> simp <;> omega

theorem len_filter_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, q a = true → p a = true) →
    (∃ a ∈ l, p a = true ∧ q a = false) → (l.filter q).length < (l.filter p).length
  | [], _, ⟨a, ha, _⟩ => by cases ha
  | b :: l, h1, ⟨a, ha, hpa, hqa⟩ => by
    have h1' : ∀ a ∈ l, q a = true → p a = true := fun a ha => h1 a (List.mem_cons_of_mem _ ha)
    have hle : (l.filter q).length ≤ (l.filter p).length := len_filter_le h1'
    rcases List.mem_cons.1 ha with rfl | ha
    · simp only [List.filter_cons, hpa, hqa, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
    · have := len_filter_lt h1' ⟨a, ha, hpa, hqa⟩
      by_cases hq : q b = true
      · simp only [List.filter_cons, hq, h1 b List.mem_cons_self hq, ↓reduceIte, List.length_cons]; omega
      · simp only [Bool.not_eq_true] at hq
        simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte]
        split <;> simp <;> omega

theorem ifp_closed : ∀ n X d, (cands.filter (fun a => !decide (a ∈ X))).length < n →
    ∀ a ∈ cands, a ∉ (ifpIter cands step n X).getLastD d →
      step ((ifpIter cands step n X).getLastD d) a = false
  | 0, X, d, hn => by simp at hn
  | n + 1, X, d, hn => by
    simp only [ifpIter]
    split
    · rename_i hnew
      intro a ha hx
      simp only [List.getLastD_cons, List.getLastD_nil] at hx ⊢
      cases hs : step X a
      · rfl
      · exfalso
        have : a ∈ cands.filter (fun a => !decide (a ∈ X) && step X a) := List.mem_filter.2 ⟨ha, by simp [hx, hs]⟩
        rw [hnew] at this; cases this
    · rename_i hnew
      rw [List.getLastD_cons]
      apply ifp_closed n
      have hlt : (cands.filter (fun a => !decide (a ∈ X ++ cands.filter (fun a => !decide (a ∈ X) && step X a)))).length <
          (cands.filter (fun a => !decide (a ∈ X))).length := by
        apply len_filter_lt
        · intro a _ h; simp only [List.mem_append, not_or, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
          exact h.1
        · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hnew
          obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
          refine ⟨a, ha1, by simp at ha2; simp [ha2.1], ?_⟩
          simp [ha]
      omega

end Ifp

/-! ## TC as paths -/

inductive TCP (cands : List (List Val)) (edge : List Val → List Val → Bool) (s : List Val) : List Val → Prop
  | base {b : List Val} : b ∈ cands → edge s b = true → TCP cands edge s b
  | step {a b : List Val} : TCP cands edge s a → b ∈ cands → edge a b = true → TCP cands edge s b

theorem tc_iff {cands : List (List Val)} {edge : List Val → List Val → Bool} {s b : List Val} :
    b ∈ tcReach cands edge s ↔ TCP cands edge s b := by
  unfold tcReach ifpLoop ifpStages
  constructor
  · intro hb
    have := ifp_inv cands (fun X b => edge s b || X.any (fun a => edge a b))
      (fun X => ∀ b ∈ X, TCP cands edge s b) (by
        intro X hX b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hX b hb
        · obtain ⟨hc, hst⟩ := List.mem_filter.1 hb
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hst
          rcases hst.2 with he | ⟨a, ha, he⟩
          · exact .base hc he
          · exact .step (hX a ha) hc he)
      (cands.length + 1) [] [] (fun b hb => by cases hb)
    exact this b hb
  · intro hp
    have hcl := ifp_closed cands (fun X b => edge s b || X.any (fun a => edge a b)) (cands.length + 1) [] []
      (by simp; exact Nat.lt_succ_of_le (List.length_filter_le _ _))
    induction hp with
    | base hc he =>
      refine Classical.byContradiction fun hn => ?_
      have := hcl _ hc hn
      simp [he] at this
    | step _ hc he ih =>
      refine Classical.byContradiction fun hn => ?_
      have := hcl _ hc hn
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at this
      exact absurd he (by simpa using this.2 _ ih)

/-- **L₀'s TC over `∃i. Child(b, i, a)` is `AncR`** (typed rows inside the local domain). -/
theorem tc_anc {D : List Val} {N : Nat} {C : List (List Val)} (hT : TyC C) (hD : ∀ t ∈ C, ∀ v ∈ t, v ∈ D)
    {edge : List Val → List Val → Bool}
    (he : ∀ a b, edge [Val.id a] [Val.id b] = true ↔ ∃ i, [Val.id b, Val.int i, Val.id a] ∈ C) {x r : Nat} :
    [Val.id r] ∈ tcReach (tuples D N [.ident]) edge [Val.id x] ↔ AncR C x r := by
  rw [tc_iff]
  constructor
  · intro h
    have key : ∀ b, TCP (tuples D N [.ident]) edge [Val.id x] b → ∃ r, b = [Val.id r] ∧ AncR C x r := by
      intro b hb
      induction hb with
      | base hc he' =>
        obtain ⟨y, _, rfl⟩ := mem_tuples_id.1 hc
        obtain ⟨i, hi⟩ := (he _ _).1 he'
        exact ⟨y, rfl, .par hi⟩
      | step _ hc he' ih =>
        obtain ⟨m, rfl, hm⟩ := ih
        obtain ⟨y, _, rfl⟩ := mem_tuples_id.1 hc
        obtain ⟨i, hi⟩ := (he _ _).1 he'
        exact ⟨y, rfl, .up hm hi⟩
    obtain ⟨r', he', h'⟩ := key _ h
    simp only [List.cons.injEq, Val.id.injEq, and_true] at he'
    exact he' ▸ h'
  · intro h
    induction h with
    | par hm =>
      exact .base (mem_tuples_id.2 ⟨_, hD _ hm _ (by simp), rfl⟩) ((he _ _).2 ⟨_, hm⟩)
    | up _ hm ih =>
      exact .step ih (mem_tuples_id.2 ⟨_, hD _ hm _ (by simp), rfl⟩) ((he _ _).2 ⟨_, hm⟩)

end Quintessence.C44.AccTR
