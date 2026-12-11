import Quintessence.C44.Accommodation2.TRObl

/-!
# `K_tr`: the guards and the delta queries evaluated symbolically (F-015, MC-T24)

Status: **Machine-checked.** On any structure whose `Child` rows are typed:

* the `Child` insertion queries compute §3.4's `attach` / `detach` exactly:
  `mem_qInsC` (`attach(C, z, p, i)`), `mem_qDelC` (`detach(C, x)`), `mem_qMvC`
  (`attach(detach(C, x), x, p, i)`); `mem_qAllC` (every `Child` row), `mem_qDelN`;
* the guards are §3.4's failure conditions: `eval_absent`, `eval_gIns`, `eval_isRoot`,
  `eval_gLeaf`, `eval_gCyc` (through `tc_anc`), `eval_gMvPos`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc2
open Quintessence.C44.Acc (tuples_one)

/-! ## Sorted tuples -/

theorem domS_id' {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .ident ↔ ∃ a, v = .id a ∧ Val.id a ∈ D := by
  cases v <;> simp [domS, Val.srt?]
theorem domS_int' {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .int ↔ ∃ a, v = .int a ∧ Val.int a ∈ D := by
  cases v <;> simp [domS, Val.srt?]

theorem mem_tuples4 {D : List Val} {N : Nat} {a : List Val} :
    a ∈ tuples D N [.ident, .int, .ident, .int] ↔ ∃ P j y d, a = [.id P, .int j, .id y, .int d] ∧
      Val.id P ∈ D ∧ Val.int j ∈ D ∧ Val.id y ∈ D ∧ Val.int d ∈ D := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton, domS_id', domS_int']
  constructor
  · rintro ⟨_, ⟨P, rfl, hP⟩, _, ⟨_, ⟨j, rfl, hj⟩, _, ⟨_, ⟨y, rfl, hy⟩, _, ⟨_, ⟨d, rfl, hd⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨P, j, y, d, rfl, hP, hj, hy, hd⟩
  · rintro ⟨P, j, y, d, rfl, hP, hj, hy, hd⟩
    exact ⟨_, ⟨P, rfl, hP⟩, _, ⟨_, ⟨j, rfl, hj⟩, _, ⟨_, ⟨y, rfl, hy⟩, _, ⟨_, ⟨d, rfl, hd⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem mem_tuples5 {D : List Val} {N : Nat} {a : List Val} :
    a ∈ tuples D N [.ident, .int, .ident, .int, .int] ↔ ∃ P j y d e, a = [.id P, .int j, .id y, .int d, .int e] ∧
      Val.id P ∈ D ∧ Val.int j ∈ D ∧ Val.id y ∈ D ∧ Val.int d ∈ D ∧ Val.int e ∈ D := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton, domS_id', domS_int']
  constructor
  · rintro ⟨_, ⟨P, rfl, hP⟩, _, ⟨_, ⟨j, rfl, hj⟩, _, ⟨_, ⟨y, rfl, hy⟩, _, ⟨_, ⟨d, rfl, hd⟩, _,
      ⟨_, ⟨e, rfl, he⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨P, j, y, d, e, rfl, hP, hj, hy, hd, he⟩
  · rintro ⟨P, j, y, d, e, rfl, hP, hj, hy, hd, he⟩
    exact ⟨_, ⟨P, rfl, hP⟩, _, ⟨_, ⟨j, rfl, hj⟩, _, ⟨_, ⟨y, rfl, hy⟩, _, ⟨_, ⟨d, rfl, hd⟩, _,
      ⟨_, ⟨e, rfl, he⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem mem_tuples3 {D : List Val} {N : Nat} {a : List Val} :
    a ∈ tuples D N [.ident, .int, .ident] ↔ ∃ P j y, a = [.id P, .int j, .id y] ∧
      Val.id P ∈ D ∧ Val.int j ∈ D ∧ Val.id y ∈ D := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton, domS_id', domS_int']
  constructor
  · rintro ⟨_, ⟨P, rfl, hP⟩, _, ⟨_, ⟨j, rfl, hj⟩, _, ⟨_, ⟨y, rfl, hy⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨P, j, y, rfl, hP, hj, hy⟩
  · rintro ⟨P, j, y, rfl, hP, hj, hy⟩
    exact ⟨_, ⟨P, rfl, hP⟩, _, ⟨_, ⟨j, rfl, hj⟩, _, ⟨_, ⟨y, rfl, hy⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩

/-! ## Rows of a reference are in the local domain -/

theorem dmC {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {c : Nat} (hr : Ref.pre c ∈ φ.refs)
    (hT : TyC (S (.pre c))) {P' y : Nat} {j : Int} (h : [Val.id P', Val.int j, Val.id y] ∈ S (.pre c)) :
    Val.id P' ∈ dom φ ts S P ∧ Val.int j ∈ dom φ ts S P ∧ Val.id y ∈ dom φ ts S P :=
  ⟨Acc.mem_dom_of_row hr h (by simp) rfl, Acc.mem_dom_of_row hr h (by simp) rfl,
   Acc.mem_dom_of_row hr h (by simp) rfl⟩

section Q
variable {c : Nat} {S : Struct} {P : Params}

/-! ## `qAllC`, `qDelN` -/

theorem mem_qAllC (hT : TyC (S (.pre c))) {t : List Val} : t ∈ evalQ (qAllC c) S P ↔ t ∈ S (.pre c) := by
  rw [mem_evalQ]
  have hr : Ref.pre c ∈ (qAllC c).φ.refs := by simp [qAllC, chP, Formula.refs]
  constructor
  · rintro ⟨a, ha, he, rfl, -⟩
    obtain ⟨P', j, y, rfl, -⟩ := mem_tuples3.1 (by simpa [qAllC] using ha)
    simpa [qAllC, chP, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot] using he
  · intro ht
    obtain ⟨P', j, y, rfl⟩ := hT t ht
    obtain ⟨d1, d2, d3⟩ := dmC (ts := (qAllC c).out) (P := P) hr hT ht
    refine ⟨[.id P', .int j, .id y], by simpa [qAllC] using mem_tuples3.2 ⟨P', j, y, rfl, d1, d2, d3⟩, ?_, ?_, ?_⟩
    · simpa [qAllC, chP, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot] using ht
    · simp [qAllC, evalT, bindL, setE_apply]
    · simp [noBot, Val.isBot]

theorem mem_qDelN {n x : Nat} (hP : P.args = [.id x]) (hT : TyN (S (.pre n))) {t : List Val} :
    t ∈ evalQ (qDelN n) S P ↔ ∃ l, [Val.id x, Val.str l] ∈ S (.pre n) ∧ t = [Val.id x, Val.str l] := by
  rw [mem_evalQ]
  have hr : Ref.pre n ∈ (qDelN n).φ.refs := by simp [qDelN, Formula.refs]
  constructor
  · rintro ⟨a, ha, he, rfl, -⟩
    obtain ⟨v, hv, rfl⟩ := tuples_one.1 (by simpa [qDelN] using ha)
    obtain ⟨l, rfl⟩ : ∃ l, v = Val.str l := by
      cases v <;> simp [domS, Val.srt?] at hv ⊢
    refine ⟨l, ?_, ?_⟩
    · simpa [qDelN, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP] using he
    · simp [qDelN, evalT, bindL, setE_apply, hP]
  · rintro ⟨l, hl, rfl⟩
    have dl := Acc.mem_dom_of_row (ts := (qDelN n).out) (P := P) hr hl (v := .str l) (by simp) rfl
    have dl' : Val.str l ∈ domS (dom (qDelN n).φ (qDelN n).out S P)
        (numBound (dom (qDelN n).φ (qDelN n).out S P) (qDelN n).φ) .str := by
      exact Quintessence.C44.Acc.domS_str.2 ⟨dl, rfl⟩
    refine ⟨[.str l], by simpa [qDelN] using tuples_one.2 ⟨_, dl', rfl⟩, ?_, ?_, ?_⟩
    · simpa [qDelN, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP] using hl
    · simp [qDelN, evalT, bindL, setE_apply, hP]
    · simp [noBot, Val.isBot]

/-! ## `qInsC` = attach -/

theorem mem_qInsC {p z : Nat} {i : Int} {l : Str} (hP : P.args = [.id p, .int i, .str l])
    (hm : P.minted = [(0, [], z)]) (hT : TyC (S (.pre c))) {t : List Val} :
    t ∈ evalQ (qInsC c) S P ↔ t ∈ attachL (S (.pre c)) z p i := by
  have hr : Ref.pre c ∈ (qInsC c).φ.refs := by simp [qInsC, chP, shiftF, Formula.refs]
  have ml : mintLookup P 0 [] = .id z := by simp [mintLookup, hm]
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, -⟩
    obtain ⟨P', j, y, d, rfl, -⟩ := mem_tuples4.1 (by simpa [qInsC] using ha)
    simp [qInsC, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV,
      ml] at he
    simp only [qInsC, List.map, evalT, bindL, setE_apply, addV]
    simp
    rw [mem_attach' hT]
    rcases he with ⟨hrow, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨j, hrow, by simp [hc]⟩
    · refine Or.inl ⟨j, hrow, ?_⟩
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]; simp
    · exact Or.inr ⟨rfl, by simp, rfl⟩
  · intro ht
    obtain ⟨P', J, y, rfl⟩ := tyC_attach hT t ht
    have c1 : Val.int 1 ∈ dom (qInsC c).φ (qInsC c).out S P :=
      mem_dom_const (by simp [qInsC, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    have c0 : Val.int 0 ∈ dom (qInsC c).φ (qInsC c).out S P :=
      mem_dom_const (by simp [qInsC, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    rcases (mem_attach' hT).1 ht with ⟨j0, hrow, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨d1, d2, d3⟩ := dmC (ts := (qInsC c).out) (P := P) hr hT hrow
      by_cases hc : P' = p ∧ i ≤ j0
      · refine ⟨[.id P', .int j0, .id y, .int 1], by simpa [qInsC] using mem_tuples4.2 ⟨P', j0, y, 1, rfl, d1, d2, d3, c1⟩,
          ?_, ?_, by simp [noBot, Val.isBot]⟩
        · simp [qInsC, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV, ml,
            hrow, hc.1, hc.2]
          rw [← hc.1]; exact hrow
        · simp [qInsC, evalT, bindL, setE_apply, addV, hc]
      · refine ⟨[.id P', .int j0, .id y, .int 0], by simpa [qInsC] using mem_tuples4.2 ⟨P', j0, y, 0, rfl, d1, d2, d3, c0⟩,
          ?_, ?_, by simp [noBot, Val.isBot]⟩
        · simp [qInsC, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV, ml,
            hrow]
          by_cases h : P' = p
          · subst h; simp at hc; simp; omega
          · simp [h]
        · simp [qInsC, evalT, bindL, setE_apply, addV, hc]
    · have d1 : Val.id P' ∈ dom (qInsC c).φ (qInsC c).out S P := by
        have := mem_dom_arg (φ := (qInsC c).φ) (ts := (qInsC c).out) (S := S) (P := P) (i := 0)
          (by simp [qInsC, chP, shiftF, dEq, iV, Formula.args, Terms.args, Term.args]) (by simp [hP]; rfl)
        simpa [hP] using this
      have d2 : Val.int J ∈ dom (qInsC c).φ (qInsC c).out S P := by
        have := mem_dom_arg (φ := (qInsC c).φ) (ts := (qInsC c).out) (S := S) (P := P) (i := 1)
          (by simp [qInsC, chP, shiftF, dEq, iV, Formula.args, Terms.args, Term.args]) (by simp [hP]; rfl)
        simpa [hP] using this
      have d3 : Val.id y ∈ dom (qInsC c).φ (qInsC c).out S P :=
        mem_dom_mint (j := 0) (t := []) (by simp [qInsC, chP, shiftF, dEq, iV, Formula.mints, Terms.mints, Term.mints])
          (by simp [hm])
      refine ⟨[.id P', .int J, .id y, .int 0], by simpa [qInsC] using mem_tuples4.2 ⟨P', J, y, 0, rfl, d1, d2, d3, c0⟩,
        ?_, ?_, by simp [noBot, Val.isBot]⟩
      · simp [qInsC, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV, ml]
      · simp [qInsC, evalT, bindL, setE_apply, addV]


/-! ## `qDelC` = detach -/

theorem aDet_iff {D : List Val} {C : List (List Val)} (hC : CInv C) {x p0 : Nat} {i0 : Int}
    (hp : [Val.id p0, Val.int i0, Val.id x] ∈ C) (hD : Val.int i0 ∈ D) {P' : Nat} {j : Int} :
    (∃ a, Val.int a ∈ D ∧ [Val.id P', Val.int a, Val.id x] ∈ C ∧ a < j) ↔ (P' = p0 ∧ i0 < j) := by
  constructor
  · rintro ⟨a, _, ha, hlt⟩
    obtain ⟨rfl, rfl⟩ := hC.s6 _ _ _ _ _ ha hp
    exact ⟨rfl, hlt⟩
  · rintro ⟨rfl, hlt⟩; exact ⟨i0, hD, hp, hlt⟩

theorem mem_qDelC {x p0 : Nat} {i0 : Int} (hP : P.args = [.id x]) (hC : CInv (S (.pre c)))
    (hp : parOf (S (.pre c)) x = some (p0, i0)) {t : List Val} :
    t ∈ evalQ (qDelC c) S P ↔ t ∈ detachL (S (.pre c)) x := by
  have hr : Ref.pre c ∈ (qDelC c).φ.refs := by simp [qDelC, chP, aDet, shiftF, Formula.refs]
  have hrow0 := parOf_some hp
  have di0 := (dmC (ts := (qDelC c).out) (P := P) hr hC.ty hrow0).2.1
  have hA := fun {P' : Nat} {j : Int} => aDet_iff (D := dom (qDelC c).φ (qDelC c).out S P) hC hrow0 di0
    (P' := P') (j := j)
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, -⟩
    obtain ⟨P', j, y, d, rfl, -⟩ := mem_tuples4.1 (by simpa [qDelC] using ha)
    simp [qDelC, aDet, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV,
      List.any_eq_true, ex_int, fa_int] at he
    obtain ⟨hrow, hyx, hd⟩ := he
    simp only [qDelC, List.map, evalT, bindL, setE_apply, addV]
    simp
    rw [mem_detach' hC hp]
    refine ⟨j, hrow, hyx, ?_⟩
    rcases hd with ⟨hex, rfl⟩ | ⟨hall, rfl⟩
    · rw [if_pos (hA.1 hex)]; omega
    · have : ¬ (P' = p0 ∧ i0 < j) := fun h => by
        obtain ⟨a, ha, hm, hlt⟩ := hA.2 h
        exact absurd hlt (by simpa using hall a ha hm)
      rw [if_neg this]; omega
  · intro ht
    obtain ⟨P', J, y, rfl⟩ := tyC_detach hC.ty t ht
    obtain ⟨j0, hrow, hyx, rfl⟩ := (mem_detach' hC hp).1 ht
    obtain ⟨d1, d2, d3⟩ := dmC (ts := (qDelC c).out) (P := P) hr hC.ty hrow
    have cm : Val.int (-1) ∈ dom (qDelC c).φ (qDelC c).out S P :=
      mem_dom_const (by simp [qDelC, aDet, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    have c0 : Val.int 0 ∈ dom (qDelC c).φ (qDelC c).out S P :=
      mem_dom_const (by simp [qDelC, aDet, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    by_cases hc : P' = p0 ∧ i0 < j0
    · refine ⟨[.id P', .int j0, .id y, .int (-1)], by simpa [qDelC] using mem_tuples4.2 ⟨P', j0, y, -1, rfl, d1, d2, d3, cm⟩,
        ?_, ?_, by simp [noBot, Val.isBot]⟩
      · obtain ⟨a, ha, hm, hlt⟩ := hA.2 hc
        simp [qDelC, aDet, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV,
          List.any_eq_true, ex_int, fa_int, hrow, hyx]
        exact ⟨a, ha, hm, hlt⟩
      · simp [qDelC, evalT, bindL, setE_apply, addV, hc]; omega
    · refine ⟨[.id P', .int j0, .id y, .int 0], by simpa [qDelC] using mem_tuples4.2 ⟨P', j0, y, 0, rfl, d1, d2, d3, c0⟩,
        ?_, ?_, by simp [noBot, Val.isBot]⟩
      · simp [qDelC, aDet, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP, ltV,
          List.any_eq_true, ex_int, fa_int, hrow, hyx]
        intro a ha hm
        exact Decidable.byContradiction fun hlt => hc (hA.1 ⟨a, ha, hm, by omega⟩)
      · simp [qDelC, evalT, bindL, setE_apply, addV, hc]

/-! ## `qMvC` = attach ∘ detach -/

theorem nb_iff {P' p : Nat} {i k : Int} : ¬ (P' = p ∧ i ≤ k) ↔ (¬ P' = p ∨ k < i) := by
  by_cases h : P' = p <;> simp [h] <;> omega

theorem evalD_qMvC {D : List Val} {Nb : Nat} {x p : Nat} {i : Int} (hP : P.args = [.id x, .id p, .int i])
    {P' y : Nat} {j d e : Int} :
    evalD D Nb S P (qMvC c).φ (bindL env0 [0, 1, 2, 3, 5] [.id P', .int j, .id y, .int d, .int e]) ρ0 = true ↔
      ([Val.id P', Val.int j, Val.id y] ∈ S (.pre c) ∧ y ≠ x ∧
        (((∃ a, Val.int a ∈ D ∧ [Val.id P', Val.int a, Val.id x] ∈ S (.pre c) ∧ a < j) ∧ d = -1) ∨
         ((¬ ∃ a, Val.int a ∈ D ∧ [Val.id P', Val.int a, Val.id x] ∈ S (.pre c) ∧ a < j) ∧ d = 0)) ∧
        (((P' = p ∧ i ≤ j + d) ∧ e = 1) ∨ ((¬ P' = p ∨ j + d < i) ∧ e = 0))) ∨
      (P' = p ∧ j = i ∧ y = x ∧ d = 0 ∧ e = 0) := by
  simp [qMvC, aDet, bAtt, chP, shiftF, dEq, iV, evalD, evalT, bindL, setE_apply, atomIn, noBot, Val.isBot, hP,
    ltV, List.any_eq_true, ex_int, fa_int, addV]

theorem mem_qMvC {x p p0 : Nat} {i i0 : Int} (hP : P.args = [.id x, .id p, .int i]) (hC : CInv (S (.pre c)))
    (hp : parOf (S (.pre c)) x = some (p0, i0)) {t : List Val} :
    t ∈ evalQ (qMvC c) S P ↔ t ∈ attachL (detachL (S (.pre c)) x) x p i := by
  have hr : Ref.pre c ∈ (qMvC c).φ.refs := by simp [qMvC, chP, aDet, shiftF, Formula.refs]
  have hrow0 := parOf_some hp
  have di0 := (dmC (ts := (qMvC c).out) (P := P) hr hC.ty hrow0).2.1
  have hA := fun {P' : Nat} {j : Int} => aDet_iff (D := dom (qMvC c).φ (qMvC c).out S P) hC hrow0 di0
    (P' := P') (j := j)
  have hT1 := tyC_detach hC.ty (x := x)
  have hout : ∀ P' j y d e, (qMvC c).out.map (evalT P (bindL env0 ((qMvC c).xs.map Prod.fst)
      [.id P', .int j, .id y, .int d, .int e])) = [.id P', .int (j + d + e), .id y] := by
    intro P' j y d e; simp [qMvC, evalT, bindL, setE_apply, addV]
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, -⟩
    obtain ⟨P', j, y, d, e, rfl, -⟩ := mem_tuples5.1 (by simpa [qMvC] using ha)
    rw [show (qMvC c).xs.map Prod.fst = [0, 1, 2, 3, 5] from rfl] at he
    rw [hout, mem_attach' hT1]
    rcases (evalD_qMvC hP).1 he with ⟨hrow, hyx, hd, hb⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hj1 : (j + d) = if P' = p0 ∧ i0 < j then j - 1 else j := by
        rcases hd with ⟨hex, rfl⟩ | ⟨hn, rfl⟩
        · rw [if_pos (hA.1 hex)]; omega
        · rw [if_neg (fun h => hn (hA.2 h))]; omega
      refine Or.inl ⟨j + d, (mem_detach' hC hp).2 ⟨j, hrow, hyx, hj1⟩, ?_⟩
      rcases hb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
      · rw [if_pos hc]
      · rw [if_neg (nb_iff.2 hc)]; omega
    · exact Or.inr ⟨rfl, by simp, rfl⟩
  · intro ht
    obtain ⟨P', J, y, rfl⟩ := tyC_attach hT1 t ht
    have cm : Val.int (-1) ∈ dom (qMvC c).φ (qMvC c).out S P :=
      mem_dom_const (by simp [qMvC, aDet, bAtt, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    have c0 : Val.int 0 ∈ dom (qMvC c).φ (qMvC c).out S P :=
      mem_dom_const (by simp [qMvC, aDet, bAtt, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    have c1 : Val.int 1 ∈ dom (qMvC c).φ (qMvC c).out S P :=
      mem_dom_const (by simp [qMvC, aDet, bAtt, shiftF, dEq, iV, chP, Formula.consts, Terms.consts, Term.consts]) rfl
    rcases (mem_attach' hT1).1 ht with ⟨j1, hrow1, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨j0, hrow, hyx, hj1⟩ := (mem_detach' hC hp).1 hrow1
      obtain ⟨d1, d2, d3⟩ := dmC (ts := (qMvC c).out) (P := P) hr hC.ty hrow
      obtain ⟨d, dd, hdd, hjd⟩ : ∃ d : Int, Val.int d ∈ dom (qMvC c).φ (qMvC c).out S P ∧
          (((∃ a, Val.int a ∈ dom (qMvC c).φ (qMvC c).out S P ∧ [Val.id P', Val.int a, Val.id x] ∈ S (.pre c) ∧
              a < j0) ∧ d = -1) ∨
           ((¬ ∃ a, Val.int a ∈ dom (qMvC c).φ (qMvC c).out S P ∧ [Val.id P', Val.int a, Val.id x] ∈ S (.pre c) ∧
              a < j0) ∧ d = 0)) ∧ j1 = j0 + d := by
        by_cases hc : P' = p0 ∧ i0 < j0
        · exact ⟨-1, cm, Or.inl ⟨hA.2 hc, rfl⟩, by rw [hj1, if_pos hc]; omega⟩
        · exact ⟨0, c0, Or.inr ⟨fun h => hc (hA.1 h), rfl⟩, by rw [hj1, if_neg hc]; omega⟩
      subst hjd
      obtain ⟨e, de, hb, hje⟩ : ∃ e : Int, Val.int e ∈ dom (qMvC c).φ (qMvC c).out S P ∧
          (((P' = p ∧ i ≤ j0 + d) ∧ e = 1) ∨ ((¬ P' = p ∨ j0 + d < i) ∧ e = 0)) ∧
          (if P' = p ∧ i ≤ j0 + d then j0 + d + 1 else j0 + d) = j0 + d + e := by
        by_cases hb : P' = p ∧ i ≤ j0 + d
        · exact ⟨1, c1, Or.inl ⟨hb, rfl⟩, by rw [if_pos hb]⟩
        · exact ⟨0, c0, Or.inr ⟨nb_iff.1 hb, rfl⟩, by rw [if_neg hb]; omega⟩
      refine ⟨[.id P', .int j0, .id y, .int d, .int e],
        by simpa [qMvC] using mem_tuples5.2 ⟨P', j0, y, d, e, rfl, d1, d2, d3, dd, de⟩, ?_, ?_,
        by simp [noBot, Val.isBot]⟩
      · rw [show (qMvC c).xs.map Prod.fst = [0, 1, 2, 3, 5] from rfl]
        exact (evalD_qMvC hP).2 (Or.inl ⟨hrow, hyx, hdd, hb⟩)
      · rw [hout, hje]
    · have da0 : Val.id P' ∈ dom (qMvC c).φ (qMvC c).out S P := by
        have := mem_dom_arg (φ := (qMvC c).φ) (ts := (qMvC c).out) (S := S) (P := P) (i := 1)
          (by simp [qMvC, chP, aDet, bAtt, shiftF, dEq, iV, Formula.args, Terms.args, Term.args]) (by simp [hP]; rfl)
        simpa [hP] using this
      have da1 : Val.int J ∈ dom (qMvC c).φ (qMvC c).out S P := by
        have := mem_dom_arg (φ := (qMvC c).φ) (ts := (qMvC c).out) (S := S) (P := P) (i := 2)
          (by simp [qMvC, chP, aDet, bAtt, shiftF, dEq, iV, Formula.args, Terms.args, Term.args]) (by simp [hP]; rfl)
        simpa [hP] using this
      have da2 : Val.id y ∈ dom (qMvC c).φ (qMvC c).out S P := by
        have := mem_dom_arg (φ := (qMvC c).φ) (ts := (qMvC c).out) (S := S) (P := P) (i := 0)
          (by simp [qMvC, chP, aDet, bAtt, shiftF, dEq, iV, Formula.args, Terms.args, Term.args]) (by simp [hP]; rfl)
        simpa [hP] using this
      refine ⟨[.id P', .int J, .id y, .int 0, .int 0],
        by simpa [qMvC] using mem_tuples5.2 ⟨P', J, y, 0, 0, rfl, da0, da1, da2, c0, c0⟩, ?_, ?_,
        by simp [noBot, Val.isBot]⟩
      · rw [show (qMvC c).xs.map Prod.fst = [0, 1, 2, 3, 5] from rfl]
        exact (evalD_qMvC hP).2 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · rw [hout]; simp

end Q


/-! ## Guards -/

section G
variable {S : Struct} {P : Params}

theorem eval_exNode {n k x : Nat} (hP : P.args[k]?.getD .bot = .id x) (hT : TyN (S (.pre n))) :
    eval (exNode .pre n (.arg k) 0) S P = true ↔ isN (S (.pre n)) x := by
  have hr : Ref.pre n ∈ (exNode .pre n (.arg k) 0).refs := by simp [exNode, Formula.refs]
  unfold eval
  simp [exNode, evalD, List.any_eq_true, ex_str, evalT, setE_apply, atomIn, noBot, Val.isBot, hP]
  constructor
  · rintro ⟨l, _, h⟩; exact ⟨l, h⟩
  · rintro ⟨l, h⟩; exact ⟨l, Acc.mem_dom_of_row (ts := []) hr h (by simp) rfl, h⟩

theorem eval_absent2 {n x p : Nat} {i : Int} (hP : P.args = [.id x, .id p, .int i]) (hT : TyN (S (.pre n))) :
    eval (.conj (exNode .pre n (.arg 0) 0) (exNode .pre n (.arg 1) 0)) S P = true ↔
      isN (S (.pre n)) x ∧ isN (S (.pre n)) p := by
  have hr : Ref.pre n ∈ (Formula.conj (exNode .pre n (.arg 0) 0) (exNode .pre n (.arg 1) 0)).refs := by
    simp [exNode, Formula.refs]
  unfold eval
  simp [exNode, evalD, List.any_eq_true, ex_str, evalT, setE_apply, atomIn, noBot, Val.isBot, hP]
  constructor
  · rintro ⟨⟨l, _, h⟩, ⟨l', _, h'⟩⟩; exact ⟨⟨l, h⟩, ⟨l', h'⟩⟩
  · rintro ⟨⟨l, h⟩, ⟨l', h'⟩⟩
    exact ⟨⟨l, Acc.mem_dom_of_row (ts := []) hr h (by simp) rfl, h⟩,
      ⟨l', Acc.mem_dom_of_row (ts := []) hr h' (by simp) rfl, h'⟩⟩

theorem eval_isRoot {r x : Nat} (hP : P.args[0]?.getD .bot = .id x) :
    eval (.neg (.rel (.pre r) [.arg 0])) S P = true ↔ [Val.id x] ∉ S (.pre r) := by
  unfold eval
  simp [evalD, evalT, atomIn, noBot, Val.isBot, hP]

theorem eval_gIns {c p : Nat} {i : Int} {l : Str} (hP : P.args = [.id p, .int i, .str l]) (hT : TyC (S (.pre c))) :
    eval (gIns c) S P = true ↔ 0 ≤ i ∧ (i = 0 ∨ occ (S (.pre c)) p (i - 1)) := by
  have hr : Ref.pre c ∈ (gIns c).refs := by simp [gIns, chP, Formula.refs]
  unfold eval
  simp [gIns, chP, iV, evalD, List.any_eq_true, ex_id, evalT, setE_apply, atomIn, noBot, Val.isBot, hP, ltV, subV]
  intro _
  constructor
  · rintro (h | ⟨y, _, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy⟩
  · rintro (h | ⟨y, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, Acc.mem_dom_of_row (ts := []) hr hy (by simp) rfl, hy⟩

theorem eval_gLeaf {c x : Nat} (hP : P.args = [.id x]) (hT : TyC (S (.pre c))) :
    eval (gLeaf c) S P = true ↔ ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ S (.pre c) := by
  have hr : Ref.pre c ∈ (gLeaf c).refs := by simp [gLeaf, chP, Formula.refs]
  unfold eval
  simp [gLeaf, chP, evalD, List.any_eq_true, ex_id, ex_int, fa_id, fa_int, evalT, setE_apply, atomIn, noBot,
    Val.isBot, hP]
  constructor
  · intro h j y hm
    exact h j (Acc.mem_dom_of_row (ts := []) hr hm (by simp) rfl) y (Acc.mem_dom_of_row (ts := []) hr hm (by simp) rfl) hm
  · intro h j _ y _ hm; exact h j y hm

theorem evalD_anc10 {D : List Val} {Nb : Nat} {env : Nat → Val} {ρ : Nat → List (List Val)} {c x p : Nat} {i : Int}
    (hP : P.args = [.id x, .id p, .int i]) (hT : TyC (S (.pre c))) (hDc : RowsIn D (S (.pre c))) :
    evalD D Nb S P (anc .pre c (.arg 1) (.arg 0)) env ρ = true ↔ AncR (S (.pre c)) p x := by
  simp only [anc, evalD, evalT, List.map, hP]
  simp only [atomIn, noBot, List.all_cons, List.all_nil, Val.isBot, Bool.not_false, Bool.and_true,
    decide_eq_true_eq, Bool.true_and, List.getD_cons_succ, List.getD_cons_zero]
  refine tc_anc hT hDc (fun a b => ?_)
  simp [evalD, bindL, setE_apply, evalT, atomIn, noBot, Val.isBot, List.any_eq_true, ex_int]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, hDc _ hi _ (by simp), hi⟩

theorem eval_gCyc {c x p : Nat} {i : Int} (hP : P.args = [.id x, .id p, .int i]) (hT : TyC (S (.pre c))) :
    eval (gCyc c) S P = true ↔ ¬ (p = x ∨ AncR (S (.pre c)) p x) := by
  have hr : Ref.pre c ∈ (gCyc c).refs := by simp [gCyc, anc, Formula.refs]
  have hD : RowsIn (dom (gCyc c) [] S P) (S (.pre c)) := fun t ht v hv => by
    obtain ⟨a, b, d, rfl⟩ := hT t ht
    exact Acc.mem_dom_of_row hr ht hv (by simp at hv; rcases hv with rfl | rfl | rfl <;> rfl)
  unfold eval
  generalize dom (gCyc c) [] S P = DD at hD ⊢
  have key := evalD_anc10 (Nb := numBound DD (gCyc c)) (env := env0) (ρ := ρ0) hP hT hD
  simp only [gCyc, evalD]
  simp only [gCyc] at key
  revert key
  generalize evalD DD _ S P (anc .pre c (.arg 1) (.arg 0)) env0 ρ0 = bb
  intro key
  cases bb
  · have hk : ¬ AncR (S (.pre c)) p x := fun h => by simpa using key.2 h
    simp [evalT, hP, Val.isBot, atomIn, noBot, hk]
  · have hk := key.1 rfl
    simp [hk]


theorem eval_gMvPos {c x p : Nat} {i : Int} (hP : P.args = [.id x, .id p, .int i]) (hT : TyC (S (.pre c))) :
    eval (gMvPos c) S P = true ↔ 0 ≤ i ∧ (i = 0 ∨ (occ (S (.pre c)) p (i - 1) ∧ ¬ PP (S (.pre c)) p x) ∨
      (occ (S (.pre c)) p i ∧ PP (S (.pre c)) p x)) := by
  have hr : Ref.pre c ∈ (gMvPos c).refs := by simp [gMvPos, parX, chP, Formula.refs]
  have dm := fun {t : List Val} (ht : t ∈ S (.pre c)) {v : Val} (hv : v ∈ t) =>
    Acc.mem_dom_of_row (ts := []) (P := P) hr ht hv (by
      obtain ⟨a, b, d, rfl⟩ := hT t ht; simp at hv; rcases hv with rfl | rfl | rfl <;> rfl)
  unfold eval
  simp [gMvPos, parX, chP, iV, evalD, List.any_eq_true, ex_id, ex_int, fa_int, evalT, setE_apply, atomIn, noBot,
    Val.isBot, hP, ltV, subV]
  intro _
  constructor
  · rintro (h | ⟨y, _, hy, hn⟩ | ⟨y, _, hy, k, _, hk⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨⟨y, hy⟩, fun ⟨k, hk⟩ => hn k (dm hk (by simp)) hk⟩)
    · exact Or.inr (Or.inr ⟨⟨y, hy⟩, ⟨k, hk⟩⟩)
  · rintro (h | ⟨⟨y, hy⟩, hn⟩ | ⟨⟨y, hy⟩, ⟨k, hk⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y, dm hy (by simp), hy, fun k _ hk => hn ⟨k, hk⟩⟩)
    · exact Or.inr (Or.inr ⟨y, dm hy (by simp), hy, k, dm hk (by simp), hk⟩)

/-- `move`'s `badPos` test (on `C`) is §3.4's `i ≤ deg_{detach(x)}(p)`. -/
theorem mvpos_iff {C : List (List Val)} (hC : CInv C) {x p p0 : Nat} {i0 i : Int}
    (hp : parOf C x = some (p0, i0)) (hi : 0 ≤ i) :
    (i = 0 ∨ (occ C p (i - 1) ∧ ¬ PP C p x) ∨ (occ C p i ∧ PP C p x)) ↔ i ≤ (degS (detachL C x) p : Int) := by
  obtain ⟨CI1, _⟩ := cinv_detach hC hp
  have hrow0 := parOf_some hp
  rw [deg_iff CI1 p hi]
  have m1 := fun {P y : Nat} {j : Int} => mem_detach' hC hp (P := P) (y := y) (j := j)
  by_cases hpp : PP C p x
  · obtain ⟨k, hk⟩ := hpp
    obtain ⟨rfl, rfl⟩ := hC.s6 _ _ _ _ _ hk hrow0
    have hPP : PP C p x := ⟨_, hk⟩
    constructor
    · rintro (h | ⟨_, hn⟩ | ⟨⟨y, hy⟩, _⟩)
      · exact Or.inl h
      · exact absurd hPP hn
      · by_cases h0 : i = 0
        · exact Or.inl h0
        by_cases hlt : k < i
        · refine Or.inr ⟨y, m1.2 ⟨i, hy, fun e => ?_, by rw [if_pos ⟨rfl, hlt⟩]⟩⟩
          subst e; obtain ⟨_, e⟩ := hC.s6 _ _ _ _ _ hy hk; omega
        · obtain ⟨y', hy'⟩ := occ_down hC ⟨y, hy⟩ (k := i - 1) (by omega) (by omega)
          refine Or.inr ⟨y', m1.2 ⟨i - 1, hy', fun e => ?_, by rw [if_neg (by omega)]⟩⟩
          subst e; obtain ⟨_, e⟩ := hC.s6 _ _ _ _ _ hy' hk; omega
    · rintro (h | ⟨y, hy⟩)
      · exact Or.inl h
      · obtain ⟨j0, hm, hyx, hj⟩ := m1.1 hy
        refine Or.inr (Or.inr ⟨?_, hPP⟩)
        by_cases hlt : k < j0
        · rw [if_pos ⟨rfl, hlt⟩] at hj
          exact ⟨y, by rw [show i = j0 by omega]; exact hm⟩
        · rw [if_neg (fun h => hlt h.2)] at hj
          have hne : j0 ≠ k := fun e => hyx (hC.s7a _ _ _ _ (e ▸ hm) hk)
          exact occ_down hC ⟨x, hk⟩ (k := i) hi (by omega)
  · have hp0 : p ≠ p0 := fun e => hpp ⟨i0, e ▸ hrow0⟩
    constructor
    · rintro (h | ⟨⟨y, hy⟩, _⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · refine Or.inr ⟨y, m1.2 ⟨i - 1, hy, fun e => hpp ⟨_, e ▸ hy⟩, by rw [if_neg (fun h => hp0 h.1)]⟩⟩
      · exact absurd h hpp
    · rintro (h | ⟨y, hy⟩)
      · exact Or.inl h
      · obtain ⟨j0, hm, hyx, hj⟩ := m1.1 hy
        rw [if_neg (fun h => hp0 h.1)] at hj
        exact Or.inr (Or.inl ⟨⟨y, by rw [hj]; exact hm⟩, hpp⟩)

end G

end Quintessence.C44.AccTR
