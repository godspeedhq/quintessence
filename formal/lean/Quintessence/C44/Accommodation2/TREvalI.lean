import Quintessence.C44.Accommodation2.TRTC

/-!
# `Inv_TR` and `T_root` evaluated symbolically (F-015, MC-T24)

Status: **Machine-checked.** For any reference kind `mk` and heads `n, r, c`, on every
structure whose `Node`/`Root`/`Child` rows lie in the local domain:
`evalD … (Iₖ mk n r c) … = true ↔ Semₖ` (`evalD_I1` … `evalD_I8`; (8) through
`tc_anc`), and `eval_Ik` for sentences. So the same lemma serves `Inv_TR` on `Σ_S`
(plain heads `0, 1, 2`), the template's state constraints (`h^post`), and T2.
`eval_TRoot` characterises `T_root` on arbitrary fact sets.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

theorem setE_apply {env : Nat → Val} {x y : Nat} {v : Val} : setE env x v y = if y = x then v else env y := rfl

/-! ## Semantic clauses (untyped quantification over sorted values) -/

def Sem1 (N : List (List Val)) : Prop := ∀ x l l', [Val.id x, Val.str l] ∈ N → [Val.id x, Val.str l'] ∈ N → l = l'
def Sem2 (R : List (List Val)) : Prop := (∃ x, [Val.id x] ∈ R) ∧ ∀ x y, [Val.id x] ∈ R → [Val.id y] ∈ R → x = y
def Sem3 (N R : List (List Val)) : Prop := ∀ x, [Val.id x] ∈ R → isN N x
def Sem4 (N C : List (List Val)) : Prop := ∀ p i x, [Val.id p, Val.int i, Val.id x] ∈ C → isN N p ∧ isN N x
def Sem5 (N R C : List (List Val)) : Prop :=
  (∀ x, isN N x → [Val.id x] ∉ R → ∃ p i, [Val.id p, Val.int i, Val.id x] ∈ C) ∧
  (∀ x, [Val.id x] ∈ R → ∀ p i, [Val.id p, Val.int i, Val.id x] ∉ C)
def Sem6 (C : List (List Val)) : Prop :=
  ∀ p i x p' i', [Val.id p, Val.int i, Val.id x] ∈ C → [Val.id p', Val.int i', Val.id x] ∈ C → p = p' ∧ i = i'
def Sem7 (C : List (List Val)) : Prop :=
  (∀ p i x y, [Val.id p, Val.int i, Val.id x] ∈ C → [Val.id p, Val.int i, Val.id y] ∈ C → x = y) ∧
  (∀ p i x, [Val.id p, Val.int i, Val.id x] ∈ C → 0 ≤ i ∧ (i = 0 ∨ occ C p (i - 1)))
def Sem8 (N R C : List (List Val)) : Prop := ∀ x, isN N x → [Val.id x] ∉ R → ∃ r, [Val.id r] ∈ R ∧ AncR C x r

theorem tinv_iff {N R C : List (List Val)} (hN : TyN N) (hR : TyR R) (hC : TyC C) :
    TInv N R C ↔ Sem1 N ∧ Sem2 R ∧ Sem3 N R ∧ Sem4 N C ∧ Sem5 N R C ∧ Sem6 C ∧ Sem7 C ∧ Sem8 N R C := by
  constructor
  · intro T
    exact ⟨T.s1, ⟨T.s2a, T.s2b⟩, T.s3, T.s4, ⟨T.s5a, T.s5b⟩, T.ci.s6, ⟨T.ci.s7a, T.ci.s7b⟩, T.s8⟩
  · rintro ⟨h1, ⟨h2a, h2b⟩, h3, h4, ⟨h5a, h5b⟩, h6, ⟨h7a, h7b⟩, h8⟩
    exact ⟨hN, hR, ⟨hC, h6, h7a, h7b⟩, h1, h2a, h2b, h3, h4, h5a, h5b, h8⟩

/-! ## The eight clauses -/

section Eval
variable {D : List Val} {Nb : Nat} {S : Struct} {P : Params} {env : Nat → Val} {ρ : Nat → List (List Val)}
  {mk : Nat → Ref} {n r c : Nat}

def RowsIn (D : List Val) (R : List (List Val)) : Prop := ∀ t ∈ R, ∀ v ∈ t, v ∈ D

theorem evalD_I1 (hD : RowsIn D (S (mk n))) :
    evalD D Nb S P (I1 mk n r c) env ρ = true ↔ Sem1 (S (mk n)) := by
  simp [I1, imp, evalD, List.all_eq_true, fa_id, fa_str, evalT, setE_apply, atomIn, noBot, Val.isBot]
  constructor
  · intro h x l l' h1 h2
    have := h x (hD _ h1 _ (by simp)) l (hD _ h1 _ (by simp)) l' (hD _ h2 _ (by simp))
    simpa [h1, h2] using this
  · intro h x _ l _ l' _
    by_cases h1 : [Val.id x, Val.str l] ∈ S (mk n)
    · by_cases h2 : [Val.id x, Val.str l'] ∈ S (mk n)
      · exact Or.inr (h x l l' h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

theorem evalD_I2 (hD : ∀ x, [Val.id x] ∈ S (mk r) → Val.id x ∈ D) :
    evalD D Nb S P (I2 mk n r c) env ρ = true ↔ Sem2 (S (mk r)) := by
  simp [I2, imp, evalD, List.all_eq_true, List.any_eq_true, fa_id, ex_id, evalT, setE_apply, atomIn, noBot, Val.isBot]
  constructor
  · rintro ⟨⟨a, _, ha⟩, h⟩
    refine ⟨⟨a, ha⟩, fun x y h1 h2 => ?_⟩
    have := h x (hD _ h1) y (hD _ h2)
    simpa [h1, h2] using this
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨⟨a, hD _ ha, ha⟩, fun x _ y _ => ?_⟩
    by_cases h1 : [Val.id x] ∈ S (mk r)
    · by_cases h2 : [Val.id y] ∈ S (mk r)
      · exact Or.inr (h x y h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

theorem evalD_I3 (hD : RowsIn D (S (mk n))) (hDr : RowsIn D (S (mk r))) :
    evalD D Nb S P (I3 mk n r c) env ρ = true ↔ Sem3 (S (mk n)) (S (mk r)) := by
  simp [I3, imp, exNode, evalD, List.all_eq_true, List.any_eq_true, fa_id, ex_str, evalT, setE_apply, atomIn,
    noBot, Val.isBot]
  constructor
  · intro h x hx
    obtain ⟨l, _, hl⟩ := (h x (hDr _ hx _ (by simp))).resolve_left (by simpa using hx)
    exact ⟨l, hl⟩
  · intro h x _
    by_cases hx : [Val.id x] ∈ S (mk r)
    · obtain ⟨l, hl⟩ := h x hx
      exact Or.inr ⟨l, hD _ hl _ (by simp), hl⟩
    · exact Or.inl hx

theorem evalD_I4 (hD : RowsIn D (S (mk n))) (hDc : RowsIn D (S (mk c))) :
    evalD D Nb S P (I4 mk n r c) env ρ = true ↔ Sem4 (S (mk n)) (S (mk c)) := by
  simp [I4, imp, exNode, evalD, List.all_eq_true, List.any_eq_true, fa_id, fa_int, ex_str, evalT, setE_apply, atomIn,
    noBot, Val.isBot]
  constructor
  · intro h p i x hm
    have := (h p (hDc _ hm _ (by simp)) i (hDc _ hm _ (by simp)) x (hDc _ hm _ (by simp))).resolve_left
      (by simpa using hm)
    obtain ⟨⟨l, _, hl⟩, ⟨l', _, hl'⟩⟩ := this
    exact ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩
  · intro h p _ i _ x _
    by_cases hm : [Val.id p, Val.int i, Val.id x] ∈ S (mk c)
    · obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := h p i x hm
      exact Or.inr ⟨⟨l, hD _ hl _ (by simp), hl⟩, ⟨l', hD _ hl' _ (by simp), hl'⟩⟩
    · exact Or.inl hm

theorem evalD_I5 (hD : RowsIn D (S (mk n))) (hDr : RowsIn D (S (mk r))) (hDc : RowsIn D (S (mk c))) :
    evalD D Nb S P (I5 mk n r c) env ρ = true ↔ Sem5 (S (mk n)) (S (mk r)) (S (mk c)) := by
  simp [I5, imp, exNode, evalD, List.all_eq_true, List.any_eq_true, fa_id, fa_int, fa_str, ex_id, ex_int, ex_str, evalT,
    setE_apply, atomIn, noBot, Val.isBot]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x ⟨l, hl⟩ hxR => ?_, fun x hx p i hm => ?_⟩
    · have := h1 x (hD _ hl _ (by simp))
      rcases this with (h | h) | ⟨p, _, i, _, hm⟩
      · exact absurd hl (h l (hD _ hl _ (by simp)))
      · exact absurd h hxR
      · exact ⟨p, i, hm⟩
    · have := h2 x (hDr _ hx _ (by simp))
      rcases this with h | h
      · exact h hx
      · exact h p (hDc _ hm _ (by simp)) i (hDc _ hm _ (by simp)) hm
  · rintro ⟨h1, h2⟩
    refine ⟨fun x _ => ?_, fun x _ => ?_⟩
    · by_cases hn : isN (S (mk n)) x
      · by_cases hxR : [Val.id x] ∈ S (mk r)
        · exact Or.inl (Or.inr hxR)
        · obtain ⟨p, i, hm⟩ := h1 x hn hxR
          exact Or.inr ⟨p, hDc _ hm _ (by simp), i, hDc _ hm _ (by simp), hm⟩
      · exact Or.inl (Or.inl (fun l _ hl => hn ⟨l, hl⟩))
    · by_cases hxR : [Val.id x] ∈ S (mk r)
      · exact Or.inr (fun p _ i _ hm => h2 x hxR p i hm)
      · exact Or.inl hxR

theorem evalD_I6 (hDc : RowsIn D (S (mk c))) :
    evalD D Nb S P (I6 mk n r c) env ρ = true ↔ Sem6 (S (mk c)) := by
  simp [I6, imp, evalD, List.all_eq_true, fa_id, fa_int, evalT, setE_apply, atomIn, noBot, Val.isBot]
  constructor
  · intro h p i x p' i' h1 h2
    have := h p (hDc _ h1 _ (by simp)) i (hDc _ h1 _ (by simp)) x (hDc _ h1 _ (by simp))
      p' (hDc _ h2 _ (by simp)) i' (hDc _ h2 _ (by simp))
    simpa [h1, h2] using this
  · intro h p _ i _ x _ p' _ i' _
    by_cases h1 : [Val.id p, Val.int i, Val.id x] ∈ S (mk c)
    · by_cases h2 : [Val.id p', Val.int i', Val.id x] ∈ S (mk c)
      · exact Or.inr (h p i x p' i' h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

theorem evalD_I7 (hDc : RowsIn D (S (mk c))) :
    evalD D Nb S P (I7 mk n r c) env ρ = true ↔ Sem7 (S (mk c)) := by
  simp [I7, imp, iV, evalD, List.all_eq_true, List.any_eq_true, fa_id, fa_int, ex_id, evalT, setE_apply, atomIn,
    noBot, Val.isBot, subV, ltV]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p i x y m1 m2 => ?_, fun p i x hm => ?_⟩
    · have := h1 p (hDc _ m1 _ (by simp)) i (hDc _ m1 _ (by simp)) x (hDc _ m1 _ (by simp)) y (hDc _ m2 _ (by simp))
      simpa [m1, m2] using this
    · have := (h2 p (hDc _ hm _ (by simp)) i (hDc _ hm _ (by simp)) x (hDc _ hm _ (by simp))).resolve_left
        (by simpa using hm)
      obtain ⟨h0, h3⟩ := this
      refine ⟨by omega, ?_⟩
      rcases h3 with h3 | ⟨y, _, hy⟩
      · exact Or.inl h3
      · exact Or.inr ⟨y, hy⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p _ i _ x _ y _ => ?_, fun p _ i _ x _ => ?_⟩
    · by_cases m1 : [Val.id p, Val.int i, Val.id x] ∈ S (mk c)
      · by_cases m2 : [Val.id p, Val.int i, Val.id y] ∈ S (mk c)
        · exact Or.inr (h1 p i x y m1 m2)
        · exact Or.inl (Or.inr m2)
      · exact Or.inl (Or.inl m1)
    · by_cases hm : [Val.id p, Val.int i, Val.id x] ∈ S (mk c)
      · obtain ⟨h0, h3⟩ := h2 p i x hm
        refine Or.inr ⟨by omega, ?_⟩
        rcases h3 with h3 | ⟨y, hy⟩
        · exact Or.inl h3
        · exact Or.inr ⟨y, hDc _ hy _ (by simp), hy⟩
      · exact Or.inl hm

theorem evalD_anc02 (hT : TyC (S (mk c))) (hDc : RowsIn D (S (mk c))) {x y : Nat} :
    evalD D Nb S P (anc mk c (.var 0) (.var 2)) (setE (setE env 0 (.id x)) 2 (.id y)) ρ = true ↔
      AncR (S (mk c)) x y := by
  simp only [anc, evalD, evalT, List.map, setE_apply]
  simp only [atomIn, noBot, List.all_cons, List.all_nil, Val.isBot, Bool.not_false, Bool.and_true,
    decide_eq_true_eq, Bool.true_and, ↓reduceIte, show (0 : Nat) ≠ 2 by decide, if_false]
  refine tc_anc hT hDc (fun a b => ?_)
  simp [evalD, bindL, setE_apply, evalT, atomIn, noBot, Val.isBot, List.any_eq_true, ex_int]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, hDc _ hi _ (by simp), hi⟩

theorem evalD_I8 (hT : TyC (S (mk c))) (hD : RowsIn D (S (mk n))) (hDr : RowsIn D (S (mk r)))
    (hDc : RowsIn D (S (mk c))) :
    evalD D Nb S P (I8 mk n r c) env ρ = true ↔ Sem8 (S (mk n)) (S (mk r)) (S (mk c)) := by
  simp [I8, imp, exNode, evalD, List.all_eq_true, List.any_eq_true, fa_id, fa_str, ex_id, evalT, setE_apply, atomIn,
    noBot, Val.isBot, evalD_anc02 hT hDc]
  constructor
  · intro h x ⟨l, hl⟩ hxR
    rcases h x (hD _ hl _ (by simp)) with (h | h) | ⟨r', _, hr, ha⟩
    · exact absurd hl (h l (hD _ hl _ (by simp)))
    · exact absurd h hxR
    · exact ⟨r', hr, ha⟩
  · intro h x _
    by_cases hn : isN (S (mk n)) x
    · by_cases hxR : [Val.id x] ∈ S (mk r)
      · exact Or.inl (Or.inr hxR)
      · obtain ⟨r', hr, ha⟩ := h x hn hxR
        exact Or.inr ⟨r', hDr _ hr _ (by simp), hr, ha⟩
    · exact Or.inl (Or.inl (fun l _ hl => hn ⟨l, hl⟩))

end Eval

/-! ## Sentences -/

theorem rowsIn_dom {φ : Formula} {S : Struct} {P : Params} {ref : Ref} (hr : ref ∈ φ.refs)
    (hok : ∀ t ∈ S ref, ∀ v ∈ t, domOK v = true) : RowsIn (dom φ [] S P) (S ref) :=
  fun t ht v hv => Acc.mem_dom_of_row hr ht hv (hok t ht v hv)

theorem okN {R : List (List Val)} (h : TyN R) : ∀ t ∈ R, ∀ v ∈ t, domOK v = true := by
  intro t ht v hv; obtain ⟨x, l, rfl⟩ := h t ht; simp at hv; rcases hv with rfl | rfl <;> rfl
theorem okR {R : List (List Val)} (h : TyR R) : ∀ t ∈ R, ∀ v ∈ t, domOK v = true := by
  intro t ht v hv; obtain ⟨x, rfl⟩ := h t ht; simp at hv; subst hv; rfl
theorem okC {R : List (List Val)} (h : TyC R) : ∀ t ∈ R, ∀ v ∈ t, domOK v = true := by
  intro t ht v hv; obtain ⟨x, i, y, rfl⟩ := h t ht; simp at hv; rcases hv with rfl | rfl | rfl <;> rfl

/-- **`Inv_TR` as eight sentences ↔ `TInv`**, on typed rows, any reference kind and heads. -/
theorem evals_iff {mk : Nat → Ref} {n r c : Nat} {S : Struct} {P : Params}
    (hN : TyN (S (mk n))) (hR : TyR (S (mk r))) (hC : TyC (S (mk c))) :
    (eval (I1 mk n r c) S P = true ∧ eval (I2 mk n r c) S P = true ∧ eval (I3 mk n r c) S P = true ∧
     eval (I4 mk n r c) S P = true ∧ eval (I5 mk n r c) S P = true ∧ eval (I6 mk n r c) S P = true ∧
     eval (I7 mk n r c) S P = true ∧ eval (I8 mk n r c) S P = true) ↔ TInv (S (mk n)) (S (mk r)) (S (mk c)) := by
  rw [tinv_iff hN hR hC]
  have dn := fun {φ : Formula} (h : mk n ∈ φ.refs) => rowsIn_dom (P := P) (S := S) h (okN hN)
  have dr := fun {φ : Formula} (h : mk r ∈ φ.refs) => rowsIn_dom (P := P) (S := S) h (okR hR)
  have dc := fun {φ : Formula} (h : mk c ∈ φ.refs) => rowsIn_dom (P := P) (S := S) h (okC hC)
  unfold eval
  rw [evalD_I1 (dn (by simp [I1, imp, Formula.refs])), evalD_I2 (fun x hx => dr (by simp [I2, imp, Formula.refs]) _ hx _ (by simp)),
    evalD_I3 (dn (by simp [I3, imp, exNode, Formula.refs])) (dr (by simp [I3, imp, Formula.refs])),
    evalD_I4 (dn (by simp [I4, imp, exNode, Formula.refs])) (dc (by simp [I4, imp, Formula.refs])),
    evalD_I5 (dn (by simp [I5, imp, exNode, Formula.refs])) (dr (by simp [I5, imp, Formula.refs]))
      (dc (by simp [I5, imp, Formula.refs])),
    evalD_I6 (dc (by simp [I6, imp, Formula.refs])), evalD_I7 (dc (by simp [I7, imp, Formula.refs])),
    evalD_I8 hC (dn (by simp [I8, imp, exNode, Formula.refs])) (dr (by simp [I8, imp, Formula.refs]))
      (dc (by simp [I8, imp, anc, Formula.refs]))]

/-! ## `T_root` on arbitrary structures -/

theorem eval_TRoot {r : Nat} {S : Struct} {P : Params} :
    eval (TRoot r) S P = true ↔
      (¬ ∃ x, [Val.id x] ∈ S (.pre r)) ∨ ¬ ∃ x, [Val.id x] ∈ S (.ins r) ∨ [Val.id x] ∈ S (.del r) := by
  have hp : Ref.pre r ∈ (TRoot r).refs := by simp [TRoot, Formula.refs]
  have hi : Ref.ins r ∈ (TRoot r).refs := by simp [TRoot, Formula.refs]
  have hd : Ref.del r ∈ (TRoot r).refs := by simp [TRoot, Formula.refs]
  have mem := fun {ref : Ref} (h : ref ∈ (TRoot r).refs) {x : Nat} (hx : [Val.id x] ∈ S ref) =>
    Acc.mem_dom_of_row (ts := []) (P := P) h hx (v := .id x) (by simp) rfl
  unfold eval
  simp [TRoot, evalD, List.all_eq_true, List.any_eq_true, fa_id, ex_id, evalT, setE_apply, atomIn, noBot, Val.isBot]
  constructor
  · rintro (h | h)
    · exact Or.inl (fun x hx => h x (mem hp hx) hx)
    · refine Or.inr (fun x => ⟨fun hx => (h x (mem hi hx)).1 hx, fun hx => (h x (mem hd hx)).2 hx⟩)
  · rintro (h | h)
    · exact Or.inl (fun x _ hx => h x hx)
    · exact Or.inr (fun x _ => h x)

/-- `Inv_TR(2)` on arbitrary structures (for T2's transition clause). -/
theorem eval_I2 {mk : Nat → Ref} {n r c : Nat} {S : Struct} {P : Params} :
    eval (I2 mk n r c) S P = true ↔ Sem2 (S (mk r)) := by
  unfold eval
  exact evalD_I2 (fun x hx => Acc.mem_dom_of_row (ts := []) (P := P) (by simp [I2, imp, Formula.refs]) hx
    (v := .id x) (by simp) rfl)

end Quintessence.C44.AccTR
