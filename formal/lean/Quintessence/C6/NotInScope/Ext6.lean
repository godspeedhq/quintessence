import Quintessence.C5.Values

/-!
# NOT IN C-6.2 SCOPE — draft 1's Δ-K5: the value of a `MIN`/`MAX` let

C-6 draft 2 (`foundations/candidates/C-6.2.md`) moved Δ-K5 to the ledger ("considered; not
forced"). This file is kept, imported by nothing in the C-6.2 model, as the record of what was
proved against draft 1. The `[K5]` arms mentioned below were removed from the model.

Status: **Definitions + machine-checked lemmas.** Spec: `foundations/candidates/C-6.md` (draft 1)
Δ-K5 (FS-4.3 new item, Fix 67).

**Separability.** Everything about the extreme let lives in this file, in the single constructor
`Formula6.letExt` (with an `ExtK` tag for `MIN`/`MAX`), and in the match arms marked `[K5]` in
`L6.lean`, `Up6.lean`, `WF6.lean`, `Cost6.lean` and `EvalIx6.lean`. Removing Δ-K5 means deleting
this file, that constructor and those arms; no other definition or theorem mentions it.

* `extAgg k vs` — on the list of values `val(t[ā])` of the generated bindings: `⊥` if the list is
  empty, if some value is `⊥`, or if the values are not all `Int` or all `Str` (strictness); else
  the least (`MIN`) or greatest (`MAX`) value under FS-1.3's `<` (`ltV`).

Machine-checked:
* `extAgg_spec` — on a non-`⊥` result: it is one of the values and no value is strictly better;
* **`extAgg_setEq`** (C-6's `minOf_setEq`) — `extAgg k l = extAgg k l'` whenever `l` and `l'` have
  the same members: the value is a function of the **set** `V` (set-extensional by construction);
* `extAgg_identPrin` — `⊥` as soon as an `Ident` or a `Prin` value occurs (no Ident order is read).
-/

set_option linter.unusedVariables false

namespace Quintessence.C6.NotInScope

open Quintessence.C43 (Val Str ltV)

/-- `MIN` or `MAX`. -/
inductive ExtK where
  | min
  | max
  deriving DecidableEq, Repr

def isIntV : Val → Bool
  | .int _ => true
  | _ => false

def isStrV : Val → Bool
  | .str _ => true
  | _ => false

/-- Fix 67's sort condition: all `Int` or all `Str` (so no `⊥`, `Ident`, `Prin`, `Num`, `Bool`). -/
def extOK (vs : List Val) : Bool := vs.all isIntV || vs.all isStrV

/-- `better k a b`: `b` is strictly better than `a` (smaller for `MIN`, greater for `MAX`). -/
def better : ExtK → Val → Val → Bool
  | .min, a, b => ltV b a
  | .max, a, b => ltV a b

/-- Keep the running extreme. -/
def pick (k : ExtK) (a b : Val) : Val := if better k a b then b else a

/-- **Δ-K5's value** on the generated values (strict, Fix 67). -/
def extAgg (k : ExtK) : List Val → Val
  | [] => .bot
  | v :: vs => if extOK (v :: vs) then vs.foldl (pick k) v else .bot

theorem extAgg_examples :
    extAgg .min [.int 3, .int 1, .int 2] = .int 1 ∧ extAgg .max [.int 3, .int 1, .int 2] = .int 3 ∧
    extAgg .min [] = .bot ∧ extAgg .min [.int 1, .bot] = .bot ∧ extAgg .min [.int 1, .str []] = .bot ∧
    extAgg .max [.id 1, .id 2] = .bot := by decide

/-! ## Order facts -/

theorem ltV_irrefl (a : Val) : ltV a a = false := by
  cases a <;> simp [ltV]

theorem ltV_trans (a b c : Val) (h1 : ltV a b = true) (h2 : ltV b c = true) : ltV a c = true := by
  cases a <;> cases b <;> simp [ltV] at h1 <;> cases c <;> simp [ltV] at h2 ⊢
  all_goals first | omega | exact List.lt_trans h1 h2

theorem better_irrefl (k : ExtK) (a : Val) : better k a a = false := by
  cases k <;> exact ltV_irrefl a

/-- `b` beats `a` and `c` beats `b`, so `c` beats `a`. -/
theorem better_trans (k : ExtK) (a b c : Val) (h1 : better k a b = true) (h2 : better k b c = true) :
    better k a c = true := by
  cases k
  · exact ltV_trans c b a h2 h1
  · exact ltV_trans a b c h1 h2

/-- Trichotomy on one list. -/
def Tri (l : List Val) : Prop := ∀ x ∈ l, ∀ y ∈ l, x = y ∨ ltV x y = true ∨ ltV y x = true

theorem better_tri (k : ExtK) {l : List Val} (hT : Tri l) {x y : Val} (hx : x ∈ l) (hy : y ∈ l) :
    x = y ∨ better k x y = true ∨ better k y x = true := by
  rcases hT x hx y hy with h | h | h
  · exact Or.inl h
  · cases k
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · cases k
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem tri_of_extOK (l : List Val) (h : extOK l = true) : Tri l := by
  intro x hx y hy
  simp only [extOK, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · have h1 := h x hx; have h2 := h y hy
    cases x <;> simp [isIntV] at h1 <;> cases y <;> simp [isIntV] at h2
    simp only [ltV, decide_eq_true_eq, Val.int.injEq]; omega
  · have h1 := h x hx; have h2 := h y hy
    cases x <;> simp [isStrV] at h1 <;> cases y <;> simp [isStrV] at h2
    simp only [ltV, decide_eq_true_eq, Val.str.injEq]
    rcases Quintessence.C5.str_tri _ _ <;> rename_i a b h3
    · exact Or.inr (Or.inl h3)
    · rcases h3 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inr h3)

/-! ## The running extreme is the extreme -/

theorem fold_spec (k : ExtK) : ∀ (vs : List Val) (a : Val), Tri (a :: vs) →
    vs.foldl (pick k) a ∈ a :: vs ∧ ∀ w ∈ a :: vs, better k (vs.foldl (pick k) a) w = false
  | [], a, _ => by
    refine ⟨by simp, ?_⟩
    intro w hw; simp at hw; subst hw; exact better_irrefl k _
  | b :: vs, a, hT => by
    simp only [List.foldl_cons]
    have hT' : Tri (pick k a b :: vs) := by
      intro x hx y hy
      apply hT
      · rcases List.mem_cons.1 hx with rfl | hx
        · unfold pick; split <;> simp
        · simp [hx]
      · rcases List.mem_cons.1 hy with rfl | hy
        · unfold pick; split <;> simp
        · simp [hy]
    obtain ⟨hm, hb⟩ := fold_spec k vs (pick k a b) hT'
    generalize hr : vs.foldl (pick k) (pick k a b) = r at hm hb
    have hpk : better k r (pick k a b) = false := hb _ (by simp)
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.1 hm with h | h
      · rw [h]; unfold pick; split <;> simp
      · simp [h]
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · -- w = a
        unfold pick at hpk
        split at hpk
        · rename_i hab
          cases hra : better k r w
          · rfl
          · rw [better_trans k r w b hra hab] at hpk; cases hpk
        · exact hpk
      · rcases List.mem_cons.1 hw with rfl | hw
        · -- w = b
          unfold pick at hpk
          split at hpk
          · exact hpk
          · rename_i hab
            cases hrb : better k r w
            · rfl
            · exfalso
              rcases better_tri k hT (x := a) (y := w) (by simp) (by simp) with h | h | h
              · subst h; rw [hrb] at hpk; cases hpk
              · simp [hab] at h
              · rw [better_trans k r w a hrb h] at hpk; cases hpk
        · exact hb w (by simp [hw])

/-- On a non-`⊥` result: the result is one of the values, and no value beats it. -/
theorem extAgg_spec (k : ExtK) (v : Val) (vs : List Val) (h : extOK (v :: vs) = true) :
    extAgg k (v :: vs) ∈ v :: vs ∧ ∀ w ∈ v :: vs, better k (extAgg k (v :: vs)) w = false := by
  simp only [extAgg, h, ite_true]
  exact fold_spec k vs v (tri_of_extOK _ h)

theorem extOK_congr {l l' : List Val} (h : ∀ v, v ∈ l ↔ v ∈ l') : extOK l = extOK l' := by
  have e1 : l.all isIntV = l'.all isIntV := by
    apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
    exact ⟨fun H x hx => H x ((h x).2 hx), fun H x hx => H x ((h x).1 hx)⟩
  have e2 : l.all isStrV = l'.all isStrV := by
    apply Bool.eq_iff_iff.2; simp only [List.all_eq_true]
    exact ⟨fun H x hx => H x ((h x).2 hx), fun H x hx => H x ((h x).1 hx)⟩
  simp only [extOK, e1, e2]

/-- **`minOf_setEq`**: the extreme let's value depends only on the **set** of generated values. -/
theorem extAgg_setEq (k : ExtK) (l l' : List Val) (h : ∀ v, v ∈ l ↔ v ∈ l') :
    extAgg k l = extAgg k l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b ws => exact absurd ((h b).2 (by simp)) (by simp)
  | cons a vs =>
    cases l' with
    | nil => exact absurd ((h a).1 (by simp)) (by simp)
    | cons b ws =>
      have hok := extOK_congr h
      cases hc : extOK (a :: vs) with
      | false =>
        rw [hc] at hok
        simp only [extAgg, hc, ← hok]; rfl
      | true =>
        rw [hc] at hok
        obtain ⟨hm1, hb1⟩ := extAgg_spec k a vs hc
        obtain ⟨hm2, hb2⟩ := extAgg_spec k b ws hok.symm
        have hm2' := (h _).2 hm2
        have hm1' := (h _).1 hm1
        rcases better_tri k (tri_of_extOK _ hc) hm1 hm2' with e | e | e
        · exact e
        · rw [hb1 _ hm2'] at e; cases e
        · rw [hb2 _ hm1'] at e; cases e

theorem extAgg_identPrin (k : ExtK) (l : List Val) (v : Val) (hv : v ∈ l)
    (h : Quintessence.C5.identPrin v = true) : extAgg k l = .bot := by
  cases l with
  | nil => rfl
  | cons a vs =>
    have : extOK (a :: vs) = false := by
      simp only [extOK, Bool.or_eq_false_iff, List.all_eq_false]
      cases v <;> simp [Quintessence.C5.identPrin] at h
      · exact ⟨⟨_, hv, by simp [isIntV]⟩, ⟨_, hv, by simp [isStrV]⟩⟩
      · exact ⟨⟨_, hv, by simp [isIntV]⟩, ⟨_, hv, by simp [isStrV]⟩⟩
    simp [extAgg, this]

end Quintessence.C6.NotInScope
