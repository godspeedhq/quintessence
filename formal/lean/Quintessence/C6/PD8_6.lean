/-!
# M6-6 (C6-P(iii)), piece 8: D8′ mint reservation (Fixes 86, 94, 103) and no re-ABA

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.5.md` Δ-P3(iii)–(v).

This is an allocator model at the level of Ident sets. `alloc` is `Alloc(σ)` of the newest state,
and `allocD` is `Alloc(σ_d)` of the newest power-durable state on the lineage. `hw` is the
reservation record: Idents `< hw` are reserved. The record is power-durable, because it is written
only by commit programs or by maintenance (Fix 102) with an `ok` flush, and only the allocator
reads it. `lo` is the value of `hw` at the last recovery. After a recovery the allocator never
chooses a reserved Ident, so `z < lo` is never minted.

* `mint z`: `z ∉ Alloc(σ)`, and `z` is not reserved as of the last recovery.
* `reserve n`, `sync` (`σ_d := σ`), and `recover A`, where `A` is the recovered state's `Alloc`.
  `Alloc(σ_d) ⊆ A ⊆ Alloc(σ)` holds because recovery resumes on the lineage at or above `σ_d`
  (`durable_survives6`) and `Alloc` is monotone along steps (`steps5_alloc_mono`).
* `release Z`: a response whose contained **or request-named** Idents are `Z` (Fix 103). Under
  D8′ (`guard = true`), every `z ∈ Z ∩ Alloc(σ) \ Alloc(σ_d)` is reserved first.

Results:

* **`persist_no_reABA_res6`**: under D8′, an Ident revealed by any response, whether contained or
  named, while in `Alloc(σ)` is never minted again on any later run. So no client can observe one
  Ident denoting two entities (C-6.5 Δ-P3(iv)).
* **`reABA_without_res6`**: without the guard there is a concrete trace that mints the same `z`
  twice after revealing it. A delayed-class mint is released, the state is lost, and `z` is minted
  again. So the reservation is needed.
-/

namespace Quintessence.C6.P

/-- Allocator configuration. -/
structure Al where
  alloc : List Nat
  allocD : List Nat
  hw : Nat
  lo : Nat

/-- Allocator events. -/
inductive AEv where
  | mint (z : Nat)
  | reserve (n : Nat)
  | sync
  | recover (A : List Nat)
  | release (Z : List Nat)

/-- Enabledness. `guard` switches D8′ on. -/
def AEnabled (guard : Bool) (a : Al) : AEv → Prop
  | .mint z => z ∉ a.alloc ∧ a.lo ≤ z
  | .reserve _ => True
  | .sync => True
  | .recover A => (∀ x ∈ a.allocD, x ∈ A) ∧ ∀ x ∈ A, x ∈ a.alloc
  | .release Z => guard = true → ∀ z ∈ Z, z ∈ a.alloc → z ∉ a.allocD → z < a.hw

/-- The step function. -/
def astep (a : Al) : AEv → Al
  | .mint z => { a with alloc := z :: a.alloc }
  | .reserve n => { a with hw := a.hw + n }
  | .sync => { a with allocD := a.alloc }
  | .recover A => { a with alloc := A, allocD := A, lo := a.hw }
  | .release _ => a

/-- Runs. -/
inductive ARun (guard : Bool) : Al → List AEv → Al → Prop
  | nil (a : Al) : ARun guard a [] a
  | cons {a b : Al} {e : AEv} {es : List AEv} : AEnabled guard a e → ARun guard (astep a e) es b →
      ARun guard a (e :: es) b

/-- Structural invariant. -/
def AInv (a : Al) : Prop := (∀ x ∈ a.allocD, x ∈ a.alloc) ∧ a.lo ≤ a.hw

/-- The invariant for one revealed Ident. -/
def Rev (z : Nat) (a : Al) : Prop := z ∈ a.allocD ∨ (z ∈ a.alloc ∧ z < a.hw) ∨ z < a.lo

theorem ainv_step {a : Al} {e : AEv} (h : AInv a) (he : AEnabled true a e) : AInv (astep a e) := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | mint z => exact ⟨fun x hx => List.mem_cons_of_mem _ (h1 x hx), h2⟩
  | reserve n => exact ⟨h1, by simp [astep]; omega⟩
  | sync => exact ⟨fun x hx => hx, h2⟩
  | recover A => exact ⟨fun x hx => hx, Nat.le_refl _⟩
  | release Z => exact ⟨h1, h2⟩

theorem rev_step {z : Nat} {a : Al} {e : AEv} (hi : AInv a) (h : Rev z a) (he : AEnabled true a e) :
    Rev z (astep a e) ∧ e ≠ .mint z := by
  obtain ⟨h1, h2⟩ := hi
  cases e with
  | mint z' =>
    obtain ⟨hn, hl⟩ := he
    refine ⟨?_, ?_⟩
    · rcases h with h | ⟨h, hw⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨List.mem_cons_of_mem _ h, hw⟩)
      · exact Or.inr (Or.inr h)
    · intro hm; cases hm
      rcases h with h | ⟨h, _⟩ | h
      · exact hn (h1 _ h)
      · exact hn h
      · omega
  | reserve n =>
    refine ⟨?_, by simp⟩
    rcases h with h | ⟨h, hw⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, by simp [astep]; omega⟩)
    · exact Or.inr (Or.inr h)
  | sync =>
    refine ⟨?_, by simp⟩
    rcases h with h | ⟨h, hw⟩ | h
    · exact Or.inl (h1 _ h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | recover A =>
    obtain ⟨hA1, hA2⟩ := he
    refine ⟨?_, by simp⟩
    rcases h with h | ⟨h, hw⟩ | h
    · exact Or.inl (hA1 _ h)
    · by_cases hz : z ∈ A
      · exact Or.inl hz
      · exact Or.inr (Or.inr hw)
    · exact Or.inr (Or.inr (by simp [astep]; omega))
  | release Z => exact ⟨h, by simp⟩

/-- **D8′ ⇒ no re-ABA** (C-6.5 Δ-P3(iv), Fix 103). Suppose a response revealed `z`, either
containing it or answering a request that names it, while `z ∈ Alloc(σ)`. Then, under D8′, no later
event mints `z`. -/
theorem persist_no_reABA_res6 {a b : Al} {Z : List Nat} {z : Nat} (hi : AInv a)
    (he : AEnabled true a (.release Z)) (hz : z ∈ Z) (ha : z ∈ a.alloc) {es : List AEv}
    (hr : ARun true a es b) : AEv.mint z ∉ es := by
  have h0 : Rev z a := by
    by_cases hd : z ∈ a.allocD
    · exact Or.inl hd
    · exact Or.inr (Or.inl ⟨ha, he rfl z hz ha hd⟩)
  clear he ha
  induction hr with
  | nil => simp
  | cons hen _ ih =>
    obtain ⟨h1, h2⟩ := rev_step hi h0 hen
    intro hm
    rcases List.mem_cons.1 hm with hm | hm
    · exact h2 hm.symm
    · exact ih (ainv_step hi hen) h1 hm

/-- **The reservation is needed.** Without D8′'s guard, `z = 0` is minted by a delayed commit,
revealed, lost at a recovery, and minted again. -/
theorem reABA_without_res6 :
    ∃ es b, ARun false ⟨[], [], 0, 0⟩ (.mint 0 :: .release [0] :: es) b ∧ AEv.mint 0 ∈ es := by
  refine ⟨[.recover [], .mint 0], ⟨[0], [], 0, 0⟩, ?_, by simp⟩
  exact .cons ⟨by simp, by simp⟩ (.cons (fun h => by cases h) (.cons ⟨by simp [astep], by simp [astep]⟩
    (.cons ⟨by simp [astep], by simp [astep]⟩ (.nil _))))

end Quintessence.C6.P
