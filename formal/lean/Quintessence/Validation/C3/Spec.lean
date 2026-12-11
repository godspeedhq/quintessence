/-!
# Stage D, challenge C3 (Count-Min sketch): deterministic subject-level obligations

Status: **Machine-checked**, for the subject's mathematics (not for the template; the template
is connected to it on concrete runs only, `C3.Run`). Lean core only, no `sorry`.

The cash-register stream is a list of updates `(x, c)`. For fixed hash functions
`h : Nat → U → Nat` (row `i ↦` bucket), the counter matrix is
`C(s)(i, b) = Σ_{(x, c) ∈ s, h i x = b} c` and the frequency is `f(s)(x) = Σ_{(y, c) ∈ s, y = x} c`.

* `one_sided`: `f(s)(x) ≤ C(s)(i, h i x)` for every row `i` — so `estimate(x) = min_i … ≥ f(x)`
  (obligation 1, deterministically, for every hash function);
* `estimate_ge`: the minimum over any non-empty list of rows is `≥ f(x)`;
* `linear`: `C(s₁ ++ s₂) = C(s₁) + C(s₂)` entrywise (obligation 3: `sketch(f₁ + f₂) = merge`);
* `merge_comm`, `merge_assoc`, `merge_zero`: entrywise sum is a commutative monoid with the zero
  matrix (obligation 3);
* `monotone`: counters never decrease under updates (cash-register invariant);
* `not_injective`: two different streams with different frequencies give the same matrix
  (obligation 6: the sketch does not determine `f`).
-/

set_option linter.unusedSectionVars false

namespace Quintessence.Validation.C3.Spec

variable {U : Type} [DecidableEq U]

def Cnt (h : Nat → U → Nat) (s : List (U × Nat)) (i b : Nat) : Nat :=
  ((s.filter (fun e => decide (h i e.1 = b))).map Prod.snd).foldr (· + ·) 0

def freq (s : List (U × Nat)) (x : U) : Nat :=
  ((s.filter (fun e => decide (e.1 = x))).map Prod.snd).foldr (· + ·) 0

theorem one_sided (h : Nat → U → Nat) (s : List (U × Nat)) (x : U) (i : Nat) :
    freq s x ≤ Cnt h s i (h i x) := by
  induction s with
  | nil => simp [freq, Cnt]
  | cons e s ih =>
    by_cases hx : e.1 = x
    · have hb : h i e.1 = h i x := by rw [hx]
      simp only [freq, Cnt, List.filter_cons, hx, hb, decide_true, if_true, List.map_cons,
        List.foldr_cons] at ih ⊢
      omega
    · by_cases hb : h i e.1 = h i x
      · simp only [freq, Cnt, List.filter_cons, hx, hb, decide_true, decide_false, if_true,
          List.map_cons, List.foldr_cons] at ih ⊢
        simp only [Bool.false_eq_true, if_false] at ih ⊢
        omega
      · simp only [freq, Cnt, List.filter_cons, hx, hb, decide_false, Bool.false_eq_true,
          if_false] at ih ⊢
        exact ih

/-- The minimum of a list of naturals (with a default for `[]`). -/
def minL : List Nat → Nat
  | [] => 0
  | [n] => n
  | n :: ns => min n (minL ns)

theorem le_minL {m : Nat} : ∀ {ns : List Nat}, ns ≠ [] → (∀ n ∈ ns, m ≤ n) → m ≤ minL ns
  | [], h, _ => absurd rfl h
  | [n], _, hall => by simp [minL]; exact hall n (by simp)
  | n :: n' :: ns, _, hall => by
    simp only [minL]
    have h1 := hall n (by simp)
    have h2 : m ≤ minL (n' :: ns) := le_minL (by simp) (fun k hk => hall k (List.mem_cons_of_mem _ hk))
    exact Nat.le_min.2 ⟨h1, h2⟩

/-- `estimate(x) = min_{i ∈ rows} C(i, h_i(x)) ≥ f(x)`, for any non-empty set of rows. -/
theorem estimate_ge (h : Nat → U → Nat) (s : List (U × Nat)) (x : U) (rows : List Nat)
    (hr : rows ≠ []) : freq s x ≤ minL (rows.map (fun i => Cnt h s i (h i x))) := by
  apply le_minL (by simpa using hr)
  intro n hn
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hn
  exact one_sided h s x i

theorem foldr_add_append (l₁ l₂ : List Nat) :
    (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
  induction l₁ with
  | nil => simp
  | cons n l ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

/-- **Linearity**: the sketch of a concatenated stream (frequency `f₁ + f₂`) is the entrywise sum. -/
theorem linear (h : Nat → U → Nat) (s₁ s₂ : List (U × Nat)) (i b : Nat) :
    Cnt h (s₁ ++ s₂) i b = Cnt h s₁ i b + Cnt h s₂ i b := by
  simp only [Cnt, List.filter_append, List.map_append, foldr_add_append]

theorem freq_append (s₁ s₂ : List (U × Nat)) (x : U) : freq (s₁ ++ s₂) x = freq s₁ x + freq s₂ x := by
  simp only [freq, List.filter_append, List.map_append, foldr_add_append]

/-- Merge of matrices: entrywise sum. -/
def merge (A B : Nat → Nat → Nat) : Nat → Nat → Nat := fun i b => A i b + B i b

theorem merge_comm (A B : Nat → Nat → Nat) : merge A B = merge B A := by
  funext i b; simp [merge, Nat.add_comm]
theorem merge_assoc (A B C : Nat → Nat → Nat) : merge (merge A B) C = merge A (merge B C) := by
  funext i b; simp [merge, Nat.add_assoc]
theorem merge_zero (A : Nat → Nat → Nat) : merge A (fun _ _ => 0) = A := by
  funext i b; simp [merge]

/-- `merge` is the sketch homomorphism: `sketch(s₁ ++ s₂) = merge(sketch s₁, sketch s₂)`. -/
theorem sketch_hom (h : Nat → U → Nat) (s₁ s₂ : List (U × Nat)) :
    Cnt h (s₁ ++ s₂) = merge (Cnt h s₁) (Cnt h s₂) := by
  funext i b; exact linear h s₁ s₂ i b

/-- Counters never decrease under an update (cash-register model). -/
theorem monotone (h : Nat → U → Nat) (s : List (U × Nat)) (u : U × Nat) (i b : Nat) :
    Cnt h s i b ≤ Cnt h (s ++ [u]) i b := by
  rw [linear]; omega

/-- **The sketch does not determine `f`**: with one row and one bucket, the streams `[(0,1)]` and
`[(1,1)]` give the same matrix but different frequencies. -/
theorem not_injective :
    Cnt (U := Nat) (fun _ _ => 0) [(0, 1)] = Cnt (fun _ _ => 0) [(1, 1)] ∧
    freq [((0 : Nat), 1)] 0 ≠ freq [((1 : Nat), 1)] 0 := by
  refine ⟨?_, by decide⟩
  funext i b
  simp only [Cnt, List.filter_cons, List.filter_nil]
  by_cases hb : 0 = b <;> simp [hb]

end Quintessence.Validation.C3.Spec
