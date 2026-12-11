import Quintessence.C45.Model

/-!
# C-4.7 faithfulness lemma, FS-4.3 IFP stages (F-018)

Status: **Machine-checked.** Row C-4.3-IFP of `foundations/candidates/C-4.7.md` §4.0:
"**IFP:** `X₀ := ∅`, and `X_{i+1} := X_i ∪ {ā ∈ D_{s̄} : φ(ā) with X := X_i}`. `X_∞` is the
first `X_m` with `X_{m+1} = X_m`. The atom holds iff `val(t̄) ∈ X_∞`."

`ifpStage` is the clause's sequence of stages (each stage a list; `X_i ∪ new` is
`X_i ++` the new candidates, which is the same set). `evalD_ifp_first` shows that the
evaluator's `ifpLoop` (iteration with fuel `|D_{s̄}| + 1`) returns the **first** fixed
stage, so the IFP atom holds iff its value tuple (with no `⊥`) is in `X_∞`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C47.Faith

open Quintessence.C43

section Ifp
variable (cands : List (List Val)) (step : List (List Val) → List Val → Bool)

/-- The candidates added at stage `X`: `{ā ∈ D_{s̄} : φ(ā) with X} \ X`. -/
def ifpNew (X : List (List Val)) : List (List Val) :=
  cands.filter (fun a => !decide (a ∈ X) && step X a)

/-- FS-4.3: `X₀ := ∅`, `X_{i+1} := X_i ∪ {ā ∈ D_{s̄} : φ(ā) with X := X_i}`. -/
def ifpStage : Nat → List (List Val)
  | 0 => []
  | i + 1 => ifpStage i ++ ifpNew cands step (ifpStage i)

theorem mem_ifpStage_succ (i : Nat) (a : List Val) :
    a ∈ ifpStage cands step (i + 1) ↔
      a ∈ ifpStage cands step i ∨ (a ∈ cands ∧ step (ifpStage cands step i) a = true) := by
  simp only [ifpStage, ifpNew, List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not]
  by_cases h : a ∈ ifpStage cands step i <;> simp [h]

/-- `X_{i+1} = X_i` (as sets) iff stage `i` adds nothing. -/
theorem ifpStage_fixed_iff (i : Nat) :
    SetEq (ifpStage cands step (i + 1)) (ifpStage cands step i) ↔ ifpNew cands step (ifpStage cands step i) = [] := by
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.2
    intro a ha
    have h1 : a ∈ ifpStage cands step (i + 1) := List.mem_append_right _ ha
    have h2 := (h a).1 h1
    simp only [ifpNew, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at ha
    exact ha.2.1 h2
  · intro h a
    simp only [ifpStage, h, List.append_nil]

theorem ifpStage_sub : ∀ (i : Nat) (a : List Val), a ∈ ifpStage cands step i → a ∈ cands
  | 0, a, h => by simp [ifpStage] at h
  | i + 1, a, h => by
    rcases (mem_ifpStage_succ cands step i a).1 h with h | h
    · exact ifpStage_sub i a h
    · exact h.1

theorem ifpIter_ne_nil : ∀ (n : Nat) (X : List (List Val)), ifpIter cands step n X ≠ []
  | 0, X => by simp [ifpIter]
  | n + 1, X => by
    simp only [ifpIter]
    split <;> simp

theorem getLastD_indep {α : Type} : ∀ {l : List α} (a b : α), l ≠ [] → l.getLastD a = l.getLastD b
  | [], _, _, h => absurd rfl h
  | [x], _, _, _ => rfl
  | x :: y :: l, a, b, _ => by
    simp only [List.getLastD_cons]

theorem ifpIter_stage : ∀ (n i : Nat), ∃ k ≤ n,
    (ifpIter cands step n (ifpStage cands step i)).getLastD [] = ifpStage cands step (i + k) ∧
    (∀ j < k, ifpNew cands step (ifpStage cands step (i + j)) ≠ []) ∧
    (k < n → ifpNew cands step (ifpStage cands step (i + k)) = [])
  | 0, i => ⟨0, Nat.le_refl _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  | n + 1, i => by
    by_cases hn : ifpNew cands step (ifpStage cands step i) = []
    · refine ⟨0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => hn⟩
      have : (cands.filter (fun a => !decide (a ∈ ifpStage cands step i) && step (ifpStage cands step i) a)) = [] := hn
      simp only [ifpIter, this, ite_true]
      rfl
    · obtain ⟨k, hk, h1, h2, h3⟩ := ifpIter_stage n (i + 1)
      refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
      · have : ¬ (cands.filter (fun a => !decide (a ∈ ifpStage cands step i) && step (ifpStage cands step i) a)) = [] := hn
        simp only [ifpIter, this, ite_false, List.getLastD_cons]
        have e : ifpStage cands step i ++ List.filter (fun a => !decide (a ∈ ifpStage cands step i) &&
            step (ifpStage cands step i) a) cands = ifpStage cands step (i + 1) := rfl
        rw [e, getLastD_indep _ [] (ifpIter_ne_nil cands step n _), h1]
        congr 1; omega
      · intro j hj
        cases j with
        | zero => simpa using hn
        | succ j =>
          have := h2 j (by omega)
          rwa [show i + 1 + j = i + (j + 1) by omega] at this
      · intro hkn
        have := h3 (by omega)
        rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ {l1 l2 : List α}, l1.Nodup → (∀ a ∈ l1, a ∈ l2) →
    l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hn, hs => by
    have ha := hs a List.mem_cons_self
    have hn' := List.nodup_cons.1 hn
    have ih := nodup_length_le (l2 := l2.erase a) hn'.2 (fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => hn'.1 (e ▸ hb))).2 (hs b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem ha] at ih
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem ifpStage_grow : ∀ k, (∀ j < k, ifpNew cands step (ifpStage cands step j) ≠ []) →
    ∃ w : List (List Val), w.Nodup ∧ w.length = k ∧ ∀ a ∈ w, a ∈ ifpStage cands step k
  | 0, _ => ⟨[], List.nodup_nil, rfl, fun a h => by simp at h⟩
  | k + 1, h => by
    obtain ⟨w, hw1, hw2, hw3⟩ := ifpStage_grow k (fun j hj => h j (by omega))
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h k (by omega))
    have ha' := ha
    simp only [ifpNew, List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at ha'
    refine ⟨a :: w, List.nodup_cons.2 ⟨fun hm => ha'.2.1 (hw3 a hm), hw1⟩, by simp [hw2], ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_append_right _ ha
    · exact List.mem_append_left _ (hw3 b hb)

/-- **C-4.3-IFP (`ifpLoop_first_fixed`)**: the evaluator's result is `X_m` for the least
`m` with `X_{m+1} = X_m`. -/
theorem ifpLoop_first_fixed : ∃ m,
    ifpLoop cands step = ifpStage cands step m ∧
    SetEq (ifpStage cands step (m + 1)) (ifpStage cands step m) ∧
    ∀ i < m, ¬ SetEq (ifpStage cands step (i + 1)) (ifpStage cands step i) := by
  obtain ⟨k, hk, h1, h2, h3⟩ := ifpIter_stage cands step (cands.length + 1) 0
  have hlt : k < cands.length + 1 := by
    refine Nat.lt_of_le_of_ne hk (fun he => ?_)
    obtain ⟨w, hw1, hw2, hw3⟩ := ifpStage_grow cands step k (fun j hj => by simpa using h2 j hj)
    have := nodup_length_le hw1 (fun a ha => ifpStage_sub cands step k a (hw3 a ha))
    omega
  refine ⟨k, ?_, ?_, fun i hi => ?_⟩
  · have e : ifpLoop cands step = (ifpIter cands step (cands.length + 1) (ifpStage cands step 0)).getLastD [] := rfl
    rw [e, h1, Nat.zero_add]
  · rw [ifpStage_fixed_iff]; simpa using h3 hlt
  · rw [ifpStage_fixed_iff]; simpa using h2 i hi

end Ifp

/-- **C-4.3-IFP (`evalD_ifp_first`)**: "The atom holds iff `val(t̄) ∈ X_∞`", `X_∞` the
first fixed stage, with no component `⊥` (FS-4.3 atoms). -/
theorem evalD_ifp_first (D : List Val) (N : Nat) (S : Struct) (P : Params) (X : Nat)
    (xs : List (Nat × Srt)) (φ : Formula) (ts : List Term) (env : Nat → Val) (ρ : Nat → List (List Val)) :
    let cands := tuples D N (xs.map Prod.snd)
    let step := fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)
    ∃ m, SetEq (ifpStage cands step (m + 1)) (ifpStage cands step m) ∧
      (∀ i < m, ¬ SetEq (ifpStage cands step (i + 1)) (ifpStage cands step i)) ∧
      (evalD D N S P (.ifp X xs φ ts) env ρ = true ↔
        noBot (ts.map (evalT P env)) = true ∧ ts.map (evalT P env) ∈ ifpStage cands step m) := by
  intro cands step
  obtain ⟨m, h1, h2, h3⟩ := ifpLoop_first_fixed cands step
  refine ⟨m, h2, h3, ?_⟩
  show atomIn _ (ifpLoop cands step) = true ↔ _
  rw [h1]
  simp [atomIn]

end Quintessence.C47.Faith
