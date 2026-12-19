import Quintessence.Checker.Template

/-!
# A0–A6 checker (1b): the table form of the bounded explorer (for kernel checking)

Status: **Machine-checked** (no `sorry`, no `native_decide`, no added axiom).

The recursive `explore` hands each successor state to the next level as the unevaluated
`invoke` result, and the kernel re-evaluates it at every use [Experimental: `I6Check` timings in
`CHECKER.md`]. The table form avoids this: the state space up to depth `d` is given as a list of
**literal** entries (depth tag, state, successor index per enumerated operation), produced by any
untrusted means (here: `#eval`, then pasted); the kernel only checks the table.

* `Entry`, `entryOK L K d T e` (the per-state check at `e`, and, if `e.depth < d`, each `ok`
  successor equals the listed entry, whose depth is at most `e.depth + 1`), `tableCheck`.
* **`table_sound`**: `tableCheck L K d T = true → ∀ n ≤ d, Runs L K K.σ₀ n σ → ClausesAt L K σ`.
* Kernel splitting: `entriesOK` on index ranges, `entriesOK_append`, `tableCheck_of`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.Checker

open Quintessence.C5 (Logic5)
open Quintessence.C6

structure Entry where
  depth : Nat
  st : St6
  /-- for the `i`-th enumerated operation: the index of its `ok` successor in the table -/
  succ : List (Option Nat)

variable {S : TSys} (L : Logic5 Formula6 Query6) (K : Template6 S)

/-- The successor of the `i`-th operation is listed, with a depth at most one more. -/
def succListed (T : List Entry) (e : Entry) (σ : St6) (o : S.Op) (i : Nat) : Bool :=
  match inv L K σ o with
  | .ok σ' _ _ => match e.succ[i]? with
    | some (some j) => match T[j]? with
      | some e' => decide (σ' = e'.st) && decide (e'.depth ≤ e.depth + 1)
      | none => false
    | _ => false
  | _ => true

def entryOK (d : Nat) (T : List Entry) (e : Entry) : Bool :=
  stateCheck L K e.st && (!decide (e.depth < d) || match K.alpha e.st with
    | none => false
    | some s => (List.range (K.dom s).length).all fun i => match (K.dom s)[i]? with
      | some o => succListed L K T e e.st o i
      | none => true)

def headOK (T : List Entry) : Bool :=
  match T[0]? with
  | some e => decide (e.st = K.σ₀) && decide (e.depth = 0)
  | none => false

def entriesOK (d : Nat) (T : List Entry) (lo n : Nat) : Bool :=
  (List.range' lo n).all fun j => match T[j]? with
    | some e => entryOK L K d T e
    | none => true

def tableCheck (d : Nat) (T : List Entry) : Bool :=
  headOK K T && entriesOK L K d T 0 T.length

theorem entriesOK_append {d : Nat} {T : List Entry} {lo m n : Nat}
    (h1 : entriesOK L K d T lo m = true) (h2 : entriesOK L K d T (lo + m) n = true) :
    entriesOK L K d T lo (m + n) = true := by
  unfold entriesOK at *
  rw [← List.range'_append_1]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

theorem tableCheck_of {d : Nat} {T : List Entry} (h0 : headOK K T = true)
    (h1 : entriesOK L K d T 0 T.length = true) : tableCheck L K d T = true := by
  simp [tableCheck, h0, h1]

theorem entry_mem_ok {d : Nat} {T : List Entry} (h : entriesOK L K d T 0 T.length = true)
    {e : Entry} (he : e ∈ T) : entryOK L K d T e = true := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have := List.all_eq_true.1 h j (by simp [List.mem_range']; omega)
  simpa [hj] using this

/-- **Soundness of the table check.** -/
theorem table_sound {d : Nat} {T : List Entry} (h : tableCheck L K d T = true) :
    ∀ n σ, n ≤ d → Runs L K K.σ₀ n σ → ClausesAt L K σ := by
  simp only [tableCheck, Bool.and_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  -- from an entry at depth k, every run of length n with k + n ≤ d
  have gen : ∀ σ n σ', Runs L K σ n σ' → ∀ e ∈ T, e.st = σ → e.depth + n ≤ d → ClausesAt L K σ' := by
    intro σ n σ' hr
    induction hr with
    | nil σ =>
      intro e he hst _
      have := entry_mem_ok L K hall he
      simp only [entryOK, Bool.and_eq_true] at this
      rw [← hst]; exact stateCheck_sound L K this.1
    | @cons σ σ₁ σ' s o Z outs n ha ho hi _ ih =>
      intro e he hst hd
      have hok := entry_mem_ok L K hall he
      simp only [entryOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hok
      rcases hok.2 with hlt | hm
      · omega
      · rw [hst, ha] at hm
        dsimp only at hm
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ho
        have := List.all_eq_true.1 hm i (List.mem_range.2 hi')
        simp only [List.getElem?_eq_getElem hi', succListed, hi] at this
        split at this
        · rename_i j hj
          split at this
          · rename_i e' he'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at this
            exact ih e' (List.mem_of_getElem? he') this.1.symm (by omega)
          · cases this
        · cases this
  obtain ⟨e, he0⟩ : ∃ e, T[0]? = some e := by
    unfold headOK at h0; split at h0
    · rename_i e he; exact ⟨e, he⟩
    · cases h0
  have := h0
  simp only [headOK, he0, Bool.and_eq_true, decide_eq_true_eq] at this
  intro n σ hn hr
  exact gen _ _ _ hr e (List.mem_of_getElem? he0) this.1 (by omega)

end Quintessence.Checker
