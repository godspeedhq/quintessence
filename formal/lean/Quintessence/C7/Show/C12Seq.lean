import Quintessence.C43.Phase2.Framework

/-!
# C7-Show, V4-C12: the `orderBy*` output of the modified template under C-7 Δ7-1

Status: **Definitions and theorems** (grader's check for `validation/results/C7-show/V4-C12.md`).
No `sorry`, no `admit`, no `native_decide`, no added axioms.

Scope. This file checks the **output side** of the modified V4-C12 template's `orderByDue()` /
`orderByRate()` observers under C-7's decoder charge (`C7.decCharge7`, FS-11.2 as amended by
Δ7-1). It does **not** model the E₅ cost of the walk (the TC over the order chain), the B+-tree,
the rate chain's maintenance, or the RAM cost of the `Dense` check; those are argued [IA] in the
result file.

The walk is modelled as an iteration over an order chain (`nx`: an association list
`id ↦ next id`) from a first id, carrying a counter that may advance only while a position head
`Pos(0..N−1)` contains the next value (`k < N`), as in the template's TC edge
`Nx(e, e′) ∧ i′ = i + 1 ∧ Pos(i′)`. The observer's answer relation is the set of reached
`(i, id)` pairs, decoded by `seq(0)`.

## Results
* `walk_eq_numberFrom` — every walk output, whatever the chain, fuel or `N`, is `numberFrom k ids`
  for the list `ids` of ids it visited (positions `k, k+1, …` in visit order).
* `dense_numberFrom_zero`, `dense_walk_zero` — numbered from 0, the answer satisfies
  `Dense(0, R)` (positions are a permutation of `0..|R|−1`). No assumption on the ids.
* `decCharge7_walk` — so its C-7 decoder charge is `‖R‖_u + |R| + 1`.
* `runQ_numberFrom_zero` — and `seq(0)` outputs exactly the visited ids, in visit order.
* `not_dense_numberFrom_one`, `shift_numberFrom_one` — a walk numbered from 1 is **not** dense
  (frozen charge applies); renumbering by `i − 1` gives the dense relation.
* `decCharge7_lt_frozen` — for `n ≥ 2` the C-7 charge is strictly below the frozen one.
* Example-run vectors (challenge 12 steps 5 and 6) by `decide`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C7.Show.C12

open Quintessence.C43 (Val dedup cellsT)
open Quintessence.C43.P2 (Dec DV SOut cellsR clog2 intKey dropCol colDistinct)

/-! ## Verbatim copy of the C-7 charge rule

`C7/Charge7.lean` has no compiled `.olean` in this tree, and `scripts/leancheck.ps1` checks one
file without building its imports, so the definitions below are copied **verbatim** from
`C7/Charge7.lean` (`posCol`, `denseRange`, `Dense`, `denseB`, `denseB_iff`, `decCharge7`,
`decCharge7_seq_dense`, `length_le_sum_cellsT`, `length_le_cellsR`, `decCharge7_seq_linear`,
`denseRange_nodup`, `dense_colDistinct`, `dense_mem`), under this namespace. -/

def posCol (pos : Nat) (R : List (List Val)) : List Val :=
  (dedup R).map (fun t => t.getD pos .bot)

def denseRange (n : Nat) : List Val :=
  (List.range n).map (fun (k : Nat) => Val.int (Int.ofNat k))

def Dense (pos : Nat) (R : List (List Val)) : Prop :=
  (posCol pos R).Perm (denseRange (dedup R).length)

def denseB (pos : Nat) (R : List (List Val)) : Bool :=
  (posCol pos R).isPerm (denseRange (dedup R).length)

theorem denseB_iff (pos : Nat) (R : List (List Val)) : denseB pos R = true ↔ Dense pos R := by
  unfold denseB Dense
  exact List.isPerm_iff

def decCharge7 (u : Nat) : Dec → DV → Nat
  | .seq pos, .rel R =>
    if denseB pos R then cellsR u R + (dedup R).length + 1
    else Dec.charge u (.seq pos) (.rel R)
  | .comp d2 d1, x => decCharge7 u d1 x + decCharge7 u d2 (d1.run x)
  | d, x => Dec.charge u d x

theorem decCharge7_seq_dense {u pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    decCharge7 u (.seq pos) (.rel R) = cellsR u R + (dedup R).length + 1 := by
  have hb : denseB pos R = true := (denseB_iff pos R).2 h
  simp [decCharge7, hb]

theorem length_le_sum_cellsT (u : Nat) : ∀ (l : List (List Val)), l.length ≤ (l.map (cellsT u)).sum
  | [] => by simp
  | t :: l => by
    have ih := length_le_sum_cellsT u l
    simp only [List.length_cons, List.map_cons, List.sum_cons, cellsT]
    omega

theorem length_le_cellsR (u : Nat) (R : List (List Val)) : (dedup R).length ≤ cellsR u R :=
  length_le_sum_cellsT u (dedup R)

theorem decCharge7_seq_linear {u pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    decCharge7 u (.seq pos) (.rel R) ≤ 2 * cellsR u R + 1 := by
  rw [decCharge7_seq_dense h]
  have := length_le_cellsR u R
  omega

theorem denseRange_nodup (n : Nat) : (denseRange n).Nodup := by
  unfold denseRange
  refine List.Pairwise.map _ ?_ List.nodup_range
  intro a b hab he
  simp only [Val.int.injEq, Int.ofNat.injEq] at he
  exact hab he

theorem dense_colDistinct {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    colDistinct pos (dedup R) = true := by
  have hn : (posCol pos R).Nodup := h.nodup_iff.2 (denseRange_nodup _)
  unfold colDistinct
  exact decide_eq_true hn

theorem dense_mem {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    ∀ k : Nat, k < (dedup R).length → Val.int (Int.ofNat k) ∈ posCol pos R := by
  intro k hk
  refine h.mem_iff.2 ?_
  unfold denseRange
  exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

/-! ## The walk and its answer -/

/-- The answer tuples `(k, x₀), (k+1, x₁), …` of an ordered walk numbered from `k`. -/
def numberFrom : Nat → List Int → List (List Val)
  | _, [] => []
  | k, x :: xs => [Val.int (Int.ofNat k), Val.int x] :: numberFrom (k + 1) xs

/-- Successor in an order chain given as an association list. -/
def next (nx : List (Int × Int)) (e : Int) : Option Int :=
  (nx.find? (fun p => p.1 == e)).map (·.2)

/-- The walk: from `e` at counter `k`, emit `(k, e)` if `Pos(k)` exists (`k < N`), then follow
the chain. `fuel` bounds the TC's reach (any value ≥ the chain length). -/
def walk (nx : List (Int × Int)) (N : Nat) : Nat → Nat → Int → List (List Val)
  | 0, _, _ => []
  | f + 1, k, e =>
    if k < N then
      [Val.int (Int.ofNat k), Val.int e] ::
        (match next nx e with
         | some e' => walk nx N f (k + 1) e'
         | none => [])
    else []

/-- The ids the walk visits, in order. -/
def walkIds (nx : List (Int × Int)) (N : Nat) : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | f + 1, k, e =>
    if k < N then
      e :: (match next nx e with
            | some e' => walkIds nx N f (k + 1) e'
            | none => [])
    else []

theorem walk_eq_numberFrom (nx : List (Int × Int)) (N : Nat) :
    ∀ (f k : Nat) (e : Int), walk nx N f k e = numberFrom k (walkIds nx N f k e)
  | 0, k, e => by simp [walk, walkIds, numberFrom]
  | f + 1, k, e => by
    unfold walk walkIds
    by_cases hk : k < N
    · simp only [hk, ite_true]
      cases hn : next nx e with
      | none => simp [numberFrom]
      | some e' =>
        simp only [numberFrom]
        rw [walk_eq_numberFrom nx N f (k + 1) e']
    · simp [hk, numberFrom]

theorem length_numberFrom : ∀ (k : Nat) (xs : List Int), (numberFrom k xs).length = xs.length
  | _, [] => rfl
  | k, x :: xs => by simp [numberFrom, length_numberFrom (k + 1) xs]

theorem mem_numberFrom : ∀ {k : Nat} {xs : List Int} {t : List Val}, t ∈ numberFrom k xs →
    ∃ j : Nat, ∃ y : Int, k ≤ j ∧ t = [Val.int (Int.ofNat j), Val.int y]
  | _, [], t, h => by simp [numberFrom] at h
  | k, x :: xs, t, h => by
    simp only [numberFrom, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k, x, Nat.le_refl k, h⟩
    · obtain ⟨j, y, hj, ht⟩ := mem_numberFrom h
      exact ⟨j, y, by omega, ht⟩

/-- The position column of `numberFrom k xs`. -/
theorem pos_numberFrom : ∀ (k : Nat) (xs : List Int),
    (numberFrom k xs).map (fun t => t.getD 0 .bot) =
      (List.range' k xs.length).map (fun (j : Nat) => Val.int (Int.ofNat j))
  | _, [] => rfl
  | k, x :: xs => by
    simp only [numberFrom, List.map_cons, List.length_cons, List.range'_succ]
    rw [pos_numberFrom (k + 1) xs]
    rfl

theorem nodup_numberFrom : ∀ (k : Nat) (xs : List Int), (numberFrom k xs).Nodup
  | _, [] => List.nodup_nil
  | k, x :: xs => by
    simp only [numberFrom]
    refine List.nodup_cons.2 ⟨?_, nodup_numberFrom (k + 1) xs⟩
    intro hm
    obtain ⟨j, y, hj, he⟩ := mem_numberFrom hm
    simp only [List.cons.injEq, Val.int.injEq, Int.ofNat.injEq, and_true] at he
    rcases he with ⟨h1, -⟩
    omega

/-- `dedup` is the identity on a duplicate-free list. -/
theorem dedup_of_nodup {α : Type} [DecidableEq α] : ∀ {l : List α}, l.Nodup → dedup l = l
  | [], _ => rfl
  | a :: l, h => by
    have ha : a ∉ l := (List.nodup_cons.1 h).1
    have hl : l.Nodup := (List.nodup_cons.1 h).2
    simp [dedup, ha, dedup_of_nodup hl]

theorem dedup_numberFrom (k : Nat) (xs : List Int) : dedup (numberFrom k xs) = numberFrom k xs :=
  dedup_of_nodup (nodup_numberFrom k xs)

/-- **Dense**: a walk answer numbered from 0 satisfies `Dense(0, R)`, for any ids. -/
theorem dense_numberFrom_zero (xs : List Int) : Dense 0 (numberFrom 0 xs) := by
  have h1 : posCol 0 (numberFrom 0 xs) = denseRange (dedup (numberFrom 0 xs)).length := by
    unfold posCol denseRange
    rw [dedup_numberFrom, pos_numberFrom, length_numberFrom, List.range_eq_range']
  unfold Dense
  rw [h1] <;> exact List.Perm.refl _

/-- **Dense** for every walk started at counter 0 (any chain, fuel, `N`). -/
theorem dense_walk_zero (nx : List (Int × Int)) (N f : Nat) (e : Int) :
    Dense 0 (walk nx N f 0 e) := by
  rw [walk_eq_numberFrom]
  exact dense_numberFrom_zero _

/-- **The C-7 charge of the `orderBy*` decoder**: `‖R‖_u + |R| + 1`. -/
theorem decCharge7_walk (u : Nat) (nx : List (Int × Int)) (N f : Nat) (e : Int) :
    decCharge7 u (.seq 0) (.rel (walk nx N f 0 e)) =
      cellsR u (walk nx N f 0 e) + (walkIds nx N f 0 e).length + 1 := by
  rw [decCharge7_seq_dense (dense_walk_zero nx N f e)]
  rw [walk_eq_numberFrom, dedup_numberFrom, length_numberFrom]

/-- The charge is at most `2·‖R‖_u + 1` (C-7's `decCharge7_seq_linear`). -/
theorem decCharge7_walk_linear (u : Nat) (nx : List (Int × Int)) (N f : Nat) (e : Int) :
    decCharge7 u (.seq 0) (.rel (walk nx N f 0 e)) ≤ 2 * cellsR u (walk nx N f 0 e) + 1 :=
  decCharge7_seq_linear (dense_walk_zero nx N f e)

theorem pairwise_numberFrom : ∀ (k : Nat) (xs : List Int),
    (numberFrom k xs).Pairwise (fun a b => decide (intKey 0 a ≤ intKey 0 b) = true)
  | _, [] => List.Pairwise.nil
  | k, x :: xs => by
    simp only [numberFrom]
    refine List.Pairwise.cons ?_ (pairwise_numberFrom (k + 1) xs)
    intro b hb
    obtain ⟨j, y, hj, rfl⟩ := mem_numberFrom hb
    have hle : Int.ofNat k ≤ Int.ofNat j := by
      show ((k : Nat) : Int) ≤ ((j : Nat) : Int)
      omega
    exact decide_eq_true hle

theorem drop_numberFrom : ∀ (k : Nat) (xs : List Int),
    (numberFrom k xs).map (dropCol 0) = xs.map (fun x => [Val.int x])
  | _, [] => rfl
  | k, x :: xs => by
    simp only [numberFrom, List.map_cons, drop_numberFrom (k + 1) xs]
    rfl

/-- **Output**: `seq(0)` on the walk answer is exactly the visited ids, in visit order. -/
theorem runQ_numberFrom_zero (xs : List Int) :
    Dec.runQ (.seq 0) (numberFrom 0 xs) = .seq (xs.map (fun x => [Val.int x])) := by
  have hd := dense_colDistinct (dense_numberFrom_zero xs)
  simp only [Dec.runQ, Dec.run, hd, ite_true, DV.toOut]
  rw [dedup_numberFrom, List.mergeSort_of_pairwise (pairwise_numberFrom 0 xs), drop_numberFrom]

/-- A walk whose counter starts at 1 (X-ORD TP B9 style) is **not** dense, so it keeps the frozen
charge (`decCharge7_seq_not_dense`). -/
theorem not_dense_numberFrom_one (x : Int) (xs : List Int) :
    ¬ Dense 0 (numberFrom 1 (x :: xs)) := by
  intro h
  have h0 := dense_mem h 0 (by rw [dedup_numberFrom, length_numberFrom]; simp)
  unfold posCol at h0
  rw [dedup_numberFrom] at h0
  obtain ⟨t, ht, he⟩ := List.mem_map.1 h0
  obtain ⟨j, y, hj, rfl⟩ := mem_numberFrom ht
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Val.int.injEq,
    Int.ofNat.injEq] at he
  omega

/-- Renumbering by `i − 1` inside the query (charged by E₇ = E₅ per tuple) gives the dense
relation. -/
def shiftDown (t : List Val) : List Val :=
  match t with
  | [Val.int i, v] => [Val.int (i - 1), v]
  | t => t

theorem shift_numberFrom : ∀ (k : Nat) (xs : List Int),
    (numberFrom (k + 1) xs).map shiftDown = numberFrom k xs
  | _, [] => rfl
  | k, x :: xs => by
    simp only [numberFrom, List.map_cons, shift_numberFrom (k + 1) xs]
    have h : Int.ofNat (k + 1) - 1 = Int.ofNat k := by
      show ((k + 1 : Nat) : Int) - 1 = ((k : Nat) : Int)
      omega
    simp only [shiftDown, h]

theorem shift_numberFrom_one (xs : List Int) :
    Dense 0 ((numberFrom 1 xs).map shiftDown) := by
  rw [shift_numberFrom 0 xs]
  exact dense_numberFrom_zero xs

/-- For `n ≥ 2` answers, the C-7 charge is strictly below the frozen `seq` charge. -/
theorem decCharge7_lt_frozen (u : Nat) (xs : List Int) (hn : 2 ≤ xs.length) :
    decCharge7 u (.seq 0) (.rel (numberFrom 0 xs)) <
      Dec.charge u (.seq 0) (.rel (numberFrom 0 xs)) := by
  rw [decCharge7_seq_dense (dense_numberFrom_zero xs)]
  simp only [Dec.charge, dedup_numberFrom, length_numberFrom]
  have hc : 2 ≤ clog2 (xs.length + 1) := by
    unfold clog2
    split
    · omega
    · have : 1 ≤ Nat.log2 (xs.length + 1 - 1) := by
        rw [Nat.le_log2 (by omega)]
        simp only [Nat.pow_one]
        omega
      omega
  have : xs.length * 2 ≤ xs.length * clog2 (xs.length + 1) := Nat.mul_le_mul_left _ hc
  omega

/-! ## Challenge 12 example run (steps 5 and 6), by `decide` -/

/-- Rate chain after step 3: 3 (1.00) → 1 (1.5) → 4 (2) → 2 (NaN); `N = 4` rows. -/
def rateNx : List (Int × Int) := [(3, 1), (1, 4), (4, 2)]
/-- Due chain: 1 (18:00Z Apr 3) → 2 (19:00Z) → 4 (05:30Z Apr 4) → 3 (15:00Z Apr 30). -/
def dueNx : List (Int × Int) := [(1, 2), (2, 4), (4, 3)]

example : walkIds rateNx 4 10 0 3 = [3, 1, 4, 2] := by decide
example : walkIds dueNx 4 10 0 1 = [1, 2, 4, 3] := by decide
example : walk rateNx 4 10 0 3 = numberFrom 0 [3, 1, 4, 2] := by decide
/-- `seq(0)` charge at `u = 64`: C-7 `12 + 4 + 1 = 17`, frozen `12 + 4·3 + 1 = 25`. -/
example : decCharge7 64 (.seq 0) (.rel (walk rateNx 4 10 0 3)) = 17 := by decide
example : Dec.charge 64 (.seq 0) (.rel (walk rateNx 4 10 0 3)) = 25 := by decide
example : decCharge7 64 (.seq 0) (.rel (walk dueNx 4 10 0 1)) = 17 := by decide
/-- Numbered from 1 the same answer is not dense: the frozen charge 25 stays. -/
example : decCharge7 64 (.seq 0) (.rel (numberFrom 1 [3, 1, 4, 2])) = 25 := by decide
/-- A position head too short (`N = 3`) cuts the walk; the prefix is still dense, but
incomplete: the template must keep `Pos(0..n−1)`. -/
example : walkIds rateNx 3 10 0 3 = [3, 1, 4] := by decide

end Quintessence.C7.Show.C12
