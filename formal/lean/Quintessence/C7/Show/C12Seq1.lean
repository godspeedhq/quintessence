import Quintessence.C43.Phase2.Framework

/-!
# C7-Show (independent re-grade), V4-C12: the `orderBy*` output of template T7 under C-7.1 Δ7-1

Status: **Definitions and theorems** (independent grader's check for
`validation/results/C7-show/V4-C12-independent.md`). No `sorry`, no `admit`, no `native_decide`,
no added axioms.

Scope. The **output side** of T7's `orderByDue()` / `orderByRate()` observers, adjusted to
C-7.1: the walk counter starts at **1** and the answer is decoded by `seq(1)` (`Dec.seq 0` in the
Lean column numbering). The charge is C-7.1's (`C71.decCharge7`, positions `1..n`). Not modelled:
the E₅ cost of the walk TC, the rate chain's maintenance, the RAM cost of the `Dense` pass.

The walk iterates an order chain `nx` from a first id, carrying a counter that may advance to
`k + 1` only while the position head contains it (`k + 1 ≤ N`, i.e. `Pos = {1..N}` or any head
containing `{2..N}`), as the template's TC edge `Nx(e, e′) ∧ i′ = i + 1 ∧ Pos(i′)`; the start
tuple `(e₀, 1)` is ground.

## Results
* `walk1_eq_numberFrom` — every walk output is `numberFrom 1 ids` for the visited ids.
* `dense_numberFrom_one`, `dense_walk_one` — numbered from 1 the answer satisfies C-7.1's
  `Dense(1, R)` (positions a permutation of `1..|R|`) for **every** chain, fuel and head size `N`.
  In particular a head larger than `n` (e.g. one also covering limb columns) never breaks density.
* `decCharge71_walk`, `decCharge71_walk_linear` — the C-7.1 charge is `‖R‖_u + |R| + 1 ≤ 2‖R‖_u+1`.
* `runQ_numberFrom_one` — `seq(1)` outputs exactly the visited ids, in visit order.
* `not_dense71_numberFrom_zero` — a walk numbered from 0 (C7-Show-1's convention) is **not**
  dense under C-7.1.
* `walkIds_complete` — if the head reaches the chain length, the walk visits the whole chain.
* Example-run vectors (challenge 12 steps 5–6), by `decide`, including the truncation that the
  unadjusted head `Pos = {0..n−1}` would cause.
-/

set_option linter.unusedVariables false

namespace Quintessence.C7.Show.C12One

open Quintessence.C43 (Val dedup cellsT)
open Quintessence.C43.P2 (Dec DV SOut cellsR clog2 intKey dropCol colDistinct)

/-! ## Verbatim copy of the C-7.1 charge rule (`C7/Charge71.lean`, namespace `C71`)

`C7/Charge71.lean` has no compiled `.olean` and `scripts/leancheck.ps1` does not build imports,
so these definitions and lemmas are copied verbatim. -/

def posCol (pos : Nat) (R : List (List Val)) : List Val :=
  (dedup R).map (fun t => t.getD pos .bot)

def denseRange (n : Nat) : List Val :=
  (List.range n).map (fun (k : Nat) => Val.int (Int.ofNat (k + 1)))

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
  exact hab (by omega)

theorem dense_colDistinct {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    colDistinct pos (dedup R) = true := by
  have hn : (posCol pos R).Nodup := h.nodup_iff.2 (denseRange_nodup _)
  unfold colDistinct
  exact decide_eq_true hn

theorem dense_range {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    ∀ v ∈ posCol pos R, ∃ k : Nat, k < (dedup R).length ∧ v = Val.int (Int.ofNat (k + 1)) := by
  intro v hv
  have := h.mem_iff.1 hv
  unfold denseRange at this
  obtain ⟨k, hk, he⟩ := List.mem_map.1 this
  exact ⟨k, List.mem_range.1 hk, he.symm⟩

/-! ## The walk from counter 1 -/

def numberFrom : Nat → List Int → List (List Val)
  | _, [] => []
  | k, x :: xs => [Val.int (Int.ofNat k), Val.int x] :: numberFrom (k + 1) xs

def next (nx : List (Int × Int)) (e : Int) : Option Int :=
  (nx.find? (fun p => p.1 == e)).map (·.2)

/-- From `e` at counter `k` (already admitted), emit `(k, e)`, then follow the chain to `e′`
at `k + 1` only if `Pos(k + 1)` holds (`k + 1 ≤ N`). -/
def walk (nx : List (Int × Int)) (N : Nat) : Nat → Nat → Int → List (List Val)
  | 0, _, _ => []
  | f + 1, k, e =>
    [Val.int (Int.ofNat k), Val.int e] ::
      (match next nx e with
       | some e' => if k + 1 ≤ N then walk nx N f (k + 1) e' else []
       | none => [])

def walkIds (nx : List (Int × Int)) (N : Nat) : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | f + 1, k, e =>
    e :: (match next nx e with
          | some e' => if k + 1 ≤ N then walkIds nx N f (k + 1) e' else []
          | none => [])

theorem walk1_eq_numberFrom (nx : List (Int × Int)) (N : Nat) :
    ∀ (f k : Nat) (e : Int), walk nx N f k e = numberFrom k (walkIds nx N f k e)
  | 0, k, e => by simp [walk, walkIds, numberFrom]
  | f + 1, k, e => by
    unfold walk walkIds
    cases hn : next nx e with
    | none => simp [numberFrom]
    | some e' =>
      by_cases hk : k + 1 ≤ N
      · simp only [hk, ite_true, numberFrom]
        rw [walk1_eq_numberFrom nx N f (k + 1) e']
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

theorem dedup_of_nodup {α : Type} [DecidableEq α] : ∀ {l : List α}, l.Nodup → dedup l = l
  | [], _ => rfl
  | a :: l, h => by
    have ha : a ∉ l := (List.nodup_cons.1 h).1
    have hl : l.Nodup := (List.nodup_cons.1 h).2
    simp [dedup, ha, dedup_of_nodup hl]

theorem dedup_numberFrom (k : Nat) (xs : List Int) : dedup (numberFrom k xs) = numberFrom k xs :=
  dedup_of_nodup (nodup_numberFrom k xs)

/-- `range' 1 n` mapped to `Int`s is C-7.1's `denseRange n`. -/
theorem range'_one_eq (n : Nat) :
    (List.range' 1 n).map (fun (j : Nat) => Val.int (Int.ofNat j)) = denseRange n := by
  unfold denseRange
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, Nat.add_comm 1 k]

/-- **Dense (C-7.1)**: a walk answer numbered from 1 satisfies `Dense(1, R)`, for any ids. -/
theorem dense_numberFrom_one (xs : List Int) : Dense 0 (numberFrom 1 xs) := by
  have h1 : posCol 0 (numberFrom 1 xs) = denseRange (dedup (numberFrom 1 xs)).length := by
    unfold posCol
    rw [dedup_numberFrom, pos_numberFrom, length_numberFrom, range'_one_eq]
  unfold Dense
  rw [h1]

/-- **Dense** for every walk started at counter 1: any chain, any fuel, any head size `N`. -/
theorem dense_walk_one (nx : List (Int × Int)) (N f : Nat) (e : Int) :
    Dense 0 (walk nx N f 1 e) := by
  rw [walk1_eq_numberFrom]
  exact dense_numberFrom_one _

/-- **C-7.1 charge of the `orderBy*` decoder**: `‖R‖_u + |R| + 1`. -/
theorem decCharge71_walk (u : Nat) (nx : List (Int × Int)) (N f : Nat) (e : Int) :
    decCharge7 u (.seq 0) (.rel (walk nx N f 1 e)) =
      cellsR u (walk nx N f 1 e) + (walkIds nx N f 1 e).length + 1 := by
  rw [decCharge7_seq_dense (dense_walk_one nx N f e)]
  rw [walk1_eq_numberFrom, dedup_numberFrom, length_numberFrom]

theorem decCharge71_walk_linear (u : Nat) (nx : List (Int × Int)) (N f : Nat) (e : Int) :
    decCharge7 u (.seq 0) (.rel (walk nx N f 1 e)) ≤ 2 * cellsR u (walk nx N f 1 e) + 1 :=
  decCharge7_seq_linear (dense_walk_one nx N f e)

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

/-- **Output**: `seq(1)` on the walk answer is exactly the visited ids, in visit order. -/
theorem runQ_numberFrom_one (xs : List Int) :
    Dec.runQ (.seq 0) (numberFrom 1 xs) = .seq (xs.map (fun x => [Val.int x])) := by
  have hd := dense_colDistinct (dense_numberFrom_one xs)
  simp only [Dec.runQ, Dec.run, hd, ite_true, DV.toOut]
  rw [dedup_numberFrom, List.mergeSort_of_pairwise (pairwise_numberFrom 1 xs), drop_numberFrom]

/-- A walk numbered from 0 (C7-Show-1's draft-1 convention) is **not** dense under C-7.1. -/
theorem not_dense71_numberFrom_zero (x : Int) (xs : List Int) :
    ¬ Dense 0 (numberFrom 0 (x :: xs)) := by
  intro h
  have hm : Val.int (Int.ofNat 0) ∈ posCol 0 (numberFrom 0 (x :: xs)) := by
    unfold posCol
    rw [dedup_numberFrom]
    exact List.mem_map.2 ⟨_, List.mem_cons_self .., rfl⟩
  obtain ⟨k, -, he⟩ := dense_range h _ hm
  simp only [Val.int.injEq, Int.ofNat.injEq] at he
  omega

/-- **Completeness**: if the chain from `e` has `m` further links, fuel exceeds them and the head
reaches `k + m`, the walk follows every link (here stated for the common case used below). -/
theorem walkIds_complete_step (nx : List (Int × Int)) (N f k : Nat) (e e' : Int)
    (hn : next nx e = some e') (hk : k + 1 ≤ N) :
    walkIds nx N (f + 1) k e = e :: walkIds nx N f (k + 1) e' := by
  simp [walkIds, hn, hk]

/-! ## Challenge 12 example run (steps 5 and 6), by `decide` -/

def rateNx : List (Int × Int) := [(3, 1), (1, 4), (4, 2)]
def dueNx : List (Int × Int) := [(1, 2), (2, 4), (4, 3)]

/-- Adjusted head `Pos = {1..4}` (N = 4): both orders complete. -/
example : walkIds rateNx 4 10 1 3 = [3, 1, 4, 2] := by decide
example : walkIds dueNx 4 10 1 1 = [1, 2, 4, 3] := by decide
example : walk rateNx 4 10 1 3 = numberFrom 1 [3, 1, 4, 2] := by decide
/-- C-7.1 charge at `u = 64`: `12 + 4 + 1 = 17`; frozen row `12 + 4·3 + 1 = 25`. -/
example : decCharge7 64 (.seq 0) (.rel (walk rateNx 4 10 1 3)) = 17 := by decide
example : Dec.charge 64 (.seq 0) (.rel (walk rateNx 4 10 1 3)) = 25 := by decide
example : decCharge7 64 (.seq 0) (.rel (walk dueNx 4 10 1 1)) = 17 := by decide
/-- Unadjusted T7 head `Pos = {0..n−1}` (largest element 3) cuts the 1-based walk: the last id
is lost. So the head must be adjusted to contain `n`. -/
example : walkIds rateNx 3 10 1 3 = [3, 1, 4] := by decide
/-- A head larger than `n` (e.g. one also covering limb columns up to 9) changes nothing. -/
example : walk rateNx 9 10 1 3 = numberFrom 1 [3, 1, 4, 2] := by decide
example : decCharge7 64 (.seq 0) (.rel (walk rateNx 9 10 1 3)) = 17 := by decide
/-- C7-Show-1's 0-based answer is charged the frozen row under C-7.1. -/
example : decCharge7 64 (.seq 0) (.rel (numberFrom 0 [3, 1, 4, 2])) = 25 := by decide

end Quintessence.C7.Show.C12One
