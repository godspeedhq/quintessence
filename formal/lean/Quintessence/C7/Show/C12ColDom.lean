/-!
# C7-Show, V4-C12 template T7b: the limb-column domain of `scale`'s product check

Status: **Definitions and theorems** (builder's check for
`validation/results/C7-show/V4-C12-T7b.md`). No `sorry`, no `admit`, no `native_decide`, no
added axioms. Imports nothing.

Scope. T7b's `scale` guard checks the witness-supplied product limbs column by column over the
column domain `Col_K`, which is the reach of a ground-started TC over the position head:
start `1`, edge `j′ = j + 1 ∧ Pos(j′) ∧ j′ ≤ K`, with `K = L + 2` for a rate of `L` limbs and an
amount of 2 limbs. This file checks two things.
* **Completeness:** if `Pos ⊇ {1..K}` (T7b's invariant `Pos ⊇ {1..max(n, K_max)}`), the domain is
  exactly `1..K`, so every product column is checked (`colDom_complete`).
* **Soundness:** whatever `Pos` is, the domain stays inside `1..K` (`colDom_le`, `colDom_ge`).
* The independent re-grade's counterexample (one row, amount 1.00, rate 100000000, a witness
  claiming product 0) **passes** the check when `Pos = {1, 2}` and **fails** when `Pos ⊇ {1..K}`.
  The honest witness passes in both cases. All by `decide`.

Also: T7b's witness-free carry pass over that domain (`carryPass`), on the same example.

Not modelled: E₅ costs; the table search for quotients (modelled by `/`, `%`); the rounding and
overflow tests over the pass; the extension of `Pos` at `insert`.
-/

namespace Quintessence.C7.Show.C12Col

/-- Reach of the column TC from counter `j`, with `fuel` steps: emit `j` while `j ≤ K` and
`Pos(j)`, then continue at `j + 1`. -/
def colDom (P : List Nat) (K : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, j => if j ≤ K ∧ j ∈ P then j :: colDom P K f (j + 1) else []

theorem colDom_le (P : List Nat) (K : Nat) :
    ∀ (f j x : Nat), x ∈ colDom P K f j → x ≤ K
  | 0, _, _, h => by simp [colDom] at h
  | f + 1, j, x, h => by
    unfold colDom at h
    by_cases hc : j ≤ K ∧ j ∈ P
    · rw [if_pos hc] at h
      rcases List.mem_cons.1 h with h | h
      · subst h; exact hc.1
      · exact colDom_le P K f (j + 1) x h
    · rw [if_neg hc] at h; simp at h

theorem colDom_ge (P : List Nat) (K : Nat) :
    ∀ (f j x : Nat), x ∈ colDom P K f j → j ≤ x
  | 0, _, _, h => by simp [colDom] at h
  | f + 1, j, x, h => by
    unfold colDom at h
    by_cases hc : j ≤ K ∧ j ∈ P
    · rw [if_pos hc] at h
      rcases List.mem_cons.1 h with h | h
      · subst h; exact Nat.le_refl _
      · have := colDom_ge P K f (j + 1) x h; omega
    · rw [if_neg hc] at h; simp at h

/-- **Completeness**: if the head contains every column `j..K`, and the fuel suffices, the
reach is exactly `j, j+1, …, K`. -/
theorem colDom_complete (P : List Nat) (K : Nat) :
    ∀ (f j : Nat), (∀ i, j ≤ i → i ≤ K → i ∈ P) → K + 1 - j ≤ f →
      colDom P K f j = List.range' j (K + 1 - j)
  | 0, j, hP, hf => by
    have : K + 1 - j = 0 := by omega
    rw [this]; rfl
  | f + 1, j, hP, hf => by
    unfold colDom
    by_cases hj : j ≤ K
    · have hc : j ≤ K ∧ j ∈ P := ⟨hj, hP j (Nat.le_refl _) hj⟩
      rw [if_pos hc]
      have e : K + 1 - j = (K + 1 - (j + 1)) + 1 := by omega
      rw [e, List.range'_succ]
      congr 1
      exact colDom_complete P K f (j + 1) (fun i hi hk => hP i (by omega) hk) (by omega)
    · have hc : ¬ (j ≤ K ∧ j ∈ P) := fun h => hj h.1
      rw [if_neg hc]
      have : K + 1 - j = 0 := by omega
      rw [this]; rfl

/-! ## The product check over a column domain -/

/-- Limb `i` of a little-endian base-10⁴ vector (0 outside). -/
def limb (v : List Nat) (i : Nat) : Nat := v.getD i 0

/-- Column `j` (1-based; limb index `j − 1`): `Σ_{i + i′ = j−1} a_i·r_{i′} + carry_{j−1} =
p_{j−1} + 10⁴·carry_j`, with `carry_0 = 0` (index 0 of `cr` is the carry into column 1). -/
def colSum (a r : List Nat) (k : Nat) : Nat :=
  ((List.range (k + 1)).map (fun i => limb a i * limb r (k - i))).sum

def colOK (a r p cr : List Nat) (j : Nat) : Bool :=
  colSum a r (j - 1) + limb cr (j - 1) == limb p (j - 1) + 10000 * limb cr j

/-- The guard: carry into column 1 is 0, every column of the domain holds, every product limb
is `< 10⁴`, and the carry out of the top column `K` is 0. -/
def check (a r p cr : List Nat) (K : Nat) (dom : List Nat) : Bool :=
  limb cr 0 == 0 && dom.all (colOK a r p cr) && p.all (· < 10000) && limb cr K == 0

/-! ## The independent re-grade's counterexample (§2.1 of `V4-C12-independent.md`) -/

/-- Amount 1.00 = 100 cents (2 limbs), rate 100000000 = 1·10⁸ (limbs `[0, 0, 1]`), so
`K = L + 2 = 5`. -/
def a0 : List Nat := [100, 0]
def r0 : List Nat := [0, 0, 1]
def K0 : Nat := 5
/-- Honest product 100·10⁸ = 10¹⁰: limbs `[0, 0, 100, 0, 0]`, no carries. -/
def pHon : List Nat := [0, 0, 100, 0, 0]
/-- Bogus witness: product 0. -/
def pBad : List Nat := [0, 0, 0, 0, 0]
def cr0 : List Nat := [0, 0, 0, 0, 0, 0]

/-- T7's head for one row (`Pos = {1, 2}` in 1-based form): the domain stops at column 2. -/
example : colDom [1, 2] K0 10 1 = [1, 2] := by decide
/-- …and the bogus witness passes (the defect). -/
example : check a0 r0 pBad cr0 K0 (colDom [1, 2] K0 10 1) = true := by decide
/-- T7b's head `Pos ⊇ {1..max(n, L + 2)}`: the domain is all five columns. -/
example : colDom [1, 2, 3, 4, 5] K0 10 1 = [1, 2, 3, 4, 5] := by decide
/-- The bogus witness is rejected (column 3: `100·1 ≠ 0`). -/
example : check a0 r0 pBad cr0 K0 (colDom [1, 2, 3, 4, 5] K0 10 1) = false := by decide
/-- The honest witness passes. -/
example : check a0 r0 pHon cr0 K0 (colDom [1, 2, 3, 4, 5] K0 10 1) = true := by decide
/-- A head larger than `K` (many rows) does not widen the domain past `K`. -/
example : colDom (List.range' 1 9) K0 20 1 = [1, 2, 3, 4, 5] := by decide

/-! ## T7b's witness-free column pass

T7b computes the product limbs itself, by a TC over `(column, carry)` pairs whose columns are
the domain `colDom`. The quotient by 10⁴ is found by a bounded search in a constant table
(modelled here by `/` and `%`). Nothing is taken from a witness. -/

/-- Process the columns of `dom` in order from carry `c`: each column's limb and the final
carry. -/
def carryPass (a r : List Nat) : List Nat → Nat → List (Nat × Nat) × Nat
  | [], c => ([], c)
  | j :: js, c =>
    let x := colSum a r (j - 1) + c
    let res := carryPass a r js (x / 10000)
    ((j, x % 10000) :: res.1, res.2)

/-- Full domain (`Pos ⊇ {1..K}`): the pass yields the true product 10¹⁰ = limbs
`[0, 0, 100, 0, 0]`, with carry-out 0, so the overflow test sees the nonzero limb at column 3. -/
example : carryPass a0 r0 (colDom [1, 2, 3, 4, 5] K0 10 1) 0 =
    ([(1, 0), (2, 0), (3, 100), (4, 0), (5, 0)], 0) := by decide
/-- Truncated domain (`Pos = {1, 2}`): column 3 is never computed, so an overflow test over the
domain cannot see it. This is why T7b keeps `Pos ⊇ {1..max(n, K_max)}`. -/
example : carryPass a0 r0 (colDom [1, 2] K0 10 1) 0 = ([(1, 0), (2, 0)], 0) := by decide
/-- With carries: 9999·9999 = 99980001 → limbs `[1, 9998]`. -/
example : carryPass [9999] [9999] (colDom [1, 2, 3] 3 10 1) 0 =
    ([(1, 1), (2, 9998), (3, 0)], 0) := by decide

end Quintessence.C7.Show.C12Col
