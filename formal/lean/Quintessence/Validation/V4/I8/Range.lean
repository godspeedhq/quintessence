/-!
# V4-I8: Budget-Certified Range Counter, algorithm model

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

State: height `h` and the leaf multiplicities `lv` (a list of length `2^h`). The node counts
are *defined* from the leaves (`cnt`), so B1 holds by construction. A node is `(d, i)`, covering
`[i·2^(h−d), (i+1)·2^(h−d))`. The loop is the challenge's procedure, step for step: classify
(inside, then disjoint including `cnt = 0`, else partial), initialise from the root, expand the
frontier node with the smallest interval start, `b := b − 1`.

Machine-checked (kernel `decide`):
* `exhaustive_h2`: every leaf vector with `h = 2` and multiplicities `0..2` (81 states), every
  range `0 ≤ l ≤ r ≤ 4`, every budget `b ≤ 5`: B2 (`lo ≤ true ≤ hi`), B3 (`b` and `b+1` nested),
  B4 (at most `2h−1` expansions; `b ≥ 2h−1` gives `lo = hi = true`), `|F| ≤ 2` at every step,
  and B5 under the **repaired** token that also carries `(l, r)`:
  `resume((l,r,F,lo), b₂) = count(l, r, b₁ + b₂)` for `b₁, b₂ ≤ 3`.
* `exhaustive_h3_0` … `exhaustive_h3_7` (with `vecs_h3_length`): the same for `h = 3`, multiplicities `0..1` (256 states), budgets `≤ 5`
  (B5 for `b₁, b₂ ≤ 3`).
* `token_ambiguous`: on the example's state, `count(1,6,2)` and `count(1,7,2)` return the **same**
  token `(version, F, lo)`, but `count(1,6,4) = (4,4)` and `count(1,7,4) = (4,6,·)`.
  Hence `no_resume_function`: **no** function of `(token, b)` satisfies B5 for both ranges.
  The challenge's `resume(token, b)` with `token = (version, F, lo)` is not well defined.
* `determinism_literal_false`: obligation 2 read literally ("`count` is a function of
  `(trie counts, l, r, b)`") fails: two states with equal counts and versions 1 and 3
  (`insert 1` vs `insert 1; insert 2; delete 2`) give different tokens for the same query.
* `example_rows_1_3`, `example_rows_4_6`, `example_rows_8_9`, `example_steps`: rows 1–9 (row 7 is `StaleToken` by the version test, row 10 `BadRange` by `l > r`, both by definition) of the challenge's example run.
-/

namespace Quintessence.Validation.V4.I8

/-- Sum of `lv[a..b)`. -/
def sumR (lv : List Nat) (a b : Nat) : Nat := ((lv.drop a).take (b - a)).sum

def width (h d : Nat) : Nat := 2 ^ (h - d)
def st (h d i : Nat) : Nat := i * width h d
def en (h d i : Nat) : Nat := (i + 1) * width h d
def cnt (h : Nat) (lv : List Nat) (x : Nat × Nat) : Nat := sumR lv (st h x.1 x.2) (en h x.1 x.2)

/-- 0 = inside, 1 = disjoint, 2 = partial (in the challenge's order). -/
def cls (h : Nat) (lv : List Nat) (l r : Nat) (x : Nat × Nat) : Nat :=
  if l ≤ st h x.1 x.2 ∧ en h x.1 x.2 ≤ r then 0
  else if max (st h x.1 x.2) l ≥ min (en h x.1 x.2) r ∨ cnt h lv x = 0 then 1   -- empty intersection, or cnt = 0
  else 2

structure Loop where
  F : List (Nat × Nat)
  lo : Nat
  steps : Nat
  maxF : Nat
  deriving DecidableEq, Repr

/-- Insert keeping `F` ordered by interval start (the token lists `F` in that order). -/
def insSt (h : Nat) (y : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [y]
  | x :: xs => if st h y.1 y.2 ≤ st h x.1 x.2 then y :: x :: xs else x :: insSt h y xs

def addChild (h : Nat) (lv : List Nat) (l r : Nat) (s : Loop) (y : Nat × Nat) : Loop :=
  match cls h lv l r y with
  | 0 => { s with lo := s.lo + cnt h lv y }
  | 1 => s
  | _ => { s with F := insSt h y s.F }

/-- The frontier node with the smallest start, and the rest. -/
def pickMin (h : Nat) : List (Nat × Nat) → Option ((Nat × Nat) × List (Nat × Nat))
  | [] => none
  | x :: xs =>
    match pickMin h xs with
    | none => some (x, [])
    | some (y, ys) => if st h x.1 x.2 ≤ st h y.1 y.2 then some (x, xs) else some (y, x :: ys)

def expand (h : Nat) (lv : List Nat) (l r : Nat) (s : Loop) : Loop :=
  match pickMin h s.F with
  | none => s
  | some (x, rest) =>
    let s1 : Loop := { s with F := rest, steps := s.steps + 1 }
    let s2 := addChild h lv l r (addChild h lv l r s1 (x.1 + 1, 2 * x.2)) (x.1 + 1, 2 * x.2 + 1)
    { s2 with maxF := max s2.maxF s2.F.length }

/-- Continue the loop with budget `b` (the challenge's step 3). -/
def loop (h : Nat) (lv : List Nat) (l r : Nat) : Nat → Loop → Loop
  | 0, s => s
  | b + 1, s => if s.F = [] then s else loop h lv l r b (expand h lv l r s)

def init (h : Nat) (lv : List Nat) (l r : Nat) : Loop :=
  match cls h lv l r (0, 0) with
  | 0 => ⟨[], cnt h lv (0, 0), 0, 0⟩
  | 1 => ⟨[], 0, 0, 0⟩
  | _ => ⟨[(0, 0)], 0, 0, 1⟩

def run (h : Nat) (lv : List Nat) (l r b : Nat) : Loop := loop h lv l r b (init h lv l r)

def hiOf (h : Nat) (lv : List Nat) (s : Loop) : Nat := s.lo + (s.F.map (cnt h lv)).sum

/-- The observable answer `(lo, hi, F)`; the token is `(version, F, lo)` when `F ≠ []`. -/
def answer (h : Nat) (lv : List Nat) (l r b : Nat) : Nat × Nat × List (Nat × Nat) :=
  let s := run h lv l r b
  (s.lo, hiOf h lv s, s.F)

def trueCount (lv : List Nat) (l r : Nat) : Nat := sumR lv l r

/-- All properties for one state, one range, budgets `≤ bmax`, B5 for `b₁, b₂ ≤ 3`. -/
def okOne (h : Nat) (lv : List Nat) (l r bmax : Nat) : Bool :=
  let t := trueCount lv l r
  (List.range (bmax + 1)).all (fun b =>
    let s := run h lv l r b
    let s' := run h lv l r (b + 1)
    decide (s.lo ≤ t) && decide (t ≤ hiOf h lv s) &&                    -- B2
    decide (s.lo ≤ s'.lo) && decide (hiOf h lv s' ≤ hiOf h lv s) &&     -- B3
    decide (s.steps ≤ 2 * h - 1) &&                                     -- B4 (count)
    (decide (b < 2 * h - 1) || (decide (s.lo = t) && decide (hiOf h lv s = t))) &&  -- B4 (exact)
    decide (s.maxF ≤ 2)) &&                                             -- |F| ≤ 2
  (List.range 4).all (fun b1 => (List.range 4).all (fun b2 =>
    -- B5 with the repaired token (l, r, F, lo): resume continues the same loop
    let s1 := run h lv l r b1
    let res := loop h lv l r b2 ⟨s1.F, s1.lo, 0, 0⟩
    let direct := run h lv l r (b1 + b2)
    decide (res.F = direct.F) && decide (res.lo = direct.lo)))

/-- Every vector of length `n` over `0..m`. -/
def vecs : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, m => (vecs n m).flatMap fun v => (List.range (m + 1)).map fun a => a :: v

def ranges (U : Nat) : List (Nat × Nat) :=
  (List.range (U + 1)).flatMap fun l => ((List.range (U + 1)).filter (fun r => l ≤ r)).map fun r => (l, r)

def okAll (h m bmax : Nat) : Bool :=
  (vecs (2 ^ h) m).all fun lv => (ranges (2 ^ h)).all fun lr => okOne h lv lr.1 lr.2 bmax

theorem exhaustive_h2 : okAll 2 2 5 = true := by decide +kernel

/-- `okAll` on the slice `[k, k+n)` of the leaf vectors (to keep each kernel check small). -/
def okSlice (h m bmax k n : Nat) : Bool :=
  (((vecs (2 ^ h) m).drop k).take n).all fun lv => (ranges (2 ^ h)).all fun lr => okOne h lv lr.1 lr.2 bmax

theorem vecs_h3_length : (vecs 8 1).length = 256 := by decide +kernel
theorem exhaustive_h3_0 : okSlice 3 1 5 0 32 = true := by decide +kernel
theorem exhaustive_h3_1 : okSlice 3 1 5 32 32 = true := by decide +kernel
theorem exhaustive_h3_2 : okSlice 3 1 5 64 32 = true := by decide +kernel
theorem exhaustive_h3_3 : okSlice 3 1 5 96 32 = true := by decide +kernel
theorem exhaustive_h3_4 : okSlice 3 1 5 128 32 = true := by decide +kernel
theorem exhaustive_h3_5 : okSlice 3 1 5 160 32 = true := by decide +kernel
theorem exhaustive_h3_6 : okSlice 3 1 5 192 32 = true := by decide +kernel
theorem exhaustive_h3_7 : okSlice 3 1 5 224 32 = true := by decide +kernel

/-! ## The example run (h = 3; insert 1, 2, 2, 5, 6, 7) -/

/-- `resume` under the repaired token `(l, r, F, lo)` taken from `count(l, r, b₁)`. -/
def resumeR (h : Nat) (lv : List Nat) (l r b1 b2 : Nat) : Nat × Nat × List (Nat × Nat) :=
  let s := run h lv l r b1
  let res := loop h lv l r b2 ⟨s.F, s.lo, 0, 0⟩
  (res.lo, hiOf h lv res, res.F)

def ex : List Nat := [0, 1, 2, 0, 0, 1, 1, 1]
def ex3 : List Nat := [0, 1, 2, 1, 0, 1, 1, 1]   -- after insert(3)

theorem example_rows_1_3 :
    answer 3 ex 1 6 0 = (0, 6, [(0, 0)]) ∧                 -- row 1
    answer 3 ex 1 6 1 = (0, 6, [(1, 0), (1, 1)]) ∧         -- row 2
    answer 3 ex 1 6 2 = (2, 6, [(2, 0), (1, 1)]) := by     -- row 3: F = [[0,2), [4,8)]
  decide +kernel

theorem example_rows_4_6 :
    answer 3 ex 1 6 3 = (3, 6, [(1, 1)]) ∧                 -- row 4
    answer 3 ex 1 6 4 = (4, 4, []) ∧                       -- row 5
    resumeR 3 ex 1 6 2 2 = (4, 4, []) := by                -- row 6: resume(tok₂, 2)
  decide +kernel

theorem example_rows_8_9 :
    answer 3 ex3 1 6 4 = (5, 5, []) ∧                      -- row 8
    answer 3 ex 3 3 0 = (0, 0, []) := by                   -- row 9: empty range
  decide +kernel

theorem example_steps : (run 3 ex 1 6 4).steps = 4 := by   -- 4 expansions ≤ 2h−1 = 5
  decide +kernel

/-! ## Ill-posedness: the token does not determine the continuation -/

/-- The literal token `(version, F, lo)`; `version` is the same for both queries. -/
def tok (h : Nat) (lv : List Nat) (ver l r b : Nat) : Nat × List (Nat × Nat) × Nat :=
  let s := run h lv l r b
  (ver, s.F, s.lo)

theorem token_ambiguous :
    tok 3 ex 6 1 6 2 = tok 3 ex 6 1 7 2 ∧
    (run 3 ex 1 6 2).F ≠ [] ∧
    answer 3 ex 1 6 4 = (4, 4, []) ∧
    answer 3 ex 1 7 4 = (4, 6, [(2, 3)]) ∧
    answer 3 ex 1 7 5 = (5, 5, []) ∧
    trueCount ex 1 7 = 5 := by
  decide +kernel

/-- B5 cannot hold: whatever `resume` returns on the common token with budget 2, it differs
from `count(1,6,4)` or from `count(1,7,4)`. -/
theorem no_resume_function
    (resume : Nat × List (Nat × Nat) × Nat → Nat → Nat × Nat × List (Nat × Nat)) :
    ¬ (resume (tok 3 ex 6 1 6 2) 2 = answer 3 ex 1 6 4 ∧
       resume (tok 3 ex 6 1 7 2) 2 = answer 3 ex 1 7 4) := by
  intro ⟨h1, h2⟩
  have ht := token_ambiguous.1
  rw [ht] at h1
  rw [h1] at h2
  exact absurd h2 (by decide +kernel)

/-! ## Obligation 2, literal reading -/

/-- State after `insert 1` (version 1) and after `insert 1; insert 2; delete 2` (version 3):
equal leaf counts, different versions, so different tokens for the same `(l, r, b)`. -/
def lvA : List Nat := [0, 1, 0, 0]   -- after insert 1 (version 1)
def lvB : List Nat := [0, 1, 0, 0]   -- after insert 1; insert 2; delete 2 (version 3)

theorem determinism_literal_false :
    lvA = lvB ∧ tok 2 lvA 1 1 3 0 ≠ tok 2 lvB 3 1 3 0 ∧ (run 2 lvA 1 3 0).F ≠ [] := by
  decide +kernel

end Quintessence.Validation.V4.I8
