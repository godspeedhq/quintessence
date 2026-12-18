import Quintessence.C5.L5

/-!
# Regression R2-PB2-1 on C-5.6: `apply(c, u)` with `u : Seq(Str)` on B2-1's small model

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.eval` / `evalQ` (C5 model;
C-5.6 §1.0F) on a hand-written `V_K` content. Nothing is installed or invoked: this checks
the guards and the effect queries **as written in L₅**. It does not check A0–A5, and it is
not a cost result.

On C-4.12 `apply` failed on L-70 (a word of any length). On C-5.6 the word is a `Seq(Str)`
argument; M-in (Fix 48) passes it as `{(p, aₚ)}` with 1-based `Int` positions, read through
`ARG_0`. Prefix legality is checked either by the LET-Σ guard (`direct`, superlinear) or by
C-5.6 §4's three-guard witnessed template (G0, G1, G2; linear), adapted here to start from
the stored value `VX(x₀)` instead of 0.

Small model: `x+ = "p"` (weight 1), `x- = "m"` (weight −1), `y+ = "y"` (weight 0); `"z"` has
no weight. Heads: `50 = Wt(a, d)`, `51 = VX(x)`, `52 = VL(l)` (length of `π_{x±}(w)`).
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.R2.PB21

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def lp : Str := [112]
def lm : Str := [109]
def ly : Str := [121]
def lz : Str := [122]

/-- State with stored value `x₀` (and `VL = 0`). -/
def S (x0 : Int) : Struct
  | .pre 50 => [[.str lp, .int 1], [.str lm, .int (-1)], [.str ly, .int 0]]
  | .pre 51 => [[.int x0]]
  | .pre 52 => [[.int 0]]
  | _ => []

def c (z : Int) : Term := .const (.int z)
def cs (s : Str) : Term := .const (.str s)
def v (n : Nat) : Term := .var n
def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)
def tt : Formula := .eq (c 0) (c 0)

/-- `apply` arguments: `ARG_0 = u` as `{(p, aₚ)}`, witness `WIT_1 = {(p, y)}`. -/
def word (w : List Str) (wt : List (Int × Int)) : Params :=
  ⟨[.rel ((List.range w.length).zip w |>.map fun (i, a) => [.int (i + 1), .str a])],
   wt.map (fun (p, y) => (1, [.int p, .int y])), [], .prin 0, none⟩

/-- (G0) every letter has a weight. `p = 1, a = 2, d = 3`. -/
def g0 : Formula :=
  .neg (.ex 1 .int (.ex 2 .str (.conj (.argRel 0 [v 1, v 2])
    (.neg (.ex 3 .int (.rel (.pre 50) [v 2, v 3]))))))

/-- (G1) the witness is functional. `p = 1, y = 4, y′ = 5`. -/
def g1 : Formula :=
  .neg (.ex 1 .int (.ex 4 .int (.ex 5 .int
    (.conj (.wit 1 [v 1, v 4]) (.conj (.wit 1 [v 1, v 5]) (.neg (.eq (v 4) (v 5))))))))

/-- (G2) each position's witness entry is the running value, and it is `≥ 0`.
At `p = 1` the base is the stored `VX(x₀)` (`x₀ = 6`). -/
def g2ok : Formula :=
  .ex 4 .int (.conj (.wit 1 [v 1, v 4]) (.conj (le (c 0) (v 4))
    (.disj (.conj (.eq (v 1) (c 1)) (.ex 6 .int (.conj (.rel (.pre 51) [v 6]) (.eq (v 4) (.add (v 6) (v 3))))))
      (.conj (.lt (c 1) (v 1))
        (.ex 5 .int (.conj (.wit 1 [.sub (v 1) (c 1), v 5]) (.eq (v 4) (.add (v 5) (v 3)))))))))

def g2 : Formula :=
  .neg (.ex 1 .int (.ex 2 .str (.ex 3 .int
    (.conj (.argRel 0 [v 1, v 2]) (.conj (.rel (.pre 50) [v 2, v 3]) (.neg g2ok))))))

def guards : Formula := .conj g0 (.conj g1 g2)

/-- The LET-Σ guard: `∀k. [s := Σ_{p,a,d}[d : u(p,a) ∧ p ≤ k ∧ Wt(a,d)]] ∃x₀. VX(x₀) ∧ 0 ≤ x₀ + s`,
with G0 (Fix 51 counts a missing weight as 0, so G0 is still needed). -/
def direct : Formula :=
  .conj g0 (.all 7 .int
    (.letSum 20 [(1, .int), (2, .str), (3, .int)] (v 3)
      (.conj (.argRel 0 [v 1, v 2]) (.conj (le (v 1) (v 7)) (.rel (.pre 50) [v 2, v 3])))
      (.ex 6 .int (.conj (.rel (.pre 51) [v 6]) (le (c 0) (.add (v 6) (v 20)))))))

/-- New value: `{(x₀ + s) : [s := Σ_{p,a,d}[d : u(p,a) ∧ Wt(a,d)]] VX(x₀)}`. -/
def newX : Query :=
  ⟨[(6, .int)], [.add (v 6) (v 20)],
   .letSum 20 [(1, .int), (2, .str), (3, .int)] (v 3)
     (.conj (.argRel 0 [v 1, v 2]) (.rel (.pre 50) [v 2, v 3])) (.rel (.pre 51) [v 6])⟩

def isX (t : Term) : Formula := .disj (.eq t (cs lp)) (.eq t (cs lm))

/-- Inserted `XS` facts: `{(l + r, a) : [r := Σ_{q,b}[1 : u(q,b) ∧ q ≤ p ∧ b ∈ x±]] u(p,a) ∧ a ∈ x± ∧ VL(l)}`. -/
def insXS : Query :=
  ⟨[(1, .int), (2, .str), (7, .int)], [.add (v 7) (v 21), v 2],
   .letSum 21 [(8, .int), (9, .str)] (c 1)
     (.conj (.argRel 0 [v 8, v 9]) (.conj (le (v 8) (v 1)) (isX (v 9))))
     (.conj (.argRel 0 [v 1, v 2]) (.conj (isX (v 2)) (.rel (.pre 52) [v 7])))⟩

/-- `VY` increment: the number of `y+` letters. -/
def incY : Query :=
  ⟨[], [v 22], .letSum 22 [(1, .int)] (c 1) (.argRel 0 [v 1, cs ly]) tt⟩

def sameSet (A B : List (List Val)) : Bool := A.all (B.contains ·) && B.all (A.contains ·)

/-! ### Witnessed guards (G0–G2) -/

/-- `x+ x-` from 0, honest witness: accepted. -/
theorem g_pm : eval id guards (S 0) (word [lp, lm] [(1, 1), (2, 0)]) = true := by decide +kernel
/-- `x+ x- x-` from 0, honest-shaped witness: rejected (`−1 < 0`). -/
theorem g_pmm : eval id guards (S 0) (word [lp, lm, lm] [(1, 1), (2, 0), (3, -1)]) = false := by
  decide +kernel
/-- The same word with a lying last entry: rejected (`0 ≠ 0 + (−1)`). -/
theorem g_pmm_lie : eval id guards (S 0) (word [lp, lm, lm] [(1, 1), (2, 0), (3, 0)]) = false := by
  decide +kernel
/-- The same word from stored value 1: accepted (legality depends on the cell's value). -/
theorem g_pmm_from1 : eval id guards (S 1) (word [lp, lm, lm] [(1, 2), (2, 1), (3, 0)]) = true := by
  decide +kernel
/-- A non-functional witness: rejected by G1. -/
theorem g_nonfun : eval id guards (S 0) (word [lp, lm] [(1, 1), (1, 5), (2, 0)]) = false := by
  decide +kernel
/-- R14's pattern: an unweighted letter first, witness seeding a later position: rejected by G0. -/
theorem g_unknown : eval id guards (S 0) (word [lz, lm] [(1, 10), (2, 9)]) = false := by
  decide +kernel
/-- A witness entry at position 0 does not seed the recurrence. -/
theorem g_seed0 : eval id guards (S 0) (word [lm] [(0, 10), (1, 9)]) = false := by decide +kernel
/-- `y+ x+` from 0: accepted. -/
theorem g_yp : eval id guards (S 0) (word [ly, lp] [(1, 0), (2, 1)]) = true := by decide +kernel

/-! ### LET-Σ guard -/

theorem d_pm : eval id direct (S 0) (word [lp, lm] []) = true := by decide +kernel
theorem d_pmm : eval id direct (S 0) (word [lp, lm, lm] []) = false := by decide +kernel
theorem d_pmm_from1 : eval id direct (S 1) (word [lp, lm, lm] []) = true := by decide +kernel
theorem d_unknown : eval id direct (S 0) (word [lz, lp] []) = false := by decide +kernel

/-! ### Effects: equivalent words store equal facts -/

theorem newX_pyp : evalQ id newX (S 0) (word [lp, ly, lp] []) = [[.int 2]] := by decide +kernel
theorem newX_ypp : evalQ id newX (S 0) (word [ly, lp, lp] []) = [[.int 2]] := by decide +kernel
/-- `x+ y+ x-` and `y+ x+ x-` (`y+` commutes with `x±`) insert the same `XS` rows. -/
theorem ins_equiv :
    sameSet (evalQ id insXS (S 0) (word [lp, ly, lm] []))
            [[.int 1, .str lp], [.int 2, .str lm]] = true ∧
    sameSet (evalQ id insXS (S 0) (word [ly, lp, lm] []))
            [[.int 1, .str lp], [.int 2, .str lm]] = true := by decide +kernel
/-- `x+ x-` and `x- x+` (dependent) insert different `XS` rows. -/
theorem ins_dep :
    sameSet (evalQ id insXS (S 0) (word [lm, lp] []))
            [[.int 1, .str lm], [.int 2, .str lp]] = true := by decide +kernel
theorem incY_pyy : evalQ id incY (S 0) (word [lp, ly, ly] []) = [[.int 2]] := by decide +kernel

#print axioms g_pm
#print axioms g_pmm
#print axioms g_pmm_lie
#print axioms g_pmm_from1
#print axioms g_nonfun
#print axioms g_unknown
#print axioms g_seed0
#print axioms g_yp
#print axioms d_pm
#print axioms d_pmm
#print axioms d_pmm_from1
#print axioms d_unknown
#print axioms newX_pyp
#print axioms newX_ypp
#print axioms ins_equiv
#print axioms ins_dep
#print axioms incY_pyy

end Quintessence.Validation.RegC5.R2.PB21
