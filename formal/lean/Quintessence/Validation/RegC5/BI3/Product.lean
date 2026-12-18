import Quintessence.C5.L5

/-!
# Regression R1-BI3 on C-5.6: the round-1 obstruction instance, re-run

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written state of round 1's presentation (`validation/results/round1/BI-3.md` §1:
`Coef(k, x, c)`, `Bnd(k, b)`; here constraint keys are `Int` and coefficients integral).
Nothing is installed or invoked.

Round 1's decisive step (§3) was the machine-checked lemma `no_product_output` (C-4.12's L0E):
no L₀ query outputs `M·N` when `M > tszL(ū)` and every magnitude is ≤ `N`. Its instance:
`P = {x = M}` (constraints `x ≤ M`, `−x ≤ −M`) and `envOf(N·x)`, whose upper endpoint is `M·N`.

Here `M = 3`, `N = 5`; every magnitude in the state, the constants and the argument is ≤ 5, and
the output `15` exceeds `tszL(ū)·5 = 5`. The form is passed as `a : Map(Str; Int)` (Δ1–Δ6).

The query is the **box-polyhedron** case of `sup_P a·x` only: for every variable, the tightest
upper bound (for `a_x > 0`) or the tightest lower bound (for `a_x < 0`), times `a_x`, summed
(LET-Σ with `·`). It is **not** a general `envOf` (it ignores multi-variable constraints and
unboundedness). It shows only that round 1's obstruction no longer holds on C-5.6.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.BI3

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def vx : Str := [120]

def S : Struct
  | .pre 80 => [[.int 1, .str vx, .int 1], [.int 2, .str vx, .int (-1)]]
  | .pre 81 => [[.int 1, .int 3], [.int 2, .int (-3)]]
  | _ => []

/-- `Coef(k, x, c) ∧ Bnd(k, b)` with `b` least among the constraints `Coef(·, x, c)`.
Variables: `k = 1`, `n = 2`, `b = 3`, `x = 4`, `k′ = 5`, `b′ = 6`. -/
def tight (c : Int) : Formula :=
  .conj (.rel (.pre 80) [.var 1, .var 4, .const (.int c)])
    (.conj (.rel (.pre 81) [.var 1, .var 3])
      (.neg (.ex 5 .int (.ex 6 .int (.conj (.rel (.pre 80) [.var 5, .var 4, .const (.int c)])
        (.conj (.rel (.pre 81) [.var 5, .var 6]) (.lt (.var 6) (.var 3))))))))

/-- `sup(a) := {(y₁ + y₂) : [y₁ := Σ_{k,n,b}[n·b : ∃x. a(x,n) ∧ 0 < n ∧ tight₊]]
                           [y₂ := Σ_{k,n,b}[n·(0−b) : ∃x. a(x,n) ∧ n < 0 ∧ tight₋]] ⊤}`. -/
def supQ : Query :=
  ⟨[], [.add (.var 20) (.var 21)],
    .letSum 20 [(1, .int), (2, .int), (3, .int)] (.mul (.var 2) (.var 3))
      (.ex 4 .str (.conj (.argRel 0 [.var 4, .var 2])
        (.conj (.lt (.const (.int 0)) (.var 2)) (tight 1))))
    (.letSum 21 [(1, .int), (2, .int), (3, .int)] (.mul (.var 2) (.sub (.const (.int 0)) (.var 3)))
      (.ex 4 .str (.conj (.argRel 0 [.var 4, .var 2])
        (.conj (.lt (.var 2) (.const (.int 0))) (tight (-1)))))
      (.eq (.const (.int 0)) (.const (.int 0))))⟩

def P (n : Int) : Params := ⟨[.rel [[.str vx, .int n]]], [], [], .prin 0, none⟩

/-- `sup_{x = 3} 5·x = 15 = M·N`: the product of a query argument with stored data is output. -/
theorem sup_pos : evalQ id supQ S (P 5) = [[.int 15]] := by decide +kernel
/-- `sup_{x = 3} (−5)·x = −15`, via the lower bound `−x ≤ −3`. -/
theorem sup_neg : evalQ id supQ S (P (-5)) = [[.int (-15)]] := by decide +kernel

#print axioms sup_pos
#print axioms sup_neg

end Quintessence.Validation.RegC5.BI3
