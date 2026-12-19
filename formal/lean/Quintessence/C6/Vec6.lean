import Quintessence.C6.EvalIx6

/-!
# C-6.2 RC-28: concrete checks for `div` and `mod` on the L₆ evaluator

Status: **Machine-checked** (kernel, `decide +kernel` on the indexed evaluator, transferred to
`evalQ6`/`eval6` by `evalQIx6_eq_evalQ6`/`evalIxS6_eq_eval6`). Spec: `C-6.2.md` §3.3 RC-28
("add concrete checks: `div` by 0 = `⊥`; `div` on `Str` = `⊥`").
-/

namespace Quintessence.C6.Vec

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params)
open Quintessence.C6

def S0 : Struct := fun r => match r with
  | .post 7 => [[.int 1], [.int 2], [.int 3], [.int 4], [.int (-3)]]
  | _ => []

def P0 : Params := ⟨[], [], [], .prin 0, none⟩

/-- `{x, x div 2, x mod 2 : R(x) ∧ x mod 2 = 1}` (floor semantics on `-3`). The answer order is
`dom`'s (`dedup` keeps last occurrences), the same for `evalQ6` and `evalQIx6`. -/
def qOdd : Query6 :=
  ⟨[(1, .int)], [.var 1, .div (.var 1) (.const (.int 2)), .mod (.var 1) (.const (.int 2))],
    .conj (.rel (.post 7) [.var 1]) (.eq (.mod (.var 1) (.const (.int 2))) (.const (.int 1)))⟩

theorem qOdd_ans : evalQ6 id qOdd S0 P0 =
    [[.int 3, .int 1, .int 1], [.int (-3), .int (-2), .int 1], [.int 1, .int 0, .int 1]] := by
  rw [← Ix.evalQIx6_eq_evalQ6]; decide +kernel

/-- `∃x:Int. R(x) ∧ x div 0 = x div 0` is false: `div` by `0` is `⊥`, and `⊥ = ⊥` is false. -/
def divZero : Formula6 :=
  .ex 1 .int (.conj (.rel (.post 7) [.var 1])
    (.eq (.div (.var 1) (.const (.int 0))) (.div (.var 1) (.const (.int 0)))))

theorem divZero_false : eval6 id divZero S0 P0 = false := by
  rw [← Ix.evalIxS6_eq_eval6]; decide +kernel

/-- `div` on a `Str` is `⊥`: `∃x:Int. R(x) ∧ "a" div x = "a" div x` is false. -/
def divStr : Formula6 :=
  .ex 1 .int (.conj (.rel (.post 7) [.var 1])
    (.eq (.div (.const (.str [97])) (.var 1)) (.div (.const (.str [97])) (.var 1))))

theorem divStr_false : eval6 id divStr S0 P0 = false := by
  rw [← Ix.evalIxS6_eq_eval6]; decide +kernel

theorem value_checks : divV (.int 5) (.int 0) = .bot ∧ modV (.int 5) (.int 0) = .bot ∧
    divV (.str [97]) (.int 1) = .bot ∧ modV (.int 1) (.str [97]) = .bot ∧ divV .bot (.int 1) = .bot ∧
    divV (.id 3) (.int 1) = .bot ∧ divV (.num 4) (.int 2) = .bot := by decide

end Quintessence.C6.Vec
