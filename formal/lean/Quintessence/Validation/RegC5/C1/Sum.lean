import Quintessence.C5.L5

/-!
# Regression R1-C1 on C-5.6: pointwise SUM/COUNT as observers (LET-Σ)

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written `V_K` content of round 1's template `K_BT` (heads `CUR`, `HIST`, as in
`validation/results/round1/C1.md` §2). Nothing is installed or invoked: this checks the two
observer queries **as written in L₅**. It does not check A0–A5.

On C-4.12, `aggSum`/`aggCount` could not be observers (R-DOM: the sum is not in the local
domain). On C-5.6 the aggregate let (Δ9) binds the sum and the query outputs it.

Heads (numbers arbitrary): `40 = CUR(k:Str, a:Int, lo, hi, inf:Bool, s)` (open belief from
transaction time `s`), `41 = HIST(k, a, lo, hi, inf, s, e)` (closed belief on `[s, e)`).

Run (round 1's operations), with values chosen so that the local domain's `Int` part is
`{0, 1, 3}` (a first version with seven `Int` values was killed by the watchdog at 12.6 GB):
at tt 0 `assert(k1, 1, [0,3))` and `assert(k2, 3, [0,3))`; at tt 1 `retract(k2, 3, [0,3))`,
which closes k2's belief into `HIST(…, 0, 1)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.C1

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def k1 : Str := [49]
def k2 : Str := [50]

def S : Struct
  | .pre 40 => [[.str k1, .int 1, .int 0, .int 3, .bool false, .int 0]]
  | .pre 41 => [[.str k2, .int 3, .int 0, .int 3, .bool false, .int 0, .int 1]]
  | _ => []

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

/-- `y ∈ [lo, hi)` or `[lo, ∞)` (the `inf` flag). -/
def inV (y : Term) : Formula :=
  .conj (le (.var 3) y) (.disj (.eq (.var 5) (.const (.bool true))) (.lt y (.var 4)))

/-- `bel(k, a, x, y)` with `k = var 1`, `a = var 2`, `x = $0`, `y = $1` (round 1 §2). -/
def bel : Formula :=
  .disj
    (.ex 3 .int (.ex 4 .int (.ex 5 .bool (.ex 6 .int
      (.conj (.rel (.pre 40) [.var 1, .var 2, .var 3, .var 4, .var 5, .var 6])
        (.conj (le (.var 6) (.arg 0)) (inV (.arg 1))))))))
    (.ex 3 .int (.ex 4 .int (.ex 5 .bool (.ex 6 .int (.ex 7 .int
      (.conj (.rel (.pre 41) [.var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7])
        (.conj (le (.var 6) (.arg 0)) (.conj (.lt (.arg 0) (.var 7)) (inV (.arg 1))))))))))

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))

/-- `aggSum(x, y) := {(z) : [z := Σ_{k,a}[a : bel(k, a, x, y)]] ⊤}`. -/
def sumQ : Query := ⟨[], [.var 20], .letSum 20 [(1, .str), (2, .int)] (.var 2) bel tt⟩
/-- `aggCount(x, y) := {(z) : [z := Σ_{k,a}[1 : bel(k, a, x, y)]] ⊤}`. -/
def cntQ : Query := ⟨[], [.var 20], .letSum 20 [(1, .str), (2, .int)] (.const (.int 1)) bel tt⟩

def P (x y : Int) : Params := ⟨[.atom (.int x), .atom (.int y)], [], [], .prin 0, none⟩

/-- At tt 0, valid time 0: both beliefs hold, SUM = 4. -/
theorem sum_t0 : evalQ id sumQ S (P 0 0) = [[.int 4]] := by decide +kernel
/-- At tt 1, valid time 0: k2 was retracted at 1, SUM = 1 (transaction-time history kept). -/
theorem sum_t1 : evalQ id sumQ S (P 1 0) = [[.int 1]] := by decide +kernel
/-- Valid time 3 is outside `[0, 3)`: the empty snapshot sums to 0 (an output, not `∅`). -/
theorem sum_out : evalQ id sumQ S (P 0 3) = [[.int 0]] := by decide +kernel
/-- COUNT at tt 0 and tt 1. -/
theorem cnt_t0 : evalQ id cntQ S (P 0 0) = [[.int 2]] := by decide +kernel
theorem cnt_t1 : evalQ id cntQ S (P 1 0) = [[.int 1]] := by decide +kernel

#print axioms sum_t0
#print axioms sum_t1
#print axioms sum_out
#print axioms cnt_t0
#print axioms cnt_t1

end Quintessence.Validation.RegC5.C1
