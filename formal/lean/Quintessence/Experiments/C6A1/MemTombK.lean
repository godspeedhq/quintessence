import Quintessence.C6.Cost6
import Quintessence.C6.EvalIx6

/-!
# C6-A1: kernel checks of the memtable tombstone walk (`MemTomb.lean`) on its smallest instances

Status. **Machine-checked by kernel reduction** (`decide +kernel`; no `native_decide`, no added
axiom) on stated tiny instances only: the answer of `mtTree` computed by the indexed evaluator
`evalQIx6` ([MC-C6] equal to `evalQ6`), and its E₆ cost `costQU6`. The definitions are copied
verbatim from `MemTomb.lean` (that file is checked standalone, not built into an `.olean`).
These are [MC-bounded] facts about four concrete instances (`Wn 0`, `Wn 1`, `Wn 2`, `Cn 2`), not
general cost theorems.
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1.MemTombK

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params AVal)
open Quintessence.C6

def v (x : Nat) : Term6 := .var x
def a (i : Nat) : Term6 := .arg i
def ci (z : Int) : Term6 := .const (.int z)
def R (h : Nat) (ts : List Term6) : Formula6 := .rel (.pre h) ts
def le (x y : Term6) : Formula6 := .disj (.lt x y) (.eq x y)
def cj : List Formula6 → Formula6
  | [] => .eq (ci 0) (ci 0)
  | [φ] => φ
  | φ :: ψs => .conj φ (cj ψs)

def INF : Int := 99

/-- Tombstones newest first: `(seq, b, e)`; the sentinel `(0, 0, INF)` is appended. -/
def mk (ts : List (Int × Int × Int)) : Struct :=
  let all := ts ++ [(0, 0, INF)]
  fun r => match r with
  | .pre 100 => match all.head? with | some t => [[.id 0, .int t.1]] | none => []
  | .pre 101 => (List.range (all.length - 1)).map (fun i =>
      [.int (all.getD i (0, 0, 0)).1, .int (all.getD (i + 1) (0, 0, 0)).1])
  | .pre 102 => all.map (fun t => [.int t.1, .int t.2.1])
  | .pre 103 => all.map (fun t => [.int t.1, .int t.2.2])
  | _ => []

/-- `$0` memtable, `$1` k, `$2` p. -/
def P (k p : Int) : Params := ⟨[.atom (.id 0), .atom (.int k), .atom (.int p)], [], [], .prin 0, none⟩

/-- Tombstone `t` covers `(k, p)`. -/
def cov (t : Nat) : Formula6 :=
  cj [le (v t) (a 2), .ex 8 .int (cj [R 102 [v t, v 8], le (v 8) (a 1)]),
    .ex 9 .int (cj [R 103 [v t, v 9], .lt (a 1) (v 9)])]

def walk : Formula6 :=
  .tc [(6, .int)] [(7, .int)] (cj [R 101 [v 6, v 7], .neg (cov 6)]) [v 5] [v 0]

def mtTree : Query6 :=
  ⟨[(0, .int)], [v 0], .ex 5 .int (cj [R 100 [a 0, v 5], .disj (.eq (v 0) (v 5)) walk, cov 0])⟩

def mtNaive : Query6 :=
  ⟨[(0, .int)], [v 0], cj [cov 0, .neg (.ex 4 .int (cj [cov 4, .lt (v 0) (v 4)]))]⟩

/-! ## Instances

* `Wn j`: `j` tombstones newer than the covering one, none of which covers `k = 5` (each
  `[10, 20)`), then the covering `[0, 9)` at seq 1: the walk's worst case (it passes them all).
* `Cn j`: `j + 1` tombstones all covering `k = 5`: the naive query's worst case (the walk stops
  at the head). -/

def Wn (j : Nat) : List (Int × Int × Int) :=
  (List.range j).reverse.map (fun i => ((2 + Int.ofNat i), 10, 20)) ++ [(1, 0, 9)]

def Cn (j : Nat) : List (Int × Int × Int) :=
  (List.range (j + 1)).reverse.map (fun i => ((1 + Int.ofNat i), 0, 9))

/-! ## Kernel checks -/

/-- `Wn 0` (only the covering tombstone and the sentinel): answer 1. -/
theorem wn0_answer : Ix.evalQIx6 id mtTree (mk (Wn 0)) (P 5 9) = [[.int 1]] := by decide +kernel

/-- `Wn 1`: the walk passes one non-covering tombstone: answer 1. -/
theorem wn1_answer : Ix.evalQIx6 id mtTree (mk (Wn 1)) (P 5 9) = [[.int 1]] := by decide +kernel

/-- The E₆ cost of `mtTree` on `Wn 0` (the `#eval` figure of `MemTomb.lean`). -/
theorem wn0_cost : costQU6 64 id mtTree (mk (Wn 0)) (P 5 9) = 54 := by decide +kernel

/-- The E₆ cost on `Wn 2` (two non-covering newer tombstones passed): `MemTomb.lean`'s 120. -/
theorem wn2_cost : costQU6 64 id mtTree (mk (Wn 2)) (P 5 9) = 120 := by decide +kernel

/-- The E₆ cost on `Cn 2` (three tombstones, all covering: stops at the head): 54. -/
theorem cn2_cost : costQU6 64 id mtTree (mk (Cn 2)) (P 5 9) = 54 := by decide +kernel

#print axioms wn0_answer
#print axioms wn1_answer
#print axioms wn0_cost
#print axioms wn2_cost
#print axioms cn2_cost

end Quintessence.Experiments.C6A1.MemTombK
