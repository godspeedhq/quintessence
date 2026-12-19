import Quintessence.C5.Cost5
import Quintessence.C5.EvalIx

/-!
# C6-A1′: kernel checks of the carry walk (`Carry.lean`) on its smallest instances

Status. **Machine-checked by kernel reduction** (`decide +kernel`; no `native_decide`, no added
axiom) on stated tiny instances only: the answer of `carryQ` by the indexed evaluator `evalQIx`
([MC-C5] equal to `evalQ`) and its E₅ cost `costQU5` (u = 64). Definitions copied verbatim from
`Carry.lean` (checked standalone). These are [MC-bounded] facts about concrete instances, not
general cost theorems.
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1p.CarryK

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def v (x : Nat) : Term := .var x
def ci (z : Int) : Term := .const (.int z)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def le (x y : Term) : Formula := .disj (.lt x y) (.eq x y)
def tt : Formula := .eq (ci 0) (ci 0)

def W : Int := 18446744073709551616

/-- Variables: `N` = 60, `Q` = 61; `c` = 1, `n` = 2; `q` = 3, `z` = 4, `w` = 5; TC `x` = 6,
`y` = 7. -/
def edge : Formula := .conj (R 50 [v 6, v 7]) (le (.mul (v 7) (ci W)) (v 60))

def carry : Formula :=
  .ex 4 .int (.conj (R 51 [v 4])
    (.conj (.disj (.eq (v 3) (v 4)) (.tc [(6, .int)] [(7, .int)] edge [v 4] [v 3]))
      (.conj (le (.mul (v 3) (ci W)) (v 60))
        (.conj (.lt (v 60) (.mul (.add (v 3) (ci 1)) (ci W)))
          (.ex 5 .int (R 50 [v 3, v 5]))))))

def nLet (ψ : Formula) : Formula :=
  .letSum 60 [(1, .int), (2, .int)] (v 2) (.disj (R 40 [v 1, v 2]) (R 41 [v 1, v 2])) ψ

def qLet (ψ : Formula) : Formula := .letSum 61 [(3, .int)] (v 3) carry ψ

def carryQ : Query := ⟨[], [v 60, v 61], nLet (qLet tt)⟩

/-! ## Instances

`inst base ops L`: one base `Put` (code 100) with decoded integer `base`, operands with codes
`1, 2, …` and decoded integers `ops`, and the count chain `0 → 1 → … → L`. -/

def inst (base : Int) (ops : List Int) (L : Nat) : Struct
  | .pre 40 => (ops.zipIdx.map (fun p => [.int (Int.ofNat (p.2 + 1)), .int p.1]))
  | .pre 41 => [[.int 100, .int base]]
  | .pre 50 => (List.range L).map (fun i => [.int (Int.ofNat i), .int (Int.ofNat (i + 1))])
  | .pre 51 => [[.int 0]]
  | _ => []

def P0 : Params := ⟨[], [], [], .prin 0, none⟩

def expect (base : Int) (ops : List Int) : List (List Val) :=
  let n := base + ops.foldl (· + ·) 0
  [[.int n, .int (n / W)]]

def M : Int := W - 1

/-! ## Kernel checks -/

/-- q = 1 (N = 2⁶⁴ + 6), L = 2: answer `(N, 1)`. -/
theorem ans_q1 : Ix.evalQIx id carryQ (inst 7 [M] 2) P0 = expect 7 [M] := by decide +kernel

/-- q = 1, L = 2 and L = 6: the same E₅ cost, 106. -/
theorem cost_q1_L2 : costQU5 64 id carryQ (inst 7 [M] 2) P0 = 106 := by decide +kernel
theorem cost_q1_L6 : costQU5 64 id carryQ (inst 7 [M] 6) P0 = 106 := by decide +kernel

/-- q = 0 (N = 8), L = 2: E₅ cost 63. -/
theorem cost_q0 : costQU5 64 id carryQ (inst 5 [3] 2) P0 = 63 := by decide +kernel

#print axioms ans_q1
#print axioms cost_q1_L2
#print axioms cost_q1_L6
#print axioms cost_q0

end Quintessence.Experiments.C6A1p.CarryK
