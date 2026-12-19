import Quintessence.C5.Cost5
import Quintessence.C5.EvalIx
import Quintessence.C5.Safe5

/-!
# C6-A1′: the carry walk on frozen C-5.6 (no `div`/`mod`), in L₅ on the C5 model

Status. Two **machine-checked** facts (`decide`, kernel): the query body is `safe5` (C-5.6
issue 34: every TC start is quantifier-bound) and passes the 𝓛0 let test `letOK`. Everything
else is **`#eval` only, not machine-checked**: answers by `Quintessence.C5.Ix.evalQIx`
([MC-C5] `evalQIx_eq_evalQ`), E₅ costs by `Quintessence.C5.costQU5` (u = 64). Only C5 is
imported; no C-6 symbol is used.

**What is encoded** (the encode step's carry, C-6.6 Δ-A1 "weaker alternative"):

```
{ (N, Q) : [N := Σ_{c,n}[n : EOp(c,n) ∨ EPut(c,n)]]
           [Q := Σ_q[q : ∃z. CZero(z) ∧ (q = z ∨ TC_{x,y}[CSucc(x,y) ∧ y·2⁶⁴ ≤ N](z, q))
                          ∧ q·2⁶⁴ ≤ N ∧ N < (q+1)·2⁶⁴ ∧ ∃w. CSucc(q, w)]]
           (0 = 0) }
```

* `EOp`/`EPut` (heads 40/41) stand in for the operands and the base that `get`'s fold selects
  (`Run(r) ∧ probed(r) ∧ inRun(r, c)` in C6-A1's `getQ`); that selection is C6-A1's, unchanged,
  and is **not** re-encoded here. So `N = NB + SUM` in C6-A1's notation, as **one** LET-Σ.
* `CSucc(i, i+1)`, `0 ≤ i < L` (head 50), is the template-maintained count chain, `L` = the
  number of stored entries; `CZero(0)` (head 51) is a one-row constant table, so that the TC
  start is a quantifier-bound variable (issue 34's safe start; a constant is not one).
* The TC edge mentions the let variable `N` (U-30). By Δ10 ("a let variable in `B` counts as
  bound and ground") it is not enumerated by step 1 of row (TC); the start `z` is ground, the end
  `q` is free, so row (TC) case (ii) applies: `1 + Fwd_all(z)`, and `Exp(0) = {0, …, q}`.
* `∃w. CSucc(q, w)` is semantically redundant whenever an entry is in scope (`q < L`, RESULT
  §2) and costs O(1) after `q` is bound; it gives `evalQIx` a guard for `q` (speed only).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1p.Carry

open Quintessence.C43 (Val Srt Str Ref Struct Γ0)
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

/-! ## Machine-checked well-formedness facts -/

/-- Issue 34 / M10-3: every TC start is safe (here `z`, bound by `∃`). -/
theorem carryQ_safe5 : carryQ.φ.safe5 (fun _ => none) Γ0 = true := by decide

/-- 𝓛0 let test (Δ9, NO-14) with the output variables (none) as enclosing scope. -/
theorem carryQ_letOK : carryQ.φ.letOK (carryQ.xs.map Prod.fst) = true := by decide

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

/-! ## Results (`#eval`, not machine-checked) -/

-- Growing carry q = 0, 1, 3, 6 (chain length L = number of entries).
#eval (Ix.evalQIx id carryQ (inst 5 [3] 2) P0 == expect 5 [3],
       Ix.evalQIx id carryQ (inst 7 [M] 2) P0 == expect 7 [M],
       Ix.evalQIx id carryQ (inst M [M, M, M] 4) P0 == expect M [M, M, M],
       Ix.evalQIx id carryQ (inst M [M, M, M, M, M, M] 7) P0 == expect M [M, M, M, M, M, M])
#eval (Ix.evalQIx id carryQ (inst M [M, M, M] 4) P0)

#eval (costQU5 64 id carryQ (inst 5 [3] 2) P0,
       costQU5 64 id carryQ (inst 7 [M] 2) P0,
       costQU5 64 id carryQ (inst M [M, M, M] 4) P0,
       costQU5 64 id carryQ (inst M [M, M, M, M, M, M] 7) P0)

-- Fixed entries (base 0 + 7 operands, L = 8), carry q = 0, 3, 6: isolates the walk.
#eval (Ix.evalQIx id carryQ (inst 0 [1, 1, 1, 1, 1, 1, 1] 8) P0 == expect 0 [1, 1, 1, 1, 1, 1, 1],
       Ix.evalQIx id carryQ (inst 0 [M, M, M, 1, 1, 1, 1] 8) P0 == expect 0 [M, M, M, 1, 1, 1, 1],
       Ix.evalQIx id carryQ (inst 0 [M, M, M, M, M, M, 7] 8) P0 == expect 0 [M, M, M, M, M, M, 7])
#eval (costQU5 64 id carryQ (inst 0 [1, 1, 1, 1, 1, 1, 1] 8) P0,
       costQU5 64 id carryQ (inst 0 [M, M, M, 1, 1, 1, 1] 8) P0,
       costQU5 64 id carryQ (inst 0 [M, M, M, M, M, M, 7] 8) P0)

-- Fixed carry q = 1, growing chain L = 2, 6, 12 (other keys' entries): cost should not grow
-- with L beyond the domain-size effects of row (A1)'s `|M|` (none here: every probe is ground).
#eval (Ix.evalQIx id carryQ (inst 7 [M] 6) P0 == expect 7 [M],
       Ix.evalQIx id carryQ (inst 7 [M] 12) P0 == expect 7 [M])
#eval (costQU5 64 id carryQ (inst 7 [M] 2) P0,
       costQU5 64 id carryQ (inst 7 [M] 6) P0,
       costQU5 64 id carryQ (inst 7 [M] 12) P0)

#print axioms carryQ_safe5
#print axioms carryQ_letOK

end Quintessence.Experiments.C6A1p.Carry
