import Quintessence.C5.L5

/-!
# V3-C9: `get`, `sync` and `put` (with the context as a `Rel` argument) in L₅, evaluated by the C-5 machine

Status: **Machine-checked** by kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ`,
the C5 model's L₅ query evaluator (C-5.6 §1.0F: `evalQ` EXACT up to the stand-in `H`). The
evaluation runs on hand-written structures that are the template's `V_K` content at steps of the
example run (`validation/results/round3/V3-C9.md` §2). Nothing is installed or invoked. This checks
that the template's queries, **as written in L₅**, compute the challenge's results. In particular
`put` reads the client's context as a flat `Rel(Int, Int)` argument `ARG_1` (R-ARG, Δ2), the
structured argument that C-4.12 could not take (L-70). It does not check A0–A5.

Heads (numbers arbitrary): `40 = Sib(rep, dr, dn, v)` (`v = 0` is the tombstone), and
`41 = CC(rep, r, n)` (absent entries are 0). Replicas: A = 1, B = 2. Values: v1 = 11, v2 = 12,
v3 = 13, w = 14.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.C9.Run

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

def i (z : Int) : Val := .int z

/-- `Cov(x; dr, dn) := ∃n. CC(x, dr, n) ∧ dn ≤ n` (uses variable 9). -/
def covF (x dr dn : Term) : Formula :=
  .ex 9 .int (.conj (.rel (.pre 41) [x, dr, .var 9]) (le dn (.var 9)))

/-- `get`'s value set at replica `$0` (tombstones hidden). -/
def valuesQ : Query :=
  ⟨[(0, .int)], [.var 0],
    .ex 1 .int (.ex 2 .int (.conj (.rel (.pre 40) [.arg 0, .var 1, .var 2, .var 0])
      (.neg (.eq (.var 0) (.const (i 0))))))⟩

/-- `sync($0 → $1)`: the dots of the new `Sib_$1`:
`{d ∈ Sib_$1 | d ∈ dots(Sib_$0) ∨ ¬Cov($0; d)} ∪ {d ∈ Sib_$0 | ¬Cov($1; d)}`. -/
def syncQ : Query :=
  ⟨[(1, .int), (2, .int)], [.var 1, .var 2],
    .disj
      (.ex 3 .int (.conj (.rel (.pre 40) [.arg 1, .var 1, .var 2, .var 3])
        (.disj (.ex 4 .int (.rel (.pre 40) [.arg 0, .var 1, .var 2, .var 4]))
               (.neg (covF (.arg 0) (.var 1) (.var 2))))))
      (.ex 3 .int (.conj (.rel (.pre 40) [.arg 0, .var 1, .var 2, .var 3])
        (.neg (covF (.arg 1) (.var 1) (.var 2)))))⟩

/-- `put` at replica `$0` with context `ARG_1`: the siblings kept (`d ∉ ctx`). -/
def keepQ : Query :=
  ⟨[(1, .int), (2, .int)], [.var 1, .var 2],
    .ex 3 .int (.conj (.rel (.pre 40) [.arg 0, .var 1, .var 2, .var 3])
      (.neg (.ex 9 .int (.conj (.argRel 1 [.var 1, .var 9]) (le (.var 2) (.var 9))))))⟩

/-- `put`'s new dot counter `max(CC_$0[$0], ctx[$0]) + 1`. -/
def dotQ : Query :=
  let mem (t : Term) : Formula := .disj (.rel (.pre 41) [.arg 0, .arg 0, t]) (.argRel 1 [.arg 0, t])
  ⟨[(5, .int)], [.add (.var 5) (.const (i 1))],
    .conj (.disj (.eq (.var 5) (.const (i 0))) (mem (.var 5)))
      (.neg (.ex 6 .int (.conj (mem (.var 6)) (.lt (.var 5) (.var 6)))))⟩

def sib (r dr dn v : Int) : List Val := [i r, i dr, i dn, i v]
def cc (r s n : Int) : List Val := [i r, i s, i n]

/-- After step 1 at A: Sib_A = {(A,1):v1, (A,2):v2}, CC_A = {A:2}. -/
def S1 : Struct
  | .pre 40 => [sib 1 1 1 11, sib 1 1 2 12]
  | .pre 41 => [cc 1 1 2]
  | _ => []

/-- After step 5: A = {(A,3):v3, (B,1):w}, CC_A = {A:3, B:1}; B = {(B,1):w}, CC_B = {B:1}. -/
def S5 : Struct
  | .pre 40 => [sib 1 1 3 13, sib 1 2 1 14, sib 2 2 1 14]
  | .pre 41 => [cc 1 1 3, cc 1 2 1, cc 2 2 1]
  | _ => []

/-- After step 6: B's state equals A's. -/
def S6 : Struct
  | .pre 40 => [sib 1 1 3 13, sib 1 2 1 14, sib 2 1 3 13, sib 2 2 1 14]
  | .pre 41 => [cc 1 1 3, cc 1 2 1, cc 2 1 3, cc 2 2 1]
  | _ => []

def P (a b : Int) : Params := ⟨[.atom (i a), .atom (i b)], [], [], .prin 0, none⟩
def PR (r : Int) (ctx : List (List Val)) : Params := ⟨[.atom (i r), .rel ctx], [], [], .prin 0, none⟩

/-- Step 2: `get(A)` → {v1, v2}. -/
theorem ex_get2 : (evalQ id valuesQ S1 (P 1 0)).length = 2 ∧
    [i 11] ∈ evalQ id valuesQ S1 (P 1 0) ∧ [i 12] ∈ evalQ id valuesQ S1 (P 1 0) := by
  decide +kernel

/-- Step 3: `put(v3, {A:2})` at A: no sibling is kept, and the new dot is (A, 3). -/
theorem ex_put3 : evalQ id keepQ S1 (PR 1 [[i 1, i 2]]) = [] ∧
    evalQ id dotQ S1 (PR 1 [[i 1, i 2]]) = [[i 3]] := by
  decide +kernel

/-- A blind put at A (empty context) keeps both siblings and gets dot (A, 3). -/
theorem ex_blind : (evalQ id keepQ S1 (PR 1 [])).length = 2 ∧
    evalQ id dotQ S1 (PR 1 []) = [[i 3]] := by
  decide +kernel

/-- Step 6: `sync(A, B)` gives B the dots {(A,3), (B,1)}. -/
theorem ex_sync6 : (evalQ id syncQ S5 (P 1 2)).length = 2 ∧
    [i 1, i 3] ∈ evalQ id syncQ S5 (P 1 2) ∧ [i 2, i 1] ∈ evalQ id syncQ S5 (P 1 2) := by
  decide +kernel

/-- Step 7: `get(B)` → {v3, w}; `put(z, {A:3, B:1})` at B keeps nothing and gets dot (B, 2). -/
theorem ex_put7 : (evalQ id valuesQ S6 (P 2 0)).length = 2 ∧
    evalQ id keepQ S6 (PR 2 [[i 1, i 3], [i 2, i 1]]) = [] ∧
    evalQ id dotQ S6 (PR 2 [[i 1, i 3], [i 2, i 1]]) = [[i 2]] := by
  decide +kernel

#print axioms ex_put3
#print axioms ex_sync6

end Quintessence.Validation.V3.C9.Run
