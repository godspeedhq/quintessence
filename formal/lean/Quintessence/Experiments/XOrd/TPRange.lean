import Quintessence.C5.Cost5
import Quintessence.C5.Core

/-!
# Experiment X-ORD (F-029 §3.2), target TP B9 `range(T, prefix, lo, hi, "asc", limit)` and
# TP B10 path (a) (new maximum after deleting maximal orders): L₅ on the C-5 machine, frozen C-5.6

Status. **`#eval` only, not machine-checked.** `Quintessence.C5.evalQ` and the E₅ cost
(`costQU5`, or `bodyCost` below) are run by Lean's evaluator; nothing is a kernel proof. Nothing
is installed or invoked: the observer and one delta query are checked **as written in L₅**, not
A0–A6, and not the other write programs (RESULT.md §2.4 gives them at program level).

Regression-like re-construction; not a regrade of
`validation/real-structures/relational-tpcc/RESULT.md`.

Template heads for one prefix group (`$0` = the group; numbers arbitrary; node ids `Str`):
* `60 Row(g, x)`: the rows of the group, by last key column `x`;
* `62 LeafOf(g, pg, x)`, `63 Child(g, par, ch)`, `67 NLo(g, y, a)`, `68 NHi(g, y, b)` (node `y`
  owns `[a, b)`), `61 NLeaf(g, pg, pg′)` (leaf adjacency): a B+-tree over `x` per group (as
  `I1Sum.lean`; narrow heads), descended from the root `"r"`;
* `64 Succ(g, x, x′)`: the row-level successor link (the doubly linked chain of TP §4; the
  predecessor direction is the hash index on its third column);
* `65 Pos(i)` for `0 ≤ i < N`: puts every walk counter into `D` (C-5.6 Δ9; RZ N-R3-1; F-029 K6).
* `66 MaxO(g, x)`: the group's largest key (TP's `MaxO`), used by the B10 (a) delta query.

Queries:
* `rangeTree`: `range(g, lo, hi, asc, limit)` as an **observer, no witness**: descent to the leaf
  holding `lo` (row (TC)(ii)); the first row `x₀ ≥ lo` is in that leaf or is the first row of the
  next leaf (its predecessor is `< lo` or absent); then a TC along `Succ` over pairs
  `(row, count)` whose edge stops at `hi` **and** at `limit` (row (ii): the reach is the output).
* `rangeNaive`: TP §3.5's encoding: the rows in `[lo, hi)` whose rank among them is `< limit`,
  the rank by a LET-Σ count per candidate (Θ(group), and Θ(r²) for the rank).
* `newMax`: B10 (a) delta query. Given the deleted keys as an argument relation `ARG_1` (dml's
  `del_ORDER` restricted to the group), the new maximum is reached from the old one by a TC along
  the predecessor link whose edge only leaves **deleted** rows (row (TC)(ii)): its cost is the
  number of deleted rows at the top of the chain, not the group size.
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.XOrd.TPRange

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5
open Quintessence.C43 (setGL Γ0 env0 ρ0)

def v (x : Nat) : Term := .var x
def a (i : Nat) : Term := .arg i
def ci (z : Int) : Term := .const (.int z)
def cs (s : Str) : Term := .const (.str s)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def le (x y : Term) : Formula := .disj (.lt x y) (.eq x y)
def tt : Formula := .eq (ci 0) (ci 0)
def cj : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (cj ψs)

def nm (c : Nat) : Str := [(65 + c).toUInt8]
def rootS : Str := [114]
def G : Str := [103]

/-- Leaves `(name, parent, keys)`, mids, the "+∞" sentinel; keys `1..N`. -/
structure Shape where
  leaves : List (Str × Str × List Int)
  mids : List Str
  top : Int

def keys (sh : Shape) : List Int := sh.leaves.flatMap (fun l => l.2.2)

def leafLo (sh : Shape) (i : Nat) : Int :=
  if i = 0 then 0 else ((sh.leaves.getD i (rootS, rootS, [])).2.2.headD 0)
def leafHi (sh : Shape) (i : Nat) : Int :=
  if i + 1 = sh.leaves.length then sh.top else leafLo sh (i + 1)
def leafIv (sh : Shape) : List (Str × Str × Int × Int) :=
  (List.range sh.leaves.length).map (fun i =>
    let l := sh.leaves.getD i (rootS, rootS, [])
    (l.1, l.2.1, leafLo sh i, leafHi sh i))
def nodeIv (sh : Shape) (x : Str) : Int × Int :=
  let ls := (leafIv sh).filter (fun l => l.1 == x || l.2.1 == x)
  ((ls.headD (rootS, rootS, 0, 0)).2.2.1, (ls.getLastD (rootS, rootS, 0, 0)).2.2.2)

def nodesIv (sh : Shape) : List (Str × Int × Int) :=
  (leafIv sh).map (fun l => (l.1, l.2.2.1, l.2.2.2)) ++ sh.mids.map (fun m => (m, (nodeIv sh m).1, (nodeIv sh m).2))

def mk (sh : Shape) : Struct
  | .pre 60 => (keys sh).map (fun x => [.str G, .int x])
  | .pre 61 => let ls := leafIv sh
      (List.range (ls.length - 1)).map (fun i =>
        [.str G, .str (ls.getD i (rootS, rootS, 0, 0)).1, .str (ls.getD (i + 1) (rootS, rootS, 0, 0)).1])
  | .pre 62 => sh.leaves.flatMap (fun l => l.2.2.map (fun x => [.str G, .str l.1, .int x]))
  | .pre 63 =>
      (if sh.mids.isEmpty then (leafIv sh).map (fun l => [.str G, .str rootS, .str l.1])
       else sh.mids.map (fun m => [.str G, .str rootS, .str m]) ++ (leafIv sh).map (fun l => [.str G, .str l.2.1, .str l.1]))
  | .pre 67 => (nodesIv sh).map (fun x => [.str G, .str x.1, .int x.2.1])
  | .pre 68 => (nodesIv sh).map (fun x => [.str G, .str x.1, .int x.2.2])
  | .pre 64 => let ks := keys sh
      (List.range (ks.length - 1)).map (fun i => [.str G, .int (ks.getD i 0), .int (ks.getD (i + 1) 0)])
  | .pre 65 => (List.range (keys sh).length).map (fun (i : Nat) => [.int (i : Int)])
  | .pre 66 => [[.str G, .int ((keys sh).getLastD 0)]]
  | _ => []

def T4 : Shape := ⟨[(nm 0, rootS, [1, 2]), (nm 1, rootS, [3, 4])], [], 9⟩
def T6 : Shape := ⟨[(nm 0, rootS, [1, 2]), (nm 1, rootS, [3, 4]), (nm 2, rootS, [5, 6])], [], 9⟩
def T8 : Shape :=
  ⟨[(nm 0, nm 12, [1, 2]), (nm 1, nm 12, [3, 4]), (nm 2, nm 13, [5, 6]), (nm 3, nm 13, [7, 8])],
   [nm 12, nm 13], 9⟩

/-- `range(G, lo, hi, asc, limit)`: args `$0 = G, $1 = lo, $2 = hi, $3 = limit`. -/
def Pr (lo hi lim : Int) : Params :=
  ⟨[.atom (.str G), .atom (.int lo), .atom (.int hi), .atom (.int lim)], [], [], .prin 0, none⟩

/-! ## `range` with `LIMIT` -/

def descend : Formula :=
  .tc [(6, .str)] [(7, .str)]
    (cj [R 63 [a 0, v 6, v 7], .ex 8 .int (cj [R 67 [a 0, v 7, v 8], le (v 8) (a 1)]),
      .ex 9 .int (cj [R 68 [a 0, v 7, v 9], .lt (a 1) (v 9)])])
    [cs rootS] [v 10]

/-- `x₀` (var 12): a row `≥ lo` of leaf `f` (var 10) or of the leaf after it, whose predecessor
is `< lo` or absent. -/
def first : Formula :=
  cj [.disj (R 62 [a 0, v 10, v 12])
        (.ex 13 .str (cj [R 61 [a 0, v 10, v 13], R 62 [a 0, v 13, v 12]])),
      le (a 1) (v 12), .lt (v 12) (a 2),
      .disj (.ex 17 .int (.conj (R 64 [a 0, v 17, v 12]) (.lt (v 17) (a 1))))
        (.neg (.ex 17 .int (R 64 [a 0, v 17, v 12])))]

/-- Walk over `(row, count)`, from `(x₀, 1)`, while the next row is `< hi` and the count `≤ limit`. -/
def walk : Formula :=
  .disj (.conj (.eq (v 0) (v 12)) (.eq (v 1) (ci 1)))
    (.tc [(20, .int), (21, .int)] [(22, .int), (23, .int)]
      (cj [R 64 [a 0, v 20, v 22], .lt (v 22) (a 2), .eq (v 23) (.add (v 21) (ci 1)), le (v 23) (a 3),
        R 65 [v 23]])
      [v 12, ci 1] [v 0, v 1])

/-- Output `(x, i)`: the `i`-th row of the answer. Cost order. -/
def rangeTree : Query :=
  ⟨[(0, .int), (1, .int)], [v 0, v 1],
    cj [le (ci 1) (a 3), .ex 10 .str (cj [descend, .ex 12 .int (cj [first, walk])])]⟩

/-- Evaluator order: the same conjuncts, with two consequences of the walk first (`x` is a row,
`1 ≤ i ≤ limit`) so that the evaluator rejects most candidate outputs early. Equivalent [IA]. -/
def rangeTreeE : Query :=
  ⟨[(0, .int), (1, .int)], [v 0, v 1],
    cj [R 60 [a 0, v 0], le (ci 1) (v 1), le (v 1) (a 3), .ex 10 .str (cj [descend, .ex 12 .int (cj [first, walk])])]⟩

/-- Naive: rows in `[lo, hi)` with rank `r < limit` among them (`r` by LET-Σ). Output `(x, r+1)`. -/
def rangeNaive : Query :=
  ⟨[(0, .int), (1, .int)], [v 0, v 1],
    cj [R 60 [a 0, v 0], le (a 1) (v 0), .lt (v 0) (a 2),
      .letSum 30 [(31, .int)] (ci 1) (cj [R 60 [a 0, v 31], le (a 1) (v 31), .lt (v 31) (v 0)])
        (cj [.lt (v 30) (a 3), .eq (v 1) (.add (v 30) (ci 1))])]⟩

/-- `costQU5` for bare-variable outputs without its output enumeration: `1 + costE5(body) +
|answers|` (as `Validation/Real/Redis/RunRange.lean` `bodyCost`; [IA] equal to `costQU5` because
`tcost5` of a variable is 0). Answers from the evaluator-order query. -/
def bodyCost (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  1 + costE5 64 id D N S P q.φ [] (setGL Γ0 q.xs) env0 ρ0

def rangeCost (S : Struct) (P : Params) : Nat × Nat :=
  let A := evalQ id rangeTreeE S P
  (bodyCost rangeTree S P + A.length, A.length)

/-! ## B10 (a): the new maximum after deleting keys `ARG_1` -/

/-- Output `m`: the old maximum if it is not deleted, else the first non-deleted key reached
from it along the predecessor link, the edge leaving deleted rows only. -/
def newMax : Query :=
  ⟨[(0, .int)], [v 0],
    .ex 40 .int (cj [R 66 [a 0, v 40],
      .disj (cj [.eq (v 0) (v 40), .neg (.argRel 1 [v 40])])
        (cj [.tc [(41, .int)] [(42, .int)] (cj [.argRel 1 [v 41], R 64 [a 0, v 42, v 41]]) [v 40] [v 0],
          .neg (.argRel 1 [v 0])])])⟩

def newMaxNaive : Query :=
  ⟨[(0, .int)], [v 0],
    cj [R 60 [a 0, v 0], .neg (.argRel 1 [v 0]),
      .neg (.ex 41 .int (cj [R 60 [a 0, v 41], .neg (.argRel 1 [v 41]), .lt (v 0) (v 41)]))]⟩

def Pd (del : List Int) : Params :=
  ⟨[.atom (.str G), .rel (del.map (fun x => [.int x]))], [], [], .prin 0, none⟩

def asigR : List ASrt := [.atom .str, .atom .int, .atom .int, .atom .int]
def asigD : List ASrt := [.atom .str, .rel [.int]]

/-! ## Results (`#eval`, not machine-checked)

Expected: `range(1, 9, limit 2)` = `{(1,1), (2,2)}` on T4, T6, T8 (the range holds every row; the
walk stops at the limit). `range(3, 9, limit 3)` on T8 = `{(3,1), (4,2), (5,3)}`.
`range(2, 4, limit 5)` on T8 = `{(2,1), (3,2)}` (stops at `hi`). `newMax` on T8 with `{8}`
deleted = 7, with `{7, 8}` = 6, with `{6, 7, 8}` = 5; with `{3}` = 8. -/

#eval (rangeTree.progOK asigR 0 [] false, rangeNaive.progOK asigR 0 [] false,
  newMax.progOK asigD 0 [] false, newMaxNaive.progOK asigD 0 [] false)
#eval (evalQ id rangeTreeE (mk T4) (Pr 1 9 2), evalQ id rangeTreeE (mk T8) (Pr 1 9 2),
  evalQ id rangeTreeE (mk T8) (Pr 3 9 3), evalQ id rangeTreeE (mk T8) (Pr 2 4 5))
#eval (evalQ id rangeNaive (mk T8) (Pr 1 9 2), evalQ id rangeNaive (mk T8) (Pr 3 9 3))
#eval (rangeCost (mk T4) (Pr 1 9 2), rangeCost (mk T6) (Pr 1 9 2), rangeCost (mk T8) (Pr 1 9 2))
#eval (costQU5 64 id rangeNaive (mk T4) (Pr 1 9 2), costQU5 64 id rangeNaive (mk T6) (Pr 1 9 2),
  costQU5 64 id rangeNaive (mk T8) (Pr 1 9 2))
#eval (rangeCost (mk T8) (Pr 3 9 1), rangeCost (mk T8) (Pr 3 9 2), rangeCost (mk T8) (Pr 3 9 3))
#eval (evalQ id newMax (mk T8) (Pd [8]), evalQ id newMax (mk T8) (Pd [7, 8]),
  evalQ id newMax (mk T8) (Pd [6, 7, 8]), evalQ id newMax (mk T8) (Pd [3]))
#eval (costQU5 64 id newMax (mk T4) (Pd [4]), costQU5 64 id newMax (mk T6) (Pd [6]),
  costQU5 64 id newMax (mk T8) (Pd [8]))
#eval (costQU5 64 id newMax (mk T8) (Pd [8]), costQU5 64 id newMax (mk T8) (Pd [7, 8]),
  costQU5 64 id newMax (mk T8) (Pd [6, 7, 8]))
#eval (costQU5 64 id newMaxNaive (mk T4) (Pd [4]), costQU5 64 id newMaxNaive (mk T6) (Pd [6]),
  costQU5 64 id newMaxNaive (mk T8) (Pd [8]))

end Quintessence.Experiments.XOrd.TPRange
