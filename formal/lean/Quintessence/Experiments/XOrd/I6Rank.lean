import Quintessence.C5.Cost5
import Quintessence.C5.Core

/-!
# Experiment X-ORD (F-029 §3.2), target V3-I6 (QCM): weighted rank of an arbitrary value, and
# the per-contract breach test of `insert(x)`, in L₅ on the C-5 machine, frozen C-5.6

Status. **`#eval` only, not machine-checked.** Answers by `Quintessence.C5.evalQ`, E₅ costs by
`costQU5`; nothing is a kernel proof. Nothing is installed or invoked; the tree's write side
(count and offset updates along the path, splits) is at program level in RESULT.md §2.2.

Regression-like re-construction; not a regrade of `validation/results/round3/V3-I6.md`.

**Design.** An order-statistic B+-tree over the **distinct** values of the multiset, weighted by
multiplicity (Redis's `Cnt`/`Off` pattern, RZ §2.1), with key intervals for a key-constrained
descent (SQLite's pattern). The rank `#{y < v}` of an **arbitrary** value `v` (a contract end
`lo` or `hi + 1`, not necessarily a member) is one LET-Σ of `Off` over the descent path to the
leaf holding `v`, plus one LET-Σ over that leaf's members `< v`. No TC tuple carries a computed
value, so no `Pos` head is needed (F-029 K6 does not bite): every summed value is a stored `Off`
or multiplicity. The breach test of `insert(x)` then needs, per contract, two ranks (O(d·c)) and
O(1) arithmetic with Δ8's `·` (V3-I6 choice 2): O(|C|·log m), I6's bound.

Heads (numbers arbitrary; node ids `Str`):
* `80 Mult(x, c)`; `81 Child(p, y)`; `82 Off(p, y, o)`: total multiplicity under the earlier
  siblings of `y`; `83 NLo(y, a)`, `84 NHi(y, b)`: node `y` owns `[a, b)`; `85 LeafOf(pg, x)`;
* `86 Tot(m)`: the multiset size (with multiplicity);
* `87 CQ(id, n, d)`, `88 CR(id, lo, hi)`: contracts (V3-I6 §2).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.XOrd.I6Rank

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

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

/-- Leaves `(name, parent, [(value, multiplicity)])`, mids, the "+∞" sentinel, contracts
`(id, n, d, lo, hi)`. -/
structure Shape where
  leaves : List (Str × Str × List (Int × Int))
  mids : List Str
  top : Int
  cons : List (Int × Int × Int × Int × Int)

def leafLo (sh : Shape) (i : Nat) : Int :=
  if i = 0 then 0 else (((sh.leaves.getD i (rootS, rootS, [])).2.2.headD (0, 0)).1)
def leafHi (sh : Shape) (i : Nat) : Int :=
  if i + 1 = sh.leaves.length then sh.top else leafLo sh (i + 1)
def leafIv (sh : Shape) : List (Str × Str × Int × Int) :=
  (List.range sh.leaves.length).map (fun i =>
    let l := sh.leaves.getD i (rootS, rootS, [])
    (l.1, l.2.1, leafLo sh i, leafHi sh i))
def wOf (sh : Shape) (x : Str) : Int :=
  ((sh.leaves.filter (fun l => l.1 == x || l.2.1 == x)).map (fun l => (l.2.2.map (·.2)).sum)).sum
def nodeIv (sh : Shape) (x : Str) : Int × Int :=
  let ls := (leafIv sh).filter (fun l => l.1 == x || l.2.1 == x)
  ((ls.headD (rootS, rootS, 0, 0)).2.2.1, (ls.getLastD (rootS, rootS, 0, 0)).2.2.2)
def kids (sh : Shape) (p : Str) : List Str :=
  if p == rootS && !sh.mids.isEmpty then sh.mids else (sh.leaves.filter (fun l => l.2.1 == p)).map (·.1)
def offs (sh : Shape) (p : Str) : List (Str × Int) :=
  ((kids sh p).foldl (fun acc c => (acc.1 ++ [(c, acc.2)], acc.2 + wOf sh c)) (([] : List (Str × Int)), 0)).1
def nodesIv (sh : Shape) : List (Str × Int × Int) :=
  (leafIv sh).map (fun l => (l.1, l.2.2.1, l.2.2.2)) ++ sh.mids.map (fun m => (m, (nodeIv sh m).1, (nodeIv sh m).2))

def mk (sh : Shape) : Struct
  | .pre 80 => sh.leaves.flatMap (fun l => l.2.2.map (fun e => [.int e.1, .int e.2]))
  | .pre 81 => (rootS :: sh.mids).flatMap (fun p => (kids sh p).map (fun c => [.str p, .str c]))
  | .pre 82 => (rootS :: sh.mids).flatMap (fun p => (offs sh p).map (fun co => [.str p, .str co.1, .int co.2]))
  | .pre 83 => (nodesIv sh).map (fun x => [.str x.1, .int x.2.1])
  | .pre 84 => (nodesIv sh).map (fun x => [.str x.1, .int x.2.2])
  | .pre 85 => sh.leaves.flatMap (fun l => l.2.2.map (fun e => [.str l.1, .int e.1]))
  | .pre 86 => [[.int (sh.leaves.flatMap (fun l => l.2.2.map (·.2))).sum]]
  | .pre 87 => sh.cons.map (fun c => [.int c.1, .int c.2.1, .int c.2.2.1])
  | .pre 88 => sh.cons.map (fun c => [.int c.1, .int c.2.2.2.1, .int c.2.2.2.2])
  | _ => []

/-- I6's example multiset `{10, 20, 30}` scaled to small values `{1, 2, 3}` (value `v` stands
for `10·v`), with contract 0 = `(1/2, [2, 2])`. Depth 2 with 2 leaves; then more distinct values
**above** the contract's range (multiplicities 2), depth 2 with 3 leaves and depth 3 with 4. -/
def Q2 : Shape := ⟨[(nm 0, rootS, [(1, 1), (2, 1)]), (nm 1, rootS, [(3, 1)])], [], 99, [(0, 1, 2, 2, 2)]⟩
def Q3 : Shape := ⟨[(nm 0, rootS, [(1, 1), (2, 1)]), (nm 1, rootS, [(3, 1), (4, 2)]), (nm 2, rootS, [(5, 2), (6, 2)])],
  [], 99, [(0, 1, 2, 2, 2)]⟩
def Q4 : Shape := ⟨[(nm 0, nm 12, [(1, 1), (2, 1)]), (nm 1, nm 12, [(3, 1), (4, 2)]), (nm 2, nm 13, [(5, 2), (6, 2)]),
  (nm 3, nm 13, [(7, 2), (8, 2)])], [nm 12, nm 13], 99, [(0, 1, 2, 2, 2)]⟩

/-- Q4's tree with four more distinct values in the out-of-range leaves C, D (leaf capacity 4
here): the path to the leaf holding `2` and the depth are unchanged. -/
def Q4w : Shape := ⟨[(nm 0, nm 12, [(1, 1), (2, 1)]), (nm 1, nm 12, [(3, 1), (4, 2)]),
  (nm 2, nm 13, [(5, 2), (6, 2), (7, 1), (8, 1)]), (nm 3, nm 13, [(9, 2), (10, 2), (11, 1), (12, 1)])],
  [nm 12, nm 13], 99, [(0, 1, 2, 2, 2)]⟩

/-! ## Rank of an arbitrary value -/

/-- Descent to the node path for the value term `t`. -/
def descend (t : Term) (y : Nat) : Formula :=
  .tc [(6, .str)] [(7, .str)]
    (cj [R 81 [v 6, v 7], .ex 8 .int (cj [R 83 [v 7, v 8], le (v 8) t]),
      .ex 9 .int (cj [R 84 [v 7, v 9], .lt t (v 9)])])
    [cs rootS] [v y]

/-- `[r := Σ Off along the path + Σ multiplicities of leaf members < t] ψ` (two lets; vars
`r1`, `r2`; `ψ` reads `r1 + r2`). Binders `(y, o)` and `(x, c)`. -/
def rankLet (t : Term) (r1 r2 : Nat) (ψ : Formula) : Formula :=
  .letSum r1 [(50, .str), (51, .int)] (v 51)
    (cj [descend t 50, .ex 52 .str (cj [R 81 [v 52, v 50], R 82 [v 52, v 50, v 51]])])
    (.letSum r2 [(53, .int), (54, .int)] (v 54)
      (.ex 55 .str (cj [descend t 55, R 85 [v 55, v 53], .lt (v 53) t, R 80 [v 53, v 54]])) ψ)

def rankTree : Query := ⟨[], [.add (v 60) (v 61)], rankLet (a 0) 60 61 tt⟩

def rankNaive : Query :=
  ⟨[], [v 60], .letSum 60 [(53, .int), (54, .int)] (v 54) (cj [R 80 [v 53, v 54], .lt (v 53) (a 0)]) tt⟩

def Pv (x : Int) : Params := ⟨[.atom (.int x)], [], [], .prin 0, none⟩

/-! ## Breach test of `insert(x)` (V3-I6 choice 2, with the post-insert adjustment)

Contract `(id, n, d, lo, hi)` is breached after inserting `x = $0` iff not
`L′·d < n·(m+1) ≤ U′·d`, with `L′ = #{y < lo} + [x < lo]` and `U′ = #{y < hi+1} + [x ≤ hi]`.
The indicators are written by cases. Output: the breached ids. -/
def ind (c : Formula) (r : Nat) : Formula := .disj (.conj c (.eq (v r) (ci 1))) (.conj (.neg c) (.eq (v r) (ci 0)))

def okTest : Formula :=
  -- L' = v 62 + v 63 + v 70, U' = v 64 + v 65 + v 71; n = v 72, d = v 73; m = v 74
  cj [.lt (.mul (.add (.add (v 62) (v 63)) (v 70)) (v 73)) (.mul (v 72) (.add (v 74) (ci 1))),
    le (.mul (v 72) (.add (v 74) (ci 1))) (.mul (.add (.add (v 64) (v 65)) (v 71)) (v 73))]

def breachTree : Query :=
  ⟨[(0, .int)], [v 0],
    .ex 72 .int (.ex 73 .int (cj [R 87 [v 0, v 72, v 73], .ex 75 .int (.ex 76 .int (cj [R 88 [v 0, v 75, v 76],
      .ex 74 .int (cj [R 86 [v 74],
        .ex 70 .int (cj [ind (.lt (a 0) (v 75)) 70, .ex 71 .int (cj [ind (le (a 0) (v 76)) 71,
          rankLet (v 75) 62 63 (rankLet (.add (v 76) (ci 1)) 64 65 (.neg okTest))])])])]))]))⟩

def breachNaive : Query :=
  ⟨[(0, .int)], [v 0],
    .ex 72 .int (.ex 73 .int (cj [R 87 [v 0, v 72, v 73], .ex 75 .int (.ex 76 .int (cj [R 88 [v 0, v 75, v 76],
      .ex 74 .int (cj [R 86 [v 74],
        .ex 70 .int (cj [ind (.lt (a 0) (v 75)) 70, .ex 71 .int (cj [ind (le (a 0) (v 76)) 71,
          .letSum 62 [(53, .int), (54, .int)] (v 54) (cj [R 80 [v 53, v 54], .lt (v 53) (v 75)])
          (.letSum 64 [(56, .int), (57, .int)] (v 57) (cj [R 80 [v 56, v 57], le (v 56) (v 76)])
            (.neg (cj [.lt (.mul (.add (v 62) (v 70)) (v 73)) (.mul (v 72) (.add (v 74) (ci 1))),
              le (.mul (v 72) (.add (v 74) (ci 1))) (.mul (.add (v 64) (v 71)) (v 73))])))])])])]))]))⟩

def asig : List ASrt := [.atom .int]

/-! ## Results (`#eval`, not machine-checked)

Expected: ranks on Q2: `rank(2) = 1`, `rank(3) = 2`, `rank(9) = 3`; on Q4: `rank(5) = 5`,
`rank(8) = 11` (values 1–7 with multiplicities 1, 1, 1, 2, 2, 2, 2). The "+∞" sentinel is 99: a
first run with sentinel 9 returned `rank(9) = 0` on Q2, because no node's interval `[a, 9)` holds 9. Breach: on Q2 (`{1, 2, 3}`, contract median `∈ [2, 2]`), `insert(4)` gives
`{1, 2, 3, 4}`, median index `⌈4/2⌉ = 2` → 2: no breach (`[]`); `insert(1)` gives `{1, 1, 2, 3}`
→ 1: breach (`[[0]]`). -/

#eval (rankTree.progOK asig 0 [] false, rankNaive.progOK asig 0 [] false,
  breachTree.progOK asig 0 [] false, breachNaive.progOK asig 0 [] false)
#eval (evalQ id rankTree (mk Q2) (Pv 2), evalQ id rankTree (mk Q2) (Pv 3), evalQ id rankTree (mk Q2) (Pv 9),
  evalQ id rankTree (mk Q4) (Pv 5), evalQ id rankTree (mk Q4) (Pv 8))
#eval (costQU5 64 id rankTree (mk Q2) (Pv 2), costQU5 64 id rankTree (mk Q3) (Pv 2),
  costQU5 64 id rankTree (mk Q4) (Pv 2))
#eval (costQU5 64 id rankNaive (mk Q2) (Pv 2), costQU5 64 id rankNaive (mk Q3) (Pv 2),
  costQU5 64 id rankNaive (mk Q4) (Pv 2))
#eval (evalQ id breachTree (mk Q2) (Pv 4), evalQ id breachTree (mk Q2) (Pv 1),
  evalQ id breachNaive (mk Q2) (Pv 4), evalQ id breachNaive (mk Q2) (Pv 1))
#eval (costQU5 64 id breachTree (mk Q2) (Pv 4), costQU5 64 id breachTree (mk Q3) (Pv 4),
  costQU5 64 id breachTree (mk Q4) (Pv 4))
#eval (costQU5 64 id breachNaive (mk Q2) (Pv 4), costQU5 64 id breachNaive (mk Q3) (Pv 4),
  costQU5 64 id breachNaive (mk Q4) (Pv 4))
#eval (evalQ id rankTree (mk Q4w) (Pv 2), costQU5 64 id rankTree (mk Q4) (Pv 2),
  costQU5 64 id rankTree (mk Q4w) (Pv 2), costQU5 64 id rankNaive (mk Q4w) (Pv 2))

end Quintessence.Experiments.XOrd.I6Rank
