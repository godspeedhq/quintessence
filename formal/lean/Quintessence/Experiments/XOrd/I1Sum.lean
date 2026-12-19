import Quintessence.C5.Cost5
import Quintessence.C5.Core

/-!
# Experiment X-ORD (F-029 §3.2), target V3-I1 `sum_bounds(t1, t2)`: written in L₅ and costed on
# the C-5 machine, frozen C-5.6 (no foundation change)

Status. **`#eval` only, not machine-checked.** `Quintessence.C5.evalQ` (answers) and the E₅ query
cost `Quintessence.C5.costQU5` (C-5.6 Δ10 / §1.0F row F-31) are run by Lean's evaluator; nothing
here is a kernel proof. Nothing is installed or invoked: this checks the observer **as written in
L₅**, not A0–A6 of a template, and not the write programs (RESULT.md §2.1 gives them at program
level). Well-formedness (`Query.progOK`, Δ9 let test) is also `#eval`-uated.

This is a regression-like re-construction, not a regrade of `validation/results/round3/V3-I1.md`.

Template heads (numbers arbitrary; node ids are `Str`, so they stay out of `D_Int`):
narrow heads (one value column each, TP's L-26 design; it also keeps every conjunction's
enumeration to one variable on the C-5 evaluator):
* `50 EntT(n, t)`, `54 EntLo(n, lo)`, `55 EntHi(n, hi)`: live entry `n` with time `t` and
  interval `[lo, hi]` (I1's level column is omitted: `sum_bounds` does not read it);
* `51 NLeaf(pg, pg′)`: the leaf-adjacency link (the template-maintained order link);
* `52 LeafOf(pg, n)`; `53 Child(par, ch)`; `56 NLo(x, a)`, `57 NHi(x, b)`: node `x` (leaf or
  inner) owns the half-open time interval `[a, b)`; the leaves partition the time line.

**Declared simplification.** The template's tree key is `κ = t·B + n` (ties in `t` broken by the
id; `B` a template constant above every id). On these instances every `t` is distinct (`t = n`:
one `append` per clock unit), so the key column is `t` itself. The descent and the walk are the
same formulas with `κ` in place of `t` and the arguments `t1·B`, `(t2+1)·B` [IA].

Queries:
* `sumTree` (cost order), `sumTreeE` (evaluator order, answers only), `sumLoTree` (its first
  let alone: the costed form): `sum_bounds` as an **observer, no witness**: a key-constrained TC descent from the
  root to the leaf whose interval holds `t1` (FS-12.7 row (TC)(ii): ground start), a TC along the
  leaf-adjacency link whose edge stops at `t2` (row (ii) again: only leaves meeting the range are
  reached), then the entries of the reached leaves, summed by two LET-Σ (Δ9/Δ10). This is SQLite's
  `scanTC` (validation/real-structures/sqlite) with a let prefix.
* `sumNaive`: the encoding of V3-I1.md §2 (LET-Σ over `Ent` filtered by `t1 ≤ t ≤ t2`).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.XOrd.I1Sum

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

/-! ## Instances -/

/-- A node name. -/
def nm (c : Nat) : Str := [(65 + c).toUInt8]
def rootS : Str := [114]  -- "r"

/-- A tree: leaves `(name, parent, entry ids in order)`, mid nodes `(name, children)` under the
root (empty for depth 2), and the "+∞" sentinel. Entry `n` has `t = n`, `lo = n mod 3`,
`hi = lo + 2`. Leaf `i` owns `[first t of leaf i, first t of leaf i+1)`, the first leaf from `0`,
the last to the sentinel. -/
structure Shape where
  leaves : List (Str × Str × List Int)
  mids : List Str
  top : Int

def lo (n : Int) : Int := n % 3
def hi (n : Int) : Int := n % 3 + 2

def leafLo (sh : Shape) (i : Nat) : Int :=
  if i = 0 then 0 else ((sh.leaves.getD i (rootS, rootS, [])).2.2.headD 0)
def leafHi (sh : Shape) (i : Nat) : Int :=
  if i + 1 = sh.leaves.length then sh.top else leafLo sh (i + 1)

def leafIv (sh : Shape) : List (Str × Str × Int × Int) :=
  (List.range sh.leaves.length).map (fun i =>
    let l := sh.leaves.getD i (rootS, rootS, [])
    (l.1, l.2.1, leafLo sh i, leafHi sh i))

/-- The interval of a node: the union of its leaves' intervals. -/
def nodeIv (sh : Shape) (x : Str) : Int × Int :=
  let ls := (leafIv sh).filter (fun l => l.1 == x || l.2.1 == x)
  ((ls.headD (rootS, rootS, 0, 0)).2.2.1, (ls.getLastD (rootS, rootS, 0, 0)).2.2.2)

def nodesIv (sh : Shape) : List (Str × Int × Int) :=
  (leafIv sh).map (fun l => (l.1, l.2.2.1, l.2.2.2)) ++ sh.mids.map (fun m => (m, (nodeIv sh m).1, (nodeIv sh m).2))

def mk (sh : Shape) : Struct
  | .pre 50 => sh.leaves.flatMap (fun l => l.2.2.map (fun n => [.int n, .int n]))
  | .pre 54 => sh.leaves.flatMap (fun l => l.2.2.map (fun n => [.int n, .int (lo n)]))
  | .pre 55 => sh.leaves.flatMap (fun l => l.2.2.map (fun n => [.int n, .int (hi n)]))
  | .pre 51 => let ls := leafIv sh
      (List.range (ls.length - 1)).map (fun i => [.str (ls.getD i (rootS, rootS, 0, 0)).1, .str (ls.getD (i + 1) (rootS, rootS, 0, 0)).1])
  | .pre 52 => sh.leaves.flatMap (fun l => l.2.2.map (fun n => [.str l.1, .int n]))
  | .pre 53 =>
      (if sh.mids.isEmpty then (leafIv sh).map (fun l => [.str rootS, .str l.1])
       else sh.mids.map (fun m => [.str rootS, .str m]) ++ (leafIv sh).map (fun l => [.str l.2.1, .str l.1]))
  | .pre 56 => (nodesIv sh).map (fun x => [.str x.1, .int x.2.1])
  | .pre 57 => (nodesIv sh).map (fun x => [.str x.1, .int x.2.2])
  | _ => []

/-- Depth 2, 4 entries: leaves A = [1, 2], B = [3, 4]. -/
def T4 : Shape := ⟨[(nm 0, rootS, [1, 2]), (nm 1, rootS, [3, 4])], [], 9⟩
/-- Depth 2, 6 entries (root fanout 3). -/
def T6 : Shape := ⟨[(nm 0, rootS, [1, 2]), (nm 1, rootS, [3, 4]), (nm 2, rootS, [5, 6])], [], 9⟩
/-- Depth 3, 8 entries: mids M = {A, B}, N = {C, D}. -/
def T8 : Shape :=
  ⟨[(nm 0, nm 12, [1, 2]), (nm 1, nm 12, [3, 4]), (nm 2, nm 13, [5, 6]), (nm 3, nm 13, [7, 8])],
   [nm 12, nm 13], 9⟩

/-- T8's tree with four more entries in the out-of-range leaves C, D (leaf capacity 4 here):
the in-range part (leaf A) and the depth are unchanged. -/
def T12 : Shape :=
  ⟨[(nm 0, nm 12, [1, 2]), (nm 1, nm 12, [3, 4]), (nm 2, nm 13, [5, 6, 7, 8]), (nm 3, nm 13, [9, 10, 11, 12])],
   [nm 12, nm 13], 13⟩

def Pr (t1 t2 : Int) : Params := ⟨[.atom (.int t1), .atom (.int t2)], [], [], .prin 0, none⟩

/-! ## Queries -/

/-- Descent: `x → y` iff `Child(x, y)` and `y`'s interval `[a, b)` holds `t1`; ground start. -/
def descend : Formula :=
  .tc [(6, .str)] [(7, .str)]
    (cj [R 53 [v 6, v 7], .ex 8 .int (cj [R 56 [v 7, v 8], le (v 8) (a 0)]),
      .ex 9 .int (cj [R 57 [v 7, v 9], .lt (a 0) (v 9)])])
    [cs rootS] [v 10]

/-- Leaf walk: `x → y` iff `NLeaf(x, y)` and `y` starts at a point `≤ t2`. -/
def walk : Formula :=
  .tc [(16, .str)] [(17, .str)]
    (cj [R 51 [v 16, v 17], .ex 18 .int (cj [R 56 [v 17, v 18], le (v 18) (a 1)])])
    [v 10] [v 11]

/-- The entries `(n, w)` in range, `w` the summand (`2` = lo via `EntLo`, `3` = hi via `EntHi`).
Cost order. -/
def inRange (w : Nat) : Formula :=
  .ex 10 .str (cj [descend,
    .ex 11 .str (cj [.disj (.eq (v 11) (v 10)) walk, R 52 [v 11, v 1],
      .ex 12 .int (cj [R 50 [v 1, v 12], le (a 0) (v 12), le (v 12) (a 1)]),
      if w = 2 then R 54 [v 1, v 2] else R 55 [v 1, v 3]])])

/-- Evaluator order (the same conjuncts, the entry's own atoms first). Equivalent [IA]: `∧` is
commutative and the moved conjuncts mention no variable bound by the TCs. Used for answers only. -/
def inRangeE (w : Nat) : Formula :=
  cj [.ex 12 .int (cj [R 50 [v 1, v 12], le (a 0) (v 12), le (v 12) (a 1)]),
    if w = 2 then R 54 [v 1, v 2] else R 55 [v 1, v 3],
    .ex 10 .str (cj [descend, .ex 11 .str (cj [.disj (.eq (v 11) (v 10)) walk, R 52 [v 11, v 1]])])]

def sumTree : Query :=
  ⟨[], [v 30, v 31],
    .letSum 30 [(1, .int), (2, .int)] (v 2) (inRange 2)
      (.letSum 31 [(1, .int), (3, .int)] (v 3) (inRange 3) tt)⟩

def sumTreeE : Query :=
  ⟨[], [v 30, v 31],
    .letSum 30 [(1, .int), (2, .int)] (v 2) (inRangeE 2)
      (.letSum 31 [(1, .int), (3, .int)] (v 3) (inRangeE 3) tt)⟩

/-- One let (Σlo) in cost order: the costed form (the Σhi let is the same row again). -/
def sumLoTree : Query := ⟨[], [v 30], .letSum 30 [(1, .int), (2, .int)] (v 2) (inRange 2) tt⟩

def naive (w : Nat) : Formula :=
  cj [.ex 12 .int (cj [R 50 [v 1, v 12], le (a 0) (v 12), le (v 12) (a 1)]),
    if w = 2 then R 54 [v 1, v 2] else R 55 [v 1, v 3]]

def sumNaive : Query :=
  ⟨[], [v 30, v 31],
    .letSum 30 [(1, .int), (2, .int)] (v 2) (naive 2)
      (.letSum 31 [(1, .int), (3, .int)] (v 3) (naive 3) tt)⟩

def sumLoNaive : Query := ⟨[], [v 30], .letSum 30 [(1, .int), (2, .int)] (v 2) (naive 2) tt⟩

def asig : List ASrt := [.atom .int, .atom .int]

/-! ## Results (`#eval`, not machine-checked)

Expected answers: `sum_bounds(1, 2)` = `(3, 7)` on every tree (entries 1, 2: lo 1 + 2, hi 3 + 4);
`sum_bounds(3, 6)` on T8 = `(3, 11)` (entries 3–6: lo 0 + 1 + 2 + 0, hi 2 + 3 + 4 + 2). -/

#eval (sumTree.progOK asig 0 [] false, sumTreeE.progOK asig 0 [] false, sumNaive.progOK asig 0 [] false)
#eval (evalQ id sumTreeE (mk T4) (Pr 1 2), evalQ id sumTreeE (mk T8) (Pr 1 2),
  evalQ id sumTreeE (mk T8) (Pr 3 6))
#eval (evalQ id sumNaive (mk T8) (Pr 1 2), evalQ id sumNaive (mk T8) (Pr 3 6))
#eval (evalQ id sumLoTree (mk T4) (Pr 1 2))
#eval (costQU5 64 id sumLoTree (mk T4) (Pr 1 2), costQU5 64 id sumLoTree (mk T6) (Pr 1 2),
  costQU5 64 id sumLoTree (mk T8) (Pr 1 2))
#eval (costQU5 64 id sumLoNaive (mk T4) (Pr 1 2), costQU5 64 id sumLoNaive (mk T6) (Pr 1 2),
  costQU5 64 id sumLoNaive (mk T8) (Pr 1 2))
#eval (costQU5 64 id sumLoTree (mk T8) (Pr 3 4), costQU5 64 id sumLoTree (mk T8) (Pr 3 6))
#eval (evalQ id sumTreeE (mk T12) (Pr 1 2), costQU5 64 id sumLoTree (mk T12) (Pr 1 2),
  costQU5 64 id sumLoNaive (mk T12) (Pr 1 2))

end Quintessence.Experiments.XOrd.I1Sum
