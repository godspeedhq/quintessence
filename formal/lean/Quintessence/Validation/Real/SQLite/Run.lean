import Quintessence.C5.Cost5

/-!
# Real-structure test R-1 (SQLite): scan, get and the witnessed scan, written in L₅ and evaluated
# (and costed) by the C-5 machine

Status. Kernel-checked (`decide +kernel`): `scan_get_outputs` only (the naive observer `scanObs`
and `getQ` on the final state of SPEC §11 part A). Everything else here is **`#eval` only, not
machine-checked**: kernel versions were killed by the memory watchdog (`killed=lowfree`, about
12.4 GB, 2026-12-18). `#eval` runs the same definitions (`Quintessence.C5.evalQ`, and the E₅ query
cost `Quintessence.C5.costQU5`, C-5.6 §1.0F row F-31: DEV only for queries with a let prefix;
none here has one). Nothing is installed or invoked: this checks queries and guards **as written
in L₅**, not A0–A6.

Heads (numbers arbitrary): `50 = Cell(root, rowid, rec)`, `51 = LeafB(pg, lo, hi)` (the key
interval of a table leaf), `52 = LeafOf(pg, rowid)`, `53 = Child(par, child, lo, hi)` (the local
separator interval of a child pointer).

* `scanObs`: `scan` as a naive selection observer. Its E₅ cost grows with rows **outside** the
  range (35, 67, 99 for 0, 4, 8 extra rows; 46, 62, 78 on the small instance with 0, 2, 4 extra
  rows): no ordered-index row (F-028 G1).
* `scanTC`: `scan` as an **observer with no witness**: a key-constrained TC descent and a TC along
  leaf adjacency (FS-12.7 row (TC)(ii) twice). On the small instance its cost is 109, 109, 109
  with 0, 2, 4 extra out-of-range rows, and 109, 115, 121 with 0, 1, 2 extra leaves under the
  same root (the root's fanout grows; bounded at fixed `U`).
* `scanWit` with guards `gFirst`, `gLast`, `vAdj`: `scan` as a read-only **operation** whose
  witness lists the covering leaves (PREDICTION §4's fix). Cost 58, 58, 58. The guards accept the
  honest witness and reject a short one and one that skips a leaf.
* `getQ`: point lookup on a hash-indexed head: cost 6 for 0 and 8 extra rows.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.Real.SQLite.Run

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def MIN : Int := -9223372036854775808
def MAX : Int := 9223372036854775807

def x1 : Str := [120, 49]
def x2 : Str := [120, 50]
def x3 : Str := [120, 51]
def Bp : Str := [66]

def rowsBase : List (Int × Int × Str) := [(10, 1, x1), (10, 2, x2), (11, 11, Bp), (11, 12, x3)]
def rowsExtra (n : Nat) : List (Int × Int × Str) :=
  (List.range n).map (fun i => ((12 : Int), (100 : Int) + Int.ofNat i, x1))

def mk (rows : List (Int × Int × Str)) : Struct
  | .pre 50 => rows.map (fun r => [.int 2, .int r.2.1, .str r.2.2])
  | .pre 51 => [[.int 10, .int MIN, .int 11], [.int 11, .int 11, .int 100],
                [.int 12, .int 100, .int MAX]]
  | .pre 52 => rows.map (fun r => [.int r.1, .int r.2.1])
  | _ => []

/-- **Small instance for the TC scan** (the C-5 evaluator enumerates the domain, so the domain
must stay small): root page 0 with leaves 1 = `[0, 2)`, 2 = `[2, 4)`, 3 = `[4, 6)`, and `m ∈
{0, 1, 2}` further leaves `4 = [6, 8)`, `5 = [8, 10)`; leaf `p` holds the keys of its interval
except 0. Heads 50 `Cell(root, rowid, rec)`, 51 `LeafB(pg, lo, hi)`, 52 `LeafOf(pg, rowid)`,
53 `Child(par, child, lo, hi)`. The top bound 6 (or 8, 10) stands for `MAX`. -/
def tLeaves (m : Nat) : List (Int × Int × Int) :=
  (List.range (3 + m)).map (fun j => ((Int.ofNat j) + 1, 2 * Int.ofNat j, 2 * Int.ofNat j + 2))

def tKeys (m : Nat) : List (Int × Int) :=
  (tLeaves m).flatMap (fun l => [(l.1, l.2.1), (l.1, l.2.1 + 1)]) |>.filter (fun r => r.2 ≠ 0)

def ra : Str := [97]

def mkT (m : Nat) : Struct
  | .pre 50 => (tKeys m).map (fun r => [.int 0, .int r.2, .str ra])
  | .pre 51 => (tLeaves m).map (fun l => [.int l.1, .int l.2.1, .int l.2.2])
  | .pre 52 => (tKeys m).map (fun r => [.int r.1, .int r.2])
  | .pre 53 => (tLeaves m).map (fun l => [.int 0, .int l.1, .int l.2.1, .int l.2.2])
  | _ => []

/-- `scan(0, 1, 4)`. -/
def PT : Params := ⟨[.atom (.int 0), .atom (.int 1), .atom (.int 4)], [], [], .prin 0, none⟩

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

def getQ : Query := ⟨[(0, .str)], [.var 0], .rel (.pre 50) [.arg 0, .arg 1, .var 0]⟩

def scanObs : Query :=
  ⟨[(0, .int), (1, .str)], [.var 0, .var 1],
    .conj (.rel (.pre 50) [.arg 0, .var 0, .var 1]) (.conj (le (.arg 1) (.var 0)) (.lt (.var 0) (.arg 2)))⟩

def scanWit : Query :=
  ⟨[(0, .int), (1, .str)], [.var 0, .var 1],
    .ex 2 .int (.ex 3 .int (.conj (.wit 1 [.var 2, .var 3]) (.conj (.rel (.pre 52) [.var 3, .var 0])
      (.conj (.rel (.pre 50) [.arg 0, .var 0, .var 1]) (.conj (le (.arg 1) (.var 0)) (.lt (.var 0) (.arg 2)))))))⟩

/-- `scan(root, lo, hi)` as an **observer, with no witness**: a key-constrained TC descent from
the root page `$0` to the leaf whose interval contains `$1` (FS-12.7 row (TC)(ii): the start is
ground, so the cost is the reachable set, the root-to-leaf path), then a TC along the leaf
adjacency `hi(x) = lo(y)` restricted to `lo(y) < $2` (again row (ii): the leaves that meet the
range), then the cells of those leaves. -/
def descend : Formula :=
  .tc [(6, .int)] [(7, .int)]
    (.ex 8 .int (.ex 9 .int (.conj (.rel (.pre 53) [.var 6, .var 7, .var 8, .var 9])
      (.conj (le (.var 8) (.arg 1)) (.lt (.arg 1) (.var 9))))))
    [.arg 0] [.var 2]

def nextLeaf : Formula :=
  .tc [(16, .int)] [(17, .int)]
    (.ex 10 .int (.ex 11 .int (.ex 12 .int (.conj (.rel (.pre 51) [.var 16, .var 10, .var 11])
      (.conj (.rel (.pre 51) [.var 17, .var 11, .var 12]) (.lt (.var 11) (.arg 2)))))))
    [.var 2] [.var 3]

def scanTC : Query :=
  ⟨[(0, .int), (1, .str)], [.var 0, .var 1],
    .ex 2 .int (.conj descend (.conj (.ex 4 .int (.ex 5 .int (.rel (.pre 51) [.var 2, .var 4, .var 5])))
      (.ex 3 .int (.conj (.disj (.eq (.var 3) (.var 2)) nextLeaf)
        (.conj (.rel (.pre 52) [.var 3, .var 0])
          (.conj (.rel (.pre 50) [.arg 0, .var 0, .var 1])
            (.conj (le (.arg 1) (.var 0)) (.lt (.var 0) (.arg 2)))))))))⟩

/-- The small instance with `k` further rows in the **out-of-range** leaf 3, whose interval is
widened to `[4, 6 + k)`; the number of leaves (so the root's fanout) stays 3. -/
def mkR (k : Nat) : Struct
  | .pre 50 => ((tKeys 0) ++ (List.range k).map (fun i => ((3 : Int), 6 + Int.ofNat i))).map
      (fun r => [.int 0, .int r.2, .str ra])
  | .pre 51 => [[.int 1, .int 0, .int 2], [.int 2, .int 2, .int 4], [.int 3, .int 4, .int (6 + k)]]
  | .pre 52 => ((tKeys 0) ++ (List.range k).map (fun i => ((3 : Int), 6 + Int.ofNat i))).map
      (fun r => [.int r.1, .int r.2])
  | .pre 53 => [[.int 0, .int 1, .int 0, .int 2], [.int 0, .int 2, .int 2, .int 4],
      [.int 0, .int 3, .int 4, .int (6 + k)]]
  | _ => []

/-! ## The TC observer scan: evaluated with `#eval` only (not machine-checked)

Expected output (observed 2026-12-18):
* `scanTC` on `mkT 0` and on `mkT 2` for `scan(0, 1, 4)`: the rows with keys 1, 2, 3.
* E₅ cost when **leaves** are added as children of the single root (`mkT 0, 1, 2`):
  `scanTC` 109, 115, 121; naive `scanObs` 46, 62, 78. `scanTC` grows by 6 per added leaf because
  the root's fanout grows (the descent reads every `Child` of the root); in a B-tree of fixed `U`
  the fanout is bounded by a constant, and more leaves mean more levels instead (O(d·c)).
* E₅ cost when **rows** are added to the out-of-range leaf 3 (`mkR 0, 2, 4`, fanout fixed):
  `scanTC` 109, 109, 109; naive `scanObs` 46, 62, 78. -/

#eval evalQ id scanTC (mkT 0) PT
#eval evalQ id scanTC (mkT 2) PT
#eval ((costQU5 64 id scanTC (mkT 0) PT, costQU5 64 id scanTC (mkT 1) PT, costQU5 64 id scanTC (mkT 2) PT),
  (costQU5 64 id scanObs (mkT 0) PT, costQU5 64 id scanObs (mkT 1) PT, costQU5 64 id scanObs (mkT 2) PT))
#eval evalQ id scanTC (mkR 4) PT
#eval ((costQU5 64 id scanTC (mkR 0) PT, costQU5 64 id scanTC (mkR 2) PT, costQU5 64 id scanTC (mkR 4) PT),
  (costQU5 64 id scanObs (mkR 0) PT, costQU5 64 id scanObs (mkR 2) PT, costQU5 64 id scanObs (mkR 4) PT))

def sent (φ : Formula) : Query := ⟨[], [.const (.bool true)], φ⟩

def gFirst : Query := sent (.ex 3 .int (.ex 4 .int (.ex 5 .int
  (.conj (.wit 1 [.const (.int 1), .var 3]) (.conj (.rel (.pre 51) [.var 3, .var 4, .var 5])
    (.conj (le (.var 4) (.arg 1)) (.lt (.arg 1) (.var 5))))))))

def gLast : Query := sent (.ex 2 .int (.ex 3 .int (.ex 4 .int (.ex 5 .int
  (.conj (.wit 1 [.var 2, .var 3]) (.conj (.neg (.ex 6 .int (.wit 1 [.add (.var 2) (.const (.int 1)), .var 6])))
    (.conj (.rel (.pre 51) [.var 3, .var 4, .var 5]) (le (.arg 2) (.var 5)))))))))

def vAdj : Query := sent (.ex 2 .int (.ex 3 .int (.ex 6 .int (.ex 4 .int (.ex 5 .int (.ex 7 .int (.ex 8 .int
  (.conj (.wit 1 [.var 2, .var 3]) (.conj (.wit 1 [.add (.var 2) (.const (.int 1)), .var 6])
    (.conj (.rel (.pre 51) [.var 3, .var 4, .var 5]) (.conj (.rel (.pre 51) [.var 6, .var 7, .var 8])
      (.neg (.eq (.var 5) (.var 7))))))))))))))

def P (w : List (Nat × List Val)) : Params :=
  ⟨[.atom (.int 2), .atom (.int 2), .atom (.int 12)], w, [], .prin 0, none⟩

def Pget (r : Int) : Params := ⟨[.atom (.int 2), .atom (.int r)], [], [], .prin 0, none⟩

def wOk : List (Nat × List Val) := [(1, [.int 1, .int 10]), (1, [.int 2, .int 11])]
def wShort : List (Nat × List Val) := [(1, [.int 1, .int 10])]
def wSkip : List (Nat × List Val) := [(1, [.int 1, .int 10]), (1, [.int 2, .int 12])]

/-- Kernel-checked: the observer `scan(2, 2, 12)` and `get(2, 11)` (two first versions that also
kernel-checked the witnessed query and the guards were killed by the memory watchdog at about
12.4 GB, `killed=lowfree`; those are `#eval`-uated below instead). -/
theorem scan_get_outputs :
    evalQ id scanObs (mk rowsBase) (P []) = [[.int 11, .str Bp], [.int 2, .str x2]] ∧
    evalQ id getQ (mk rowsBase) (Pget 11) = [[.str Bp]] := by
  decide +kernel

/-! ## Witnessed scan and its guards: evaluated with `#eval` only (not machine-checked)

Expected output: the honest witness gives `[[2, x2], [11, B]]`; `gFirst`, `gLast` true, `vAdj`
empty (no violation); the short witness fails `gLast`; the skipping witness violates `vAdj`. -/

#eval evalQ id scanWit (mk rowsBase) (P wOk)
#eval (evalQ id gFirst (mk rowsBase) (P wOk), evalQ id gLast (mk rowsBase) (P wOk),
  evalQ id vAdj (mk rowsBase) (P wOk))
#eval (evalQ id gLast (mk rowsBase) (P wShort), evalQ id vAdj (mk rowsBase) (P wSkip))

/-! ## E₅ costs: evaluated with `#eval` only

A first version proved the three cost statements below by `decide +kernel`; the check was killed
by the memory watchdog (`killed=lowfree`, peak 12 450 MB, 2026-12-18). They are therefore **not
machine-checked**. The values are computed by Lean's compiled evaluator (`#eval`) of the same
definition `costQU5`; that is an experimental result, not a proof. Expected output:
`(35, 67, 99)`, `(58, 58, 58)`, `(6, 6)`. -/

#eval (costQU5 64 id scanObs (mk rowsBase) (P []),
  costQU5 64 id scanObs (mk (rowsBase ++ rowsExtra 4)) (P []),
  costQU5 64 id scanObs (mk (rowsBase ++ rowsExtra 8)) (P []))
#eval (costQU5 64 id scanWit (mk rowsBase) (P wOk),
  costQU5 64 id scanWit (mk (rowsBase ++ rowsExtra 4)) (P wOk),
  costQU5 64 id scanWit (mk (rowsBase ++ rowsExtra 8)) (P wOk))
#eval (costQU5 64 id getQ (mk rowsBase) (Pget 11), costQU5 64 id getQ (mk (rowsBase ++ rowsExtra 8)) (Pget 11))

#print axioms scan_get_outputs

end Quintessence.Validation.Real.SQLite.Run
