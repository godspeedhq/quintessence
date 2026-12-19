import Quintessence.C5.EvalIx

/-!
# E1 test instances (copied, not imported, from `Validation/Real/SQLite/Run.lean`)

The definitions below are verbatim copies of the SQLite real-structure test's instances and
queries (R-1, 2026-12-18), so that the E1 measurements run the same L₅ text. Only `evalQ`
from `C5.L5` is used; the cost function is not.
-/

set_option maxRecDepth 100000

namespace Quintessence.C5.IxTest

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

def mkR (k : Nat) : Struct
  | .pre 50 => ((tKeys 0) ++ (List.range k).map (fun i => ((3 : Int), 6 + Int.ofNat i))).map
      (fun r => [.int 0, .int r.2, .str ra])
  | .pre 51 => [[.int 1, .int 0, .int 2], [.int 2, .int 2, .int 4], [.int 3, .int 4, .int (6 + k)]]
  | .pre 52 => ((tKeys 0) ++ (List.range k).map (fun i => ((3 : Int), 6 + Int.ofNat i))).map
      (fun r => [.int r.1, .int r.2])
  | .pre 53 => [[.int 0, .int 1, .int 0, .int 2], [.int 0, .int 2, .int 2, .int 4],
      [.int 0, .int 3, .int 4, .int (6 + k)]]
  | _ => []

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

end Quintessence.C5.IxTest
