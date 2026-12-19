import Quintessence.C6.Cost6
import Quintessence.C6.EvalIx6

/-!
# C6-A1: the memtable's newest covering range tombstone, under a **lazy** `delete_range`

Status. **`#eval` only, not machine-checked** (answers by `Quintessence.C6.Ix.evalQIx6`,
[MC-C6] equal to `evalQ6`; E₆ costs by `Quintessence.C6.costQU6`). Nothing is installed or
invoked; the write side is at program level in RESULT.md §2.

**The design.** The lazy `delete_range(b, e)` writes, besides the WAL record, exactly one
tombstone fact and splices it at the **head** of the memtable's tombstone chain. Sequence numbers
are issued in increasing order, so the new tombstone is the newest and the chain stays sorted by
seq, descending, with **no search and no read** (W2: O(1 + cells(b, e))). The chain ends in a
sentinel tombstone with seq 0 covering every key (no entry has seq 0), so the query below always
has an answer; an answer of 0 means "no covering tombstone".

`get(k)` at snapshot `p` needs, for the memtable, the newest tombstone covering `k` with
`seq ≤ p`. Observer (no witness): walk the chain from the head while the current tombstone does
**not** cover `(k, p)` (the stop is in the edge, row (TC)(ii)); the answer is the first one that
does. Cost O(1 + tombstones passed) ≤ O(T_m), inside W4's `T_m log T_m` term (R_rocks fragments
the memtable's tombstones at every read, SPEC §7).

The naive alternative (`mtNaive`): the covering tombstones `≤ p` and a `¬∃` for the newest:
O(T_m + covering·T_m), quadratic when many tombstones cover `k`.

Heads (numbers arbitrary; tombstone ids are their seqs): `100 MTop(m, t)`, `101 MNext(t, t′)`,
`102 MB(t, b)`, `103 ME(t, e)` (`[b, e)`).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1.MemTomb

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

/-! ## Results (`#eval`, not machine-checked)

Expected answers: `k = 5`, `p = 9`: `Wn j` → `1`, `Cn j` → `j + 1`; `Cn 4` at `p = 2` → `2`;
`k = 15` on `Wn 2`, `p = 9` → `3` (the newest `[10, 20)`); `k = 30` → `0` (sentinel only). -/

#eval (Ix.evalQIx6 id mtTree (mk (Wn 4)) (P 5 9), Ix.evalQIx6 id mtTree (mk (Cn 4)) (P 5 9),
  Ix.evalQIx6 id mtTree (mk (Cn 4)) (P 5 2), Ix.evalQIx6 id mtTree (mk (Wn 2)) (P 15 9),
  Ix.evalQIx6 id mtTree (mk (Wn 2)) (P 30 9))
#eval (Ix.evalQIx6 id mtNaive (mk (Wn 4)) (P 5 9), Ix.evalQIx6 id mtNaive (mk (Cn 4)) (P 5 9),
  Ix.evalQIx6 id mtNaive (mk (Cn 4)) (P 5 2))

/- Walk worst case: `j` = 0, 2, 4 non-covering newer tombstones. -/
#eval (costQU6 64 id mtTree (mk (Wn 0)) (P 5 9), costQU6 64 id mtTree (mk (Wn 2)) (P 5 9),
  costQU6 64 id mtTree (mk (Wn 4)) (P 5 9))
#eval (costQU6 64 id mtNaive (mk (Wn 0)) (P 5 9), costQU6 64 id mtNaive (mk (Wn 2)) (P 5 9),
  costQU6 64 id mtNaive (mk (Wn 4)) (P 5 9))
/- Naive worst case: `j + 1` = 1, 3, 5 covering tombstones. -/
#eval (costQU6 64 id mtTree (mk (Cn 0)) (P 5 9), costQU6 64 id mtTree (mk (Cn 2)) (P 5 9),
  costQU6 64 id mtTree (mk (Cn 4)) (P 5 9))
#eval (costQU6 64 id mtNaive (mk (Cn 0)) (P 5 9), costQU6 64 id mtNaive (mk (Cn 2)) (P 5 9),
  costQU6 64 id mtNaive (mk (Cn 4)) (P 5 9))

end Quintessence.Experiments.C6A1.MemTomb
