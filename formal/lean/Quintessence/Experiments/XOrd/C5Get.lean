import Quintessence.C5.Cost5
import Quintessence.C5.Core

/-!
# Experiment X-ORD (F-029 §3.2), target V3-C5 `get(k)` at snapshot `p`: the range-tombstone part,
# for one sorted run, in L₅ on the C-5 machine, frozen C-5.6

Status. **`#eval` only, not machine-checked.** Answers by `Quintessence.C5.evalQ`, E₅ costs by
`costQU5`; nothing is a kernel proof. Nothing is installed or invoked; the write side (flush and
compaction build the fragments, under a witness) is at program level in RESULT.md §2.3.

Regression-like re-construction; not a regrade of `validation/results/round3/V3-C5.md`.

**What is encoded.** `V3-C5.md` §4: the encoded `get` finds the newest range tombstone covering
`k` with `seq ≤ p` by scanning `RT` (Θ(#RT)). Here one **run** (an L0 file or a level) keeps its
range tombstones **fragmented**: non-overlapping fragments `[a, b)` that partition the key line,
each with the descending chain of the sequence numbers of the tombstones that cover it (as
RocksDB's fragmented range-tombstone list; RK). Compaction keeps at most one sequence number per
snapshot stripe in each fragment (V3-C5 §2 collapse rule), so the chain has at most `#pins + 1`
members. `get`'s tombstone part for this run is then an **observer, no witness**: a descent to
the fragment holding `k` (row (TC)(ii)) and a walk down that fragment's chain while `seq > p`
(row (ii); the edge stops at the first `seq ≤ p`). A full `get` takes this for each of the
`#L0 + L` runs (template parameters) and the point versions of `k` by hash probe, as V3-C5 §2.

Heads (run `$0`; numbers arbitrary; node ids `Str`):
* `70 FChild(r, x, y)`, `71 FLo(r, y, a)`, `72 FHi(r, y, b)`: the fragment tree (leaves are fragments);
* `73 FTop(r, f, s)`: the newest sequence number of fragment `f`;
* `74 FNext(r, f, s, s′)`: the next older one (`s′ < s`).
* `75 RT(r, lo, hi, seq)`: the unfragmented tombstones (the naive query's input).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.XOrd.C5Get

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
def RN : Str := [49]

/-- Fragments `(name, parent, a, b, seqs newest first)`, mid nodes `(name, a, b)`. The
tombstones `RT` are recovered from the fragments: a tombstone with seq `s` covers the maximal
run of consecutive fragments holding `s`. -/
structure Shape where
  frags : List (Str × Str × Int × Int × List Int)
  mids : List (Str × Int × Int)

def tombs (sh : Shape) : List (Int × Int × Int) :=
  let seqs := (sh.frags.flatMap (fun f => f.2.2.2.2)).eraseDups
  seqs.flatMap (fun s =>
    let fs := sh.frags.filter (fun f => f.2.2.2.2.contains s)
    [((fs.headD (rootS, rootS, 0, 0, [])).2.2.1, (fs.getLastD (rootS, rootS, 0, 0, [])).2.2.2.1, s)])

def mk (sh : Shape) : Struct
  | .pre 70 => sh.mids.map (fun m => [.str RN, .str rootS, .str m.1]) ++
      sh.frags.map (fun f => [.str RN, .str f.2.1, .str f.1])
  | .pre 71 => sh.mids.map (fun m => [.str RN, .str m.1, .int m.2.1]) ++
      sh.frags.map (fun f => [.str RN, .str f.1, .int f.2.2.1])
  | .pre 72 => sh.mids.map (fun m => [.str RN, .str m.1, .int m.2.2]) ++
      sh.frags.map (fun f => [.str RN, .str f.1, .int f.2.2.2.1])
  | .pre 73 => sh.frags.filterMap (fun f => (f.2.2.2.2.head?).map (fun s => [.str RN, .str f.1, .int s]))
  | .pre 74 => sh.frags.flatMap (fun f => let ss := f.2.2.2.2
      (List.range (ss.length - 1)).map (fun i => [.str RN, .str f.1, .int (ss.getD i 0), .int (ss.getD (i + 1) 0)]))
  | .pre 75 => (tombs sh).map (fun t => [.str RN, .int t.1, .int t.2.1, .int t.2.2])
  | _ => []

/-- Fragment `[0, 2)` holds seqs 5, 3 (k = 1 lies in it). Further fragments to the right hold
tombstones that do not cover `k`. Depth 2 with 2 and 3 fragments, depth 3 with 4. -/
def F2 : Shape := ⟨[(nm 0, rootS, 0, 2, [5, 3]), (nm 1, rootS, 2, 9, [6])], []⟩
def F3 : Shape := ⟨[(nm 0, rootS, 0, 2, [5, 3]), (nm 1, rootS, 2, 4, [6]), (nm 2, rootS, 4, 9, [7, 4])], []⟩
def F4 : Shape :=
  ⟨[(nm 0, nm 12, 0, 2, [5, 3]), (nm 1, nm 12, 2, 4, [6]), (nm 2, nm 13, 4, 6, [7, 4]), (nm 3, nm 13, 6, 9, [8, 7])],
   [(nm 12, 0, 4), (nm 13, 4, 9)]⟩

/-- F4's tree with more tombstones in the fragments that do not cover `k = 1` (8 tombstones
instead of 6); the covering fragment and the depth are unchanged. -/
def F4w : Shape :=
  ⟨[(nm 0, nm 12, 0, 2, [5, 3]), (nm 1, nm 12, 2, 4, [6]), (nm 2, nm 13, 4, 6, [7, 6, 4, 2]),
    (nm 3, nm 13, 6, 9, [8, 7, 6, 1])], [(nm 12, 0, 4), (nm 13, 4, 9)]⟩

/-- `$0` = run, `$1` = k, `$2` = p. -/
def Pg (k p : Int) : Params := ⟨[.atom (.str RN), .atom (.int k), .atom (.int p)], [], [], .prin 0, none⟩

def descend : Formula :=
  .tc [(6, .str)] [(7, .str)]
    (cj [R 70 [a 0, v 6, v 7], .ex 8 .int (cj [R 71 [a 0, v 7, v 8], le (v 8) (a 1)]),
      .ex 9 .int (cj [R 72 [a 0, v 7, v 9], .lt (a 1) (v 9)])])
    [cs rootS] [v 10]

/-- Walk down the fragment's chain while the current seq is `> p`. -/
def walk : Formula :=
  .tc [(20, .int)] [(21, .int)] (cj [R 74 [a 0, v 10, v 20, v 21], .lt (a 2) (v 20)]) [v 11] [v 0]

/-- Output `s`: the newest tombstone seq `≤ p` covering `k` in this run (none if absent). -/
def rtTree : Query :=
  ⟨[(0, .int)], [v 0],
    .ex 10 .str (cj [descend, .ex 11 .int (cj [R 73 [a 0, v 10, v 11],
      .disj (.eq (v 0) (v 11)) walk, le (v 0) (a 2)])])⟩

/-- `V3-C5.md`'s encoding: scan `RT` for covering tombstones `≤ p`, newest by `¬∃`. -/
def rtNaive : Query :=
  ⟨[(0, .int)], [v 0],
    .ex 30 .int (.ex 31 .int (cj [R 75 [a 0, v 30, v 31, v 0], le (v 30) (a 1), .lt (a 1) (v 31), le (v 0) (a 2),
      .neg (.ex 32 .int (.ex 33 .int (.ex 34 .int (cj [R 75 [a 0, v 32, v 33, v 34], le (v 32) (a 1),
        .lt (a 1) (v 33), le (v 34) (a 2), .lt (v 0) (v 34)]))))]))⟩

def asig : List ASrt := [.atom .str, .atom .int, .atom .int]

/-! ## Results (`#eval`, not machine-checked)

Expected: `get(k = 1)`: at `p = 9` (current) `5`; at `p = 4` `3`; at `p = 2` none; on every
shape. `k = 5` on F4 at `p = 9`: `7`. -/

#eval (rtTree.progOK asig 0 [] false, rtNaive.progOK asig 0 [] false)
#eval (evalQ id rtTree (mk F2) (Pg 1 9), evalQ id rtTree (mk F2) (Pg 1 4), evalQ id rtTree (mk F2) (Pg 1 2),
  evalQ id rtTree (mk F4) (Pg 1 4), evalQ id rtTree (mk F4) (Pg 5 9))
#eval (evalQ id rtNaive (mk F4) (Pg 1 4), evalQ id rtNaive (mk F4) (Pg 5 9))
#eval (costQU5 64 id rtTree (mk F2) (Pg 1 4), costQU5 64 id rtTree (mk F3) (Pg 1 4),
  costQU5 64 id rtTree (mk F4) (Pg 1 4))
#eval (costQU5 64 id rtNaive (mk F2) (Pg 1 4), costQU5 64 id rtNaive (mk F3) (Pg 1 4),
  costQU5 64 id rtNaive (mk F4) (Pg 1 4))
#eval (costQU5 64 id rtTree (mk F4) (Pg 1 9), costQU5 64 id rtTree (mk F4) (Pg 1 4),
  costQU5 64 id rtTree (mk F4) (Pg 1 2))
#eval (evalQ id rtTree (mk F4w) (Pg 1 4), (tombs F4w).length, costQU5 64 id rtTree (mk F4w) (Pg 1 4),
  costQU5 64 id rtNaive (mk F4w) (Pg 1 4))

end Quintessence.Experiments.XOrd.C5Get
