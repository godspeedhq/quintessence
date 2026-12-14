import Quintessence.C413.PersistE

/-!
# Stage D round 2, challenge B4: the race on P-A4's L₀ template, every commit order (`#guard`)

Status: **`#guard` only** (evaluated by Lean's interpreter, **not** kernel-checked). The general,
kernel-checked results are in `PB4/Life.lean` (all histories, on the lifespan model of the
representation) and `PB4/Vac.lean` (A2). No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/P-B4.md`.

The template part is a **verbatim copy of `PA4/Tmpl.lean`** (via `PA4/Long.lean`), with pool size
`N = Npool = 5` (Validation modules are not built, so they cannot import each other). The
representation-level functions (`readSem`, `noDangling`, `noLeak`, `uniqSem`, `freedBy`) are copied
from `PA4/Long.lean`.

Initial state (B4's): `create` 30; `write(30,0,"a")` {31,32}; `write(30,1,"b")` {33,34}, frees 31;
`snapshot(30,"old")` = `S_old` 35; `write(30,0,"c")` {36,37}. Now `used = 5 = N` (free `f₀ = 0`):
head `H₀` = {36,37,34}, `S_old` = {33,32,34}: it shares 34 with `H₀` and owns 33, 32 alone.

Events: `D` = `destroy_snapshot(35)`; `S` = `snapshot(30,"new")` = `S_new` 40; `W1` =
`write(30,1,"d")` (overwrites 34, shared by `S_old`, `H₀` and, once taken, `S_new`); `W2` =
`write(30,0,"e")`. **All 12 orders** of `D` and `S` interleaved into `W1 W2` are run, each event
one commit; a write that cannot allocate must fail `NoSpace` and change nothing. After every event:
C2/C3 (`noDangling`, `noLeak`, `USED = |⋃ reachable|`), `S_old` (while it exists) reads `a, b`,
`S_new` (once it exists) reads the head's content at its creation.
-/

namespace Quintessence.Validation.PB4.Run

set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

/-! ## Template constants -/

def Dep : Nat := 1
def Msz : Int := 2
def Npool : Int := 5

/-! ## Syntax helpers -/

/-- Head `i` (0..12): slot `5001 + i` in codes, real Ident `7 + i` in observers. -/
def H (rl : Bool) (i : Nat) : Nat := if rl then 7 + i else 5001 + i
def iDS := 0
def iNM := 1
def iORG := 2
def iROOT := 3
def iSNAP := 4
def iBIRTH := 5
def iLO := 6
def iHI := 7
def iKID := 8
def iDAT := 9
def iTXG := 10
def iUSED := 11
def iCTR := 12

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def cI (z : Int) : Term := .const (.int z)
def cB (b : Bool) : Term := .const (.bool b)
def tt : Formula := .eq (cI 0) (cI 0)
def ff : Formula := .neg tt
def ands : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (ands ψs)
def ors : List Formula → Formula
  | [] => ff
  | [φ] => φ
  | φ :: ψs => .disj φ (ors ψs)
def le (a b : Term) : Formula := .neg (.lt b a)
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def a2 : Term := .arg 2

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)

/-! ## Formula library (each helper uses only the variables `y, y+1, …` it is given) -/

section Lib
variable (rl : Bool)

/-- A counter head (absent fact = 0) holds `t`. Uses `y`. -/
def ctrIs (i : Nat) (t : Term) (y : Nat) : Formula :=
  .disj (R (H rl i) [t]) (.conj (.eq t (cI 0)) (.neg (.ex y .int (R (H rl i) [v y]))))

/-- `birth(x) > p`. Uses `y`. -/
def bornGt (x p : Term) (y : Nat) : Formula :=
  .ex y .int (.conj (R (H rl iBIRTH) [x, v y]) (.lt p (v y)))

/-- Block `x` lies in the tree below root `r` through blocks born after `p` only (the birth-pruned
walk; children are never born after their parents). Uses `y .. y+4`. -/
def walkAbove (r p x : Term) (y : Nat) : Formula :=
  .conj
    (.disj (.eq x r)
      (.tc [(y, .ident)] [(y+1, .ident)]
        (.conj (.ex (y+2) .bool (R (H rl iKID) [v y, v (y+2), v (y+1)])) (bornGt rl (v (y+1)) p (y+3)))
        [r] [x]))
    (bornGt rl x p (y+4))

/-- The range of `u` contains the range of `x`. Uses `y .. y+3`. -/
def covers (u x : Term) (y : Nat) : Formula :=
  .ex y .int (.conj (R (H rl iLO) [u, v y]) (.ex (y+1) .int (.conj (R (H rl iLO) [x, v (y+1)])
    (.conj (le (v y) (v (y+1))) (.ex (y+2) .int (.conj (R (H rl iHI) [u, v (y+2)])
      (.ex (y+3) .int (.conj (R (H rl iHI) [x, v (y+3)]) (le (v (y+3)) (v (y+2)))))))))))

/-- Block `x` is in the tree of root `r` (walk directed by `x`'s range: O(depth)). Uses `y .. y+6`. -/
def inTree (r x : Term) (y : Nat) : Formula :=
  .disj (.eq x r)
    (.tc [(y, .ident)] [(y+1, .ident)]
      (.conj (.ex (y+2) .bool (R (H rl iKID) [v y, v (y+2), v (y+1)])) (covers rl (v (y+1)) x (y+3)))
      [r] [x])

/-- Block `x` is reachable from `r` (undirected full walk). Uses `y .. y+2`. -/
def reachAll (r x : Term) (y : Nat) : Formula :=
  .disj (.eq x r)
    (.tc [(y, .ident)] [(y+1, .ident)] (.ex (y+2) .bool (R (H rl iKID) [v y, v (y+2), v (y+1)])) [r] [x])

/-- The leaf `x` of the tree of `r` at lbn `l` (walk directed by `l`). Uses `y .. y+4`. -/
def leafAt (r l x : Term) (y : Nat) : Formula :=
  .conj
    (.disj (.eq x r)
      (.tc [(y, .ident)] [(y+1, .ident)]
        (.conj (.ex (y+2) .bool (R (H rl iKID) [v y, v (y+2), v (y+1)]))
          (.conj (.ex (y+3) .int (.conj (R (H rl iLO) [v (y+1), v (y+3)]) (le (v (y+3)) l)))
            (.ex (y+4) .int (.conj (R (H rl iHI) [v (y+1), v (y+4)]) (.lt l (v (y+4)))))))
        [r] [x]))
    (.conj (R (H rl iLO) [x, l]) (.ex (y+3) .str (R (H rl iDAT) [x, v (y+3)])))

/-- The origin txg of dataset `ds`: its origin snapshot's txg if it is a clone, else `-1`.
Uses `y .. y+1`. -/
def originT (ds t : Term) (y : Nat) : Formula :=
  .disj (.ex y .ident (.conj (R (H rl iORG) [ds, v y]) (.ex (y+1) .ident (R (H rl iSNAP) [v y, v (y+1), t]))))
    (.conj (.neg (.ex y .ident (R (H rl iORG) [ds, v y]))) (.eq t (cI (-1))))

/-- The dead-list boundary of `ds`: the txg of its latest snapshot, else its origin txg. Blocks of
the head born after it are referenced by the head only. Uses `y .. y+3`. -/
def lastT (ds t : Term) (y : Nat) : Formula :=
  .disj
    (.conj (.ex y .ident (R (H rl iSNAP) [v y, ds, t]))
      (.neg (.ex y .ident (.ex (y+1) .int (.conj (R (H rl iSNAP) [v y, ds, v (y+1)]) (.lt t (v (y+1))))))))
    (.conj (.neg (.ex y .ident (.ex (y+1) .int (R (H rl iSNAP) [v y, ds, v (y+1)])))) (originT rl ds t (y+2)))

/-- The txg of the snapshot before `s` on its dataset, else the dataset's origin txg.
Uses `y .. y+5`. -/
def prevT (s t : Term) (y : Nat) : Formula :=
  .ex y .ident (.ex (y+1) .int (.conj (R (H rl iSNAP) [s, v y, v (y+1)])
    (.disj
      (ands [.ex (y+2) .ident (R (H rl iSNAP) [v (y+2), v y, t]), .lt t (v (y+1)),
        .neg (.ex (y+2) .ident (.ex (y+3) .int (ands [R (H rl iSNAP) [v (y+2), v y, v (y+3)],
          .lt t (v (y+3)), .lt (v (y+3)) (v (y+1))])))])
      (.conj (.neg (.ex (y+2) .ident (.ex (y+3) .int (.conj (R (H rl iSNAP) [v (y+2), v y, v (y+3)])
          (.lt (v (y+3)) (v (y+1)))))))
        (originT rl (v y) t (y+4))))))

/-- The root of the next snapshot after `s` on its dataset, else the dataset head's root.
Uses `y .. y+5`. -/
def nextRoot (s r : Term) (y : Nat) : Formula :=
  .ex y .ident (.ex (y+1) .int (.conj (R (H rl iSNAP) [s, v y, v (y+1)])
    (.disj
      (.ex (y+2) .ident (.ex (y+3) .int (ands [R (H rl iSNAP) [v (y+2), v y, v (y+3)], .lt (v (y+1)) (v (y+3)),
        .neg (.ex (y+4) .ident (.ex (y+5) .int (ands [R (H rl iSNAP) [v (y+4), v y, v (y+5)],
          .lt (v (y+1)) (v (y+5)), .lt (v (y+5)) (v (y+3))]))),
        R (H rl iROOT) [v (y+2), r]])))
      (.conj (.neg (.ex (y+2) .ident (.ex (y+3) .int (.conj (R (H rl iSNAP) [v (y+2), v y, v (y+3)])
          (.lt (v (y+1)) (v (y+3)))))))
        (R (H rl iROOT) [v y, r])))))

/-- Blocks freed by destroying snapshot `s`: in `s`'s tree, born after the previous snapshot (birth
pruning), and not in the next snapshot's (or the head's) tree. Per block, the next root is found
again (O(s²) for `s` snapshots of the dataset; `cntSnap` binds it once). Uses `y .. y+30`. -/
def freeSnap (s x : Term) (y : Nat) : Formula :=
  .conj
    (.ex y .ident (.conj (R (H rl iROOT) [s, v y])
      (.ex (y+1) .int (.conj (prevT rl s (v (y+1)) (y+2)) (walkAbove rl (v y) (v (y+1)) x (y+10))))))
    (.neg (.ex (y+15) .ident (.conj (nextRoot rl s (v (y+15)) (y+16)) (inTree rl (v (y+15)) x (y+22)))))

/-- `k = |{x : freeSnap s x ∧ extra x}|`, with the root, the previous txg and the next root bound
once, outside the `Σ` (L₀ has no `let`; binding them first keeps them out of the per-block work).
An empty snapshot frees nothing. Uses `y .. y+28` and whatever `extra` uses. -/
def cntSnap (s k : Term) (extra : Term → Formula) (y : Nat) : Formula :=
  .disj
    (.ex y .ident (.conj (R (H rl iROOT) [s, v y])
      (.ex (y+1) .int (.conj (prevT rl s (v (y+1)) (y+2))
        (.disj
          (.ex (y+8) .ident (.conj (nextRoot rl s (v (y+8)) (y+9))
            (.sum k [(y+15, .ident)] (cI 1)
              (ands [walkAbove rl (v y) (v (y+1)) (v (y+15)) (y+16), .neg (inTree rl (v (y+8)) (v (y+15)) (y+21)),
                extra (v (y+15))]))))
          (.conj (.neg (.ex (y+8) .ident (nextRoot rl s (v (y+8)) (y+9))))
            (.sum k [(y+15, .ident)] (cI 1) (.conj (walkAbove rl (v y) (v (y+1)) (v (y+15)) (y+16)) (extra (v (y+15)))))))))))
    (.conj (.neg (.ex y .ident (R (H rl iROOT) [s, v y]))) (.eq k (cI 0)))

/-- Not shared with a clone of `s`. Uses `y .. y+8`. -/
def notInClone (s x : Term) (y : Nat) : Formula :=
  .neg (.ex y .ident (.conj (R (H rl iORG) [v y, s])
    (.ex (y+1) .ident (.conj (R (H rl iROOT) [v y, v (y+1)]) (inTree rl (v (y+1)) x (y+2))))))

/-- `k` = number of blocks of `ds`'s head born after its dead-list boundary (referenced by the
head only), the boundary bound once. Uses `y .. y+11`. -/
def cntHead (ds k : Term) (y : Nat) : Formula :=
  .disj
    (.ex y .ident (.conj (R (H rl iROOT) [ds, v y])
      (.ex (y+1) .int (.conj (lastT rl ds (v (y+1)) (y+2))
        (.sum k [(y+6, .ident)] (cI 1) (walkAbove rl (v y) (v (y+1)) (v (y+6)) (y+7)))))))
    (.conj (.neg (.ex y .ident (R (H rl iROOT) [ds, v y]))) (.eq k (cI 0)))

/-- `read(x, l) = w`, the zero block being `""`. Uses `y .. y+8`. -/
def readIs (x l w : Term) (y : Nat) : Formula :=
  .disj
    (.ex y .ident (.conj (R (H rl iROOT) [x, v y])
      (.ex (y+1) .ident (.conj (leafAt rl (v y) l (v (y+1)) (y+2)) (R (H rl iDAT) [v (y+1), w])))))
    (.conj (.eq w (cS ""))
      (.neg (.ex y .ident (.conj (R (H rl iROOT) [x, v y]) (.ex (y+1) .ident (leafAt rl (v y) l (v (y+1)) (y+2)))))))

end Lib

/-! ## Codes (slots) -/

def sl (i : Nat) : Nat := H false i
def txgIs (t : Term) (y : Nat) : Formula := ctrIs false iTXG t y
def usedIs (t : Term) (y : Nat) : Formula := ctrIs false iUSED t y

def lNoDataset : Str := lbl "NoDataset"
def lNoSnapshot : Str := lbl "NoSnapshot"
def lNoObject : Str := lbl "NoObject"
def lRange : Str := lbl "Range"
def lNoSpace : Str := lbl "NoSpace"
def lBadPath : Str := lbl "BadPath"
def lHasDependents : Str := lbl "HasDependents"
def lNotLatest : Str := lbl "NotLatest"

/-- Deletion queries for every fact of the blocks `x` (variable 0) satisfying `fr (v 0)`. As written,
E₀ (FS-12.7 (C)) enumerates the head first: O(allocated blocks) candidates. The swapped order
(`fr` first, enumerating `x` from the walk) has the same meaning and the birth-pruned E₀ cost, but
the naive Lean evaluator then tries every domain value for `x`, and the kernel check of
`Small2.lean` ran out of memory; so the checked form is this one (P-A4.md §4). -/
def delBlocks (fr : Term → Formula) : List (Nat × Query) :=
  [(sl iBIRTH, ⟨[(0, .ident), (1, .int)], [v 0, v 1], .conj (R (sl iBIRTH) [v 0, v 1]) (fr (v 0))⟩),
   (sl iLO, ⟨[(0, .ident), (1, .int)], [v 0, v 1], .conj (R (sl iLO) [v 0, v 1]) (fr (v 0))⟩),
   (sl iHI, ⟨[(0, .ident), (1, .int)], [v 0, v 1], .conj (R (sl iHI) [v 0, v 1]) (fr (v 0))⟩),
   (sl iKID, ⟨[(0, .ident), (1, .bool), (2, .ident)], [v 0, v 1, v 2],
      .conj (R (sl iKID) [v 0, v 1, v 2]) (fr (v 0))⟩),
   (sl iDAT, ⟨[(0, .ident), (1, .str)], [v 0, v 1], .conj (R (sl iDAT) [v 0, v 1]) (fr (v 0))⟩)]

def delTxgUsed : List (Nat × Query) :=
  [(sl iTXG, ⟨[(0, .int)], [v 0], R (sl iTXG) [v 0]⟩),
   (sl iUSED, ⟨[(0, .int)], [v 0], R (sl iUSED) [v 0]⟩)]

/-- `TXG := g + 1`. -/
def insTxg : Nat × Query := (sl iTXG, ⟨[(0, .int)], [.add (v 0) (cI 1)], txgIs (v 0) 1⟩)

/-- `USED := n + c − k`, where `cnt k` says "`k` blocks are freed"; `k` is bound through `CTR`
(R-DOM: a count is a value of the local domain only if the counting table holds it). -/
def insUsed (c : Int) (cnt : Term → Formula) : Nat × Query :=
  (sl iUSED, ⟨[(0, .int), (1, .int)], [.sub (.add (v 0) (cI c)) (v 1)],
    ands [usedIs (v 0) 2, R (sl iCTR) [v 1], cnt (v 1)]⟩)

def wit (l h : Term) : Formula := .wit 0 [l, h]

/-- The witness is exactly the root-to-leaf path of dyadic ranges for lbn `$1`. Universal
statements are written `¬∃ (WIT ∧ ¬…)`, so that E₀ enumerates the witness, not the domain. -/
def pathOK : Formula :=
  ands [wit (cI 0) (cI Msz), wit a1 (.add a1 (cI 1)),
    .neg (.ex 0 .int (.ex 1 .int (.conj (wit (v 0) (v 1)) (.neg
      (ands [le (v 0) a1, .lt a1 (v 1),
        .disj (.conj (.eq (v 0) (cI 0)) (.eq (v 1) (cI Msz)))
          (.ex 2 .int (.ex 3 .int (.conj (wit (v 2) (v 3))
            (.disj (.conj (.eq (v 0) (v 2)) (.eq (.sub (v 1) (v 0)) (.sub (v 3) (v 1))))
                   (.conj (.eq (v 1) (v 3)) (.eq (.sub (v 0) (v 2)) (.sub (v 3) (v 0))))))))]))))),
    .neg (.ex 0 .int (.ex 1 .int (.conj (wit (v 0) (v 1))
      (.ex 2 .int (.ex 3 .int (ands [wit (v 2) (v 3), .eq (.sub (v 1) (v 0)) (.sub (v 3) (v 2)),
        .neg (.eq (v 0) (v 2))]))))))]

/-- Old path block `y` of dataset `$0` (walk directed by the witness ranges). Uses `b .. b+4`. -/
def oldPath (yv : Term) (b : Nat) : Formula :=
  .ex b .ident (.conj (R (sl iROOT) [a0, v b])
    (.disj (.eq yv (v b))
      (.tc [(b+1, .ident)] [(b+2, .ident)]
        (.conj (.ex (b+3) .bool (R (sl iKID) [v (b+1), v (b+3), v (b+2)]))
          (.ex (b+3) .int (.conj (R (sl iLO) [v (b+2), v (b+3)])
            (.ex (b+4) .int (.conj (R (sl iHI) [v (b+2), v (b+4)]) (wit (v (b+3)) (v (b+4))))))))
        [v b] [yv])))

/-- Old path blocks born after the dead-list boundary: referenced by the head only, freed. -/
def freeW (yv : Term) : Formula :=
  .conj (oldPath yv 40) (.ex 50 .int (.conj (lastT false a0 (v 50) 51) (bornGt false yv (v 50) 55)))

/-- `k` = number of blocks `freeW` frees (the boundary bound once). -/
def cntW (k : Term) : Formula :=
  .ex 50 .int (.conj (lastT false a0 (v 50) 51)
    (.sum k [(3, .ident)] (cI 1) (.conj (oldPath (v 3) 40) (bornGt false (v 3) (v 50) 55))))

def codeCreate : Code Formula Query :=
  { Asig := [.str], W := [sl iDS, sl iNM, sl iTXG], Rd := [sl iDS, sl iNM, sl iTXG], Wsig := [],
    β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [(sl iTXG, ⟨[(0, .int)], [v 0], R (sl iTXG) [v 0]⟩)],
    In := [(sl iDS, ⟨[], [.mint 0 []], tt⟩), (sl iNM, ⟨[], [.mint 0 [], a0], tt⟩), insTxg],
    Out := [⟨[], [.mint 0 []], tt⟩] }

def isObj (x : Term) : Formula :=
  .disj (R (sl iDS) [x]) (.ex 0 .ident (.ex 1 .int (R (sl iSNAP) [x, v 0, v 1])))

def codeRename : Code Formula Query :=
  { Asig := [.ident, .str], W := [sl iNM], Rd := [sl iDS, sl iNM, sl iSNAP], Wsig := [], β := (0, 0, 0),
    G := [(lNoObject, isObj a0)], N := [],
    Dl := [(sl iNM, ⟨[(0, .str)], [a0, v 0], R (sl iNM) [a0, v 0]⟩)],
    In := [(sl iNM, ⟨[], [a0, a1], tt⟩)], Out := [] }

def allRd : List Nat := (List.range 13).map sl
def blockW : List Nat := [sl iBIRTH, sl iLO, sl iHI, sl iKID, sl iDAT]

/-- `write(ds, lbn, data)`; witness `WIT_0` = the path ranges. -/
def codeWrite : Code Formula Query :=
  { Asig := [.ident, .int, .str], W := [sl iROOT, sl iTXG, sl iUSED] ++ blockW, Rd := allRd,
    Wsig := [[.int, .int]], β := (1000, 0, 0),
    G := [(lNoDataset, R (sl iDS) [a0]),
          (lRange, .conj (le (cI 0) a1) (.lt a1 (cI Msz))),
          (lNoSpace, .ex 0 .int (.conj (usedIs (v 0) 1) (le (.add (v 0) (cI (Dep + 1))) (cI Npool)))),
          (lBadPath, pathOK)],
    N := [⟨[(0, .int), (1, .int)], [v 0, v 1], wit (v 0) (v 1)⟩],
    Dl := [(sl iROOT, ⟨[(0, .ident)], [a0, v 0], R (sl iROOT) [a0, v 0]⟩)] ++ delTxgUsed ++ delBlocks freeW,
    In := [insTxg, insUsed (Dep + 1) cntW,
      (sl iROOT, ⟨[(0, .int), (1, .int)], [a0, .mint 0 [0, 1]],
        ands [wit (v 0) (v 1), .eq (v 0) (cI 0), .eq (v 1) (cI Msz)]⟩),
      (sl iBIRTH, ⟨[(0, .int), (1, .int), (2, .int)], [.mint 0 [0, 1], .add (v 2) (cI 1)],
        .conj (wit (v 0) (v 1)) (txgIs (v 2) 3)⟩),
      (sl iLO, ⟨[(0, .int), (1, .int)], [.mint 0 [0, 1], v 0], wit (v 0) (v 1)⟩),
      (sl iHI, ⟨[(0, .int), (1, .int)], [.mint 0 [0, 1], v 1], wit (v 0) (v 1)⟩),
      (sl iDAT, ⟨[(0, .int), (1, .int)], [.mint 0 [0, 1], a2],
        ands [wit (v 0) (v 1), .eq (v 0) a1, .eq (v 1) (.add a1 (cI 1))]⟩),
      (sl iKID, ⟨[(0, .int), (1, .int), (2, .bool), (3, .ident)], [.mint 0 [0, 1], v 2, v 3],
        .conj (wit (v 0) (v 1)) (.disj
          -- the new child on the path
          (.ex 4 .int (.ex 5 .int (ands [wit (v 4) (v 5),
            .disj (ands [.eq (v 4) (v 0), .eq (.sub (v 5) (v 4)) (.sub (v 1) (v 5)), .eq (v 2) (cB false)])
                  (ands [.eq (v 5) (v 1), .eq (.sub (v 4) (v 0)) (.sub (v 1) (v 4)), .eq (v 2) (cB true)]),
            .eq (v 3) (.mint 0 [4, 5])])))
          -- the old block's other child, shared
          (.conj (.ex 6 .ident (ands [oldPath (v 6) 20, R (sl iLO) [v 6, v 0], R (sl iHI) [v 6, v 1],
              R (sl iKID) [v 6, v 2, v 3]]))
            (.neg (.ex 7 .int (.ex 8 .int (ands [R (sl iLO) [v 3, v 7], R (sl iHI) [v 3, v 8], wit (v 7) (v 8)]))))))⟩)],
    Out := [] }

def codeSnapshot : Code Formula Query :=
  { Asig := [.ident, .str], W := [sl iSNAP, sl iNM, sl iROOT, sl iTXG], Rd := allRd, Wsig := [],
    β := (0, 0, 0), G := [(lNoDataset, R (sl iDS) [a0])], N := [⟨[], [], tt⟩],
    Dl := [(sl iTXG, ⟨[(0, .int)], [v 0], R (sl iTXG) [v 0]⟩)],
    In := [(sl iSNAP, ⟨[(0, .int)], [.mint 0 [], a0, .add (v 0) (cI 1)], txgIs (v 0) 1⟩),
           (sl iNM, ⟨[], [.mint 0 [], a1], tt⟩),
           (sl iROOT, ⟨[(0, .ident)], [.mint 0 [], v 0], R (sl iROOT) [a0, v 0]⟩), insTxg],
    Out := [⟨[], [.mint 0 []], tt⟩] }

def isSnap (x : Term) : Formula := .ex 0 .ident (.ex 1 .int (R (sl iSNAP) [x, v 0, v 1]))

def codeClone : Code Formula Query :=
  { Asig := [.ident, .str], W := [sl iDS, sl iNM, sl iORG, sl iROOT, sl iTXG], Rd := allRd, Wsig := [],
    β := (0, 0, 0), G := [(lNoSnapshot, isSnap a0)], N := [⟨[], [], tt⟩],
    Dl := [(sl iTXG, ⟨[(0, .int)], [v 0], R (sl iTXG) [v 0]⟩)],
    In := [(sl iDS, ⟨[], [.mint 0 []], tt⟩), (sl iNM, ⟨[], [.mint 0 [], a1], tt⟩),
           (sl iORG, ⟨[], [.mint 0 [], a0], tt⟩),
           (sl iROOT, ⟨[(0, .ident)], [.mint 0 [], v 0], R (sl iROOT) [a0, v 0]⟩), insTxg],
    Out := [⟨[], [.mint 0 []], tt⟩] }

def frS (x : Term) : Formula := freeSnap false a0 x 60

def codeDestroySnap : Code Formula Query :=
  { Asig := [.ident], W := [sl iSNAP, sl iNM, sl iROOT, sl iTXG, sl iUSED] ++ blockW, Rd := allRd,
    Wsig := [], β := (0, 0, 0),
    G := [(lNoSnapshot, isSnap a0), (lHasDependents, .neg (.ex 0 .ident (R (sl iORG) [v 0, a0])))], N := [],
    Dl := [(sl iSNAP, ⟨[(0, .ident), (1, .int)], [a0, v 0, v 1], R (sl iSNAP) [a0, v 0, v 1]⟩),
           (sl iNM, ⟨[(0, .str)], [a0, v 0], R (sl iNM) [a0, v 0]⟩),
           (sl iROOT, ⟨[(0, .ident)], [a0, v 0], R (sl iROOT) [a0, v 0]⟩)] ++ delTxgUsed ++ delBlocks frS,
    In := [insTxg, insUsed 0 (fun k => cntSnap false a0 k (fun _ => tt) 60)], Out := [] }

/-- `x` is `$0` or one of its snapshots. -/
def ownObj (x : Term) : Formula := .disj (.eq x a0) (.ex 0 .int (R (sl iSNAP) [x, a0, v 0]))
def frD (x : Term) : Formula :=
  .ex 60 .ident (.conj (.ex 61 .ident (.conj (ownObj (v 61)) (R (sl iROOT) [v 61, v 60])))
    (.ex 62 .int (.conj (originT false a0 (v 62) 63) (walkAbove false (v 60) (v 62) x 65))))

def cntD (k : Term) : Formula :=
  .ex 62 .int (.conj (originT false a0 (v 62) 63)
    (.sum k [(3, .ident)] (cI 1)
      (.ex 60 .ident (.conj (.ex 61 .ident (.conj (ownObj (v 61)) (R (sl iROOT) [v 61, v 60])))
        (walkAbove false (v 60) (v 62) (v 3) 65)))))

def codeDestroyDs : Code Formula Query :=
  { Asig := [.ident], W := [sl iDS, sl iNM, sl iORG, sl iROOT, sl iSNAP, sl iTXG, sl iUSED] ++ blockW,
    Rd := allRd, Wsig := [], β := (0, 0, 0),
    G := [(lNoDataset, R (sl iDS) [a0]),
          (lHasDependents, .neg (.ex 0 .ident (.ex 1 .int (.ex 2 .ident
            (.conj (R (sl iSNAP) [v 0, a0, v 1]) (R (sl iORG) [v 2, v 0]))))))], N := [],
    Dl := [(sl iDS, ⟨[], [a0], R (sl iDS) [a0]⟩),
           (sl iNM, ⟨[(10, .ident), (11, .str)], [v 10, v 11], .conj (R (sl iNM) [v 10, v 11]) (ownObj (v 10))⟩),
           (sl iORG, ⟨[(10, .ident)], [a0, v 10], R (sl iORG) [a0, v 10]⟩),
           (sl iROOT, ⟨[(10, .ident), (11, .ident)], [v 10, v 11], .conj (R (sl iROOT) [v 10, v 11]) (ownObj (v 10))⟩),
           (sl iSNAP, ⟨[(10, .ident), (11, .int)], [v 10, a0, v 11], R (sl iSNAP) [v 10, a0, v 11]⟩)]
          ++ delTxgUsed ++ delBlocks frD,
    In := [insTxg, insUsed 0 cntD], Out := [] }

def frR (x : Term) : Formula :=
  .ex 60 .ident (.conj (R (sl iROOT) [a0, v 60])
    (.ex 61 .int (.conj (R (sl iSNAP) [a1, a0, v 61]) (walkAbove false (v 60) (v 61) x 65))))

def cntR (k : Term) : Formula :=
  .disj
    (.ex 60 .ident (.conj (R (sl iROOT) [a0, v 60])
      (.ex 61 .int (.conj (R (sl iSNAP) [a1, a0, v 61])
        (.sum k [(3, .ident)] (cI 1) (walkAbove false (v 60) (v 61) (v 3) 65))))))
    (.conj (.neg (.ex 60 .ident (R (sl iROOT) [a0, v 60]))) (.eq k (cI 0)))

def codeRollback : Code Formula Query :=
  { Asig := [.ident, .ident], W := [sl iROOT, sl iTXG, sl iUSED] ++ blockW, Rd := allRd, Wsig := [],
    β := (0, 0, 0),
    G := [(lNoDataset, R (sl iDS) [a0]), (lNoSnapshot, .ex 0 .int (R (sl iSNAP) [a1, a0, v 0])),
          (lNotLatest, .neg (.ex 0 .int (.ex 1 .ident (.ex 2 .int
            (ands [R (sl iSNAP) [a1, a0, v 0], R (sl iSNAP) [v 1, a0, v 2], .lt (v 0) (v 2)])))))], N := [],
    Dl := [(sl iROOT, ⟨[(0, .ident)], [a0, v 0], R (sl iROOT) [a0, v 0]⟩)] ++ delTxgUsed ++ delBlocks frR,
    In := [insTxg, insUsed 0 cntR, (sl iROOT, ⟨[(0, .ident)], [a0, v 0], R (sl iROOT) [a1, v 0]⟩)],
    Out := [] }

/-- Installs the counting table `CTR(0..N)` (one query, constants `0..N`). -/
def codeCtr : Code Formula Query :=
  { Asig := [], W := [sl iCTR], Rd := [sl iCTR], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(sl iCTR, ⟨[(0, .int)], [v 0], ors ((List.range (Npool.toNat + 1)).map fun i => .eq (v 0) (cI (Int.ofNat i)))⟩)],
    Out := [] }

/-! ## Installation script (one meta-commit, then one invocation of `ctr_init`) -/

def slots : List (Nat × PH) := (List.range 13).map fun i => (sl i, .ph 0 i)

def sealOn (o : Nat) (hs : List Nat) : List MetaOpR := hs.map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.ident], [.ident, .str], [.ident, .ident], [.ident, .ident], [.ident, .ident, .int],
      [.ident, .int], [.ident, .int], [.ident, .int], [.ident, .bool, .ident], [.ident, .str], [.int], [.int],
      [.int]] .frozen),
   .installOpS codeCreate slots, .installOpS codeRename slots, .installOpS codeWrite slots,
   .installOpS codeSnapshot slots, .installOpS codeClone slots, .installOpS codeDestroySnap slots,
   .installOpS codeDestroyDs slots, .installOpS codeRollback slots, .installOpS codeCtr slots]
  ++ sealOn 1 [iDS, iNM, iTXG] ++ sealOn 2 [iNM]
  ++ sealOn 3 [iROOT, iTXG, iUSED, iBIRTH, iLO, iHI, iKID, iDAT]
  ++ sealOn 4 [iSNAP, iNM, iROOT, iTXG] ++ sealOn 5 [iDS, iNM, iORG, iROOT, iTXG]
  ++ sealOn 6 [iSNAP, iNM, iROOT, iTXG, iUSED, iBIRTH, iLO, iHI, iKID, iDAT]
  ++ sealOn 7 [iDS, iNM, iORG, iROOT, iSNAP, iTXG, iUSED, iBIRTH, iLO, iHI, iKID, iDAT]
  ++ sealOn 8 [iROOT, iTXG, iUSED, iBIRTH, iLO, iHI, iKID, iDAT] ++ sealOn 9 [iCTR]
def M0 : List Nat := (List.range 22).map (· + 7)

def pCreate : Nat := 20
def pRename : Nat := 21
def pWrite : Nat := 22
def pSnapshot : Nat := 23
def pClone : Nat := 24
def pDestroySnap : Nat := 25
def pDestroyDs : Nat := 26
def pRollback : Nat := 27
def pCtr : Nat := 28

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def failR : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) :
    ∃ Z, r = .ok (stR r) Z ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR]

def zc (z : Nat) : Nat × List Val → Nat := fun _ => z
/-- Allocator choice for `write`: the block for range `[lo, hi)` gets `base + 2·lo + (hi − lo) − 1`
on this `d = 1` template: `[0,2) ↦ base`, `[0,1) ↦ base + 1`, `[1,2) ↦ base + 1`. -/
def zw (root leaf : Nat) : Nat × List Val → Nat := fun e =>
  if e.2 = [.int 0, .int Msz] then root else leaf

def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σm : St := mstR mc0
def rc := invoke L0E σm pK pCtr [] [] (zc 99)
def σ0 : St := stR rc

/-- The honest witness `W_K` for `write(·, lbn, ·)` on the `d = 1` template. -/
def wpath (lbn : Int) : List (Nat × List Val) := [(0, [.int 0, .int Msz]), (0, [.int lbn, .int (lbn + 1)])]

/-! ## Observers (`V_K = {7..19}`) -/

def VK : List Nat := (List.range 13).map (· + 7)
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

def Hr (i : Nat) : Nat := H true i

/-- `read(x, lbn)` for a dataset head or a snapshot; the zero block is `""`. -/
def Qread : Query := ⟨[(0, .str)], [v 0], readIs true a0 a1 (v 0) 1⟩

/-- `a` is an ancestor of `b` in history: same dataset and not later, or `b`'s dataset descends by
clones from a snapshot of `a`'s dataset taken at or after `a`. Uses `y .. y+8`. -/
def lin (y : Nat) : Formula :=
  .ex y .ident (.ex (y+1) .int (.conj (R (Hr iSNAP) [a0, v y, v (y+1)])
    (.ex (y+2) .ident (.ex (y+3) .int (.conj (R (Hr iSNAP) [a1, v (y+2), v (y+3)])
      (.disj (.conj (.eq (v (y+2)) (v y)) (le (v (y+1)) (v (y+3))))
        (.ex (y+4) .ident (.ex (y+5) .int (ands [R (Hr iSNAP) [v (y+4), v y, v (y+5)], le (v (y+1)) (v (y+5)),
          .disj (R (Hr iORG) [v (y+2), v (y+4)])
            (.ex (y+6) .ident (.conj
              (.tc [(y+7, .ident)] [(y+8, .ident)]
                (.ex (y+9) .ident (.conj (R (Hr iORG) [v (y+7), v (y+9)])
                  (.ex (y+10) .int (R (Hr iSNAP) [v (y+9), v (y+8), v (y+10)]))))
                [v (y+2)] [v (y+6)])
              (R (Hr iORG) [v (y+6), v (y+4)])))])))))))))

/-- `diff(a, b)`: the lbns whose content differs. Same lineage (`lin`): the birth-pruned walk of
`b`'s tree above `txg(a)`, each candidate compared with `a` (O(depth)). Otherwise: full comparison. -/
def Qdiff : Query :=
  ⟨[(0, .int)], [v 0],
    .disj
      (ands [lin 40,
        .ex 1 .ident (.conj (R (Hr iROOT) [a1, v 1])
          (.ex 2 .int (.conj (.ex 3 .ident (R (Hr iSNAP) [a0, v 3, v 2]))
            (.ex 4 .ident (ands [walkAbove true (v 1) (v 2) (v 4) 5, R (Hr iLO) [v 4, v 0],
              .ex 10 .str (.conj (R (Hr iDAT) [v 4, v 10]) (.neg (readIs true a0 (v 0) (v 10) 11)))])))))])
      (ands [.neg (lin 40),
        .ex 1 .ident (.ex 2 .ident (ands [.disj (R (Hr iROOT) [a0, v 1]) (R (Hr iROOT) [a1, v 1]),
          reachAll true (v 1) (v 2) 3, R (Hr iLO) [v 2, v 0], .ex 6 .str (R (Hr iDAT) [v 2, v 6])])),
        .ex 7 .str (.conj (readIs true a0 (v 0) (v 7) 11) (.neg (readIs true a1 (v 0) (v 7) 21)))])⟩

/-- `referenced(x)`: number of distinct blocks reachable from `x`. -/
def Qref : Query :=
  ⟨[(0, .int)], [v 0], .conj (R (Hr iCTR) [v 0])
    (.disj (.ex 2 .ident (.conj (R (Hr iROOT) [a0, v 2]) (.sum (v 0) [(1, .ident)] (cI 1) (reachAll true (v 2) (v 1) 3))))
      (.conj (.neg (.ex 2 .ident (R (Hr iROOT) [a0, v 2]))) (.eq (v 0) (cI 0))))⟩

/-- `unique(x)`: blocks freed by destroying `x` alone (a snapshot: `cntSnap` minus blocks shared with its clones; a dataset head: its
blocks born after its dead-list boundary). -/
def Quniq : Query :=
  ⟨[(0, .int)], [v 0], .conj (R (Hr iCTR) [v 0])
    (.disj (.conj (R (Hr iDS) [a0]) (cntHead true a0 (v 0) 2))
      (.conj (.neg (R (Hr iDS) [a0])) (cntSnap true a0 (v 0) (fun x => notInClone true a0 x 40) 2)))⟩

/-- `used`. -/
def Qused : Query := ⟨[(0, .int)], [v 0], ctrIs true iUSED (v 0) 1⟩
def O13 : List (List (List Val)) := []
/-! ## Representation-level checks (plain Lean functions on the literal user facts; no L₀)

Real heads: `DS` 7, `NM` 8, `ORG` 9, `ROOT` 10, `SNAP` 11, `BIRTH` 12, `LO` 13, `HI` 14, `KID` 15,
`DAT` 16, `TXG` 17, `USED` 18, `CTR` 19. -/

def rowsOf (U : List (Fact Formula Query)) (h : Nat) : List (List Val) :=
  U.filterMap fun f => match f with
    | .user h' vs => if h' = h then some vs else none
    | _ => none
def births (U : List (Fact Formula Query)) : List Nat :=
  (rowsOf U 12).filterMap fun r => match r with | [.id b, _] => some b | _ => none
def kidsOf (U : List (Fact Formula Query)) (x : Nat) : List Nat :=
  (rowsOf U 15).filterMap fun r => match r with | [.id a, _, .id b] => if a = x then some b else none | _ => none
def rootOf (U : List (Fact Formula Query)) (x : Nat) : List Nat :=
  (rowsOf U 10).filterMap fun r => match r with | [.id a, .id b] => if a = x then some b else none | _ => none
/-- Blocks reachable from the roots `rs` (fuel `d + 1 = 2` levels suffice for `d = 1`). -/
def reachS (U : List (Fact Formula Query)) : Nat → List Nat → List Nat
  | 0, xs => xs
  | n + 1, xs => reachS U n (xs ++ (xs.flatMap (kidsOf U)).filter (fun y => decide (y ∉ xs)))
def treeOf (U : List (Fact Formula Query)) (x : Nat) : List Nat := reachS U 2 (rootOf U x)
/-- `read(x, l)` on the representation: the data of the leaf with `LO = l` in `x`'s tree, else `""`. -/
def readSem (U : List (Fact Formula Query)) (x : Nat) (l : Int) : Val :=
  let t := treeOf U x
  match (rowsOf U 16).find? (fun r => match r with
      | [.id y, _] => decide (y ∈ t) && decide ([.id y, .int l] ∈ rowsOf U 13)
      | _ => false) with
  | some [_, d] => d
  | _ => sv ""
/-- C2 (no dangling): every root and every child pointer names an allocated block. -/
def noDangling (U : List (Fact Formula Query)) : Bool :=
  (rowsOf U 10).all (fun r => match r with | [_, .id b] => decide (b ∈ births U) | _ => false) &&
  (rowsOf U 15).all (fun r => match r with | [.id a, _, .id b] => decide (a ∈ births U) && decide (b ∈ births U) | _ => false)
def allRoots (U : List (Fact Formula Query)) : List Nat :=
  (rowsOf U 10).filterMap fun r => match r with | [_, .id b] => some b | _ => none
/-- C3 (no leak) and `used = |⋃ reachable|`: every allocated block is reachable from some head,
snapshot or clone, and the `USED` counter equals the number of allocated blocks. -/
def noLeak (U : List (Fact Formula Query)) : Bool :=
  let reach := reachS U 2 (allRoots U)
  (births U).all (fun b => decide (b ∈ reach)) &&
  (reach.all fun b => decide (b ∈ births U)) &&
  (decide (rowsOf U 18 = [[.int (births U).length]]) || (decide (rowsOf U 18 = []) && decide ((births U).length = 0)))
/-- Blocks referenced by `x` and by no other dataset head, snapshot or clone (A4's `unique`, by
definition, on the representation). -/
def uniqSem (U : List (Fact Formula Query)) (x : Nat) : Nat :=
  let others := (rowsOf U 10).filterMap fun r => match r with | [.id a, .id b] => if a = x then none else some b | _ => none
  let ot := reachS U 2 others
  ((treeOf U x).filter fun b => decide (b ∉ ot)).length
/-- Blocks of `U` that are not in `U'` (freed by the step `U → U'`). -/
def freedBy (U U' : List (Fact Formula Query)) : List Nat := (births U).filter fun b => decide (b ∉ births U')

/-! ## The B4 scenario -/

def pC : Nat := 2

def stOf : Res Formula Query → Option St
  | .ok σ _ _ => some σ
  | _ => none

def r1 := invoke L0E σ0 pC pCreate [sv "fs"] [] (zc 30)
def r2 := invoke L0E (stR r1) pC pWrite [.id 30, .int 0, sv "a"] (wpath 0) (zw 31 32)
def r3 := invoke L0E (stR r2) pC pWrite [.id 30, .int 1, sv "b"] (wpath 1) (zw 33 34)
def r4 := invoke L0E (stR r3) pC pSnapshot [.id 30, sv "old"] [] (zc 35)
def r5 := invoke L0E (stR r4) pC pWrite [.id 30, .int 0, sv "c"] (wpath 0) (zw 36 37)
def σI : St := stR r5

inductive Ev where
  | D | S | W1 | W2
  deriving DecidableEq, Repr

def runEv (σ : St) : Ev → Res Formula Query
  | .D => invoke L0E σ pC pDestroySnap [.id 35] [] (zc 99)
  | .S => invoke L0E σ pC pSnapshot [.id 30, sv "new"] [] (zc 40)
  | .W1 => invoke L0E σ pC pWrite [.id 30, .int 1, sv "d"] (wpath 1) (zw 41 42)
  | .W2 => invoke L0E σ pC pWrite [.id 30, .int 0, sv "e"] (wpath 0) (zw 43 44)

def snapExists (U : List (Fact Formula Query)) (x : Nat) : Bool :=
  (rowsOf U 11).any fun r => match r with | .id a :: _ => decide (a = x) | _ => false

/-- The properties B4 asks of every state, on the representation. `newExp` is `S_new`'s content,
recorded at its creation. -/
def good (σ : St) (newExp : Option (Val × Val)) : Bool :=
  let U := σ.F
  noDangling U && noLeak U &&
  (!(snapExists U 35) || (decide (readSem U 35 0 = sv "a") && decide (readSem U 35 1 = sv "b"))) &&
  (match newExp with
   | none => !(snapExists U 40)
   | some (x, y) => snapExists U 40 && decide (readSem U 40 0 = x) && decide (readSem U 40 1 = y))

/-- Run the events in order. A write may fail only with `NoSpace` (state kept); `D` and `S` must
succeed. Returns the final state, `S_new`'s content, the number of `NoSpace` failures, and whether
every state was good. -/
def runAll : St → Option (Val × Val) → Nat → List Ev → St × Option (Val × Val) × Nat × Bool
  | σ, ne, n, [] => (σ, ne, n, good σ ne)
  | σ, ne, n, e :: es =>
    let ne' := if e = .S then some (readSem σ.F 30 0, readSem σ.F 30 1) else ne
    match runEv σ e with
    | .ok σ' _ _ =>
      let r := runAll σ' ne' n es
      (r.1, r.2.1, r.2.2.1, good σ ne && r.2.2.2)
    | .fail l =>
      if (e = .W1 ∨ e = .W2) ∧ l = lNoSpace then
        let r := runAll σ ne (n + 1) es
        (r.1, r.2.1, r.2.2.1, good σ ne && r.2.2.2)
      else (σ, ne, n, false)
    | _ => (σ, ne, n, false)

/-- The 12 orders: `D` and `S` interleaved, in both relative orders, into `W1 W2`. -/
def orders : List (List Ev) :=
  [[.D, .S, .W1, .W2], [.D, .W1, .S, .W2], [.D, .W1, .W2, .S], [.W1, .D, .S, .W2],
   [.W1, .D, .W2, .S], [.W1, .W2, .D, .S],
   [.S, .D, .W1, .W2], [.S, .W1, .D, .W2], [.S, .W1, .W2, .D], [.W1, .S, .D, .W2],
   [.W1, .S, .W2, .D], [.W1, .W2, .S, .D]]

def results : List (St × Option (Val × Val) × Nat × Bool) := orders.map (runAll σI none 0)

/-! ## Checks (`#guard`) -/

-- the initial state: used = N = 5 (zero free), `S_old` shares 34 with the head and owns 33, 32
#guard obs Qused σI [] = [[.int 5]]
#guard good σI none
#guard treeOf σI.F 35 = [33, 32, 34]
#guard treeOf σI.F 30 = [36, 37, 34]
#guard uniqSem σI.F 35 = 2
#guard obs Quniq σI [.id 35] = [[.int 2]]

-- every order: every state good, `D` and `S` succeed, a failing write fails only with `NoSpace`
#guard results.all (fun r => r.2.2.2)

-- at the end of every order `S_old` is gone, and USED equals the reachable blocks (C3)
#guard results.all (fun r => !(snapExists r.1.F 35) && noLeak r.1.F)

-- `S_new` exists at the end of every order, with the content the head had at its creation; the
-- template's own `read` observer agrees with the representation
#guard results.all (fun r => match r.2.1 with
  | some (x, y) => decide (obs Qread r.1 [.id 40, .int 0] = [[x]]) && decide (obs Qread r.1 [.id 40, .int 1] = [[y]])
  | none => false)

-- exhaustion happens in 10 of the 12 orders: the number of `NoSpace` failures per order (a write
-- after `D` and before `S` frees its own old path, so two orders need no failure)
#guard results.map (fun r => r.2.2.1) = [1, 0, 0, 1, 1, 2, 1, 1, 2, 1, 2, 2]

-- `destroy(S_old)` completes at zero free space (it is first in the first three orders) and frees
-- exactly `S_old`'s own blocks, never 34 (shared with the head and with `S_new`)
#guard (match runEv σI .D with | .ok σ' _ _ => freedBy σI.F σ'.F | _ => []) = [32, 33]
#guard (match runEv σI .S with
  | .ok σ' _ _ => (match runEv σ' .D with | .ok σ'' _ _ => freedBy σ'.F σ''.F | _ => [])
  | _ => []) = [32, 33]
#guard (match runEv σI .W1 with | .fail l => decide (l = lNoSpace) | _ => false)

end Quintessence.Validation.PB4.Run
