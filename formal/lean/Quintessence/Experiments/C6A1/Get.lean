import Quintessence.C6.Cost6
import Quintessence.C6.EvalIx6

/-!
# C6-A1: the whole lazy `get(k)` at snapshot `p`, over two sorted runs, as **one L₆ query**

Status. **`#eval` only, not machine-checked.** Answers (of `getNumQ`, `getQ` without its
encode step; see the results note) by `Quintessence.C6.Ix.evalQIx6`
([MC-C6] `evalQIx6_eq_evalQ6`: the same answers as `evalQ6`). **No E₆ cost is computed for this
query**: `costQU6` evaluates sub-formulas with the unguarded `evalD6` over the whole local domain,
which holds the 256 `Byte` keys, and the query nests five transitive closures; the E₆ figures are
taken per component in `Encode.lean`, `MemTomb.lean` and `RunFold.lean`, and composed by the
conjunction and LET rows in RESULT.md §3 [IA]. This file checks that the components, written as
one formula, give RocksDB's answers.

**Runs.** Run `.id 1` is the memtable (newest), run `.id 2` an SST run; `RunTop`, `RunSucc`
order them newest first. Point entries per run: `RunFold.lean`'s structure (search tree with one
entry per leaf over `code(k, s) = 10·k + 9 − s`, `ENext`, decoded integers). Range tombstones:
* memtable: `MemTomb.lean`'s seq-descending chain (lazy `delete_range` = one head splice);
* SST run: fragments (built at flush/compaction), as one tree: the root's children are the
  fragments (key intervals `[KLo, KHi)` partitioning the key line), each fragment's children are
  its seqs as leaves with **seq** intervals `[s_j, s_{j−1})` (newest first, `s_{−1} = ∞`), and a
  last leaf `[0, s_last)` for seq 0 = none. The descent picks the fragment holding `k` and in it
  the newest seq `≤ p`: O(log F_run + log seqs) (the binary searches of R_rocks).

**The query** (`$0` = k, `$1` = p), program text of RESULT.md §2.3:
```
[SUM := Σ_{r,c,n}[n : Run(r) ∧ EOp(c,n) ∧ probed(r) ∧ inRun(r,c)]]
[CNT := Σ_{r,c,n}[1 : …same…]]
[NB  := Σ_{r,c,n}[n : Run(r) ∧ EPut(c,n) ∧ probed(r) ∧ inRun(r,c)]]
[PB  := Σ_{r,c,n}[1 : …same…]]
[Y := CAT_{i,s; key i}[s : (0 < CNT ∧ ⋁_{j<8} (i = j ∧ Byte(((NB + SUM) mod 2⁶⁴ div 256ʲ) mod 256, s)))
                          ∨ (CNT = 0 ∧ i = 0 ∧ ∃r c n. Run(r) ∧ EVal(c,s) ∧ EPut(c,n) ∧ probed(r) ∧ inRun(r,c))]]
0 < CNT + PB.   output Y
```
with `probed(r)`: `r` is the newest run, or reached from it along `RunSucc` through runs with
**no base** for `(k, p)` (row (TC)(ii); SPEC §4.8's stopping rule); `inRun(r, c)`: `c` is the
start entry of run `r` (newest entry of `k` with seq `≤ p` and `> ts_r`) or reached from it by the
operand walk (`RunFold.lean`), `ts_r` the run's newest covering tombstone `≤ p`; a run has a base
iff `ts_r > 0` or its walk reaches a non-operand entry. The conjuncts are in **evaluation order**
(guards first); the cost order puts `probed(r) ∧ inRun(r, c)` first (RESULT.md §3).

Heads: `70 RunTop(r)`, `71 RunSucc(r, r′)`, `72 IsMem(r)`, `73 IsSst(r)`, `74 Run(r)`; `79
EVal(c, v)`; `80`–`89` as `RunFold.lean` (with the run id in `Root`); `91 Byte`;
`100`–`103` as `MemTomb.lean`; `110 TRoot(r, x)`, `111 TChild(x, y)`, `112 KLo`, `113 KHi`,
`114 SLo`, `115 SHi`, `116 TLeaf(y, s)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1.Get

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params AVal)
open Quintessence.C6

def v (x : Nat) : Term6 := .var x
def a (i : Nat) : Term6 := .arg i
def ci (z : Int) : Term6 := .const (.int z)
def R (h : Nat) (ts : List Term6) : Formula6 := .rel (.pre h) ts
def le (x y : Term6) : Formula6 := .disj (.lt x y) (.eq x y)
def tt : Formula6 := .eq (ci 0) (ci 0)
def cj : List Formula6 → Formula6
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (cj ψs)
def ex (x : Nat) (s : Srt) (φ : Formula6) : Formula6 := .ex x s φ

def INF : Int := 99
def W : Int := 18446744073709551616
def code (k s : Int) : Int := 10 * k + 9 - s
/-- `tgt = code($0, $1)`. -/
def tgt : Term6 := .sub (.add (.mul (a 0) (ci 10)) (ci 9)) (a 1)

/-! ## Instances -/

/-- A point entry: key, seq, kind (`0` Put, `1` Merge, `2` Delete), decoded integer, stored
bytes. -/
structure Ent where
  k : Int
  s : Int
  kind : Nat
  n : Int
  val : Str

/-- A run: id, entries, and either memtable tombstones `(seq, b, e)` (newest first) or SST
fragments `(lo, hi, seqs newest first)` partitioning `[0, INF)`. -/
structure Run where
  id : Nat
  ents : List Ent
  mem : Bool
  mt : List (Int × Int × Int)
  frags : List (Int × Int × List Int)

def chunk3 : List α → List (List α)
  | x :: y :: z :: rest => [x, y, z] :: chunk3 rest
  | [] => []
  | l => [l]
termination_by l => l.length

/-- Inner levels of a balanced tree of fanout ≤ 3 over `cur` (`(id, lo, hi)`, in order), level
ids `o + 100·L + j`: the `Child`, `NLo`, `NHi` facts and the root id. -/
def levelsUp (o : Nat) : Nat → Nat → List (Nat × Int × Int) →
    List (List Val) × List (List Val) × List (List Val) × Nat
  | 0, _, cur => ([], [], [], (cur.headD (0, 0, 0)).1)
  | fuel + 1, L, cur =>
    if cur.length ≤ 1 then ([], [], [], (cur.headD (0, 0, 0)).1) else
    let groups := (chunk3 cur).zipIdx
    let nodes : List (Nat × Int × Int) := groups.map (fun g =>
      (o + 100 * L + g.2, (g.1.headD (0, 0, 0)).2.1, (g.1.getLastD (0, 0, 0)).2.2))
    let child := groups.flatMap (fun g => g.1.map (fun c => [Val.id (o + 100 * L + g.2), .id c.1]))
    let r := levelsUp o fuel (L + 1) nodes
    (child ++ r.1, nodes.map (fun n => [Val.id n.1, .int n.2.1]) ++ r.2.1,
      nodes.map (fun n => [Val.id n.1, .int n.2.2]) ++ r.2.2.1, r.2.2.2)

/-- Facts of one run (node ids offset by `1000·id`). -/
def runFacts (ru : Run) : Ref → List (List Val) := fun r =>
  let o := 1000 * ru.id
  let srt := (ru.ents.map (fun e => (code e.k e.s, e))).mergeSort (fun p q => p.1 ≤ q.1)
  let codes := srt.map Prod.fst
  let leaves : List (Nat × Int × Int × Option Int) :=
    (List.range (codes.length + 1)).map (fun i =>
      let lo := if i = 0 then 0 else codes.getD (i - 1) 0 + 1
      let hi := if i < codes.length then codes.getD i 0 + 1 else INF
      (o + 100 + i, lo, hi, if i < codes.length then some (codes.getD i 0) else none))
  let up := levelsUp o 10 2 (leaves.map (fun l => (l.1, l.2.1, l.2.2.1)))
  let mt := ru.mt ++ [(0, 0, INF)]
  let fr := ru.frags.zipIdx
  match r with
  | .pre 74 => [[.id ru.id]]
  | .pre 72 => if ru.mem then [[.id ru.id]] else []
  | .pre 73 => if ru.mem then [] else [[.id ru.id]]
  | .pre 79 => (srt.filter (fun p => p.2.kind = 0)).map (fun p => [.int p.1, .str p.2.val])
  | .pre 80 => [[.id ru.id, .id up.2.2.2]]
  | .pre 81 => up.1
  | .pre 82 => up.2.1 ++ leaves.map (fun l => [.id l.1, .int l.2.1])
  | .pre 83 => up.2.2.1 ++ leaves.map (fun l => [.id l.1, .int l.2.2.1])
  | .pre 84 => leaves.filterMap (fun l => l.2.2.2.map (fun c => [.id l.1, .int c]))
  | .pre 85 => (List.range (codes.length - 1)).map (fun i => [.int (codes.getD i 0), .int (codes.getD (i + 1) 0)])
  | .pre 86 => srt.map (fun p => [.int p.1, .int p.2.k])
  | .pre 87 => srt.map (fun p => [.int p.1, .int p.2.s])
  | .pre 88 => (srt.filter (fun p => p.2.kind = 1)).map (fun p => [.int p.1, .int p.2.n])
  | .pre 89 => (srt.filter (fun p => p.2.kind = 0)).map (fun p => [.int p.1, .int p.2.n])
  | .pre 100 => if ru.mem then (match mt.head? with | some t => [[.id ru.id, .int t.1]] | none => []) else []
  | .pre 101 => if ru.mem then (List.range (mt.length - 1)).map (fun i =>
      [.int (mt.getD i (0, 0, 0)).1, .int (mt.getD (i + 1) (0, 0, 0)).1]) else []
  | .pre 102 => if ru.mem then mt.map (fun t => [.int t.1, .int t.2.1]) else []
  | .pre 103 => if ru.mem then mt.map (fun t => [.int t.1, .int t.2.2]) else []
  | .pre 110 => if ru.mem then [] else [[.id ru.id, .id (o + 500)]]
  | .pre 111 => fr.map (fun f => [.id (o + 500), .id (o + 510 + f.2)]) ++
      fr.flatMap (fun f => let ss := f.1.2.2 ++ [0]
        (List.range ss.length).map (fun i => [.id (o + 510 + f.2), .id (o + 600 + 10 * f.2 + i)]))
  | .pre 112 => fr.map (fun f => [.id (o + 510 + f.2), .int f.1.1])
  | .pre 113 => fr.map (fun f => [.id (o + 510 + f.2), .int f.1.2.1])
  | .pre 114 => fr.flatMap (fun f => let ss := f.1.2.2 ++ [0]
        (List.range ss.length).map (fun i => [.id (o + 600 + 10 * f.2 + i), .int (ss.getD i 0)]))
  | .pre 115 => fr.flatMap (fun f => let ss := f.1.2.2 ++ [0]
        (List.range ss.length).map (fun i =>
          [.id (o + 600 + 10 * f.2 + i), .int (if i = 0 then INF else ss.getD (i - 1) 0)]))
  | .pre 116 => fr.flatMap (fun f => let ss := f.1.2.2 ++ [0]
        (List.range ss.length).map (fun i => [.id (o + 600 + 10 * f.2 + i), .int (ss.getD i 0)]))
  | _ => []

def byteRows : List (List Val) :=
  (List.range 256).map (fun j => [.int (Int.ofNat j), .str [UInt8.ofNat j]])

/-- Two runs, `m` (memtable, newest) and `s` (SST). -/
def mk (m s : Run) : Struct := fun r =>
  match r with
  | .pre 70 => [[.id m.id]]
  | .pre 71 => [[.id m.id, .id s.id]]
  | .pre 91 => byteRows
  | _ => runFacts m r ++ runFacts s r

/-- `enc n` as a `Str` (8-byte little-endian). -/
def encS (n : Int) : Str := (List.range 8).map (fun i => UInt8.ofNat ((n % W).toNat / 256 ^ i % 256))

def put (k s n : Int) : Ent := ⟨k, s, 0, n, encS n⟩
def mrg (k s n : Int) : Ent := ⟨k, s, 1, n, encS n⟩

/-- Scenario 1 (lazy range deletion): SST: key 2 `Put enc(10)` seq 1, operands 1 (seq 2) and 2
(seq 3); key 3 `Put "zz"` (malformed: decodes to 0) seq 1. Memtable: `delete_range [2, 3)` at
seq 4, `merge(2, enc 7)` seq 5, `merge(3, enc 1)` seq 6. -/
def sst1 : Run := ⟨2, [put 2 1 10, mrg 2 2 1, mrg 2 3 2, ⟨3, 1, 0, 0, [122, 122]⟩], false, [], [(0, INF, [])]⟩
def mem1 : Run := ⟨1, [mrg 2 5 7, mrg 3 6 1], true, [(4, 2, 3)], []⟩

/-- Scenario 2 (tombstone in the SST run, wrap-around): SST: key 2 `Put enc(7)` seq 1, a range
tombstone `[5, 8)` at seq 2 (fragments `[0,5)`, `[5,8) {2}`, `[8,∞)`), key 6 `Put enc(9)` seq 1.
Memtable: `merge(2, enc(2⁶⁴ − 1))` seq 3, `merge(6, enc 4)` seq 4. -/
def sst2 : Run := ⟨2, [put 2 1 7, put 6 1 9], false, [], [(0, 5, []), (5, 8, [2]), (8, INF, [])]⟩
def mem2 : Run := ⟨1, [mrg 2 3 (W - 1), mrg 6 4 4], true, [], []⟩

/-! ## The query -/

/-- Memtable tombstone of run `r` (variable `rv`) into `ts` (variable `tv`); internal 60–69. -/
def cov (t : Nat) : Formula6 :=
  cj [le (v t) (a 1), ex 63 .int (cj [R 102 [v t, v 63], le (v 63) (a 0)]),
    ex 64 .int (cj [R 103 [v t, v 64], .lt (a 0) (v 64)])]

def memTomb (rv tv : Nat) : Formula6 :=
  ex 60 .int (cj [R 100 [v rv, v 60],
    .disj (.eq (v tv) (v 60)) (.tc [(61, .int)] [(62, .int)] (cj [R 101 [v 61, v 62], .neg (cov 61)]) [v 60] [v tv]),
    cov tv])

/-- SST tombstone of run `r` into `ts`; internal 65–69, 75–78. -/
def sstTomb (rv tv : Nat) : Formula6 :=
  ex 65 .ident (cj [R 110 [v rv, v 65], ex 66 .ident (cj [
    .tc [(67, .ident)] [(68, .ident)]
      (cj [R 111 [v 67, v 68],
        .disj (cj [ex 75 .int (cj [R 112 [v 68, v 75], le (v 75) (a 0)]), ex 76 .int (cj [R 113 [v 68, v 76], .lt (a 0) (v 76)])])
              (cj [ex 77 .int (cj [R 114 [v 68, v 77], le (v 77) (a 1)]), ex 78 .int (cj [R 115 [v 68, v 78], .lt (a 1) (v 78)])])])
      [v 65] [v 66],
    R 116 [v 66, v tv]])])

def tomb (rv tv : Nat) : Formula6 :=
  .disj (cj [R 72 [v rv], memTomb rv tv]) (cj [R 73 [v rv], sstTomb rv tv])

/-- Start entry `c₀` (variable `cv`) of run `rv` above `ts` (`tv`); internal 50s avoided: 51–58. -/
def start (rv tv cv : Nat) : Formula6 :=
  cj [ex 51 .ident (cj [ex 52 .ident (cj [R 80 [v rv, v 52],
        .tc [(53, .ident)] [(54, .ident)]
          (cj [R 81 [v 53, v 54], ex 55 .int (cj [R 82 [v 54, v 55], le (v 55) tgt]),
            ex 56 .int (cj [R 83 [v 54, v 56], .lt tgt (v 56)])])
          [v 52] [v 51]]), R 84 [v 51, v cv]]),
    R 86 [v cv, a 0], ex 57 .int (cj [R 87 [v cv, v 57], .lt (v tv) (v 57)])]

/-- Operand walk from `c₀` (`c0v`) to `c` (`cv`), above `ts` (`tv`); internal 30–33. -/
def walk (tv c0v cv : Nat) : Formula6 :=
  .tc [(30, .int)] [(31, .int)]
    (cj [R 85 [v 30, v 31], ex 32 .int (R 88 [v 30, v 32]), R 86 [v 31, a 0],
      ex 33 .int (cj [R 87 [v 31, v 33], .lt (v tv) (v 33)])])
    [v c0v] [v cv]

/-- `c` (`cv`) is reached in run `rv` above `ts` (`tv`); internal 34. -/
def inRunTs (rv tv cv : Nat) : Formula6 :=
  ex 34 .int (cj [start rv tv 34, .disj (.eq (v cv) (v 34)) (walk tv 34 cv)])

/-- internal 35. -/
def inRun (rv cv : Nat) : Formula6 := ex 35 .int (cj [tomb rv 35, inRunTs rv 35 cv])

/-- Run `rv` has a base for `(k, p)`; internal 36–38. -/
def hasBase (rv : Nat) : Formula6 :=
  ex 36 .int (cj [tomb rv 36, .disj (.lt (ci 0) (v 36))
    (ex 37 .int (cj [inRunTs rv 36 37, .neg (ex 38 .int (R 88 [v 37, v 38]))]))])

/-- internal 25–27. -/
def probed (rv : Nat) : Formula6 :=
  ex 25 .ident (cj [R 70 [v 25], .disj (.eq (v rv) (v 25))
    (.tc [(26, .ident)] [(27, .ident)] (cj [R 71 [v 26, v 27], .neg (hasBase 26)]) [v 25] [v rv])])

def bodyOp : Formula6 := cj [R 74 [v 1], R 88 [v 2, v 3], probed 1, inRun 1 2]
def bodyPut : Formula6 := cj [R 74 [v 1], R 89 [v 2, v 3], probed 1, inRun 1 2]

def digit (j : Nat) : Term6 :=
  .mod (.div (.mod (.add (v 42) (v 40)) (ci W)) (ci ((256 : Int) ^ j))) (ci 256)

def pos (j : Nat) : Formula6 := .conj (.eq (v 4) (ci (Int.ofNat j))) (R 91 [digit j, v 5])

def encBody : Formula6 := (List.range 7).foldr (fun j acc => .disj (pos j) acc) (pos 7)

def catBody : Formula6 :=
  .disj (cj [.lt (ci 0) (v 41), encBody])
    (cj [.eq (v 41) (ci 0), .eq (v 4) (ci 0),
      ex 1 .ident (ex 2 .int (ex 3 .int (cj [R 74 [v 1], R 79 [v 2, v 5], R 89 [v 2, v 3], probed 1, inRun 1 2])))])

def getQ : Query6 :=
  ⟨[], [v 50],
    .letSum 40 [(1, .ident), (2, .int), (3, .int)] (v 3) bodyOp
      (.letSum 41 [(1, .ident), (2, .int), (3, .int)] (ci 1) bodyOp
        (.letSum 42 [(1, .ident), (2, .int), (3, .int)] (v 3) bodyPut
          (.letSum 43 [(1, .ident), (2, .int), (3, .int)] (ci 1) bodyPut
            (.letCat 50 [(4, .int), (5, .str)] (v 4) (v 5) catBody
              (.lt (ci 0) (.add (v 41) (v 43)))))))⟩

/-- `getQ` without its encode step: the same four lets, the stored-value disjunct of the CAT
alone, and output `(SUM, CNT, NB, PB, Y)`. It mentions no `Byte` atom, so its local domain does
not hold the 256 byte keys; this is what the answers below are computed on (RESULT.md §6). -/
def baseBody : Formula6 :=
  cj [.eq (v 41) (ci 0), .eq (v 4) (ci 0),
    ex 1 .ident (ex 2 .int (ex 3 .int (cj [R 74 [v 1], R 79 [v 2, v 5], R 89 [v 2, v 3], probed 1, inRun 1 2])))]

def getNumQ : Query6 :=
  ⟨[], [v 40, v 41, v 42, v 43, v 50],
    .letSum 40 [(1, .ident), (2, .int), (3, .int)] (v 3) bodyOp
      (.letSum 41 [(1, .ident), (2, .int), (3, .int)] (ci 1) bodyOp
        (.letSum 42 [(1, .ident), (2, .int), (3, .int)] (v 3) bodyPut
          (.letSum 43 [(1, .ident), (2, .int), (3, .int)] (ci 1) bodyPut
            (.letCat 50 [(4, .int), (5, .str)] (v 4) (v 5) baseBody
              (.lt (ci 0) (.add (v 41) (v 43)))))))⟩

def P (k p : Int) : Params := ⟨[.atom (.int k), .atom (.int p)], [], [], .prin 0, none⟩

/-! ## Results (`#eval`, not machine-checked)

**What is evaluated.** `getNumQ` (output `(SUM, CNT, NB, PB, Y)`), not `getQ`. Two runs of an
earlier version of this file, evaluating `getQ` itself, were stopped by me at 647 s (nine
`#eval`s) and 621 s (**one** `#eval`), peaks 313 MB and 312 MB (time, not memory), with nothing
printed: `evalQIx6` scans the whole sort domain at every guarded quantifier and every
closure's memo table, and `getQ`'s `Byte` atom puts the 256 byte keys into the integer domain.
`getQ`'s answer is then fixed by `getNumQ`'s [IA]: if `CNT > 0` it is
`enc((NB + SUM) mod 2⁶⁴)`, which is `Encode.lean`'s CAT body with `$0 + SUM` replaced by
`NB + SUM` (evaluated there, including the wrap) and [MC] `Fold.digits_eq_enc`/`term_digit`;
if `CNT = 0` it is `Y`; if `CNT + PB = 0`, no answer.

Expected (the read function of SPEC §3.1 by hand; `Fold.walk_runs` [MC] in general), as
`(SUM, CNT, NB, PB, Y)` ⇒ `get`:
* Scenario 1, key 2: `p = 9` → `(7, 1, 0, 0, "")` ⇒ `enc 7` (the memtable tombstone at seq 4 is
  the base; the SST run is **not probed**); `p = 4` → no row (tombstone base, no operand: no
  answer); `p = 3` → `(3, 2, 10, 1, "")` ⇒ `enc 13` (tombstone newer than `p`; base `Put 10` in
  the SST run, operands 1, 2); `p = 2` → `(1, 1, 10, 1, "")` ⇒ `enc 11`; `p = 1` →
  `(0, 0, 10, 1, enc 10)` ⇒ `enc 10` as stored.
* Scenario 1, key 3: `p = 9` → `(1, 1, 0, 1, "")` ⇒ `enc 1` (malformed base `"zz"` counts 0);
  `p = 5` → `(0, 0, 0, 1, "zz")` ⇒ `"zz"` as stored.
* Scenario 2, key 2: `p = 9` → `(2⁶⁴ − 1, 1, 7, 1, "")` ⇒ `enc 6` (wraps); key 6: `p = 9` →
  `(4, 1, 0, 0, "")` ⇒ `enc 4` (the SST fragment `[5, 8)` has its tombstone at seq 2 > the `Put`
  at seq 1); `p = 1` → `(0, 0, 9, 1, enc 9)` ⇒ `enc 9` (tombstone newer than `p`). -/

#eval (Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 2 9), Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 2 4),
  Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 2 3))
#eval (Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 2 2), Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 2 1))
#eval (Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 3 9), Ix.evalQIx6 id getNumQ (mk mem1 sst1) (P 3 5))
#eval (Ix.evalQIx6 id getNumQ (mk mem2 sst2) (P 2 9), Ix.evalQIx6 id getNumQ (mk mem2 sst2) (P 6 9),
  Ix.evalQIx6 id getNumQ (mk mem2 sst2) (P 6 1))

end Quintessence.Experiments.C6A1.Get
