import Quintessence.C6.Cost6
import Quintessence.C6.EvalIx6

/-!
# C6-A1: one sorted run's part of the lazy `get` — the start entry and the operand fold — in L₆

Status. **`#eval` only, not machine-checked** (answers by `Quintessence.C6.Ix.evalQIx6`,
[MC-C6] equal to `evalQ6`; E₆ costs by `Quintessence.C6.costQU6`). Nothing is installed or
invoked. One run, one family, `Int` keys (FS-1.3's `<` on `Str` gives the same formulas).

**Run structure** (built at flush/compaction for an SST run; maintained by the `put`/`merge`
path witness for the memtable, as in the original template, RK RESULT §2.1). The run's internal
entries in the order `(k asc, seq desc)`, written as the integer `code(k, s) = 20·k + 19 − s`
(seqs `≤ 19` in this toy). A search tree whose **leaf `i` holds exactly entry `i`** and owns the
code interval `[code_{i−1} + 1, code_i + 1)` (a last leaf `[code_last + 1, ∞)` holds none); the
inner nodes own the union of their children's intervals; balanced, fanout ≤ 3. So the descent to the leaf
holding `tgt = code(k, p)` reaches the **least code ≥ tgt**: the newest entry with seq `≤ p` if
it is of key `k`. Entries carry their decoded integer (`EOp` for a `Merge` operand, `EPut` for a
`Put` base: both decoded by the writing operation under a byte witness, without reading any
other entry), and `ENext` links consecutive entries of the run.

**Queries.**
* `startQ` (`$0` run, `$1` k, `$2` p, `$3` ts): the start entry `c₀`: descend (row (TC)(ii),
  ground start) to the leaf whose interval holds `tgt`, its entry, if of key `k` and with
  `seq > ts` (`ts` = the run's newest covering tombstone seq `≤ p`, `MemTomb.lean` for a
  memtable, X-ORD `C5Get.lean` for an SST run; 0 if none).
* `foldQ` (`$4` = `c₀`): walk from `c₀` along `ENext` while the current entry is a `Merge`
  operand and the next is of key `k` with `seq > ts` (the stop is in the edge: row (TC)(ii)
  charges the reached entries: the operands above the base, plus the base). Three LET-Σs:
  `SUM = Σ` decoded operands, `CNT` = their number, `NB` = the decoded `Put` base (0 if none).

In the full `get` these are one formula: `∃c₀ (start(c₀) ∧ (c = c₀ ∨ walk(c₀, c)))` under each
LET-Σ; FS-12.7's conjunction row charges `E(start) + Σ_{c₀} E(walk)`, the sum of the two costs
below [IA].

Heads (numbers arbitrary; node ids are `Ident`s): `80 Root(r, x)`, `81 Child(x, y)`,
`82 NLo(y, a)`, `83 NHi(y, b)`, `84 LeafE(y, c)`, `85 ENext(c, c′)`, `86 EKey(c, k)`,
`87 ESeq(c, s)`, `88 EOp(c, n)`, `89 EPut(c, n)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1.RunFold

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

def INF : Int := 99

def code (k s : Int) : Int := 20 * k + 19 - s

/-- An entry: key, seq, kind (`0` Put, `1` Merge, `2` Delete), decoded integer. -/
structure Ent where
  k : Int
  s : Int
  kind : Nat
  n : Int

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

/-- Build one run (id `.id 1`) from its entries (any order). -/
def mk (es : List Ent) : Struct :=
  let srt := (es.map (fun e => (code e.k e.s, e))).mergeSort (fun p q => p.1 ≤ q.1)
  let codes := srt.map Prod.fst
  -- leaves: (leaf id, lo, hi, entry code option)
  let leaves : List (Nat × Int × Int × Option Int) :=
    (List.range (codes.length + 1)).map (fun i =>
      let lo := if i = 0 then 0 else codes.getD (i - 1) 0 + 1
      let hi := if i < codes.length then codes.getD i 0 + 1 else INF
      (100 + i, lo, hi, if i < codes.length then some (codes.getD i 0) else none))
  let up := levelsUp 0 10 2 (leaves.map (fun l => (l.1, l.2.1, l.2.2.1)))
  fun r => match r with
  | .pre 80 => [[.id 1, .id up.2.2.2]]
  | .pre 81 => up.1
  | .pre 82 => up.2.1 ++ leaves.map (fun l => [.id l.1, .int l.2.1])
  | .pre 83 => up.2.2.1 ++ leaves.map (fun l => [.id l.1, .int l.2.2.1])
  | .pre 84 => leaves.filterMap (fun l => l.2.2.2.map (fun c => [.id l.1, .int c]))
  | .pre 85 => (List.range (codes.length - 1)).map (fun i => [.int (codes.getD i 0), .int (codes.getD (i + 1) 0)])
  | .pre 86 => srt.map (fun p => [.int p.1, .int p.2.k])
  | .pre 87 => srt.map (fun p => [.int p.1, .int p.2.s])
  | .pre 88 => (srt.filter (fun p => p.2.kind = 1)).map (fun p => [.int p.1, .int p.2.n])
  | .pre 89 => (srt.filter (fun p => p.2.kind = 0)).map (fun p => [.int p.1, .int p.2.n])
  | _ => []

/-- `$0` run, `$1` k, `$2` p, `$3` ts, `$4` c₀. -/
def P (k p ts c0 : Int) : Params :=
  ⟨[.atom (.id 1), .atom (.int k), .atom (.int p), .atom (.int ts), .atom (.int c0)], [], [], .prin 0, none⟩

/-- `tgt = code($1, $2)`: a computed term, used only in comparisons (Δ9). -/
def tgt : Term6 := .sub (.add (.mul (a 1) (ci 20)) (ci 19)) (a 2)

def descend : Formula6 :=
  .tc [(6, .ident)] [(7, .ident)]
    (cj [R 81 [v 6, v 7], .ex 8 .int (cj [R 82 [v 7, v 8], le (v 8) tgt]),
      .ex 9 .int (cj [R 83 [v 7, v 9], .lt tgt (v 9)])])
    [v 5] [v 10]

def startQ : Query6 :=
  ⟨[(0, .int)], [v 0],
    cj [.ex 10 .ident (cj [.ex 5 .ident (cj [R 80 [a 0, v 5], descend]), R 84 [v 10, v 0]]),
      R 86 [v 0, a 1], .ex 11 .int (cj [R 87 [v 0, v 11], .lt (a 3) (v 11)])]⟩

/-- The operand walk from `$4`: continue from an operand to the next entry if it is of key `k`
with seq `> ts`. -/
def walk (c : Nat) : Formula6 :=
  .tc [(20, .int)] [(21, .int)]
    (cj [R 85 [v 20, v 21], .ex 22 .int (R 88 [v 20, v 22]), R 86 [v 21, a 1],
      .ex 23 .int (cj [R 87 [v 21, v 23], .lt (a 3) (v 23)])])
    [a 4] [v c]

def inW (c : Nat) : Formula6 := .disj (.eq (v c) (a 4)) (walk c)

def foldQ : Query6 :=
  ⟨[], [v 40, v 41, v 42],
    .letSum 40 [(1, .int), (2, .int)] (v 2) (cj [inW 1, R 88 [v 1, v 2]])
      (.letSum 41 [(1, .int), (2, .int)] (ci 1) (cj [inW 1, R 88 [v 1, v 2]])
        (.letSum 42 [(1, .int), (2, .int)] (v 2) (cj [inW 1, R 89 [v 1, v 2]]) tt))⟩

/-! ## Instances (hot key `k = 2`, snapshot `p = 5`)

* `Ops m`: key 2 has a `Put` base (seq 1, value 10) and `m` operands at seqs `2 … 1 + m`
  (values `1 … m`), all `≤ p` when `m ≤ 4`, plus 3 versions **newer than `p`** (seqs 6, 7, 8,
  operands of value 100), and keys 1 and 3 one `Put` each.
* `Newer j`: 2 operands above the base and `j` newer versions (seqs `6 … 5 + j`). With
  `j` = 0, 4, 7 the run has 5, 9, 12 entries, so 6, 10, 13 leaves and 2, 3, 3 inner levels. -/

def side : List Ent := [⟨1, 9, 0, 7⟩, ⟨3, 9, 0, 8⟩]

def Ops (m : Nat) : List Ent :=
  side ++ [⟨2, 1, 0, 10⟩] ++ (List.range m).map (fun i => ⟨2, 2 + Int.ofNat i, 1, 1 + Int.ofNat i⟩) ++
    [⟨2, 6, 1, 100⟩, ⟨2, 7, 1, 100⟩, ⟨2, 8, 1, 100⟩]

def Newer (j : Nat) : List Ent :=
  side ++ [⟨2, 1, 0, 10⟩, ⟨2, 2, 1, 1⟩, ⟨2, 3, 1, 2⟩] ++
    (List.range j).map (fun i => ⟨2, 6 + Int.ofNat i, 1, 100⟩)

/-! ## Results (`#eval`, not machine-checked)

Expected: `startQ` on `Ops m` at `(k, p, ts) = (2, 5, 0)`: `code(2, min(5, 1 + m))`, e.g.
`Ops 2` → `code(2, 3) = 56`; with `ts = 4` on `Ops 4` (a covering tombstone at seq 4 in this
run) → `code(2, 5) = 54`; `Newer 4` → `56`. `foldQ` from that start: `Ops 2` → `(3, 2, 10)` (SUM 1 + 2, two
operands, base 10, so `get` = `enc(13)`); `Ops 4` → `(10, 4, 10)`; `Ops 4` with `ts = 3` →
`(7, 2, 0)` (the operands at seqs 5 and 4, values 4 and 3, lie above the tombstone; no base: `enc(7)`). -/

#eval (Ix.evalQIx6 id startQ (mk (Ops 2)) (P 2 5 0 0), Ix.evalQIx6 id startQ (mk (Ops 4)) (P 2 5 0 0),
  Ix.evalQIx6 id startQ (mk (Ops 4)) (P 2 5 4 0), Ix.evalQIx6 id startQ (mk (Newer 4)) (P 2 5 0 0))
#eval (Ix.evalQIx6 id foldQ (mk (Ops 2)) (P 2 5 0 (code 2 3)), Ix.evalQIx6 id foldQ (mk (Ops 4)) (P 2 5 0 (code 2 5)),
  Ix.evalQIx6 id foldQ (mk (Ops 4)) (P 2 5 3 (code 2 5)))

/- `startQ` cost on `Newer 0, 4, 7` (more versions newer than `p`; 2, 3, 3 inner levels). -/
#eval (costQU6 64 id startQ (mk (Newer 0)) (P 2 5 0 0), costQU6 64 id startQ (mk (Newer 4)) (P 2 5 0 0),
  costQU6 64 id startQ (mk (Newer 7)) (P 2 5 0 0))
/- `foldQ` cost on `Ops 1, 2, 4` (grows with the operands above the base: `ops(k)`). The same
query on `Newer 0, 4, 7` is in `RunFoldB.lean` (split for time: this file alone ran 616 s with
both and was stopped by me, peak 310 MB). -/
#eval (costQU6 64 id foldQ (mk (Ops 1)) (P 2 5 0 (code 2 2)), costQU6 64 id foldQ (mk (Ops 2)) (P 2 5 0 (code 2 3)),
  costQU6 64 id foldQ (mk (Ops 4)) (P 2 5 0 (code 2 5)))

end Quintessence.Experiments.C6A1.RunFold
