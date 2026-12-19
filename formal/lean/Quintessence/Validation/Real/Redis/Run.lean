import Quintessence.C5.Cost5

/-!
# Real-structure test R-3 (Redis): observers written in L₅, evaluated and costed by the C-5 machine

Status. Kernel-checked (`decide +kernel`): `zscore_kernel` only. Everything else here is
**`#eval` only, not machine-checked**: `Quintessence.C5.evalQ` (answers) and the E₅ query cost
`Quintessence.C5.costQU5` (C-5.6 §1.0F row F-31; the model's `costQU5` charges output terms under
the let-prefix extension, as its docstring states). Nothing is installed or invoked: this checks
observers **as written in L₅**, not A0–A6 of the template. Expected outputs are written next to
each `#eval` and were observed on 2026-12-18.

Heads (numbers arbitrary) of the template `K_redis` (RESULT §2), for one sorted-set key:
* `60 Z(k, m, tag, z)` member scores (`tag = 0`: finite);
* `61 In(k, m, x)` the leaf node holding member `m`;
* `62 Child(k, p, c)` tree edges; `63 Off(k, p, c, o)`: the number of elements under the
  children of `p` that precede `c`; `64 LOff(k, m, o)`: the number of elements before `m` in its
  leaf; `65 Cnt(k, x, n)`: elements under node `x`;
* `66 Pos(k, i)` for `0 ≤ i < card(k)`: puts every rank into the local domain `D`;
* `67 Succ(k, m, m′)`; `68 Root(k, x)`;
* `70 Now(t, t₁, t₀)`, `71 Exp(k, e, e₁, e₀)`, `72 Ty(k, type)` (split time, PREDICTION P2).

Queries:
* `zrankTree`: `zrank` as an **observer** (no witness): a LET-Σ of `Off` along the ancestor path
  of the member's leaf (a TC with ground start, FS-12.7 row (TC)(ii)), plus `LOff`.
* `zrankNaive`: LET-Σ counting the elements `≺` the member (a scan).
* (in `RunRange.lean`) `zrangeIdx`: `zrange(k, a′, b′)` by index (normalised bounds) as an **observer**: a TC
  **descent by rank** over `(node, base)` pairs from `(root, 0)` to the leaf holding rank `a′`,
  then a TC along `Succ` over `(member, rank)` pairs up to `b′`. The pair components `base` and
  `rank` are computed (`base + o`, `rank + 1`); a TC path ranges over `D` only (C-5.6 Δ9), and
  `Pos` is what puts them there. `zrangeIdxE` is the same formula with the conjuncts reordered
  for the evaluator (logically equivalent: commutativity of `∧`, distinct bound variables).
* `ttlQ`: `ttl` as an observer with no division: output term `e₁ − t₁ + δ`, `δ ∈ {−1, 0, 1}` by
  three cases on `e₀ − t₀ + 500` (`Cmd.ttl_split` proves it equals `⌊(e − t + 500)/1000⌋`).
* `zscoreQ`: a hash probe.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.Real.Redis.Run

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5
open Quintessence.C43 (setGL Γ0 env0 ρ0)

def K : Str := [107]
def mS (i : Nat) : Str := [(97 + i).toUInt8]

/-- A tree: leaves `(id, parent, member indices in order)`, internal nodes under the root `50`
(empty for depth 2), and the cardinality. Members are `mS i` with score `100 + i`, so the
order is by index. Node ids are ≥ 50 and scores ≥ 100, so neither supplies small ranks to `D`. -/
structure Shape where
  leaves : List (Int × Int × List Nat)
  mids : List Int
  n : Nat

def root : Int := 50

def sizeL (sh : Shape) (l : Int) : Nat :=
  ((sh.leaves.find? (fun x => x.1 == l)).map (fun x => x.2.2.length)).getD 0

def cntOf (sh : Shape) (x : Int) : Nat :=
  if x == root then sh.n
  else if sh.mids.contains x then ((sh.leaves.filter (fun l => l.2.1 == x)).map (fun l => l.2.2.length)).sum
  else sizeL sh x

def kids (sh : Shape) (p : Int) : List Int :=
  if p == root && !sh.mids.isEmpty then sh.mids else (sh.leaves.filter (fun l => l.2.1 == p)).map (·.1)

def offs (sh : Shape) (p : Int) : List (Int × Nat) :=
  ((kids sh p).foldl (fun acc c => (acc.1 ++ [(c, acc.2)], acc.2 + cntOf sh c)) (([] : List (Int × Nat)), 0)).1

def nodes (sh : Shape) : List Int := root :: sh.mids ++ sh.leaves.map (·.1)

def mkS (sh : Shape) (withPos : Bool) : Struct
  | .pre 60 => (List.range sh.n).map (fun (i : Nat) => [.str K, .str (mS i), .int 0, .int (100 + (i : Int))])
  | .pre 61 => sh.leaves.flatMap (fun l => l.2.2.map (fun i => [.str K, .str (mS i), .int l.1]))
  | .pre 62 => (root :: sh.mids).flatMap (fun p => (kids sh p).map (fun c => [.str K, .int p, .int c]))
  | .pre 63 => (root :: sh.mids).flatMap (fun p => (offs sh p).map (fun co => [.str K, .int p, .int co.1, .int co.2]))
  | .pre 64 => sh.leaves.flatMap (fun l => (List.range l.2.2.length).map (fun (j : Nat) =>
      [.str K, .str (mS (l.2.2.getD j 0)), .int (j : Int)]))
  | .pre 65 => (nodes sh).map (fun x => [.str K, .int x, .int (cntOf sh x)])
  | .pre 66 => if withPos then (List.range sh.n).map (fun (i : Nat) => [.str K, .int (i : Int)]) else []
  | .pre 67 => (List.range (sh.n - 1)).map (fun i => [.str K, .str (mS i), .str (mS (i + 1))])
  | .pre 68 => [[.str K, .int root]]
  | _ => []

/-- Depth 2, 4 elements: leaves 51 = [a, b], 52 = [c, d]. -/
def I4 : Shape := ⟨[(51, root, [0, 1]), (52, root, [2, 3])], [], 4⟩
/-- Depth 2, 6 elements: the second leaf has 4 (fanout bound 4). -/
def I6 : Shape := ⟨[(51, root, [0, 1]), (52, root, [2, 3, 4, 5])], [], 6⟩
/-- Depth 3, 8 elements: internal nodes 55 = {51, 52}, 56 = {53, 54}. -/
def I8 : Shape := ⟨[(51, 55, [0, 1]), (52, 55, [2, 3]), (53, 56, [4, 5]), (54, 56, [6, 7])], [55, 56], 8⟩

def v (x : Nat) : Term := .var x
def a (i : Nat) : Term := .arg i
def ci (z : Int) : Term := .const (.int z)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def le (x y : Term) : Formula := .disj (.lt x y) (.eq x y)
def cj : List Formula → Formula
  | [] => .eq (ci 0) (ci 0)
  | [φ] => φ
  | φ :: ψs => .conj φ (cj ψs)

def Pm (m : Nat) : Params := ⟨[.atom (.str K), .atom (.str (mS m))], [], [], .prin 0, none⟩

/-! ## `zrank` -/

/-- Ancestors of the leaf `v21` (inclusive) by a TC up `Child`, with ground start. -/
def upPath : Formula :=
  .disj (.eq (v 22) (v 21)) (.tc [(30, .int)] [(31, .int)] (R 62 [a 0, v 31, v 30]) [v 21] [v 22])

def zrankTree : Query :=
  ⟨[], [.add (v 20) (v 25)],
    .letSum 20 [(22, .int), (24, .int)] (v 24)
      (cj [.ex 21 .int (cj [R 61 [a 0, a 1, v 21], upPath]), .ex 23 .int (R 63 [a 0, v 23, v 22, v 24])])
      (.letSum 25 [(26, .int)] (v 26) (R 64 [a 0, a 1, v 26])
        (.ex 27 .int (R 64 [a 0, a 1, v 27])))⟩

/-- `(t′, z′, m′) < (t, z, m)` lexicographically. -/
def lt3 (t1 z1 m1 t2 z2 m2 : Term) : Formula :=
  .disj (.lt t1 t2) (.conj (.eq t1 t2) (.disj (.lt z1 z2) (.conj (.eq z1 z2) (.lt m1 m2))))

def zrankNaive : Query :=
  ⟨[], [v 20],
    .letSum 20 [(21, .str)] (ci 1)
      (.ex 22 .int (.ex 23 .int (cj [R 60 [a 0, a 1, v 22, v 23],
        .ex 24 .int (.ex 25 .int (cj [R 60 [a 0, v 21, v 24, v 25], lt3 (v 24) (v 25) (v 21) (v 22) (v 23) (a 1)]))])))
      (.ex 26 .int (.ex 27 .int (R 60 [a 0, a 1, v 26, v 27])))⟩

/-! Expected: `zrankTree` gives `[[1]]` for `b` on I4, I6, I8, and `[[5]]` for `f` on I6 and I8
(rank of `f` = 5); `zrankNaive` the same answers. (Evaluated: `b` on I4 and I8, `f` on I8.) E₅ costs (observed): see RESULT §4. -/

#eval (evalQ id zrankTree (mkS I4 true) (Pm 1), evalQ id zrankTree (mkS I8 true) (Pm 1),
  evalQ id zrankTree (mkS I8 true) (Pm 5))
#eval (evalQ id zrankNaive (mkS I8 true) (Pm 1), evalQ id zrankNaive (mkS I8 true) (Pm 5))
#eval (costQU5 64 id zrankTree (mkS I4 true) (Pm 1), costQU5 64 id zrankTree (mkS I6 true) (Pm 1),
  costQU5 64 id zrankTree (mkS I8 true) (Pm 1))
#eval (costQU5 64 id zrankNaive (mkS I4 true) (Pm 1), costQU5 64 id zrankNaive (mkS I6 true) (Pm 1),
  costQU5 64 id zrankNaive (mkS I8 true) (Pm 1))

/-! ## `ttl` without division, and `zscore` -/

def Ztr : Str := [122]
def Otr (i : Nat) : Str := [111, (48 + i).toUInt8]

/-- `now = 1 000 000` (split `(1000, 0)`) and key `z` with `exp = 1 001 500` (split `(1001, 500)`):
SPEC §11 step 10, [PEXP]'s example. `extra` further keys with expiries. -/
def mkT (now nowq nowr : Int) (e eq er : Int) (extra : Nat) : Struct
  | .pre 70 => [[.int now, .int nowq, .int nowr]]
  | .pre 71 => [.str Ztr, .int e, .int eq, .int er] ::
      (List.range extra).map (fun i => [.str (Otr i), .int (2000000 + i), .int 2000, .int i])
  | .pre 72 => [.str Ztr, .str [122, 115]] :: (List.range extra).map (fun i => [.str (Otr i), .str [122, 115]])
  | _ => []

def dlt : Term := .add (.sub (v 13) (v 11)) (ci 500)

def ttlQ : Query :=
  ⟨[(1, .int), (2, .int), (3, .int)], [.add (.sub (v 1) (v 2)) (v 3)],
    .disj
      (.ex 10 .int (.ex 11 .int (cj [R 70 [v 10, v 2, v 11],
        .ex 12 .int (.ex 13 .int (cj [R 71 [a 0, v 12, v 1, v 13], le (v 10) (v 12),
          .disj (.conj (.lt dlt (ci 0)) (.eq (v 3) (ci (-1))))
            (.disj (.conj (le (ci 0) dlt) (.conj (.lt dlt (ci 1000)) (.eq (v 3) (ci 0))))
              (.conj (le (ci 1000) dlt) (.eq (v 3) (ci 1))))]))])))
      (.disj
        (.ex 10 .int (.ex 11 .int (cj [R 70 [v 10, v 2, v 11],
          .ex 14 .str (R 72 [a 0, v 14]),
          .neg (.ex 12 .int (.ex 15 .int (.ex 13 .int (R 71 [a 0, v 12, v 15, v 13])))),
          .eq (v 1) (v 2), .eq (v 3) (ci (-1))])))
        (.ex 10 .int (.ex 11 .int (cj [R 70 [v 10, v 2, v 11],
          .disj (.neg (.ex 14 .str (R 72 [a 0, v 14])))
            (.ex 12 .int (.ex 15 .int (.ex 13 .int (cj [R 71 [a 0, v 12, v 15, v 13], .lt (v 12) (v 10)])))),
          .eq (v 1) (v 2), .eq (v 3) (ci (-2))]))))⟩

def Pt : Params := ⟨[.atom (.str Ztr)], [], [], .prin 0, none⟩

/-! Expected: `[[2]]` ([PEXP]: `PEXPIRE mykey 1500` then `TTL` → 2); `[[0]]` for
`now = 1 000 700`, `exp = 1 001 100` (`⌊900/1000⌋`); `[[-2]]` once `now > exp`; costs equal with
0 and 6 other keys (hash probes only). -/

#eval (evalQ id ttlQ (mkT 1000000 1000 0 1001500 1001 500 0) Pt,
  evalQ id ttlQ (mkT 1000700 1000 700 1001100 1001 100 0) Pt,
  evalQ id ttlQ (mkT 1001600 1001 600 1001500 1001 500 0) Pt)
#eval (costQU5 64 id ttlQ (mkT 1000000 1000 0 1001500 1001 500 0) Pt,
  costQU5 64 id ttlQ (mkT 1000000 1000 0 1001500 1001 500 6) Pt)

def zscoreQ : Query := ⟨[(0, .int), (1, .int)], [v 0, v 1], R 60 [a 0, a 1, v 0, v 1]⟩

/-- Kernel-checked: `zscore(k, c)` on I4 is `(0, 102)` (finite, 102). -/
theorem zscore_kernel : evalQ id zscoreQ (mkS I4 true) (Pm 2) = [[.int 0, .int 102]] := by
  decide +kernel

#eval (costQU5 64 id zscoreQ (mkS I4 true) (Pm 2), costQU5 64 id zscoreQ (mkS I8 true) (Pm 2))

#print axioms zscore_kernel

end Quintessence.Validation.Real.Redis.Run
