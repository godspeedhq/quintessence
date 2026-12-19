import Quintessence.C5.Cost5

/-!
# Real-structure test R-3 (Redis): `zrange` by index in L₅ on the C-5 machine

Split from `Run.lean` (same definitions of the states, repeated because files are checked one at
a time without building imports). Everything below is `#eval` only.

Status. Nothing in this file is kernel-checked. Everything here is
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
* `zrangeIdx`: `zrange(k, a′, b′)` by index (normalised bounds) as an **observer**: a TC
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

namespace Quintessence.Validation.Real.Redis.RunRange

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

/-! ## `zrange` by index -/

/-- Descent by rank: `(x, bx) → (y, by)` iff `Child(x, y)`, `by = bx + Off(x, y)` and
`by ≤ a′ < by + Cnt(y)`. -/
def desc (s1 s2 e1 e2 : Term) : Formula :=
  .tc [(40, .int), (41, .int)] [(42, .int), (43, .int)]
    (cj [R 62 [a 0, v 40, v 42], .ex 44 .int (cj [R 63 [a 0, v 40, v 42, v 44],
      .eq (v 43) (.add (v 41) (v 44)), .ex 45 .int (cj [R 65 [a 0, v 42, v 45], le (v 43) (a 1),
      .lt (a 1) (.add (v 43) (v 45))])])])
    [s1, s2] [e1, e2]

/-- Walk `Succ` with a rank counter up to `b′`. -/
def walk : Formula :=
  .disj (.conj (.eq (v 0) (v 2)) (.eq (v 1) (a 1)))
    (.tc [(50, .str), (51, .int)] [(52, .str), (53, .int)]
      (cj [R 67 [a 0, v 50, v 52], .eq (v 53) (.add (v 51) (ci 1)), le (v 53) (a 2)])
      [v 2, a 1] [v 0, v 1])

/-- Cost order: root, descent, leaf member at offset, walk. -/
def zrangeIdx : Query :=
  ⟨[(0, .str), (1, .int)], [v 1, v 0],
    cj [R 66 [a 0, a 1], .ex 6 .int (cj [R 68 [a 0, v 6],
      .ex 4 .int (.ex 5 .int (cj [desc (v 6) (ci 0) (v 4) (v 5),
        .ex 2 .str (cj [R 61 [a 0, v 2, v 4],
          .ex 3 .int (cj [R 64 [a 0, v 2, v 3], .eq (.add (v 5) (v 3)) (a 1), walk])])]))])]⟩

/-- Evaluator order: the same formula with the conjuncts permuted, plus three conjuncts that the
walk already implies (`a′ ≤ rank ≤ b′`, the output member is a member), placed first so that the
evaluator rejects most candidate outputs early. Equivalent to `zrangeIdx` [IA]. The first
conjunct `g` is a guard that `a′` is a rank. -/
def zrangeIdxG (g : Formula) : Query :=
  ⟨[(0, .str), (1, .int)], [v 1, v 0],
    cj [g, le (a 1) (v 1), le (v 1) (a 2), .ex 9 .int (.ex 10 .int (R 60 [a 0, v 0, v 9, v 10])),
      .ex 2 .str (.ex 3 .int (cj [R 64 [a 0, v 2, v 3],
      .ex 4 .int (cj [R 61 [a 0, v 2, v 4],
        .ex 5 .int (cj [.eq (.add (v 5) (v 3)) (a 1),
          .ex 6 .int (cj [R 68 [a 0, v 6], desc (v 6) (ci 0) (v 4) (v 5), walk])])])]))]⟩

def zrangeIdxE : Query := zrangeIdxG (R 66 [a 0, a 1])

/-- The same observer with the guard read from `Cnt` instead of `Pos`: the query no longer
mentions `Pos`, so `Pos`'s values are not in `D(φ, S, π̄)` (R-DOM: values of the heads the
formula refers to). -/
def zrangeIdxNoPos : Query :=
  zrangeIdxG (.ex 7 .int (.ex 8 .int (cj [R 68 [a 0, v 7], R 65 [a 0, v 7, v 8], .lt (a 1) (v 8)])))

def Pr (lo hi : Int) : Params := ⟨[.atom (.str K), .atom (.int lo), .atom (.int hi)], [], [], .prin 0, none⟩

/-! Expected: on I4, `zrange(1, 2)` = `{(1, b), (2, c)}`; on I6, `zrange(1, 5)` = ranks 1–5
(`b … f`). On I8, `zrange(1, 6)` = ranks 1–6 (`b … g`) when the query mentions `Pos`, and only
ranks 1–2 (`b, c`) when it does not (`zrangeIdxNoPos`, same state): 3 is then no value of `D`
(the state's other integers are node ids ≥ 50, offsets 0, 2, 4, leaf offsets 0, 1, counts 2, 4,
8), so the walk cannot reach the pair `(d, 3)` (C-5.6 Δ9: "every TC path range[s] over `D`
only"). -/

/-- `costQU5` of a query whose output terms are bare variables, computed without the output
enumeration: by `costQU5`'s definition it is `1 + costE5(body) + Σ_{answers} (1 + Σ_out tcost5)`,
and `tcost5` of a variable is 0, so it is `1 + costE5(body) + |answers|`. `ans` is the answer
list, here taken from the evaluator-order formula (same formula up to `∧`-commutativity [IA]).
Used because `costQU5`'s own output enumeration evaluates the cost-order body once per candidate
output tuple, which the C-5 evaluator does by nested domain scans (too slow even on I4). -/
def bodyCost (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  1 + costE5 64 id D N S P q.φ [] (setGL Γ0 q.xs) env0 ρ0

def zrangeCost (S : Struct) (P : Params) : Nat × Nat :=
  let A := evalQ id zrangeIdxE S P
  (bodyCost zrangeIdx S P + A.length, A.length)

#eval (evalQ id zrangeIdxE (mkS I4 true) (Pr 1 2))
#eval (evalQ id zrangeIdxE (mkS I8 true) (Pr 1 6), evalQ id zrangeIdxNoPos (mkS I8 true) (Pr 1 6))
#eval (zrangeCost (mkS I4 true) (Pr 1 2), zrangeCost (mkS I6 true) (Pr 1 2), zrangeCost (mkS I8 true) (Pr 1 2))
#eval (zrangeCost (mkS I8 true) (Pr 1 4))

end Quintessence.Validation.Real.Redis.RunRange
