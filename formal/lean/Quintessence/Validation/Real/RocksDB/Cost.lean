import Quintessence.C5.Cost5

/-!
# Real-structure test R-3 (RocksDB): `get` at the current state and at a snapshot, written in
# L₅ and evaluated (and costed) by the C-5 machine

Status: **`#eval` only, not machine-checked.** `#eval` runs `Quintessence.C5.evalQ` and the E₅
query cost `Quintessence.C5.costQU5` (C-5.6 §1.0F row F-31; DEV only for queries with a let
prefix, none here has one). No kernel check is attempted: the SQLite test's kernel checks of
queries with nested `∃` and TC were killed at about 12.4 GB, and the phase-2 brief forbids
them on non-tiny domains. Nothing is installed or invoked: this checks observers **as written in
L₅**, on one family, with `Int` keys and values standing in for byte strings (the order on `Str`
is FS-1.3's `<`, so the formulas are the same with `Str` keys).

Heads (numbers arbitrary):
* `60 = Cur(k, v)`: the materialised current value (written by every `put`/`merge`/`delete`/
  `delete_range` of the template, SPEC-RESULT §2).
* `61 = Ver(k, s₀, s₁, v)`: each retained version with its validity interval `[s₀, s₁)`.
* `62 = Child(par, child, lo, hi)`, `63 = E(leaf, code, k, v)`, `64 = LSucc(leaf, leaf′)`,
  `65 = LFirst(leaf, code)`, `66 = EK(leaf, code, k)` (the projection of `E` without the value):
  one run's static search tree over **internal entries** ordered by `(k asc, seq desc)`, written
  here as the integer `code(k, s) = 10·k + 9 − s` (seqs ≤ 9 in this toy). Each entry carries its
  materialised value.

Observers:
* `getCur(k)`: `{v : Cur($0, v)}`. A hash probe.
* `getVer(k, p)`: `{v : ∃a b. Ver($0, a, b, v) ∧ a ≤ $1 ∧ $1 < b}`. Hash probe on `k`, then an
  interval test per version of `k`: cost grows with the versions of `k` (the naive design).
* `getTC(k, p)`: a key-constrained TC descent (FS-12.7 row (TC)(ii), ground start) to the leaf
  whose interval holds `code(k, p)`, then the least code `≥ code(k, p)` of key `k` in that leaf,
  or else the first entry of the successor leaf: the newest version of `k` with seq `≤ p`.

The instance: keys 1, 2, 3; hot key `2`, snapshot point `p = 3`. Key 2 has a version at seq 2
(value 2) and `n` newer versions at seqs `4 … 3 + n` (value = seq), all placed (in code order)
in leaf 1; the number of leaves stays 3. Expected output: see the comment at the end.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.Real.RocksDB.Cost

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def INF : Int := 99

/-- `code(k, s) = 10·k + 9 − s`: the order `(k asc, s desc)` for seqs `≤ 9`. -/
def code (k s : Int) : Int := 10 * k + 9 - s

/-- `n` newer versions of the hot key 2, at seqs `4 … 3 + n`, each with value = its seq. -/
def newer (n : Nat) : List Int := (List.range n).map (fun i => 4 + Int.ofNat i)

/-- The boundary between leaves 1 and 2. With `bnd = 27` the target `code(2, 3) = 26` falls in
leaf 1, which also holds the `n` newer versions (an **unbounded leaf**: the toy's leaf grows);
with `bnd = 26` it falls in leaf 2 and the newer versions are **off the path** (as in a tree of
bounded leaf capacity, where more versions mean more leaves). -/
def bnd : Int := 26

def mk (n : Nat) : Struct
  | .pre 60 => [[.int 1, .int 1], [.int 2, .int (if n = 0 then 2 else 3 + Int.ofNat n)], [.int 3, .int 9]]
  | .pre 61 =>
      [[.int 1, .int 1, .int INF, .int 1], [.int 3, .int 9, .int INF, .int 9],
       [.int 2, .int 2, .int (if n = 0 then INF else 4), .int 2]] ++
      (List.range n).map (fun i =>
        [.int 2, .int (4 + Int.ofNat i), .int (if i + 1 = n then INF else 5 + Int.ofNat i), .int (4 + Int.ofNat i)])
  | .pre 62 => [[.int 0, .int 1, .int 0, .int bnd], [.int 0, .int 2, .int bnd, .int 29],
                [.int 0, .int 3, .int 29, .int INF]]
  | .pre 63 =>
      [[.int 1, .int (code 1 1), .int 1, .int 1], [.int 2, .int (code 2 2), .int 2, .int 2],
       [.int 3, .int (code 3 9), .int 3, .int 9]] ++
      (newer n).map (fun s => [.int 1, .int (code 2 s), .int 2, .int s])
  | .pre 64 => [[.int 1, .int 2], [.int 2, .int 3]]
  | .pre 65 => [[.int 1, .int (code 1 1)], [.int 2, .int (code 2 2)], [.int 3, .int (code 3 9)]]
  | .pre 66 =>
      [[.int 1, .int (code 1 1), .int 1], [.int 2, .int (code 2 2), .int 2],
       [.int 3, .int (code 3 9), .int 3]] ++
      (newer n).map (fun s => [.int 1, .int (code 2 s), .int 2])
  | _ => []

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

/-- `code($0, $1)`: a computed term, used only in comparisons (Δ9: it never enters `D`). -/
def tgt : Term := .sub (.add (.mul (.arg 0) (.const (.int 10))) (.const (.int 9))) (.arg 1)

def getCur : Query := ⟨[(1, .int)], [.var 1], .rel (.pre 60) [.arg 0, .var 1]⟩

def getVer : Query :=
  ⟨[(1, .int)], [.var 1],
    .ex 2 .int (.ex 3 .int (.conj (.rel (.pre 61) [.arg 0, .var 2, .var 3, .var 1])
      (.conj (le (.var 2) (.arg 1)) (.lt (.arg 1) (.var 3)))))⟩

def descend : Formula :=
  .tc [(6, .int)] [(7, .int)]
    (.ex 8 .int (.ex 9 .int (.conj (.rel (.pre 62) [.var 6, .var 7, .var 8, .var 9])
      (.conj (le (.var 8) tgt) (.lt tgt (.var 9))))))
    [.const (.int 0)] [.var 2]

/-- In leaf `x2`: the least code `≥ code(k, p)` of key `k` (`66 = EK(leaf, code, k)`). -/
def inLeaf : Formula :=
  .ex 3 .int (.conj (.rel (.pre 63) [.var 2, .var 3, .arg 0, .var 1])
    (.conj (le tgt (.var 3))
      (.neg (.ex 4 .int (.conj (.rel (.pre 66) [.var 2, .var 4, .arg 0])
        (.conj (le tgt (.var 4)) (.lt (.var 4) (.var 3))))))))

/-- Else: the first entry of the successor leaf (`65 = LFirst(leaf, code)`, built with the
run's tree), if it is of key `k`. -/
def succCase : Formula :=
  .conj (.neg (.ex 3 .int (.conj (.rel (.pre 66) [.var 2, .var 3, .arg 0]) (le tgt (.var 3)))))
    (.ex 10 .int (.conj (.rel (.pre 64) [.var 2, .var 10])
      (.ex 3 .int (.conj (.rel (.pre 65) [.var 10, .var 3]) (.rel (.pre 63) [.var 10, .var 3, .arg 0, .var 1])))))

def getTC : Query :=
  ⟨[(1, .int)], [.var 1], .ex 2 .int (.conj descend (.disj inLeaf succCase))⟩

def P (k p : Int) : Params := ⟨[.atom (.int k), .atom (.int p)], [], [], .prin 0, none⟩

/-! ## Outputs and E₅ costs: `#eval` only (not machine-checked)

A first version of this file (codes `1000·k + 999 − s`, about 40 domain values, a three-variable
`¬∃`) was stopped by me after 732 s (time, not memory: peak 289 MB). This version shrinks the
domain and replaces the inner `¬∃`s by the static heads `EK` and `LFirst`.

Expected output (observed 2026-12-18 with `bnd = 26`, 421 s, peak 298 MB; this comment was filled
in after that run, no definition changed):
* `getVer` at `(2, 3)` with `n = 0, 4`, and at `(2, 9)` with `n = 4`: `[[2]]`, `[[2]]`, `[[7]]`;
  `getTC` the same; `getCur 2`: `[[2]]`, `[[7]]`.
* E₅ costs for `n = 0, 2, 4`: `getCur` (5, 5, 5); `getVer` (14, 26, 38); `getTC` (183, 183, 183).
* With `bnd = 27` (the newer versions in the leaf on the path, an unbounded leaf), an earlier run
  gave the same outputs and `getTC` (113, 201, 289): the in-leaf `¬∃`-minimum is quadratic in
  the leaf's entries of the key, which a bounded leaf capacity makes a constant. -/

#eval (evalQ id getVer (mk 0) (P 2 3), evalQ id getVer (mk 4) (P 2 3), evalQ id getVer (mk 4) (P 2 9))
#eval (evalQ id getTC (mk 0) (P 2 3), evalQ id getTC (mk 4) (P 2 3), evalQ id getTC (mk 4) (P 2 9))
#eval (evalQ id getCur (mk 0) (P 2 0), evalQ id getCur (mk 4) (P 2 0))
#eval (costQU5 64 id getCur (mk 0) (P 2 0), costQU5 64 id getCur (mk 2) (P 2 0), costQU5 64 id getCur (mk 4) (P 2 0))
#eval (costQU5 64 id getVer (mk 0) (P 2 3), costQU5 64 id getVer (mk 2) (P 2 3), costQU5 64 id getVer (mk 4) (P 2 3))
#eval (costQU5 64 id getTC (mk 0) (P 2 3), costQU5 64 id getTC (mk 2) (P 2 3), costQU5 64 id getTC (mk 4) (P 2 3))

end Quintessence.Validation.Real.RocksDB.Cost
