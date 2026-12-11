import Quintessence.Validation.C1.Common

/-!
# Stage D, challenge C1 (bitemporal relation): the template `K_BT` (core part)

Status: **Definitions only.** The part of `validation/results/round1/C1.md`'s construction that
is written in Lean: the installation script, `assert`, `retract`, `correct`, and the observers
`snapshot` and `asOf`. Schema instance: `A = (k : Str, a : Int)`, key `K = {k}`;
valid time `V = Int`, transaction time `T = Int`; `+∞` is a `Bool` flag (valid time) or the
choice of head (transaction time: `CUR` is open, `HIST` is closed).

Slot heads:
* `CLK = 3000 (t : Int)` — transaction time of the last operation;
* `CUR = 3001 (k, a, lo, hi, inf, s)` — believed from `s` on (tt `[s, +∞)`), valid `[lo, hi)` or `[lo, +∞)`;
* `HIST = 3002 (k, a, lo, hi, inf, s, e)` — believed during tt `[s, e)` (closed; never changed again).

Arguments of `assert`/`retract`: `$1 = k, $2 = a, $3 = lo, $4 = hi, $5 = inf, $6 = now`.
-/

namespace Quintessence.Validation.C1

open Quintessence.C43 Quintessence.C43.P2

def CLK : Nat := 3000
def CUR : Nat := 3001
def HIST : Nat := 3002

def emptyL : Str := [101, 109, 112, 116, 121]          -- "empty"
def staleL : Str := [115, 116, 97, 108, 101]           -- "stale"
def keyL : Str := [107, 101, 121]                      -- "key"

/-- `[lo₁,hi₁|inf₁) ∩ [lo₂,hi₂|inf₂) ≠ ∅`. -/
def ov (lo1 hi1 inf1 lo2 hi2 inf2 : Term) : Formula :=
  .conj (.disj (.eq inf2 (cB true)) (.lt lo1 hi2)) (.disj (.eq inf1 (cB true)) (.lt lo2 hi1))

/-- `y ∈ [lo, hi|inf)`. -/
def inIv (y lo hi inf : Term) : Formula := .conj (le lo y) (.disj (.eq inf (cB true)) (.lt y hi))

def gEmpty (lo hi inf : Term) : Formula := .disj (.eq inf (cB true)) (.lt lo hi)
def gStale (now : Term) : Formula := .neg (.ex 1 .int (.conj (.rel (.pre CLK) [v 1]) (.lt now (v 1))))

/-- No open belief of another tuple with key `k` overlaps the valid interval
(`except` excludes the tuple being retracted in the same `correct`). -/
def gKey (k aa lo hi inf : Term) (except : Term → Formula) : Formula :=
  .neg (exs [(1, .int), (2, .int), (3, .int), (4, .bool), (5, .int)]
    (conjL [.rel (.pre CUR) [k, v 1, v 2, v 3, v 4, v 5], .neg (.eq (v 1) aa), .neg (except (v 1)),
      ov (v 2) (v 3) (v 4) lo hi inf]))

def clkDl : Query := ⟨[(1, .int)], [v 1], .rel (.pre CLK) [v 1]⟩
def clkIn (now : Term) : Query := ⟨[], [now], tt⟩

/-! ## `assert(t, v)` at `now` -/

def codeAssert : Code Formula Query :=
  { Asig := [.str, .int, .int, .int, .bool, .int], W := [CLK, CUR], Rd := [CLK, CUR], Wsig := [], β := (0, 0, 0),
    G := [(emptyL, gEmpty (a 2) (a 3) (a 4)), (staleL, gStale (a 5)),
          (keyL, gKey (a 0) (a 1) (a 2) (a 3) (a 4) (fun _ => ff))],
    N := [],
    Dl := [(CLK, clkDl)],
    In := [(CLK, clkIn (a 5)), (CUR, ⟨[], [a 0, a 1, a 2, a 3, a 4, a 5], tt⟩)],
    Out := [] }

/-! ## `retract(t, v)` at `now`: close every open belief of `t` overlapping `v` at `now`, and
re-open its parts outside `v` from `now` (so past beliefs are kept and only closed). -/

/-- An open belief `CUR(k, a, lo′, hi′, inf′, s)` of tuple `(k, a)` overlapping `v`. -/
def affected (k aa lo hi inf : Term) (lo' hi' inf' s : Term) : Formula :=
  .conj (.rel (.pre CUR) [k, aa, lo', hi', inf', s]) (ov lo' hi' inf' lo hi inf)

/-- Variables 31–34 are the affected belief's columns. -/
def affVars : List (Nat × Srt) := [(31, .int), (32, .int), (33, .bool), (34, .int)]

/-- The remnants `[lo′, lo)` and `[hi, hi′|inf′)` as `(x₁, x₂, x₃) = (lo, hi, inf)` of a new open belief. -/
def remnant (k aa lo hi inf : Term) (x1 x2 x3 : Term) : Formula :=
  exs affVars (.conj (affected k aa lo hi inf (v 31) (v 32) (v 33) (v 34))
    (.disj (conjL [.lt (v 31) lo, .eq x1 (v 31), .eq x2 lo, .eq x3 (cB false)])
           (conjL [.eq inf (cB false), .disj (.eq (v 33) (cB true)) (.lt hi (v 32)),
                   .eq x1 hi, .eq x2 (v 32), .eq x3 (v 33)])))

def retractDl (k aa lo hi inf : Term) : Query :=
  ⟨[(1, .int), (2, .int), (3, .bool), (4, .int)], [k, aa, v 1, v 2, v 3, v 4],
    affected k aa lo hi inf (v 1) (v 2) (v 3) (v 4)⟩

def retractHist (k aa lo hi inf now : Term) : Query :=
  ⟨[(1, .int), (2, .int), (3, .bool), (4, .int)], [k, aa, v 1, v 2, v 3, v 4, now],
    .conj (affected k aa lo hi inf (v 1) (v 2) (v 3) (v 4)) (.lt (v 4) now)⟩

def codeRetract : Code Formula Query :=
  { Asig := [.str, .int, .int, .int, .bool, .int], W := [CLK, CUR, HIST], Rd := [CLK, CUR, HIST],
    Wsig := [], β := (0, 0, 0),
    G := [(emptyL, gEmpty (a 2) (a 3) (a 4)), (staleL, gStale (a 5))],
    N := [],
    Dl := [(CLK, clkDl), (CUR, retractDl (a 0) (a 1) (a 2) (a 3) (a 4))],
    In := [(CLK, clkIn (a 5)),
           (CUR, ⟨[(1, .int), (2, .int), (3, .bool)], [a 0, a 1, v 1, v 2, v 3, a 5],
              remnant (a 0) (a 1) (a 2) (a 3) (a 4) (v 1) (v 2) (v 3)⟩),
           (HIST, retractHist (a 0) (a 1) (a 2) (a 3) (a 4) (a 5))],
    Out := [] }

/-! ## `correct(t, t′, v)` at `now` = `retract(t, v); assert(t′, v)` atomically.
Arguments: `$1 k, $2 a, $3 k′, $4 a′, $5 lo, $6 hi, $7 inf, $8 now`. -/

def codeCorrect : Code Formula Query :=
  let k := a 0; let aa := a 1; let k2 := a 2; let a2 := a 3
  let lo := a 4; let hi := a 5; let inf := a 6; let now := a 7
  { Asig := [.str, .int, .str, .int, .int, .int, .bool, .int], W := [CLK, CUR, HIST], Rd := [CLK, CUR, HIST],
    Wsig := [], β := (0, 0, 0),
    G := [(emptyL, gEmpty lo hi inf), (staleL, gStale now),
          -- the key is checked on the state after the retraction: `t`'s overlap with `v` is gone
          (keyL, gKey k2 a2 lo hi inf (fun x => .conj (.eq k2 k) (.eq x aa)))],
    N := [],
    Dl := [(CLK, clkDl), (CUR, retractDl k aa lo hi inf)],
    In := [(CLK, clkIn now),
           (CUR, ⟨[(1, .str), (2, .int), (3, .int), (4, .int), (5, .bool)], [v 1, v 2, v 3, v 4, v 5, now],
              .disj (conjL [.eq (v 1) k, .eq (v 2) aa, remnant k aa lo hi inf (v 3) (v 4) (v 5)])
                    (conjL [.eq (v 1) k2, .eq (v 2) a2, .eq (v 3) lo, .eq (v 4) hi, .eq (v 5) inf])⟩),
           (HIST, retractHist k aa lo hi inf now)],
    Out := [] }

/-! ## Installation script -/

def sub : List (Nat × PH) := [(CLK, .ph 0 0), (CUR, .ph 0 1), (HIST, .ph 0 2)]

/-- Mint list `[CLK, CUR, HIST, assert, retract, correct]`. -/
def script : List MetaOpR :=
  [.base (.register [[.int], [.str, .int, .int, .int, .bool, .int], [.str, .int, .int, .int, .bool, .int, .int]] .frozen),
   .installOpS codeAssert sub, .installOpS codeRetract sub, .installOpS codeCorrect sub,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 2 0)), .base (.seal (.ph 0 2) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 1) (.ph 3 0)), .base (.seal (.ph 0 2) (.ph 3 0))]

/-! ## Observers -/

/-- `bel(k, a, x, y)`: `(k, a) ∈ snap(x, y)`. Variables 41–45 are private. -/
def bel (k aa x y : Term) : Formula :=
  exs [(41, .int), (42, .int), (43, .bool), (44, .int)]
    (.disj (conjL [.rel (.pre CUR) [k, aa, v 41, v 42, v 43, v 44], le (v 44) x, inIv y (v 41) (v 42) (v 43)])
           (.ex 45 .int (conjL [.rel (.pre HIST) [k, aa, v 41, v 42, v 43, v 44, v 45], le (v 44) x, .lt x (v 45),
              inIv y (v 41) (v 42) (v 43)])))

/-- `snapshot(x, y)` = `{(k, a) : bel(k, a, x, y)}`, decoded by `set`. Args `$1 = x, $2 = y`. -/
def qSnapshot : Query := ⟨[(1, .str), (2, .int)], [v 1, v 2], bel (v 1) (v 2) (a 0) (a 1)⟩

/-- `asOf(x)`: the valid-time relation believed at `x`, **coalesced** (the unique 1-D normal
form: maximal intervals per tuple), as `(k, a, lo, hi, inf)` with `hi := lo` when `inf`;
decoded by `set`. A tuple `(k, a)` has a maximal interval starting at `lo` iff `bel(lo)` and
not `bel(lo − 1)`; it is unbounded iff no `g > lo` in the local domain is uncovered; otherwise
`hi` is the least uncovered `g > lo` (every uncovered point's least element is an endpoint, so
the local domain suffices). Variables 1–5 are the output; 6 is private. -/
def qAsOf : Query :=
  let k := v 1; let aa := v 2; let lo := v 3; let hi := v 4; let inf := v 5; let x := a 0
  ⟨[(1, .str), (2, .int), (3, .int), (4, .int), (5, .bool)], [k, aa, lo, hi, inf],
    conjL [bel k aa x lo, .neg (bel k aa x (.sub lo (cI 1))),
      .disj (conjL [.eq inf (cB true), .eq hi lo,
                    .neg (.ex 6 .int (.conj (.lt lo (v 6)) (.neg (bel k aa x (v 6)))))])
            (conjL [.eq inf (cB false), .lt lo hi, .neg (bel k aa x hi),
                    .neg (.ex 6 .int (conjL [.lt lo (v 6), .lt (v 6) hi, .neg (bel k aa x (v 6))]))])]⟩

end Quintessence.Validation.C1
