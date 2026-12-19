import Quintessence.Validation.V4.I6.Queries

/-!
# Bench: V4-I6 states for template-level evaluation of `readQ`

Definitions only. Heads and encodings are those of `Validation/V4/I6/Queries.lean`
(`1 Bv(k, v)`, `2 Bval(k, x)`, `3 Ov(k, kind, x, t)`, `4 Orph(k)`, `5 Down(part)`).

`S20` has **21 facts** over keys 1..8, one key per `read` outcome class:
* key 1: value overlay, tether 1 < bv 2, base crimson → `Orphaned(green, 1, crimson, 2)` (tag 3);
* key 2: value overlay, tether = bv = 1 → `Overridden(red)` (tag 2);
* key 3: Tombstone, tether = bv = 1 → `NotFound` (tag 0);
* key 4: Tombstone, tether 2 < bv 3, base red → `Orphaned(Tombstone, 2, red, 3)` (tag 4);
* key 5: value overlay, tether 1 < bv 2, base deleted → `Orphaned(green, 1, Absent, 2)` (tag 3);
* key 6: no overlay, base green → `Base(green)` (tag 1); key 7: `Base(blue)`;
* key 8: no fact at all → `NotFound` (tag 0).
Facts: `Bv` 7, `Bval` 6, `Ov` 5, `Orph` 3 (the orphan index `{1, 4, 5}`), `Down` 0.
`S20b` / `S20o`: `S20` plus `Down(0)` / `Down(1)` (22 facts).
`bigS n`: a generated state over keys `1..4n` (`10n` facts), for the scaling runs.
-/

namespace Quintessence.Bench.I6

open Quintessence.C43 (Val Struct)
open Quintessence.Validation.V4.I6.Queries (mkS i s P)

def red : Val := s [114]
def blue : Val := s [98]
def crimson : Val := s [99]
def gold : Val := s [111]
def green : Val := s [103]
def E : Val := s []
def ABS : Val := s [255]

def bv20 : List (List Val) := [[i 1, i 2], [i 2, i 1], [i 3, i 1], [i 4, i 3], [i 5, i 2], [i 6, i 1], [i 7, i 1]]
def bval20 : List (List Val) := [[i 1, crimson], [i 2, blue], [i 3, gold], [i 4, red], [i 6, green], [i 7, blue]]
def ov20 : List (List Val) :=
  [[i 1, i 0, green, i 1], [i 2, i 0, red, i 1], [i 3, i 1, E, i 1], [i 4, i 1, E, i 2], [i 5, i 0, green, i 1]]
def orph20 : List (List Val) := [[i 1], [i 4], [i 5]]

def S20 : Struct := mkS bv20 bval20 ov20 orph20 []
def S20b : Struct := mkS bv20 bval20 ov20 orph20 [[i 0]]
def S20o : Struct := mkS bv20 bval20 ov20 orph20 [[i 1]]

def nfacts20 : Nat := bv20.length + bval20.length + ov20.length + orph20.length

/-- The keys read. -/
def keys20 : List Int := [1, 2, 3, 4, 5, 6, 7, 8]

/-- Expected `read` answers on `S20`, from the template's `read` clauses (`V4-I6.md` §2;
tags as in `Queries.lean`: `(tag, x, t, b, v)`). -/
def exp20 : List (List (List Val)) := [
  [[i 3, green, i 1, crimson, i 2]],
  [[i 2, red, i 1, E, i 0]],
  [[i 0, E, i 0, E, i 0]],
  [[i 4, E, i 2, red, i 3]],
  [[i 3, green, i 1, ABS, i 2]],
  [[i 1, E, i 0, green, i 0]],
  [[i 1, E, i 0, blue, i 0]],
  [[i 0, E, i 0, E, i 0]]]

/-- Base down: `Unverified(x)` where an overlay entry exists (tag 5), else `BaseUnavailable` (tag 6). -/
def exp20b : List (List (List Val)) := [
  [[i 5, green, i 1, E, i 0]], [[i 5, red, i 1, E, i 0]], [[i 5, E, i 1, E, i 0]],
  [[i 5, E, i 2, E, i 0]], [[i 5, green, i 1, E, i 0]], [[i 6, E, i 0, E, i 0]],
  [[i 6, E, i 0, E, i 0]], [[i 6, E, i 0, E, i 0]]]

/-- Overlay down, base up: `OverlayUnavailable` (tag 7) for every key. -/
def exp20o : List (List (List Val)) := keys20.map fun _ => [[i 7, E, i 0, E, i 0]]

/-- Generated state over keys `1..4n`: key `4j+1` orphaned value overlay, `4j+2` overridden,
`4j+3` orphaned Tombstone, `4j+4` plain base. `10n` facts. -/
def bigS (n : Nat) : Struct :=
  let js := (List.range n).map (fun j : Nat => (4 * (j : Int)))
  mkS (js.flatMap fun b => [[i (b+1), i 2], [i (b+2), i 1], [i (b+3), i 3], [i (b+4), i 1]])
      (js.flatMap fun b => [[i (b+1), crimson], [i (b+2), blue], [i (b+3), red], [i (b+4), gold]])
      (js.flatMap fun b => [[i (b+1), i 0, green, i 1], [i (b+2), i 0, red, i 1], [i (b+3), i 1, E, i 2]])
      (js.flatMap fun b => [[i (b+1)], [i (b+3)]]) []

end Quintessence.Bench.I6
