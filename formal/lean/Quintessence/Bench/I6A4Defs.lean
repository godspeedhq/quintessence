import Quintessence.Validation.V4.I6.Queries
import Quintessence.Validation.V4.I6.Overlay

/-!
# Bench B3 (first component of an A0–A6 checker): bounded A4 for V4-I6's `read`, definitions

Definitions only. A **bounded, representation-relative A4 check** for one observer:
* `gam s`: the fact set that represents the S-level state `s` of `Overlay.lean` in the heads of
  `Queries.lean` (keys `k ↦ Int (k+1)`, values `v ↦ Str [v]`, no `Bv` fact for version 0,
  `Orph` from the incrementally maintained index, `Down(0)`/`Down(1)` for the flags);
* `decRead`: the template's decoder `dec_read` (tag table of `Queries.lean`);
* `a4ok ev s`: for every key, `decRead (ev readQ (gam s) (P [k])) = some (read s k)`, where
  `read` is the S-level observer (`Overlay.read`) and `ev` the evaluator;
* `exploreA4 ev d s`: `a4ok` at every state reached from `s` by at most `d` operations of
  `Overlay.ops` (the same branching as `Overlay.explore`).

What this is, against FS-14 A4 (`dec_q(evalQ(Q_q[θ], F|V_K, in(arg))) = q(α(θ, σ), arg)` for
every K-reachable σ): it checks A4's equation at the fact sets `gam s` for the S-states `s`
reached in a bounded number of steps, with `α(gam s) = s` by construction. It is A4 at the
K-reachable states **if** every K-reachable state's `F|V_K` is `gam (α σ)` (a representation
invariant, which is A2's business at program level) [Informal argument]; and only up to the bound.
-/

namespace Quintessence.Bench.I6A4

open Quintessence.C43 (Val Struct)
open Quintessence.C5 (Params)
open Quintessence.C6
open Quintessence.Validation.V4.I6 (St Rd read step ops)
open Quintessence.Validation.V4.I6.Queries (readQ mkS P)

def key (k : Nat) : Val := .int (k + 1)
def vstr (v : Nat) : Val := .str [v.toUInt8]

def gam {K} (s : St K) : Struct :=
  let ks := List.range K
  mkS (ks.filterMap fun k => let b := s.bv.getD k 0; if b = 0 then none else some [key k, .int b])
      (ks.filterMap fun k => (s.bval.getD k none).map fun v => [key k, vstr v])
      (ks.filterMap fun k => (s.ov.getD k none).map fun
        | (some x, t) => [key k, .int 0, vstr x, .int t]
        | (none, t) => [key k, .int 1, .str [], .int t])
      (s.idx.map fun k => [key k])
      ((if s.upB then [] else [[.int 0]]) ++ (if s.upO then [] else [[.int 1]]))

def decV : Val → Option Nat
  | .str [b] => some b.toNat
  | _ => none

def decN : Val → Option Nat
  | .int z => if z ≥ 0 then some z.toNat else none
  | _ => none

/-- `dec_read`: exactly one tuple `(tag, x, t, b, v)`. -/
def decRead : List (List Val) → Option Rd
  | [[.int 0, _, _, _, _]] => some .notFound
  | [[.int 1, _, _, b, _]] => (decV b).map .base
  | [[.int 2, x, _, _, _]] => (decV x).map .overridden
  | [[.int 3, x, t, b, v]] => do
      let x ← decV x; let t ← decN t; let v ← decN v
      pure (.orphaned (some x) t (if b = .str [255] then none else decV b) v)
  | [[.int 4, _, t, b, v]] => do
      let t ← decN t; let v ← decN v
      pure (.orphaned none t (if b = .str [255] then none else decV b) v)
  | [[.int 5, x, _, _, _]] => some (.unverified (if x = .str [] then none else decV x))
  | [[.int 6, _, _, _, _]] => some .baseUnavailable
  | [[.int 7, _, _, _, _]] => some .overlayUnavailable
  | _ => none

abbrev Ev := Query6 → Struct → Params → List (List Val)

def a4ok (ev : Ev) {K} (s : St K) : Bool :=
  (List.range K).all fun k => decide (decRead (ev readQ (gam s) (P [.int (k + 1)])) = some (read s k))

def exploreA4 (ev : Ev) {K} : Nat → St K → Bool
  | 0, s => a4ok ev s
  | d + 1, s => a4ok ev s && (ops s).all fun o => exploreA4 ev d (step s o).2

def exploreA4At (ev : Ev) {K} (d : Nat) (s : St K) (i : Nat) : Bool :=
  match (ops s)[i]? with
  | some o => exploreA4 ev d (step s o).2
  | none => true

/-- Number of states visited (with repetition). -/
def visits {K} : Nat → St K → Nat
  | 0, _ => 1
  | d + 1, s => 1 + ((ops s).map fun o => visits d (step s o).2).sum

end Quintessence.Bench.I6A4
