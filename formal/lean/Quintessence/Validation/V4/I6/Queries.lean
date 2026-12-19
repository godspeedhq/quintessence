import Quintessence.C6.L6

/-!
# V4-I6: the template's queries, evaluated by the C-6 machine's evaluator

Status: **machine-checked** (`decide +kernel`) on stated finite states. Each query below is
written in L₆ (`Quintessence.C6.Query6`, `Formula6`) exactly as the template `K_tom` of
`validation/results/round4/V4-I6.md` §2 presents it, and evaluated by the C-6 model's
`Quintessence.C6.evalQ6` (R-DOM domain, the model's semantics) and `eval6` (guards). Nothing is
installed or invoked: this checks the formulas, not A0–A6 or FS-7.

Heads (numbers arbitrary): `1 Bv(k, v)`, `2 Bval(k, x)`, `3 Ov(k, kind, x, t)` (`kind` 0 =
value, 1 = Tombstone with `x = ""`), `4 Orph(k)` (the orphan index), `5 Down(part)` (0 = base,
1 = overlay). A key with no `Bv` fact has version 0. Keys x, y, z = 1, 2, 3. Values are one-byte
strings: red `[114]`, blue `[98]`, crimson `[99]`, gold `[111]`, green `[103]`; `[255]` marks an
absent base in an `Orphaned` answer.

`read(k)` returns one tuple `(tag, x, t, b, v)`: tag 0 NotFound, 1 Base(b), 2 Overridden(x),
3 Orphaned with a value overlay, 4 Orphaned with a Tombstone, 5 Unverified(x), 6 BaseUnavailable,
7 OverlayUnavailable; unused components are `""` or 0. Every tag is a constant of the formula,
so it is in `D` (computed values never enter `D`, C-5.6 Δ9).

Checked:
* `orphans_index_eq_def`: at the state after example row 8, the indexed observer `{k : Orph(k)}`
  and the definitional query `{k : ∃ kind x t v. Ov(k,kind,x,t) ∧ Bv(k,v) ∧ t < v}` both return
  `{x, z}`;
* `bput_orph_ins`: `B.put`'s `In Orph` query at the state after row 7 inserts `z` for
  `B.put(z, gold)` and nothing for `B.put(y, …)` (no overlay);
* `override_mismatch_guard`: the `TetherMismatch` guard of `O.override(y, pink, 0)` holds after
  row 1 (row 4), and fails for `expect = 1`;
* `readQ` (the template's `read`) is written here but **not evaluated**: a `decide +kernel`
  check of it at the example states (in a separate file) was killed at the 3000 MB memory cap and
  removed. Its five output variables are enumerated over `D` by the model's evaluator.
-/

namespace Quintessence.Validation.V4.I6.Queries

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params AVal)
open Quintessence.C6

def I (n : Int) : Term6 := .const (.int n)
def Sx (l : List UInt8) : Term6 := .const (.str l)
def V (n : Nat) : Term6 := .var n
def K : Term6 := .arg 0
def E : Term6 := Sx []
def ABS : Term6 := Sx [255]

def andL : List Formula6 → Formula6
  | [] => .eq (I 0) (I 0)
  | [φ] => φ
  | φ :: φs => .conj φ (andL φs)

def orL : List Formula6 → Formula6
  | [] => .neg (.eq (I 0) (I 0))
  | [φ] => φ
  | φ :: φs => .disj φ (orL φs)

def ovAny : Formula6 := .ex 5 .int (.ex 6 .str (.ex 7 .int (.rel (.pre 3) [K, V 5, V 6, V 7])))
def bvalAny : Formula6 := .ex 9 .str (.rel (.pre 2) [K, V 9])
/-- `bv(K) = t`: a `Bv` fact, or no fact and `t = 0`. -/
def bvIs (t : Term6) : Formula6 :=
  .disj (.rel (.pre 1) [K, t]) (.conj (.eq t (I 0)) (.neg (.ex 8 .int (.rel (.pre 1) [K, V 8]))))
def downB : Formula6 := .rel (.pre 5) [I 0]
def downO : Formula6 := .rel (.pre 5) [I 1]
def up : Formula6 := .conj (.neg downB) (.neg downO)

/-- `read(k)`: output variables 0 tag, 1 x, 2 t, 3 b, 4 v. Cheap equalities come first. -/
def readF : Formula6 := orL [
  andL [.eq (V 0) (I 5), .eq (V 3) E, .eq (V 4) (I 0), downB,
        .ex 5 .int (.rel (.pre 3) [K, V 5, V 1, V 2])],
  andL [.eq (V 0) (I 6), .eq (V 1) E, .eq (V 2) (I 0), .eq (V 3) E, .eq (V 4) (I 0), downB, .neg ovAny],
  andL [.eq (V 0) (I 7), .eq (V 1) E, .eq (V 2) (I 0), .eq (V 3) E, .eq (V 4) (I 0), .neg downB, downO],
  andL [.eq (V 0) (I 1), .eq (V 1) E, .eq (V 2) (I 0), .eq (V 4) (I 0), up, .neg ovAny,
        .rel (.pre 2) [K, V 3]],
  andL [.eq (V 0) (I 0), .eq (V 1) E, .eq (V 2) (I 0), .eq (V 3) E, .eq (V 4) (I 0), up,
        orL [.conj (.neg ovAny) (.neg bvalAny),
             .ex 6 .str (.ex 7 .int (.conj (.rel (.pre 3) [K, I 1, V 6, V 7]) (bvIs (V 7))))]],
  andL [.eq (V 0) (I 2), .eq (V 3) E, .eq (V 4) (I 0), up, .rel (.pre 3) [K, I 0, V 1, V 2], bvIs (V 2)],
  andL [.eq (V 0) (I 3), up, .rel (.pre 3) [K, I 0, V 1, V 2], .rel (.pre 1) [K, V 4], .lt (V 2) (V 4),
        orL [.rel (.pre 2) [K, V 3], .conj (.eq (V 3) ABS) (.neg bvalAny)]],
  andL [.eq (V 0) (I 4), up, .rel (.pre 3) [K, I 1, V 1, V 2], .rel (.pre 1) [K, V 4], .lt (V 2) (V 4),
        orL [.rel (.pre 2) [K, V 3], .conj (.eq (V 3) ABS) (.neg bvalAny)]]]

def readQ : Query6 :=
  ⟨[(0, .int), (1, .str), (2, .int), (3, .str), (4, .int)], [V 0, V 1, V 2, V 3, V 4], readF⟩

def orphIdxQ : Query6 := ⟨[(0, .int)], [V 0], .rel (.pre 4) [V 0]⟩

def orphDefQ : Query6 :=
  ⟨[(0, .int)], [V 0],
    .ex 1 .int (.ex 2 .str (.ex 3 .int (.ex 4 .int
      (andL [.rel (.pre 3) [V 0, V 1, V 2, V 3], .rel (.pre 1) [V 0, V 4], .lt (V 3) (V 4)]))))⟩

/-- `B.put`'s `In Orph` query: the key, if it has an overlay entry. -/
def bputOrphIns : Query6 :=
  ⟨[(0, .int)], [V 0], .conj (.eq (V 0) K) (.ex 5 .int (.ex 6 .str (.ex 7 .int (.rel (.pre 3) [K, V 5, V 6, V 7])))) ⟩

/-- `O.override(k, x, expect)`'s guard `TetherMismatch`: `¬ (bv(k) = expect)`; args `0 k, 1 x, 2 expect`. -/
def mismatchG : Formula6 := .neg (bvIs (.arg 2))

def P (args : List Val) : Params := ⟨args.map AVal.atom, [], [], .prin 0, none⟩

def mkS (bv : List (List Val)) (bval : List (List Val)) (ov : List (List Val)) (orph : List (List Val))
    (down : List (List Val)) : Struct := fun r => match r with
  | .pre 1 => bv | .pre 2 => bval | .pre 3 => ov | .pre 4 => orph | .pre 5 => down | _ => []

def i (n : Int) : Val := .int n
def s (l : List UInt8) : Val := .str l

/-- After row 1: `B.put(x, red); B.put(y, blue)`. -/
def S1 : Struct := mkS [[i 1, i 1], [i 2, i 1]] [[i 1, s [114]], [i 2, s [98]]] [] [] []
/-- After row 3: `O.override(x, green, 1)`. -/
def S3 : Struct := mkS [[i 1, i 1], [i 2, i 1]] [[i 1, s [114]], [i 2, s [98]]] [[i 1, i 0, s [103], i 1]] [] []
/-- After row 5: `O.hide(z, 0)`. -/
def S5 : Struct := mkS [[i 1, i 1], [i 2, i 1]] [[i 1, s [114]], [i 2, s [98]]]
  [[i 1, i 0, s [103], i 1], [i 3, i 1, s [], i 0]] [] []
/-- After row 6: `B.put(x, crimson)`. -/
def S6 : Struct := mkS [[i 1, i 2], [i 2, i 1]] [[i 1, s [99]], [i 2, s [98]]]
  [[i 1, i 0, s [103], i 1], [i 3, i 1, s [], i 0]] [[i 1]] []
/-- After row 8: `B.put(z, gold)`. -/
def S8 : Struct := mkS [[i 1, i 2], [i 2, i 1], [i 3, i 1]] [[i 1, s [99]], [i 2, s [98]], [i 3, s [111]]]
  [[i 1, i 0, s [103], i 1], [i 3, i 1, s [], i 0]] [[i 1], [i 3]] []
/-- After row 11: `O.retether(x, 2); O.release(z)`. -/
def S11 : Struct := mkS [[i 1, i 2], [i 2, i 1], [i 3, i 1]] [[i 1, s [99]], [i 2, s [98]], [i 3, s [111]]]
  [[i 1, i 0, s [103], i 2]] [] []
/-- S6 with the base down. -/
def S6d : Struct := mkS [[i 1, i 2], [i 2, i 1]] [[i 1, s [99]], [i 2, s [98]]]
  [[i 1, i 0, s [103], i 1], [i 3, i 1, s [], i 0]] [[i 1]] [[i 0]]

def sameSet (a b : List (List Val)) : Bool := a.all b.contains && b.all a.contains

theorem orphans_index_eq_def :
    sameSet (evalQ6 id orphIdxQ S8 (P [])) [[i 1], [i 3]] = true ∧
    sameSet (evalQ6 id orphDefQ S8 (P [])) [[i 1], [i 3]] = true := by
  decide +kernel

theorem bput_orph_ins :
    evalQ6 id bputOrphIns S6 (P [i 3, s [111]]) = [[i 3]] ∧
    evalQ6 id bputOrphIns S6 (P [i 2, s [114]]) = [] := by
  decide +kernel

theorem override_mismatch_guard :
    eval6 id mismatchG S1 (P [i 2, s [112], i 0]) = true ∧
    eval6 id mismatchG S1 (P [i 2, s [112], i 1]) = false := by
  decide +kernel

end Quintessence.Validation.V4.I6.Queries
