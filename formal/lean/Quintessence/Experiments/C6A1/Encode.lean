import Quintessence.C6.Cost6
import Quintessence.C6.EvalIx6

/-!
# C6-A1: the encode step of the lazy `get`, in L₆ on the C-6 model, with the full 256-row
# `Byte` head

Status. **`#eval` only, not machine-checked** (answers by `Quintessence.C6.Ix.evalQIx6`, which
is proved equal to `evalQ6` by [MC-C6] `evalQIx6_eq_evalQ6`; E₆ costs by
`Quintessence.C6.costQU6`). The general correctness of the digits is [MC] in `Fold.lean`
(`digits_eq_enc`, `term_digit`). Nothing is installed or invoked.

**What is encoded.** The last step of the lazy `get` (RESULT.md §2): given the decoded base
`nb` (`$0`) and the decoded operands above the base (here one stored head `Op(c, n)`, standing
for the operands the run walk reaches; `RunFold.lean` computes them from the run structure),
output `enc((nb + Σ n) mod 2⁶⁴)`:

`[S := Σ_{c,n}[n : Op(c, n)]] [Y := CAT_{i,s; key i}[s : ⋁_{j<8} (i = j ∧ Byte((($0 + S) mod 2⁶⁴ div 256ʲ) mod 256, s))]] (Y)`

* `Byte(j, s)`: the template's constant 256-row table, `s` the one-byte string `j`;
* the eight byte positions are unrolled (L₆ has no exponent; `256ʲ` is a constant per
  disjunct). A first version used an 8-row head `Pow(i, 256ⁱ)` under `∃w`; its `#eval` was
  stopped by me after 650 s (time, not memory: peak 358 MB), because the unguarded evaluator
  inside `costQU6` enumerates `w` over the whole `Int` part of the local domain (the 256 `Byte`
  keys) for each of the 256 × 256 CAT candidates;
* LET-CAT orders the eight pieces by `i` (FS-1.3 `<` on `Int`), so `Y` is little-endian, as
  `PutFixed64`.

Heads (numbers arbitrary): `90 Op(c, n)`, `91 Byte(j, s)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1.Encode

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params AVal)
open Quintessence.C6

def v (x : Nat) : Term6 := .var x
def a (i : Nat) : Term6 := .arg i
def ci (z : Int) : Term6 := .const (.int z)
def R (h : Nat) (ts : List Term6) : Formula6 := .rel (.pre h) ts
def tt : Formula6 := .eq (ci 0) (ci 0)

def W : Int := 18446744073709551616

def byteRows : List (List Val) :=
  (List.range 256).map (fun j => [.int (Int.ofNat j), .str [UInt8.ofNat j]])

/-- Operands `n₀ … n_{m-1}` (entry codes `100 + j`). -/
def mk (ops : List Int) : Struct
  | .pre 90 => ops.zipIdx.map (fun p => [.int (100 + Int.ofNat p.2), .int p.1])
  | .pre 91 => byteRows
  | _ => []

/-- The digit term for byte `i` (a template constant `0 ≤ i < 8`):
`(($0 + S) mod 2⁶⁴ div 256ⁱ) mod 256`, `S` = let variable 40. -/
def digit (i : Nat) : Term6 :=
  .mod (.div (.mod (.add (a 0) (v 40)) (ci W)) (ci ((256 : Int) ^ i))) (ci 256)

/-- The CAT body: eight disjuncts, one per byte position (`i = j ∧ Byte(digit j, s)`). -/
def pos (j : Nat) : Formula6 := .conj (.eq (v 3) (ci (Int.ofNat j))) (R 91 [digit j, v 4])

/-- `pos 0 ∨ (pos 1 ∨ … ∨ pos 7)`: every disjunct has the free variables `{i, s}`, so FS-12.7's
disjunction row charges `1 + E(φ) + E(ψ)` with no enumeration. -/
def catBody : Formula6 :=
  (List.range 7).foldr (fun j acc => .disj (pos j) acc) (pos 7)

def encQ : Query6 :=
  ⟨[], [v 50],
    .letSum 40 [(1, .int), (2, .int)] (v 2) (R 90 [v 1, v 2])
      (.letCat 50 [(3, .int), (4, .str)] (v 3) (v 4) catBody tt)⟩

def P (nb : Int) : Params := ⟨[.atom (.int nb)], [], [], .prin 0, none⟩

/-! ## Results (`#eval`, not machine-checked)

Expected answers: SPEC §11 step 8: base 7, operand `2⁶⁴ − 1` → `[6,0,0,0,0,0,0,0]`; base 0 and
operands 1, 2, 3, 4 → `[10,0,…]`; base `2⁶⁴ − 1`, operand 2 → `[1,0,…]`; base 0, operand
`0x0102030405060708` → `[8,7,6,5,4,3,2,1]` (little-endian). -/

#eval Ix.evalQIx6 id encQ (mk [W - 1]) (P 7)
#eval Ix.evalQIx6 id encQ (mk [1, 2, 3, 4]) (P 0)
#eval Ix.evalQIx6 id encQ (mk [2]) (P (W - 1))
#eval Ix.evalQIx6 id encQ (mk [0x0102030405060708]) (P 0)

/- E₆ cost with 1, 2, 4 operands (the Σ part grows by one generated binding per operand; the
encode part is constant). -/
#eval (costQU6 64 id encQ (mk [W - 1]) (P 7), costQU6 64 id encQ (mk [5, W - 1]) (P 7),
  costQU6 64 id encQ (mk [1, 2, 3, W - 1]) (P 7))

end Quintessence.Experiments.C6A1.Encode
