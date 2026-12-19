import Quintessence.C5.Cost5
import Quintessence.C5.EvalIx
import Quintessence.C5.Safe5

/-!
# C6-A1′: the whole encode step on frozen C-5.6 — carry walk, then the eight bytes

Status. Two **machine-checked** facts (`decide`): the query body is `safe5` and passes the 𝓛0
let test. Everything else is **`#eval` only, not machine-checked**: answers by
`Quintessence.C5.Ix.evalQIx` ([MC-C5] `evalQIx_eq_evalQ`), E₅ costs by `costQU5` (u = 64).
Only C5 is imported.

**Query `encQ`** (definitions of `N`, `Q` and the heads as in `Carry.lean`, repeated here because
that file is checked standalone):

```
{ (N, Q, Y) : [N := Σ_{c,n}[n : EOp(c,n) ∨ EPut(c,n)]]
              [Q := Σ_q[q : carry(q)]]                                   -- Carry.lean
              [B₇ := Σ_x[x : ByteK(x) ∧ A₇ + x·256⁷ ≤ N ∧ N < A₇ + (x+1)·256⁷]]
              …
              [B₀ := Σ_x[x : ByteK(x) ∧ A₀ + x ≤ N ∧ N < A₀ + (x+1)]]
              [Y := CAT_{i,s; key i}[s : ⋁_{j<8} (i = j ∧ Byte(B_j, s))]]
              (0 = 0) }
```

with `A_j := Q·2⁶⁴ + Σ_{t=j+1}^{7} B_t·256ᵗ` (a term over let variables). Each byte level is one
LET-Σ over the 256-row key table `ByteK`, whose comparison guard holds for exactly one `x`;
this is `EncodeC5.lean`'s nested guarded chain (C6-A1 §4) with each level's digit kept in a
let variable instead of re-derived per byte, and with the carry level replaced by the let `Q`
found by the walk. So no carry bound `d` is needed: `Q` is unbounded.

Heads: 40 `EOp(c, n)`, 41 `EPut(c, n)`, 50 `CSucc(i, i+1)`, 51 `CZero(0)`, 91 `Byte(j, s)` (256
rows, `s` the one-byte string `j`), 93 `ByteK(j)` (256 rows).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1p.Encode

open Quintessence.C43 (Val Srt Str Ref Struct Γ0)
open Quintessence.C5

def v (x : Nat) : Term := .var x
def ci (z : Int) : Term := .const (.int z)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def le (x y : Term) : Formula := .disj (.lt x y) (.eq x y)
def tt : Formula := .eq (ci 0) (ci 0)

def W : Int := 18446744073709551616

/-! ## The carry walk (verbatim from `Carry.lean`) -/

def edge : Formula := .conj (R 50 [v 6, v 7]) (le (.mul (v 7) (ci W)) (v 60))

def carry : Formula :=
  .ex 4 .int (.conj (R 51 [v 4])
    (.conj (.disj (.eq (v 3) (v 4)) (.tc [(6, .int)] [(7, .int)] edge [v 4] [v 3]))
      (.conj (le (.mul (v 3) (ci W)) (v 60))
        (.conj (.lt (v 60) (.mul (.add (v 3) (ci 1)) (ci W)))
          (.ex 5 .int (R 50 [v 3, v 5]))))))

def nLet (ψ : Formula) : Formula :=
  .letSum 60 [(1, .int), (2, .int)] (v 2) (.disj (R 40 [v 1, v 2]) (R 41 [v 1, v 2])) ψ

def qLet (ψ : Formula) : Formula := .letSum 61 [(3, .int)] (v 3) carry ψ

/-! ## The bytes: `B_j` = variable `70 + j`, bound variable `20 + j` -/

/-- `A_j = Q·2⁶⁴ + Σ_{t=j+1}^{7} B_t·256ᵗ`. -/
def acc (j : Nat) : Term :=
  ((List.range (7 - j)).map (fun i => 7 - i)).foldl
    (fun t k => .add t (.mul (v (70 + k)) (ci ((256 : Int) ^ k)))) (.mul (v 61) (ci W))

def byteLet (j : Nat) (ψ : Formula) : Formula :=
  let x := v (20 + j)
  let f := ci ((256 : Int) ^ j)
  .letSum (70 + j) [(20 + j, .int)] x
    (.conj (R 93 [x]) (.conj (le (.add (acc j) (.mul x f)) (v 60))
      (.lt (v 60) (.add (acc j) (.mul (.add x (ci 1)) f))))) ψ

def pos (j : Nat) : Formula := .conj (.eq (v 30) (ci (Int.ofNat j))) (R 91 [v (70 + j), v 31])

def catY : Formula :=
  .letCat 80 [(30, .int), (31, .str)] (v 30) (v 31)
    ((List.range 7).foldr (fun j f => .disj (pos j) f) (pos 7)) tt

def bytes : Formula :=
  byteLet 7 (byteLet 6 (byteLet 5 (byteLet 4 (byteLet 3 (byteLet 2 (byteLet 1 (byteLet 0 catY)))))))

def encQ : Query := ⟨[], [v 60, v 61, v 80], nLet (qLet bytes)⟩

/-- The carry part alone, on the same structures (for the cost split). -/
def carryQ : Query := ⟨[], [v 60, v 61], nLet (qLet tt)⟩

theorem encQ_safe5 : encQ.φ.safe5 (fun _ => none) Γ0 = true := by decide
theorem encQ_letOK : encQ.φ.letOK (encQ.xs.map Prod.fst) = true := by decide

/-! ## Instances and expected answers -/

def byteRows : List (List Val) :=
  (List.range 256).map (fun j => [.int (Int.ofNat j), .str [UInt8.ofNat j]])

def inst (base : Int) (ops : List Int) (L : Nat) : Struct
  | .pre 40 => (ops.zipIdx.map (fun p => [.int (Int.ofNat (p.2 + 1)), .int p.1]))
  | .pre 41 => [[.int 100, .int base]]
  | .pre 50 => (List.range L).map (fun i => [.int (Int.ofNat i), .int (Int.ofNat (i + 1))])
  | .pre 51 => [[.int 0]]
  | .pre 91 => byteRows
  | .pre 93 => (List.range 256).map (fun j => [.int (Int.ofNat j)])
  | _ => []

def P0 : Params := ⟨[], [], [], .prin 0, none⟩

/-- `PutFixed64(n mod 2⁶⁴)`: eight bytes, little-endian (SPEC §1.2 `enc`). -/
def enc (n : Int) : Str :=
  (List.range 8).map (fun j => UInt8.ofNat ((n % W).toNat / 256 ^ j % 256))

def expect (base : Int) (ops : List Int) : List (List Val) :=
  let n := base + ops.foldl (· + ·) 0
  [[.int n, .int (n / W), .str (enc n)]]

def M : Int := W - 1
def B2 : Int := 0x0102030405060708

/-! ## Results (`#eval`, not machine-checked)

Instances: `E0` = base 5, one operand 3 (N = 8, q = 0, L = 2); `E1` = base 7, one operand
2⁶⁴ − 1 (N = 2⁶⁴ + 6, q = 1, L = 2: SPEC §11's wrap); `E3` = base `0x0102030405060708`, three
operands 2⁶⁴ − 1 (q = 3, L = 6); `E6` = base and six operands, all 2⁶⁴ − 1 (N = 7·2⁶⁴ − 7, q = 6,
L = 9). -/

#eval (Ix.evalQIx id encQ (inst 5 [3] 2) P0 == expect 5 [3],
       Ix.evalQIx id encQ (inst 7 [M] 2) P0 == expect 7 [M])
#eval (Ix.evalQIx id encQ (inst B2 [M, M, M] 6) P0 == expect B2 [M, M, M],
       Ix.evalQIx id encQ (inst M [M, M, M, M, M, M] 9) P0 == expect M [M, M, M, M, M, M])
#eval Ix.evalQIx id encQ (inst B2 [M, M, M] 6) P0

#eval (costQU5 64 id encQ (inst 7 [M] 2) P0, costQU5 64 id carryQ (inst 7 [M] 2) P0)
#eval (costQU5 64 id encQ (inst B2 [M, M, M] 6) P0, costQU5 64 id carryQ (inst B2 [M, M, M] 6) P0)
#eval (costQU5 64 id encQ (inst M [M, M, M, M, M, M] 9) P0,
       costQU5 64 id carryQ (inst M [M, M, M, M, M, M] 9) P0)
#eval (costQU5 64 id encQ (inst 5 [3] 2) P0, costQU5 64 id carryQ (inst 5 [3] 2) P0)

end Quintessence.Experiments.C6A1p.Encode
