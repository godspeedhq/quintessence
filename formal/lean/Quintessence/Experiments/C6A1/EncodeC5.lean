import Quintessence.C5.Cost5
import Quintessence.C5.EvalIx

/-!
# C6-A1, side check: the 8-byte encode **without** `div`/`mod`, in L₅ on the frozen C-5 machine

Status. **`#eval` only, not machine-checked.** Answers by `Quintessence.C5.Ix.evalQIx`
([MC-C5] `evalQIx_eq_evalQ`); E₅ costs by `Quintessence.C5.costQU5`. This is frozen C-5.6's
logic L₅ and cost E₅ (no C-6 symbol is used). Nothing is installed or invoked.

**Why this file exists.** C-6.2 Δ-A1's forcing argument (and the RocksDB RESULT §2.2, "Why `Cur`
must be eager") says that, without `mod`, an observer can encode a sum into 8 bytes only by an
`∃` over eight table bytes "whose E₅ enumeration is 256⁸". That holds for eight **independent**
existentials. It does not hold for **nested, guarded** ones: take the digits from the top, one
level at a time, each level an `∃x` over the 256-row key table `ByteK(x)` whose comparison guard
`acc + x·f ≤ N < acc + (x + 1)·f` (`f` a constant power of 256, `acc` the term built from the
levels above) holds for **exactly one** `x`. FS-12.7's conjunction row charges the rest of the
formula only over the satisfying bindings (`gen(φ)`), so each level costs about 256 probes and
the chain is 9 levels (the carry digit `q` of `N = q·2⁶⁴ + (N mod 2⁶⁴)`, then bytes 7 … 0) [IA,
from the rows]. This file measures that cost.

**Query `digitQ j`** (`$0` = N, the decoded base plus the operands' sum, `0 ≤ N < 256·2⁶⁴`, that
is at most 255 operands; a larger carry is decomposed the same way, eight more levels for any
`N < 2¹²⁸` [IA, not encoded]): output the one-byte string `s` with `Byte(b_j, s)`, where `b_j`
is byte `j` of `N mod 2⁶⁴`. The full encode is `[Y := CAT_{i,s; key i}[s : ⋁_{j<8} (i = j ∧
chain_j(s))]] (Y)` (`encQ`, answers only).

Heads: `91 Byte(b, s)` (256 rows), `93 ByteK(b)` (the 256 keys; a template constant).
-/

set_option maxRecDepth 100000

namespace Quintessence.Experiments.C6A1.EncodeC5

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def v (x : Nat) : Term := .var x
def a (i : Nat) : Term := .arg i
def ci (z : Int) : Term := .const (.int z)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def le (x y : Term) : Formula := .disj (.lt x y) (.eq x y)
def tt : Formula := .eq (ci 0) (ci 0)

def W : Int := 18446744073709551616

def byteRows : List (List Val) :=
  (List.range 256).map (fun j => [.int (Int.ofNat j), .str [UInt8.ofNat j]])

def mk : Struct
  | .pre 91 => byteRows
  | .pre 93 => (List.range 256).map (fun j => [.int (Int.ofNat j)])
  | _ => []

/-- The levels for byte `j`: the carry `q` (factor `2⁶⁴`), then bytes `7 … j` (factor `256ⁱ`),
as `(variable, factor)`. -/
def levels (j : Nat) : List (Nat × Int) :=
  (20, W) :: ((List.range (8 - j)).map (fun t => (10 + (7 - t), (256 : Int) ^ (7 - t))))

/-- The nested chain: at each level `∃x. ByteK(x) ∧ acc + x·f ≤ N ∧ N < acc + (x + 1)·f ∧ …`;
at the bottom, `Byte(x_j, s)` with `s` = variable `sv`. -/
def chain (sv : Nat) : Term → List (Nat × Int) → Formula
  | _, [] => tt
  | acc, [(x, f)] =>
    .ex x .int (.conj (R 93 [v x]) (.conj (le (.add acc (.mul (v x) (ci f))) (a 0))
      (.conj (.lt (a 0) (.add acc (.mul (.add (v x) (ci 1)) (ci f)))) (R 91 [v x, v sv]))))
  | acc, (x, f) :: rest =>
    .ex x .int (.conj (R 93 [v x]) (.conj (le (.add acc (.mul (v x) (ci f))) (a 0))
      (.conj (.lt (a 0) (.add acc (.mul (.add (v x) (ci 1)) (ci f))))
        (chain sv (.add acc (.mul (v x) (ci f))) rest))))

def digitQ (j : Nat) : Query := ⟨[(0, .str)], [v 0], chain 0 (ci 0) (levels j)⟩

/-- The same chain as a sentence (`∃s`), for its E₅ cost: `costQU5` of `digitQ` additionally
enumerates the output variable over the whole `Str` part of the domain with the unguarded
evaluator, which did not finish in time (see the results note). -/
def digitS (j : Nat) : Formula := .ex 0 .str (chain 0 (ci 0) (levels j))

def pos (j : Nat) : Formula := .conj (.eq (v 3) (ci (Int.ofNat j))) (chain 4 (ci 0) (levels j))

def encQ : Query :=
  ⟨[], [v 50], .letCat 50 [(3, .int), (4, .str)] (v 3) (v 4)
    ((List.range 7).foldr (fun j acc => .disj (pos j) acc) (pos 7)) tt⟩

def P (n : Int) : Params := ⟨[.atom (.int n)], [], [], .prin 0, none⟩

/-! ## Results (`#eval`, not machine-checked)

`N₁ = 7 + (2⁶⁴ − 1)` (SPEC §11 step 8, the wrap: `N₁ mod 2⁶⁴ = 6`, carry 1) and
`N₂ = 3·2⁶⁴ + 0x0102030405060708` (carry 3, eight distinct bytes). Expected: `digitQ j` at `N₂`
gives byte `j` of `[8,7,6,5,4,3,2,1]`, i.e. the one-byte string `[8 − j]`, for every `j < 8`;
`digitQ 0` at `N₁` gives `[6]`, `digitQ 7` gives `[0]`.

**Not evaluated:** `encQ` (the eight positions under one LET-CAT). It is the disjunction of the
eight `digitQ` chains, so its answer is fixed by the eight answers below and LET-CAT's key order
[IA]; its evaluation was not attempted after two runs of an earlier version of this file
(with `encQ` answers and six `costQU5` calls) were stopped by me at 611 s and 610 s (time, not
memory: peaks 294 MB, 295 MB), with nothing printed. -/

def N₁ : Int := 7 + (W - 1)
def N₂ : Int := 3 * W + 0x0102030405060708

/- E₅ cost (`costU5`, sentence form) of the deepest chain (byte 0: 9 levels) and the
shallowest (byte 7: 2 levels). -/
#eval (costU5 64 id (digitS 0) mk (P N₁), costU5 64 id (digitS 0) mk (P N₂))
#eval (costU5 64 id (digitS 7) mk (P N₁), costU5 64 id (digitS 7) mk (P N₂))

#eval (Ix.evalQIx id (digitQ 0) mk (P N₁), Ix.evalQIx id (digitQ 7) mk (P N₁))
#eval ((List.range 8).map (fun j => Ix.evalQIx id (digitQ j) mk (P N₂)))

end Quintessence.Experiments.C6A1.EncodeC5
