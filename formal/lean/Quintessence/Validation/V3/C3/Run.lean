import Quintessence.C5.Core

/-!
# Stage D round 3, V3-C3: template `K_par` for the link-cut-tree challenge, run on the C5 machine

Status: see `validation/results/round3/V3-C3.md` §6 for the check record.

What this file is: a **concrete run on the C-5.6 Lean model** (`Quintessence.C5.Core`, the
FS-6 meta-commit and FS-7 invocation of the frozen candidate), for the parent-pointer template
`K_par` with `n = 4` and the string monoid `(Str, ++, "")`, initial values 1:"a" 2:"b" 3:"c" 4:"d".
The H stand-in and zero formula cost are as in `C5/Run.lean` (E₅ is not ported, so nothing here
is a cost result).

* One meta-commit by principal 1 registers `PAR(int,int)` and `VAL(int,str)` **frozen**, installs
  the eight programs with batch placeholders (`installOpS`), and seals `PAR` to `link`, `cut`,
  `evert` and `VAL` to `set_value`.
* `path_aggregate` is one LET-CAT over the path, keyed by the distance from `v` (a Σ count),
  so the concatenation is in path order `val(v) ++ val(parent v) ++ … ++ val(root)`.
* Every step of the challenge's example run is checked by kernel evaluation (`rfl`), including
  every stated error, plus `NoSuchNode`.

This is the **naive** template (O(depth) and worse per operation). It is evidence for correctness
of the specification encoding and of the example run, not for the O(log n) contract.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.C3

open Quintessence.C5
open Quintessence.C43 (Val Srt Str Ref PH Mode)

abbrev St := State Formula Query

def Hs (v : Str) : Str := (v ++ List.replicate 32 0).take 32
def Lr : Logic5 Formula Query := L5 Hs (fun _ _ _ => 0)

/-! ## Byte strings -/

def sa : Str := [97]
def sb : Str := [98]
def sc : Str := [99]
def sd : Str := [100]
def lNoSuchNode : Str := [78, 111, 83, 117, 99, 104, 78, 111, 100, 101]
def lNotRoot : Str := [78, 111, 116, 82, 111, 111, 116]
def lCycle : Str := [87, 111, 117, 108, 100, 67, 114, 101, 97, 116, 101, 67, 121, 99, 108, 101]
def lIsRoot : Str := [73, 115, 82, 111, 111, 116]
def lDiff : Str := [68, 105, 102, 102, 101, 114, 101, 110, 116, 84, 114, 101, 101, 115]

/-! ## Formula helpers (heads are parameters so the same code is used with slots and Idents) -/

def ci (z : Int) : Term := .const (.int z)
def cs (x : Str) : Term := .const (.str x)
def tt : Formula := .eq (ci 0) (ci 0)
def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

section heads
variable (P V : Nat)

def par (a b : Term) : Formula := .rel (.pre P) [a, b]
def valR (a b : Term) : Formula := .rel (.pre V) [a, b]

/-- `anc(x, y)`: `y` is a proper ancestor of `x` (TC of `PAR`, strict). -/
def anc (x y : Term) (u w : Nat) : Formula :=
  .tc [(u, .int)] [(w, .int)] (par P (.var u) (.var w)) [x] [y]

/-- `x = y ∨ anc(x, y)`. -/
def ancS (x y : Term) (u w : Nat) : Formula := .disj (.eq x y) (anc P x y u w)

def isRoot (r : Term) (w : Nat) : Formula := .neg (.ex w .int (par P r (.var w)))

/-- `V = {1..4}`. -/
def inV (t : Term) : Formula := .conj (le (ci 1) t) (le t (ci 4))

/-- The initial values (template parameter `val₀`): 1:"a", 2:"b", 3:"c", 4:"d". -/
def defTab (a s : Term) : Formula :=
  .disj (.conj (.eq a (ci 1)) (.eq s (cs sa)))
    (.disj (.conj (.eq a (ci 2)) (.eq s (cs sb)))
      (.disj (.conj (.eq a (ci 3)) (.eq s (cs sc))) (.conj (.eq a (ci 4)) (.eq s (cs sd)))))

/-- `val(a) = s`: the stored value, or `val₀(a)` if none is stored. -/
def valF (a s : Term) (w : Nat) : Formula :=
  .disj (valR V a s) (.conj (.neg (.ex w .str (valR V a (.var w)))) (defTab a s))

def code (Asig : List ASrt) (W Rd : List Nat) (G : List (Str × Formula))
    (Dl In : List (Nat × Query)) (Out : List Query) : Code Formula Query :=
  { Asig := Asig, W := W, Rd := Rd, Wsig := [], β := (0, 0, 0), G := G, N := [], Dl := Dl,
    In := In, Out := Out }

def a2 : List ASrt := [.atom .int, .atom .int]
def a1 : List ASrt := [.atom .int]

/-- `link(v, w)`: NoSuchNode > NotRoot(v) > WouldCreateCycle (`w` is `v` or below `v`). -/
def cLink : Code Formula Query :=
  code a2 [P] [P]
    [(lNoSuchNode, inV (.arg 0)), (lNoSuchNode, inV (.arg 1)),
     (lNotRoot, isRoot P (.arg 0) 20),
     (lCycle, .neg (ancS P (.arg 1) (.arg 0) 21 22))]
    [] [(P, ⟨[], [.arg 0, .arg 1], tt⟩)] []

/-- `cut(v)`: NoSuchNode > IsRoot(v). -/
def cCut : Code Formula Query :=
  code a1 [P] [P]
    [(lNoSuchNode, inV (.arg 0)), (lIsRoot, .neg (isRoot P (.arg 0) 20))]
    [(P, ⟨[(30, .int)], [.arg 0, .var 30], par P (.arg 0) (.var 30)⟩)] [] []

/-- `evert(v)`: every edge `(a, b)` with `a` on `path(v)` is reversed (one Dl, one In). -/
def evPath : Formula := .conj (par P (.var 30) (.var 31)) (ancS P (.arg 0) (.var 30) 32 33)
def cEvert : Code Formula Query :=
  code a1 [P] [P] [(lNoSuchNode, inV (.arg 0))]
    [(P, ⟨[(30, .int), (31, .int)], [.var 30, .var 31], evPath P⟩)]
    [(P, ⟨[(30, .int), (31, .int)], [.var 31, .var 30], evPath P⟩)] []

/-- `set_value(v, x)`. -/
def cSetVal : Code Formula Query :=
  code [.atom .int, .atom .str] [V] [V] [(lNoSuchNode, inV (.arg 0))]
    [(V, ⟨[(30, .str)], [.arg 0, .var 30], valR V (.arg 0) (.var 30)⟩)]
    [(V, ⟨[], [.arg 0, .arg 1], tt⟩)] []

/-- `findroot(v)` (an operation with no state change; see V3-C3.md choice 2). -/
def cFind : Code Formula Query :=
  code a1 [] [P] [(lNoSuchNode, inV (.arg 0))] [] []
    [⟨[(30, .int)], [.var 30], .conj (ancS P (.arg 0) (.var 30) 32 33) (isRoot P (.var 30) 34)⟩]

/-- The path body: `a` on `path(v)`, `val(a) = s`, and `k` = number of path nodes strictly below `a`. -/
def aggBody : Formula :=
  .conj (ancS P (.arg 0) (.var 41) 44 45)
    (.conj (valF V (.var 41) (.var 43) 51)
      (.sum (.var 42) [(46, .int)] (ci 1)
        (.conj (ancS P (.arg 0) (.var 46) 47 48) (anc P (.var 46) (.var 41) 49 50))))

/-- `path_aggregate(v)` for `(Str, ++, "")`: `[y := CAT_{a,k,s; k}[s : body]] ⊤`. -/
def cAgg : Code Formula Query :=
  code a1 [] [P, V] [(lNoSuchNode, inV (.arg 0))] [] []
    [⟨[], [.var 40], .letCat 40 [(41, .int), (42, .int), (43, .str)] (.var 42) (.var 43) (aggBody P V) tt⟩]

def comm (x : Term) (u₁ u₂ u₃ u₄ : Nat) : Formula :=
  .conj (ancS P (.arg 0) x u₁ u₂) (ancS P (.arg 1) x u₃ u₄)

/-- `lca(u, v)`: NoSuchNode > DifferentTrees; the common ancestor below every common ancestor. -/
def cLca : Code Formula Query :=
  code a2 [] [P]
    [(lNoSuchNode, inV (.arg 0)), (lNoSuchNode, inV (.arg 1)),
     (lDiff, .ex 60 .int (comm P (.var 60) 61 62 63 64))]
    [] []
    [⟨[(30, .int)], [.var 30],
      .conj (comm P (.var 30) 32 33 34 35)
        (.all 31 .int (.disj (.neg (comm P (.var 31) 36 37 38 39)) (ancS P (.var 30) (.var 31) 52 53)))⟩]

/-- `connected(u, v) : Bool`. -/
def cConn : Code Formula Query :=
  code a2 [] [P] [(lNoSuchNode, inV (.arg 0)), (lNoSuchNode, inV (.arg 1))] [] []
    [⟨[(30, .bool)], [.var 30],
      .disj (.conj (.eq (.var 30) (.const (.bool true))) (.ex 60 .int (comm P (.var 60) 61 62 63 64)))
        (.conj (.eq (.var 30) (.const (.bool false))) (.neg (.ex 60 .int (comm P (.var 60) 61 62 63 64))))⟩]

end heads

/-! ## The registering meta-commit (τ = frozen) -/

def SP : Nat := 1000
def SV : Nat := 1001
def sub : List (Nat × PH) := [(SP, .ph 0 0), (SV, .ph 0 1)]

def ops : List (MetaOpP Formula Query) :=
  [.register [[.int, .int], [.int, .str]] .frozen,
   .installOpS (cLink SP) sub, .installOpS (cCut SP) sub, .installOpS (cEvert SP) sub,
   .installOpS (cSetVal SV) sub, .installOpS (cFind SP) sub, .installOpS (cAgg SP SV) sub,
   .installOpS (cLca SP) sub, .installOpS (cConn SP) sub,
   .seal (.ph 0 0) (.ph 1 0), .seal (.ph 0 0) (.ph 2 0), .seal (.ph 0 0) (.ph 3 0),
   .seal (.ph 0 1) (.ph 4 0)]

def Mi : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- Heads 7 (`PAR`), 8 (`VAL`); programs 9 `link`, 10 `cut`, 11 `evert`, 12 `set_value`,
13 `findroot`, 14 `path_aggregate`, 15 `lca`, 16 `connected`. -/
def s0 : St :=
  ⟨[.rel 7 1 .frozen [.int, .int], .rel 8 1 .frozen [.int, .str],
    .op 9 1 (cLink 7), .op 10 1 (cCut 7), .op 11 1 (cEvert 7), .op 12 1 (cSetVal 8),
    .op 13 1 (cFind 7), .op 14 1 (cAgg 7 8), .op 15 1 (cLca 7), .op 16 1 (cConn 7),
    .seal 7 9, .seal 7 10, .seal 7 11, .seal 8 12],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩

theorem install_ok : metaCommitP Lr (genesis : St) 1 ops Mi = .ok s0 Mi := by rfl

/-! ## Invocations (principal 2) -/

def zf : Nat × List Val → Nat := fun _ => 100
def ai (z : Int) : AVal := .atom (.int z)

def nx : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => ⟨[], []⟩

def outs : Res Formula Query → List (List (List Val))
  | .ok _ _ o => o
  | _ => []

def failOf : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none

def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false

def inv (σ : St) (o : Nat) (args : List AVal) : Res Formula Query := invoke Lr σ 2 o args [] zf

def parRows (σ : St) : List (List Val) := rows σ.F 7

-- Step 1: link(2,1), link(3,2), link(4,1).
def s1 : St := nx (inv s0 9 [ai 2, ai 1])
def s2 : St := nx (inv s1 9 [ai 3, ai 2])
def s3 : St := nx (inv s2 9 [ai 4, ai 1])

theorem step1_ok : isOk (inv s0 9 [ai 2, ai 1]) = true ∧ isOk (inv s1 9 [ai 3, ai 2]) = true ∧
    isOk (inv s2 9 [ai 4, ai 1]) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem step1_par : parRows s3 = [[.int 2, .int 1], [.int 3, .int 2], [.int 4, .int 1]] := by rfl

-- Step 2: path_aggregate(3) = "cba", path_aggregate(4) = "da", lca(3,4) = 1.
theorem step2_agg3 : outs (inv s3 14 [ai 3]) = [[[.str [99, 98, 97]]]] := by rfl
theorem step2_agg4 : outs (inv s3 14 [ai 4]) = [[[.str [100, 97]]]] := by rfl
theorem step2_lca : outs (inv s3 15 [ai 3, ai 4]) = [[[.int 1]]] := by rfl

-- Step 3: evert(3); parent(2)=3, parent(1)=2, parent(4)=1; findroot(4)=3; path_aggregate(4)="dabc".
def s4 : St := nx (inv s3 11 [ai 3])

theorem step3_ok : isOk (inv s3 11 [ai 3]) = true := by rfl
theorem step3_par : parRows s4 = [[.int 4, .int 1], [.int 2, .int 3], [.int 1, .int 2]] ∨
    (parRows s4).length = 3 ∧ [.int 2, .int 3] ∈ parRows s4 ∧ [.int 1, .int 2] ∈ parRows s4 ∧
      [.int 4, .int 1] ∈ parRows s4 := by
  decide
theorem step3_find : outs (inv s4 13 [ai 4]) = [[[.int 3]]] := by rfl
theorem step3_agg4 : outs (inv s4 14 [ai 4]) = [[[.str [100, 97, 98, 99]]]] := by rfl

-- Step 4: cut(1); path_aggregate(4)="da"; connected(4,2)=false; lca(4,2)=DifferentTrees.
def s5 : St := nx (inv s4 10 [ai 1])

theorem step4_ok : isOk (inv s4 10 [ai 1]) = true := by rfl
theorem step4_agg4 : outs (inv s5 14 [ai 4]) = [[[.str [100, 97]]]] := by rfl
theorem step4_conn : outs (inv s5 16 [ai 4, ai 2]) = [[[.bool false]]] := by rfl
theorem step4_lca : failOf (inv s5 15 [ai 4, ai 2]) = some lDiff := by rfl

-- Step 5: link(1,4) = WouldCreateCycle; link(4,3) = NotRoot(4).
theorem step5_cycle : failOf (inv s5 9 [ai 1, ai 4]) = some lCycle := by rfl
theorem step5_notroot : failOf (inv s5 9 [ai 4, ai 3]) = some lNotRoot := by rfl

-- Step 6: link(1,3); path_aggregate(4)="dac"; lca(4,2)=3.
def s6 : St := nx (inv s5 9 [ai 1, ai 3])

theorem step6_ok : isOk (inv s5 9 [ai 1, ai 3]) = true := by rfl
theorem step6_agg4 : outs (inv s6 14 [ai 4]) = [[[.str [100, 97, 99]]]] := by rfl
theorem step6_lca : outs (inv s6 15 [ai 4, ai 2]) = [[[.int 3]]] := by rfl

-- Extra: NoSuchNode, IsRoot, and set_value feeding the aggregate (non-commutative order kept).
theorem extra_nosuch : failOf (inv s6 9 [ai 5, ai 1]) = some lNoSuchNode := by rfl
theorem extra_isroot : failOf (inv s6 10 [ai 3]) = some lIsRoot := by rfl
def s7 : St := nx (invoke Lr s6 2 12 [ai 1, .atom (.str [120])] [] zf)
theorem extra_setval : outs (inv s7 14 [ai 4]) = [[[.str [100, 120, 99]]]] := by rfl

end Quintessence.Validation.V3.C3

#print axioms Quintessence.Validation.V3.C3.install_ok
#print axioms Quintessence.Validation.V3.C3.step3_agg4
#print axioms Quintessence.Validation.V3.C3.step3_par
#print axioms Quintessence.Validation.V3.C3.step6_lca
