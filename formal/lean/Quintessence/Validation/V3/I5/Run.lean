import Quintessence.C5.Core

/-!
# Stage D round 3, V3-I5: template `K_tcs(1, 2, (ℤ,+))` run on the C5 machine

Status: see `validation/results/round3/V3-I5.md` §6 for the check record.

A **concrete run on the C-5.6 Lean model** (`Quintessence.C5.Core`: FS-6 meta-commit and FS-7
invocation), with the stand-in `H` and zero formula cost, as in `C5/Run.lean` (E₅ is not ported,
so nothing here is a cost result).

* One meta-commit by principal 1 registers `Pt(int)` (the key set `dom ρ`) and `Ctr(int,int)`
  (the contributions `ρ`), both **frozen**, installs the programs `put`, `update`, `del` and the
  read-only programs `value`, `cell`, `same`, `diameter` (keyed observations with I5's
  `Fail:Absent`), and seals the heads to the mutating programs.
* Cells are never stored: they are the components of the ε-graph, computed by a TC over `Pt`.
  So the cell structure is a function of `ρ` (I5 PO1) by construction.
* `put` and `del` return I5's identity delta as three output relations: the event kind
  (`"Born"`/`"Merge"`, resp. `"Died"`/`"Split"`), the old cell(s) and the new cell(s). The
  member-set groups are read with the library decoder `nest_set` (here: the pair relation).
* Every line of I5's example run, the two failures, and the observations are checked by kernel
  evaluation (`rfl` / `decide`).
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.I5

open Quintessence.C5
open Quintessence.C43 (Val Srt Str Ref PH Mode)

abbrev St := State Formula Query

def Hs (v : Str) : Str := (v ++ List.replicate 32 0).take 32
def Lr : Logic5 Formula Query := L5 Hs (fun _ _ _ => 0)

/-! ## Strings -/

def lOccupied : Str := [79, 99, 99, 117, 112, 105, 101, 100]
def lAbsent : Str := [65, 98, 115, 101, 110, 116]
def kBorn : Str := [66, 111, 114, 110]
def kMerge : Str := [77, 101, 114, 103, 101]
def kDied : Str := [68, 105, 101, 100]
def kSplit : Str := [83, 112, 108, 105, 116]

/-! ## Formula helpers (ε = 2, d = 1) -/

def ci (z : Int) : Term := .const (.int z)
def cs (x : Str) : Term := .const (.str x)
def tt : Formula := .eq (ci 0) (ci 0)
def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)
def v (x : Nat) : Term := .var x

/-- `0 < ‖a − b‖∞ ≤ ε` with `ε = 2` (a template constant). -/
def adjT (a b : Term) : Formula :=
  .conj (.neg (.eq a b)) (.conj (le (.sub a b) (ci 2)) (le (.sub b a) (ci 2)))

section heads
variable (P C : Nat)

def pt (a : Term) : Formula := .rel (.pre P) [a]
def ctr (a m : Term) : Formula := .rel (.pre C) [a, m]

/-- An edge of `Γ_ρ`. -/
def edge (u w : Nat) : Formula := .conj (pt P (v u)) (.conj (pt P (v w)) (adjT (v u) (v w)))

/-- An edge of `Γ_ρ` that avoids the point `$0`. -/
def edgeX (u w : Nat) : Formula :=
  .conj (edge P u w) (.conj (.neg (.eq (v u) (.arg 0))) (.neg (.eq (v w) (.arg 0))))

/-- `TC(edge)(a, b)`: a path of length ≥ 1. -/
def reach (a b : Term) (u w : Nat) : Formula := .tc [(u, .int)] [(w, .int)] (edge P u w) [a] [b]
def reachX (a b : Term) (u w : Nat) : Formula := .tc [(u, .int)] [(w, .int)] (edgeX P u w) [a] [b]

/-- `b` is in the cell of the point `a`. -/
def inCell (a b : Term) (u w : Nat) : Formula := .conj (pt P b) (.disj (.eq a b) (reach P a b u w))

def code (Asig : List ASrt) (W Rd : List Nat) (G : List (Str × Formula))
    (Dl In : List (Nat × Query)) (Out : List Query) : Code Formula Query :=
  { Asig := Asig, W := W, Rd := Rd, Wsig := [], β := (0, 0, 0), G := G, N := [], Dl := Dl,
    In := In, Out := Out }

def a1 : List ASrt := [.atom .int]
def a2 : List ASrt := [.atom .int, .atom .int]

def kindQ (k0 k1 : Str) : Query :=
  ⟨[(30, .str)], [v 30],
    .disj (.conj (.eq (v 30) (cs k0)) (.neg (.ex 31 .int (.conj (pt P (v 31)) (adjT (.arg 0) (v 31))))))
      (.conj (.eq (v 30) (cs k1)) (.ex 31 .int (.conj (pt P (v 31)) (adjT (.arg 0) (v 31)))))⟩

/-- `put(x, m)`: `Occupied`. Out: kind; old cells as pairs (a, y) (same old cell, i.e. connected
avoiding `x`), grouped by `nest_set`; the new cell. -/
def cPut : Code Formula Query :=
  code a2 [P, C] [P, C] [(lOccupied, .neg (pt P (.arg 0)))] []
    [(P, ⟨[], [.arg 0], tt⟩), (C, ⟨[], [.arg 0, .arg 1], tt⟩)]
    [kindQ P kBorn kMerge,
     ⟨[(32, .int), (33, .int)], [v 32, v 33],
       .conj (pt P (v 32)) (.conj (.neg (.eq (v 32) (.arg 0)))
         (.conj (reach P (.arg 0) (v 32) 40 41)
           (.conj (pt P (v 33)) (.disj (.eq (v 32) (v 33)) (reachX P (v 32) (v 33) 42 43)))))⟩,
     ⟨[(34, .int)], [v 34], inCell P (.arg 0) (v 34) 44 45⟩]

/-- `update(x, m)`: `Absent`; the delta is always empty (no output). -/
def cUpdate : Code Formula Query :=
  code a2 [C] [P, C] [(lAbsent, pt P (.arg 0))]
    [(C, ⟨[(30, .int)], [.arg 0, v 30], ctr C (.arg 0) (v 30)⟩)]
    [(C, ⟨[], [.arg 0, .arg 1], tt⟩)] []

/-- `del(x)`: `Absent`. Out (post-state): kind; the old cell (`x` and every cell adjacent to it);
the new cells as pairs (a, y) with `a` adjacent to `x`, grouped by `nest_set`. -/
def cDel : Code Formula Query :=
  code a1 [P, C] [P, C] [(lAbsent, pt P (.arg 0))]
    [(P, ⟨[], [.arg 0], tt⟩), (C, ⟨[(30, .int)], [.arg 0, v 30], ctr C (.arg 0) (v 30)⟩)] []
    [kindQ P kDied kSplit,
     ⟨[(32, .int)], [v 32],
       .disj (.eq (v 32) (.arg 0))
         (.ex 33 .int (.conj (pt P (v 33)) (.conj (adjT (.arg 0) (v 33)) (inCell P (v 33) (v 32) 40 41))))⟩,
     ⟨[(34, .int), (35, .int)], [v 34, v 35],
       .conj (pt P (v 34)) (.conj (adjT (.arg 0) (v 34)) (inCell P (v 34) (v 35) 42 43))⟩]

/-- `value(x)`: `[y := Σ_{z,m}[m : Ctr(z,m) ∧ z ∈ cell(x)]]`. -/
def cValue : Code Formula Query :=
  code a1 [] [P, C] [(lAbsent, pt P (.arg 0))] [] []
    [⟨[], [v 50], .letSum 50 [(51, .int), (52, .int)] (v 52)
      (.conj (ctr C (v 51) (v 52)) (inCell P (.arg 0) (v 51) 53 54)) tt⟩]

/-- `cell(x)`: the member set. -/
def cCell : Code Formula Query :=
  code a1 [] [P] [(lAbsent, pt P (.arg 0))] [] [] [⟨[(30, .int)], [v 30], inCell P (.arg 0) (v 30) 31 32⟩]

/-- `same(x, y) : Bool`. -/
def cSame : Code Formula Query :=
  code a2 [] [P] [(lAbsent, pt P (.arg 0)), (lAbsent, pt P (.arg 1))] [] []
    [⟨[(30, .bool)], [v 30],
      .disj (.conj (.eq (v 30) (.const (.bool true))) (inCell P (.arg 0) (.arg 1) 31 32))
        (.conj (.eq (v 30) (.const (.bool false))) (.neg (inCell P (.arg 0) (.arg 1) 31 32)))⟩]

/-- `diameter(x)` for `d = 1`: `max − min` of the cell (for general `d`, the maximum over the
coordinates of the coordinate spread, which equals the maximal pairwise `‖·‖∞`). -/
def cDiam : Code Formula Query :=
  code a1 [] [P] [(lAbsent, pt P (.arg 0))] [] []
    [⟨[(30, .int), (31, .int)], [.sub (v 30) (v 31)],
      .conj (inCell P (.arg 0) (v 30) 40 41) (.conj (inCell P (.arg 0) (v 31) 42 43)
        (.neg (.ex 32 .int (.conj (inCell P (.arg 0) (v 32) 44 45)
          (.disj (.lt (v 30) (v 32)) (.lt (v 32) (v 31)))))))⟩]

/-- `count_cells()` as an M-obs observer query: the number of points that are the least of
their cell. -/
def qCount : Query :=
  ⟨[], [v 50], .letSum 50 [(51, .int)] (ci 1)
    (.conj (pt P (v 51)) (.neg (.ex 52 .int (.conj (.lt (v 52) (v 51)) (reach P (v 51) (v 52) 53 54))))) tt⟩

end heads

/-! ## The registering meta-commit -/

def SP : Nat := 1000
def SC : Nat := 1001
def sub : List (Nat × PH) := [(SP, .ph 0 0), (SC, .ph 0 1)]

def ops : List (MetaOpP Formula Query) :=
  [.register [[.int], [.int, .int]] .frozen,
   .installOpS (cPut SP SC) sub, .installOpS (cUpdate SP SC) sub, .installOpS (cDel SP SC) sub,
   .installOpS (cValue SP SC) sub, .installOpS (cCell SP) sub, .installOpS (cSame SP) sub,
   .installOpS (cDiam SP) sub,
   .seal (.ph 0 0) (.ph 1 0), .seal (.ph 0 0) (.ph 3 0),
   .seal (.ph 0 1) (.ph 1 0), .seal (.ph 0 1) (.ph 2 0), .seal (.ph 0 1) (.ph 3 0)]

def Mi : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- Heads 7 (`Pt`), 8 (`Ctr`); programs 9 `put`, 10 `update`, 11 `del`, 12 `value`, 13 `cell`,
14 `same`, 15 `diameter`. -/
def s0 : St :=
  ⟨[.rel 7 1 .frozen [.int], .rel 8 1 .frozen [.int, .int],
    .op 9 1 (cPut 7 8), .op 10 1 (cUpdate 7 8), .op 11 1 (cDel 7 8), .op 12 1 (cValue 7 8),
    .op 13 1 (cCell 7), .op 14 1 (cSame 7), .op 15 1 (cDiam 7),
    .seal 7 9, .seal 7 11, .seal 8 9, .seal 8 10, .seal 8 11],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩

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

def inv (σ : St) (o : Nat) (args : List AVal) : Res Formula Query := invoke Lr σ 2 o args [] zf

def put (σ : St) (x m : Int) := inv σ 9 [ai x, ai m]
def del (σ : St) (x : Int) := inv σ 11 [ai x]

def I (z : Int) : List Val := [.int z]
def I2 (a b : Int) : List Val := [.int a, .int b]

/-- Out decoded as I5's delta: (kind, list of old-group pairs or old cell, new cell or pairs). -/
def kindOf (r : Res Formula Query) : List (List Val) := (outs r).headD []

-- The run. Every step's state is computed from the previous one by `invoke`.
def t1 : St := nx (put s0 0 5)
def t2 : St := nx (put t1 5 1)
def t3 : St := nx (put t2 10 2)
def t4 : St := nx (put t3 3 4)
def t5 : St := nx (put t4 2 1)
def t6 : St := nx (put t5 7 0)
def t7 : St := nx (put t6 8 3)
def t8 : St := nx (del t7 5)

/-- `put(0,5)`: `Born({0})`. -/
theorem ex_put0 : outs (put s0 0 5) = [[[.str kBorn]], [], [I 0]] := by rfl
/-- `put(5,1)`: `Born({5})`; `put(10,2)`: `Born({10})`. -/
theorem ex_put5 : outs (put t1 5 1) = [[[.str kBorn]], [], [I 5]] := by rfl
theorem ex_put10 : outs (put t2 10 2) = [[[.str kBorn]], [], [I 10]] := by rfl
/-- `put(3,4)`: `Merge([{5}] → {3,5})`. -/
theorem ex_put3 : outs (put t3 3 4) = [[[.str kMerge]], [I2 5 5], [I 3, I 5]] ∨
    outs (put t3 3 4) = [[[.str kMerge]], [I2 5 5], [I 5, I 3]] := by decide
/-- `put(2,1)`: `Merge([{0},{3,5}] → {0,2,3,5})` (pairs of the old-cell equivalence). -/
theorem ex_put2_kind : kindOf (put t4 2 1) = [[.str kMerge]] := by rfl
theorem ex_put2_olds : ((outs (put t4 2 1))[1]!).length = 5 ∧
    I2 0 0 ∈ (outs (put t4 2 1))[1]! ∧ I2 3 5 ∈ (outs (put t4 2 1))[1]! ∧
    I2 5 3 ∈ (outs (put t4 2 1))[1]! ∧ I2 3 3 ∈ (outs (put t4 2 1))[1]! ∧
    I2 5 5 ∈ (outs (put t4 2 1))[1]! := by decide
theorem ex_put2_new : ((outs (put t4 2 1))[2]!).length = 4 ∧
    (∀ z ∈ [0, 2, 3, 5], I z ∈ (outs (put t4 2 1))[2]!) := by decide
/-- `put(7,0)`: `Merge([{0,2,3,5}] → {0,2,3,5,7})`. -/
theorem ex_put7 : kindOf (put t5 7 0) = [[.str kMerge]] ∧ ((outs (put t5 7 0))[1]!).length = 16 ∧
    ((outs (put t5 7 0))[2]!).length = 5 := by decide
/-- `put(8,3)`: `Merge([{0,2,3,5,7},{10}] → {0,2,3,5,7,8,10})`: 25 + 1 old pairs, 7 members. -/
theorem ex_put8 : kindOf (put t6 8 3) = [[.str kMerge]] ∧ ((outs (put t6 8 3))[1]!).length = 26 ∧
    I2 10 10 ∈ (outs (put t6 8 3))[1]! ∧ I2 0 10 ∉ (outs (put t6 8 3))[1]! ∧
    ((outs (put t6 8 3))[2]!).length = 7 := by decide

/-- After the last `put`: one cell of value 16; `count_cells() = 1`; `diameter(0) = 10`. -/
theorem ex_value16 : outs (inv t7 12 [ai 0]) = [[[.int 16]]] := by rfl
theorem ex_count1 : evalQ Hs (qCount 7) (progS t7.F [7]) ⟨[], [], [], .prin 0, none⟩ = [[.int 1]] := by decide +kernel
theorem ex_diam10 : outs (inv t7 15 [ai 0]) = [[[.int 10]]] := by decide +kernel

/-- `del(5)`: `Split({0,2,3,5,7,8,10} → [{0,2,3},{7,8,10}])`. -/
theorem ex_del5 : kindOf (del t7 5) = [[.str kSplit]] ∧
    ((outs (del t7 5))[1]!).length = 7 ∧ I 5 ∈ (outs (del t7 5))[1]! ∧
    ((outs (del t7 5))[2]!).length = 6 ∧ I2 3 0 ∈ (outs (del t7 5))[2]! ∧
    I2 3 2 ∈ (outs (del t7 5))[2]! ∧ I2 7 10 ∈ (outs (del t7 5))[2]! ∧
    I2 7 8 ∈ (outs (del t7 5))[2]! ∧ I2 3 7 ∉ (outs (del t7 5))[2]! := by decide

/-- After `del(5)`: `value(0) = 10`, `value(10) = 5`, `same(0,10) = false`, `count_cells() = 2`. -/
theorem ex_after_del : outs (inv t8 12 [ai 0]) = [[[.int 10]]] ∧ outs (inv t8 12 [ai 10]) = [[[.int 5]]] ∧
    outs (inv t8 14 [ai 0, ai 10]) = [[[.bool false]]] := by decide
theorem ex_count2 : evalQ Hs (qCount 7) (progS t8.F [7]) ⟨[], [], [], .prin 0, none⟩ = [[.int 2]] := by decide +kernel

/-- Failures: `put(3,9) = Occupied`, `del(4) = Absent` (on the state after the last `put`), and
the state is unchanged (FS-7: a failed invocation commits nothing). -/
theorem ex_fail : failOf (put t7 3 9) = some lOccupied ∧ failOf (del t7 4) = some lAbsent := by decide

/-- `update` returns no delta and changes the cell value only; `put(x,m); del(x)` restores `Ctr`
and `Pt` exactly (PO1 on the instance). -/
theorem ex_update : outs (inv t7 10 [ai 8, ai 13]) = [] ∧
    outs (inv (nx (inv t7 10 [ai 8, ai 13])) 12 [ai 0]) = [[[.int 26]]] := by decide
theorem ex_put_del : rows (nx (del (nx (put t3 20 9)) 20)).F 7 = rows t3.F 7 ∧
    rows (nx (del (nx (put t3 20 9)) 20)).F 8 = rows t3.F 8 := by decide

end Quintessence.Validation.V3.I5

#print axioms Quintessence.Validation.V3.I5.install_ok
#print axioms Quintessence.Validation.V3.I5.ex_put8
#print axioms Quintessence.Validation.V3.I5.ex_del5
#print axioms Quintessence.Validation.V3.I5.ex_after_del
