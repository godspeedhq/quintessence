import Quintessence.Validation.C3.Template

/-!
# Stage D, challenge C3 (Count-Min sketch): a concrete run on the faithful machine `L0E`

Status: **Machine-checked (closed terms).** Every commit below is evaluated by the faithful
machine of the frozen candidate C-4.12 v1: `C49.metaCommitRL L0E` and `C43.invoke L0E`
(`L0E = C412.L0E`, the corrected-TC, corrected-cost machine). Observer answers are
`evalQC` (= `L0E.evalQ`) on `progS F V_K` with observer parameters (FS-14 A4's left side
before decoding). Shape: `w = 2`, `d = 2`, `c = 2`, `a = 2` (`U = {0,1}²`).

* `install_ok`, `reach8`: the script is admitted from genesis; the final state is
  `ReachableL L0E` (built from those commits only).
* the stream `(0,0)×3, (1,1)×2, (1,0)×1` gives `estimate(1,1) = 3 > f(1,1) = 2` (one-sided
  error, a real collision), `estimate(0,0) = 3 = f(0,0)`, `total = 6`;
* `merge` of two sketches with the same table gives the entrywise sum (`estimate(0,0) = 4`,
  `total = 7`); `merge` with a sketch of a different table fails `incompat` (partiality);
* `update` with a symbol outside the alphabet fails `badItem`; a negative count fails
  `negative`; `new` with a table that is not a total function fails `badTable`;
* `same` (the challenge's identity) is true of a sketch and itself and false of two sketches
  with equal tables but different matrices.
-/

set_option maxRecDepth 200000

namespace Quintessence.Validation.C3

open Quintessence.C43 Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

def P0 : Shape := ⟨2, 2, 2, 2⟩
def pK : Nat := 1
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13]

/-- Instantiated heads and programs (`θ`): `SK = 7`, `TAB = 8`, `CNT = 9`, `TOT = 10`,
`new = 11`, `update = 12`, `merge = 13`. -/
def VK : List Nat := [7, 8, 9, 10]
/-- `θ`: template slots ↦ installed heads (the instantiation applied to observer queries, FS-14 A4 `Q_q[θ]`). -/
def θ : Nat → Nat := fun n => if n = SK then 7 else if n = TAB then 8 else if n = CNT then 9 else if n = TOT then 10 else n

def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK (script P0) M0
def σ0 : St := stOfM mc0

theorem install_ok : mc0 = .ok σ0 M0 := okM_eq (by decide +kernel)

/-- Tabulation table `T₁`: row 1 `h₁(x) = (x₁ + x₂) mod 2`; row 2 `h₂(x) = 1 − x₁`. -/
def T1 : List (Nat × List Val) :=
  [(0, [.int 1, .int 1, .int 0, .int 0]), (0, [.int 1, .int 1, .int 1, .int 1]),
   (0, [.int 1, .int 2, .int 0, .int 0]), (0, [.int 1, .int 2, .int 1, .int 1]),
   (0, [.int 2, .int 1, .int 0, .int 1]), (0, [.int 2, .int 1, .int 1, .int 0]),
   (0, [.int 2, .int 2, .int 0, .int 0]), (0, [.int 2, .int 2, .int 1, .int 0])]

/-- A different table `T₂` (row 1 `h₁(x) = x₁`). -/
def T2 : List (Nat × List Val) :=
  [(0, [.int 1, .int 1, .int 0, .int 0]), (0, [.int 1, .int 1, .int 1, .int 1]),
   (0, [.int 1, .int 2, .int 0, .int 0]), (0, [.int 1, .int 2, .int 1, .int 0]),
   (0, [.int 2, .int 1, .int 0, .int 1]), (0, [.int 2, .int 1, .int 1, .int 0]),
   (0, [.int 2, .int 2, .int 0, .int 0]), (0, [.int 2, .int 2, .int 1, .int 0])]

/-- `T₁` with one entry missing: not a total function. -/
def Tbad : List (Nat × List Val) := T1.drop 1

/-- Allocator choices for `new` (two mints) and `merge` (one). -/
def zNew (s t : Nat) : Nat × List Val → Nat := fun e => if e.1 = 0 then s else t
def zOne (s : Nat) : Nat × List Val → Nat := fun _ => s

def upd (s : Nat) (x1 x2 n : Int) : List Val := [.id s, .int x1, .int x2, .int n]

def r1 := invoke L0E σ0 2 11 [] T1 (zNew 20 21)
def σ1 := stOfR r1
theorem r1_ok : r1 = .ok σ1 (zOfR r1) (outsOfR r1) := okR_eq (by decide +kernel)
/-- `new` returns the fresh sketch entity (decoder `single`). -/
theorem r1_out : outsOfR r1 = [[[.id 20]]] := by decide +kernel

def r2 := invoke L0E σ1 2 12 (upd 20 0 0 3) [] (zOne 0)
def σ2 := stOfR r2
theorem r2_ok : r2 = .ok σ2 (zOfR r2) (outsOfR r2) := okR_eq (by decide +kernel)
def r3 := invoke L0E σ2 3 12 (upd 20 1 1 2) [] (zOne 0)
def σ3 := stOfR r3
theorem r3_ok : r3 = .ok σ3 (zOfR r3) (outsOfR r3) := okR_eq (by decide +kernel)
def r4 := invoke L0E σ3 2 12 (upd 20 1 0 1) [] (zOne 0)
def σ4 := stOfR r4
theorem r4_ok : r4 = .ok σ4 (zOfR r4) (outsOfR r4) := okR_eq (by decide +kernel)

def est (σ : St) (s : Nat) (x1 x2 : Int) : List (List Val) :=
  Quintessence.C48.evalQC (Query.ren θ (qEstimate P0)) (progS σ.F VK) (obsParams [.id s, .int x1, .int x2])
def tot (σ : St) (s : Nat) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qTotal) (progS σ.F VK) (obsParams [.id s])
def same (σ : St) (s1 s2 : Nat) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qSame) (progS σ.F VK) (obsParams [.id s1, .id s2])

/-- **One-sided error, concretely**: `f(1,1) = 2` but `(1,1)` collides with `(0,0)` in row 1 and
with `(1,0)` in row 2, so the estimate is `3`; `(0,0)` is estimated exactly; `(0,1)`, never
updated, is estimated `1` (a false positive: `(0,1)` hits row-1 cell 1 and row-2 cell 1); the total is maintained exactly. -/
theorem estimates_σ4 :
    est σ4 20 1 1 = [[.int 3]] ∧ est σ4 20 0 0 = [[.int 3]] ∧ est σ4 20 0 1 = [[.int 1]] ∧
    tot σ4 20 = [[.int 6]] := by decide +kernel

/-- The counter matrix of sketch 20 after the three updates: rows sum to `total = 6`. -/
theorem matrix_σ4 : setEqB ((rows σ4.F 9).filter (fun t => t.head? = some (.id 20)))
    [[.id 20, .int 1, .int 0, .int 5], [.id 20, .int 1, .int 1, .int 1],
     [.id 20, .int 2, .int 0, .int 3], [.id 20, .int 2, .int 1, .int 3]] = true := by decide +kernel

/-! ### Failures are explicit labels, and leave the state unchanged -/

theorem upd_badItem : invoke L0E σ4 2 12 (upd 20 0 5 1) [] (zOne 0) = .fail badItemL := by decide +kernel
theorem upd_negative : invoke L0E σ4 2 12 (upd 20 0 0 (-1)) [] (zOne 0) = .fail negativeL := by decide +kernel
theorem upd_absent : invoke L0E σ4 2 12 (upd 21 0 0 1) [] (zOne 0) = .fail absentL := by decide +kernel
theorem new_badTable : invoke L0E σ4 2 11 [] Tbad (zNew 30 31) = .fail badTableL := by decide +kernel

/-! ### Merge: a fresh sketch, entrywise sum, defined only on compatible pairs -/

def r5 := invoke L0E σ4 2 11 [] T1 (zNew 22 23)
def σ5 := stOfR r5
theorem r5_ok : r5 = .ok σ5 (zOfR r5) (outsOfR r5) := okR_eq (by decide +kernel)
def r6 := invoke L0E σ5 2 12 (upd 22 0 0 1) [] (zOne 0)
def σ6 := stOfR r6
theorem r6_ok : r6 = .ok σ6 (zOfR r6) (outsOfR r6) := okR_eq (by decide +kernel)

/-- Same table, different matrices: not the same sketch; a sketch is the same as itself. -/
theorem same_σ6 : same σ6 20 22 = [] ∧ same σ6 20 20 = [[]] := by decide +kernel

def r7 := invoke L0E σ6 2 13 [.id 20, .id 22] [] (zOne 24)
def σ7 := stOfR r7
theorem r7_ok : r7 = .ok σ7 (zOfR r7) (outsOfR r7) := okR_eq (by decide +kernel)
theorem r7_out : outsOfR r7 = [[[.id 24]]] := by decide +kernel

/-- `merge` is the sketch of `f₁ + f₂`: `(0,0)` now has `3 + 1 = 4`, total `6 + 1 = 7`; the
operands are unchanged. -/
theorem merged_σ7 :
    est σ7 24 0 0 = [[.int 4]] ∧ tot σ7 24 = [[.int 7]] ∧ est σ7 20 0 0 = [[.int 3]] ∧
    tot σ7 22 = [[.int 1]] := by decide +kernel

def r8 := invoke L0E σ7 2 11 [] T2 (zNew 25 26)
def σ8 := stOfR r8
theorem r8_ok : r8 = .ok σ8 (zOfR r8) (outsOfR r8) := okR_eq (by decide +kernel)

/-- **Compatibility is enforced**: a sketch with another table cannot be merged. -/
theorem merge_incompat : invoke L0E σ8 2 13 [.id 20, .id 25] [] (zOne 27) = .fail incompatL := by decide +kernel

/-! ### Reachability on the faithful machine -/

theorem reach8 : ReachableL L0E σ8 :=
  .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _)
    (.mc pK (script P0) M0 install_ok))
    (.inv 2 11 [] T1 _ _ _ r1_ok))
    (.inv 2 12 _ [] _ _ _ r2_ok))
    (.inv 3 12 _ [] _ _ _ r3_ok))
    (.inv 2 12 _ [] _ _ _ r4_ok))
    (.inv 2 11 [] T1 _ _ _ r5_ok))
    (.inv 2 12 _ [] _ _ _ r6_ok))
    (.inv 2 13 _ [] _ _ _ r7_ok))
    (.inv 2 11 [] T2 _ _ _ r8_ok)

end Quintessence.Validation.C3
