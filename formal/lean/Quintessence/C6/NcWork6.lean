import Quintessence.C6.NcInv6

/-!
# C6-K3 (positive half), piece 2a: `work_H` on Core6 in closed form

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3), FS-12.6 (`work_H`,
as `Coop6.workH6`). No new definition of a charge: `workH6` is C-6's, and this file only
**computes** it, for **every** logic state, in the three shapes it takes:

* `workH6_ok` — the invocation is admitted: `workH6 = workOk` (steps 2–4, 5, 6, 7, 9, 10);
* `workH6_fail` — a guard fails at step 5: steps 2–4 and 5;
* `workH6_malformed` — step 2 rejects: steps 2–4 only.

`workOk` is a sum of named pieces (`w24`, `w5`, `w6`, `w7`, `w9`, `w10`), each a function of the
data it reads, so that the congruence of piece 2b is proved piece by piece.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF cellsT)
open Quintessence.C5
open Quintessence.C45Cost (wCellsU)

section Pieces
variable (u : Nat) (H : Str → Str) (utv : Bool) (F : List (Fact Formula6 Query6)) (p o : Nat)
  (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (code : Code Formula6 Query6)

def w24 : Nat := inAllow u args + wCellsU u w + (dedup code.Rd).length

def w5 : Nat :=
  ((guardsRun6 (L6K H) code.G (progS F code.Rd) (P0of p args w)).map
    (fun g => costU6 u H g (progS F code.Rd) (P0of p args w))).sum

def w6 : Nat :=
  (code.N.map (fun q => costQU6 u H q (progS F code.Rd) (P0of p args w))).sum +
    (Zof (L6K H) code p args w zf F).length

def dlt : List (Fact Formula6 Query6) :=
  dedup (dmOf (L6K H) code p args w zf F ++ dpOf (L6K H) code p args w zf F)

def w7 : Nat :=
  ((usedE6 code code.Dl ++ usedE6 code code.In).map
    (fun e => costQU6 u H e.2 (progS F code.Rd) (P1of (L6K H) code p args w zf F))).sum +
  ((dlt H F p args w zf code).map (cellsF6 u)).sum

def w9 : Nat :=
  (((trig (L6K H) F (dmOf (L6K H) code p args w zf F) (dpOf (L6K H) code p args w zf F)).filter
    (fun e => !utv || decide (e.2.1 = SELF))).map
    (fun e => costU6 u H e.2.2 (conS F (FpOf (L6K H) code p args w zf F) (dmOf (L6K H) code p args w zf F)
      (dpOf (L6K H) code p args w zf F)) (conParams p o))).sum

def w10 : Nat :=
  (code.Out.map (fun q => costQU6 u H q (progS (FpOf (L6K H) code p args w zf F) code.Rd)
    (P1of (L6K H) code p args w zf F))).sum +
  ((dlt H F p args w zf code).map (fun f => 2 ^ arityF6 f)).sum

/-- `work_H` of an admitted invocation, as the sum of its steps. -/
def workOk : Nat :=
  w24 u args w code + w5 u H F p args w code + w6 u H F p args w zf code + w7 u H F p args w zf code +
    w9 u H utv F p o args w zf code + w10 u H F p args w zf code

end Pieces

section Shapes
variable (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula6 Query6) (p o : Nat)
  (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (code : Code Formula6 Query6)

theorem workH6_ok (hop : findOp σ.F o = some code) {σ' : State Formula6 Query6}
    {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke (L6K H) σ p o args w zf = .ok σ' Z outs) :
    workH6 u H utv σ p o args w zf = workOk u H utv σ.F p o args w zf code := by
  obtain ⟨code', hop', hws, htb, hall, hff, hadm, hH, hI, hB, hV, -, -, -⟩ := invoke_ok5 h
  rw [hop] at hop'; cases hop'
  unfold workH6 workOk w24 w5 w6 w7 w9 w10 dlt deltaOf6
  rw [hop]
  simp only [hws, htb, hall, hff, hadm, hH, hI, hB, hV, Bool.not_true, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, if_false, ne_eq, not_true_eq_false, or_self]

theorem workH6_fail (hop : findOp σ.F o = some code) (hws : wellShaped code args w = true)
    (htb : tooBig code σ.F args w = false) (hall : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    {l : Str} (hff : firstFail (L6K H) code.G (progS σ.F code.Rd) (P0of p args w) = some l) :
    workH6 u H utv σ p o args w zf = w24 u args w code + w5 u H σ.F p args w code := by
  unfold workH6 w24 w5
  rw [hop]
  simp only [hws, htb, hall, hff, Bool.not_true, Bool.false_or, Bool.or_false, Bool.false_eq_true, if_false]

theorem workH6_malformed (hop : findOp σ.F o = some code) (hws : wellShaped code args w = false) :
    workH6 u H utv σ p o args w zf = w24 u args w code := by
  unfold workH6 w24
  rw [hop]
  simp only [hws, Bool.not_false, Bool.true_or, if_true]

end Shapes

end Quintessence.C6.Coop
