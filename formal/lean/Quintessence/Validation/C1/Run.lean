import Quintessence.Validation.C1.Template

/-!
# Stage D, challenge C1 (bitemporal relation): a concrete run on the faithful machine `L0E`

Status: **Machine-checked (closed terms, kernel evaluation).** Every commit is evaluated by
`C49.metaCommitRL L0E` / `C43.invoke L0E`; observer answers are `evalQC` (= `L0E.evalQ`) on
`progS F V_K` (A4's left side before decoding by `set`).

Run A (tuple key `"e" = [101]`):
1. `assert(("e",1), [0,∞))` at tt 1;
2. `retract(("e",1), [2,∞))` at tt 2 — splits the valid interval, closes the old belief;
3. `assert(("e",2), [2,∞))` at tt 3 (no key conflict);
4. `correct(("e",1) → ("e",2), [0,2))` at tt 4.

Checks: snapshots at several `(x, y)`; `asOf` is coalesced (`("e",2)` over `[0,∞)` at tt 4, from
two fragments); past beliefs are unchanged by later operations (transaction-time immutability,
on this run); explicit failures `stale`, `empty`, `key`.

Run B: two fragments `[0,2)` and `[2,∞)` asserted at the same tt 1 — a different fact set, the
same `asOf(1)` as run A after step 1: the observers see the denotation, not the fragmentation.
-/

set_option maxRecDepth 200000

namespace Quintessence.Validation.C1

open Quintessence.C43 Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

def pK : Nat := 1
def M0 : List Nat := [7, 8, 9, 10, 11, 12]
/-- `θ`: `CLK = 7, CUR = 8, HIST = 9, assert = 10, retract = 11, correct = 12`. -/
def VK : List Nat := [7, 8, 9]
/-- `θ`: template slots ↦ installed heads (the instantiation applied to observer queries, FS-14 A4 `Q_q[θ]`). -/
def θ : Nat → Nat := fun n => if n = CLK then 7 else if n = CUR then 8 else if n = HIST then 9 else n

def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK script M0
def σ0 : St := stOfM mc0
theorem install_ok : mc0 = .ok σ0 M0 := okM_eq (by decide +kernel)

def z0 : Nat × List Val → Nat := fun _ => 0
def e : Val := .str [101]
/-- `(k, a, lo, hi, inf, now)`. -/
def iv (a lo hi : Int) (inf : Bool) (now : Int) : List Val := [e, .int a, .int lo, .int hi, .bool inf, .int now]
def step (σ : St) (o : Nat) (args : List Val) : Res Formula Query := invoke L0E σ 2 o args [] z0

def r1 := step σ0 10 (iv 1 0 0 true 1)
def σ1 := stOfR r1
theorem r1_ok : r1 = .ok σ1 (zOfR r1) (outsOfR r1) := okR_eq (by decide +kernel)
def r2 := step σ1 11 (iv 1 2 0 true 2)
def σ2 := stOfR r2
theorem r2_ok : r2 = .ok σ2 (zOfR r2) (outsOfR r2) := okR_eq (by decide +kernel)
def r3 := step σ2 10 (iv 2 2 0 true 3)
def σ3 := stOfR r3
theorem r3_ok : r3 = .ok σ3 (zOfR r3) (outsOfR r3) := okR_eq (by decide +kernel)
def r4 := step σ3 12 [e, .int 1, e, .int 2, .int 0, .int 2, .bool false, .int 4]
def σ4 := stOfR r4
theorem r4_ok : r4 = .ok σ4 (zOfR r4) (outsOfR r4) := okR_eq (by decide +kernel)

def snap (σ : St) (x y : Int) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qSnapshot) (progS σ.F VK) (obsParams [.int x, .int y])
def asOf (σ : St) (x : Int) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qAsOf) (progS σ.F VK) (obsParams [.int x])

/-- Snapshots of the final state at several bitemporal points. -/
theorem snapshots :
    snap σ4 1 3 = [[e, .int 1]] ∧ snap σ4 2 3 = [] ∧ snap σ4 2 1 = [[e, .int 1]] ∧
    snap σ4 3 3 = [[e, .int 2]] ∧ snap σ4 3 0 = [[e, .int 1]] ∧ snap σ4 4 0 = [[e, .int 2]] ∧
    snap σ4 0 0 = [] := by decide +kernel

/-- `asOf` is coalesced: at tt 4, `("e",2)` is believed on `[0,∞)` (stored as two fragments). -/
theorem asOf_final :
    asOf σ4 1 = [[e, .int 1, .int 0, .int 0, .bool true]] ∧
    setEqB (asOf σ4 3) [[e, .int 1, .int 0, .int 2, .bool false], [e, .int 2, .int 2, .int 2, .bool true]] = true ∧
    asOf σ4 4 = [[e, .int 2, .int 0, .int 0, .bool true]] := by decide +kernel

/-- **Transaction-time immutability on this run**: the belief at each earlier tt is what it was
when that tt was current. -/
theorem immutable :
    setEqB (asOf σ1 1) (asOf σ4 1) = true ∧ setEqB (asOf σ2 2) (asOf σ4 2) = true ∧
    setEqB (asOf σ3 3) (asOf σ4 3) = true := by decide +kernel

/-! ### Failures -/

theorem fail_stale : step σ4 10 (iv 1 0 0 true 3) = .fail staleL := by decide +kernel
theorem fail_empty : step σ4 11 (iv 2 2 2 false 5) = .fail emptyL := by decide +kernel
/-- At tt 3, `("e",1)` is believed on `[0,2)`; asserting `("e",2)` on `[1,∞)` would give two
tuples with key `"e"` at valid time 1. -/
theorem fail_key : step σ2 10 (iv 2 1 0 true 3) = .fail keyL := by decide +kernel

/-! ### Run B: other fragments, same denotation -/

def s1 := stOfR (step σ0 10 (iv 1 0 2 false 1))
def s2r := step s1 10 (iv 1 2 0 true 1)
def s2 := stOfR s2r
theorem s2_ok : s2r = .ok s2 (zOfR s2r) (outsOfR s2r) := okR_eq (by decide +kernel)

theorem representation_not_identity :
    rows s2.F 8 ≠ rows σ1.F 8 ∧ setEqB (asOf s2 1) (asOf σ1 1) = true ∧ setEqB (asOf s2 5) (asOf σ1 5) = true := by decide +kernel

/-! ### Reachability on the faithful machine -/

theorem reach4 : ReachableL L0E σ4 :=
  .tail (.tail (.tail (.tail (.tail (.refl _) (.mc pK script M0 install_ok))
    (.inv _ _ _ [] _ _ _ r1_ok)) (.inv _ _ _ [] _ _ _ r2_ok)) (.inv _ _ _ [] _ _ _ r3_ok))
    (.inv _ _ _ [] _ _ _ r4_ok)

end Quintessence.Validation.C1
