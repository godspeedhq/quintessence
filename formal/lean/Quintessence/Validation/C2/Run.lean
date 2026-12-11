import Quintessence.Validation.C2.Template

/-!
# Stage D, challenge C2 (RGA): a concrete run on the faithful machine `L0E`

Status: **Machine-checked (closed terms, kernel evaluation).** Every commit is evaluated by
`C49.metaCommitRL L0E` / `C43.invoke L0E`; observer answers are `evalQC` (= `L0E.evalQ`) on
`progS F V_K` (A4's left side before decoding; the decoder `seq(1)` orders by the first column).

Scenario (values `"a" = [97]`, `"b" = [98]`, `"c" = [99]`):
1. replicas 1 and 2; replica 1 inserts `a` at the root → id `(1,1)`; `merge(2, 1)`;
2. **concurrently** replica 1 inserts `b` after `a` → `(2,1)` and replica 2 inserts `c` after `a` →
   `(3,2)`. Intention preservation: each new value is directly after `a` locally;
3. `merge(1,2)`, `merge(2,1)`: both replicas read `[a, c, b]` (concurrent inserts at the same
   origin in descending id order) and have equal element sets — convergence;
4. replica 1 deletes `b`; the delete message is delivered to replica 2: both read `[a, c]`, and the
   tombstone stays in both element sets (identity ≠ visible sequence);
5. replica 3 receives `c`'s message **before** its origin `a`: it is buffered (not dropped, not
   applied); delivering `a` drains the buffer: replica 3 reads `[a, c]`;
6. failures are explicit labels: unknown origin, unknown id, unknown message, existing replica.
-/

set_option maxRecDepth 200000

namespace Quintessence.Validation.C2

open Quintessence.C43 Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

def pK : Nat := 1
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
/-- `θ`: `CTR = 7, REP = 8, LOGV = 9, LOGD = 10, HAS = 11, TOMB = 12, BUF = 13, GRANK = 14`;
`addReplica = 15, insertAfter = 16, delete = 17, deliver = 18, merge = 19`. -/
def VK : List Nat := [7, 8, 9, 10, 11, 12, 13, 14]
/-- `θ`: template slots ↦ installed heads (the instantiation applied to observer queries, FS-14 A4 `Q_q[θ]`). -/
def θ : Nat → Nat := fun n => if n = CTR then 7 else if n = REP then 8 else if n = LOGV then 9 else if n = LOGD then 10 else if n = HAS then 11 else if n = TOMB then 12 else if n = BUF then 13 else if n = GRANK then 14 else n

def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK script M0
def σ0 : St := stOfM mc0
theorem install_ok : mc0 = .ok σ0 M0 := okM_eq (by decide +kernel)

def z0 : Nat × List Val → Nat := fun _ => 0
def sa : Val := .str [97]
def sb : Val := .str [98]
def sc : Val := .str [99]

def step (σ : St) (p o : Nat) (args : List Val) : Res Formula Query := invoke L0E σ p o args [] z0

def r1 := step σ0 2 15 [.int 1]
def σ1 := stOfR r1
theorem r1_ok : r1 = .ok σ1 (zOfR r1) (outsOfR r1) := okR_eq (by decide +kernel)
def r2 := step σ1 3 15 [.int 2]
def σ2 := stOfR r2
theorem r2_ok : r2 = .ok σ2 (zOfR r2) (outsOfR r2) := okR_eq (by decide +kernel)
def r3 := step σ2 2 16 [.int 1, .int 0, .int 0, sa]
def σ3 := stOfR r3
theorem r3_ok : r3 = .ok σ3 (zOfR r3) (outsOfR r3) := okR_eq (by decide +kernel)
/-- `insertAfter` returns the fresh id `(1, 1)`. -/
theorem r3_out : outsOfR r3 = [[[.int 1, .int 1]]] := by decide +kernel
def r4 := step σ3 3 19 [.int 2, .int 1]
def σ4 := stOfR r4
theorem r4_ok : r4 = .ok σ4 (zOfR r4) (outsOfR r4) := okR_eq (by decide +kernel)
def r5 := step σ4 2 16 [.int 1, .int 1, .int 1, sb]
def σ5 := stOfR r5
theorem r5_ok : r5 = .ok σ5 (zOfR r5) (outsOfR r5) := okR_eq (by decide +kernel)
def r6 := step σ5 3 16 [.int 2, .int 1, .int 1, sc]
def σ6 := stOfR r6
theorem r6_ok : r6 = .ok σ6 (zOfR r6) (outsOfR r6) := okR_eq (by decide +kernel)
theorem r5_r6_out : outsOfR r5 = [[[.int 2, .int 1]]] ∧ outsOfR r6 = [[[.int 3, .int 2]]] := by decide +kernel

def rd (σ : St) (r : Int) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qRead) (progS σ.F VK) (obsParams [.int r])
def els (σ : St) (r : Int) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qElems) (progS σ.F VK) (obsParams [.int r])
def buf (σ : St) (r : Int) : List (List Val) := Quintessence.C48.evalQC (Query.ren θ qBuf) (progS σ.F VK) (obsParams [.int r])

/-- **Divergence and intention preservation**: each replica sees its own new value directly
after `a` (ranks are global DFS ranks; `seq(1)` orders by them). -/
theorem diverged :
    setEqB (rd σ6 1) [[.int 1, sa], [.int 3, sb]] = true ∧
    setEqB (rd σ6 2) [[.int 1, sa], [.int 2, sc]] = true := by decide +kernel

def r7 := step σ6 2 19 [.int 1, .int 2]
def σ7 := stOfR r7
theorem r7_ok : r7 = .ok σ7 (zOfR r7) (outsOfR r7) := okR_eq (by decide +kernel)
def r8 := step σ7 3 19 [.int 2, .int 1]
def σ8 := stOfR r8
theorem r8_ok : r8 = .ok σ8 (zOfR r8) (outsOfR r8) := okR_eq (by decide +kernel)

/-- **Convergence**: after the two merges both replicas read `a, c, b` (`c = (3,2)` before
`b = (2,1)`: descending id order among `a`'s children) and have the same element set. -/
theorem converged :
    setEqB (rd σ8 1) [[.int 1, sa], [.int 2, sc], [.int 3, sb]] = true ∧
    setEqB (rd σ8 2) [[.int 1, sa], [.int 2, sc], [.int 3, sb]] = true ∧
    setEqB (els σ8 1) (els σ8 2) = true := by decide +kernel

def r9 := step σ8 2 17 [.int 1, .int 2, .int 1]
def σ9 := stOfR r9
theorem r9_ok : r9 = .ok σ9 (zOfR r9) (outsOfR r9) := okR_eq (by decide +kernel)
def r10 := step σ9 3 18 [.int 2, .bool false, .int 2, .int 1]
def σ10 := stOfR r10
theorem r10_ok : r10 = .ok σ10 (zOfR r10) (outsOfR r10) := okR_eq (by decide +kernel)

/-- **Tombstones**: both read `a, c`; `b` is still in both element sets, flagged deleted. -/
theorem deleted :
    setEqB (rd σ10 1) [[.int 1, sa], [.int 2, sc]] = true ∧
    setEqB (rd σ10 2) [[.int 1, sa], [.int 2, sc]] = true ∧
    [.int 3, .int 2, .int 1, sb, .bool true] ∈ els σ10 2 ∧
    setEqB (els σ10 1) (els σ10 2) = true := by decide +kernel

/-- Deleting an already deleted element is a no-op (idempotent). -/
theorem delete_idem : stOfR (step σ10 2 17 [.int 1, .int 2, .int 1]) = σ10 := by decide +kernel

def r11 := step σ10 4 15 [.int 3]
def σ11 := stOfR r11
theorem r11_ok : r11 = .ok σ11 (zOfR r11) (outsOfR r11) := okR_eq (by decide +kernel)
def r12 := step σ11 4 18 [.int 3, .bool true, .int 3, .int 2]
def σ12 := stOfR r12
theorem r12_ok : r12 = .ok σ12 (zOfR r12) (outsOfR r12) := okR_eq (by decide +kernel)

/-- **Buffering**: `c` arrives before its origin `a`: buffered, not applied. -/
theorem buffered : rd σ12 3 = [] ∧ buf σ12 3 = [[.bool true, .int 3, .int 2]] := by decide +kernel

def r13 := step σ12 4 18 [.int 3, .bool true, .int 1, .int 1]
def σ13 := stOfR r13
theorem r13_ok : r13 = .ok σ13 (zOfR r13) (outsOfR r13) := okR_eq (by decide +kernel)

/-- **Causal drain**: delivering `a` applies `a` and the buffered `c`. -/
theorem drained : setEqB (rd σ13 3) [[.int 1, sa], [.int 2, sc]] = true ∧ buf σ13 3 = [] := by decide +kernel

/-! ### Failure labels (the state is unchanged on failure, FS-2.8) -/

theorem fail_origin : step σ13 2 16 [.int 1, .int 9, .int 9, sa] = .fail unknownOriginL := by decide +kernel
theorem fail_unknown : step σ13 2 17 [.int 1, .int 9, .int 9] = .fail unknownL := by decide +kernel
theorem fail_msg : step σ13 2 18 [.int 1, .bool true, .int 9, .int 9] = .fail unknownMsgL := by decide +kernel
theorem fail_exists : step σ13 2 15 [.int 1] = .fail existsL := by decide +kernel
theorem fail_noReplica : step σ13 2 16 [.int 7, .int 0, .int 0, sa] = .fail noReplicaL := by decide +kernel

/-! ### Reachability on the faithful machine -/

theorem reach13 : ReachableL L0E σ13 :=
  .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail
    (.tail (.refl _) (.mc pK script M0 install_ok))
    (.inv _ _ _ [] _ _ _ r1_ok)) (.inv _ _ _ [] _ _ _ r2_ok)) (.inv _ _ _ [] _ _ _ r3_ok))
    (.inv _ _ _ [] _ _ _ r4_ok)) (.inv _ _ _ [] _ _ _ r5_ok)) (.inv _ _ _ [] _ _ _ r6_ok))
    (.inv _ _ _ [] _ _ _ r7_ok)) (.inv _ _ _ [] _ _ _ r8_ok)) (.inv _ _ _ [] _ _ _ r9_ok))
    (.inv _ _ _ [] _ _ _ r10_ok)) (.inv _ _ _ [] _ _ _ r11_ok)) (.inv _ _ _ [] _ _ _ r12_ok))
    (.inv _ _ _ [] _ _ _ r13_ok)

end Quintessence.Validation.C2
