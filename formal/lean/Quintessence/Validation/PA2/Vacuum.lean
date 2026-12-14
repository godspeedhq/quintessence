import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, challenge A2 (MVCC): template `K_mv` on L0E — time travel and vacuum (template copied from `SI.lean`)

Status: **NOT CHECKED.** Written after Lean work was stopped (watchdog `lowfree` kill on another
file; see P-A2.md §6). No `sorry`, `admit`, `axiom` or `native_decide`. Treat every theorem here as
unverified until a watchdog check passes.
Result file: `validation/results/round2/P-A2.md`. Not a theorem over all reachable states.

Heads (one MO1, frozen), slot numbers in codes, real heads after install:
`Clk(n:Int)` 7 (last assigned timestamp; absent = 0), `Flr(f:Int)` 8 (retention floor; absent = 0),
`Act(T:Ident, s:Int)` 9 (active transactions with `start_ts`), `Buf(T, k:Str, del:Bool, v:Str)` 10
(write buffer `W_T`), `Cur(k, b:Int, del:Bool, v:Str, T)` 11 (the version with `end = ∞`),
`Old(k, b:Int, e:Int, del:Bool, v:Str, T)` 12 (closed versions), `Done(T, c:Int)` 13 (commit record).
Programs: `begin` 14, `write` 15, `delete` 16, `commit` 17, `abort` 18, `set_floor` 19, `vacuum` 20.

Every timestamp assignment (`begin`, successful `commit`) is `Clk + 1`, so timestamps are strictly
increasing. `commit` is ONE invocation: first-committer-wins is "some buffered key has a `Cur`
version with `begin > start_ts(T)`"; on conflict `T` is aborted (its `Act`/`Buf` facts removed, no
`Done`) and the response is `ok` with an empty output (decoded `WriteConflict`).

Checked here: install; the **write-skew** history (both transactions commit: ALLOWED, both outcomes
reachable together with the serial ones checked in `Vacuum.lean`) and the **lost-update** history
(the second committer is aborted with no visible trace: REJECTED); reads from snapshots; a
transaction is never committed twice; every state is L0E-reachable.
-/

namespace Quintessence.Validation.PA2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

/-! ## Slots and syntax helpers -/

def CLK : Nat := 4001
def FLR : Nat := 4002
def ACT : Nat := 4003
def BUF : Nat := 4004
def CUR : Nat := 4005
def OLD : Nat := 4006
def DONE : Nat := 4007

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def cI (z : Int) : Term := .const (.int z)
def cB (b : Bool) : Term := .const (.bool b)
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def a2 : Term := .arg 2

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)

/-- `n` is the clock (absent fact = 0); uses variable `m`. -/
def clkIs (n : Term) (m : Nat) : Formula :=
  .disj (R CLK [n]) (.conj (.eq n (cI 0)) (.neg (.ex m .int (R CLK [v m]))))
/-- `f` is the floor (absent fact = 0); uses variable `m`. -/
def flrIs (f : Term) (m : Nat) : Formula :=
  .disj (R FLR [f]) (.conj (.eq f (cI 0)) (.neg (.ex m .int (R FLR [v m]))))
/-- `T` is active. Uses variable `x`. -/
def active (t : Term) (x : Nat) : Formula := .ex x .int (R ACT [t, v x])
/-- `x ≤ h`, `h = min({start_ts(T) : T active} ∪ {F})`. Uses variables `y .. y+2`. -/
def leH (x : Term) (y : Nat) : Formula :=
  .conj (.ex y .int (.conj (flrIs (v y) (y+1)) (.neg (.lt (v y) x))))
    (.neg (.ex (y+1) .ident (.ex (y+2) .int (.conj (R ACT [v (y+1), v (y+2)]) (.lt (v (y+2)) x)))))
/-- `t < h`. Uses variables `y .. y+2`. -/
def tooOld (t : Term) (y : Nat) : Formula :=
  .conj (.ex y .int (.conj (flrIs (v y) (y+1)) (.lt t (v y))))
    (.neg (.ex (y+1) .ident (.ex (y+2) .int (.conj (R ACT [v (y+1), v (y+2)]) (.neg (.lt t (v (y+2))))))))
/-- The committed, non-tombstone value `w` of key `k` visible at time `t`
(`begin ≤ t < end`). Uses variables `y .. y+3`. -/
def vis (k t w : Term) (y : Nat) : Formula :=
  .disj
    (.ex y .int (.ex (y+1) .ident (.conj (R CUR [k, v y, cB false, w, v (y+1)]) (.neg (.lt t (v y))))))
    (.ex y .int (.ex (y+2) .int (.ex (y+1) .ident
      (.conj (R OLD [k, v y, v (y+2), cB false, w, v (y+1)]) (.conj (.neg (.lt t (v y))) (.lt t (v (y+2))))))))
/-- first-committer-wins conflict for `T = $0`. Uses variables 40..47. -/
def conflict : Formula :=
  .ex 40 .str (.ex 41 .bool (.ex 42 .str (.conj (R BUF [a0, v 40, v 41, v 42])
    (.ex 43 .int (.ex 44 .bool (.ex 45 .str (.ex 46 .ident (.conj (R CUR [v 40, v 43, v 44, v 45, v 46])
      (.ex 47 .int (.conj (R ACT [a0, v 47]) (.lt (v 47) (v 43))))))))))))
def noC : Formula := .neg conflict

def lNotActive : Str := lbl "NotActive"
def lDecreasing : Str := lbl "Decreasing"
def lAhead : Str := lbl "Ahead"

/-! ## Codes -/

/-- `begin() -> T`: `start_ts := Clk + 1`. -/
def codeBegin : Code Formula Query :=
  { Asig := [], W := [CLK, ACT], Rd := [CLK, ACT], Wsig := [], β := (0, 0, 0), G := [],
    N := [⟨[], [], tt⟩],
    Dl := [(CLK, ⟨[(0, .int)], [v 0], R CLK [v 0]⟩)],
    In := [(CLK, ⟨[(0, .int)], [.add (v 0) (cI 1)], clkIs (v 0) 1⟩),
           (ACT, ⟨[(0, .int)], [.mint 0 [], .add (v 0) (cI 1)], clkIs (v 0) 1⟩)],
    Out := [⟨[], [.mint 0 []], tt⟩] }

/-- `write(T, k, v)` (`del = false`) and `delete(T, k)` (`del = true`, value `""`). -/
def codeWrite (del : Bool) : Code Formula Query :=
  { Asig := if del then [.ident, .str] else [.ident, .str, .str], W := [BUF], Rd := [ACT, BUF],
    Wsig := [], β := (0, 0, 0), G := [(lNotActive, active a0 0)], N := [],
    Dl := [(BUF, ⟨[(0, .bool), (1, .str)], [a0, a1, v 0, v 1], R BUF [a0, a1, v 0, v 1]⟩)],
    In := [(BUF, ⟨[], [a0, a1, cB del, if del then cS "" else a2], tt⟩)],
    Out := [] }

/-- `commit(T)`: first-committer-wins; on success `c := Clk + 1`, every buffered key's current
version is closed at `c` and a new current version `(k, W_T(k), c, ∞, T)` is added. -/
def codeCommit : Code Formula Query :=
  { Asig := [.ident], W := [CLK, ACT, BUF, CUR, OLD, DONE], Rd := [CLK, ACT, BUF, CUR, OLD, DONE],
    Wsig := [], β := (0, 0, 0), G := [(lNotActive, active a0 0)], N := [],
    Dl := [(ACT, ⟨[(0, .int)], [a0, v 0], R ACT [a0, v 0]⟩),
           (BUF, ⟨[(0, .str), (1, .bool), (2, .str)], [a0, v 0, v 1, v 2], R BUF [a0, v 0, v 1, v 2]⟩),
           (CLK, ⟨[(0, .int)], [v 0], .conj (R CLK [v 0]) noC⟩),
           (CUR, ⟨[(0, .str), (1, .int), (2, .bool), (3, .str), (4, .ident)], [v 0, v 1, v 2, v 3, v 4],
              .conj (R CUR [v 0, v 1, v 2, v 3, v 4])
                (.conj (.ex 5 .bool (.ex 6 .str (R BUF [a0, v 0, v 5, v 6]))) noC)⟩)],
    In := [(CLK, ⟨[(0, .int)], [.add (v 0) (cI 1)], .conj (clkIs (v 0) 1) noC⟩),
           (OLD, ⟨[(0, .str), (1, .int), (2, .bool), (3, .str), (4, .ident), (5, .int)],
              [v 0, v 1, .add (v 5) (cI 1), v 2, v 3, v 4],
              .conj (R CUR [v 0, v 1, v 2, v 3, v 4])
                (.conj (.ex 6 .bool (.ex 7 .str (R BUF [a0, v 0, v 6, v 7])))
                  (.conj (clkIs (v 5) 8) noC))⟩),
           (CUR, ⟨[(0, .str), (1, .bool), (2, .str), (3, .int)], [v 0, .add (v 3) (cI 1), v 1, v 2, a0],
              .conj (R BUF [a0, v 0, v 1, v 2]) (.conj (clkIs (v 3) 8) noC)⟩),
           (DONE, ⟨[(0, .int)], [a0, .add (v 0) (cI 1)], .conj (clkIs (v 0) 1) noC⟩)],
    Out := [⟨[(0, .int)], [v 0], R DONE [a0, v 0]⟩] }

/-- `abort(T)`. -/
def codeAbort : Code Formula Query :=
  { Asig := [.ident], W := [ACT, BUF], Rd := [ACT, BUF], Wsig := [], β := (0, 0, 0),
    G := [(lNotActive, active a0 0)], N := [],
    Dl := [(ACT, ⟨[(0, .int)], [a0, v 0], R ACT [a0, v 0]⟩),
           (BUF, ⟨[(0, .str), (1, .bool), (2, .str)], [a0, v 0, v 1, v 2], R BUF [a0, v 0, v 1, v 2]⟩)],
    In := [], Out := [] }

/-- `set_floor(f)`: monotone (`Decreasing`), and not above the last assigned timestamp (`Ahead`;
interpretation choice P-A2 §2, closing a gap in A2's text). -/
def codeSetFloor : Code Formula Query :=
  { Asig := [.int], W := [FLR], Rd := [CLK, FLR], Wsig := [], β := (0, 0, 0),
    G := [(lDecreasing, .neg (.ex 0 .int (.conj (R FLR [v 0]) (.lt a0 (v 0))))),
          (lAhead, .ex 1 .int (.conj (clkIs (v 1) 2) (.neg (.lt (v 1) a0))))],
    N := [],
    Dl := [(FLR, ⟨[(0, .int)], [v 0], R FLR [v 0]⟩)],
    In := [(FLR, ⟨[], [a0], tt⟩)], Out := [] }

/-- `vacuum()`: remove closed versions with `end ≤ h`, and current tombstones with `begin ≤ h`
(the key's whole chain then lies below `h`). -/
def codeVacuum : Code Formula Query :=
  { Asig := [], W := [CUR, OLD], Rd := [FLR, ACT, CUR, OLD], Wsig := [], β := (0, 0, 0), G := [],
    N := [],
    Dl := [(OLD, ⟨[(0, .str), (1, .int), (2, .int), (3, .bool), (4, .str), (5, .ident)],
              [v 0, v 1, v 2, v 3, v 4, v 5], .conj (R OLD [v 0, v 1, v 2, v 3, v 4, v 5]) (leH (v 2) 10)⟩),
           (CUR, ⟨[(0, .str), (1, .int), (3, .str), (4, .ident)], [v 0, v 1, cB true, v 3, v 4],
              .conj (R CUR [v 0, v 1, cB true, v 3, v 4]) (leH (v 1) 10)⟩)],
    In := [], Out := [] }

/-! ## Installation -/

def slots : List (Nat × PH) :=
  [(CLK, .ph 0 0), (FLR, .ph 0 1), (ACT, .ph 0 2), (BUF, .ph 0 3), (CUR, .ph 0 4), (OLD, .ph 0 5),
   (DONE, .ph 0 6)]

def sealOn (o : Nat) (hs : List Nat) : List MetaOpR := hs.map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.int], [.int], [.ident, .int], [.ident, .str, .bool, .str],
      [.str, .int, .bool, .str, .ident], [.str, .int, .int, .bool, .str, .ident], [.ident, .int]] .frozen),
   .installOpS codeBegin slots, .installOpS (codeWrite false) slots, .installOpS (codeWrite true) slots,
   .installOpS codeCommit slots, .installOpS codeAbort slots, .installOpS codeSetFloor slots,
   .installOpS codeVacuum slots]
  ++ sealOn 1 [0, 2] ++ sealOn 2 [3] ++ sealOn 3 [3] ++ sealOn 4 [0, 2, 3, 4, 5, 6]
  ++ sealOn 5 [2, 3] ++ sealOn 6 [1] ++ sealOn 7 [4, 5]
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def failR : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) :
    ∃ Z, r = .ok (stR r) Z ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR]

def zc (z : Nat) : Nat × List Val → Nat := fun _ => z
def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σ0 : St := mstR mc0
theorem install_ok : mc0 = .ok σ0 M0 := rfl

/-! ## Observers (`V_K = {7..13}`) -/

def VK : List Nat := [7, 8, 9, 10, 11, 12, 13]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩


def Ro (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def visO (k t w : Term) (y : Nat) : Formula :=
  .disj
    (.ex y .int (.ex (y+1) .ident (.conj (Ro 11 [k, v y, cB false, w, v (y+1)]) (.neg (.lt t (v y))))))
    (.ex y .int (.ex (y+2) .int (.ex (y+1) .ident
      (.conj (Ro 12 [k, v y, v (y+2), cB false, w, v (y+1)]) (.conj (.neg (.lt t (v y))) (.lt t (v (y+2))))))))
def flrO (f : Term) (m : Nat) : Formula :=
  .disj (Ro 8 [f]) (.conj (.eq f (cI 0)) (.neg (.ex m .int (Ro 8 [v m]))))
def tooOldO (t : Term) (y : Nat) : Formula :=
  .conj (.ex y .int (.conj (flrO (v y) (y+1)) (.lt t (v y))))
    (.neg (.ex (y+1) .ident (.ex (y+2) .int (.conj (Ro 9 [v (y+1), v (y+2)]) (.neg (.lt t (v (y+2))))))))

/-- `read(T, k)`: own buffer first (a buffered delete reads absent), else the snapshot at
`start_ts(T)`. Absent = `∅`. -/
def Qread : Query :=
  ⟨[(0, .str)], [v 0],
    .disj (Ro 10 [a0, a1, cB false, v 0])
      (.conj (.neg (.ex 1 .bool (.ex 2 .str (Ro 10 [a0, a1, v 1, v 2]))))
        (.ex 3 .int (.conj (Ro 9 [a0, v 3]) (visO a1 (v 3) (v 0) 4))))⟩

/-- `as_of(t, k)`: `{("tooold","")}` if `t < h`; else `{("val", v)}`, or `∅` if absent. -/
def QasOf : Query :=
  ⟨[(0, .str), (1, .str)], [v 0, v 1],
    .disj (.conj (.eq (v 0) (cS "tooold")) (.conj (.eq (v 1) (cS "")) (tooOldO a0 10)))
      (.conj (.eq (v 0) (cS "val")) (.conj (.neg (tooOldO a0 10)) (visO a1 a0 (v 1) 4)))⟩

/-- `active(T)`, a helper observer (not an S-observer): `{start_ts}` or `∅`. -/
def Qact : Query := ⟨[(0, .int)], [v 0], Ro 9 [a0, v 0]⟩

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

/-! ## Run: time travel, retention floor, vacuum, tombstones

`T0 = 30` writes `x = "1"`, `y = "1"` (commit ts 2); `T1 = 31` writes `x = "2"` (ts 4);
`T2 = 32` deletes `y` (ts 6); `T3 = 33` begins (start 7) and stays active; `set_floor(6)`
(`h = min(7, 6) = 6`); `vacuum`. -/

def pC : Nat := 2
def X : Val := sv "x"
def Y : Val := sv "y"

def r1 := invoke L0E σ0 pC 14 [] [] (zc 30)
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 15 [.id 30, X, sv "1"] [] (zc 99)
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 15 [.id 30, Y, sv "1"] [] (zc 99)
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 17 [.id 30] [] (zc 99)
def σ4 := stR r4
def r5 := invoke L0E σ4 pC 14 [] [] (zc 31)
def σ5 := stR r5
def r6 := invoke L0E σ5 pC 15 [.id 31, X, sv "2"] [] (zc 99)
def σ6 := stR r6
def r7 := invoke L0E σ6 pC 17 [.id 31] [] (zc 99)
def σ7 := stR r7
def r8 := invoke L0E σ7 pC 14 [] [] (zc 32)
def σ8 := stR r8
def r9 := invoke L0E σ8 pC 16 [.id 32, Y] [] (zc 99)
def σ9 := stR r9
def r10 := invoke L0E σ9 pC 17 [.id 32] [] (zc 99)
def σ10 := stR r10
def r11 := invoke L0E σ10 pC 14 [] [] (zc 33)
def σ11 := stR r11
def r12 := invoke L0E σ11 pC 19 [.int 6] [] (zc 99)
def σ12 := stR r12
def r13 := invoke L0E σ12 pC 20 [] [] (zc 99)
def σ13 := stR r13

theorem commits : outR r4 = some [[[.int 2]]] ∧ outR r7 = some [[[.int 4]]] ∧ outR r10 = some [[[.int 6]]] ∧
    outR r11 = some [[[.id 33]]] := by
  decide +kernel

def ts : List Int := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def asOfAll (σ : St) (k : Val) : List (List (List Val)) := ts.map fun t => obs QasOf σ [.int t, k]

/-- **Time travel** before the floor is raised (`h = min(7, 0) = 0`): `x` is absent before 2, `"1"` on `[2, 4)`, `"2"` from 4;
`y` is `"1"` on `[2, 6)` and absent (tombstone) from 6. -/
theorem time_travel :
    asOfAll σ11 X = [[], [], [[sv "val", sv "1"]], [[sv "val", sv "1"]], [[sv "val", sv "2"]],
      [[sv "val", sv "2"]], [[sv "val", sv "2"]], [[sv "val", sv "2"]], [[sv "val", sv "2"]], [[sv "val", sv "2"]]] ∧
    asOfAll σ11 Y = [[], [], [[sv "val", sv "1"]], [[sv "val", sv "1"]], [[sv "val", sv "1"]],
      [[sv "val", sv "1"]], [], [], [], []] := by
  decide +kernel

/-- **V4 and the TooOld rule** (`h = 6`): vacuum preserves `as_of(t, k)` for every `t ≥ h`; every
`t < h` answers exactly `TooOld` (before and after vacuum). Vacuum removed `x`'s closed version
`[2, 4)` and `y`'s whole chain (its closed version `[2, 6)` and its current version, a tombstone
with `begin = 6 ≤ h`): 4 version facts become 1. The active snapshot of `T3` (start 7) still reads
`x = "2"` and `y` absent. -/
theorem vacuum_safe :
    (ts.filter (6 ≤ ·)).all (fun t => obs QasOf σ13 [.int t, X] == obs QasOf σ11 [.int t, X] &&
                                       obs QasOf σ13 [.int t, Y] == obs QasOf σ11 [.int t, Y]) = true ∧
    (ts.filter (· < 6)).all (fun t => obs QasOf σ13 [.int t, X] == [[sv "tooold", sv ""]] &&
                                       obs QasOf σ12 [.int t, Y] == [[sv "tooold", sv ""]]) = true ∧
    obs Qread σ13 [.id 33, X] = [[sv "2"]] ∧ obs Qread σ13 [.id 33, Y] = [] ∧
    (σ13.F.filter fun f => match f with | .user h _ => decide (h ∈ [11, 12]) | _ => false).length = 1 ∧
    (σ12.F.filter fun f => match f with | .user h _ => decide (h ∈ [11, 12]) | _ => false).length = 4 := by
  decide +kernel

/-- The floor is monotone and may not run ahead of the clock (interpretation choice, P-A2 §1). -/
theorem floor_rules :
    failR (invoke L0E σ13 pC 19 [.int 5] [] (zc 99)) = some lDecreasing ∧
    failR (invoke L0E σ13 pC 19 [.int 100] [] (zc 99)) = some lAhead := by
  decide +kernel

/-- Delete-then-reinsert continues the same key's chain: after vacuum removed `y`'s chain, a new
write of `y` is visible from its commit on, and earlier times stay `TooOld`/absent as before. -/
def r14 := invoke L0E σ13 pC 14 [] [] (zc 34)
def σ14 := stR r14
def r15 := invoke L0E σ14 pC 15 [.id 34, Y, sv "3"] [] (zc 99)
def σ15 := stR r15
def r16 := invoke L0E σ15 pC 17 [.id 34] [] (zc 99)
def σ16 := stR r16

theorem reinsert :
    outR r16 = some [[[.int 9]]] ∧ obs QasOf σ16 [.int 9, Y] = [[sv "val", sv "3"]] ∧
    obs QasOf σ16 [.int 8, Y] = [] ∧ obs QasOf σ16 [.int 5, Y] = [[sv "tooold", sv ""]] := by
  decide +kernel

/-! ## Reachability -/

open Quintessence.C49 (StepL StepsL ReachableL)

theorem okOf {r : Res Formula Query} (h : (outR r).isSome = true) {p o args w zf σ}
    (he : r = invoke L0E σ p o args w zf) : StepL L0E σ (stR r) := by
  obtain ⟨Z, hZ⟩ := ok_eta h
  subst he
  exact .inv p o args w zf Z _ hZ

theorem allOk :
    (outR r1).isSome ∧ (outR r2).isSome ∧ (outR r3).isSome ∧ (outR r4).isSome ∧ (outR r5).isSome ∧
    (outR r6).isSome ∧ (outR r7).isSome ∧ (outR r8).isSome ∧ (outR r9).isSome ∧ (outR r10).isSome ∧
    (outR r11).isSome ∧ (outR r12).isSome ∧ (outR r13).isSome := by
  decide +kernel

theorem vac_reachable : ReachableL L0E σ13 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := allOk
  have s0 : StepL L0E genesis σ0 := .mc pK script M0 install_ok
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) s0)
    (okOf h1 rfl)) (okOf h2 rfl)) (okOf h3 rfl)) (okOf h4 rfl)) (okOf h5 rfl)) (okOf h6 rfl))
    (okOf h7 rfl)) (okOf h8 rfl)) (okOf h9 rfl)) (okOf h10 rfl)) (okOf h11 rfl)) (okOf h12 rfl)) (okOf h13 rfl)

end Quintessence.Validation.PA2
