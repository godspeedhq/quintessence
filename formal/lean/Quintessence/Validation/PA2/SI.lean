import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, challenge A2 (MVCC snapshot isolation): template `K_mv` on L0E — SI runs

Status: **Partly kernel-checked.** One watchdog run (peak 8 915 MB, 421 s) checked every theorem
except `install_ok`, which then used `decide` (no `Decidable` instance for `MRes`) and was changed to
`rfl` afterwards (C9's form); that edit was **not re-checked**, because Lean work was stopped when a
later check was killed for low free RAM (see P-A2.md §6). The theorems `r*_out`, `ws_*`, `lu_*`,
`never_twice`, `allOk` were kernel-checked (`decide +kernel`) in that run; `si_reachable` was
elaborated against the failed `install_ok` and so is not certified. No `sorry`, `admit`, `axiom` or
`native_decide`.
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

/-! ## Run: setup, write skew, lost update -/

def pC : Nat := 2
def X : Val := sv "x"
def Y : Val := sv "y"

-- setup: T0 = 30 writes x = y = "1" and commits at ts 2
def r1 := invoke L0E σ0 pC 14 [] [] (zc 30)
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 15 [.id 30, X, sv "1"] [] (zc 99)
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 15 [.id 30, Y, sv "1"] [] (zc 99)
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 17 [.id 30] [] (zc 99)
def σ4 := stR r4
-- write skew: T1 = 31 (start 3), T2 = 32 (start 4); disjoint write sets
def r5 := invoke L0E σ4 pC 14 [] [] (zc 31)
def σ5 := stR r5
def r6 := invoke L0E σ5 pC 14 [] [] (zc 32)
def σ6 := stR r6
def r7 := invoke L0E σ6 pC 15 [.id 31, X, sv "0"] [] (zc 99)
def σ7 := stR r7
def r8 := invoke L0E σ7 pC 15 [.id 32, Y, sv "0"] [] (zc 99)
def σ8 := stR r8
def r9 := invoke L0E σ8 pC 17 [.id 31] [] (zc 99)
def σ9 := stR r9
def r10 := invoke L0E σ9 pC 17 [.id 32] [] (zc 99)
def σ10 := stR r10

theorem r1_out : outR r1 = some [[[.id 30]]] := by decide +kernel
theorem r4_out : outR r4 = some [[[.int 2]]] := by decide +kernel
theorem r5_out : outR r5 = some [[[.id 31]]] := by decide +kernel
theorem r6_out : outR r6 = some [[[.id 32]]] := by decide +kernel

/-- Both write-skew readers see `x = y = "1"` in their snapshots, and their own writes. -/
theorem ws_reads :
    obs Qread σ8 [.id 31, X] = [[sv "0"]] ∧ obs Qread σ8 [.id 31, Y] = [[sv "1"]] ∧
    obs Qread σ8 [.id 32, X] = [[sv "1"]] ∧ obs Qread σ8 [.id 32, Y] = [[sv "0"]] := by
  decide +kernel

/-- **Write skew is ALLOWED**: both commit (ts 5 and 6). -/
theorem ws_both_commit : outR r9 = some [[[.int 5]]] ∧ outR r10 = some [[[.int 6]]] := by
  decide +kernel

/-- After write skew, `x = y = "0"`: an outcome no serial order produces from `x = y = "1"` when
each transaction writes only if it read both as `"1"` and the other as `"1"`. -/
theorem ws_final :
    obs QasOf σ10 [.int 6, X] = [[sv "val", sv "0"]] ∧ obs QasOf σ10 [.int 6, Y] = [[sv "val", sv "0"]] ∧
    obs QasOf σ10 [.int 4, X] = [[sv "val", sv "1"]] ∧ obs QasOf σ10 [.int 1, X] = [] := by
  decide +kernel

-- lost update: T3 = 33 (start 7), T4 = 34 (start 8), both write x
def r11 := invoke L0E σ10 pC 14 [] [] (zc 33)
def σ11 := stR r11
def r12 := invoke L0E σ11 pC 14 [] [] (zc 34)
def σ12 := stR r12
def r13 := invoke L0E σ12 pC 15 [.id 33, X, sv "a"] [] (zc 99)
def σ13 := stR r13
def r14 := invoke L0E σ13 pC 15 [.id 34, X, sv "b"] [] (zc 99)
def σ14 := stR r14
def r15 := invoke L0E σ14 pC 17 [.id 33] [] (zc 99)
def σ15 := stR r15
def r16 := invoke L0E σ15 pC 17 [.id 34] [] (zc 99)
def σ16 := stR r16

/-- **Lost update is REJECTED**: the first committer commits at ts 9; the second is aborted
(`ok` with empty output, decoded `WriteConflict`), is no longer active, its buffer is gone, and
the clock did not advance (the next `begin` gets 10, checked in `lu_no_trace`). -/
theorem lu_rejected :
    outR r15 = some [[[.int 9]]] ∧ outR r16 = some [[]] ∧
    obs Qact σ16 [.id 34] = [] ∧ obs Qread σ16 [.id 34, X] = [] ∧
    obs QasOf σ16 [.int 9, X] = [[sv "val", sv "a"]] := by
  decide +kernel

/-- Non-members of the committed set leave no visible trace: the state after the aborted commit
has the same `Cur`/`Old`/`Done`/`Clk` facts as before it. -/
theorem lu_no_trace :
    (σ16.F.filter fun f => match f with | .user h _ => decide (h ∈ [7, 11, 12, 13]) | _ => false) =
    (σ15.F.filter fun f => match f with | .user h _ => decide (h ∈ [7, 11, 12, 13]) | _ => false) := by
  decide +kernel

/-- A transaction is never committed twice; an aborted one cannot commit. -/
theorem never_twice :
    failR (invoke L0E σ16 pC 17 [.id 33] [] (zc 99)) = some lNotActive ∧
    failR (invoke L0E σ16 pC 17 [.id 34] [] (zc 99)) = some lNotActive := by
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
    (outR r11).isSome ∧ (outR r12).isSome ∧ (outR r13).isSome ∧ (outR r14).isSome ∧
    (outR r15).isSome ∧ (outR r16).isSome := by
  decide +kernel

theorem si_reachable : ReachableL L0E σ16 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := allOk
  have s0 : StepL L0E genesis σ0 := .mc pK script M0 install_ok
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail
    (.tail (.tail (.tail (.tail (.refl _) s0)
    (okOf h1 rfl)) (okOf h2 rfl)) (okOf h3 rfl)) (okOf h4 rfl)) (okOf h5 rfl)) (okOf h6 rfl))
    (okOf h7 rfl)) (okOf h8 rfl)) (okOf h9 rfl)) (okOf h10 rfl)) (okOf h11 rfl)) (okOf h12 rfl))
    (okOf h13 rfl)) (okOf h14 rfl)) (okOf h15 rfl)) (okOf h16 rfl)

end Quintessence.Validation.PA2
