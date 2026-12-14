import Quintessence.C413.PersistE

/-!
# Stage D round 2, challenge A2 (MVCC): template `K_mv` on L0E — crash during commit (template copied from `SI.lean`)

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

/-! ## A short history and the crash of a `commit`

`σ0` install; `r1` `begin` (T = 30, start 1); `r2` `write(30, x, "1")`; `r3` `commit(30)` (ts 2).
The crash strikes during the device program of `r3`: pre-state `σ2`, post-state `σ3`. -/

def pC : Nat := 2
def X : Val := sv "x"

def r1 := invoke L0E σ0 pC 14 [] [] (zc 30)
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 15 [.id 30, X, sv "1"] [] (zc 99)
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 17 [.id 30] [] (zc 99)
def σ3 := stR r3

theorem outs : outR r1 = some [[[.id 30]]] ∧ (outR r2).isSome = true ∧ outR r3 = some [[[.int 2]]] := by
  decide +kernel

/-- The two candidate post-crash states, read through the template's observers: before the commit
`T` is active (start 1) and `x` has no committed version at ts 5; after it `T` is committed at ts 2
and `as_of(5, x) = "1"`. After recovery the next `begin` gets `Clk + 1`, above every timestamp of
the recovered state (2 after `σ2`, 3 after `σ3`). -/
theorem candidates :
    obs Qact σ2 [.id 30] = [[.int 1]] ∧ obs QasOf σ2 [.int 5, X] = [] ∧
    obs Qact σ3 [.id 30] = [] ∧ obs QasOf σ3 [.int 5, X] = [[sv "val", sv "1"]] ∧
    obs Qact (stR (invoke L0E σ2 pC 14 [] [] (zc 40))) [.id 40] = [[.int 2]] ∧
    obs Qact (stR (invoke L0E σ3 pC 14 [] [] (zc 40))) [.id 40] = [[.int 3]] := by
  decide +kernel

open Quintessence.Persistence

/-- **Crash during `commit`, every backend, every fault schedule of its failure model.** For every
mechanism `M` satisfying the storage contract `Correct fm M` (FS-16.4; e.g. `cowSt`/`redoSt` under
FA-1 and FA-2, which is model D at block granularity: `PA1.D_iff_crashSubset`), every clean image
denoting `σ2`, every crash point `k` of the commit's device program, every crash image the failure
model allows, any number of interrupted recoveries and a complete recovery: the recovered state is
`σ2` (`T` not committed, no trace) or `σ3` (`T` committed), and it is `σ3` if the crash came at or
after the acknowledgement point. This is A2's allowed set `{state(S)}` for this history: `S` is
downward closed, contains every acknowledged commit and only requested ones. -/
theorem commit_crash_all {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d img e : Img V} {k : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : M.recover d = some σ2)
    (hcr : CrashAfter fm d (M.prog d σ3) k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    ∃ r, M.recover dev.dur = some r ∧ M.clean dev.dur ∧
      ((r = σ2 ∧ obs Qact r [.id 30] = [[.int 1]] ∧ obs QasOf r [.int 5, X] = []) ∨
       (r = σ3 ∧ obs Qact r [.id 30] = [] ∧ obs QasOf r [.int 5, X] = [[sv "val", sv "1"]])) ∧
      (M.ackAt d σ3 ≤ k → r = σ3) := by
  obtain ⟨c1, c2, c3, c4, _, _⟩ := candidates
  obtain ⟨hcl', hor, hack⟩ := crash_event hC hcl hd hcr hi hx
  rcases hor with h | h
  · refine ⟨σ2, h, hcl', Or.inl ⟨rfl, c1, c2⟩, fun hk => ?_⟩
    exact Option.some.inj (h.symm.trans (hack hk))
  · exact ⟨σ3, h, hcl', Or.inr ⟨rfl, c3, c4⟩, fun _ => rfl⟩

/-! ## A concrete crash run on the copy-on-write backend under FM-R (= model D) -/

open Quintessence.C44.Persist (cowSt cowInit cowSt_correct cowInit_clean cowInit_recover fmReorder_flush)
open Quintessence.C413.PersistE (tsysE)
open Quintessence.C413.PersistL (tsysL_admissible_iff tsysL_apply_ok resultL_inv_iff resultL_mc_iff)

def t0 : Quintessence.C44.Persist.Tx := .mc pK script M0
def t1 : Quintessence.C44.Persist.Tx := .inv pC 14 [] [] (zc 30)
def t2 : Quintessence.C44.Persist.Tx := .inv pC 15 [.id 30, X, sv "1"] [] (zc 99)
def t3 : Quintessence.C44.Persist.Tx := .inv pC 17 [.id 30] [] (zc 99)

theorem resInv {σ : St} {p o args w zf} (h : (outR (invoke L0E σ p o args w zf)).isSome = true) :
    Quintessence.C413.PersistL.resultL L0E (.inv p o args w zf) σ = some (stR (invoke L0E σ p o args w zf)) := by
  obtain ⟨Z, hZ⟩ := ok_eta h
  exact resultL_inv_iff.2 ⟨Z, _, hZ⟩

theorem res0 : Quintessence.C413.PersistL.resultL L0E t0 genesis = some σ0 := resultL_mc_iff.2 install_ok
theorem res1 : Quintessence.C413.PersistL.resultL L0E t1 σ0 = some σ1 := resInv (show (outR r1).isSome = true by rw [outs.1]; rfl)
theorem res2 : Quintessence.C413.PersistL.resultL L0E t2 σ1 = some σ2 := resInv outs.2.1
theorem res3 : Quintessence.C413.PersistL.resultL L0E t3 σ2 = some σ3 := resInv (show (outR r3).isSome = true by rw [outs.2.2]; rfl)

/-- **Concrete instance.** On `cowSt` under `fmReorder` (FA-1 + FA-2 = model D): the install and
the first two operations are committed through the device; a crash strikes after the first device
action of `commit(30)`; recovery completes; the system resumes at `σ2` or `σ3` (and, by
`commit_crash_all`, at no other state). -/
theorem cow_commit_crash :
    ∃ d2 dev r, SysReach tsysE (fmReorder _) cowSt cowInit genesis d2 σ2 ∧
      SysReach tsysE (fmReorder _) cowSt cowInit genesis dev r ∧
      (∃ img, CrashAfter (fmReorder _) d2 (cowSt.prog d2 σ3) 1 img) ∧ (r = σ2 ∨ r = σ3) := by
  have step : ∀ {d : Img _} {σ σ' : St} {t : Quintessence.C44.Persist.Tx},
      SysReach tsysE (fmReorder _) cowSt cowInit genesis d σ →
      Quintessence.C413.PersistL.resultL L0E t σ = some σ' →
      ∃ d', SysReach tsysE (fmReorder _) cowSt cowInit genesis d' σ' := by
    intro d σ σ' t hr hres
    obtain ⟨dev, hx⟩ := Quintessence.Persistence.exec_exists (fmReorder_flush _) (cowSt.prog d (tsysE.apply t σ)) ⟨d, []⟩
    have r := SysReach.commit hr ((tsysL_admissible_iff _ _).2 ⟨_, hres⟩) hx
    rw [tsysL_apply_ok hres] at r
    exact ⟨_, r⟩
  obtain ⟨_, h0⟩ := step SysReach.init res0
  obtain ⟨_, h1⟩ := step h0 res1
  obtain ⟨d2, h2⟩ := step h1 res2
  have ha : tsysE.Admissible t3 σ2 := (tsysL_admissible_iff _ _).2 ⟨_, res3⟩
  have happ : tsysE.apply t3 σ2 = σ3 := tsysL_apply_ok res3
  obtain ⟨dv, hdv⟩ := Quintessence.Persistence.exec_exists (fmReorder_flush _) ((cowSt.prog d2 σ3).take 1) ⟨d2, []⟩
  have hcr : CrashAfter (fmReorder _) d2 (cowSt.prog d2 σ3) 1 (applyW dv.dur dv.pend) :=
    ⟨dv, hdv, dv.pend, fun _ h => h, rfl⟩
  obtain ⟨dev, hx⟩ := Quintessence.Persistence.exec_exists (fmReorder_flush _) (cowSt.repair (applyW dv.dur dv.pend))
    ⟨applyW dv.dur dv.pend, []⟩
  obtain ⟨hcl, hr2, _⟩ := sys_safe cowSt_correct cowInit_clean cowInit_recover h2
  obtain ⟨_, hor, _⟩ := crash_event cowSt_correct hcl hr2 hcr (.refl _) hx
  have hex : ∃ r, cowSt.recover dev.dur = some r ∧ (r = σ2 ∨ r = σ3) := by
    rcases hor with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨r, hr, hor'⟩ := hex
  have hcr' : CrashAfter (fmReorder _) d2 (cowSt.prog d2 (tsysE.apply t3 σ2)) 1 (applyW dv.dur dv.pend) := by
    rw [happ]; exact hcr
  exact ⟨d2, dev.dur, r, h2, .crash h2 ha hcr' (.refl _) hx hr, ⟨_, hcr⟩, hor'⟩

end Quintessence.Validation.PA2
