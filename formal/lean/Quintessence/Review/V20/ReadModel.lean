/-!
# V20: C-6.4's SC-RM against V19's redo-log trace, and the observer read path (review check)

C-6.4 (Δ-P4, Fix 90) adds **SC-RM**: every backend program (`M.prog`, `M.prog^d`, recovery and
maintenance) takes the content of each block written since the last covering `ok` from process
memory, not from the visible image.

This file copies, verbatim, V3-C11's `FS`, `upd'`, `vis`, `write`, `wb`, `report` (as V19's
`StaleRead.lean` did) and checks two things.

1. **SC-RM closes V19-C1.** The same redo log, with the delayed program reading `tail` from
   process memory: under V19's eviction schedule recovery yields `[1, 2, 3, 4]`
   (`rm_v19_schedule`), and for **every** outcome of the two `tail` writebacks (ok, failed and kept,
   failed and evicted) it yields a prefix (`rm_all_prefix`). `[1, 2, 4]` does not occur.
2. **Observers are not in SC-RM's list.** A commit writes a record, `tail`, and a count block.
   The count's writeback fails and the page is evicted; the record and `tail` land. An observer
   evaluated between delayed commits, reading the visible image, sees count 2 with 3 records
   (`obs_mixed`), which no committed state has (`committed_consistent`); the error is reported
   only at the next flush (`obs_err_later`).
-/

namespace Quintessence.Review.V20

inductive Pol where
  | P1 | P2
  deriving DecidableEq, Repr

structure FS where
  disk : Nat → Nat
  cache : Nat → Option (Nat × Bool)
  errseq : Nat
  rep : Nat
  seen : Nat → Nat
  nfd : Nat
  pol : Pol

def upd' (f : Nat → α) (x : Nat) (a : α) : Nat → α := fun y => if y = x then a else f y

def vis (s : FS) (p : Nat) : Nat :=
  match s.cache p with
  | some (c, _) => c
  | none => s.disk p

def write (s : FS) (p d : Nat) : FS := { s with cache := upd' s.cache p (some (d, true)) }

def wb (s : FS) (p : Nat) (ok ev : Bool) : FS :=
  match s.cache p with
  | some (c, true) =>
    if ok then { s with disk := upd' s.disk p c, cache := upd' s.cache p (some (c, false)) }
    else { s with errseq := s.errseq + 1,
                  cache := upd' s.cache p (if ev then none else some (c, false)) }
  | _ => s

def report (s1 : FS) (fd : Nat) : FS × Bool :=
  if s1.errseq > s1.seen fd then
    ({ s1 with seen := upd' s1.seen fd s1.errseq, rep := max s1.rep s1.errseq }, false)
  else (s1, true)

/-! ### 1. SC-RM on V19's redo log -/

/-- Durable image denoting `[1, 2]` (tail 3), clean, one handle, P2 (as V19's `s0`). -/
def s0 : FS :=
  { disk := fun p => if p = 0 then 3 else if p = 1 then 101 else if p = 2 then 102 else 0,
    cache := fun _ => none, errseq := 0, rep := 0, seen := fun _ => 0, nfd := 1, pol := .P2 }

/-- The delayed program under SC-RM: `tail` comes from process memory `m` (the logical image),
not from `vis`. Returns the new file-system state and the new in-memory `tail`. -/
def progM (s : FS) (m c : Nat) : FS × Nat :=
  (write (write s m (100 + c)) 0 (m + 1), m + 1)

def replay (d : Nat → Nat) : List Nat :=
  (List.range (d 0 - 1)).map (fun i => d (i + 1) - 100)

/-- V19's schedule: commit 3; record 3 lands; the `tail` writeback fails and the page is evicted;
commit 4 (reading `tail = 4` from memory); both of its writebacks succeed. -/
def rmRun : FS :=
  let r1 := progM s0 3 3
  let s2 := wb (wb r1.1 3 true false) 0 false true
  let r3 := progM s2 r1.2 4
  wb (wb r3.1 4 true false) 0 true false

theorem rm_v19_schedule : replay rmRun.disk = [1, 2, 3, 4] := by decide

/-- Every outcome of the two `tail` writebacks (`ok`, failed-kept, failed-evicted), records
landing. -/
def rmRunG (ok3 ev3 ok4 ev4 : Bool) : FS :=
  let r1 := progM s0 3 3
  let s2 := wb (wb r1.1 3 true false) 0 ok3 ev3
  let r3 := progM s2 r1.2 4
  wb (wb r3.1 4 true false) 0 ok4 ev4

theorem rm_all_prefix : ∀ a b c d : Bool,
    replay (rmRunG a b c d).disk ∈ [[1, 2], [1, 2, 3], [1, 2, 3, 4]] := by decide

/-! ### 2. An observer reading the visible image between delayed commits -/

/-- As `s0`, plus a count block 5 holding the number of records (2). -/
def t0 : FS :=
  { s0 with disk := fun p => if p = 0 then 3 else if p = 1 then 101 else if p = 2 then 102
                             else if p = 5 then 2 else 0 }

/-- A delayed commit under SC-RM that also maintains the count block. -/
def progC (s : FS) (m c : Nat) : FS × Nat :=
  (write (write (write s m (100 + c)) 0 (m + 1)) 5 c, m + 1)

/-- Commit 3; record and `tail` land; the count's writeback fails and the page is evicted. -/
def obsRun : FS :=
  let r1 := progC t0 3 3
  wb (wb (wb r1.1 3 true false) 0 true false) 5 false true

/-- An observer that reads the visible image: (count block, number of records by `tail`). -/
def obsVis (s : FS) : Nat × Nat := (vis s 5, vis s 0 - 1)

/-- The observer sees count 2 with 3 records. -/
theorem obs_mixed : obsVis obsRun = (2, 3) := by decide

/-- In both committed states (before and after commit 3, logically) count = number of records. -/
theorem committed_consistent : obsVis t0 = (2, 2) ∧ obsVis (progC t0 3 3).1 = (3, 3) := by decide

/-- The failure is reported only at the next flush through fd 0. -/
theorem obs_err_later : (report obsRun 0).2 = false := by decide

end Quintessence.Review.V20
