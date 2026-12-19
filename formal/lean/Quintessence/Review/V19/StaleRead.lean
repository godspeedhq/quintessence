/-!
# V19: a stale read inside an epoch breaks D1 under C-6.3's FA-1′ (review counterexample)

C-6.3 (Δ-P4, "Why this closes R17-C3") argues that, **within an epoch**, a failed writeback
"is reported to the implementation's own open handles at their next flush, which triggers SC-8
and a recovery before any read that would matter". SC-DR constrains reads only after a recovery.

V3-C11's model lets a page whose writeback failed be evicted (`wb … false true`, or `wb … false
false` followed by `evict`). A later read then returns the **old durable** content, not the value
the process wrote. Under a delayed class there is no flush between commits, so a backend program
that reads its own image can read a stale block before any `err` is reported.

This file copies, verbatim, the parts of V3-C11's file-system model that the trace needs
(`FS`, `upd'`, `vis`, `write`, `wb`, `report`, from
`Quintessence/Validation/V3/C11/Model.lean`), because that module is not built here.

The backend is a minimal redo log: block 0 holds `tail` (the next free block), and record `c`
is the value `100 + c`. A delayed program for commit `c` reads `tail` from the image, writes
the record at `tail`, then writes `tail + 1` to block 0. Recovery replays blocks `1 .. tail-1`.
Exact images give a prefix (`exact_read_prefix`). With the eviction, recovery yields commits
`[1, 2, 4]`, which is not a prefix of `[1, 2, 3, 4]`: D1 fails (`stale_read_breaks_prefix`),
although the `err` is reported at the next flush (`err_reported_later`) and visible content
equals durable content when recovery reads the image (`converged_at_recovery`, so SC-DR holds).
-/

namespace Quintessence.Review.V19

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

/-! ### The redo-log backend -/

/-- Durable image denoting commits `[1, 2]`: tail 3, records at blocks 1 and 2. Clean cache;
one handle (fd 0) open, `seen 0 = 0`, policy P2. -/
def s0 : FS :=
  { disk := fun p => if p = 0 then 3 else if p = 1 then 101 else if p = 2 then 102 else 0,
    cache := fun _ => none, errseq := 0, rep := 0, seen := fun _ => 0, nfd := 1, pol := .P2 }

/-- The delayed program of commit `c`: reads `tail` from the (visible) image, writes the
record, then advances `tail`. No flush. -/
def progD (s : FS) (c : Nat) : FS :=
  let t := vis s 0
  write (write s t (100 + c)) 0 (t + 1)

/-- Recovery: replay the records `1 .. tail-1` of the durable image. -/
def replay (d : Nat → Nat) : List Nat :=
  (List.range (d 0 - 1)).map (fun i => d (i + 1) - 100)

/-! ### Exact reads: a prefix -/

/-- Commit 3; its `tail` writeback fails but the page stays cached (`ev = false`); commit 4;
both writebacks then succeed. -/
def exactRun : FS :=
  let s1 := progD s0 3
  let s2 := wb (wb s1 3 true false) 0 false false
  let s3 := progD s2 4
  wb (wb (wb s3 4 true false) 0 true false) 3 true false

theorem exact_read_prefix : replay exactRun.disk = [1, 2, 3, 4] := by decide

/-! ### Eviction after the failed writeback: not a prefix -/

/-- Commit 3; record 3 lands; the `tail` writeback fails and the page is evicted
(V3-C11's `wb … false true`); commit 4 reads the stale `tail` and overwrites block 3;
both of its writebacks succeed. -/
def staleRun : FS :=
  let s1 := progD s0 3
  let s2 := wb (wb s1 3 true false) 0 false true
  let s3 := progD s2 4
  wb (wb s3 3 true false) 0 true false

/-- Commit 4's program read the old `tail`. -/
theorem stale_tail_read :
    vis (wb (wb (progD s0 3) 3 true false) 0 false true) 0 = 3 := by decide

/-- Recovery yields `[1, 2, 4]`: commit 4 applied without commit 3. -/
theorem stale_read_breaks_prefix : replay staleRun.disk = [1, 2, 4] := by decide

/-- The failure is reported only at the next flush through fd 0, after commit 4. -/
theorem err_reported_later : (report staleRun 0).2 = false := by decide

/-- When recovery reads the image, visible content equals durable content on every block
the run touched, so SC-DR's convergence holds and does not help. -/
theorem converged_at_recovery :
    ∀ p, p < 6 → vis staleRun p = staleRun.disk p := by decide

end Quintessence.Review.V19
