/-!
# V3-C11: fsync error semantics ("fsyncgate") — S-level model

Status: **Machine-checked** (no `sorry`, no `native_decide`). Challenge-specific; does **not**
import the C-5 machine. It is the S-level (FS-13) semantics of the construction in
`validation/results/round3/V3-C11.md`.

* The file-system model: `disk`, `cache` (content, dirty), `errseq`, per-fd `seen`, the open
  policies P1/P2, `write`, `read` (the visible view), `writeback` (Ok / EIO, with and without
  eviction: both variants), `fsync`, `evict`, `crash`. Model invariants 1–3: `disk_only_ok_wb`,
  `wb_eio_clean`, `fsync_reports_once`.
* Obligation 1: `crash_reads_disk`, `ident_both_views` (equal visible view, different durable view,
  distinguished by `crash; read`).
* Obligation 2: `naive_retry_loses` (write; fsync → EIO; fsync → Ok; ack; crash: data absent).
* Obligation 3: `ryw_not_durable` (read returns the new data after a successful fsync; crash loses it).
* Obligation 4: the fatal-error protocol, **for every schedule** of environment writebacks (any
  outcome, either variant), evictions, foreign fsyncs and crashes: `proto_inv_step`,
  `proto_sound` (no acknowledged record is ever absent from the durable view).
* Obligation 5: `p1_reopen_misses` (a fresh fd under P1 misses the error), `p2_reopen_sees`
  (under P2 the first opener sees it), `p2_consumed_misses` (under P2 it is missed if another fd
  saw it first).
* Obligation 6: the O_DIRECT model, `dio_inv` (the two views never differ), `dio_ack_durable`.
* The example run, steps 1–7: `ex_*`.
-/

namespace Quintessence.Validation.V3.C11

inductive Pol where
  | P1 | P2
  deriving DecidableEq, Repr

/-- One file. Pages are `Nat`; contents are `Nat` (OLD = 1, NEW = 2). -/
structure FS where
  disk : Nat → Nat
  cache : Nat → Option (Nat × Bool)   -- (content, dirty)
  errseq : Nat
  rep : Nat                           -- the largest errseq value reported to some fd
  seen : Nat → Nat                    -- per fd
  nfd : Nat
  pol : Pol

def upd' (f : Nat → α) (x : Nat) (a : α) : Nat → α := fun y => if y = x then a else f y

/-- The visible view. -/
def vis (s : FS) (p : Nat) : Nat :=
  match s.cache p with
  | some (c, _) => c
  | none => s.disk p

/-- `open(file)` under the policy; returns the new fd. -/
def openF (s : FS) : FS × Nat :=
  let sn := match s.pol with
    | .P1 => s.errseq
    | .P2 => if s.rep ≥ s.errseq then s.errseq else s.errseq - 1
  ({ s with seen := upd' s.seen s.nfd sn, nfd := s.nfd + 1 }, s.nfd)

def write (s : FS) (p d : Nat) : FS := { s with cache := upd' s.cache p (some (d, true)) }

/-- `writeback(p)` with device outcome `ok`; on EIO the page is marked clean (`ev = false`) or
evicted (`ev = true`). Clean or absent pages are not written back. -/
def wb (s : FS) (p : Nat) (ok ev : Bool) : FS :=
  match s.cache p with
  | some (c, true) =>
    if ok then { s with disk := upd' s.disk p c, cache := upd' s.cache p (some (c, false)) }
    else { s with errseq := s.errseq + 1,
                  cache := upd' s.cache p (if ev then none else some (c, false)) }
  | _ => s

/-- `fsync(fd)`: write back every dirty page of `pgs` with the device outcomes `oc`, then report
EIO iff `errseq` has advanced past `seen[fd]`. Returns (state, Ok?). -/
def report (s1 : FS) (fd : Nat) : FS × Bool :=
  if s1.errseq > s1.seen fd then
    ({ s1 with seen := upd' s1.seen fd s1.errseq, rep := max s1.rep s1.errseq }, false)
  else (s1, true)

def fsync (s : FS) (pgs : List Nat) (oc : Nat → Bool) (fd : Nat) : FS × Bool :=
  report (pgs.foldl (fun s p => wb s p (oc p) false) s) fd

def evict (s : FS) (p : Nat) : FS :=
  match s.cache p with
  | some (_, false) => { s with cache := upd' s.cache p none }
  | _ => s

def crash (s : FS) : FS := { s with cache := fun _ => none }

/-! ### Model invariants -/

/-- Inv. 1: `disk[p]` changes only by a successful writeback. -/
theorem disk_only_ok_wb (s : FS) (p : Nat) (ev : Bool) : (wb s p false ev).disk = s.disk := by
  unfold wb; split
  · simp
  · rfl

theorem disk_write (s : FS) (p d : Nat) : (write s p d).disk = s.disk := rfl
theorem disk_evict (s : FS) (p : Nat) : (evict s p).disk = s.disk := by
  unfold evict; split <;> rfl
theorem disk_crash (s : FS) : (crash s).disk = s.disk := rfl

/-- Inv. 3: after a failed writeback the page is not dirty (so no later fsync retries it). -/
theorem wb_eio_clean (s : FS) (p : Nat) (ev : Bool) :
    ∀ c, (wb s p false ev).cache p ≠ some (c, true) := by
  intro c
  unfold wb; split
  · simp only [Bool.false_eq_true, if_false, upd']; cases ev <;> simp
  · rename_i h; intro h'; exact h c h'

/-- Inv. 2: an error increment is reported at most once per fd: after `fsync` returns EIO,
`seen[fd] = errseq`, so an immediate second fsync with no new error returns Ok. -/
theorem fsync_reports_once (s1 : FS) (fd : Nat) (h : (report s1 fd).2 = false) :
    (report s1 fd).1.seen fd = (report s1 fd).1.errseq := by
  unfold report at *
  split <;> simp_all [upd']

/-! ### Obligation 1: both views; identity includes both -/

theorem crash_reads_disk (s : FS) (p : Nat) : vis (crash s) p = s.disk p := rfl

def base : FS :=
  { disk := fun _ => 1, cache := fun _ => none, errseq := 0, rep := 0, seen := fun _ => 0,
    nfd := 1, pol := .P1 }

/-- Two states with the same visible view at page 0 and different durable views: a cached clean
"NEW" over disk "OLD" (after a failed writeback), and a clean "NEW" that reached the disk. They
are distinguished by `crash; read`. -/
def sA : FS := wb (write base 0 2) 0 false false
def sB : FS := wb (write base 0 2) 0 true false

theorem ident_both_views :
    vis sA 0 = vis sB 0 ∧ sA.disk 0 ≠ sB.disk 0 ∧ vis (crash sA) 0 ≠ vis (crash sB) 0 := by decide

/-! ### Obligation 2: naive retry is unsound -/

/-- `write; fsync → EIO; fsync → Ok; acknowledge; crash`: the acknowledged data is not on disk. -/
theorem naive_retry_loses :
    let (s0, fd) := openF base
    let s1 := write s0 0 2
    let (s2, r1) := fsync s1 [0] (fun _ => false) fd
    let (s3, r2) := fsync s2 [0] (fun _ => true) fd
    r1 = false ∧ r2 = true ∧ vis s3 0 = 2 ∧ (crash s3).disk 0 = 1 ∧ vis (crash s3) 0 = 1 := by
  decide

/-! ### Obligation 3: read-your-writes is not evidence of durability -/

/-- A successful fsync (on a second fd, P1), then `read` returns NEW, yet a crash loses it. -/
theorem ryw_not_durable :
    let (s0, fd1) := openF base
    let s1 := wb (write s0 0 2) 0 false false        -- background writeback hits EIO
    let (s2, fd2) := openF s1
    let (s3, r) := fsync s2 [0] (fun _ => true) fd2
    fd1 ≠ fd2 ∧ r = true ∧ vis s3 0 = 2 ∧ vis (crash s3) 0 = 1 := by decide

/-! ### Obligation 5: open policy -/

/-- P1: a checkpointer that closes and reopens (fresh fd) misses the error entirely. -/
theorem p1_reopen_misses :
    let (s0, _fd1) := openF base
    let s1 := wb (write s0 0 2) 0 false false        -- fd1 closed; writeback fails
    let (s2, fd2) := openF s1
    let (s3, r) := fsync s2 [0] (fun _ => true) fd2
    r = true ∧ (crash s3).disk 0 = 1 := by decide

/-- P2: the first opener after an unreported error sees it. -/
theorem p2_reopen_sees :
    let (s0, _fd1) := openF { base with pol := .P2 }
    let s1 := wb (write s0 0 2) 0 false false
    let (s2, fd2) := openF s1
    (fsync s2 [0] (fun _ => true) fd2).2 = false := by decide

/-- P2: if another process opened and fsynced first, the checkpointer's fresh fd misses it. -/
theorem p2_consumed_misses :
    let (s0, _fd1) := openF { base with pol := .P2 }
    let s1 := wb (write s0 0 2) 0 false false
    let (s2, fd3) := openF s1
    let (s3, r3) := fsync s2 [0] (fun _ => true) fd3      -- another process consumes the report
    let (s4, fd2) := openF s3
    let (s5, r) := fsync s4 [0] (fun _ => true) fd2
    r3 = false ∧ r = true ∧ (crash s5).disk 0 = 1 := by decide

/-! ### Obligation 4: soundness of the fatal-error protocol (every schedule) -/

/-- The application: a write-ahead log whose record `i` (content `dat i`) is written to its own
page `i` (append-only; no page is rewritten), through **one** fd opened before the first write and
kept open. `nxt` records are written, `ack` acknowledged; `stop` after any EIO or a crash. -/
structure Pr where
  fs : FS
  fd : Nat
  nxt : Nat
  ack : Nat
  stop : Bool

inductive Ev where
  | appWrite                     -- write the next record (only while running)
  | appFsync                     -- fsync(fd) completion: every written page has been written back
  | wb (p : Nat) (ok ev : Bool)  -- environment writeback, any outcome, either EIO variant
  | evict (p : Nat)              -- environment eviction of a clean page
  | otherFsync (fd' : Nat)       -- another fd's fsync reports (and consumes) for its own fd
  | crash

def dirty (s : FS) (p : Nat) : Prop := ∃ c, s.cache p = some (c, true)

def pstep (dat : Nat → Nat) (a : Pr) : Ev → Pr
  | .appWrite => if a.stop then a else { a with fs := write a.fs a.nxt (dat a.nxt), nxt := a.nxt + 1 }
  | .appFsync =>
    if a.stop then a else
    if a.fs.errseq > a.fs.seen a.fd then                 -- EIO: fatal
      { a with fs := { a.fs with seen := upd' a.fs.seen a.fd a.fs.errseq }, stop := true }
    else { a with ack := a.nxt }                         -- Ok: acknowledge every written record
  | .wb p ok ev => { a with fs := wb a.fs p ok ev }
  | .evict p => { a with fs := evict a.fs p }
  | .otherFsync fd' =>
    if fd' = a.fd then a else
    { a with fs := { a.fs with seen := upd' a.fs.seen fd' a.fs.errseq } }
  | .crash => { a with fs := crash a.fs, stop := true }

/-- `appFsync` completes only after the fsync's writebacks: no written page is dirty. -/
def enabled (a : Pr) : Ev → Prop
  | .appFsync => ∀ i, i < a.nxt → ¬ dirty a.fs i
  | _ => True

structure PInv (dat : Nat → Nat) (a : Pr) : Prop where
  ackle : a.ack ≤ a.nxt
  content : ∀ i, i < a.nxt → ∀ c d, a.fs.cache i = some (c, d) → c = dat i
  fresh : ∀ i, a.nxt ≤ i → a.fs.cache i = none
  seenle : a.fs.seen a.fd ≤ a.fs.errseq
  clean : a.stop = false → a.fs.errseq = a.fs.seen a.fd →
    ∀ i, i < a.nxt → ¬ dirty a.fs i → a.fs.disk i = dat i
  acked : ∀ i, i < a.ack → a.fs.disk i = dat i ∧ ¬ dirty a.fs i

theorem pinv_init (dat : Nat → Nat) (fs : FS) (fd : Nat) (hc : ∀ p, fs.cache p = none)
    (hs : fs.seen fd ≤ fs.errseq) : PInv dat ⟨fs, fd, 0, 0, false⟩ := by
  refine ⟨Nat.le_refl _, ?_, ?_, hs, ?_, ?_⟩
  · intro i hi; exact absurd hi (Nat.not_lt_zero _)
  · intro i _; exact hc i
  · intro _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  · intro i hi; exact absurd hi (Nat.not_lt_zero _)

theorem upd'_eq (f : Nat → α) (x : Nat) (a : α) : upd' f x a x = a := by simp [upd']
theorem upd'_ne (f : Nat → α) (x y : Nat) (a : α) (h : y ≠ x) : upd' f x a y = f y := by
  simp [upd', h]

/-- Every event (if enabled) preserves `PInv`. -/
theorem proto_inv_step (dat : Nat → Nat) (a : Pr) (e : Ev) (hi : PInv dat a) (hen : enabled a e) :
    PInv dat (pstep dat a e) := by
  obtain ⟨hack, hcont, hfresh, hseen, hclean, hacked⟩ := hi
  cases e with
  | appWrite =>
    simp only [pstep]
    split
    · exact ⟨hack, hcont, hfresh, hseen, hclean, hacked⟩
    · rename_i hst
      refine ⟨Nat.le_succ_of_le hack, ?_, ?_, hseen, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro i hi c d hcd
        dsimp only [write] at hcd
        by_cases e : i = a.nxt
        · subst e; rw [upd'_eq] at hcd; cases hcd; rfl
        · rw [upd'_ne _ _ _ _ e] at hcd; exact hcont i (by omega) c d hcd
      · intro i hi
        dsimp only [write]; rw [upd'_ne _ _ _ _ (by omega)]; exact hfresh i (by omega)
      · intro hs he i hi hnd
        by_cases e : i = a.nxt
        · subst e; exact absurd ⟨dat a.nxt, by simp [write, upd'_eq]⟩ hnd
        · dsimp only [write] at hnd ⊢
          refine hclean hs he i (by omega) (fun ⟨c, hc⟩ => hnd ⟨c, ?_⟩)
          (try dsimp only); rw [upd'_ne _ _ _ _ e]; exact hc
      · intro i hi
        have hne : i ≠ a.nxt := by omega
        obtain ⟨h1, h2⟩ := hacked i hi
        refine ⟨h1, fun ⟨c, hc⟩ => h2 ⟨c, ?_⟩⟩
        all_goals (try dsimp only)
        dsimp only [write] at hc; rwa [upd'_ne _ _ _ _ hne] at hc
  | appFsync =>
    simp only [pstep]
    split
    · exact ⟨hack, hcont, hfresh, hseen, hclean, hacked⟩
    · rename_i hst
      split
      · refine ⟨hack, hcont, hfresh, ?_, ?_, hacked⟩
        · simp [upd'_eq]
        · intro h; simp at h
      · rename_i hgt
        have heq : a.fs.errseq = a.fs.seen a.fd := by omega
        refine ⟨Nat.le_refl _, hcont, hfresh, hseen, hclean, ?_⟩
        all_goals (try dsimp only)
        intro i hi
        have hnd := hen i hi
        exact ⟨hclean (by simpa using hst) heq i hi hnd, hnd⟩
  | wb p ok ev =>
    simp only [pstep]
    unfold wb
    split
    · rename_i c hcp
      split
      · -- successful writeback
        refine ⟨hack, ?_, ?_, hseen, ?_, ?_⟩
        all_goals (try dsimp only)
        · intro i hi c' d hcd
          by_cases e : i = p
          · subst e; rw [upd'_eq] at hcd; cases hcd; exact hcont i hi c true hcp
          · rw [upd'_ne _ _ _ _ e] at hcd; exact hcont i hi c' d hcd
        · intro i hi
          by_cases e : i = p
          · subst e; rw [hfresh i hi] at hcp; cases hcp
          · (try dsimp only); rw [upd'_ne _ _ _ _ e]; exact hfresh i hi
        · intro hs he i hi hnd
          by_cases e : i = p
          · subst e; simp only [upd'_eq]; exact hcont i hi c true hcp
          · (try dsimp only at hnd ⊢)
            rw [upd'_ne _ _ _ _ e]
            refine hclean hs he i hi (fun ⟨c', hc'⟩ => hnd ⟨c', ?_⟩)
            (try dsimp only); rw [upd'_ne _ _ _ _ e]; exact hc'
        · intro i hi
          obtain ⟨h1, h2⟩ := hacked i hi
          by_cases e : i = p
          · subst e; exact absurd ⟨c, hcp⟩ h2
          · (try dsimp only)
            rw [upd'_ne _ _ _ _ e]
            refine ⟨h1, fun ⟨c', hc'⟩ => h2 ⟨c', ?_⟩⟩
            all_goals (try dsimp only)
            (try dsimp only at hc'); rw [upd'_ne _ _ _ _ e] at hc'; exact hc'
      · -- EIO: errseq advances; the page is marked clean or evicted, the disk is unchanged
        refine ⟨hack, ?_, ?_, Nat.le_succ_of_le hseen, ?_, ?_⟩
        all_goals (try dsimp only)
        · intro i hi c' d hcd
          by_cases e : i = p
          · subst e; rw [upd'_eq] at hcd
            cases ev
            · simp at hcd; rw [← hcd.1]; exact hcont i hi c true hcp
            · simp at hcd
          · rw [upd'_ne _ _ _ _ e] at hcd; exact hcont i hi c' d hcd
        · intro i hi
          by_cases e : i = p
          · subst e; rw [hfresh i hi] at hcp; cases hcp
          · (try dsimp only); rw [upd'_ne _ _ _ _ e]; exact hfresh i hi
        · intro _ he; (try dsimp only at he); omega
        · intro i hi
          obtain ⟨h1, h2⟩ := hacked i hi
          by_cases e : i = p
          · subst e; exact absurd ⟨c, hcp⟩ h2
          · refine ⟨h1, fun ⟨c', hc'⟩ => h2 ⟨c', ?_⟩⟩
            (try dsimp only at hc'); rw [upd'_ne _ _ _ _ e] at hc'; exact hc'
    · exact ⟨hack, hcont, hfresh, hseen, hclean, hacked⟩
  | evict p =>
    simp only [pstep]
    unfold evict
    split
    · rename_i c hcp
      refine ⟨hack, ?_, ?_, hseen, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro i hi c' d hcd
        by_cases e : i = p
        · subst e; rw [upd'_eq] at hcd; cases hcd
        · rw [upd'_ne _ _ _ _ e] at hcd; exact hcont i hi c' d hcd
      · intro i hi
        by_cases e : i = p
        · subst e; rw [upd'_eq]
        · rw [upd'_ne _ _ _ _ e]; exact hfresh i hi
      · intro hs he i hi hnd
        by_cases e : i = p
        · subst e
          exact hclean hs he i hi (fun ⟨c', hc'⟩ => by rw [hcp] at hc'; cases hc')
        · refine hclean hs he i hi (fun ⟨c', hc'⟩ => hnd ⟨c', ?_⟩)
          (try dsimp only); rw [upd'_ne _ _ _ _ e]; exact hc'
      · intro i hi
        obtain ⟨h1, h2⟩ := hacked i hi
        refine ⟨h1, fun ⟨c', hc'⟩ => ?_⟩
        all_goals (try dsimp only)
        by_cases e : i = p
        · subst e; simp only [upd'_eq] at hc'; cases hc'
        · (try dsimp only at hc'); rw [upd'_ne _ _ _ _ e] at hc'; exact h2 ⟨c', hc'⟩
    · exact ⟨hack, hcont, hfresh, hseen, hclean, hacked⟩
  | otherFsync fd' =>
    simp only [pstep]
    split
    · exact ⟨hack, hcont, hfresh, hseen, hclean, hacked⟩
    · rename_i hne
      refine ⟨hack, hcont, hfresh, ?_, ?_, hacked⟩
      all_goals (try dsimp only)
      · (try dsimp only); rw [upd'_ne _ _ _ _ (Ne.symm hne)]; exact hseen
      · intro hs he; (try dsimp only at he); rw [upd'_ne _ _ _ _ (Ne.symm hne)] at he
        exact hclean hs he
  | crash =>
    simp only [pstep]
    refine ⟨hack, ?_, ?_, hseen, ?_, ?_⟩
    all_goals (try dsimp only)
    · intro i _ c d hcd; simp [FS.cache, crash] at hcd
    · intro i _; rfl
    · intro h; simp at h
    · intro i hi
      exact ⟨(hacked i hi).1, fun ⟨c, hc⟩ => by simp [crash] at hc⟩

/-- A schedule is a list of events, each enabled when it occurs. -/
def prun (dat : Nat → Nat) (a : Pr) : List Ev → Pr
  | [] => a
  | e :: es => prun dat (pstep dat a e) es

def schedOK (dat : Nat → Nat) (a : Pr) : List Ev → Prop
  | [] => True
  | e :: es => enabled a e ∧ schedOK dat (pstep dat a e) es

/-- **Obligation 4.** For every schedule (environment writebacks with any outcome and either
EIO variant, evictions, foreign fsyncs, crashes, and the application's writes and fsyncs), every
acknowledged record is in the durable view at every point, so it survives every crash and is
recovered by replaying the log. Assumptions: the fd is opened before the first write and kept
open (P1, or P2: `seen ≤ errseq`); every EIO on it is fatal; records occupy their own pages and
no page is rewritten; only this process writes the file; a successful writeback is durable. -/
theorem proto_sound (dat : Nat → Nat) (fs : FS) (fd : Nat) (hc : ∀ p, fs.cache p = none)
    (hs : fs.seen fd ≤ fs.errseq) (es : List Ev) (hok : schedOK dat ⟨fs, fd, 0, 0, false⟩ es) :
    ∀ i, i < (prun dat ⟨fs, fd, 0, 0, false⟩ es).ack →
      (prun dat ⟨fs, fd, 0, 0, false⟩ es).fs.disk i = dat i := by
  suffices h : ∀ (a : Pr) es, PInv dat a → schedOK dat a es → PInv dat (prun dat a es) by
    intro i hi; exact ((h _ es (pinv_init dat fs fd hc hs) hok).acked i hi).1
  intro a es
  induction es generalizing a with
  | nil => intro h _; exact h
  | cons e es ih =>
    intro h hsc
    exact ih (pstep dat a e) (proto_inv_step dat a e h hsc.1) hsc.2

/-! ### Obligation 6: O_DIRECT / synchronous writes -/

/-- With direct I/O there is no dirty cache: a write goes to the device and returns its outcome
synchronously; the (optional) cache holds only clean copies of disk content. -/
structure DS where
  disk : Nat → Nat
  cache : Nat → Option Nat

def dvis (s : DS) (p : Nat) : Nat := match s.cache p with | some c => c | none => s.disk p

/-- `dwrite(p, d)`: on Ok the device holds `d`; on EIO the call fails and nothing changes. -/
def dwrite (s : DS) (p d : Nat) (ok : Bool) : DS × Bool :=
  if ok then ({ disk := upd' s.disk p d, cache := upd' s.cache p (some d) }, true) else (s, false)

def dcrash (s : DS) : DS := { s with cache := fun _ => none }

def DInv (s : DS) : Prop := ∀ p c, s.cache p = some c → s.disk p = c

/-- The two views never differ under direct I/O (obligations 2 and 3 cannot be violated:
there is no state with equal visible and different durable content). -/
theorem dio_inv (s : DS) (h : DInv s) (p d : Nat) (ok : Bool) : DInv (dwrite s p d ok).1 := by
  unfold dwrite; split
  · intro q c hq
    by_cases e : q = p
    · subst e; simp only [upd'_eq] at hq ⊢; cases hq; rfl
    · (try dsimp only at hq ⊢); rw [upd'_ne _ _ _ _ e] at hq ⊢; exact h q c hq
  · exact h

theorem dio_views (s : DS) (h : DInv s) (p : Nat) : dvis s p = s.disk p := by
  unfold dvis; split
  · rename_i c hc; exact (h p c hc).symm
  · rfl

/-- An acknowledged direct write (Ok) is durable: it survives a crash until overwritten; a
failed write is reported to the writer synchronously (the error cannot be lost or consumed by
another fd), and a retry re-submits the data. -/
theorem dio_ack_durable (s : DS) (p d : Nat) :
    (dwrite s p d true).2 = true ∧ dvis (dcrash (dwrite s p d true).1) p = d ∧
    (dwrite s p d false).2 = false ∧ (dwrite s p d false).1 = s := by
  simp [dwrite, dcrash, dvis, upd']

/-! ### The example run -/

def e1 : FS × Nat := openF base                           -- fd1 (= 1); disk[p] = OLD
def e2 : FS := write e1.1 0 2                             -- write(fd1, p, NEW)
def e3 : FS := wb e2 0 false false                        -- background EIO: errseq 0 → 1, clean NEW
def e4 : FS × Nat := openF e3                             -- fd2 = 2, P1: seen[fd2] = 1
def e5 : FS × Bool := fsync e4.1 [0] (fun _ => true) e4.2   -- fsync(fd2) → Ok
def e6 : FS × Bool := fsync e5.1 [0] (fun _ => true) e1.2   -- fsync(fd1) → EIO
def e7 : FS × Bool := fsync e6.1 [0] (fun _ => true) e1.2   -- fsync(fd1) → Ok

theorem ex_steps_1_4 :
    e1.2 = 1 ∧ e2.disk 0 = 1 ∧ e3.errseq = 1 ∧ e3.cache 0 = some (2, false) ∧ e3.disk 0 = 1 ∧
    e4.2 = 2 ∧ e4.1.seen 2 = 1 ∧ e5.2 = true ∧ e6.2 = false ∧ e7.2 = true := by decide

theorem ex_step5 : vis e7.1 0 = 2 := by decide
theorem ex_step6 : vis (evict e7.1 0) 0 = 1 := by decide
theorem ex_step7 : (crash e7.1).disk 0 = 1 ∧ vis (crash e7.1) 0 = 1 := by decide

#print axioms proto_sound
#print axioms proto_inv_step
#print axioms naive_retry_loses
#print axioms ryw_not_durable
#print axioms p1_reopen_misses
#print axioms dio_inv
#print axioms ex_steps_1_4

end Quintessence.Validation.V3.C11
