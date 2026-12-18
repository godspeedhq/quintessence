/-!
# Real-structure test R-3 (RocksDB): WAL recovery modes, crash rows, log numbers, F2′, MANIFEST

Status: standalone S-level model of `validation/real-structures/rocksdb/SPEC.md` §5 (crash and
recovery), obligations 5–10, and tier T-D items D1–D2. Bounded: every statement is about a fixed
small history, quantified over **every** fate of the records a crash may damage. Nothing here
is a proof for all histories.

Logical content: every operation is a merge-add of a natural number to a `(family, key)` counter
(the `UInt64AddOperator` arithmetic is in `Merge.lean`; wrap-around is irrelevant here, and
merge is used because it is **not idempotent**, so a double replay is observable).

Recovery follows SPEC §5.5 **as corrected by the RocksDB source read in phase 2**
(`db/log_reader.cc` `Reader::ReadRecord`, `db/db_impl/db_impl_open.cc`
`HandleNonOkStatusOrOldLogRecord`, `MaybeReviseStopReplayForCorruption`,
`MaybeHandleStopReplayForCorruptionForInconsistency`; `db/write_batch.cc`
`MemTableInserter::SeekToColumnFamily`):
* a damaged record is either **truncated** (an incomplete record at the end of a file) or
  **garbled** (checksum or length mismatch);
* `pit`: either damage stops replay; a later valid record whose first seq is exactly the next
  expected seq resumes it; at the end, if replay stopped at WAL `w` and some family with live SST
  data has log number `> w`, `open` fails ("Column family inconsistency");
* `tol`: a truncated record is ignored silently; a garbled record fails `open`;
* `abs`: either damage fails `open`;
* a valid record's operations for family `c` are applied only if the record's WAL number is
  `≥ ln(c)` (the per-family log-number check; switchable here to exhibit double replay).
`tolSpec` is SPEC §5.5's reading of TolerateTail ("tail" = no valid record follows), kept to
exhibit the difference.
-/

namespace Quintessence.Validation.Real.RocksDB.Recovery

structure Op where
  cf : Nat
  key : Nat
  d : Nat
  deriving DecidableEq, Repr

abbrev Batch := List Op

/-- Value of the counter `(c, k)` after a list of operations. -/
def val (ops : List Op) (c k : Nat) : Nat :=
  (ops.filter (fun o => o.cf = c ∧ o.key = k)).foldr (fun o n => o.d + n) 0

inductive Fate | ok | trunc | garbled
  deriving DecidableEq, Repr

structure Rec where
  logNo : Nat
  seq0 : Nat
  ops : Batch
  fate : Fate
  deriving DecidableEq, Repr

inductive Mode | pit | tol | abs | tolSpec
  deriving DecidableEq, Repr

structure St where
  applied : List Op
  next : Nat
  stopped : Option Nat
  deriving DecidableEq, Repr

def applyRec (check : Bool) (ln : Nat → Nat) (st : St) (r : Rec) : St :=
  { st with applied := st.applied ++ r.ops.filter (fun o => !check || decide (ln o.cf ≤ r.logNo)),
            next := r.seq0 + r.ops.length }

/-- Replay of the surviving WAL records; `none` is `open()` failing with `Corruption`. -/
def replay (m : Mode) (check : Bool) (ln : Nat → Nat) : St → List Rec → Option St
  | st, [] => some st
  | st, r :: rs =>
    match r.fate with
    | .ok =>
      match st.stopped with
      | none => replay m check ln (applyRec check ln st r) rs
      | some _ =>
        if r.seq0 = st.next then replay m check ln ({ applyRec check ln st r with stopped := none }) rs
        else replay m check ln st rs
    | .trunc =>
      match m with
      | .pit => replay m check ln { st with stopped := st.stopped.or (some r.logNo) } rs
      | .tol => replay m check ln st rs
      | .abs => none
      | .tolSpec => if rs.any (fun x => x.fate = .ok) then none else some st
    | .garbled =>
      match m with
      | .pit => replay m check ln { st with stopped := st.stopped.or (some r.logNo) } rs
      | .tol => none
      | .abs => none
      | .tolSpec => if rs.any (fun x => x.fate = .ok) then none else some st

/-- `open()`: SST content, then WAL replay, then (PIT) the column-family inconsistency check.
`sstCfs` are the families with live SST data. -/
def recover (m : Mode) (check : Bool) (ln : Nat → Nat) (sst : List Op) (sstCfs : List Nat)
    (next0 : Nat) (wal : List Rec) : Option (List Op) :=
  match replay m check ln ⟨sst, next0, none⟩ wal with
  | none => none
  | some st =>
    match st.stopped with
    | some w => if m = .pit ∧ sstCfs.any (fun c => decide (ln c > w)) then none else some st.applied
    | none => some st.applied

/-- The committed states `C₀ … C_n` compared on a finite set of probes. -/
def probes : List (Nat × Nat) := [(0, 1), (0, 2), (1, 1)]

def sameState (x y : List Op) : Bool := probes.all (fun p => val x p.1 p.2 = val y p.1 p.2)

def C (calls : List Batch) (j : Nat) : List Op := (calls.take j).flatten

/-- Outcome classification: `none` = `Err(Corruption)`; `some none` = a state that is **no**
committed state; `some (some j)` = the least `j` with `C_j`. -/
def classify (calls : List Batch) : Option (List Op) → Option (Option Nat)
  | none => none
  | some st => some ((List.range (calls.length + 1)).find? (fun j => sameState st (C calls j)))

/-! ## Scenario 1: one WAL, three calls, a two-family batch (rows A, B, D–G; obligations 5–7)

Calls: `1: merge(0,1,+1)` (sync); `2: write[merge(0,1,+2), merge(1,1,+5)]` (¬sync);
`3: merge(0,2,+3)` (¬sync). Seqs 1, 2–3, 4. All in WAL 1; no flush. `a = 3`, `b = 1`. -/

def calls1 : List Batch := [[⟨0, 1, 1⟩], [⟨0, 1, 2⟩, ⟨1, 1, 5⟩], [⟨0, 2, 3⟩]]

def rec1 (f : Fate) : Rec := ⟨1, 1, [⟨0, 1, 1⟩], f⟩
def rec2 (f : Fate) : Rec := ⟨1, 2, [⟨0, 1, 2⟩, ⟨1, 1, 5⟩], f⟩
def rec3 (f : Fate) : Rec := ⟨1, 4, [⟨0, 2, 3⟩], f⟩

/-- What a power crash can leave of the two unsynced records: each is absent, valid, garbled,
or (only as the last thing in the file) truncated. -/
def tails : List (List Rec) :=
  let opts : List (Option Fate) := [none, some .ok, some .garbled, some .trunc]
  (opts.flatMap (fun f2 => opts.map (fun f3 => (f2, f3)))).filterMap (fun (f2, f3) =>
    match f2, f3 with
    | some .trunc, some _ => none        -- a truncated record is the last one in the file
    | none, some _ => none               -- appends land in order within one file
    | _, _ => some ((f2.map rec2).toList ++ (f3.map rec3).toList))

def run1 (m : Mode) (wal : List Rec) : Option (Option Nat) :=
  classify calls1 (recover m true (fun _ => 1) [] [] 1 wal)

def isCge (b : Nat) : Option (Option Nat) → Bool
  | some (some j) => decide (b ≤ j)
  | _ => false

def hasGarbled (l : List Rec) : Bool := l.any (fun r => r.fate = .garbled)
def allOk (l : List Rec) : Bool := l.all (fun r => r.fate = .ok)

/-- **Rows D, E, F and obligation 5, over every power-crash fate** (synced record 1 valid):
PIT always opens at a whole committed state `C_j` with `j ≥ b = 1`; TolerateTail fails exactly
when a garbled record survives, and otherwise opens at `C_j`, `j ≥ 1`; Absolute fails exactly
when a damaged record survives. No outcome is ever a non-committed state, so no batch is ever
split (obligation 5, bounded). -/
theorem rows_DEF :
    tails.length = 10 ∧
    ∀ t ∈ tails,
      isCge 1 (run1 .pit (rec1 .ok :: t)) = true ∧
      (run1 .tol (rec1 .ok :: t) = none ↔ hasGarbled t = true) ∧
      (hasGarbled t = false → isCge 1 (run1 .tol (rec1 .ok :: t)) = true) ∧
      (run1 .abs (rec1 .ok :: t) = none ↔ allOk t = false) ∧
      (allOk t = true → isCge 1 (run1 .abs (rec1 .ok :: t)) = true) := by
  decide +kernel

/-- **Obligation 6 and 7 traces.**
* row A (`crash(app)`, `mwf = false`): every append lands: all modes give `C₃` (= `a`);
* 6(c) / row B (`crash(app)`, `mwf = true`, record 3 still in the process buffer): `C₂ < a`;
* 6(a) (`crash(power)` loses both unsynced records): `C₁ < a`;
* 7: hole (record 2 garbled, record 3 valid): PIT opens at `C₁`, TolerateTail fails;
* 7: truncated tail (record 3 truncated): TolerateTail opens at `C₂`, Absolute fails;
* row G (media corruption of the **synced** record 1): PIT opens at `C₀`, `j < b = 1`;
  TolerateTail and Absolute fail;
* SPEC §5.5's reading of TolerateTail differs from the source on a garbled **last** record:
  `tolSpec` opens at `C₂`, the source's TolerateTail fails. -/
theorem traces1 :
    run1 .pit [rec1 .ok, rec2 .ok, rec3 .ok] = some (some 3) ∧
    run1 .tol [rec1 .ok, rec2 .ok, rec3 .ok] = some (some 3) ∧
    run1 .abs [rec1 .ok, rec2 .ok, rec3 .ok] = some (some 3) ∧
    run1 .pit [rec1 .ok, rec2 .ok] = some (some 2) ∧
    run1 .abs [rec1 .ok] = some (some 1) ∧
    run1 .pit [rec1 .ok, rec2 .garbled, rec3 .ok] = some (some 1) ∧
    run1 .tol [rec1 .ok, rec2 .garbled, rec3 .ok] = none ∧
    run1 .tol [rec1 .ok, rec2 .ok, rec3 .trunc] = some (some 2) ∧
    run1 .abs [rec1 .ok, rec2 .ok, rec3 .trunc] = none ∧
    run1 .pit [rec1 .garbled, rec2 .ok, rec3 .ok] = some (some 0) ∧
    run1 .tol [rec1 .garbled, rec2 .ok, rec3 .ok] = none ∧
    run1 .abs [rec1 .garbled, rec2 .ok, rec3 .ok] = none ∧
    run1 .tolSpec [rec1 .ok, rec2 .ok, rec3 .garbled] = some (some 2) ∧
    run1 .tol [rec1 .ok, rec2 .ok, rec3 .garbled] = none := by
  decide +kernel

/-- PIT's seq-continuation rule (`MaybeReviseStopReplayForCorruption`) never resumes in
scenario 1: the record after a damaged one never starts at the next expected seq, because the
damaged record carried at least one seq. Checked: removing the rule changes no outcome. -/
def replayNoResume (check : Bool) (ln : Nat → Nat) : St → List Rec → Option St
  | st, [] => some st
  | st, r :: rs =>
    match r.fate, st.stopped with
    | .ok, none => replayNoResume check ln (applyRec check ln st r) rs
    | .ok, some _ => replayNoResume check ln st rs
    | _, _ => replayNoResume check ln { st with stopped := st.stopped.or (some r.logNo) } rs

theorem pit_resume_irrelevant1 :
    ∀ t ∈ ((tails.map (rec1 .ok :: ·)) ++ (tails.map (rec1 .garbled :: ·))),
      replay .pit true (fun _ => 1) ⟨[], 1, none⟩ t = replayNoResume true (fun _ => 1) ⟨[], 1, none⟩ t := by
  decide +kernel

/-! ## Scenario 2: two families, a flush of family 1, log numbers and F2′ (obligations 8, 9)

Calls: `1: merge(0,1,+1)`, `2: merge(1,1,+1)`, both ¬sync, both in WAL 1. Then
`switch_memtable` (WAL 2) and `flush(1)`: family 1's SST holds call 2's effect; the durable
MANIFEST edit sets `ln(1) = 2`; `ln(0) = 1`. Then `crash(power)`. -/

def calls2 : List Batch := [[⟨0, 1, 1⟩], [⟨1, 1, 1⟩]]
def ln2 : Nat → Nat := fun c => if c = 1 then 2 else 1
def sst2 : List Op := [⟨1, 1, 1⟩]

def r21 (f : Fate) : Rec := ⟨1, 1, [⟨0, 1, 1⟩], f⟩
def r22 (f : Fate) : Rec := ⟨1, 2, [⟨1, 1, 1⟩], f⟩

def run2 (m : Mode) (check : Bool) (wal : List Rec) : Option (Option Nat) :=
  classify calls2 (recover m check ln2 sst2 [1] 1 wal)

/-- What a power crash can leave of WAL 1 when it was **not** synced before the flush's
MANIFEST commit (no F2′). -/
def tails2 : List (List Rec) :=
  let opts : List (Option Fate) := [none, some .ok, some .garbled, some .trunc]
  (opts.flatMap (fun f1 => opts.map (fun f2 => (f1, f2)))).filterMap (fun (f1, f2) =>
    match f1, f2 with
    | some .trunc, some _ => none
    | none, some _ => none
    | _, _ => some ((f1.map r21).toList ++ (f2.map r22).toList))

/-- **Obligation 8 (no double replay).** With F2′ WAL 1 is synced, so both records survive.
With the per-family log-number check the recovery gives `C₂`; **without** it, call 2's merge is
applied twice (SST + replay) and the state is no committed state. -/
theorem double_replay :
    run2 .pit true [r21 .ok, r22 .ok] = some (some 2) ∧
    run2 .pit false [r21 .ok, r22 .ok] = some none := by
  decide +kernel

/-- **Obligation 9 (cross-family consistency; F2′ is necessary).** Without F2′, a power crash
that loses all of WAL 1 recovers family 1 at `C₂` (from its SST) and family 0 at `C₀`: the
outcome is **no committed state**, in every mode, and RocksDB's inconsistency check does not
fire (no damaged record was seen). When the loss shows as a damaged record, PIT's check turns
the same situation into `Err(Corruption)`; it does so even when the damaged record is family
1's own (already in its SST), so the check is conservative. Over every fate of WAL 1, PIT's outcome is either
`C₂` or `Err` or that silent non-committed state. -/
theorem f2prime_needed :
    run2 .pit true [] = some none ∧ run2 .tol true [] = some none ∧ run2 .abs true [] = some none ∧
    run2 .pit true [r21 .trunc] = none ∧
    run2 .pit true [r21 .ok, r22 .trunc] = none ∧ run2 .pit true [r21 .ok] = some (some 2) ∧
    (∀ t ∈ tails2, run2 .pit true t = some (some 2) ∨ run2 .pit true t = none ∨
      (t = [] ∧ run2 .pit true t = some none)) := by
  decide +kernel

/-! ## Row C: `disableWAL` (obligation 6(b))

Calls: `1: merge(0,1,+1)` with `disableWAL` (no record), `2: merge(0,2,+1)` with `sync`.
`crash(app)`: WAL record 2 survives, call 1 (memtable only) is lost. -/

def callsC : List Batch := [[⟨0, 1, 1⟩], [⟨0, 2, 1⟩]]

theorem rowC :
    classify callsC (recover .pit true (fun _ => 1) [] [] 1 [⟨1, 2, [⟨0, 2, 1⟩], .ok⟩]) = some none := by
  decide +kernel

/-! ## MANIFEST roll-over M1–M5 and CURRENT (obligation 10, invariant I12)

Device state after a crash: `newDur` (the new MANIFEST's content is durable), `tmpDur`
(`CURRENT.tmp`'s content is durable) and `renamed` (the rename landed: CURRENT names the new
MANIFEST). The protocol syncs the new MANIFEST (M1) and the temporary file (M2) before the rename
(M3), so every crash point satisfies `renamed → tmpDur ∧ newDur`. -/

structure Roll where
  newDur : Bool
  tmpDur : Bool
  renamed : Bool
  deriving DecidableEq, Repr

/-- The durable states a crash can leave after `i` of the steps M1 (sync new MANIFEST),
M2 (sync CURRENT.tmp), M3/M4 (rename, then directory sync) have completed; the step in progress
may or may not have landed. -/
def crashStates : Nat → List Roll
  | 0 => [⟨false, false, false⟩, ⟨true, false, false⟩]
  | 1 => [⟨true, false, false⟩, ⟨true, true, false⟩]
  | 2 => [⟨true, true, false⟩, ⟨true, true, true⟩]
  | _ => [⟨true, true, true⟩]

/-- Recovery reads CURRENT: the new MANIFEST if the rename landed, else the old one (still
present: M5 unlinks it only after M4). It reads a durable MANIFEST in every case. -/
def currentDurable (r : Roll) : Bool := if r.renamed then r.newDur && r.tmpDur else true

theorem rollover_safe : ∀ i ∈ [0, 1, 2, 3], ∀ r ∈ crashStates i, currentDurable r = true := by
  decide +kernel

/-! ## Tier T-D, items D1 and D2: device actions as S-level counts -/

inductive Act | walAppend | walBuffer | walSync | sstCreate | sstSync | dirSync | oldWalSync
  | manAppend | manSync | unlink
  deriving DecidableEq, Repr

/-- The device actions of one write call (SPEC §4.4); `sync ∧ disableWAL` is rejected before. -/
def writeActs (sync disableWAL mwf : Bool) : List Act :=
  (if disableWAL then [] else [if mwf then .walBuffer else .walAppend]) ++ (if sync then [.walSync] else [])

/-- The device actions of one flush (SPEC §5.3) with `w` older WAL files to sync (F2′) and `u`
WAL files to unlink (F6). -/
def flushActs (w u : Nat) : List Act :=
  [.sstCreate, .sstSync, .dirSync] ++ List.replicate w .oldWalSync ++ [.manAppend, .manSync] ++
    List.replicate u .unlink

def cnt (a : Act) (l : List Act) : Nat := l.count a

theorem D1_counts (s d m : Bool) (h : ¬ (s = true ∧ d = true)) :
    cnt .walAppend (writeActs s d m) + cnt .walBuffer (writeActs s d m) = (if d then 0 else 1) ∧
    cnt .walAppend (writeActs s d m) = (if d || m then 0 else 1) ∧
    cnt .walSync (writeActs s d m) = (if s then 1 else 0) := by
  cases s <;> cases d <;> cases m <;> simp_all [writeActs, cnt]

theorem D2_counts (w u : Nat) :
    cnt .sstCreate (flushActs w u) = 1 ∧ cnt .sstSync (flushActs w u) = 1 ∧
    cnt .oldWalSync (flushActs w u) = w ∧ cnt .manAppend (flushActs w u) = 1 ∧
    cnt .manSync (flushActs w u) = 1 := by
  simp [flushActs, cnt, List.count_replicate]

#print axioms rows_DEF
#print axioms traces1
#print axioms pit_resume_irrelevant1
#print axioms double_replay
#print axioms f2prime_needed
#print axioms rowC
#print axioms rollover_safe
#print axioms D1_counts
#print axioms D2_counts

end Quintessence.Validation.Real.RocksDB.Recovery
