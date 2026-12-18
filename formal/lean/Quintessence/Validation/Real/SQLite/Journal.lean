/-!
# Real-structure test R-1 (SQLite): rollback-journal commit and hot-journal recovery, S-level model

Status: S-level (FS-13) model of `validation/real-structures/sqlite/SPEC.md` §5.1, §5.3, §5.4
(journal mode DELETE, synchronous FULL / EXTRA). Standalone: it does **not** import the C-5
machine. Checks are **bounded and exhaustive** on small instances, by kernel evaluation
(`decide +kernel`): every crash point of the commit protocol, every fate of every pending device
operation (lost / landed / torn), and for recovery every second crash point and fate.

Device model (SPEC §2.3, §5.1): each device operation is queued as **pending**; `fsync(f)` makes
the pending operations of `f` durable; `fsync_dir` makes pending `create`/`unlink` durable;
assumption A-create (SPEC §5.3): `fsync(jrnl)` also makes a pending `create(jrnl)` durable.
A power crash applies a subsequence of the pending queue **in issue order**, each write possibly
torn (`garbage`). Declared restriction [model]: crash outcomes are taken in issue order; in the
protocols modelled every location is written at most once between two syncs of its file, so the
order of landed writes to distinct locations does not matter.
-/

namespace Quintessence.Validation.Real.SQLite.Journal

/-- A database page image (its content abstracted to a number), or garbage after a torn write. -/
inductive Pg where
  | v (n : Nat)
  | garbage
  deriving DecidableEq, Repr

/-- A journal slot: the header `(count, N₀)`, a page record `(p, original image)`, or garbage. -/
inductive JS where
  | hdr (count n0 : Nat)
  | jrec (p : Nat) (pg : Pg)
  | garbage
  deriving DecidableEq, Repr

/-- Write `x` at index `i`, padding a file extension with `d` (SPEC §5.1: garbage extension). -/
def wr {α : Type} (d : α) : List α → Nat → α → List α
  | [], 0, x => [x]
  | [], i + 1, x => d :: wr d [] i x
  | _ :: t, 0, x => x :: t
  | h :: t, i + 1, x => h :: wr d t i x

/-- Durable files: the database (page `i+1` at index `i`), the journal's directory entry, the
journal's slots. -/
structure Files where
  db : List Pg
  jex : Bool
  j : List JS
  deriving DecidableEq, Repr

inductive Op where
  | wdb (i : Nat) (pg : Pg)
  | truncdb (n : Nat)
  | wj (i : Nat) (s : JS)
  | createj
  | unlinkj
  deriving DecidableEq, Repr

def Op.apply (F : Files) : Op → Files
  | .wdb i pg => { F with db := wr .garbage F.db i pg }
  | .truncdb n => { F with db := F.db.take n }
  | .wj i s => { F with j := wr .garbage F.j i s }
  | .createj => { F with jex := true, j := [] }
  | .unlinkj => { F with jex := false, j := [] }

/-- The torn version of a write; `none` for operations that are atomic (truncate, create,
unlink: "a file deletion is atomic", [AC] §2). -/
def Op.torn : Op → Option Op
  | .wdb i _ => some (.wdb i .garbage)
  | .wj i _ => some (.wj i .garbage)
  | _ => none

def Op.isDb : Op → Bool
  | .wdb .. | .truncdb .. => true
  | _ => false

/-- `fsync(jrnl)` covers journal writes and (A-create) the journal's creation. -/
def Op.isJ : Op → Bool
  | .wj .. | .createj => true
  | _ => false

/-- `fsync(jrnl)` **without** assumption A-create: journal writes only. -/
def Op.isJw : Op → Bool
  | .wj .. => true
  | _ => false

def Op.isDir : Op → Bool
  | .createj | .unlinkj => true
  | _ => false

structure St where
  dur : Files
  pend : List Op
  deriving DecidableEq, Repr

def applyAll (F : Files) (os : List Op) : Files := os.foldl Op.apply F

def syncBy (p : Op → Bool) (s : St) : St :=
  { dur := applyAll s.dur (s.pend.filter p), pend := s.pend.filter (fun o => !p o) }

/-- What reads see (the OS cache): durable state with every pending operation applied. -/
def St.vis (s : St) : Files := applyAll s.dur s.pend

inductive Act where
  | op (o : Op)
  | syncdb
  | syncj
  | syncdir
  /-- `fsync(jrnl)` without A-create (used only for `cex_no_acreate`). -/
  | syncjw
  deriving DecidableEq, Repr

def Act.run (s : St) : Act → St
  | .op o => { s with pend := s.pend ++ [o] }
  | .syncdb => syncBy Op.isDb s
  | .syncj => syncBy Op.isJ s
  | .syncdir => syncBy Op.isDir s
  | .syncjw => syncBy Op.isJw s

def runActs (s : St) (as : List Act) : St := as.foldl Act.run s

/-! ## Crashes -/

inductive Fate where
  | lost
  | land
  | torn
  deriving DecidableEq, Repr

def fatesOf (o : Op) : List Fate :=
  match o.torn with
  | some _ => [.lost, .land, .torn]
  | none => [.lost, .land]

def allFates : List Op → List (List Fate)
  | [] => [[]]
  | o :: os => (fatesOf o).flatMap (fun f => (allFates os).map (f :: ·))

def crashApply (F : Files) : List Op → List Fate → Files
  | o :: os, f :: fs =>
    let F' := match f with
      | .lost => F
      | .land => o.apply F
      | .torn => match o.torn with
        | some o' => o'.apply F
        | none => F
    crashApply F' os fs
  | _, _ => F

/-- Power crash with fates `fs`: the volatile state and the pending queue are lost. -/
def crash (s : St) (fs : List Fate) : Files := crashApply s.dur s.pend fs

/-- Application crash: the OS survives, so every pending operation lands ([AC] §2). -/
def appCrash (s : St) : Files := s.vis

/-! ## Hot-journal recovery (SPEC §5.4; [LK] §4.0, §4.1) -/

/-- A journal is hot iff it exists and its header is well-formed (count and N₀ readable). -/
def hot (F : Files) : Option (Nat × Nat) :=
  if F.jex then
    match F.j with
    | .hdr c n0 :: _ => some (c, n0)
    | _ => none
  else none

def recOps : List JS → List Act
  | [] => []
  | .jrec p pg :: t => .op (.wdb p pg) :: recOps t
  | _ :: t => recOps t

/-- R1 play back the first `count` records; R2 truncate to N₀; R3 fsync(db); R4 unlink. -/
def recActs (F : Files) : List Act :=
  match hot F with
  | none => []
  | some (c, n0) => recOps ((F.j.drop 1).take c) ++ [.op (.truncdb n0), .syncdb, .op .unlinkj]

/-- The database a complete recovery yields (read through the OS cache). -/
def resultOf (F : Files) : List Pg := (runActs ⟨F, []⟩ (recActs F)).vis.db

/-- **Restartable recovery** (SPEC obligation 5, last sentence): a power crash at any point of
recovery, with any fates, followed by a complete recovery, gives the same database. -/
def restartOK (F : Files) : Bool :=
  let as := recActs F
  let r := resultOf F
  (List.range (as.length + 1)).all (fun m =>
    let s := runActs ⟨F, []⟩ (as.take m)
    (allFates s.pend).all (fun g => resultOf (crash s g) == r))

/-! ## The commit protocol (SPEC §5.3: J1–J4, D1, D2, C, X) -/

def jrecs (O : List Pg) (ch : List (Nat × Pg)) : List (Nat × Pg) :=
  (ch.filter (fun c => decide (c.1 < O.length))).map (fun c => (c.1, O.getD c.1 .garbage))

def numbered : Nat → List (Nat × Pg) → List Act
  | _, [] => []
  | k, (p, pg) :: t => .op (.wj k (.jrec p pg)) :: numbered (k + 1) t

def dbWrites : List (Nat × Pg) → List Act
  | [] => []
  | (p, pg) :: t => .op (.wdb p pg) :: dbWrites t

/-- The commit's device actions; `extra` adds X (fsync of the directory, synchronous=EXTRA). -/
def commitActs (extra : Bool) (O : List Pg) (ch : List (Nat × Pg)) : List Act :=
  [.op .createj, .op (.wj 0 (.hdr 0 O.length))] ++ numbered 1 (jrecs O ch) ++
  [.syncj, .op (.wj 0 (.hdr (jrecs O ch).length O.length)), .syncj] ++
  dbWrites ch ++ [.syncdb, .op .unlinkj] ++ (if extra then [.syncdir] else [])

def newImg (O : List Pg) (ch : List (Nat × Pg)) : List Pg :=
  ch.foldl (fun l c => wr .garbage l c.1 c.2) O

def init (O : List Pg) : St := ⟨⟨O, false, []⟩, []⟩

/-- Index of the action `unlink(jrnl)` (the commit point C) in `commitActs`. -/
def cIdx (O : List Pg) (ch : List (Nat × Pg)) : Nat :=
  2 + (jrecs O ch).length + 3 + ch.length + 1

/-- **Atomicity** (SPEC obligation 5) for one transaction `O → N`: for every crash point `k` and
every fate list, (i) complete recovery gives `O` or `N`; (ii) it gives `O` whenever the crash is
before the commit point is issued; (iii) recovery is restartable. -/
def checkAtomic (extra : Bool) (O : List Pg) (ch : List (Nat × Pg)) : Bool :=
  let N := newImg O ch
  let as := commitActs extra O ch
  (List.range (as.length + 1)).all (fun k =>
    let s := runActs (init O) (as.take k)
    (allFates s.pend).all (fun g =>
      let F := crash s g
      let r := resultOf F
      (r == O || r == N) && (k ≤ cIdx O ch → r == O) && restartOK F))

/-- **Application crash** (SPEC §5.6 first row): every pending write lands; recovery gives `O`
before the commit point is issued and `N` after. -/
def checkApp (extra : Bool) (O : List Pg) (ch : List (Nat × Pg)) : Bool :=
  let N := newImg O ch
  let as := commitActs extra O ch
  (List.range (as.length + 1)).all (fun k =>
    let r := resultOf (appCrash (runActs (init O) (as.take k)))
    if k ≤ cIdx O ch then r == O else r == N)

/-- **Durability under EXTRA** (SPEC obligation 6): once `commit()` has returned (after X),
every power crash recovers `N`. -/
def checkDurableExtra (O : List Pg) (ch : List (Nat × Pg)) : Bool :=
  let s := runActs (init O) (commitActs true O ch)
  (allFates s.pend).all (fun g => resultOf (crash s g) == newImg O ch)

/-! ## Instances -/

/-- Two pages; the transaction changes page 1 and appends page 3 (one journal record). -/
def O1 : List Pg := [.v 10, .v 20]
def ch1 : List (Nat × Pg) := [(0, .v 11), (2, .v 30)]
/-- The transaction changes both existing pages (two journal records). -/
def ch2 : List (Nat × Pg) := [(0, .v 11), (1, .v 21)]

theorem newImg_ch1 : newImg O1 ch1 = [.v 11, .v 20, .v 30] := by decide +kernel

theorem atomic_full_1 : checkAtomic false O1 ch1 = true := by decide +kernel
theorem atomic_extra_1 : checkAtomic true O1 ch1 = true := by decide +kernel
theorem atomic_full_2 : checkAtomic false O1 ch2 = true := by decide +kernel
theorem app_full_1 : checkApp false O1 ch1 = true := by decide +kernel
theorem durable_extra_1 : checkDurableExtra O1 ch1 = true := by decide +kernel
theorem durable_extra_2 : checkDurableExtra O1 ch2 = true := by decide +kernel

/-! ## Counterexamples (SPEC obligations 6 and 9) -/

/-- **FULL is not durable** (SPEC obligation 6, [PR] synchronous): `commit()` returns after C;
a power crash in which the pending `unlink(jrnl)` is lost leaves the journal hot, and recovery
rolls back an acknowledged transaction. The result is consistent (`O`). -/
theorem cex_full_not_durable :
    let s := runActs (init O1) (commitActs false O1 ch1)
    s.pend = [.unlinkj] ∧ resultOf (crash s [.lost]) = O1 ∧ O1 ≠ newImg O1 ch1 := by
  decide +kernel

/-- Writing the database before the journal is synced (invariant 8 broken; SPEC obligation 9(a)):
database page writes and `fsync(db)` first, then the journal. A crash right after `fsync(db)`
finds no hot journal and keeps a mixture: page 1 new, page 3 absent. -/
def badActs (O : List Pg) (ch : List (Nat × Pg)) : List Act :=
  dbWrites ch ++ [.syncdb] ++ [.op .createj, .op (.wj 0 (.hdr 0 O.length))] ++
  numbered 1 (jrecs O ch) ++ [.syncj, .op (.wj 0 (.hdr (jrecs O ch).length O.length)), .syncj,
  .op .unlinkj]

theorem cex_db_before_journal :
    let s := runActs (init O1) ((badActs O1 ch1).take 1 ++ [.syncdb])
    let r := resultOf (crash s [])
    r = [.v 11, .v 20] ∧ r ≠ O1 ∧ r ≠ newImg O1 ch1 := by
  decide +kernel

/-- Deleting a hot journal ([AC] §9.5; SPEC obligation 9(b)): crash after D1 with page 1's write
landed and page 3's lost; the hot journal is then deleted by someone else; `open()` finds no hot
journal and keeps a mixture. -/
theorem cex_deleted_hot_journal :
    let as := commitActs false O1 ch1
    let s := runActs (init O1) (as.take 8)
    let F := crash s [.land, .lost]
    s.pend = [.wdb 0 (.v 11), .wdb 2 (.v 30)] ∧ (hot F).isSome = true ∧
    resultOf F = O1 ∧
    resultOf { F with jex := false, j := [] } = [.v 11, .v 20] := by
  decide +kernel


/-! ## Non-vacuity of the checker -/

/-- Property (i) of `checkAtomic` for an arbitrary action list. -/
def checkWith (as : List Act) (O : List Pg) (ch : List (Nat × Pg)) : Bool :=
  (List.range (as.length + 1)).all (fun k =>
    let s := runActs (init O) (as.take k)
    (allFates s.pend).all (fun g =>
      let r := resultOf (crash s g)
      r == O || r == newImg O ch))

/-- Number of (crash point, fate list) cases that `checkAtomic` examines at the first crash
(each is then combined with every second crash during recovery). -/
def nCases (as : List Act) (O : List Pg) : Nat :=
  ((List.range (as.length + 1)).map (fun k =>
    (allFates (runActs (init O) (as.take k)).pend).length)).foldl (· + ·) 0

/-- The checker accepts the real protocol and rejects the database-first protocol. -/
theorem checker_has_teeth :
    checkWith (commitActs false O1 ch1) O1 ch1 = true ∧
    checkWith (badActs O1 ch1) O1 ch1 = false ∧
    nCases (commitActs false O1 ch1) O1 = 47 ∧ nCases (commitActs false O1 ch2) O1 = 101 := by
  decide +kernel


/-- **Without A-create** (SPEC §5.3, [Unres U-S1]): if `fsync(jrnl)` does not make the journal's
directory entry durable, a power crash during D1 can lose the journal's creation while a database
write lands; no journal is hot and recovery keeps a mixture. So A-create (or a directory sync
after creating the journal) is necessary in this model. -/
def noAC : List Act → List Act
  | [] => []
  | .syncj :: t => .syncjw :: noAC t
  | a :: t => a :: noAC t

theorem cex_no_acreate :
    let as := noAC (commitActs false O1 ch1)
    let s := runActs (init O1) (as.take 8)
    s.pend = [.createj, .wdb 0 (.v 11), .wdb 2 (.v 30)] ∧
    resultOf (crash s [.lost, .land, .lost]) = [.v 11, .v 20] ∧
    checkWith as O1 ch1 = false := by
  decide +kernel

#print axioms cex_no_acreate
#print axioms checker_has_teeth
#print axioms atomic_full_1
#print axioms atomic_full_2
#print axioms app_full_1
#print axioms durable_extra_1
#print axioms cex_full_not_durable
#print axioms cex_db_before_journal
#print axioms cex_deleted_hot_journal

/-! ## Device-action counts (SPEC §7, G-1(b)): general, for every instance -/

def isFsync : Act → Bool
  | .syncdb | .syncj | .syncjw => true
  | _ => false

def isDirSync : Act → Bool
  | .syncdir => true
  | _ => false

def isDbWrite : Act → Bool
  | .op (.wdb _ _) => true
  | _ => false

theorem numbered_counts (l : List (Nat × Pg)) : ∀ k,
    (numbered k l).countP isFsync = 0 ∧ (numbered k l).countP isDirSync = 0 ∧
    (numbered k l).countP isDbWrite = 0 := by
  induction l with
  | nil => intro k; simp [numbered]
  | cons h t ih =>
    intro k
    obtain ⟨p, pg⟩ := h
    have := ih (k + 1)
    simp [numbered, isFsync, isDirSync, isDbWrite, this]

theorem dbWrites_counts (l : List (Nat × Pg)) :
    (dbWrites l).countP isFsync = 0 ∧ (dbWrites l).countP isDirSync = 0 ∧
    (dbWrites l).countP isDbWrite = l.length := by
  induction l with
  | nil => simp [dbWrites]
  | cons h t ih =>
    obtain ⟨p, pg⟩ := h
    simp [dbWrites, List.countP_cons, isFsync, isDirSync, isDbWrite, ih]

/-- **Commit cost** (SPEC §7, rollback-journal commit): for every database and change set, the
DELETE commit issues exactly 3 `fsync`s (J2, J4, D2), one directory sync under EXTRA and none
under FULL, and one database write per changed or new page. -/
theorem commit_counts (extra : Bool) (O : List Pg) (ch : List (Nat × Pg)) :
    (commitActs extra O ch).countP isFsync = 3 ∧
    (commitActs extra O ch).countP isDirSync = (if extra then 1 else 0) ∧
    (commitActs extra O ch).countP isDbWrite = ch.length := by
  have h1 := numbered_counts (jrecs O ch) 1
  have h2 := dbWrites_counts ch
  cases extra <;>
    simp [commitActs, List.countP_append, List.countP_cons, isFsync, isDirSync, isDbWrite,
      h1, h2]

theorem recOps_counts (l : List JS) :
    (recOps l).countP isFsync = 0 ∧ (recOps l).countP isDbWrite ≤ l.length := by
  induction l with
  | nil => simp [recOps]
  | cons h t ih =>
    cases h <;> simp [recOps, List.countP_cons, isFsync, isDbWrite, ih] <;> omega

/-- **Recovery cost** (SPEC §7): at most one `fsync`, and at most one page write per journal
slot read. -/
theorem recovery_counts (F : Files) : (recActs F).countP isFsync ≤ 1 := by
  unfold recActs
  split
  · simp
  · rename_i c n0 _
    have := (recOps_counts ((F.j.drop 1).take c)).1
    rw [List.countP_append, this]
    simp [List.countP_cons, List.countP_append, isFsync]

#print axioms commit_counts
#print axioms recovery_counts

end Quintessence.Validation.Real.SQLite.Journal
