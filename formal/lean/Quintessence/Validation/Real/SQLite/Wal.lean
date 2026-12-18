/-!
# Real-structure test R-1 (SQLite): WAL commit, checkpoint, reset and recovery, S-level model

Status: S-level (FS-13) model of `validation/real-structures/sqlite/SPEC.md` §5.5 and §5.6 (WAL
rows), standalone (does not import the C-5 machine). Checks are **bounded and exhaustive** by
kernel evaluation (`decide +kernel`) on one scenario: three transactions with a checkpoint and a
WAL reset in between, for every crash point and every fate (lost / landed / torn) of every
pending device operation, under synchronous FULL and NORMAL.

Abstraction (SPEC §10.2): the cumulative checksum is replaced by a **perfect validity rule**: a
frame is valid iff it and every earlier frame are intact (not torn) and carry the header's salt.
This keeps the "cumulative" prefix property of [FF] §4.1 and the salt rule of [FF] §4.4, and
idealises checksum collisions away. Crash outcomes are applied in issue order (as in
`Journal.lean`).
-/

namespace Quintessence.Validation.Real.SQLite.Wal

inductive Pg where
  | v (n : Nat)
  | garbage
  deriving DecidableEq, Repr

/-- A WAL frame `(page, commitSize, salt, image)` ([FF] §4.1; `commitSize = 0` for a non-commit
frame), or garbage. -/
inductive Fr where
  | f (p csz salt : Nat) (pg : Pg)
  | garbage
  deriving DecidableEq, Repr

def wr {α : Type} (d : α) : List α → Nat → α → List α
  | [], 0, x => [x]
  | [], i + 1, x => d :: wr d [] i x
  | _ :: t, 0, x => x :: t
  | h :: t, i + 1, x => h :: wr d t i x

/-- Durable files: the database, the WAL header's salt (`none`: absent or torn), the frames. -/
structure Files where
  db : List Pg
  hdr : Option Nat
  w : List Fr
  deriving DecidableEq, Repr

inductive Op where
  | wdb (i : Nat) (pg : Pg)
  | whdr (salt : Nat)
  | whdrBad
  | wf (i : Nat) (fr : Fr)
  deriving DecidableEq, Repr

def Op.apply (F : Files) : Op → Files
  | .wdb i pg => { F with db := wr .garbage F.db i pg }
  | .whdr s => { F with hdr := some s }
  | .whdrBad => { F with hdr := none }
  | .wf i fr => { F with w := wr .garbage F.w i fr }

def Op.torn : Op → Option Op
  | .wdb i _ => some (.wdb i .garbage)
  | .whdr _ => some .whdrBad
  | .wf i _ => some (.wf i .garbage)
  | .whdrBad => none

def Op.isDb : Op → Bool
  | .wdb .. => true
  | _ => false

def Op.isW : Op → Bool
  | .wdb .. => false
  | _ => true

structure St where
  dur : Files
  pend : List Op
  deriving DecidableEq, Repr

def applyAll (F : Files) (os : List Op) : Files := os.foldl Op.apply F

def syncBy (p : Op → Bool) (s : St) : St :=
  { dur := applyAll s.dur (s.pend.filter p), pend := s.pend.filter (fun o => !p o) }

/-- Device actions, plus three bookkeeping markers that change no file: `endFrames` (a commit's
frames have all been issued), `ack` (`commit()` returned). -/
inductive Act where
  | op (o : Op)
  | syncdb
  | syncw
  | endFrames
  | ack
  deriving DecidableEq, Repr

/-- Run state: files, and the counters `issued` (commits whose frames are all issued), `b`
(commits whose frames are durable: issued before the last `fsync(wal)`), `a` (acknowledged). -/
structure RS where
  s : St
  issued : Nat
  b : Nat
  a : Nat
  deriving DecidableEq, Repr

def Act.run (r : RS) : Act → RS
  | .op o => { r with s := { r.s with pend := r.s.pend ++ [o] } }
  | .syncdb => { r with s := syncBy Op.isDb r.s }
  | .syncw => { r with s := syncBy Op.isW r.s, b := r.issued }
  | .endFrames => { r with issued := r.issued + 1 }
  | .ack => { r with a := r.a + 1 }

def runActs (r : RS) (as : List Act) : RS := as.foldl Act.run r

/-! ## Crashes (as in `Journal.lean`) -/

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

def crash (s : St) (fs : List Fate) : Files := crashApply s.dur s.pend fs

/-! ## Reading and recovery ([FF] §4.1, §4.5; [WF] §3) -/

/-- The valid prefix: stop at the first torn frame or salt mismatch ("The scan stops at the end
of the file or at the first invalid checksum"). -/
def validPrefix (salt : Nat) : List Fr → List Fr
  | .f p c s pg :: t =>
    if s = salt ∧ pg ≠ .garbage then .f p c s pg :: validPrefix salt t else []
  | _ => []

def lcAux : List Fr → Nat → Nat → Nat
  | [], _, b => b
  | .f _ c _ _ :: t, i, b => lcAux t (i + 1) (if 0 < c then i + 1 else b)
  | .garbage :: t, i, b => lcAux t (i + 1) b

/-- Recovery: "The mxFrame field is set to the index of the last valid commit frame". -/
def recoverMx (F : Files) : Nat :=
  match F.hdr with
  | none => 0
  | some s => lcAux (validPrefix s F.w) 0 0

def applyFrames (db : List Pg) : List Fr → List Pg
  | [] => db
  | .f p _ _ pg :: t => applyFrames (wr .garbage db p pg) t
  | .garbage :: t => applyFrames db t

def lastCsz : List Fr → Nat → Nat
  | [], d => d
  | .f _ c _ _ :: t, d => lastCsz t (if 0 < c then c else d)
  | .garbage :: t, d => lastCsz t d

/-- The WAL view up to `mx` ([FF] §4.5: the last valid instance of a page at or before the last
commit frame, else the database page), cut to the last commit's size. -/
def view (F : Files) (mx : Nat) : List Pg :=
  let fs := F.w.take mx
  (applyFrames F.db fs).take (lastCsz fs F.db.length)

/-- The logical content `open()` yields after a crash. -/
def recovered (F : Files) : List Pg := view F (recoverMx F)

/-! ## The protocol (SPEC §5.5) -/

/-- Volatile wal-index state: `mxFrame`, `nBackfill`, the current salt. -/
structure Vol where
  mx : Nat
  nb : Nat
  salt : Nat
  deriving DecidableEq, Repr

def mkFrames (pos salt sz : Nat) : List (Nat × Pg) → List Act
  | [] => []
  | [(p, pg)] => [.op (.wf pos (.f p sz salt pg))]
  | (p, pg) :: t => .op (.wf pos (.f p 0 salt pg)) :: mkFrames (pos + 1) salt sz t

/-- Commit: W0 (reset with `salt + 1` if every frame has been backfilled), W1 frames, W2
`fsync(wal)` only under FULL. `saltStep = 0` models the broken variant without the salt change
(SPEC obligation 9(c)). -/
def commitActs (full : Bool) (saltStep : Nat) (vol : Vol) (ch : List (Nat × Pg)) (sz : Nat) :
    List Act × Vol :=
  let reset := vol.nb == vol.mx
  let start := if reset then 0 else vol.mx
  let salt := if reset then vol.salt + saltStep else vol.salt
  let pre := if reset then [Act.op (.whdr salt)] else []
  (pre ++ mkFrames start salt sz ch ++ [.endFrames] ++ (if full then [.syncw] else []) ++ [.ack],
    { mx := start + ch.length, nb := if reset then 0 else vol.nb, salt := salt })

def pagesOf : List Fr → List Nat
  | [] => []
  | .f p _ _ _ :: t => p :: pagesOf t
  | .garbage :: t => pagesOf t

def ckWrites (img : List Pg) : List Nat → List Act
  | [] => []
  | p :: t => .op (.wdb p (img.getD p .garbage)) :: ckWrites img t

/-- Checkpoint ([FF] §4.3): K1 `fsync(wal)`; K2 copy each page that has a frame to the database;
K3 `fsync(db)`; then `nBackfill := mxFrame`. `F` is the files as the OS cache shows them. -/
def ckptActs (F : Files) (vol : Vol) : List Act × Vol :=
  let img := view F vol.mx
  ([.syncw] ++ ckWrites img (pagesOf (F.w.take vol.mx)) ++ [.syncdb], { vol with nb := vol.mx })

inductive Step where
  | commit (ch : List (Nat × Pg)) (sz : Nat)
  | ckpt
  deriving DecidableEq, Repr

def visible (r : RS) : Files := applyAll r.s.dur r.s.pend

/-- Expand a scenario into device actions, threading the volatile state. -/
def expand (full : Bool) (saltStep : Nat) : List Step → RS → Vol → List Act
  | [], _, _ => []
  | .commit ch sz :: t, r, vol =>
    let (as, vol') := commitActs full saltStep vol ch sz
    as ++ expand full saltStep t (runActs r as) vol'
  | .ckpt :: t, r, vol =>
    let (as, vol') := ckptActs (visible r) vol
    as ++ expand full saltStep t (runActs r as) vol'

def O : List Pg := [.v 10, .v 20]

/-- T1 changes page 1; T2 changes page 2 and appends page 3; checkpoint; T3 (after the reset)
changes page 2 again. -/
def scen : List Step :=
  [.commit [(0, .v 11)] 2, .commit [(1, .v 21), (2, .v 30)] 3, .ckpt, .commit [(1, .v 22)] 3]

/-- The committed logical states C₀ … C₃. -/
def C : List (List Pg) :=
  [O, [.v 11, .v 20], [.v 11, .v 21, .v 30], [.v 11, .v 22, .v 30]]

def r0 : RS := ⟨⟨⟨O, none, []⟩, []⟩, 0, 0, 0⟩
def v0 : Vol := ⟨0, 0, 0⟩

def acts (full : Bool) (saltStep : Nat) : List Act := expand full saltStep scen r0 v0

/-- Some committed state `C_j` with `j ≥ lo` equals `x`. -/
def isCommittedFrom (lo : Nat) (x : List Pg) : Bool :=
  (List.range C.length).any (fun j => decide (lo ≤ j) && C.getD j [] == x)

/-- **WAL atomicity, prefix recovery and the durability floor** (SPEC obligations 7, 8, 10):
for every crash point and fate list, the recovered content is a whole committed state `C_j` with
`j ≥ b` (the commits made durable by an `fsync(wal)`), and under FULL with `j ≥ a` (every
acknowledged commit). -/
def checkWal (full : Bool) (saltStep : Nat) : Bool :=
  let as := acts full saltStep
  (List.range (as.length + 1)).all (fun k =>
    let r := runActs r0 (as.take k)
    (allFates r.s.pend).all (fun g =>
      isCommittedFrom (if full then max r.a r.b else r.b) (recovered (crash r.s g))))

/-- Without any crash, the visible view after the whole scenario is C₃ (the model computes the
right states). -/
theorem scenario_ok :
    let r := runActs r0 (acts true 1)
    view (visible r) (recoverMx (visible r)) = [.v 11, .v 22, .v 30] ∧ r.a = 3 := by
  decide +kernel

theorem wal_full : checkWal true 1 = true := by decide +kernel
theorem wal_normal : checkWal false 1 = true := by decide +kernel

/-- **NORMAL loses an acknowledged commit** (SPEC obligation 7's counterexample; [PR]
synchronous NORMAL): T1's `commit()` returns with its header and frame still pending; a power
crash loses them; recovery yields C₀. -/
theorem cex_normal_not_durable :
    let as := acts false 1
    let r := runActs r0 (as.take 4)
    r.a = 1 ∧ r.s.pend.length = 2 ∧ recovered (crash r.s [.lost, .lost]) = O := by
  decide +kernel

/-- **Without the salt change at reset** (SPEC obligation 9(c)): under FULL, T3 is acknowledged
with its frame durable at position 0, but T2's old frames at positions 1–2 keep a valid salt;
recovery replays them after T3's frame and page 2 reverts to T2's image: an acknowledged commit
is lost. Under the abstracted checksum (salt only, no chaining), this trace exists; with SQLite's
cumulative checksum the old frames would also fail the chain (recorded in RESULT.md). -/
theorem cex_no_salt :
    let as := acts true 0
    let r := runActs r0 as
    r.a = 3 ∧ recovered (crash r.s []) = [.v 11, .v 21, .v 30] ∧ checkWal true 0 = false := by
  decide +kernel

/-- Non-vacuity: number of (crash point, fate list) cases examined. -/
def nCases (full : Bool) : Nat :=
  let as := acts full 1
  ((List.range (as.length + 1)).map (fun k =>
    (allFates (runActs r0 (as.take k)).s.pend).length)).foldl (· + ·) 0

theorem cases_examined : nCases true = 111 ∧ nCases false = 372 := by decide +kernel

/-- **Application crash** (SPEC §5.6 first row): every pending operation lands; under both FULL and
NORMAL the recovered content is `C_j` with `j ≥ a`. -/
def checkApp (full : Bool) : Bool :=
  let as := acts full 1
  (List.range (as.length + 1)).all (fun k =>
    let r := runActs r0 (as.take k)
    isCommittedFrom r.a (recovered (visible r)))

theorem wal_app : checkApp true = true ∧ checkApp false = true := by decide +kernel

#print axioms wal_app
#print axioms scenario_ok
#print axioms wal_full
#print axioms wal_normal
#print axioms cex_normal_not_durable
#print axioms cex_no_salt
#print axioms cases_examined

/-! ## Device-action counts (SPEC §7, G-1(b)): general -/

def isSync : Act → Bool
  | .syncdb | .syncw => true
  | _ => false

def isFrame : Act → Bool
  | .op (.wf _ _) => true
  | _ => false

def isDbWrite : Act → Bool
  | .op (.wdb _ _) => true
  | _ => false

theorem mkFrames_counts (l : List (Nat × Pg)) : ∀ pos salt sz,
    (mkFrames pos salt sz l).countP isSync = 0 ∧
    (mkFrames pos salt sz l).countP isFrame = l.length := by
  induction l with
  | nil => intro pos salt sz; simp [mkFrames]
  | cons h t ih =>
    intro pos salt sz
    obtain ⟨p, pg⟩ := h
    cases t with
    | nil => simp [mkFrames, isSync, isFrame]
    | cons h2 t2 =>
      have := ih (pos + 1) salt sz
      simp only [mkFrames, List.countP_cons, this, isSync, isFrame]
      simp

/-- **WAL commit cost** (SPEC §7): one frame per changed page; one `fsync` under FULL, none under
NORMAL. -/
theorem commit_counts (full : Bool) (st : Nat) (vol : Vol) (ch : List (Nat × Pg)) (sz : Nat) :
    (commitActs full st vol ch sz).1.countP isSync = (if full then 1 else 0) ∧
    (commitActs full st vol ch sz).1.countP isFrame = ch.length := by
  have h := fun pos salt => mkFrames_counts ch pos salt sz
  cases full <;> cases hr : (vol.nb == vol.mx) <;>
    simp [commitActs, hr, List.countP_append, List.countP_cons, isSync, isFrame, h]

theorem ckWrites_counts (img : List Pg) (ps : List Nat) :
    (ckWrites img ps).countP isSync = 0 ∧ (ckWrites img ps).countP isDbWrite = ps.length := by
  induction ps with
  | nil => simp [ckWrites]
  | cons p t ih => simp [ckWrites, List.countP_cons, isSync, isDbWrite, ih]

/-- **Checkpoint cost** (SPEC §7): exactly 2 `fsync`s (K1, K3) and one database write per frame
up to `mxFrame` (so at most the number of frames). -/
theorem ckpt_counts (F : Files) (vol : Vol) :
    (ckptActs F vol).1.countP isSync = 2 ∧
    (ckptActs F vol).1.countP isDbWrite = (pagesOf (F.w.take vol.mx)).length := by
  have h := ckWrites_counts (view F vol.mx) (pagesOf (F.w.take vol.mx))
  simp [ckptActs, List.countP_append, List.countP_cons, isSync, isDbWrite, h]

#print axioms commit_counts
#print axioms ckpt_counts

end Quintessence.Validation.Real.SQLite.Wal
