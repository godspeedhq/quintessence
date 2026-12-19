/-!
# V4-C11: atomic replacement by rename plus directory fsync, under the challenge's crash model

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

One directory. Names and inodes are `Nat`; content is a list of blocks (`Nat`, 0 = a hole).
The challenge's crash model, verbatim in structure:
* (a) an inode's durable content is its content at its last `fsync` plus a prefix of the later
  writes, the last write in the prefix possibly torn at block granularity (any subset of its
  blocks reaches the disk; a missing block reads as a hole);
* (b) the durable namespace is the state at the last `fsyncDir` plus a prefix of the later
  namespace operations, each `rename` one atomic element of that sequence;
* (c) unnamed inodes do not survive.

A crash is `crash j ch`: `j` is the namespace prefix length, and `ch i = (m, mask)` the write
prefix and tear choice of inode `i`. **The permitted set is the set of `crash j ch` over all
choices**, a description linear in the pending operations; `outcomes` enumerates it only for
checking.

Machine-checked:
* `P_holds`: for the protocol `create(tmp); write(new); fsync(tmp); rename(tmp, target);
  fsyncDir()`, a crash after **every** prefix of the protocol and with **every** choice yields
  `readName(target) ∈ {old, new}`; after `fsyncDir()` every choice yields `new`.
* `no_fsync_breaks_P` (obligation 2): without `fsync(tmp)`, crashes give `target` empty or
  partial. `no_fsyncDir` (obligation 3): without `fsyncDir()`, every crash still gives
  `{old, new}`, but a crash after `rename` returned can give `old`.
* `example_run`: steps 1–7 (the three permitted states of step 4 exactly, the open-fd read,
  `stat`, the hard-link no-op, `EEXIST`, `unlink`).
-/

namespace Quintessence.Validation.V4.C11

abbrev Dir := List (Nat × Nat)     -- name ↦ inode (at most one entry per name)

def look (d : Dir) (n : Nat) : Option Nat := (d.find? (fun p => p.1 = n)).map Prod.snd
def setN (d : Dir) (n : Nat) : Option Nat → Dir
  | none => d.filter (fun p => p.1 ≠ n)
  | some i => (n, i) :: d.filter (fun p => p.1 ≠ n)

/-- A namespace operation is recorded by its effect: the names it sets, with their new inodes
(atomic as one element of the sequence). -/
abbrev NsOp := List (Nat × Option Nat)

def applyOp (d : Dir) (o : NsOp) : Dir := o.foldl (fun d p => setN d p.1 p.2) d

structure FS where
  dir : Dir
  ddir : Dir
  pend : List NsOp
  data : Nat → List Nat
  ddata : Nat → List Nat
  pw : Nat → List (List Nat)
  fds : List (Nat × Nat)            -- fd ↦ inode
  next : Nat

def upd (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

inductive R where
  | ok | fd (n : Nat) | enoent | eexist
  deriving DecidableEq, Repr

def create (s : FS) (n : Nat) (excl : Bool) : R × FS :=
  match look s.dir n with
  | some i => if excl then (.eexist, s) else (.fd i, { s with fds := (s.fds.length, i) :: s.fds })
  | none =>
    let i := s.next
    let op : NsOp := [(n, some i)]
    (.fd i, { s with
      dir := setN s.dir n (some i)
      pend := s.pend ++ [op]
      data := upd s.data i []
      ddata := upd s.ddata i []
      pw := upd s.pw i []
      next := i + 1 })

def openN (s : FS) (fd n : Nat) : R × FS :=
  match look s.dir n with
  | some i => (.ok, { s with fds := (fd, i) :: s.fds })
  | none => (.enoent, s)

def write (s : FS) (i : Nat) (b : List Nat) : FS :=
  { s with data := upd s.data i (s.data i ++ b), pw := upd s.pw i (s.pw i ++ [b]) }

def fsync (s : FS) (i : Nat) : FS :=
  { s with ddata := upd s.ddata i (s.data i), pw := upd s.pw i [] }

def fsyncDir (s : FS) : FS := { s with ddir := s.dir, pend := [] }

def ns (s : FS) (o : NsOp) : FS := { s with dir := applyOp s.dir o, pend := s.pend ++ [o] }

def rename (s : FS) (a b : Nat) : R × FS :=
  match look s.dir a with
  | none => (.enoent, s)
  | some i => if look s.dir b = some i then (.ok, s)          -- hard links: no-op
              else (.ok, ns s [(a, none), (b, some i)])

def renameNoReplace (s : FS) (a b : Nat) : R × FS :=
  match look s.dir a, look s.dir b with
  | none, _ => (.enoent, s)
  | some _, some _ => (.eexist, s)
  | some i, none => (.ok, ns s [(a, none), (b, some i)])

def exchange (s : FS) (a b : Nat) : R × FS :=
  match look s.dir a, look s.dir b with
  | some i, some j => (.ok, ns s [(a, some j), (b, some i)])
  | _, _ => (.enoent, s)

def link (s : FS) (a b : Nat) : R × FS :=
  match look s.dir a, look s.dir b with
  | none, _ => (.enoent, s)
  | some _, some _ => (.eexist, s)
  | some i, none => (.ok, ns s [(b, some i)])

def unlink (s : FS) (a : Nat) : R × FS :=
  match look s.dir a with
  | none => (.enoent, s)
  | some _ => (.ok, ns s [(a, none)])

def nlink (s : FS) (i : Nat) : Nat := (s.dir.filter (fun p => p.2 = i)).length
def stat (s : FS) (n : Nat) : Option (Nat × Nat) := (look s.dir n).map fun i => (i, nlink s i)
def readFd (s : FS) (fd : Nat) : Option (List Nat) := (look s.fds fd).map s.data
def readName (s : FS) (n : Nat) : Option (List Nat) := (look s.dir n).map s.data

/-! ## Crash -/

def tear (b : List Nat) (mask : List Bool) : List Nat :=
  (b.zip mask).map fun p => if p.2 then p.1 else 0

/-- Durable content of an inode under choice `(m, mask)`. -/
def durable (s : FS) (i : Nat) (c : Nat × List Bool) : List Nat :=
  let ws := s.pw i
  if c.1 = 0 then s.ddata i
  else s.ddata i ++ (ws.take (c.1 - 1)).flatten ++ tear (ws.getD (c.1 - 1) []) c.2

def crash (s : FS) (j : Nat) (ch : Nat → Nat × List Bool) : FS :=
  let d := (s.pend.take j).foldl applyOp s.ddir
  let content : Nat → List Nat := fun i => durable s i (ch i)
  -- (c): only named inodes survive; the others are unreachable and their content irrelevant
  { dir := d, ddir := d, pend := [], data := content, ddata := content,
    pw := fun _ => [], fds := [], next := s.next }

/-! ### Enumeration of the permitted set (for checking only) -/

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).flatMap fun m => [false :: m, true :: m]

def choicesFor (s : FS) (i : Nat) : List (Nat × List Bool) :=
  (0, []) :: ((List.range (s.pw i).length).flatMap fun m =>
    (masks ((s.pw i).getD m []).length).map fun mk => (m + 1, mk))

/-- Choice functions over the inodes `1..3` (all inodes of the scenarios). -/
def choiceFns (s : FS) : List (Nat → Nat × List Bool) :=
  (choicesFor s 1).flatMap fun c1 => (choicesFor s 2).flatMap fun c2 =>
    (choicesFor s 3).map fun c3 => fun i => if i = 1 then c1 else if i = 2 then c2 else c3

def outcomes (s : FS) : List FS :=
  (List.range (s.pend.length + 1)).flatMap fun j => (choiceFns s).map (crash s j)

/-- The observable part of a post-crash state: each name with its inode and content. -/
def view (s : FS) : List (Nat × Nat × List Nat) :=
  ([0, 1, 2, 3].filterMap fun n => (look s.dir n).map fun i => (n, i, s.data i))

/-! ## The protocol -/

-- names: 0 = "cfg" (target), 1 = "cfg.tmp", 2 = "cfg2", 3 = "sub"
def OLD : List Nat := [1]
def NEW : List Nat := [2, 3]       -- two blocks, so a torn write is visible

def s0 : FS :=
  { dir := [(0, 1)], ddir := [(0, 1)], pend := [], data := fun i => if i = 1 then OLD else [],
    ddata := fun i => if i = 1 then OLD else [], pw := fun _ => [], fds := [], next := 2 }

/-- The protocol's states after each prefix (0..5 steps), with or without the fsyncs. -/
def proto (doFsync doDir : Bool) : List FS :=
  let s1 := (create s0 1 true).2
  let s2 := write s1 2 NEW
  let s3 := if doFsync then fsync s2 2 else s2
  let s4 := (rename s3 1 0).2
  let s5 := if doDir then fsyncDir s4 else s4
  [s0, s1, s2, s3, s4, s5]

def okTarget (s : FS) : Bool := readName s 0 == some OLD || readName s 0 == some NEW

theorem P_holds :
    (proto true true).all (fun s => (outcomes s).all okTarget) = true ∧
    (outcomes ((proto true true).getD 5 s0)).all (fun t => readName t 0 == some NEW) = true := by
  decide

theorem no_fsync_breaks_P :
    (outcomes ((proto false true).getD 5 s0)).any (fun t => readName t 0 == some []) = true ∧
    (outcomes ((proto false true).getD 5 s0)).any (fun t => readName t 0 == some [2, 0]) = true := by
  decide

theorem no_fsyncDir :
    (proto true false).all (fun s => (outcomes s).all okTarget) = true ∧
    (outcomes ((proto true false).getD 4 s0)).any (fun t => readName t 0 == some OLD) = true := by
  decide

/-! ## Example run -/

/-- 1. reader opens cfg (fd 7); 2. create/write/fsync/rename. -/
def e2 : FS :=
  let a := (openN s0 7 0).2
  let b := (create a 1 true).2
  let c := fsync (write b 2 NEW) 2
  (rename c 1 0).2

def e5 : FS := fsyncDir e2

def dedup (l : List (List (Nat × Nat × List Nat))) : List (List (Nat × Nat × List Nat)) :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

theorem example_run :
    -- 3. stat, ENOENT for the temporary name, the open fd still reads the old content
    stat e2 0 = some (2, 1) ∧ stat e2 1 = none ∧ readFd e2 7 = some OLD ∧ nlink e2 1 = 0 ∧
    -- 4. crash before fsyncDir: exactly the three permitted states
    e2.pend = [[(1, some 2)], [(1, none), (0, some 2)]] ∧
    dedup ((outcomes e2).map view) =
      [[(0, 1, OLD)], [(0, 1, OLD), (1, 2, NEW)], [(0, 2, NEW)]] ∧
    -- 5. with fsyncDir: only {cfg → 2 "new"}
    dedup ((outcomes e5).map view) = [[(0, 2, NEW)]] ∧
    -- 6. without fsync(ino 2): {cfg → 2 ""} is permitted
    ((outcomes (rename (write ((create ((openN s0 7 0).2) 1 true).2) 2 NEW) 1 0).2).map view).contains
      [(0, 2, [])] = true ∧
    -- 7. from state 5
    (let a := (link e5 0 2).2
     let b := rename a 0 2
     let c := renameNoReplace b.2 2 0
     let d := (unlink c.2 2).2
     stat a 0 = some (2, 2) ∧ b.1 = .ok ∧ stat b.2 0 = some (2, 2) ∧ stat b.2 2 = some (2, 2) ∧
     b.2.pend = a.pend ∧ c.1 = .eexist ∧ stat d 0 = some (2, 1)) := by
  decide

#print axioms P_holds
#print axioms no_fsync_breaks_P
#print axioms no_fsyncDir
#print axioms example_run

end Quintessence.Validation.V4.C11
