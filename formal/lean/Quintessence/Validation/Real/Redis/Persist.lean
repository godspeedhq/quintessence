/-!
# Real-structure test R-3 (Redis): persistence modes, crashes and restart, S-level model

Status: S-level (FS-13) model of `validation/real-structures/redis-zset/SPEC.md` §2.4–§2.6,
§5 and §8 obligations 7–10 (and the persistence part of 11). Standalone: it does **not** import
the C-5 machine. Checks are **bounded and exhaustive** by kernel evaluation (`decide +kernel`):
every schedule of environment and client steps up to a stated length from the empty state,
every crash point along it, both crash kinds, and for a power crash every fate of every pending
operation (an AOF file's pending appends land as any prefix, possibly followed by one torn
record; a pending whole-file write is lost, lands or is torn).

Abstraction (declared): the `k`-th write command produces record `k`, and a database image is
the list of record numbers applied, so `M_j` is `[1, …, j]`. Record contents are the business
of `Cmd.lean` (`partA_replay`); here only **which** records survive matters. Time advances by
600 ms per `tick` (so a 1000 ms window is crossed). One crash per run (repeated crashes are not
explored). Steps: `cmd` (a write command), `flush` (`always`: write + fsync + reply), `write`
(`aof_write`), `fsync` (`aof_fsync`), `tick`, `bg` (the next BGSAVE step: fork, write, fsync,
rename), `rw` (the next rewrite step: start, write base, fsync base, temp manifest, swap).
-/

namespace Quintessence.Validation.Real.Redis.Persist

inductive Pol where
  | always | everysec | no
  deriving DecidableEq, Repr

inductive Mode where
  | none | rdb
  | aof (f : Pol)
  | both (f : Pol)
  deriving DecidableEq, Repr

/-- `aman`/`ardb` = assumptions A-MAN / A-RDB of SPEC §10.2 (true = assumed). -/
structure Cfg where
  mode : Mode
  aman : Bool
  ardb : Bool
  deriving DecidableEq, Repr

def aofOn : Mode → Bool
  | .aof _ => true
  | .both _ => true
  | _ => false

def rdbOn : Mode → Bool
  | .rdb => true
  | .both _ => true
  | _ => false

def pol : Mode → Option Pol
  | .aof f => some f
  | .both f => some f
  | _ => none

/-- An AOF log entry: record `i`, or a torn record. -/
inductive LE where
  | r (i : Nat)
  | torn
  deriving DecidableEq, Repr

inductive Img where
  | ok (l : List Nat)
  | garbage
  deriving DecidableEq, Repr

/-- A whole-file image (RDB, temporary RDB, AOF base): durable content and a pending write. -/
structure IF where
  dur : Option Img
  pend : Option Img
  deriving DecidableEq, Repr

/-- An incremental AOF file: durable entries and OS-pending appends. -/
structure AF where
  dur : List LE
  pend : List LE
  deriving DecidableEq, Repr

structure St where
  mem : List Nat
  n : Nat
  now : Int
  acks : List (Nat × Int)
  unacked : Bool
  buf : List Nat
  bg : Nat
  snap : List Nat
  forkAt : Nat
  lastRdb : Nat
  rw : Nat
  rwSnap : List Nat
  files : List AF
  cur : Nat
  man : Option Nat × List Nat
  bases : List IF
  manTmp : Option (Option Nat × List Nat)
  rdb : IF
  rdbTmp : IF
  nW : Nat
  nF : Nat
  deriving DecidableEq, Repr

def init : St :=
  { mem := [], n := 0, now := 0, acks := [], unacked := false, buf := [], bg := 0, snap := [],
    forkAt := 0, lastRdb := 0, rw := 0, rwSnap := [], files := [⟨[], []⟩], cur := 0,
    man := (none, [0]), bases := [], manTmp := none, rdb := ⟨none, none⟩, rdbTmp := ⟨none, none⟩,
    nW := 0, nF := 0 }

def setAt {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, g => g x :: xs
  | x :: xs, i + 1, g => x :: setAt xs i g

/-- `write(2)` of the buffer to the current incremental file. -/
def writeCur (st : St) : St :=
  { st with
    files := setAt st.files st.cur (fun f => ⟨f.dur, f.pend ++ st.buf.map LE.r⟩), buf := [],
    nW := st.nW + 1 }

/-- `fsync` of the current incremental file. -/
def fsyncCur (st : St) : St :=
  { st with files := setAt st.files st.cur (fun f => ⟨f.dur ++ f.pend, []⟩), nF := st.nF + 1 }

/-! ## Replay (SPEC §5.3) -/

def ids : List LE → Option (List Nat)
  | [] => some []
  | .r i :: t => (ids t).map (i :: ·)
  | [.torn] => some []
  | .torn :: _ :: _ => none

def emptyAF : AF := ⟨[], []⟩
def emptyIF : IF := ⟨none, none⟩

/-- Replay a manifest; `land` = as if every pending write had landed (the app view). -/
def replayM (st : St) (m : Option Nat × List Nat) (land : Bool) : Option (List Nat) :=
  let base : Option (List Nat) := match m.1 with
    | none => some []
    | some b =>
      let bf := st.bases.getD b emptyIF
      match (if land then (match bf.pend with | some x => some x | none => bf.dur) else bf.dur) with
      | some (.ok l) => some l
      | _ => none
  let es := m.2.flatMap (fun i => let f := st.files.getD i emptyAF; if land then f.dur ++ f.pend else f.dur)
  match base, ids es with
  | some b, some l => some (b ++ l)
  | _, _ => none

def durIds (st : St) : List Nat := (replayM st st.man false).getD []

def restart (m : Mode) (st : St) : Option (List Nat) :=
  match m with
  | .none => some []
  | .rdb => match st.rdb.dur with
    | none => some []
    | some (.ok l) => some l
    | some .garbage => none
  | _ => replayM st st.man false

/-! ## Steps -/

inductive Step where
  | cmd | flush | write | fsync | tick | bg | rw
  deriving DecidableEq, Repr

/-- A-ES (SPEC §5.1): `tick(t)` fails if a record acknowledged at a time `≤ t − δ` is not durable. -/
def fsyncDue (st : St) (t : Int) : Bool :=
  st.acks.any (fun a => decide (a.2 ≤ t - 1000) && !((durIds st).contains a.1))

def step (cfg : Cfg) (st : St) : Step → St
  | .cmd =>
    if pol cfg.mode == some .always && st.unacked then st else
    let i := st.n + 1
    let st1 := { st with
      n := i, mem := st.mem ++ [i], buf := if aofOn cfg.mode then st.buf ++ [i] else st.buf }
    if pol cfg.mode == some .always then { st1 with unacked := true }
    else { st1 with acks := st.acks ++ [(i, st.now)] }
  | .flush =>
    if pol cfg.mode == some .always && st.unacked then
      let st1 := fsyncCur (writeCur st)
      { st1 with unacked := false, acks := st.acks ++ [(st.n, st.now)] }
    else st
  | .write => if aofOn cfg.mode then writeCur st else st
  | .fsync => if aofOn cfg.mode then fsyncCur st else st
  | .tick =>
    let t := st.now + 600
    if pol cfg.mode == some .everysec && fsyncDue st t then st else { st with now := t }
  | .bg =>
    if !rdbOn cfg.mode then st else
    match st.bg with
    | 0 => if st.rw != 0 then st else { st with bg := 1, snap := st.mem, forkAt := st.n }
    | 1 => { st with bg := 2, rdbTmp := ⟨none, some (.ok st.snap)⟩ }
    | 2 =>
      if cfg.ardb then { st with bg := 3, rdbTmp := ⟨st.rdbTmp.pend, none⟩ }
      else { st with bg := 0, rdb := st.rdbTmp, rdbTmp := emptyIF, lastRdb := st.forkAt }
    | _ => { st with bg := 0, rdb := st.rdbTmp, rdbTmp := emptyIF, lastRdb := st.forkAt }
  | .rw =>
    if !aofOn cfg.mode then st else
    match st.rw with
    | 0 =>
      if st.bg != 0 then st else
      let st1 := writeCur st
      let st2 := if cfg.aman then fsyncCur st1 else st1
      let nf := st2.files.length
      { st2 with
        rw := 1, rwSnap := st.mem, files := st2.files ++ [emptyAF], cur := nf,
        man := (st2.man.1, st2.man.2 ++ [nf]) }
    | 1 => { st with rw := 2, bases := st.bases ++ [⟨none, some (.ok st.rwSnap)⟩] }
    | 2 => { st with rw := 3, bases := setAt st.bases (st.bases.length - 1) (fun b => ⟨b.pend, none⟩) }
    | 3 => { st with rw := 4, manTmp := some (some (st.bases.length - 1), [st.cur]) }
    | _ => { st with rw := 0, man := st.manTmp.getD st.man, manTmp := none }

def run (cfg : Cfg) (st : St) (l : List Step) : St := l.foldl (step cfg) st

/-! ## Crashes (SPEC §5.1) -/

def afChoices (f : AF) : Nat := 2 * f.pend.length + 1

/-- Choice `c ≤ L`: a prefix of length `c` lands; `c = L + 1 + k`: a prefix of length `k`
lands followed by one torn record (A-AOF). -/
def afLand (f : AF) (c : Nat) : AF :=
  let L := f.pend.length
  if c ≤ L then ⟨f.dur ++ f.pend.take c, []⟩ else ⟨f.dur ++ f.pend.take (c - L - 1) ++ [.torn], []⟩

def ifChoices (f : IF) : Nat := if f.pend.isSome then 3 else 1

/-- 0: lost, 1: lands, 2: torn. -/
def ifLand (f : IF) (c : Nat) : IF :=
  match f.pend with
  | none => f
  | some x => if c = 0 then ⟨f.dur, none⟩ else if c = 1 then ⟨some x, none⟩ else ⟨some .garbage, none⟩

def vecs : List Nat → List (List Nat)
  | [] => [[]]
  | c :: cs => (List.range c).flatMap (fun x => (vecs cs).map (x :: ·))

def fates (st : St) : List (List Nat) :=
  vecs (st.files.map afChoices ++ st.bases.map ifChoices ++ [ifChoices st.rdb, ifChoices st.rdbTmp])

/-- `crash(power, sel)`: only the files matter for restart. -/
def crashPower (st : St) (v : List Nat) : St :=
  let nf := st.files.length
  let nb := st.bases.length
  { st with
    files := (List.range nf).map (fun i => afLand (st.files.getD i emptyAF) (v.getD i 0)),
    bases := (List.range nb).map (fun i => ifLand (st.bases.getD i emptyIF) (v.getD (nf + i) 0)),
    rdb := ifLand st.rdb (v.getD (nf + nb) 0),
    rdbTmp := ifLand st.rdbTmp (v.getD (nf + nb + 1) 0) }

/-- `crash(app)`: every OS-pending operation lands. -/
def crashApp (st : St) : St :=
  { st with
    files := st.files.map (fun f => afLand f f.pend.length),
    bases := st.bases.map (fun b => ifLand b 1), rdb := ifLand st.rdb 1, rdbTmp := ifLand st.rdbTmp 1 }

/-! ## The guarantees of SPEC §5.4 -/

/-- Largest acknowledged record index among acknowledgements whose time satisfies `p`. -/
def aMax (acks : List (Nat × Int)) (p : Int → Bool) : Nat :=
  acks.foldl (fun m a => if p a.2 && m < a.1 then a.1 else m) 0

def okAfter (cfg : Cfg) (st : St) (r : Option (List Nat)) : Bool :=
  match r with
  | none => false
  | some l =>
    let j := l.length
    decide (l = List.range' 1 j) && decide (j ≤ st.n) &&
    match cfg.mode with
    | .none => j == 0
    | .rdb => j == st.lastRdb
    | .aof f | .both f =>
      decide ((durIds st).length ≤ j) &&
      match f with
      | .always => decide (aMax st.acks (fun _ => true) ≤ j)
      | .everysec => decide (aMax st.acks (fun t => decide (t ≤ st.now - 1000)) ≤ j)
      | .no => true

/-- Obligation 8: once the temporary manifest is persisted, it replays to the same image as the
live manifest, for the durable content and for the content with every pending write landed. -/
def rwOk (st : St) : Bool :=
  st.rw != 4 ||
    match st.manTmp with
    | some mt => replayM st mt false == replayM st st.man false && replayM st mt true == replayM st st.man true
    | none => false

def checkState (cfg : Cfg) (st : St) : Bool :=
  okAfter cfg st (restart cfg.mode (crashApp st)) &&
  (fates st).all (fun v => okAfter cfg st (restart cfg.mode (crashPower st v))) &&
  rwOk st

/-- Every schedule over the alphabet `A` of length `≤ k`, checked at every state it reaches. -/
def explore (cfg : Cfg) (A : List Step) : Nat → St → Bool
  | 0, st => checkState cfg st
  | k + 1, st => checkState cfg st && A.all (fun a => explore cfg A k (step cfg st a))

def cfgOf (m : Mode) : Cfg := ⟨m, true, true⟩

/-! ## Obligations 7, 8, 10: exhaustive bounded checks per mode -/

theorem none_all : explore (cfgOf .none) [.cmd, .tick, .write] 4 init = true := by decide +kernel

theorem rdb_all : explore (cfgOf .rdb) [.cmd, .bg] 7 init = true := by decide +kernel

theorem always_all : explore (cfgOf (.aof .always)) [.cmd, .flush, .rw] 7 init = true := by decide +kernel

theorem everysec_all : explore (cfgOf (.aof .everysec)) [.cmd, .write, .fsync, .tick, .rw] 5 init = true := by
  decide +kernel

theorem everysec_norw : explore (cfgOf (.aof .everysec)) [.cmd, .write, .fsync, .tick] 6 init = true := by
  decide +kernel

theorem no_all : explore (cfgOf (.aof .no)) [.cmd, .write, .fsync, .rw] 6 init = true := by decide +kernel

theorem both_all : explore (cfgOf (.both .everysec)) [.cmd, .write, .fsync, .bg, .rw] 5 init = true := by
  decide +kernel

/-- The exhaustive checker has teeth: without A-MAN, or without A-RDB, the same exploration
finds a violation. -/
theorem explore_teeth :
    explore ⟨.aof .everysec, false, true⟩ [.cmd, .write, .fsync, .rw] 6 init = false ∧
    explore ⟨.rdb, true, false⟩ [.cmd, .bg] 7 init = false := by
  decide +kernel

/-! ## Counterexample obligations 7(a)–(d) -/

def es : Cfg := cfgOf (.aof .everysec)
def lostAll (st : St) : List Nat := (fates st).headD []

/-- 7(a) `everysec`: record 2, acknowledged at 600, is lost by a power crash at 600 with no
pending write landing; allowed, since 600 > 600 − 1000. -/
theorem cex_everysec :
    let st := run es init [.cmd, .write, .fsync, .tick, .cmd]
    restart es.mode (crashPower st (lostAll st)) = some [1] ∧ (2, 600) ∈ st.acks ∧
      okAfter es st (some [1]) = true := by
  decide +kernel

/-- 7(b) `RDB`: record 2 is acknowledged after the fork and lost by either crash kind; the
snapshot holds the fork-point image. -/
theorem cex_rdb :
    let st := run (cfgOf .rdb) init [.cmd, .bg, .cmd, .bg, .bg, .bg]
    restart .rdb (crashApp st) = some [1] ∧ restart .rdb (crashPower st (lostAll st)) = some [1] ∧
      (2, 0) ∈ st.acks := by
  decide +kernel

/-- 7(c) `NONE`: everything is lost. -/
theorem cex_none :
    let st := run (cfgOf .none) init [.cmd, .cmd]
    restart .none (crashApp st) = some [] ∧ st.acks.length = 2 := by
  decide +kernel

def cfgNo : Cfg := cfgOf (.aof .no)

def tickN (cfg : Cfg) : Nat → St → St
  | 0, s => s
  | k + 1, s => tickN cfg k (step cfg s .tick)

theorem pol_ne : (some Pol.no == some Pol.everysec) = false := by decide

theorem tickN_no (s : St) (B : Nat) : tickN cfgNo B s = { s with now := s.now + 600 * B } := by
  induction B generalizing s with
  | zero => cases s; simp [tickN]
  | succ k ih =>
    simp only [tickN]
    rw [ih]
    have h : step cfgNo s .tick = { s with now := s.now + 600 } := by
      simp [step, cfgNo, cfgOf, pol]
    rw [h]
    cases s <;> simp <;> omega

def noBase : St := run cfgNo init [.cmd, .write]

/-- 7(d) `no` [MC, general in `B`]: record 1, acknowledged at time 0 and handed to the OS, is
lost by a power crash after `B` ticks, for **every** `B`: no time bound. -/
theorem cex_no (B : Nat) :
    restart cfgNo.mode (crashPower (tickN cfgNo B noBase) [0, 0, 0]) = some [] ∧
      (tickN cfgNo B noBase).now = 600 * B ∧ (1, 0) ∈ (tickN cfgNo B noBase).acks := by
  rw [tickN_no]
  refine ⟨rfl, ?_, ?_⟩
  · show (0 : Int) + 600 * (B : Int) = 600 * (B : Int)
    omega
  · show (1, (0 : Int)) ∈ noBase.acks
    decide

/-! ## Necessity counterexamples 9(a), 9(b) -/

/-- 9(a) Without A-RDB (rename before the temporary file is durable): a power crash after the
second rename leaves no valid `rdb` (lost: empty; torn: garbage, restart fails), although the
first snapshot `[1]` was durable. With A-RDB the same schedule is safe (`rdb_all`). -/
theorem cex_no_ardb :
    let c : Cfg := ⟨.rdb, true, false⟩
    let st0 := run (cfgOf .rdb) init [.cmd, .bg, .bg, .bg, .bg]
    let st := run c st0 [.cmd, .bg, .bg, .bg]
    restart .rdb st0 = some [1] ∧
    restart .rdb (crashPower st [0, 0, 0]) = some [] ∧ okAfter c st (some []) = false ∧
    restart .rdb (crashPower st [0, 2, 0]) = none := by
  decide +kernel

/-- 9(b) Without A-MAN (the old incremental file not synced when the rewrite opens a new one):
the old file's pending record 1 is lost while record 2 in the new file is durable, so restart
yields `[2]`, which is no `M_j`. -/
theorem cex_no_aman :
    let c : Cfg := ⟨.aof .everysec, false, true⟩
    let st := run c init [.cmd, .write, .rw, .cmd, .write, .fsync]
    restart c.mode (crashPower st [0, 0, 0, 0]) = some [2] ∧ okAfter c st (some [2]) = false := by
  decide +kernel

/-! ## Obligation 10: the torn tail, and SPEC §11 parts B (rewrite) and C -/

/-- [MC] Records 1 durable, 2 and 3 pending: the fate "prefix 1, then torn" gives
`[r1, r2, torn]`, and restart discards exactly the torn record. -/
theorem torn_tail :
    let st := run es init [.cmd, .write, .fsync, .cmd, .cmd, .write]
    (crashPower st [4, 0, 0]).files = [⟨[.r 1, .r 2, .torn], []⟩] ∧
    restart es.mode (crashPower st [4, 0, 0]) = some [1, 2] := by
  decide +kernel

/-- SPEC §11 part B step 5: a power crash after the new base is durable but before the
temporary manifest: the old manifest replays `[1, 2]`; had the rewrite completed, the new
manifest replays the same. -/
theorem partB_rewrite :
    let st := run es init [.cmd, .write, .fsync, .rw, .cmd, .write, .fsync, .rw, .rw]
    restart es.mode (crashPower st (lostAll st)) = some [1, 2] ∧
    restart es.mode (run es st [.rw, .rw]) = some [1, 2] ∧ (run es st [.rw, .rw]).man = (some 0, [1]) := by
  decide +kernel

/-- SPEC §11 part C step 2: a torn temporary RDB leaves the old `rdb`. -/
theorem partC_torn_tmp :
    let st0 := run (cfgOf .rdb) init [.cmd, .bg, .bg, .bg, .bg]
    let st := run (cfgOf .rdb) st0 [.cmd, .bg, .bg]
    restart .rdb (crashPower st [0, 0, 2]) = some [1] := by
  decide +kernel

/-! ## Obligation 11: persistence counts -/

/-- [MC, general] Under `always`, the `flush` that ends a command does exactly one `write(2)`
and one `fsync`, and a command cannot start before the previous one is flushed. -/
theorem always_counts (st : St) (h : st.unacked = true) :
    (step (cfgOf (.aof .always)) st .flush).nW = st.nW + 1 ∧
    (step (cfgOf (.aof .always)) st .flush).nF = st.nF + 1 ∧
    step (cfgOf (.aof .always)) st .cmd = st ∧
    (step (cfgOf (.aof .always)) st .flush).unacked = false := by
  simp [step, cfgOf, pol, h, writeCur, fsyncCur]

#print axioms rdb_all
#print axioms everysec_all
#print axioms cex_no
#print axioms always_counts

end Quintessence.Validation.Real.Redis.Persist
