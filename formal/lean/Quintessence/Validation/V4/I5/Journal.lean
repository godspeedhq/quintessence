/-!
# V4-I5: Digest-Journaled Self-Auditing Map, S-level model of one key

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

Every operation, crash choice and recovery step of I5 acts on one key at a time (the adversary
chooses "independently per key"; `recover` classifies each key from its own journal entries), so
one key is modelled; the multi-key claim is [IA] by this independence.

Values are `Nat`; `0` is `⊥` (absent), `9` is the adversary's garbage. The digest `h` is the
identity, which is injective (the challenge's idealisation). State: `lg` (last acknowledged),
`dv`/`dd` (checkpoint value and digest), `j` (journal digests since the checkpoint, oldest
first), `hv` (volatile history), `cur` (the value `get` returns), `d` (doubt), `rcv` (a crash has
happened and `recover` has not yet run; reading: only `crash` and `recover` are allowed then).

**Crash reading (declared).** A crash clears the volatile `hv` and makes the chosen survivor the
key's durable value `cur`. A key with empty `hv` keeps its durable value. `crashLit` is the
literal alternative, where such a key reverts to the checkpoint `dv`.

Machine-checked (kernel `decide`), over every sequence of `≤ 5` operations from each of the
checkpoints `dv ∈ {0, 1}` (puts of `0, 1, 2`, checkpoint, acknowledge, every crash choice in
`{dv} ∪ hv ∪ {9}`, recover):
* A1 (Exact clause) and completeness: outside recovery, `d = none → cur = lg`;
* A1 (Stale clause, the challenge's positional statement): when `recover` sets `Stale(n)`, the
  survivor is the value at journal position `m − n` (checkpoint value at position 0), and `n` is
  the **least** such distance; `Lost` only when the survivor matches no position;
* doubt persistence: `recover` never removes a doubt (every key it classifies has `d = none`
  already, because a put cleared it), and `checkpoint`/`crash` never change `d`;
* idempotence (`recover` twice = once) and interruptibility (a second crash before `recover`
  changes nothing, so `crash; crash; recover` gives the same doubt as `crash; recover`).

Also: `example_rows` (rows 1–10, per key), `a1_first_phrasing_false` (A1's first sentence,
"the value acknowledged by the n-th-from-last put", fails: the survivor `"3"` is reported
`Stale(1)` although the put one before the last acknowledged `"4"`), `garbage_surfaces`
(a garbage value flushed by recovery's checkpoint is later reported `Stale(1)` as a value), and
`literal_crash_breaks_obl4` (under `crashLit`, a crash during recovery changes `Stale(1)` into
`Stale(2)`).
-/

namespace Quintessence.Validation.V4.I5

inductive Doubt where
  | none | stale (n : Nat) | lost
  deriving DecidableEq, Repr

structure St where
  lg : Nat
  dv : Nat
  dd : Nat
  j : List Nat
  hv : List Nat
  cur : Nat
  d : Doubt
  rcv : Bool
  deriving DecidableEq, Repr

def h (v : Nat) : Nat := v

def mk (dv : Nat) : St := ⟨dv, dv, h dv, [], [], dv, .none, false⟩

def put (s : St) (v : Nat) : St :=
  { s with j := s.j ++ [h v], hv := s.hv ++ [v], cur := v, lg := v, d := .none }

def checkpoint (s : St) : St := { s with dv := s.cur, dd := h s.cur, j := [], hv := [] }

inductive AckR where | ok | notInDoubt | nothingToAck
  deriving DecidableEq, Repr

def ack (s : St) : AckR × St :=
  match s.d with
  | .stale _ => (.ok, { s with lg := s.cur, d := .none })
  | .lost => (.nothingToAck, s)
  | .none => (.notInDoubt, s)

def choices (s : St) : List Nat := if s.hv = [] then [s.cur] else [s.dv] ++ s.hv ++ [9]

def crash (s : St) (c : Nat) : St :=
  if s.hv = [] then { s with rcv := true } else { s with cur := c, hv := [], rcv := true }

/-- The literal reading: a key with empty `hv` keeps the checkpoint value `dv`. -/
def crashLit (s : St) (c : Nat) : St :=
  if s.hv = [] then { s with cur := s.dv, rcv := true } else { s with cur := c, hv := [], rcv := true }

/-- Largest `i < m` with `ds[i] = x`, as the distance `m − i`. -/
def staleDist (ds : List Nat) (m x : Nat) : Option Nat :=
  ((List.range m).reverse.find? (fun i => ds.getD i 1000 == x)).map (fun i => m - i)

def classify (dd : Nat) (j : List Nat) (x : Nat) : Doubt :=
  let ds := dd :: j
  let m := j.length
  if ds.getD m 1000 = x then .none
  else match staleDist ds m x with
    | some n => .stale n
    | none => .lost

def recover (s : St) : St :=
  let s1 := if s.j = [] then s else { s with d := classify s.dd s.j (h s.cur) }
  { checkpoint s1 with rcv := false }

def get (s : St) : Option Nat × Doubt :=
  match s.d with
  | .lost => (none, .lost)
  | d => (some s.cur, d)

/-- A1 (Stale), positional: the survivor is the value at position `m − n`, `n` minimal; Lost
iff it matches no position; Exact iff it is the last. -/
def a1AtRecovery (s : St) : Bool :=
  s.j = [] ||
  (let ds := s.dd :: s.j
   let m := s.j.length
   match classify s.dd s.j (h s.cur) with
   | .none => ds.getD m 1000 == h s.cur
   | .stale n => decide (0 < n ∧ n ≤ m) && ds.getD (m - n) 1000 == h s.cur &&
       (List.range n).all (fun k => ds.getD (m - k) 1000 != h s.cur)
   | .lost => !ds.contains (h s.cur))

def stateOk (s : St) : Bool :=
  (s.rcv || s.d != .none || s.cur == s.lg) &&              -- A1 Exact + completeness
  (!s.rcv || a1AtRecovery s) &&
  (!s.rcv || s.j = [] || s.d == .none) &&                   -- recover never removes a doubt
  (!s.rcv || decide (recover (recover s) = recover s)) &&   -- idempotence
  (!s.rcv || (choices s).all (fun c => decide ((recover (crash s c)).d = (recover s).d)))  -- interruptible

inductive Op where
  | put (v : Nat) | ckpt | ack | crash (c : Nat) | recover
  deriving DecidableEq, Repr

def ops (s : St) : List Op :=
  if s.rcv then (choices s).map Op.crash ++ [.recover]
  else [Op.put 0, .put 1, .put 2, .ckpt, .ack] ++ (choices s).map Op.crash

def apply (s : St) : Op → St
  | .put v => put s v
  | .ckpt => checkpoint s
  | .ack => (ack s).2
  | .crash c => crash s c
  | .recover => recover s

/-- `checkpoint` and `crash` never change the doubt. -/
def stepOk (s : St) (o : Op) : Bool :=
  match o with
  | .ckpt | .crash _ => (apply s o).d == s.d
  | _ => true

def explore : Nat → St → Bool
  | 0, s => stateOk s
  | n + 1, s => stateOk s && (ops s).all fun o => stepOk s o && explore n (apply s o)

theorem exhaustive_dv0 : explore 5 (mk 0) = true := by decide +kernel
theorem exhaustive_dv1 : explore 5 (mk 1) = true := by decide +kernel

/-! ## Example run (per key; "1".."7" are 1..7, ⊥ = 0, garbage = 9) -/

def a1 := recover (crash (put (put (mk 1) 3) 4) 3)   -- a: puts 3, 4; survivor 3
def b1 := recover (crash (put (mk 2) 5) 5)            -- b: put 5; survivor 5
def c1 := recover (crash (put (mk 0) 6) 9)            -- c: put 6; garbage
def a2 := recover (crash (checkpoint a1) 0)           -- row 7 (no survivors to choose)
def c2 := recover (crash (checkpoint c1) 0)

theorem example_rows :
    get (put (put (mk 1) 3) 4) = (some 4, .none) ∧                      -- row 2
    a1.d = .stale 1 ∧ b1.d = .none ∧ c1.d = .lost ∧                      -- row 4
    get a1 = (some 3, .stale 1) ∧ get b1 = (some 5, .none) ∧ get c1 = (none, .lost) ∧  -- row 5
    a2.d = .stale 1 ∧ c2.d = .lost ∧                                     -- row 7
    (ack c2).1 = .nothingToAck ∧                                         -- row 8
    (ack a2).1 = .ok ∧ get (ack a2).2 = (some 3, .none) ∧                -- rows 9–10
    get (put c2 7) = (some 7, .none) := by
  decide +kernel

/-! ## Findings -/

/-- Puts 3, 4 (checkpoint 1); crash keeps 3; recovery: Stale(1), checkpoint flushes 3. Then
put 5; crash keeps the durable 3. Recovery reports Stale(1) with value 3, but the put one before
the last (n = 1) acknowledged 4: A1's first sentence fails, its positional sentence holds. -/
def w1 := recover (crash (put a1 5) 3)

theorem a1_first_phrasing_false :
    (crash (put a1 5) 3).cur = 3 ∧ 3 ∈ choices (put a1 5) ∧
    get w1 = (some 3, .stale 1) ∧
    [3, 4, 5].reverse.getD 1 0 = 4 ∧ (4 : Nat) ≠ 3 := by
  decide +kernel

/-- c: put 6 lost to garbage 9 (Lost); recovery's checkpoint flushes the current value 9; put 7;
a crash keeps the durable 9; recovery reports `(9, Stale(1))`: garbage surfaces as a value. -/
def w2 := recover (crash (put c1 7) 9)

theorem garbage_surfaces :
    c1.dv = 9 ∧ 9 ∈ choices (put c1 7) ∧ get w2 = (some 9, .stale 1) := by
  decide +kernel

/-- Under the literal crash reading, a crash during recovery (here: before `recover` runs, since
a commit is atomic) reverts `a` to the checkpoint value 1, and recovery gives Stale(2), not
Stale(1). -/
theorem literal_crash_breaks_obl4 :
    (recover (crash (put (put (mk 1) 3) 4) 3)).d = .stale 1 ∧
    (recover (crashLit (crashLit (put (put (mk 1) 3) 4) 3) 0)).d = .stale 2 := by
  decide +kernel

end Quintessence.Validation.V4.I5
