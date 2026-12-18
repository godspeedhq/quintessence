/-!
# V3-C10: Michael–Scott queue with hazard pointers — S-level step machine

Status: **Machine-checked** (no `sorry`, no `native_decide`). Challenge-specific; does **not**
import the C-5 machine. It is the step-level simulation discussed in
`validation/results/round3/V3-C10.md`: every shared-memory access of the algorithm is one step of
a thread, and a scheduler (the client, or `explore`) chooses which thread steps. This is the only
way the concurrent algorithm can be represented on C-5.6, whose commit stream is serial (L-1).

Contents:
* the machine: nodes `(value, next)` with a ghost enqueue-event id, `Head`, `Tail`, per-thread
  hazard slots (K = 2) and retire lists, a FIFO free pool with **address reuse**, a ghost abstract
  queue updated at the stated linearization points, and a `bad` flag raised on any use-after-free
  or any response that disagrees with the ghost queue at its linearization point;
* `scan_frees_unprotected`, `scan_keeps_protected` (inv. 3, generic);
* `aba_without_hp`: the concrete ABA trace without hazard pointers — T6's `CAS(Head, n1, n2)`
  succeeds after n1 is reused, `Head` becomes the freed n2, and element x is returned twice;
  `aba_with_hp`: the same schedule with hazard pointers — n1 and n2 are not freed, the CAS fails,
  and T6 retries and returns `Empty`;
* `ex_step1`, `ex_step2_all`, `ex_step3_all`, `ex_step5`: the example run. Steps 2 and 3 are
  checked over **every interleaving** of the two threads (bounded only by the threads' own step
  counts), with every reachable state checked for invariants 1–2, the garbage bound and the
  linearization-point checks.
-/

namespace Quintessence.Validation.V3.C10

structure Node where
  val : Nat
  next : Nat     -- 0 = null; addresses start at 1
  eid : Nat      -- ghost: the enqueue event that created this element (0 for a dummy)
  deriving DecidableEq, Repr

inductive Res where
  | ok
  | deq (v eid : Nat)
  | empty
  | oom
  deriving DecidableEq, Repr

inductive Kind where
  | idle
  | enq (v : Nat)
  | deq
  deriving DecidableEq, Repr

structure Th where
  kind : Kind
  pc : Nat
  h : Nat
  t : Nat
  n : Nat
  node : Nat
  eid : Nat
  v : Nat
  flag : Bool           -- ghost: at the read of `h.next = null`, `Head = h` and the ghost queue was empty
  res : Option Res
  deriving DecidableEq, Repr

def Th.mk0 (k : Kind) (eid : Nat) : Th := ⟨k, 0, 0, 0, 0, 0, eid, 0, false, none⟩

structure Sys where
  mem : List (Nat × Node)
  head : Nat
  tail : Nat
  hp : List (List Nat)          -- per thread, K = 2 hazard slots (0 = empty)
  rl : List (List Nat)          -- per thread retire list
  pool : List Nat               -- free pool, FIFO: freed addresses are reused oldest first
  fresh : Nat                   -- next never-used address
  ths : List Th
  ghost : List Nat              -- the abstract queue, as enqueue-event ids
  bad : Bool
  useHP : Bool
  R : Nat                       -- retire-scan threshold
  oomNext : Bool                -- environment: the next allocation fails
  deriving DecidableEq, Repr

def getN (m : List (Nat × Node)) (a : Nat) : Node :=
  match m.find? (fun x => x.1 == a) with
  | some x => x.2
  | none => ⟨0, 0, 0⟩

def setN (m : List (Nat × Node)) (a : Nat) (nd : Node) : List (Nat × Node) :=
  (a, nd) :: m.filter (fun x => x.1 != a)

def isFree (s : Sys) (a : Nat) : Bool := s.pool.contains a

def thAt (s : Sys) (i : Nat) : Th := s.ths.getD i (Th.mk0 .idle 0)
def setTh (s : Sys) (i : Nat) (th : Th) : Sys := { s with ths := s.ths.set i th }
def setHP (s : Sys) (i k a : Nat) : Sys :=
  if s.useHP then { s with hp := s.hp.set i ((s.hp.getD i [0, 0]).set k a) } else s
def clearHP (s : Sys) (i : Nat) : Sys := { s with hp := s.hp.set i [0, 0] }

/-- Dereference: a read of a freed node is a use-after-free (`bad`). -/
def deref (s : Sys) (a : Nat) : Sys := if isFree s a then { s with bad := true } else s

def hazards (s : Sys) : List Nat := s.hp.flatten.filter (· != 0)

/-- `scan` (thread i): free every retired node that no hazard pointer protects. Without hazard
pointers every retired node is freed. -/
def scan (s : Sys) (i : Nat) : Sys :=
  let r := s.rl.getD i []
  let hz := if s.useHP then hazards s else []
  let keep := r.filter (fun a => hz.contains a)
  let fr := r.filter (fun a => !hz.contains a)
  { s with rl := s.rl.set i keep, pool := s.pool ++ fr }

def retire (s : Sys) (i a : Nat) : Sys :=
  let s1 := { s with rl := s.rl.set i (s.rl.getD i [] ++ [a]) }
  if (s1.rl.getD i []).length ≥ s.R then scan s1 i else s1

/-- One atomic step of thread `i`. -/
def step (s : Sys) (i : Nat) : Sys :=
  let th := thAt s i
  if th.res.isSome then s else
  match th.kind, th.pc with
  -- enqueue
  | .enq v, 0 =>
    if s.oomNext then setTh { s with oomNext := false } i { th with res := some .oom } else
    match s.pool with
    | a :: rest =>
      setTh { s with pool := rest, mem := setN s.mem a ⟨v, 0, th.eid⟩ } i { th with node := a, pc := 1 }
    | [] =>
      setTh { s with fresh := s.fresh + 1, mem := setN s.mem s.fresh ⟨v, 0, th.eid⟩ } i
        { th with node := s.fresh, pc := 1 }
  | .enq _, 1 => setTh (setHP s i 0 s.tail) i { th with t := s.tail, pc := 2 }
  | .enq _, 2 =>
    if s.tail != th.t then setTh s i { th with pc := 1 } else
    let s1 := deref s th.t
    setTh s1 i { th with n := (getN s.mem th.t).next, pc := 3 }
  | .enq _, 3 =>
    if s.tail != th.t then setTh s i { th with pc := 1 }
    else if th.n != 0 then
      setTh { s with tail := th.n } i { th with pc := 1 }               -- help: CAS(Tail, t, n)
    else
      let nt := getN s.mem th.t
      if nt.next == 0 then                                              -- CAS(t.next, null, node): LP
        setTh { s with mem := setN s.mem th.t { nt with next := th.node },
                       ghost := s.ghost ++ [th.eid] } i { th with pc := 4 }
      else setTh s i { th with pc := 1 }
  | .enq _, 4 =>
    let s1 := if s.tail == th.t then { s with tail := th.node } else s  -- CAS(Tail, t, node)
    setTh (clearHP s1 i) i { th with res := some .ok }
  -- dequeue
  | .deq, 0 => setTh (setHP s i 0 s.head) i { th with h := s.head, pc := 1 }
  | .deq, 1 => if s.head != th.h then setTh s i { th with pc := 0 } else setTh s i { th with pc := 2 }
  | .deq, 2 =>
    let s1 := deref s th.h
    let n := (getN s.mem th.h).next
    setTh (setHP s1 i 1 n) i
      { th with n := n, t := s.tail, pc := 3, flag := n == 0 && s.head == th.h && s.ghost.isEmpty }
  | .deq, 3 =>
    if s.head != th.h then setTh s i { th with pc := 0 }
    else if th.n == 0 then
      -- `Empty`: the LP is the read of `h.next = null` at pc 2, validated now
      let s1 := if th.flag then s else { s with bad := true }
      setTh (clearHP s1 i) i { th with res := some .empty }
    else if th.h == th.t then
      setTh (if s.tail == th.t then { s with tail := th.n } else s) i { th with pc := 0 }
    else
      let s1 := deref s th.n
      let nd := getN s.mem th.n
      setTh s1 i { th with v := nd.val, eid := nd.eid, pc := 4 }
  | .deq, 4 =>
    if s.head == th.h then                                              -- CAS(Head, h, n): LP
      let okLP := s.ghost.head? == some th.eid
      let s1 := { s with head := th.n, ghost := s.ghost.drop 1, bad := s.bad || !okLP }
      let s2 := retire (clearHP s1 i) i th.h
      setTh s2 i { th with res := some (.deq th.v th.eid) }
    else setTh s i { th with pc := 0 }
  | _, _ => s

def run (s : Sys) : List Nat → Sys
  | [] => s
  | i :: is => run (step s i) is

def done (s : Sys) (i : Nat) : Bool := (thAt s i).res.isSome

/-- Start operation `k` on thread `i` (event id `e`). -/
def invoke (s : Sys) (i : Nat) (k : Kind) (e : Nat) : Sys := setTh s i (Th.mk0 k e)

/-! ### Invariants checked on every reachable state -/

/-- The list from `Head`, following `next` at most `f` times. -/
def chain (m : List (Nat × Node)) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, a => if a == 0 then [] else a :: chain m f (getN m a).next

def P : Nat := 4
def H : Nat := 2 * P

/-- Inv. 1: the list from Head is acyclic (within the bound) and reaches Tail, and Tail is its
last or second-to-last node. Inv. 2: no node reachable from Head is free. Garbage bound:
retired-but-unfreed nodes ≤ P·(R + H). -/
def invOK (s : Sys) : Bool :=
  let c := chain s.mem 12 s.head
  let n := c.length
  decide (n < 12) && c.contains s.tail &&
    (c.getLast? == some s.tail || c[n - 2]? == some s.tail) &&
    c.all (fun a => !isFree s a) &&
    decide ((s.rl.map List.length).sum ≤ P * (s.R + H)) &&
    -- the ghost queue is the list of elements after the dummy
    (c.drop 1).map (fun a => (getN s.mem a).eid) == s.ghost

/-- Explore **every** interleaving of the threads in `ts` until all are done; every reachable
state must satisfy `invOK` and not be `bad`; terminal states must satisfy `fin`. Fuel exhaustion
counts as failure, so a `true` answer also says every schedule terminates within the bound. -/
def explore (fin : Sys → Bool) (ts : List Nat) : Nat → Sys → Bool
  | 0, _ => false
  | f + 1, s =>
    !s.bad && invOK s &&
      (if ts.all (done s) then fin s
       else ts.all (fun i => done s i || explore fin ts f (step s i)))

/-! ### Generic facts about `scan` (inv. 3) -/

theorem scan_keeps_protected (s : Sys) (i a : Nat) (hu : s.useHP = true)
    (hz : (hazards s).contains a = true) :
    ((scan s i).pool.contains a = s.pool.contains a) := by
  have hz' : a ∈ hazards s := by simpa using hz
  simp [scan, hu, hz', List.contains_append]

theorem scan_frees_unprotected (s : Sys) (i a : Nat)
    (hz : (if s.useHP then hazards s else []).contains a = false)
    (hr : (s.rl.getD i []).contains a = true) : (scan s i).pool.contains a = true := by
  have hr' : a ∈ s.rl.getD i [] := by simpa using hr
  cases hU : s.useHP <;> simp_all [scan, List.contains_append]

/-! ### Initial states -/

/-- Queue `[]`: the dummy at address 1. Four threads (indices 0–3). -/
def empty0 (hp : Bool) (R : Nat) : Sys :=
  { mem := [(1, ⟨0, 0, 0⟩)], head := 1, tail := 1, hp := List.replicate 4 [0, 0],
    rl := List.replicate 4 [], pool := [], fresh := 2,
    ths := List.replicate 4 (Th.mk0 .idle 0), ghost := [], bad := false, useHP := hp, R := R,
    oomNext := false }

/-- Run thread `i` alone until its operation completes (≤ f steps). -/
def solo (i : Nat) : Nat → Sys → Sys
  | 0, s => s
  | f + 1, s => if done s i then s else solo i f (step s i)

def enqSolo (s : Sys) (i v e : Nat) : Sys := solo i 12 (invoke s i (.enq v) e)
def deqSolo (s : Sys) (i : Nat) : Sys := solo i 12 (invoke s i .deq 0)

def resOf (s : Sys) (i : Nat) : Option Res := (thAt s i).res

/-! ### Example step 1: T1 enqueues a twice (a = 7); two distinct elements -/

def qaa (hp : Bool) : Sys := enqSolo (enqSolo (empty0 hp 1) 0 7 1) 0 7 2

theorem ex_step1 : (qaa true).ghost = [1, 2] ∧
    ((chain (qaa true).mem 12 (qaa true).head).drop 1).map (fun a => (getN (qaa true).mem a).val) = [7, 7] ∧
    (qaa true).bad = false := by decide

/-! ### Example step 2: two concurrent dequeues on [a, a], every interleaving -/

def fin2 (s : Sys) : Bool :=
  match resOf s 1, resOf s 2 with
  | some (.deq 7 e1), some (.deq 7 e2) => e1 != e2 && ([e1, e2] == [1, 2] || [e1, e2] == [2, 1])
  | _, _ => false

def start2 : Sys := invoke (invoke (qaa true) 1 .deq 0) 2 .deq 0

/-- Every interleaving: both return a, with distinct enqueue events (each element once), neither
returns `Empty`; no use-after-free; every state satisfies the invariants; every response agrees
with the ghost queue at its linearization point. -/
theorem ex_step2_all : explore fin2 [1, 2] 24 start2 = true := by decide

/-! ### Example step 3: dequeue concurrent with enqueue(c) on an empty queue, every interleaving -/

def c : Nat := 9

/-- Terminal check: T4 (index 1) returns `Empty` or c; if `Empty`, a later dequeue returns c; if c,
a later dequeue returns `Empty`. -/
def fin3 (s : Sys) : Bool :=
  let later := deqSolo (invoke s 1 .idle 0) 3
  match resOf s 1 with
  | some .empty => resOf later 3 == some (.deq c 5) && !later.bad
  | some (.deq v e) => v == c && e == 5 && resOf later 3 == some .empty && !later.bad
  | _ => false

def start3 : Sys := invoke (invoke (empty0 true 1) 1 .deq 0) 2 (.enq c) 5

theorem ex_step3_all : explore fin3 [1, 2] 24 start3 = true := by decide

/-- Both outcomes occur: dequeue first gives `Empty`; enqueue first gives c. -/
theorem ex_step3_both :
    resOf (run start3 [1, 1, 1, 1, 2, 2, 2, 2, 2]) 1 = some .empty ∧
    resOf (run start3 [2, 2, 2, 2, 2, 1, 1, 1, 1, 1]) 1 = some (.deq c 5) := by decide

/-! ### Example step 4: the ABA scenario -/

/-- Queue [x, y] (x = 3, y = 4): dummy n1 = 1, n2 = 2 (x), n3 = 3 (y). -/
def qxy (hp : Bool) : Sys := enqSolo (enqSolo (empty0 hp 1) 0 3 1) 0 4 2

/-- T6 (index 1) reads Head = n1, n1.next = n2 and x, and is preempted before its CAS. T7 (index 2)
dequeues x and y, enqueues z = 5 (event 3), and dequeues z. -/
def abaRun (hp : Bool) : Sys :=
  let s1 := run (invoke (qxy hp) 1 .deq 0) [1, 1, 1, 1]       -- T6 at pc 4: about to CAS(Head, n1, n2)
  let s2 := deqSolo (invoke s1 2 .deq 0) 2                    -- x
  let s3 := deqSolo (invoke s2 2 .deq 0) 2                    -- y
  let s4 := enqSolo (invoke s3 2 .idle 0) 2 5 3                -- z
  let s5 := deqSolo (invoke s4 2 .deq 0) 2                    -- z
  s5

/-- **Without hazard pointers**: n1 and n2 are freed, n1's address is reallocated for z, and after
z is dequeued `Head = n1` again. T6's `CAS(Head, n1, n2)` then succeeds: `Head` becomes the freed
n2, and x (event 1) is returned a second time. The `bad` flag records the violation. -/
theorem aba_without_hp :
    let s5 := abaRun false
    (thAt s5 1).pc = 4 ∧ (thAt s5 1).h = 1 ∧ (thAt s5 1).n = 2 ∧
    s5.head = 1 ∧ isFree s5 2 = true ∧
    resOf s5 2 = some (.deq 5 3) ∧
    let s6 := step s5 1
    s6.head = 2 ∧ isFree s6 2 = true ∧ resOf s6 1 = some (.deq 3 1) ∧ s6.bad = true := by decide

/-- **With hazard pointers** (same schedule): T6's hazards protect n1 and n2, so neither is freed
and z gets a fresh address; `Head` is not n1, T6's CAS fails, it retries and returns `Empty`
(the queue is empty), with no violation. -/
theorem aba_with_hp :
    let s5 := abaRun true
    isFree s5 1 = false ∧ isFree s5 2 = false ∧ s5.head ≠ 1 ∧
    let s6 := solo 1 12 s5
    resOf s6 1 = some .empty ∧ s6.bad = false ∧ invOK s6 = true := by decide

/-! ### Example step 5: allocation failure -/

theorem ex_step5 :
    let s := enqSolo { qaa true with oomNext := true } 3 11 9
    resOf s 3 = some .oom ∧ s.ghost = (qaa true).ghost ∧ s.head = (qaa true).head ∧
      s.mem = (qaa true).mem := by decide

#print axioms scan_keeps_protected
#print axioms scan_frees_unprotected
#print axioms ex_step2_all
#print axioms ex_step3_all
#print axioms aba_without_hp
#print axioms aba_with_hp

end Quintessence.Validation.V3.C10
