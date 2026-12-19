/-!
# V4-C8: two-phase commit coordinator over two PostgreSQL participants (S level)

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

One global transaction `g` (one gid incarnation). Participant `i` (`true` = P1, `false` = P2)
has the state of its local transaction for `g`. The coordinator `Co` has a durable log bit
(`COMMIT g` logged) and volatile protocol state (phase and the PREPARE acknowledgements it has
received). Every party may crash at any step; any message may be lost (a lost message is an
event that does not happen, or a `prepAckLost`).

Machine-checked:
* `inv_step_all`: an inductive invariant, checked over **every** state of the finite model and
  **every** event (exhaustive `decide`). `g1_safe` reads off G1's safety half: no reachable
  state has one participant committed and the other aborted, and a commit implies the log
  record (I2). `g1_quiescent`: once nothing is prepared or active, both committed or neither.
* `cex_early_commit` (obligation 3), `cex_foreign_rollback` (obligation 4), `cex_gid_reuse`
  (a finding: reusing a gid whose `COMMIT` record is still in Co's log breaks G1 under the
  challenge's literal recovery rule).
* `example_g1`, `example_g2`: the example run.
-/

namespace Quintessence.Validation.V4.C8

inductive PS where
  | none | active | prep | comm | abrt
  deriving DecidableEq, Repr

inductive Ph where
  | idle | working | preparing | committing | aborting | recovering
  deriving DecidableEq, Repr

structure St where
  p1 : PS
  p2 : PS
  ph : Ph
  lg : Bool     -- `COMMIT g` in Co's durable log
  a1 : Bool     -- Co has received P1's PREPARE ok
  a2 : Bool
  deriving DecidableEq, Repr

inductive Ev where
  | begin | work (i : Bool) | startPrep
  | prepOK (i : Bool) | prepAckLost (i : Bool) | prepFail (i : Bool)
  | log | abort
  | commitP (i : Bool) | rollbackP (i : Bool) | rollbackLocal (i : Bool)
  | crashP (i : Bool) | crashCo | recover (i : Bool)
  -- broken variants (not in the protocol):
  | early (i : Bool)       -- COMMIT PREPARED sent before `COMMIT g` is logged
  | foreign (i : Bool)     -- a third party issues ROLLBACK PREPARED 'g'
  | reuse                  -- Co starts a new run with the same gid, its COMMIT record still logged
  deriving DecidableEq, Repr

def pget (s : St) (i : Bool) : PS := if i then s.p1 else s.p2
def pset (s : St) (i : Bool) (p : PS) : St := if i then { s with p1 := p } else { s with p2 := p }
def ack (s : St) (i : Bool) : St := if i then { s with a1 := true } else { s with a2 := true }

def step (s : St) : Ev → St
  | .begin => if s.ph = .idle then { s with ph := .working } else s
  | .work i => if s.ph = .working ∧ pget s i = .none then pset s i .active else s
  | .startPrep => if s.ph = .working then { s with ph := .preparing } else s
  | .prepOK i => if s.ph = .preparing ∧ pget s i = .active then ack (pset s i .prep) i else s
  | .prepAckLost i => if s.ph = .preparing ∧ pget s i = .active then pset s i .prep else s
  | .prepFail i => if s.ph = .preparing ∧ pget s i = .active then pset s i .abrt else s
  | .log => if s.ph = .preparing ∧ s.a1 ∧ s.a2 then { s with lg := true, ph := .committing } else s
  | .abort => if (s.ph = .working ∨ s.ph = .preparing) then { s with ph := .aborting } else s
  | .commitP i =>
      if (s.ph = .committing ∨ (s.ph = .recovering ∧ s.lg)) ∧ pget s i = .prep then pset s i .comm else s
  | .rollbackP i =>
      if (s.ph = .aborting ∨ (s.ph = .recovering ∧ s.lg = false)) ∧ pget s i = .prep then pset s i .abrt else s
  | .rollbackLocal i =>
      if (s.ph = .aborting ∨ s.ph = .recovering) ∧ pget s i = .active then pset s i .abrt else s
  | .crashP i => if pget s i = .active then pset s i .abrt else s
  | .crashCo => { s with ph := .recovering, a1 := false, a2 := false }
  | .recover i =>
      if s.ph = .recovering ∧ pget s i = .prep then pset s i (if s.lg then .comm else .abrt) else s
  | .early i => if s.ph = .preparing ∧ s.a1 ∧ s.a2 ∧ pget s i = .prep then pset s i .comm else s
  | .foreign i => if pget s i = .prep then pset s i .abrt else s
  | .reuse =>
      if s.p1 = .comm ∧ s.p2 = .comm then
        { s with p1 := .none, p2 := .none, ph := .working, a1 := false, a2 := false } else s

def run (s : St) : List Ev → St
  | [] => s
  | e :: es => run (step s e) es

def init : St := ⟨.none, .none, .idle, false, false, false⟩

def isPC (p : PS) : Bool := p = .prep || p = .comm

/-- The invariant (Bool form). -/
def inv (s : St) : Bool :=
  ((s.p1 = .comm || s.p2 = .comm) → s.lg) &&
  (s.lg → (isPC s.p1 && isPC s.p2)) &&
  ((s.ph = .preparing && s.a1) → s.p1 = .prep) &&
  ((s.ph = .preparing && s.a2) → s.p2 = .prep) &&
  (s.ph = .committing → s.lg) &&
  ((s.ph = .idle || s.ph = .working || s.ph = .preparing || s.ph = .aborting) → !s.lg) &&
  ((s.ph = .idle || s.ph = .working) → (!s.a1 && !s.a2)) &&
  (s.ph = .idle → (s.p1 = .none && s.p2 = .none))

def allPS : List PS := [.none, .active, .prep, .comm, .abrt]
def allPh : List Ph := [.idle, .working, .preparing, .committing, .aborting, .recovering]
def allB : List Bool := [false, true]

/-- The protocol's events (the broken variants excluded). -/
def protoEv : List Ev :=
  [.begin, .startPrep, .log, .abort, .crashCo] ++
  ([true, false].flatMap fun i =>
    [.work i, .prepOK i, .prepAckLost i, .prepFail i, .commitP i, .rollbackP i,
     .rollbackLocal i, .crashP i, .recover i])

def chk : Bool :=
  allPS.all fun p1 => allPS.all fun p2 => allPh.all fun ph => allB.all fun lg =>
  allB.all fun a1 => allB.all fun a2 =>
    let s : St := ⟨p1, p2, ph, lg, a1, a2⟩
    !inv s || protoEv.all fun e => inv (step s e)

theorem chk_ok : chk = true := by decide

theorem memPS (p : PS) : p ∈ allPS := by cases p <;> decide
theorem memPh (p : Ph) : p ∈ allPh := by cases p <;> decide
theorem memB (b : Bool) : b ∈ allB := by cases b <;> decide

/-- **Inductive invariant, every state, every protocol event.** -/
theorem inv_step_all (s : St) (e : Ev) (he : e ∈ protoEv) (h : inv s = true) :
    inv (step s e) = true := by
  have H := chk_ok
  unfold chk at H
  obtain ⟨p1, p2, ph, lg, a1, a2⟩ := s
  have h1 := List.all_eq_true.mp H p1 (memPS p1)
  have h2 := List.all_eq_true.mp h1 p2 (memPS p2)
  have h3 := List.all_eq_true.mp h2 ph (memPh ph)
  have h4 := List.all_eq_true.mp h3 lg (memB lg)
  have h5 := List.all_eq_true.mp h4 a1 (memB a1)
  have h6 := List.all_eq_true.mp h5 a2 (memB a2)
  simp only [h, Bool.not_true, Bool.false_or] at h6
  exact List.all_eq_true.mp h6 e he

theorem inv_init : inv init = true := by decide

theorem inv_run (es : List Ev) (hes : ∀ e ∈ es, e ∈ protoEv) (s : St) (hs : inv s = true) :
    inv (run s es) = true := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih =>
    exact ih (fun e' h' => hes e' (by simp [h'])) _ (inv_step_all s e (hes e (by simp)) hs)

/-- Safety half of G1, with I2: in every run of the protocol (any crashes, any lost
messages), no participant is committed while the other is aborted, and a commit implies the
logged decision. -/
theorem g1_safe (es : List Ev) (hes : ∀ e ∈ es, e ∈ protoEv) :
    let s := run init es
    ¬ (s.p1 = .comm ∧ s.p2 = .abrt) ∧ ¬ (s.p2 = .comm ∧ s.p1 = .abrt) ∧
    ((s.p1 = .comm ∨ s.p2 = .comm) → s.lg = true) := by
  have h := inv_run es hes init inv_init
  generalize run init es = s at h ⊢
  obtain ⟨p1, p2, ph, lg, a1, a2⟩ := s
  revert h
  cases p1 <;> cases p2 <;> cases lg <;> simp [inv, isPC]

/-- G1 at quiescence: nothing prepared or active ⇒ both committed or neither. -/
theorem g1_quiescent (es : List Ev) (hes : ∀ e ∈ es, e ∈ protoEv)
    (hq : (run init es).p1 ≠ .prep ∧ (run init es).p2 ≠ .prep) :
    ((run init es).p1 = .comm ↔ (run init es).p2 = .comm) := by
  have h := inv_run es hes init inv_init
  generalize run init es = s at h hq ⊢
  obtain ⟨p1, p2, ph, lg, a1, a2⟩ := s
  revert h hq
  cases p1 <;> cases p2 <;> cases lg <;> simp [inv, isPC]


/-- Enumeration principle: a Bool property checked on every state of the finite model holds
for every state. -/
theorem forall_st (f : St → Bool)
    (H : (allPS.all fun p1 => allPS.all fun p2 => allPh.all fun ph => allB.all fun lg =>
      allB.all fun a1 => allB.all fun a2 => f ⟨p1, p2, ph, lg, a1, a2⟩) = true) (s : St) :
    f s = true := by
  obtain ⟨p1, p2, ph, lg, a1, a2⟩ := s
  have h1 := List.all_eq_true.mp H p1 (memPS p1)
  have h2 := List.all_eq_true.mp h1 p2 (memPS p2)
  have h3 := List.all_eq_true.mp h2 ph (memPh ph)
  have h4 := List.all_eq_true.mp h3 lg (memB lg)
  have h5 := List.all_eq_true.mp h4 a1 (memB a1)
  exact List.all_eq_true.mp h5 a2 (memB a2)

/-- G2 in finite form: once `COMMIT g` is logged, a recovery pass that reaches both
participants leaves `g` committed at both (whatever crashed before). -/
theorem g2_recovery (s : St) (h : inv s = true) (hl : s.lg = true) (hp : s.ph = .recovering) :
    (run s [.recover true, .recover false]).p1 = .comm ∧
    (run s [.recover true, .recover false]).p2 = .comm := by
  have H := forall_st (fun s => !(inv s && s.lg && s.ph = .recovering) ||
    ((run s [.recover true, .recover false]).p1 = .comm &&
     (run s [.recover true, .recover false]).p2 = .comm)) (by decide) s
  simp [h, hl, hp] at H
  exact H

/-- The same for a coordinator that did not crash: in phase `committing`, sending COMMIT
PREPARED to both commits both. -/
theorem g2_direct (s : St) (h : inv s = true) (hp : s.ph = .committing) :
    (run s [.commitP true, .commitP false]).p1 = .comm ∧
    (run s [.commitP true, .commitP false]).p2 = .comm := by
  have H := forall_st (fun s => !(inv s && s.ph = .committing) ||
    ((run s [.commitP true, .commitP false]).p1 = .comm &&
     (run s [.commitP true, .commitP false]).p2 = .comm)) (by decide) s
  simp [h, hp] at H
  exact H

/-! ## Counterexamples -/

/-- Obligation 3: COMMIT PREPARED before the log record; Co crashes; recovery finds no record
and rolls P2 back. -/
theorem cex_early_commit :
    run init [.begin, .work true, .work false, .startPrep, .prepOK true, .prepOK false,
      .early true, .crashCo, .recover false] =
    ⟨.comm, .abrt, .recovering, false, false, false⟩ := by decide

/-- Obligation 4: a third party rolls back `g` at P2 after the decision; Co's COMMIT PREPARED
then meets "no such prepared transaction", which Co reads as "already resolved". -/
theorem cex_foreign_rollback :
    let s := run init [.begin, .work true, .work false, .startPrep, .prepOK true, .prepOK false,
      .log, .commitP true, .foreign false]
    s.p1 = .comm ∧ s.p2 = .abrt ∧ step s (.commitP false) = s := by decide

/-- Finding: gid reuse while `COMMIT g` is still logged. The second incarnation's PREPARE
fails at P2 (temporary table), Co crashes before rolling P1 back, and recovery's literal rule
("log holds COMMIT g ⇒ COMMIT PREPARED") commits P1. -/
theorem cex_gid_reuse :
    run init [.begin, .work true, .work false, .startPrep, .prepOK true, .prepOK false, .log,
      .commitP true, .commitP false,
      .reuse, .work true, .work false, .startPrep, .prepOK true, .prepFail false,
      .crashCo, .recover true] =
    ⟨.comm, .abrt, .recovering, true, false, false⟩ := by decide

/-! ## Example run (P1: a = 500; P2: b = 0; transfer 100 twice) -/

/-- Balances seen by other sessions: committed effects only (I3). -/
def balA (g1 g2 : St) : Int := 500 - (if g1.p1 = .comm then 100 else 0) - (if g2.p1 = .comm then 100 else 0)
def balB (g1 : St) : Int := 0 + (if g1.p2 = .comm then 100 else 0)
/-- `pg_prepared_xacts` lists `g` at participant `i` iff its local transaction is prepared. -/
def listed (s : St) (i : Bool) : Bool := pget s i = .prep
/-- A conflicting writer at P1 is `Blocked` while `g` holds the row lock (active or prepared). -/
def blockedAt (s : St) (i : Bool) : Bool := pget s i = .prep || pget s i = .active


/-- Step 1: both prepare, Co logs, Co crashes. -/
def g1Crash : St := run init [.begin, .work true, .work false, .startPrep, .prepOK true,
  .prepOK false, .log, .crashCo]
/-- Step 3: recovery commits both. -/
def g1Done : St := run g1Crash [.recover true, .recover false]
/-- Step 5: g2; P2's PREPARE fails (temporary table), Co logs nothing and rolls P1 back. -/
def g2Done : St := run init [.begin, .work true, .work false, .startPrep, .prepOK true,
  .prepFail false, .abort, .rollbackP true]

theorem example_g1 :
    -- step 2: a = 500 to other sessions; g1 listed at P1 and P2; a conflicting UPDATE blocks
    balA g1Crash init = 500 ∧ listed g1Crash true ∧ listed g1Crash false ∧ blockedAt g1Crash true ∧
    g1Crash.lg = true ∧
    -- step 3: a = 400, b = 100, the blocked update can proceed
    balA g1Done init = 400 ∧ balB g1Done = 100 ∧ blockedAt g1Done true = false ∧
    -- step 4: recovery again: nothing listed, so nothing is sent; COMMIT PREPARED is a no-op
    -- (NoSuchPrepared, read as already resolved)
    listed g1Done true = false ∧ listed g1Done false = false ∧
    step g1Done (.recover true) = g1Done ∧ step g1Done (.commitP true) = g1Done := by decide

theorem example_g2 :
    g2Done.p2 = .abrt ∧ g2Done.p1 = .abrt ∧ g2Done.lg = false ∧
    -- step 6: a = 400, b = 100, no prepared transactions remain
    balA g1Done g2Done = 400 ∧ balB g1Done = 100 ∧
    listed g2Done true = false ∧ listed g2Done false = false := by decide

#print axioms inv_step_all
#print axioms g1_safe
#print axioms g1_quiescent
#print axioms g2_recovery
#print axioms g2_direct
#print axioms cex_early_commit
#print axioms cex_foreign_rollback
#print axioms cex_gid_reuse
#print axioms example_g1
#print axioms example_g2

end Quintessence.Validation.V4.C8
