/-!
# V4-I7: Counter-Signed Twin Journals, S-level model

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

Two journals `ja`, `jb` (index 0 first) and the template's incrementally maintained balance
`bal` (A's settled balance). Appends follow the challenge's rules, in the priority
`StaleView > BadView > DuplicateNonce | NoSuchClaim > AlreadyVoid > SeenCounterpart`.
Observers are the challenge's functions of the pair of journals.

Machine-checked (kernel `decide`; `s0_ok`, `succs_s0` and `exhaustive_depth4_0` … `_7`, one per first append), over **every** sequence of valid appends of length `≤ 4` with
nonces `{0, 1}` and amounts `{+1, −1}` (every `seen` in range), at every reached state:
* W1 (`seen` non-decreasing and `≤` the other journal's length at append time), W2 (at most one
  Claim and one Void per nonce, each Void after its Claim);
* W3, one step: for every nonce with `final`, **every** valid append (of either party, any entry)
  leaves `status` and `final` unchanged (by induction this gives W3 for any later sequence);
* obligation 4 (`balA + balB = 0`) and obligation 6 (the incremental `bal` equals the
  definitional sum);
* obligation 5 at the moment of loss: for every tail loss `lose(X, j)` (`j < |J_X|`),
  `consistency()` reports `PeerRegressed(X)` **iff** `j < lastSeen_Y` (the peer had observed a lost
  entry); and after `restore(X)` from the peer's mirror, `consistency() = ok`.

Also: `example_rows` (rows 1–12), and `masking`: a loss that the peer observed becomes
undetectable after the regressed party appends again, and a `final` nonce loses its status
(Settled → PendingB). That is consistent with every sentence of the challenge (detection is
stated for the state after the loss), but `final` answers are then not stable across failures.
-/

namespace Quintessence.Validation.V4.I7

structure Entry where
  claim : Bool      -- true: Claim(n, q, seen); false: Void(n, seen)
  n : Nat
  q : Int
  seen : Nat
  deriving DecidableEq, Repr

def lastSeen (j : List Entry) : Nat := (j.getLast?.map Entry.seen).getD 0

def claimIdx (j : List Entry) (n : Nat) : Option Nat := j.findIdx? (fun e => e.claim && e.n == n)
def claimQ (j : List Entry) (n : Nat) : Option Int := (j.find? (fun e => e.claim && e.n == n)).map Entry.q
def voided (j : List Entry) (n : Nat) : Bool := j.any (fun e => !e.claim && e.n == n)

inductive Status where
  | unknown | voidedS | pendingA | pendingB | disputed (qa qb : Int) | settled (qa : Int)
  deriving DecidableEq, Repr

def status (ja jb : List Entry) (n : Nat) : Status :=
  match claimQ ja n, claimQ jb n with
  | none, none => .unknown
  | some qa, none => if voided ja n then .voidedS else .pendingA
  | none, some qb => if voided jb n then .voidedS else .pendingB
  | some qa, some qb =>
    if voided ja n || voided jb n then .voidedS
    else if qa + qb ≠ 0 then .disputed qa qb else .settled qa

def race (ja jb : List Entry) (n : Nat) : Bool :=
  status ja jb n == .voidedS && (claimQ ja n).isSome && (claimQ jb n).isSome

def final (ja jb : List Entry) (n : Nat) : Bool :=
  status ja jb n == .voidedS ||
  (match claimIdx ja n, claimIdx jb n with
   | some ia, some ib => !voided ja n && !voided jb n && decide (lastSeen ja > ib) && decide (lastSeen jb > ia)
   | _, _ => false)

def nonces : List Nat := [0, 1]

def balA (ja jb : List Entry) : Int :=
  (nonces.map fun n => match status ja jb n with | .settled qa => qa | _ => 0).sum

def balB (ja jb : List Entry) : Int :=
  (nonces.map fun n => match status ja jb n, claimQ jb n with | .settled _, some qb => qb | _, _ => 0).sum

def consistencyOk (ja jb : List Entry) : Bool :=
  ja.all (fun e => decide (e.seen ≤ jb.length)) && jb.all (fun e => decide (e.seen ≤ ja.length))

structure St where
  ja : List Entry
  jb : List Entry
  bal : Int        -- the template's incremental `settled_balance_A`
  deriving DecidableEq, Repr

inductive Err where
  | staleView | badView | duplicateNonce | noSuchClaim | alreadyVoid | seenCounterpart
  deriving DecidableEq, Repr

/-- `X` appends `e` to its own journal; `isA` says which party. Returns the new state or the error. -/
def append (s : St) (isA : Bool) (e : Entry) : Except Err St :=
  let jx := if isA then s.ja else s.jb
  let jy := if isA then s.jb else s.ja
  if e.seen < lastSeen jx then .error .staleView
  else if e.seen > jy.length then .error .badView
  else if e.claim then
    if (claimIdx jx e.n).isSome then .error .duplicateNonce
    else
      let jx' := jx ++ [e]
      let (ja', jb') := if isA then (jx', s.jb) else (s.ja, jx')
      -- incremental balance: the nonce becomes Settled only on its second claim
      let add := match status ja' jb' e.n with | .settled qa => qa | _ => 0
      .ok ⟨ja', jb', s.bal + add⟩
  else
    if (claimIdx jx e.n).isNone then .error .noSuchClaim
    else if voided jx e.n then .error .alreadyVoid
    else if ((jy.take e.seen).any (fun f => f.claim && f.n == e.n)) then .error .seenCounterpart
    else
      let jx' := jx ++ [e]
      let (ja', jb') := if isA then (jx', s.jb) else (s.ja, jx')
      let sub := match status s.ja s.jb e.n with | .settled qa => qa | _ => 0
      .ok ⟨ja', jb', s.bal - sub⟩

def s0 : St := ⟨[], [], 0⟩

/-- Every candidate entry for party `X` at `s` (valid or not). -/
def cands (s : St) (isA : Bool) : List Entry :=
  let jy := if isA then s.jb else s.ja
  (List.range (jy.length + 1)).flatMap fun seen =>
    nonces.flatMap fun n => [⟨true, n, 1, seen⟩, ⟨true, n, -1, seen⟩, ⟨false, n, 0, seen⟩]

def succs (s : St) : List (Bool × Entry × St) :=
  [true, false].flatMap fun isA => (cands s isA).filterMap fun e =>
    match append s isA e with | .ok s' => some (isA, e, s') | .error _ => none

/-- W1 and W2 on one journal `jx` (other journal `jy`, its length at each append is unknown
here, so W1's bound is checked at append time in `stepOk`). -/
def w2 (jx : List Entry) : Bool :=
  nonces.all fun n =>
    decide ((jx.filter (fun e => e.claim && e.n == n)).length ≤ 1) &&
    decide ((jx.filter (fun e => !e.claim && e.n == n)).length ≤ 1) &&
    (match jx.findIdx? (fun e => !e.claim && e.n == n), claimIdx jx n with
     | some iv, some ic => decide (ic < iv)
     | some _, none => false
     | none, _ => true)

def seenMono : List Entry → Bool
  | a :: b :: rest => decide (a.seen ≤ b.seen) && seenMono (b :: rest)
  | _ => true

/-- Properties of one state. -/
def stateOk (s : St) : Bool :=
  w2 s.ja && w2 s.jb && seenMono s.ja && seenMono s.jb &&
  decide (balA s.ja s.jb + balB s.ja s.jb = 0) && decide (s.bal = balA s.ja s.jb) &&
  -- W3, one step
  (nonces.all fun n => !final s.ja s.jb n ||
    (succs s).all fun t => decide (status t.2.2.ja t.2.2.jb n = status s.ja s.jb n) && final t.2.2.ja t.2.2.jb n) &&
  -- obligation 5 at the moment of loss, and restore from the peer's mirror
  ((List.range s.ja.length).all fun j =>
     consistencyOk (s.ja.take j) s.jb == decide (lastSeen s.jb ≤ j) &&
     consistencyOk (s.ja.take (max j (lastSeen s.jb))) s.jb) &&
  ((List.range s.jb.length).all fun j =>
     consistencyOk s.ja (s.jb.take j) == decide (lastSeen s.ja ≤ j) &&
     consistencyOk s.ja (s.jb.take (max j (lastSeen s.ja))))

/-- W1 at the moment of an append: `lastSeen_X ≤ seen ≤ |J_Y|`. -/
def stepOk (s : St) (isA : Bool) (e : Entry) : Bool :=
  let jx := if isA then s.ja else s.jb
  let jy := if isA then s.jb else s.ja
  decide (lastSeen jx ≤ e.seen) && decide (e.seen ≤ jy.length)

def explore : Nat → St → Bool
  | 0, s => stateOk s
  | d + 1, s => stateOk s && (succs s).all fun t => stepOk s t.1 t.2.1 && explore d t.2.2

/-- The exploration below the `i`-th successor of `s` (to keep each kernel check small). -/
def exploreAt (d : Nat) (s : St) (i : Nat) : Bool :=
  match (succs s)[i]? with
  | some t => stepOk s t.1 t.2.1 && explore d t.2.2
  | none => true

theorem succs_s0 : (succs s0).length = 8 := by decide +kernel
theorem s0_ok : stateOk s0 = true := by decide +kernel
theorem exhaustive_depth4_0 : exploreAt 3 s0 0 = true := by decide +kernel
theorem exhaustive_depth4_1 : exploreAt 3 s0 1 = true := by decide +kernel
theorem exhaustive_depth4_2 : exploreAt 3 s0 2 = true := by decide +kernel
theorem exhaustive_depth4_3 : exploreAt 3 s0 3 = true := by decide +kernel
theorem exhaustive_depth4_4 : exploreAt 3 s0 4 = true := by decide +kernel
theorem exhaustive_depth4_5 : exploreAt 3 s0 5 = true := by decide +kernel
theorem exhaustive_depth4_6 : exploreAt 3 s0 6 = true := by decide +kernel
theorem exhaustive_depth4_7 : exploreAt 3 s0 7 = true := by decide +kernel

/-! ## Example run (n1 = 0, n2 = 1, n3 = 2, n4 = 3) -/

def C (n : Nat) (q : Int) (seen : Nat) : Entry := ⟨true, n, q, seen⟩
def V (n seen : Nat) : Entry := ⟨false, n, 0, seen⟩

def bind (r : Except Err St) (isA : Bool) (e : Entry) : Except Err St :=
  match r with | .ok s => append s isA e | .error x => .error x

def r1 := append s0 true (C 0 50 0)
def r2 := bind r1 false (C 0 (-50) 1)
def r3 := bind r2 false (C 1 20 1)
def r4 := bind r3 true (C 1 (-25) 2)
def r5 := bind r4 true (C 2 10 2)
def r6 := bind r5 false (C 2 (-10) 1)
def r7 := bind r6 true (V 2 2)

def get! (r : Except Err St) : St := match r with | .ok s => s | .error _ => s0

def statusR (r : Except Err St) (n : Nat) : Status := status (get! r).ja (get! r).jb n
def finalR (r : Except Err St) (n : Nat) : Bool := final (get! r).ja (get! r).jb n

def errOf (r : Except Err St) : Option Err := match r with | .ok _ => none | .error e => some e

theorem example_rows :
    statusR r1 0 = .pendingA ∧
    statusR r2 0 = .settled 50 ∧ finalR r2 0 = false ∧
    statusR r3 1 = .pendingB ∧
    statusR r4 1 = .disputed (-25) 20 ∧ finalR r4 1 = false ∧ finalR r4 0 = true ∧
    statusR r5 2 = .pendingA ∧
    statusR r6 2 = .settled 10 ∧
    statusR r7 2 = .voidedS ∧ race (get! r7).ja (get! r7).jb 2 = true ∧ finalR r7 2 = true ∧
    errOf (append (get! r7) true (V 0 3)) = some .seenCounterpart ∧          -- row 8
    errOf (append (get! r7) true (C 3 5 1)) = some .staleView ∧              -- row 9
    errOf (append (get! r7) false (V 1 4)) = some .seenCounterpart ∧         -- row 10
    balA (get! r7).ja (get! r7).jb = 50 ∧ (get! r7).bal = 50 ∧        -- row 11
    consistencyOk (get! r7).ja (get! r7).jb = true := by               -- row 12
  decide +kernel

/-! ## A peer-observed loss masked by re-appending -/

def m3 := bind (bind (append s0 true (C 0 50 0)) false (C 0 (-50) 1)) true (C 1 1 1)
/-- A loses its whole tail, then appends two fresh claims (valid: `lastSeen_A = 0` again). -/
def mLost : St := { get! m3 with ja := [] }
def mAfter := bind (append mLost true (C 1 1 0)) true (C 2 1 0)

theorem masking :
    finalR m3 0 = true ∧ statusR m3 0 = .settled 50 ∧
    consistencyOk mLost.ja mLost.jb = false ∧              -- detected at the moment of loss
    consistencyOk (get! mAfter).ja (get! mAfter).jb = true ∧  -- undetectable after re-append
    statusR mAfter 0 = .pendingB ∧ finalR mAfter 0 = false := by
  decide +kernel

end Quintessence.Validation.V4.I7
