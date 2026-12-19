/-!
# V4-I1: Deferred-Choice Bag, small-model checks

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

Elements are `0 .. U-1` (the order of `Nat`). The pool `E` and every candidate set are bit
masks. A configuration is `(E, cs)`, where `cs` lists the candidate sets of the unresolved
tickets in ticket order and every member of `cs` is a sub-mask of `E` (invariant I2).
A *world* is an injective choice `f` with `f t ∈ cs[t]` and `f t ∈ E` (brute force: `worlds`).

Two sides are compared:
* **brute** (`containsB`, `candB`, `removeOkB`): the challenge's world-quantified definitions,
  by enumerating every world;
* **matching** (`containsM`, `candM`, `removeOkM`): the template's formulas, which read one
  stored world `M` only: `Yes` iff `x ∈ E` and `x` is in no candidate set; `No` (for a used `x`)
  iff no free element is reachable from `x` in the alternating digraph `y → z` iff
  `∃t. M t = y ∧ z ∈ C t`; `candidates t` is the set of `y ∈ C t` that are free, equal `M t`,
  or reach such an element in the digraph without ticket `t`'s edges (one backward search).

Machine-checked (kernel `decide`):
* `exhaustive_U3_k3`, `exhaustive_U4_k2`: for **every** configuration with `U = 3` and at most 3
  tickets, and with `U = 4` and at most 2 tickets, for **every** world `M` and every element
  and ticket: the matching side equals the brute side (obligations 3, 4 (for `x ∈ E`) and 6,
  and independence from the choice of `M`); the min-rule result of `resolve` is the least
  brute candidate, and after fixing it every `Yes`/`No` answer for another element is
  unchanged (obligation 5).
* `obl4_literal_false`: obligation 4 read literally ("`remove(x)` succeeds iff some world leaves
  `x` unused") fails at `x ∉ E`: in the initial state `remove(0)` is `Absent`, but the empty
  world leaves `0` unused.
* `example_rows`: rows 3, 7, 8, 10, 11, 12, 13 of the challenge's example run.
-/

namespace Quintessence.Validation.V4.I1

def mem (m y : Nat) : Bool := (m >>> y) % 2 == 1
def bit (y : Nat) : Nat := 1 <<< y

/-- Every world: list `f` with `f[t]` the element of ticket `t`. -/
def worlds (U E : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | c :: cs => (worlds U E cs).flatMap fun f =>
      (List.range U).filterMap fun y =>
        if mem c y && mem E y && !(f.contains y) then some (y :: f) else none

/-! ## Brute side: the challenge's definitions -/

/-- 0 = No, 1 = Maybe, 2 = Yes. -/
def containsB (U E : Nat) (cs : List Nat) (x : Nat) : Nat :=
  let ws := worlds U E cs
  if !(mem E x) || ws.all (fun f => f.contains x) then 0
  else if ws.all (fun f => !(f.contains x)) then 2 else 1

def candB (U E : Nat) (cs : List Nat) (t : Nat) : List Nat :=
  (List.range U).filter fun y =>
    mem (cs.getD t 0) y && (worlds U E cs).any (fun f => f.getD t 999 == y)

def removeOkB (U E : Nat) (cs : List Nat) (x : Nat) : Bool :=
  mem E x && (worlds U E cs).any (fun f => !(f.contains x))

/-! ## Matching side: formulas over one stored world `M` -/

def freeMask (U E : Nat) (M : List Nat) : Nat :=
  (List.range U).foldl (fun acc y => if mem E y && !(M.contains y) then acc ||| bit y else acc) 0

/-- One forward step of the alternating digraph, skipping ticket `ex`. -/
def fwdStep (cs M : List Nat) (ex S : Nat) : Nat :=
  (List.range M.length).foldl (fun acc t =>
    if t != ex && mem S (M.getD t 0) then acc ||| cs.getD t 0 else acc) S

def fwdClosure (U : Nat) (cs M : List Nat) (ex S : Nat) : Nat :=
  (List.range (U + 1)).foldl (fun acc _ => fwdStep cs M ex acc) S

/-- Some free element is reachable from `x` (so some world leaves `x` unused). -/
def avoidM (U E : Nat) (cs M : List Nat) (x : Nat) : Bool :=
  (fwdClosure U cs M 999 (bit x) &&& freeMask U E M) != 0

def containsM (U E : Nat) (cs M : List Nat) (x : Nat) : Nat :=
  if !(mem E x) then 0
  else if !(cs.any (fun c => mem c x)) then 2
  else if M.contains x && !(avoidM U E cs M x) then 0
  else 1

def removeOkM (U E : Nat) (cs M : List Nat) (x : Nat) : Bool :=
  mem E x && (!(M.contains x) || avoidM U E cs M x)

/-- One backward step: `y` joins if its ticket `t' ≠ t` can move into the current set. -/
def backStep (cs M : List Nat) (t B : Nat) : Nat :=
  (List.range M.length).foldl (fun acc t' =>
    if t' != t && (cs.getD t' 0 &&& B) != 0 then acc ||| bit (M.getD t' 0) else acc) B

def backClosure (U : Nat) (cs M : List Nat) (t B : Nat) : Nat :=
  (List.range (U + 1)).foldl (fun acc _ => backStep cs M t acc) B

def candM (U E : Nat) (cs M : List Nat) (t : Nat) : List Nat :=
  let B := backClosure U cs M t (freeMask U E M ||| bit (M.getD t 0))
  (List.range U).filter fun y => mem (cs.getD t 0) y && mem B y

/-! ## Resolve and obligation 5 (brute) -/

def clearBit (m y : Nat) : Nat := if mem m y then m - bit y else m

/-- Fixing `t → x`: remove `x` from `E` and from every other candidate set, drop ticket `t`. -/
def fix (E : Nat) (cs : List Nat) (t x : Nat) : Nat × List Nat :=
  (clearBit E x, ((List.range cs.length).filter (· != t)).map fun i => clearBit (cs.getD i 0) x)

def obl5 (U E : Nat) (cs : List Nat) (t : Nat) : Bool :=
  match candB U E cs t with
  | [] => false
  | x :: _ =>
    let (E', cs') := fix E cs t x
    (worlds U E' cs').length != 0 &&
    (List.range U).all fun y =>
      y == x || containsB U E cs y == 1 || containsB U E' cs' y == containsB U E cs y

/-! ## Exhaustive comparison -/

def subsets (m : Nat) : List Nat := (List.range (m + 1)).filter fun s => (s &&& m) == s

def listsExact : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, xs => xs.flatMap fun x => (listsExact k xs).map (x :: ·)

def listsUpTo (k : Nat) (xs : List Nat) : List (List Nat) :=
  (List.range (k + 1)).flatMap fun n => listsExact n xs

def okConfig (U E : Nat) (cs : List Nat) : Bool :=
  let ws := worlds U E cs
  ws.all (fun M =>
    (List.range U).all (fun x =>
      containsM U E cs M x == containsB U E cs x &&
      (!(mem E x) || removeOkM U E cs M x == removeOkB U E cs x)) &&
    (List.range cs.length).all (fun t => candM U E cs M t == candB U E cs t)) &&
  (ws.length == 0 || (List.range cs.length).all (fun t => obl5 U E cs t))

def allOk (U k : Nat) : Bool :=
  (List.range (2 ^ U)).all fun E => (listsUpTo k (subsets E)).all fun cs => okConfig U E cs

theorem exhaustive_U3_k3 : allOk 3 3 = true := by decide +kernel
theorem exhaustive_U4_k2 : allOk 4 2 = true := by decide +kernel

/-- Obligation 4, literal reading, fails at `x ∉ E` (initial state, `x = 0`). -/
theorem obl4_literal_false :
    removeOkB 4 0 [] 0 = false ∧ (worlds 4 0 []).any (fun f => !(f.contains 0)) = true := by
  decide

/-! ## Example rows (a, b, c, d = 0, 1, 2, 3) -/

theorem example_rows :
    -- row 3: E = {a,b,c}, C(0) = {a,b,c}: contains(a) = Maybe
    containsB 4 0b0111 [0b0111] 0 = 1 ∧
    -- row 7: E = {b,c}, C(0) = C(1) = {b,c}: contains(b) = No
    containsB 4 0b0110 [0b0110, 0b0110] 1 = 0 ∧
    -- row 8: remove(c) = Contradiction (no world avoids c)
    removeOkB 4 0b0110 [0b0110, 0b0110] 2 = false ∧
    -- row 10: after insert(d), contains(d) = Yes
    containsB 4 0b1110 [0b0110, 0b0110] 3 = 2 ∧
    -- row 11: candidates(1) = {b,c}
    candB 4 0b1110 [0b0110, 0b0110] 1 = [1, 2] ∧
    -- row 12: resolve(1) = b, leaving E = {c,d}, C(0) = {c}
    fix 0b1110 [0b0110, 0b0110] 1 1 = (0b1100, [0b0100]) ∧
    -- row 13: contains(c) = No
    containsB 4 0b1100 [0b0100] 2 = 0 := by
  decide

end Quintessence.Validation.V4.I1
