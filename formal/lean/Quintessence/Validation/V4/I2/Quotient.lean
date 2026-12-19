/-!
# V4-I2: Observer-Quotient Store, S-level model

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

Field names and observer names are `Nat`; a string value is its list of bytes; `fold` lower-cases
ASCII bytes 65..90. Handles are allocated in increasing order and `S` is kept ascending, so the
first live record equivalent to a given one is the minimum of its class.

Machine-checked (kernel `decide`):
* `example_run`: all sixteen rows of the challenge's example run.
* `obl5_false`: obligation 5 ("`get` returns `Gone(s)` with `S(s) ~_O` the record the handle
  originally held, under the current `O`") is false on a five-operation run: register a decade
  observer, put two records of different decades, unregister it (the second merges into the
  first), register it again. Then `get(1) = Gone(0)`, but records 0 and 1 differ under the
  current `O`.
-/

namespace Quintessence.Validation.V4.I2

inductive Val where
  | i (n : Int)
  | s (b : List Nat)
  deriving DecidableEq, Repr

abbrev Record := List (Nat × Val)

inductive Spec where
  | proj (f : Nat)
  | bucket (f : Nat) (w : Int)
  | fold (f : Nat)
  deriving DecidableEq

def lookup (r : Record) (f : Nat) : Option Val := (r.find? (·.1 == f)).map (·.2)

def lower (b : Nat) : Nat := if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- `none` is ⊥. For `w ≥ 1`, `Int` division `/` (Euclidean) is the floor. -/
def obs : Spec → Record → Option Val
  | .proj f, r => lookup r f
  | .bucket f w, r => match lookup r f with
    | some (.i n) => some (.i (n / w))
    | _ => none
  | .fold f, r => match lookup r f with
    | some (.s b) => some (.s (b.map lower))
    | _ => none

structure St where
  O : List (Nat × Spec)
  S : List (Nat × Record)
  fwd : List (Nat × Nat)
  next : Nat

def St.init : St := ⟨[], [], [], 0⟩

def equiv (O : List (Nat × Spec)) (r s : Record) : Bool := O.all fun p => obs p.2 r == obs p.2 s

inductive PutRes where
  | new (h : Nat)
  | existing (h : Nat)
  deriving DecidableEq

def put (st : St) (r : Record) : St × PutRes :=
  match st.S.find? (fun p => equiv st.O p.2 r) with
  | some (h, _) => (st, .existing h)
  | none => ({ st with S := st.S ++ [(st.next, r)], next := st.next + 1 }, .new st.next)

/-- `NameTaken` and `BadSpec` are not exercised by the runs below. -/
def register (st : St) (n : Nat) (sp : Spec) : St := { st with O := st.O ++ [(n, sp)] }

def unregister (st : St) (n : Nat) : St × List (Nat × Nat) :=
  let O' := st.O.filter (·.1 != n)
  let surv (h : Nat) (r : Record) : Nat :=
    match st.S.find? (fun p => equiv O' p.2 r) with
    | some (s, _) => s
    | none => h
  let pairs := st.S.filterMap fun p =>
    let s := surv p.1 p.2
    if s == p.1 then none else some (p.1, s)
  ({ O := O', S := st.S.filter (fun p => !(pairs.any (·.1 == p.1))),
     fwd := st.fwd ++ pairs, next := st.next }, pairs)

inductive GetRes where
  | record (r : Record)
  | gone (s : Nat)
  | unknown
  deriving DecidableEq

def follow (st : St) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, h =>
    if st.S.any (·.1 == h) then some h
    else match st.fwd.find? (·.1 == h) with
      | some (_, s) => follow st k s
      | none => none

def get (st : St) (h : Nat) : GetRes :=
  match st.S.find? (·.1 == h) with
  | some (_, r) => .record r
  | none => match follow st (st.next + 1) h with
    | some s => .gone s
    | none => .unknown

def observe (st : St) (n h : Nat) : Option (Option Val) :=
  match st.O.find? (·.1 == n), st.S.find? (·.1 == h) with
  | some (_, sp), some (_, r) => some (obs sp r)
  | _, _ => none

def count (st : St) : Nat := st.S.length

/-! ## Example run. Fields: name = 0, city = 1, age = 2, x = 3. Observers: "city" = 10, "decade" = 11. -/

def oslo : List Nat := [79, 115, 108, 111]      -- "Oslo"
def osloU : List Nat := [79, 83, 76, 79]        -- "OSLO"
def osloL : List Nat := [111, 115, 108, 111]    -- "oslo"
def rome : List Nat := [82, 111, 109, 101]      -- "Rome"

def ann : Record := [(0, .s [65, 110, 110]), (1, .s oslo), (2, .i 31)]
def bo : Record := [(0, .s [66, 111]), (1, .s osloU), (2, .i 45)]
def cy : Record := [(0, .s [67, 121]), (1, .s osloL), (2, .i 38)]
def di : Record := [(0, .s [68, 105]), (1, .s rome), (2, .i 38)]
def ed : Record := [(0, .s [69, 100]), (1, .s oslo), (2, .i 52)]

def s1 := register St.init 10 (.fold 1)
def p2 := put s1 ann
def p3 := put p2.1 bo
def s4 := register p3.1 11 (.bucket 2 10)
def p5 := put s4 cy
def p6 := put p5.1 di
def p7 := put p6.1 ed
def u10 := unregister p7.1 11
def u13 := unregister u10.1 10
def p16 := put u13.1 [(3, .i 1)]

theorem example_run :
    p2.2 = .new 0 ∧ p3.2 = .existing 0 ∧ p5.2 = .existing 0 ∧ p6.2 = .new 1 ∧
    p7.2 = .new 2 ∧ count p7.1 = 3 ∧ observe p7.1 10 0 = some (some (.s osloL)) ∧
    u10.2 = [(2, 0)] ∧ get u10.1 2 = .gone 0 ∧ get u10.1 0 = .record ann ∧
    u13.2 = [(1, 0)] ∧ count u13.1 = 1 ∧ get u13.1 1 = .gone 0 ∧ get u13.1 2 = .gone 0 ∧
    p16.2 = .existing 0 := by
  decide +kernel

/-! ## Obligation 5 is false -/

def recA : Record := [(1, .s oslo), (2, .i 31)]
def recB : Record := [(1, .s oslo), (2, .i 52)]

def c1 := register St.init 11 (.bucket 2 10)
def c2 := put c1 recA
def c3 := put c2.1 recB
def c4 := unregister c3.1 11
def c5 := register c4.1 11 (.bucket 2 10)

theorem obl5_false :
    c2.2 = .new 0 ∧ c3.2 = .new 1 ∧ c4.2 = [(1, 0)] ∧
    get c5 1 = .gone 0 ∧ get c5 0 = .record recA ∧
    -- record 1 originally held `recB`; under the current O it is not equivalent to S(0)
    equiv c5.O recA recB = false := by
  decide +kernel

end Quintessence.Validation.V4.I2
