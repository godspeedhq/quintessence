/-!
# V4-C9: van Emde Boas tree (CLRS §20.3), functional reference model

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

`V` is the CLRS node (`base` for u = 2; `node` with min, max, summary and clusters). The
universe is `u = 2^k`; `fuel` bounds the recursion depth (fuel = k suffices). Every recursive
operation also returns its **number of invocations** of itself (the top call included), which
is the quantity of obligation 3.

Machine-checked (kernel `decide`):
* `example_run`: the challenge's example run (u = 16), every field and answer.
* `exhaustive4`, `exhaustive8`: for **every** set `S ⊆ [0, u)`, u ∈ {4, 8}, built by insertion,
  and every `x < u`: the structure satisfies I1–I5 (`ok`); `member`, `minimum`, `maximum`,
  `successor`, `predecessor` agree with the abstract set; `insert x` (x ∉ S) yields exactly
  the structure built for `S ∪ {x}`, and `delete x` (x ∈ S) exactly the one for `S \ {x}`
  (so both preserve I1–I5 and implement their specification); the invocation counts are at
  most `lv k` (insert, member, successor, predecessor) and `2·lv k` (delete), where `lv k` is
  the number of levels (`lv 1 = 1`, `lv k = 1 + lv ⌈k/2⌉`).
-/

namespace Quintessence.Validation.V4.C9

inductive V where
  | base (mn mx : Option Nat)
  | node (mn mx : Option Nat) (sm : V) (cl : List V)

def V.mn : V → Option Nat
  | .base a _ => a
  | .node a _ _ _ => a
def V.mx : V → Option Nat
  | .base _ b => b
  | .node _ b _ _ => b
def V.setMM (v : V) (a b : Option Nat) : V :=
  match v with
  | .base _ _ => .base a b
  | .node _ _ s c => .node a b s c

/-- Lower and upper half bit counts: ↓√u = 2^(dn k), ↑√u = 2^(up k). -/
def dn (k : Nat) : Nat := k / 2
def up (k : Nat) : Nat := k - k / 2
def high (k x : Nat) : Nat := x / 2 ^ dn k
def low (k x : Nat) : Nat := x % 2 ^ dn k
def idx (k h l : Nat) : Nat := h * 2 ^ dn k + l

def nil : V := .base none none

def empty : Nat → Nat → V
  | 0, _ => nil
  | n + 1, k => if k ≤ 1 then nil
      else .node none none (empty n (up k)) (List.replicate (2 ^ up k) (empty n (dn k)))

def cget (cl : List V) (h : Nat) : V := cl.getD h nil

/-- Number of levels. -/
def lv : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => if k ≤ 1 then 1 else 1 + lv n (up k)

def ltO (a : Nat) : Option Nat → Bool
  | some b => a < b
  | none => false
def gtO (a : Nat) : Option Nat → Bool
  | some b => b < a
  | none => false

/-- `member`, with invocation count. -/
def member : Nat → Nat → V → Nat → Bool × Nat
  | 0, _, _, _ => (false, 1)
  | n + 1, k, v, x =>
    if v.mn = some x ∨ v.mx = some x then (true, 1) else
    match v with
    | .base _ _ => (false, 1)
    | .node _ _ _ cl =>
      let r := member n (dn k) (cget cl (high k x)) (low k x)
      (r.1, r.2 + 1)

/-- `insert` (CLRS VEB-TREE-INSERT, x absent), with invocation count. -/
def insert : Nat → Nat → V → Nat → V × Nat
  | 0, _, v, _ => (v, 1)
  | n + 1, k, v, x0 =>
    match v.mn with
    | none => (v.setMM (some x0) (some x0), 1)
    | some m =>
      let x := if x0 < m then m else x0
      let v1 := if x0 < m then v.setMM (some x0) v.mx else v
      let (v2, c) : V × Nat :=
        match v1 with
        | .base a b => (.base a b, 0)
        | .node a b sm cl =>
          let h := high k x
          let l := low k x
          let cc := cget cl h
          if cc.mn = none then
            let r := insert n (up k) sm h
            (.node a b r.1 (cl.set h (cc.setMM (some l) (some l))), r.2)
          else
            let r := insert n (dn k) cc l
            (.node a b sm (cl.set h r.1), r.2)
      ((if gtO x v2.mx then v2.setMM v2.mn (some x) else v2), c + 1)

/-- `delete` (CLRS VEB-TREE-DELETE, x present), with invocation count. -/
def delete : Nat → Nat → V → Nat → V × Nat
  | 0, _, v, _ => (v, 1)
  | n + 1, k, v, x0 =>
    if v.mn = v.mx then (v.setMM none none, 1) else
    match v with
    | .base _ _ =>
      let m := if x0 = 0 then 1 else 0
      (.base (some m) (some m), 1)
    | .node mn mx sm cl =>
      -- if x is the min, the new min is the first element of the first nonempty cluster
      let (x, mn') : Nat × Option Nat :=
        if mn = some x0 then
          match sm.mn with
          | some f =>
            match (cget cl f).mn with
            | some o => (idx k f o, some (idx k f o))
            | none => (x0, mn)
          | none => (x0, mn)
        else (x0, mn)
      let h := high k x
      let r1 := delete n (dn k) (cget cl h) (low k x)
      let cl' := cl.set h r1.1
      if r1.1.mn = none then
        let r2 := delete n (up k) sm h
        let mx' :=
          if mx = some x then
            match r2.1.mx with
            | none => mn'
            | some s => match (cget cl' s).mx with
              | some o => some (idx k s o)
              | none => mn'
          else mx
        (.node mn' mx' r2.1 cl', r1.2 + r2.2 + 1)
      else
        let mx' :=
          if mx = some x then
            match r1.1.mx with
            | some o => some (idx k h o)
            | none => mx
          else mx
        (.node mn' mx' sm cl', r1.2 + 1)

/-- `successor` (CLRS), with invocation count. -/
def succ : Nat → Nat → V → Nat → Option Nat × Nat
  | 0, _, _, _ => (none, 1)
  | n + 1, k, v, x =>
    match v with
    | .base _ mx => ((if x = 0 ∧ mx = some 1 then some 1 else none), 1)
    | .node mn _ sm cl =>
      if ltO x mn then (mn, 1) else
      let h := high k x
      let l := low k x
      let c := cget cl h
      if ltO l c.mx then
        let r := succ n (dn k) c l
        ((r.1.map fun o => idx k h o), r.2 + 1)
      else
        let r := succ n (up k) sm h
        match r.1 with
        | none => (none, r.2 + 1)
        | some s => ((cget cl s).mn.map (fun o => idx k s o), r.2 + 1)

/-- `predecessor` (CLRS), with invocation count. -/
def pred : Nat → Nat → V → Nat → Option Nat × Nat
  | 0, _, _, _ => (none, 1)
  | n + 1, k, v, x =>
    match v with
    | .base mn _ => ((if x = 1 ∧ mn = some 0 then some 0 else none), 1)
    | .node mn mx sm cl =>
      if gtO x mx then (mx, 1) else
      let h := high k x
      let l := low k x
      let c := cget cl h
      if gtO l c.mn then
        let r := pred n (dn k) c l
        ((r.1.map fun o => idx k h o), r.2 + 1)
      else
        let r := pred n (up k) sm h
        match r.1 with
        | none => ((if gtO x mn then mn else none), r.2 + 1)
        | some p => ((cget cl p).mx.map (fun o => idx k p o), r.2 + 1)

/-! ## Invariants I1–I5 as a checker -/

def mem (k : Nat) (v : V) (x : Nat) : Bool := (member k k v x).1

def ok : Nat → Nat → V → Bool
  | 0, _, _ => false
  | n + 1, k, v =>
    match v with
    | .base a b =>
      k ≤ 1 && (match a, b with
        | none, none => true
        | some a, some b => a ≤ b && b < 2
        | _, _ => false)
    | .node mn mx sm cl =>
      let m := 2 ^ up k
      2 ≤ k && cl.length = m && ok n (up k) sm && cl.all (ok n (dn k)) &&
      -- I3: summary holds exactly the indices of nonempty clusters
      ((List.range m).all fun h => (member n (up k) sm h).1 == (cget cl h).mn.isSome) &&
      (match mn, mx with
       | none, none => cl.all (fun c => c.mn.isNone)              -- I1
       | some a, some b =>
         a ≤ b && b < 2 ^ k &&
         !(member n (dn k) (cget cl (high k a)) (low k a)).1 &&    -- I2: min in no cluster
         (match sm.mn, sm.mx with
          | none, _ => a = b                                       -- only the min
          | some f, some g =>
            (match (cget cl f).mn, (cget cl g).mx with
             | some o, some p => a < idx k f o && b = idx k g p     -- I2, I4
             | _, _ => false)
          | _, _ => false)
       | _, _ => false)

/-! ## Construction by insertion and the abstract checks -/

def build (k : Nat) (xs : List Nat) : V :=
  xs.foldl (fun v x => (insert k k v x).1) (empty k k)

def bit (s x : Nat) : Bool := (s / 2 ^ x) % 2 = 1
def setOf (k s : Nat) : List Nat := (List.range (2 ^ k)).filter (bit s)

def specSucc (k s x : Nat) : Option Nat := (setOf k s).find? (fun y => x < y)
def specPred (k s x : Nat) : Option Nat := ((setOf k s).reverse).find? (fun y => y < x)

/-- Structural equality via a canonical encoding (avoids deriving `DecidableEq` on a nested
inductive). -/
def enc : Nat → V → List (Option Nat)
  | 0, _ => []
  | n + 1, v =>
    match v with
    | .base a b => [a, b]
    | .node a b sm cl => [a, b] ++ enc n sm ++ (cl.flatMap (enc n))

def chkSet (k s : Nat) : Bool :=
  let v := build k (setOf k s)
  let L := lv k k
  ok k k v &&
  v.mn == (setOf k s).head? && v.mx == (setOf k s).getLast? &&
  (List.range (2 ^ k)).all fun x =>
    let mr := member k k v x
    let sr := succ k k v x
    let pr := pred k k v x
    mr.1 == bit s x && mr.2 ≤ L &&
    sr.1 == specSucc k s x && sr.2 ≤ L &&
    pr.1 == specPred k s x && pr.2 ≤ L &&
    (if bit s x then
      let r := delete k k v x
      enc k r.1 == enc k (build k (setOf k (s - 2 ^ x))) && r.2 ≤ 2 * L
    else
      let r := insert k k v x
      enc k r.1 == enc k (build k (setOf k (s + 2 ^ x))) && r.2 ≤ L)

def chkAll (k : Nat) : Bool := (List.range (2 ^ 2 ^ k)).all (chkSet k)

theorem lv_values : lv 2 2 = 2 ∧ lv 3 3 = 3 ∧ lv 4 4 = 3 := by decide

theorem exhaustive4 : chkAll 2 = true := by decide

set_option maxRecDepth 100000 in
theorem exhaustive8 : chkAll 3 = true := by decide

/-! ## The example run (u = 16) -/

def ex : V := build 4 [2, 3, 4, 5, 7, 14, 15]

def elems (v : V) : List Nat := (List.range 16).filter (mem 4 v)

def sub (v : V) (h : Nat) : V :=
  match v with
  | .node _ _ _ cl => cget cl h
  | b => b
def summ (v : V) : V :=
  match v with
  | .node _ _ sm _ => sm
  | b => b
def setK (k : Nat) (v : V) : List Nat := (List.range (2 ^ k)).filter (fun x => (member k k v x).1)

theorem example_run :
    -- step 1: top node
    ex.mn = some 2 ∧ ex.mx = some 15 ∧ setK 2 (summ ex) = [0, 1, 3] ∧
    setK 2 (sub ex 0) = [3] ∧ setK 2 (sub ex 1) = [0, 1, 3] ∧ setK 2 (sub ex 2) = [] ∧
    setK 2 (sub ex 3) = [2, 3] ∧
    (sub ex 1).mn = some 0 ∧ (sub ex 1).mx = some 3 ∧ setK 1 (summ (sub ex 1)) = [0, 1] ∧
    setK 1 (sub (sub ex 1) 0) = [1] ∧ setK 1 (sub (sub ex 1) 1) = [1] ∧
    (sub ex 3).mn = some 2 ∧ (sub ex 3).mx = some 3 ∧ setK 1 (summ (sub ex 3)) = [1] ∧
    setK 1 (sub (sub ex 3) 1) = [1] ∧ setK 1 (sub (sub ex 3) 0) = [] ∧
    -- step 2: queries
    mem 4 ex 6 = false ∧ mem 4 ex 7 = true ∧
    (succ 4 4 ex 5).1 = some 7 ∧ (succ 4 4 ex 7).1 = some 14 ∧ (succ 4 4 ex 15).1 = none ∧
    (pred 4 4 ex 2).1 = none ∧ (pred 4 4 ex 3).1 = some 2 ∧ (pred 4 4 ex 14).1 = some 7 ∧
    -- step 3: the error checks are guards evaluated before the operation
    ¬ (16 < 2 ^ 4) ∧ mem 4 ex 5 = true ∧ mem 4 ex 6 = false ∧
    -- step 4: delete(2)
    (delete 4 4 ex 2).1.mn = some 3 ∧ (delete 4 4 ex 2).1.mx = some 15 ∧
    setK 2 (summ (delete 4 4 ex 2).1) = [1, 3] ∧ setK 2 (sub (delete 4 4 ex 2).1 0) = [] ∧
    elems (delete 4 4 ex 2).1 = [3, 4, 5, 7, 14, 15] ∧
    ok 4 4 ex = true ∧ ok 4 4 (delete 4 4 ex 2).1 = true := by decide

#print axioms exhaustive4
#print axioms exhaustive8
#print axioms example_run

end Quintessence.Validation.V4.C9
