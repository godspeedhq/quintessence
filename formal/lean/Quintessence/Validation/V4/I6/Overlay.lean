/-!
# V4-I6: Tethered Overlay Map, S-level model

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

Keys `0 .. K−1`. `bv k` (never decreasing), `bval k` (`none` = absent), `ov k` (`none` = no
entry; `some (x, t)` with `x = none` a Tombstone), the availability flags, and the template's
**incrementally maintained** orphan index `idx` (a list of keys), updated exactly as the
template's programs update head `Orph`: `B.put`/`B.delete` insert `k` when `ov k` exists;
`override`, `hide`, `retether` (which set the tether to the current version) and `release`
remove `k`.

Machine-checked (kernel `decide`; `init_ok`, `ops_K1`, `ops_K2`, and `exhaustive_K1_i` / `exhaustive_K2_i`, one theorem per first operation), over every operation sequence of length `≤ 4` on one key
and of length `≤ 3` on two keys (every `expect` in `{bv−1, bv, bv+1}`, two base values,
one overlay value, Tombstones, and every availability toggle), at every reached state:
* T1 (`t ≤ bv`), T2 (`read` is `Overridden` only if the tether equals `bv`);
* T3: every B operation leaves `ov` unchanged, every O operation leaves `bv` and `bval` unchanged;
* obligation 3: the index equals `{k : ov k = (_, t) ∧ t < bv k}` (as sets);
* obligation 4: every successful B update of a key with an overlay entry makes it orphaned;
* `bv` never decreases.
Also `example_rows`: rows 1–13 of the challenge's example run (keys x, y, z = 0, 1, 2).
-/

namespace Quintessence.Validation.V4.I6

structure St (K : Nat) where
  bv : List Nat
  bval : List (Option Nat)
  ov : List (Option (Option Nat × Nat))
  upB : Bool
  upO : Bool
  idx : List Nat
  deriving DecidableEq, Repr

def St.init (K : Nat) : St K := ⟨List.replicate K 0, List.replicate K none, List.replicate K none, true, true, []⟩

def setL {α} (l : List α) (k : Nat) (a : α) : List α := l.set k a

inductive Op where
  | bput (k v : Nat) | bdel (k : Nat)
  | override (k v e : Nat) | hide (k e : Nat) | retether (k e : Nat) | release (k : Nat)
  | downB | upB | downO | upO
  deriving DecidableEq, Repr

inductive R where
  | ok | notFound | tetherMismatch (bv : Nat) | noOverlay
  deriving DecidableEq, Repr

def addIdx (idx : List Nat) (k : Nat) : List Nat := if idx.contains k then idx else idx ++ [k]
def delIdx (idx : List Nat) (k : Nat) : List Nat := idx.filter (· != k)

def step {K} (s : St K) : Op → R × St K
  | .bput k v =>
    let s' := { s with bv := setL s.bv k (s.bv.getD k 0 + 1), bval := setL s.bval k (some v) }
    (.ok, if (s.ov.getD k none).isSome then { s' with idx := addIdx s.idx k } else s')
  | .bdel k =>
    if (s.bval.getD k none).isNone then (.notFound, s) else
    let s' := { s with bv := setL s.bv k (s.bv.getD k 0 + 1), bval := setL s.bval k none }
    (.ok, if (s.ov.getD k none).isSome then { s' with idx := addIdx s.idx k } else s')
  | .override k v e =>
    if e ≠ s.bv.getD k 0 then (.tetherMismatch (s.bv.getD k 0), s)
    else (.ok, { s with ov := setL s.ov k (some (some v, e)), idx := delIdx s.idx k })
  | .hide k e =>
    if e ≠ s.bv.getD k 0 then (.tetherMismatch (s.bv.getD k 0), s)
    else (.ok, { s with ov := setL s.ov k (some (none, e)), idx := delIdx s.idx k })
  | .retether k e =>
    match s.ov.getD k none with
    | none => (.noOverlay, s)
    | some (x, _) =>
      if e ≠ s.bv.getD k 0 then (.tetherMismatch (s.bv.getD k 0), s)
      else (.ok, { s with ov := setL s.ov k (some (x, e)), idx := delIdx s.idx k })
  | .release k =>
    match s.ov.getD k none with
    | none => (.noOverlay, s)
    | some _ => (.ok, { s with ov := setL s.ov k none, idx := delIdx s.idx k })
  | .downB => (.ok, { s with upB := false })
  | .upB => (.ok, { s with upB := true })
  | .downO => (.ok, { s with upO := false })
  | .upO => (.ok, { s with upO := true })

inductive Rd where
  | unverified (x : Option Nat) | baseUnavailable | overlayUnavailable
  | base (v : Nat) | notFound | overridden (x : Nat)
  | orphaned (x : Option Nat) (t : Nat) (b : Option Nat) (bv : Nat)
  deriving DecidableEq, Repr

/-- `read`, the challenge's clauses in their listed order. -/
def read {K} (s : St K) (k : Nat) : Rd :=
  let o := s.ov.getD k none
  if !s.upB then (match o with | some (x, _) => .unverified x | none => .baseUnavailable)
  else if !s.upO then .overlayUnavailable
  else match o with
    | none => (match s.bval.getD k none with | some v => .base v | none => .notFound)
    | some (x, t) =>
      if t = s.bv.getD k 0 then (match x with | some v => .overridden v | none => .notFound)
      else .orphaned x t (s.bval.getD k none) (s.bv.getD k 0)

def orphansDef {K} (s : St K) : List Nat :=
  (List.range K).filter fun k => match s.ov.getD k none with
    | some (_, t) => decide (t < s.bv.getD k 0) | none => false

def effectiveKeys {K} (s : St K) : List Nat :=
  (List.range K).filter fun k => match read s k with | .base _ | .overridden _ => true | _ => false

def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

def invOk {K} (s : St K) : Bool :=
  (List.range K).all (fun k =>
    (match s.ov.getD k none with | some (_, t) => decide (t ≤ s.bv.getD k 0) | none => true) &&   -- T1
    (match read s k with
     | .overridden _ => (match s.ov.getD k none with | some (_, t) => decide (t = s.bv.getD k 0) | none => false)
     | _ => true)) &&                                                                          -- T2
  sameSet s.idx (orphansDef s) && decide (s.idx.length = (orphansDef s).length)                 -- obl. 3

def isB : Op → Bool
  | .bput .. | .bdel .. => true | _ => false
def isO : Op → Bool
  | .override .. | .hide .. | .retether .. | .release .. => true | _ => false
def keyOf : Op → Nat
  | .bput k _ | .bdel k | .override k _ _ | .hide k _ | .retether k _ | .release k => k
  | _ => 0

def stepOk {K} (s : St K) (o : Op) : Bool :=
  let (r, s') := step s o
  (!isB o || decide (s'.ov = s.ov)) && (!isO o || (decide (s'.bv = s.bv) && decide (s'.bval = s.bval))) &&  -- T3
  ((List.range K).all fun k => decide (s.bv.getD k 0 ≤ s'.bv.getD k 0)) &&                                   -- monotone
  (!(isB o && r == .ok && (s.ov.getD (keyOf o) none).isSome) || (orphansDef s').contains (keyOf o))           -- obl. 4

def ops {K} (s : St K) : List Op :=
  [Op.downB, .upB, .downO, .upO] ++
  (List.range K).flatMap fun k =>
    let b := s.bv.getD k 0
    let es := [b, b + 1] ++ (if b > 0 then [b - 1] else [])
    [Op.bput k 1, .bput k 2, .bdel k, .release k] ++
    es.flatMap fun e => [Op.override k 7 e, .hide k e, .retether k e]

def explore {K} : Nat → St K → Bool
  | 0, s => invOk s
  | d + 1, s => invOk s && (ops s).all fun o => stepOk s o && explore d (step s o).2

/-- The exploration below the `i`-th operation at `s` (to keep each kernel check small). -/
def exploreAt {K} (d : Nat) (s : St K) (i : Nat) : Bool :=
  match (ops s)[i]? with
  | some o => stepOk s o && explore d (step s o).2
  | none => true

theorem ops_K1 : (ops (St.init 1)).length = 14 := by decide +kernel
theorem ops_K2 : (ops (St.init 2)).length = 24 := by decide +kernel
theorem init_ok : invOk (St.init 1) = true ∧ invOk (St.init 2) = true := by decide +kernel
theorem exhaustive_K1_0 : exploreAt 3 (St.init 1) 0 = true := by decide +kernel
theorem exhaustive_K1_1 : exploreAt 3 (St.init 1) 1 = true := by decide +kernel
theorem exhaustive_K1_2 : exploreAt 3 (St.init 1) 2 = true := by decide +kernel
theorem exhaustive_K1_3 : exploreAt 3 (St.init 1) 3 = true := by decide +kernel
theorem exhaustive_K1_4 : exploreAt 3 (St.init 1) 4 = true := by decide +kernel
theorem exhaustive_K1_5 : exploreAt 3 (St.init 1) 5 = true := by decide +kernel
theorem exhaustive_K1_6 : exploreAt 3 (St.init 1) 6 = true := by decide +kernel
theorem exhaustive_K1_7 : exploreAt 3 (St.init 1) 7 = true := by decide +kernel
theorem exhaustive_K1_8 : exploreAt 3 (St.init 1) 8 = true := by decide +kernel
theorem exhaustive_K1_9 : exploreAt 3 (St.init 1) 9 = true := by decide +kernel
theorem exhaustive_K1_10 : exploreAt 3 (St.init 1) 10 = true := by decide +kernel
theorem exhaustive_K1_11 : exploreAt 3 (St.init 1) 11 = true := by decide +kernel
theorem exhaustive_K1_12 : exploreAt 3 (St.init 1) 12 = true := by decide +kernel
theorem exhaustive_K1_13 : exploreAt 3 (St.init 1) 13 = true := by decide +kernel
theorem exhaustive_K2_0 : exploreAt 2 (St.init 2) 0 = true := by decide +kernel
theorem exhaustive_K2_1 : exploreAt 2 (St.init 2) 1 = true := by decide +kernel
theorem exhaustive_K2_2 : exploreAt 2 (St.init 2) 2 = true := by decide +kernel
theorem exhaustive_K2_3 : exploreAt 2 (St.init 2) 3 = true := by decide +kernel
theorem exhaustive_K2_4 : exploreAt 2 (St.init 2) 4 = true := by decide +kernel
theorem exhaustive_K2_5 : exploreAt 2 (St.init 2) 5 = true := by decide +kernel
theorem exhaustive_K2_6 : exploreAt 2 (St.init 2) 6 = true := by decide +kernel
theorem exhaustive_K2_7 : exploreAt 2 (St.init 2) 7 = true := by decide +kernel
theorem exhaustive_K2_8 : exploreAt 2 (St.init 2) 8 = true := by decide +kernel
theorem exhaustive_K2_9 : exploreAt 2 (St.init 2) 9 = true := by decide +kernel
theorem exhaustive_K2_10 : exploreAt 2 (St.init 2) 10 = true := by decide +kernel
theorem exhaustive_K2_11 : exploreAt 2 (St.init 2) 11 = true := by decide +kernel
theorem exhaustive_K2_12 : exploreAt 2 (St.init 2) 12 = true := by decide +kernel
theorem exhaustive_K2_13 : exploreAt 2 (St.init 2) 13 = true := by decide +kernel
theorem exhaustive_K2_14 : exploreAt 2 (St.init 2) 14 = true := by decide +kernel
theorem exhaustive_K2_15 : exploreAt 2 (St.init 2) 15 = true := by decide +kernel
theorem exhaustive_K2_16 : exploreAt 2 (St.init 2) 16 = true := by decide +kernel
theorem exhaustive_K2_17 : exploreAt 2 (St.init 2) 17 = true := by decide +kernel
theorem exhaustive_K2_18 : exploreAt 2 (St.init 2) 18 = true := by decide +kernel
theorem exhaustive_K2_19 : exploreAt 2 (St.init 2) 19 = true := by decide +kernel
theorem exhaustive_K2_20 : exploreAt 2 (St.init 2) 20 = true := by decide +kernel
theorem exhaustive_K2_21 : exploreAt 2 (St.init 2) 21 = true := by decide +kernel
theorem exhaustive_K2_22 : exploreAt 2 (St.init 2) 22 = true := by decide +kernel
theorem exhaustive_K2_23 : exploreAt 2 (St.init 2) 23 = true := by decide +kernel

/-! ## Example run: x = 0, y = 1, z = 2; red 1, blue 2, crimson 3, gold 4, green 5, pink 6 -/

def runOps {K} (s : St K) : List Op → St K
  | [] => s
  | o :: os => runOps (step s o).2 os

def e1 := runOps (St.init 3) [.bput 0 1, .bput 1 2]
def e3 := runOps e1 [.override 0 5 1]
def e5 := runOps e3 [.hide 2 0]
def e6 := runOps e5 [.bput 0 3]
def e8 := runOps e6 [.bput 2 4]
def e10 := runOps e8 [.retether 0 2]
def e11 := runOps e10 [.release 2]
def e13 := runOps e11 [.bdel 1]

theorem example_rows :
    e1.bv = [1, 1, 0] ∧ read e1 0 = .base 1 ∧                                    -- rows 1–2
    read e3 0 = .overridden 5 ∧                                                  -- row 3
    (step e3 (.override 1 6 0)).1 = .tetherMismatch 1 ∧                          -- row 4
    read e5 2 = .notFound ∧                                                      -- row 5
    read e6 0 = .orphaned (some 5) 1 (some 3) 2 ∧ e6.idx = [0] ∧                 -- rows 6–7
    read e8 2 = .orphaned none 0 (some 4) 1 ∧ sameSet e8.idx [0, 2] = true ∧      -- rows 8–9
    read e10 0 = .overridden 5 ∧ e10.idx = [2] ∧                                 -- row 10
    read e11 2 = .base 4 ∧ effectiveKeys e11 = [0, 1, 2] ∧                       -- rows 11–12
    e13.bv.getD 1 0 = 2 ∧ read e13 1 = .notFound ∧ effectiveKeys e13 = [0, 2] := by   -- row 13
  decide +kernel

end Quintessence.Validation.V4.I6
