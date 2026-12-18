/-
V3-I6 (Quantile-Contract Multiset): S-level model of the subject `S_QCM` (standalone).

The multiset is a list of `Int`s and contracts are `(id, n, d, lo, hi)` with `q = n/d`. A
contract is tested in two ways:
* `satD`: directly, by sorting and indexing at `k = ⌈n·m/d⌉`;
* `satC`: by the division-free count test that the template `K_qcm` uses (choice 2).

The two are compared on every state of the example. The admissible-insertion closed form
(choice 5) is compared with brute force over a window of candidates.
-/
namespace Quintessence.Validation.V3.I6M

deriving instance DecidableEq for Except

def ins (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def isort : List Int → List Int
  | [] => []
  | x :: xs => ins x (isort xs)

structure C where
  id : Nat
  n : Nat
  d : Nat
  lo : Int
  hi : Int
deriving DecidableEq, Repr

/-- `k = ⌈n·m/d⌉`. -/
def kIdx (n d m : Nat) : Nat := (n * m + d - 1) / d

def quant (n d : Nat) (X : List Int) : Option Int := (isort X)[kIdx n d X.length - 1]?

def cntLt (X : List Int) (a : Int) : Nat := (X.filter (fun y => decide (y < a))).length
def cntLe (X : List Int) (a : Int) : Nat := (X.filter (fun y => decide (y ≤ a))).length

/-- Direct contract test. -/
def satD (X : List Int) (c : C) : Bool :=
  match quant c.n c.d X with
  | none => X.isEmpty
  | some v => decide (c.lo ≤ v) && decide (v ≤ c.hi)

/-- Division-free count test (choice 2): `#{<lo}·d < n·m ≤ #{≤hi}·d`. -/
def satC (X : List Int) (c : C) : Bool :=
  X.isEmpty || (decide (cntLt X c.lo * c.d < c.n * X.length) && decide (c.n * X.length ≤ cntLe X c.hi * c.d))

def breaches (X : List Int) (cs : List C) : List Nat := (cs.filter (fun c => !satC X c)).map C.id

structure St where
  X : List Int
  cs : List C
  nc : Nat
deriving DecidableEq, Repr

inductive Ret where
  | ok | breach (ids : List Nat) | id (i : Nat) | val (v : Int) | unit
deriving DecidableEq, Repr

abbrev R := Except String (Ret × St)

def gated (S : St) (X' : List Int) : R :=
  let b := breaches X' S.cs
  if b = [] then .ok (.ok, { S with X := X' }) else .ok (.breach b, S)

def insert (S : St) (x : Int) : R := gated S (x :: S.X)
def remove (S : St) (x : Int) : R := if x ∈ S.X then gated S (S.X.erase x) else .error "Absent"
def replace (S : St) (x y : Int) : R := if x ∈ S.X then gated S (y :: S.X.erase x) else .error "Absent"
def sign (S : St) (n d : Nat) (lo hi : Int) : R :=
  if ¬(0 < n ∧ n ≤ d) then .error "BadQuantile"
  else if hi < lo then .error "BadRange"
  else if ¬satC S.X ⟨S.nc, n, d, lo, hi⟩ then .error "Breach"
  else .ok (.id S.nc, { S with cs := S.cs ++ [⟨S.nc, n, d, lo, hi⟩], nc := S.nc + 1 })
def release (S : St) (i : Nat) : R :=
  if S.cs.any (fun c => c.id == i) then .ok (.unit, { S with cs := S.cs.filter (fun c => c.id != i) })
  else .error "Unknown"
def quantile (S : St) (n d : Nat) : R :=
  match quant n d S.X with
  | some v => .ok (.val v, S)
  | none => .error "Empty"

def st : R → St
  | .ok (_, S) => S
  | .error _ => ⟨[], [], 0⟩
def ret : R → Option Ret
  | .ok (r, _) => some r
  | .error _ => none

/-! ### Admissible insertion: closed form (choice 5) -/

/-- Per contract with `M = n(m+1)`, `L = #{<lo}`, `U = #{≤hi}`:
(feasible, has lower `lo`, has upper `hi`). -/
def info (X : List Int) (c : C) : Bool × Bool × Bool :=
  let M := c.n * (X.length + 1)
  let L := cntLt X c.lo
  let U := cntLe X c.hi
  (decide (L * c.d < M) && decide (M ≤ (U + 1) * c.d), decide (M ≤ (L + 1) * c.d), decide (U * c.d < M))

/-- `x` lies in contract `c`'s admissible interval. -/
def inAdm (X : List Int) (c : C) (x : Int) : Bool :=
  let (f, hl, hu) := info X c
  f && (!hl || decide (c.lo ≤ x)) && (!hu || decide (x ≤ c.hi))

/-- Brute force: `insert(x)` would succeed. -/
def insOk (S : St) (x : Int) : Bool := breaches (x :: S.X) S.cs = []

def window : List Int := (List.range 71).map (fun i : Nat => (i : Int) - 5)

/-- The closed form agrees with brute force on every `x ∈ [−5, 65]`. -/
def closedAgrees (S : St) : Bool := window.all (fun x => insOk S x == S.cs.all (fun c => inAdm S.X c x))

/-- Direct and count tests agree for every contract. -/
def testsAgree (S : St) : Bool := S.cs.all (fun c => satD S.X c == satC S.X c)

/-- `admissible_insert()` as (empty?, finite lower ends, finite upper ends); ends are stored
bounds that are themselves admissible (as in the template). -/
def admIns (S : St) : Bool × List Int × List Int :=
  let lows := (S.cs.filter (fun c => (info S.X c).2.1)).map C.lo
  let ups := (S.cs.filter (fun c => (info S.X c).2.2)).map C.hi
  let adm x := S.cs.all (fun c => inAdm S.X c x)
  let lo := lows.filter (fun l => adm l && lows.all (fun l' => decide (l' ≤ l)))
  let hi := ups.filter (fun h => adm h && ups.all (fun h' => decide (h ≤ h')))
  let feasible := S.cs.all (fun c => (info S.X c).1)
  let nonEmpty := feasible && (lo ≠ [] || hi ≠ [] || (lows = [] && ups = []))
  (!nonEmpty, lo.eraseDups, hi.eraseDups)

def admRem (S : St) : List Int := (S.X.eraseDups.filter (fun x => breaches (S.X.erase x) S.cs = []))

def deadlock (S : St) : Bool := (admIns S).1 && admRem S = []

/-! ### The example run -/

def s0 : St := ⟨[], [], 0⟩
def u3 : St := st (insert (st (insert (st (insert s0 10)) 20)) 30)
def w : St := st (sign (st (sign u3 1 2 20 20)) 1 3 10 10)

theorem ex_sign : ret (sign u3 1 2 20 20) = some (.id 0) ∧ ret (sign (st (sign u3 1 2 20 20)) 1 3 10 10) = some (.id 1) := by
  decide +kernel

/-- PO3's trace: `insert(40) = Breach([1])` and `remove(30) = Breach([0])`, state unchanged;
`replace(30, 40)` succeeds. -/
theorem ex_ins40 : insert w 40 = .ok (.breach [1], w) := by decide +kernel
theorem ex_rem30 : remove w 30 = .ok (.breach [0], w) := by decide +kernel

def w1 : St := st (replace w 30 40)
theorem ex_rep : ret (replace w 30 40) = some .ok ∧ isort w1.X = [10, 20, 40] := by decide +kernel

/-- On `{10, 20, 40}`: `admissible_insert() = ∅`, `admissible_remove() = ∅`, deadlock,
`quantile(1/2) = 20`, size 3. -/
theorem ex_deadlock : admIns w1 = (true, [], []) ∧ admRem w1 = [] ∧ deadlock w1 = true ∧
    ret (quantile w1 1 2) = some (.val 20) ∧ w1.X.length = 3 := by decide +kernel

def w2 : St := st (replace w1 40 50)
def w3 : St := st (release w2 1)
theorem ex_rest : ret (replace w1 40 50) = some .ok ∧ isort w2.X = [10, 20, 50] ∧
    ret (release w2 1) = some .unit ∧ ret (insert w3 25) = some .ok ∧
    sign w3 0 1 1 2 = .error "BadQuantile" := by decide +kernel

/-- After `release(1)`: `admissible_insert() = [20, +∞)`. -/
theorem ex_adm_after_release : admIns w3 = (false, [20], []) := by decide +kernel

/-- The closing note: with c0 and c1 signed on `∅`, `insert(10)` breaks c0 only. -/
def e1 : St := st (sign (st (sign s0 1 2 20 20)) 1 3 10 10)
theorem ex_note : ret (insert e1 10) = some (.breach [0]) := by decide +kernel

/-- Other failures. -/
theorem ex_fails : remove w1 99 = .error "Absent" ∧ release w1 7 = .error "Unknown" ∧
    sign w1 1 2 5 4 = .error "BadRange" ∧ quantile s0 1 2 = .error "Empty" ∧
    sign w1 1 2 30 40 = .error "Breach" := by decide +kernel

/-- The count test (choice 2) agrees with the direct sorted-index test, and the closed form of
choice 5 agrees with brute force on `[−5, 65]`, on every contract-bearing state of the run. -/
theorem ex_tests : testsAgree w ∧ testsAgree w1 ∧ testsAgree w2 ∧ testsAgree w3 ∧
    testsAgree (st (insert w3 25)) := by decide +kernel
theorem ex_closed : closedAgrees w ∧ closedAgrees w1 ∧ closedAgrees w2 ∧ closedAgrees w3 ∧
    closedAgrees e1 := by decide +kernel

end Quintessence.Validation.V3.I6M

#print axioms Quintessence.Validation.V3.I6M.ex_ins40
#print axioms Quintessence.Validation.V3.I6M.ex_closed
