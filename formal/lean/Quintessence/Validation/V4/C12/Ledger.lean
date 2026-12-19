/-!
# V4-C12: numeric(7,2) and timestamptz ledger, S-level semantics (reference model)

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.
No floating point: amounts are `Int` cents; rates are `(mantissa, scale)` pairs, kept as given
(so the display scale is retained); instants are `Int` seconds since 1970-01-01 00:00 UTC (the
example needs no sub-second precision); intervals are `(months, days, seconds)`.

Machine-checked (`decide`):
* `rounding`: ties away from zero, overflow detected **after** rounding (99999.995 → 100000.00
  → overflow), negative ties (−10.005 → −10.01).
* `denver_doc`: the documented Denver example, `'2005-04-02 12:00:00-07' + '1 day'` =
  `2005-04-03 12:00:00-06` and `+ '24 hours'` = `2005-04-03 13:00:00-06`; and March 31 +
  1 month = April 30 (end-of-month clamping).
* `example_run`: steps 1–8 of the challenge's example (inserts with their errors, shifts,
  scaling with `NaNRate`, retained rate scales and numeric equality, both orderings, daily
  totals in Denver and in UTC, `orderByDue` unchanged by the zone).
-/

namespace Quintessence.Validation.V4.C12

/-! ## Decimal arithmetic -/

def pow10 : Nat → Int
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- Round the non-negative `m · 10^(−s)` to scale 2, ties away from zero (magnitude). -/
def roundMag (m : Nat) (s : Nat) : Nat :=
  if s ≤ 2 then m * (pow10 (2 - s)).toNat
  else
    let p := (pow10 (s - 2)).toNat
    let q := m / p
    let r := m % p
    if 2 * r ≥ p then q + 1 else q

/-- A decimal literal: sign, magnitude mantissa, scale; or a special value. -/
inductive Lit where
  | num (neg : Bool) (m : Nat) (s : Nat)
  | nan | posInf | negInf
  deriving DecidableEq, Repr

/-- A numeric(7,2) amount: cents, or NaN. -/
inductive Amt where
  | cents (c : Int) | nan
  deriving DecidableEq, Repr

/-- Coerce to numeric(7,2): `none` = NumericFieldOverflow. -/
def toAmt : Lit → Option Amt
  | .num neg m s =>
    let r := roundMag m s
    if r > 9999999 then none else some (.cents (if neg then -(r : Int) else r))
  | .nan => some .nan
  | _ => none

theorem rounding :
    toAmt (.num false 10005 3) = some (.cents 1001) ∧
    toAmt (.num true 10005 3) = some (.cents (-1001)) ∧
    toAmt (.num false 9999999 2) = some (.cents 9999999) ∧
    toAmt (.num false 99999995 3) = none ∧                 -- rounds to 100000.00: overflow
    toAmt (.num false 99999994 3) = some (.cents 9999999) ∧
    toAmt .posInf = none ∧
    toAmt (.num false 10004 3) = some (.cents 1000) := by decide

/-! ## Rates: retained scale, numeric equality, total order with NaN maximal -/

inductive Rate where
  | num (neg : Bool) (m : Nat) (s : Nat) | nan | posInf | negInf
  deriving DecidableEq, Repr

def Rate.val (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else m

/-- Order key class: −∞ < finite < +∞ < NaN. -/
def Rate.cls : Rate → Nat
  | .negInf => 0 | .num .. => 1 | .posInf => 2 | .nan => 3

/-- `a < b` in numeric order (NaN maximal and equal to itself). Finite values are compared by
cross-multiplication with powers of ten, never by conversion to a float. -/
def Rate.lt (a b : Rate) : Bool :=
  match a, b with
  | .num n1 m1 s1, .num n2 m2 s2 => Rate.val n1 m1 * pow10 s2 < Rate.val n2 m2 * pow10 s1
  | a, b => a.cls < b.cls

def Rate.eq (a b : Rate) : Bool := !(Rate.lt a b) && !(Rate.lt b a)

/-- `scale`: amount · rate coerced to numeric(7,2). `inl` = error label, `inr` = new amount. -/
inductive Err where
  | overflow | nanRate | notFound | unique
  deriving DecidableEq, Repr

def scaleAmt (a : Amt) (r : Rate) : Except Err Amt :=
  match r, a with
  | .nan, _ => .error .nanRate                       -- challenge guard
  | _, .nan => .ok .nan
  | .posInf, .cents 0 => .ok .nan                    -- 0 · ∞ = NaN (PostgreSQL)
  | .negInf, .cents 0 => .ok .nan
  | .posInf, _ => .error .overflow                    -- infinite product
  | .negInf, _ => .error .overflow
  | .num neg m s, .cents c =>
    let neg' := (decide (c < 0)) != neg
    match toAmt (.num neg' (c.natAbs * m) (s + 2)) with
    | some x => .ok x
    | none => .error .overflow

/-! ## Calendar (proleptic Gregorian; Hinnant's days_from_civil / civil_from_days) -/

def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def civilFromDays (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

def leap (y : Int) : Bool := (y % 4 = 0 && y % 100 ≠ 0) || y % 400 = 0
def monthLen (y m : Int) : Int :=
  if m = 2 then (if leap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Local wall time as (y, mo, d, secOfDay). -/
structure Local where
  y : Int
  mo : Int
  d : Int
  sec : Int
  deriving DecidableEq, Repr

def localToEpoch (l : Local) : Int := daysFromCivil l.y l.mo l.d * 86400 + l.sec
def epochToLocal (t : Int) : Local :=
  let days := t / 86400
  let (y, mo, d) := civilFromDays days
  ⟨y, mo, d, t - days * 86400⟩

/-! ## Zones: transition lists (from the cited documentation for America/Denver, 2005) -/

/-- A zone: list of `(utcStart, offsetSeconds)`, ascending; the first entry applies before
everything. -/
abbrev Zone := List (Int × Int)

def denver : Zone :=
  [(0, -7 * 3600),
   (localToEpoch ⟨2005, 4, 3, 9 * 3600⟩, -6 * 3600),     -- 02:00 MST = 09:00 UTC
   (localToEpoch ⟨2005, 10, 30, 8 * 3600⟩, -7 * 3600)]   -- 02:00 MDT = 08:00 UTC
def utc : Zone := [(0, 0)]

def offsetAt (z : Zone) (t : Int) : Int :=
  z.foldl (fun o p => if p.1 ≤ t then p.2 else o) ((z.headD (0, 0)).2)

/-- Local wall time → instant. Nonexistent and ambiguous times are not exercised (abstracted);
the first candidate offset whose segment contains the result is used. -/
def localToUTC (z : Zone) (l : Local) : Int :=
  let w := localToEpoch l
  match z.find? (fun p => offsetAt z (w - p.2) = p.2) with
  | some p => w - p.2
  | none => w

def toLocal (z : Zone) (t : Int) : Local := epochToLocal (t + offsetAt z t)

/-! ## Intervals: months, then days (local time kept), then seconds literally -/

structure Interval where
  months : Int
  days : Int
  secs : Int

def addMonths (l : Local) (k : Int) : Local :=
  let t := l.y * 12 + (l.mo - 1) + k
  let y := t / 12
  let mo := t % 12 + 1
  let d := if l.d > monthLen y mo then monthLen y mo else l.d
  ⟨y, mo, d, l.sec⟩

def addDays (l : Local) (k : Int) : Local :=
  let (y, mo, d) := civilFromDays (daysFromCivil l.y l.mo l.d + k)
  ⟨y, mo, d, l.sec⟩

def addInterval (z : Zone) (t : Int) (iv : Interval) : Int :=
  let l := toLocal z t
  let l := addMonths l iv.months
  let l := addDays l iv.days
  localToUTC z l + iv.secs

/-- Parse `'Y-M-D h:m:s±hh'` given as a structure (lexing abstracted). -/
def withOffset (l : Local) (offH : Int) : Int := localToEpoch l - offH * 3600

/-- Rendering in a zone: local wall time and the offset in hours. -/
def render (z : Zone) (t : Int) : Local × Int := (toLocal z t, offsetAt z t / 3600)

set_option maxRecDepth 100000 in
theorem denver_doc :
    let t := withOffset ⟨2005, 4, 2, 12 * 3600⟩ (-7)
    render denver (addInterval denver t ⟨0, 1, 0⟩) = (⟨2005, 4, 3, 12 * 3600⟩, -6) ∧
    render denver (addInterval denver t ⟨0, 0, 86400⟩) = (⟨2005, 4, 3, 13 * 3600⟩, -6) ∧
    addMonths ⟨2005, 3, 31, 0⟩ 1 = ⟨2005, 4, 30, 0⟩ := by decide

/-! ## The ledger -/

structure Row where
  id : Nat
  due : Int
  amt : Amt
  rate : Rate
  deriving DecidableEq, Repr

abbrev Ledger := List Row

def find (L : Ledger) (i : Nat) : Option Row := L.find? (fun r => r.id = i)

def insert (L : Ledger) (i : Nat) (due : Int) (a : Lit) (r : Rate) : Except Err Ledger :=
  if (find L i).isSome then .error .unique
  else match toAmt a with
    | none => .error .overflow
    | some x => .ok (L ++ [⟨i, due, x, r⟩])

def updRow (L : Ledger) (i : Nat) (f : Row → Row) : Ledger :=
  L.map fun r => if r.id = i then f r else r

def shift (z : Zone) (L : Ledger) (i : Nat) (iv : Interval) : Except Err Ledger :=
  match find L i with
  | none => .error .notFound
  | some _ => .ok (updRow L i fun r => { r with due := addInterval z r.due iv })

def scale (L : Ledger) (i : Nat) : Except Err Ledger :=
  match find L i with
  | none => .error .notFound
  | some r => match scaleAmt r.amt r.rate with
    | .error e => .error e
    | .ok x => .ok (updRow L i fun r => { r with amt := x })

/-- Insertion sort by a strict order (stable). -/
def insBy (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insBy lt x ys
def sortBy (lt : α → α → Bool) (l : List α) : List α := l.foldl (fun acc x => insBy lt x acc) []

/-- Ties broken by id (the challenge leaves them unspecified). -/
def orderByRate (L : Ledger) : List Nat :=
  (sortBy (fun a b => Rate.lt a.rate b.rate || (Rate.eq a.rate b.rate && a.id < b.id)) L).map Row.id
def orderByDue (L : Ledger) : List Nat :=
  (sortBy (fun a b => a.due < b.due || (a.due = b.due && a.id < b.id)) L).map Row.id

/-- Daily totals: (local date, sum of cents). A NaN amount would make its day's sum NaN; the
example has none, and this model does not track it. -/
def dailyTotals (z : Zone) (L : Ledger) : List ((Int × Int × Int) × Int) :=
  let key (r : Row) : Int × Int × Int := let l := toLocal z r.due; (l.y, l.mo, l.d)
  let keys := L.foldl (fun acc r => if acc.contains (key r) then acc else acc ++ [key r]) []
  let ks := sortBy (fun a b => decide (daysFromCivil a.1 a.2.1 a.2.2 < daysFromCivil b.1 b.2.1 b.2.2)) keys
  ks.map fun k => (k, (L.filter (fun r => key r = k)).foldl
    (fun s r => match r.amt with | .cents c => s + c | .nan => s) 0)

def getOk (e : Except Err Ledger) (d : Ledger) : Ledger :=
  match e with | .ok x => x | .error _ => d

def isErr (e : Except Err Ledger) (x : Err) : Bool :=
  match e with | .error y => y == x | .ok _ => false

/-! ## The example run (TimeZone = America/Denver) -/

def L1 : Ledger :=
  let a := getOk (insert [] 1 (withOffset ⟨2005, 4, 2, 12 * 3600⟩ (-7)) (.num false 10005 3) (.num false 15 1)) []
  let b := getOk (insert a 2 (withOffset ⟨2005, 4, 2, 12 * 3600⟩ (-7)) (.num true 10005 3) .nan) a
  let c := getOk (insert b 3 (withOffset ⟨2005, 3, 31, 9 * 3600⟩ (-7)) (.num false 9999999 2) (.num false 100 2)) b
  getOk (insert c 4 (withOffset ⟨2005, 4, 3, 23 * 3600 + 30 * 60⟩ (-6)) (.num false 100 2) (.num false 2 0)) c

def L2 : Ledger :=
  let a := getOk (shift denver L1 1 ⟨0, 1, 0⟩) L1
  let b := getOk (shift denver a 2 ⟨0, 0, 86400⟩) a
  getOk (shift denver b 3 ⟨1, 0, 0⟩) b

def L3 : Ledger :=
  let a := getOk (scale L2 1) L2
  getOk (scale a 3) a

def dueOf (L : Ledger) (i : Nat) : Int := ((find L i).map Row.due).getD 0
def amtOf (L : Ledger) (i : Nat) : Option Amt := (find L i).map Row.amt
def rateOf (L : Ledger) (i : Nat) : Option Rate := (find L i).map Row.rate

set_option maxRecDepth 100000 in
theorem example_run :
    -- 1. inserts
    amtOf L1 1 = some (.cents 1001) ∧ amtOf L1 2 = some (.cents (-1001)) ∧
    isErr (insert L1 5 (withOffset ⟨2005, 4, 1, 0⟩ (-7)) (.num false 99999995 3) (.num false 1 0)) .overflow ∧
    isErr (insert L1 5 (withOffset ⟨2005, 4, 1, 0⟩ (-7)) .posInf (.num false 1 0)) .overflow ∧
    isErr (insert L1 1 0 (.num false 1 0) (.num false 1 0)) .unique ∧
    L1.length = 4 ∧
    -- 2. shifts, rendered in Denver
    render denver (dueOf L2 1) = (⟨2005, 4, 3, 12 * 3600⟩, -6) ∧
    render denver (dueOf L2 2) = (⟨2005, 4, 3, 13 * 3600⟩, -6) ∧
    render denver (dueOf L2 3) = (⟨2005, 4, 30, 9 * 3600⟩, -6) ∧
    -- 3. scaling
    amtOf L3 1 = some (.cents 1502) ∧ amtOf L3 3 = some (.cents 9999999) ∧
    isErr (scale L3 2) .nanRate ∧
    -- 4. rates keep their scale; numeric equality ignores it
    rateOf L3 3 = some (.num false 100 2) ∧ rateOf L3 4 = some (.num false 2 0) ∧
    Rate.eq (.num false 100 2) (.num false 1 0) = true ∧
    -- 5, 6. orderings
    orderByRate L3 = [3, 1, 4, 2] ∧ orderByDue L3 = [1, 2, 4, 3] ∧
    render utc (dueOf L3 1) = (⟨2005, 4, 3, 18 * 3600⟩, 0) ∧
    render utc (dueOf L3 2) = (⟨2005, 4, 3, 19 * 3600⟩, 0) ∧
    render utc (dueOf L3 4) = (⟨2005, 4, 4, 5 * 3600 + 30 * 60⟩, 0) ∧
    render utc (dueOf L3 3) = (⟨2005, 4, 30, 15 * 3600⟩, 0) ∧
    -- 7. daily totals in Denver
    dailyTotals denver L3 = [((2005, 4, 3), 601), ((2005, 4, 30), 9999999)] ∧
    -- 8. in UTC; the stored instants (hence orderByDue) do not depend on the zone
    dailyTotals utc L3 = [((2005, 4, 3), 501), ((2005, 4, 4), 100), ((2005, 4, 30), 9999999)] := by
  decide

/-- Rate order is total and consistent with numeric equality on the example's rates and
the specials (obligation 4, on a finite sample). -/
def sample : List Rate :=
  [.num false 100 2, .num false 1 0, .num false 15 1, .num false 2 0, .num true 3 1, .nan,
   .posInf, .negInf, .num false 0 0, .num true 0 3]

theorem rate_order_sample :
    sample.all (fun a => sample.all (fun b =>
      -- trichotomy: exactly one of a < b, b < a, a = b
      ((Rate.lt a b && !Rate.lt b a && !Rate.eq a b) ||
       (Rate.lt b a && !Rate.lt a b && !Rate.eq a b) ||
       (Rate.eq a b && !Rate.lt a b && !Rate.lt b a)) &&
      sample.all (fun c => !(Rate.lt a b && Rate.lt b c) || Rate.lt a c))) = true := by decide

#print axioms rounding
#print axioms denver_doc
#print axioms example_run
#print axioms rate_order_sample

end Quintessence.Validation.V4.C12
