/-!
# Real-structure test R-1 (TPC-C): S-level model of `SPEC.md`

Status: standalone; imports nothing from the C-5 machine. This is the FS-13 subject `S_TPCC` of
`validation/real-structures/relational-tpcc/SPEC.md`, executable, with `D_MAX = 2` (the tiny
instance). Template-level claims (A0–A6) are **not** here; see `RESULT.md`.

Representation (SPEC §1): strings are byte lists (`List Nat`), money and dates are `Int`, a
nullable column is an `Option`, HISTORY is a list read as a multiset (two states are the same iff
the history lists are permutations; the example compares them literally, in the order produced).

* §1 Rows, states, failure labels.
* §2 Domain constraints, checks, keys, foreign keys, N1, consistency conditions CC1–CC12.
* §3 New-Order, Payment, Delivery; §4 observers; §5 `dml` (generic batch).
* §6 General theorems: Payment preserves CC8, CC9, CC10 and CC12 in **every** state;
  every successful `dml` ends in a state passing its final constraint checks.
* §7 The example run of SPEC §10 (13 steps), by `decide +kernel`: every return, every failure
  label, the invariant on every state, the CC11 counterexample, and the final state.
-/

namespace Quintessence.Validation.Real.TPCC

abbrev Str := List Nat

/-! ## 1. Rows, states, labels -/

structure WRow where
  w : Nat
  name : Str
  tax : Int
  ytd : Int
deriving DecidableEq

structure DRow where
  w : Nat
  d : Nat
  name : Str
  tax : Int
  ytd : Int
  next : Nat
deriving DecidableEq

structure CRow where
  w : Nat
  d : Nat
  c : Nat
  first : Str
  last : Str
  credit : Str
  disc : Int
  bal : Int
  ytdp : Int
  pcnt : Nat
  dcnt : Nat
  data : Str
deriving DecidableEq

structure HRow where
  cref : Option (Nat × Nat × Nat)
  hd : Nat
  hw : Nat
  date : Int
  amt : Int
  data : Str
deriving DecidableEq

structure NORow where
  w : Nat
  d : Nat
  o : Nat
deriving DecidableEq

structure ORow where
  w : Nat
  d : Nat
  o : Nat
  c : Nat
  entry : Int
  carrier : Option Nat
  olcnt : Nat
  allLocal : Nat
deriving DecidableEq

structure OLRow where
  w : Nat
  d : Nat
  o : Nat
  n : Nat
  i : Nat
  sw : Nat
  deliv : Option Int
  qty : Nat
  amt : Int
  info : Str
deriving DecidableEq

structure IRow where
  i : Nat
  name : Str
  price : Int
  data : Str
deriving DecidableEq

structure SRow where
  w : Nat
  i : Nat
  qty : Int
  ytd : Nat
  ocnt : Nat
  rcnt : Nat
  data : Str
deriving DecidableEq

structure SDRow where
  w : Nat
  i : Nat
  d : Nat
  info : Str
deriving DecidableEq

structure DB where
  wh : List WRow
  di : List DRow
  cu : List CRow
  hi : List HRow
  no : List NORow
  od : List ORow
  ol : List OLRow
  it : List IRow
  st : List SRow
  sd : List SDRow
deriving DecidableEq

inductive Tbl
  | wh | di | cu | hi | no | od | ol | it | st | sd
deriving DecidableEq

/-- SPEC §5 failure labels. `consistency 0` is N1; `consistency k` is CCk. -/
inductive Fail
  | notFound (t : Tbl)
  | itemNotFound
  | domain (t : Tbl) (col : Nat)
  | check (t : Tbl) (k : Nat)
  | pk (t : Tbl)
  | unique
  | fk (n : Nat)
  | restrict (n : Nat)
  | consistency (n : Nat)
  | badBatch
deriving DecidableEq

/-- `D_MAX` of the tiny instance. -/
def DMAX : Nat := 2

def firstFail : List (Bool × Fail) → Option Fail
  | [] => none
  | (true, f) :: _ => some f
  | (false, _) :: r => firstFail r

/-- Run `k` only if no failure in `l` fires; otherwise fail with the first one. -/
def gate {β : Type} (l : List (Bool × Fail)) (k : Unit → Except Fail β) : Except Fail β :=
  match firstFail l with
  | some f => .error f
  | none => k ()

theorem gate_ok {β : Type} {l : List (Bool × Fail)} {k : Unit → Except Fail β} {x : β}
    (h : gate l k = .ok x) : firstFail l = none ∧ k () = .ok x := by
  unfold gate at h
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

def sumBy {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumBy f xs

theorem sumBy_append {α : Type} (f : α → Int) (a b : List α) :
    sumBy f (a ++ b) = sumBy f a + sumBy f b := by
  induction a with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy, ih]; omega

def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => decide (y = x))) && nodupB xs

def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n

/-! ### Strings -/

def isPre : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPre as bs

def containsS (pat : Str) : Str → Bool
  | [] => isPre pat []
  | x :: xs => isPre pat (x :: xs) || containsS pat xs

def strLt : Str → Str → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then strLt as bs else false

def digitsAux : Nat → Nat → Str
  | 0, _ => []
  | f + 1, n => if n < 10 then [48 + n] else digitsAux f (n / 10) ++ [48 + n % 10]

/-- `dec(n)` of SPEC §5. -/
def decS (n : Nat) : Str := digitsAux 20 n

def sORIG : Str := [79, 82, 73, 71, 73, 78, 65, 76]
def sGC : Str := [71, 67]
def sBC : Str := [66, 67]
def sB : Str := [66]
def sG : Str := [71]
def sp1 : Str := [32]
def sp4 : Str := [32, 32, 32, 32]

/-! ### Keys -/

class Keyed (α : Type) where
  key : α → List Nat

instance : Keyed WRow := ⟨fun r => [r.w]⟩
instance : Keyed DRow := ⟨fun r => [r.w, r.d]⟩
instance : Keyed CRow := ⟨fun r => [r.w, r.d, r.c]⟩
instance : Keyed NORow := ⟨fun r => [r.w, r.d, r.o]⟩
instance : Keyed ORow := ⟨fun r => [r.w, r.d, r.o]⟩
instance : Keyed OLRow := ⟨fun r => [r.w, r.d, r.o, r.n]⟩
instance : Keyed IRow := ⟨fun r => [r.i]⟩
instance : Keyed SRow := ⟨fun r => [r.w, r.i]⟩
instance : Keyed SDRow := ⟨fun r => [r.w, r.i, r.d]⟩

def hasKey {α : Type} [Keyed α] (rows : List α) (k : List Nat) : Bool :=
  rows.any (fun r => decide (Keyed.key r = k))

def pkOK {α : Type} [Keyed α] (rows : List α) : Bool := nodupB (rows.map Keyed.key)

/-! ## 2. Constraints -/

def M12 : Nat := 999999999999
def M7 : Nat := 10000000

def absLe (x : Int) (b : Nat) : Bool := decide (-(b : Int) ≤ x ∧ x ≤ (b : Int))
def inR (x lo hi : Nat) : Bool := decide (lo ≤ x ∧ x ≤ hi)
def lenLe (s : Str) (n : Nat) : Bool := decide (s.length ≤ n)

/-! Domain constraints (SPEC §4.1), one Bool per column in SPEC §3's column order;
`true` = satisfied. -/

def domW (r : WRow) : List Bool :=
  [decide (1 ≤ r.w), lenLe r.name 10, absLe r.tax 9999, absLe r.ytd M12]
def domD (r : DRow) : List Bool :=
  [decide (1 ≤ r.w), inR r.d 1 20, lenLe r.name 10, absLe r.tax 9999, absLe r.ytd M12,
   inR r.next 1 M7]
def domC (r : CRow) : List Bool :=
  [decide (1 ≤ r.w), inR r.d 1 20, inR r.c 1 96000, lenLe r.first 16, lenLe r.last 16,
   lenLe r.credit 2, absLe r.disc 9999, absLe r.bal M12, absLe r.ytdp M12,
   decide (r.pcnt ≤ 9999), decide (r.dcnt ≤ 9999), lenLe r.data 500]
def domH (r : HRow) : List Bool :=
  let (a, b, c) := r.cref.getD (1, 1, 1)
  [decide (1 ≤ a), inR b 1 20, inR c 1 96000, inR r.hd 1 20, decide (1 ≤ r.hw), true,
   absLe r.amt 999999, lenLe r.data 24]
def domNO (r : NORow) : List Bool := [decide (1 ≤ r.w), inR r.d 1 20, inR r.o 1 M7]
def domO (r : ORow) : List Bool :=
  [decide (1 ≤ r.w), inR r.d 1 20, inR r.o 1 M7, inR r.c 1 96000, true,
   (match r.carrier with | none => true | some x => inR x 1 10),
   decide (r.olcnt ≤ 99), decide (r.allLocal ≤ 9)]
def domOL (r : OLRow) : List Bool :=
  [decide (1 ≤ r.w), inR r.d 1 20, inR r.o 1 M7, inR r.n 1 15, inR r.i 1 200000,
   decide (1 ≤ r.sw), true, decide (r.qty ≤ 99), absLe r.amt 999999, lenLe r.info 24]
def domI (r : IRow) : List Bool :=
  [inR r.i 1 200000, lenLe r.name 24, decide (0 ≤ r.price ∧ r.price ≤ 99999), lenLe r.data 50]
def domS (r : SRow) : List Bool :=
  [decide (1 ≤ r.w), inR r.i 1 200000, absLe r.qty 9999, decide (r.ytd ≤ 99999999),
   decide (r.ocnt ≤ 9999), decide (r.rcnt ≤ 9999), lenLe r.data 50]
def domSD (r : SDRow) : List Bool :=
  [decide (1 ≤ r.w), inR r.i 1 200000, inR r.d 1 DMAX, lenLe r.info 24]

/-- `(table, number of columns, per-row satisfied flags)` → the first violated column, by
SPEC's convention: column order within a table (rows form a set, so row order is irrelevant). -/
def domFails (t : Tbl) (n : Nat) (vs : List (List Bool)) : List (Bool × Fail) :=
  (List.range n).map fun col => (vs.any (fun v => !(v.getD col true)), Fail.domain t col)

/-! Checks K1–K11 (SPEC §4.4): `(k, satisfied)` per row. -/

def chkW (r : WRow) : List (Nat × Bool) := [(2, decide (0 ≤ r.tax ∧ r.tax ≤ 2000))]
def chkD (r : DRow) : List (Nat × Bool) :=
  [(2, decide (0 ≤ r.tax ∧ r.tax ≤ 2000)), (10, inR r.d 1 DMAX)]
def chkC (r : CRow) : List (Nat × Bool) :=
  [(1, decide (r.credit = sGC) || decide (r.credit = sBC)),
   (3, decide (0 ≤ r.disc ∧ r.disc ≤ 5000))]
def chkH (r : HRow) : List (Nat × Bool) := [(9, decide (100 ≤ r.amt ∧ r.amt ≤ 500000))]
def chkO (r : ORow) : List (Nat × Bool) :=
  [(5, inR r.olcnt 1 15),
   (6, match r.carrier with | none => true | some x => inR x 1 10),
   (7, decide (r.allLocal ≤ 1))]
def chkOL (r : OLRow) : List (Nat × Bool) := [(4, inR r.qty 1 10), (11, decide (0 ≤ r.amt))]
def chkI (r : IRow) : List (Nat × Bool) := [(11, decide (0 ≤ r.price))]
def chkS (r : SRow) : List (Nat × Bool) := [(8, decide (10 ≤ r.qty ∧ r.qty ≤ 100))]

def kIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

def chkFails (t : Tbl) (vs : List (List (Nat × Bool))) : List (Bool × Fail) :=
  kIds.map fun k =>
    (vs.any (fun v => v.any (fun p => decide (p.1 = k) && !p.2)), Fail.check t k)

/-- Rows to check, per table. -/
structure Rows where
  wh : List WRow := []
  di : List DRow := []
  cu : List CRow := []
  hi : List HRow := []
  no : List NORow := []
  od : List ORow := []
  ol : List OLRow := []
  it : List IRow := []
  st : List SRow := []
  sd : List SDRow := []

def Rows.ofDB (s : DB) : Rows :=
  ⟨s.wh, s.di, s.cu, s.hi, s.no, s.od, s.ol, s.it, s.st, s.sd⟩

/-- Domain violations first (table order, then column order), then checks (table order, then
K id). This is SPEC §5.6 phase 2's order, also used for the transactions (RESULT §8, SPEC
ambiguity E-2). -/
def rowFails (r : Rows) : List (Bool × Fail) :=
  domFails .wh 4 (r.wh.map domW) ++ domFails .di 6 (r.di.map domD) ++
  domFails .cu 12 (r.cu.map domC) ++ domFails .hi 8 (r.hi.map domH) ++
  domFails .no 3 (r.no.map domNO) ++ domFails .od 8 (r.od.map domO) ++
  domFails .ol 10 (r.ol.map domOL) ++ domFails .it 4 (r.it.map domI) ++
  domFails .st 7 (r.st.map domS) ++ domFails .sd 4 (r.sd.map domSD) ++
  chkFails .wh (r.wh.map chkW) ++ chkFails .di (r.di.map chkD) ++
  chkFails .cu (r.cu.map chkC) ++ chkFails .hi (r.hi.map chkH) ++
  chkFails .od (r.od.map chkO) ++ chkFails .ol (r.ol.map chkOL) ++
  chkFails .it (r.it.map chkI) ++ chkFails .st (r.st.map chkS)

/-! Foreign keys FK1–FK11 (SPEC §4.3): `true` = satisfied. -/

def fkList (s : DB) : List (Nat × Bool) :=
  [(1, s.di.all fun r => hasKey s.wh [r.w]),
   (2, s.cu.all fun r => hasKey s.di [r.w, r.d]),
   (3, s.hi.all fun r => match r.cref with
      | none => true
      | some (a, b, c) => hasKey s.cu [a, b, c]),
   (4, s.hi.all fun r => hasKey s.di [r.hw, r.hd]),
   (5, s.no.all fun r => hasKey s.od [r.w, r.d, r.o]),
   (6, s.od.all fun r => hasKey s.cu [r.w, r.d, r.c]),
   (7, s.ol.all fun r => hasKey s.od [r.w, r.d, r.o]),
   (8, s.ol.all fun r => hasKey s.st [r.sw, r.i]),
   (9, s.st.all fun r => hasKey s.wh [r.w]),
   (10, s.st.all fun r => hasKey s.it [r.i]),
   (11, s.sd.all fun r => hasKey s.st [r.w, r.i])]

def pkList (s : DB) : List (Tbl × Bool) :=
  [(.wh, pkOK s.wh), (.di, pkOK s.di), (.cu, pkOK s.cu), (.no, pkOK s.no), (.od, pkOK s.od),
   (.ol, pkOK s.ol), (.it, pkOK s.it), (.st, pkOK s.st), (.sd, pkOK s.sd)]

def u1OK (s : DB) : Bool := nodupB (s.di.map fun r => (r.w, r.name))

def n1OK (s : DB) : Bool :=
  s.st.all fun r => (List.range DMAX).all fun k =>
    decide ((s.sd.filter fun x => decide (x.w = r.w ∧ x.i = r.i ∧ x.d = k + 1)).length = 1)

/-! Consistency conditions (SPEC §4.4). -/

def maxN : List Nat → Nat := List.foldl max 0

def minN : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl min x

def ordersOf (s : DB) (w d : Nat) : List ORow := s.od.filter fun o => decide (o.w = w ∧ o.d = d)
def nosOf (s : DB) (w d : Nat) : List NORow := s.no.filter fun o => decide (o.w = w ∧ o.d = d)
def linesOf (s : DB) (w d o : Nat) : List OLRow :=
  s.ol.filter fun l => decide (l.w = w ∧ l.d = d ∧ l.o = o)

/-- Σ OL.amount over delivered lines of customer `(w,d,c)`'s orders (CC10, CC12). -/
def delivSum (od : List ORow) (ol : List OLRow) (w d c : Nat) : Int :=
  sumBy (·.amt) (ol.filter fun l => l.deliv.isSome &&
    od.any fun o => decide (o.w = w ∧ o.d = d ∧ o.c = c ∧ l.w = w ∧ l.d = d ∧ l.o = o.o))

def histSumC (hi : List HRow) (w d c : Nat) : Int :=
  sumBy (·.amt) (hi.filter fun h => decide (h.cref = some (w, d, c)))

def cc1 (s : DB) : Bool :=
  s.wh.all fun r => decide (r.ytd = sumBy (·.ytd) (s.di.filter fun x => decide (x.w = r.w)))
def cc2 (s : DB) : Bool :=
  s.di.all fun r =>
    decide (r.next = maxN ((ordersOf s r.w r.d).map (·.o)) + 1) &&
    (match nosOf s r.w r.d with
     | [] => true
     | l => decide (r.next = maxN (l.map (·.o)) + 1))
def cc3 (s : DB) : Bool :=
  s.no.all fun r =>
    let os := (nosOf s r.w r.d).map (·.o)
    decide (maxN os + 1 = minN os + os.length)
def cc4 (s : DB) : Bool :=
  s.di.all fun r =>
    decide (((ordersOf s r.w r.d).map (·.olcnt)).foldl (· + ·) 0 =
      (s.ol.filter fun l => decide (l.w = r.w ∧ l.d = r.d)).length)
def cc5 (s : DB) : Bool :=
  s.od.all fun r => decide (r.carrier.isNone = hasKey s.no [r.w, r.d, r.o])
def cc6 (s : DB) : Bool :=
  s.od.all fun r => decide (r.olcnt = (linesOf s r.w r.d r.o).length)
def cc7 (s : DB) : Bool :=
  s.ol.all fun l => match s.od.find? (fun o => decide (o.w = l.w ∧ o.d = l.d ∧ o.o = l.o)) with
    | none => true
    | some o => decide (l.deliv.isNone = o.carrier.isNone)
def cc8 (s : DB) : Bool :=
  s.wh.all fun r => decide (r.ytd = sumBy (·.amt) (s.hi.filter fun h => decide (h.hw = r.w)))
def cc9 (s : DB) : Bool :=
  s.di.all fun r =>
    decide (r.ytd = sumBy (·.amt) (s.hi.filter fun h => decide (h.hw = r.w ∧ h.hd = r.d)))
def cc10 (s : DB) : Bool :=
  s.cu.all fun r => decide (r.bal = delivSum s.od s.ol r.w r.d r.c - histSumC s.hi r.w r.d r.c)
def cc12 (s : DB) : Bool :=
  s.cu.all fun r => decide (r.bal + r.ytdp = delivSum s.od s.ol r.w r.d r.c)
/-- CC11 with the load-time constants `K` (SPEC §2). Not part of the invariant. -/
def cc11 (K : Nat → Nat → Int) (s : DB) : Bool :=
  s.di.all fun r =>
    decide (((ordersOf s r.w r.d).length : Int) - (nosOf s r.w r.d).length = K r.w r.d)

/-- Final constraint phases of `dml` (SPEC §5.6 phases 7–9), `true` = violated. -/
def finalFails (s : DB) : List (Bool × Fail) :=
  [(!u1OK s, .unique)] ++ (fkList s).map (fun p => (!p.2, Fail.fk p.1)) ++
  [(!n1OK s, .consistency 0), (!cc1 s, .consistency 1), (!cc2 s, .consistency 2),
   (!cc3 s, .consistency 3), (!cc4 s, .consistency 4), (!cc5 s, .consistency 5),
   (!cc6 s, .consistency 6), (!cc7 s, .consistency 7), (!cc8 s, .consistency 8),
   (!cc9 s, .consistency 9), (!cc10 s, .consistency 10), (!cc12 s, .consistency 12)]

/-- `Inv_S` (SPEC §4.4). -/
def invAll (s : DB) : Bool :=
  (pkList s).all (·.2) && (firstFail (rowFails (Rows.ofDB s))).isNone &&
  (firstFail (finalFails s)).isNone

/-! ## 3. Transactions -/

def findW (s : DB) (w : Nat) : Option WRow := s.wh.find? fun r => decide (r.w = w)
def findD (s : DB) (w d : Nat) : Option DRow := s.di.find? fun r => decide (r.w = w ∧ r.d = d)
def findC (s : DB) (w d c : Nat) : Option CRow :=
  s.cu.find? fun r => decide (r.w = w ∧ r.d = d ∧ r.c = c)
def findI (s : DB) (i : Nat) : Option IRow := s.it.find? fun r => decide (r.i = i)
def findS (st : List SRow) (w i : Nat) : Option SRow := st.find? fun r => decide (r.w = w ∧ r.i = i)
def findSD (s : DB) (w i d : Nat) : Option SDRow :=
  s.sd.find? fun r => decide (r.w = w ∧ r.i = i ∧ r.d = d)

def stockStep (sq : Int) (q : Nat) : Int := if sq ≥ q + 10 then sq - q else sq - q + 91

structure LineOut where
  sw : Nat
  i : Nat
  name : Str
  qty : Nat
  sq : Int
  brand : Str
  price : Int
  amt : Int
deriving DecidableEq

structure NOOut where
  o : Nat
  olcnt : Nat
  clast : Str
  credit : Str
  disc : Int
  wtax : Int
  dtax : Int
  entry : Int
  total : Int
  totalCents : Int
  lines : List LineOut
deriving DecidableEq

/-- Process the lines in OL_NUMBER order (SPEC §5.1). -/
def procLines (s : DB) (w d o : Nat) :
    Nat → List SRow → List (Nat × Nat × Nat) → List SRow × List OLRow × List LineOut
  | _, st, [] => (st, [], [])
  | k, st, (i, sw, q) :: rest =>
    let ir := (findI s i).getD ⟨i, [], 0, []⟩
    let sr := (findS st sw i).getD ⟨sw, i, 0, 0, 0, 0, []⟩
    let nq := stockStep sr.qty q
    let sr' : SRow := { sr with qty := nq, ytd := sr.ytd + q, ocnt := sr.ocnt + 1,
                                rcnt := if sw = w then sr.rcnt else sr.rcnt + 1 }
    let st' := st.map fun r => if r.w = sw ∧ r.i = i then sr' else r
    let amt : Int := (q : Int) * ir.price
    let brand := if containsS sORIG ir.data && containsS sORIG sr.data then sB else sG
    let info := ((findSD s sw i d).map (·.info)).getD []
    let olr : OLRow := ⟨w, d, o, k, i, sw, none, q, amt, info⟩
    let lo : LineOut := ⟨sw, i, ir.name, q, nq, brand, ir.price, amt⟩
    let (st'', ols, los) := procLines s w d o (k + 1) st' rest
    (st'', olr :: ols, lo :: los)

def rnd (x : Int) : Int := (x + 50000000) / 100000000

def newOrder (s : DB) (w d c : Nat) (lines : List (Nat × Nat × Nat)) (now : Int) :
    Except Fail (DB × NOOut) :=
  match findW s w, findD s w d, findC s w d c with
  | none, _, _ => .error (.notFound .wh)
  | some _, none, _ => .error (.notFound .di)
  | some _, some _, none => .error (.notFound .cu)
  | some wr, some dr, some cr =>
    if lines.any (fun l => (findI s l.1).isNone) then .error .itemNotFound
    else if lines.any (fun l => (findS s.st l.2.1 l.1).isNone) then .error (.notFound .st)
    else
      let o := dr.next
      let L := lines.length
      let allLocal := if lines.all (fun l => decide (l.2.1 = w)) then 1 else 0
      let (st', ols, los) := procLines s w d o 1 s.st lines
      let orow : ORow := ⟨w, d, o, c, now, none, L, allLocal⟩
      let s' : DB := { s with
        di := s.di.map fun r => if r.w = w ∧ r.d = d then { r with next := o + 1 } else r
        od := s.od ++ [orow]
        no := s.no ++ [⟨w, d, o⟩]
        ol := s.ol ++ ols
        st := st' }
      gate (rowFails (Rows.ofDB s')) fun _ =>
        let total := sumBy (·.amt) los * (10000 - cr.disc) * (10000 + wr.tax + dr.tax)
        .ok (s', ⟨o, L, cr.last, cr.credit, cr.disc, wr.tax, dr.tax, now, total, rnd total, los⟩)

/-- Customer selector (SPEC §5.2): `byLast = false` selects by id. -/
structure Sel where
  byLast : Bool
  cw : Nat
  cd : Nat
  c : Nat
  last : Str

def custLt (x y : CRow) : Bool :=
  strLt x.first y.first || (decide (x.first = y.first) && decide (x.c < y.c))

def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

def byLast (s : DB) (w d : Nat) (last : Str) : List CRow :=
  sortBy custLt (s.cu.filter fun r => decide (r.w = w ∧ r.d = d ∧ r.last = last))

/-- Position ⌈n/2⌉ (1-based) of the sorted group. -/
def selCust (s : DB) (sel : Sel) : Option CRow :=
  if sel.byLast then
    let g := byLast s sel.cw sel.cd sel.last
    nth g ((g.length + 1) / 2 - 1)
  else findC s sel.cw sel.cd sel.c

def encC (c cd cw d w : Nat) (amt : Int) : Str :=
  decS c ++ sp1 ++ decS cd ++ sp1 ++ decS cw ++ sp1 ++ decS d ++ sp1 ++ decS w ++ sp1 ++
  decS amt.toNat ++ sp1

/-- The pure effect of Payment (SPEC §5.2). -/
def payApply (s : DB) (w d cw cd c : Nat) (amt now : Int) (hdata : Str) : DB :=
  { s with
    wh := s.wh.map fun r => if r.w = w then { r with ytd := r.ytd + amt } else r
    di := s.di.map fun r => if r.w = w ∧ r.d = d then { r with ytd := r.ytd + amt } else r
    cu := s.cu.map fun r =>
      if r.w = cw ∧ r.d = cd ∧ r.c = c then
        { r with bal := r.bal - amt, ytdp := r.ytdp + amt, pcnt := r.pcnt + 1,
                 data := if r.credit = sBC then (encC c cd cw d w amt ++ r.data).take 500
                         else r.data }
      else r
    hi := s.hi ++ [⟨some (cw, cd, c), d, w, now, amt, hdata⟩] }

structure PayOut where
  c : Nat
  bal : Int
  credit : Str
  data : Str
deriving DecidableEq

def payOut (s' : DB) (cr : CRow) : PayOut :=
  let cr' := (findC s' cr.w cr.d cr.c).getD cr
  ⟨cr.c, cr'.bal, cr.credit, if cr.credit = sBC then cr'.data else []⟩

def payment (s : DB) (w d : Nat) (sel : Sel) (amt now : Int) : Except Fail (DB × PayOut) :=
  match findW s w, findD s w d with
  | none, _ => .error (.notFound .wh)
  | some _, none => .error (.notFound .di)
  | some wr, some dr =>
    match selCust s sel with
    | none => .error (.notFound .cu)
    | some cr =>
      let s' := payApply s w d cr.w cr.d cr.c amt now (wr.name ++ sp4 ++ dr.name)
      gate (rowFails (Rows.ofDB s')) fun _ => .ok (s', payOut s' cr)

/-- Deliver one district (SPEC §5.3), or skip it. -/
def deliverOne (s : DB) (w carrier : Nat) (now : Int) (d : Nat) : DB × Option (Nat × Nat) :=
  match nosOf s w d with
  | [] => (s, none)
  | nos =>
    let o := minN (nos.map (·.o))
    let lines := linesOf s w d o
    let amt := sumBy (·.amt) lines
    let c := ((s.od.find? fun r => decide (r.w = w ∧ r.d = d ∧ r.o = o)).map (·.c)).getD 0
    ({ s with
      no := s.no.filter fun r => !decide (r.w = w ∧ r.d = d ∧ r.o = o)
      od := s.od.map fun r => if r.w = w ∧ r.d = d ∧ r.o = o then
          { r with carrier := some carrier } else r
      ol := s.ol.map fun l => if l.w = w ∧ l.d = d ∧ l.o = o then
          { l with deliv := some now } else l
      cu := s.cu.map fun r => if r.w = w ∧ r.d = d ∧ r.c = c then
          { r with bal := r.bal + amt, dcnt := r.dcnt + 1 } else r }, some (d, o))

def deliverAll (w carrier : Nat) (now : Int) :
    DB → List Nat → DB × List (Nat × Nat) × List Nat
  | s, [] => (s, [], [])
  | s, d :: ds =>
    let (s1, r) := deliverOne s w carrier now d
    let (s2, dl, sk) := deliverAll w carrier now s1 ds
    match r with
    | some p => (s2, p :: dl, sk)
    | none => (s2, dl, d :: sk)

def delivery (s : DB) (w carrier : Nat) (now : Int) :
    Except Fail (DB × List (Nat × Nat) × List Nat) :=
  match findW s w with
  | none => .error (.notFound .wh)
  | some _ =>
    if !(inR carrier 1 10) then .error (.check .od 6)
    else
      let ds := (s.di.filter fun r => decide (r.w = w)).map (·.d)
      let (s', dl, sk) := deliverAll w carrier now s ds
      gate (rowFails (Rows.ofDB s')) fun _ => .ok (s', dl, sk)

/-! ## 4. Observers -/

/-- `order_status` (SPEC §5.4): customer, last order, its lines. -/
def orderStatus (s : DB) (w d : Nat) (sel : Sel) :
    List (Nat × Str × Str × Int) × List (Nat × Int × Option Nat) ×
      List (Nat × Nat × Nat × Nat × Int × Option Int) :=
  if !(decide (sel.cw = w ∧ sel.cd = d)) then ([], [], []) else
  match selCust s sel with
  | none => ([], [], [])
  | some cr =>
    let os := s.od.filter fun o => decide (o.w = w ∧ o.d = d ∧ o.c = cr.c)
    match os with
    | [] => ([(cr.c, cr.first, cr.last, cr.bal)], [], [])
    | _ =>
      let m := maxN (os.map (·.o))
      let ors := os.filter fun o => decide (o.o = m)
      ([(cr.c, cr.first, cr.last, cr.bal)], ors.map fun o => (o.o, o.entry, o.carrier),
       (linesOf s w d m).map fun l => (l.n, l.i, l.sw, l.qty, l.amt, l.deliv))

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

/-- `stock_level` (SPEC §5.4). -/
def stockLevel (s : DB) (w d : Nat) (thr : Int) : Nat :=
  match findD s w d with
  | none => 0
  | some dr =>
    let items := dedup ((s.ol.filter fun l =>
      decide (l.w = w ∧ l.d = d ∧ dr.next ≤ l.o + 20 ∧ l.o < dr.next)).map (·.i))
    (items.filter fun i => match findS s.st w i with
      | none => false
      | some r => decide (r.qty < thr)).length

/-- `range` (SPEC §5.5), generic over keyed tables. -/
def lastKey (k : List Nat) : Nat := k.getLastD 0

def range {α : Type} [Keyed α] (rows : List α) (pre : List Nat) (lo hi : Nat) (desc : Bool)
    (limit : Nat) : List α :=
  let sel := rows.filter fun r =>
    decide ((Keyed.key r).dropLast = pre ∧ lo ≤ lastKey (Keyed.key r) ∧
      lastKey (Keyed.key r) < hi)
  let lt : α → α → Bool := fun a b =>
    if desc then decide (lastKey (Keyed.key b) < lastKey (Keyed.key a))
    else decide (lastKey (Keyed.key a) < lastKey (Keyed.key b))
  (sortBy lt sel).take limit

def customersByLast (s : DB) (w d : Nat) (last : Str) : List (Nat × Str) :=
  (byLast s w d last).map fun r => (r.c, r.first)

/-- `scan(HISTORY)`: each distinct row with its multiplicity. -/
def histScan (s : DB) : List (HRow × Nat) :=
  let rec go : List HRow → List HRow
    | [] => []
    | x :: xs => if xs.contains x then go xs else x :: go xs
  (go s.hi).map fun h => (h, (s.hi.filter fun x => decide (x = h)).length)

/-! ## 5. Generic DML (SPEC §5.6) -/

structure Batch where
  delW : List (List Nat) := []
  updW : List WRow := []
  insW : List WRow := []
  delD : List (List Nat) := []
  updD : List DRow := []
  insD : List DRow := []
  delC : List (List Nat) := []
  updC : List CRow := []
  insC : List CRow := []
  delH : List HRow := []
  insH : List (HRow × Nat) := []
  delNO : List (List Nat) := []
  updNO : List NORow := []
  insNO : List NORow := []
  delO : List (List Nat) := []
  updO : List ORow := []
  insO : List ORow := []
  delOL : List (List Nat) := []
  updOL : List OLRow := []
  insOL : List OLRow := []
  delI : List (List Nat) := []
  updI : List IRow := []
  insI : List IRow := []
  delS : List (List Nat) := []
  updS : List SRow := []
  insS : List SRow := []
  delSD : List (List Nat) := []
  updSD : List SDRow := []
  insSD : List SDRow := []

def disj (a b : List (List Nat)) : Bool := a.all fun k => !(b.contains k)

def badT {α : Type} [Keyed α] (del : List (List Nat)) (upd ins : List α) : Bool :=
  let ku := upd.map Keyed.key
  let ki := ins.map Keyed.key
  !(nodupB ku) || !(nodupB ki) || !(disj del ku) || !(disj del ki) || !(disj ku ki)

def badBatch (b : Batch) : Bool :=
  badT b.delW b.updW b.insW || badT b.delD b.updD b.insD || badT b.delC b.updC b.insC ||
  badT b.delNO b.updNO b.insNO || badT b.delO b.updO b.insO || badT b.delOL b.updOL b.insOL ||
  badT b.delI b.updI b.insI || badT b.delS b.updS b.insS || badT b.delSD b.updSD b.insSD ||
  b.insH.any (fun p => decide (p.2 < 1))

def batchRows (b : Batch) : Rows :=
  ⟨b.updW ++ b.insW, b.updD ++ b.insD, b.updC ++ b.insC, b.insH.map (·.1), b.updNO ++ b.insNO,
   b.updO ++ b.insO, b.updOL ++ b.insOL, b.updI ++ b.insI, b.updS ++ b.insS, b.updSD ++ b.insSD⟩

def missing {α : Type} [Keyed α] (rows : List α) (ks : List (List Nat)) : Bool :=
  ks.any fun k => !(hasKey rows k)

def delNotFound (s : DB) (b : Batch) : List (Bool × Fail) :=
  [(missing s.wh b.delW, .notFound .wh), (missing s.di b.delD, .notFound .di),
   (missing s.cu b.delC, .notFound .cu),
   (b.delH.any fun h => !(s.hi.contains h), .notFound .hi),
   (missing s.no b.delNO, .notFound .no), (missing s.od b.delO, .notFound .od),
   (missing s.ol b.delOL, .notFound .ol), (missing s.it b.delI, .notFound .it),
   (missing s.st b.delS, .notFound .st), (missing s.sd b.delSD, .notFound .sd)]

def keyIn {α : Type} [Keyed α] (ks : List (List Nat)) (r : α) : Bool := ks.contains (Keyed.key r)

/-- Phase 4: the delete closure (SPEC §4.5): keys of every deleted row, per table. -/
structure Closure where
  od : List (List Nat)
  cu : List (List Nat)
  st : List (List Nat)
  no : List (List Nat)
  ol : List (List Nat)
  it : List (List Nat)
  sd : List (List Nat)

def closure (s : DB) (b : Batch) : Closure :=
  let od := b.delO
  let it := b.delI
  let st := (s.st.filter fun r => keyIn b.delS r || it.contains [r.i]).map Keyed.key
  let sd := (s.sd.filter fun r => keyIn b.delSD r || st.contains [r.w, r.i]).map Keyed.key
  let no := (s.no.filter fun r => keyIn b.delNO r || od.contains [r.w, r.d, r.o]).map Keyed.key
  let ol := (s.ol.filter fun r => keyIn b.delOL r || od.contains [r.w, r.d, r.o]).map Keyed.key
  ⟨od, b.delC, st, no, ol, it, sd⟩

def restrictFails (s : DB) (cl : Closure) : List (Bool × Fail) :=
  [(s.od.any fun r => !(cl.od.contains (Keyed.key r)) && cl.cu.contains [r.w, r.d, r.c],
     .restrict 6),
   (s.ol.any fun r => !(cl.ol.contains (Keyed.key r)) && cl.st.contains [r.sw, r.i],
     .restrict 8)]

def applyDel (s : DB) (b : Batch) (cl : Closure) : DB :=
  let hi1 := s.hi.filter fun h => !(b.delH.contains h)
  let hi2 := hi1.map fun h => match h.cref with
    | some (a, x, c) => if cl.cu.contains [a, x, c] then { h with cref := none } else h
    | none => h
  { wh := s.wh.filter fun r => !(keyIn b.delW r)
    di := s.di.filter fun r => !(keyIn b.delD r)
    cu := s.cu.filter fun r => !(keyIn cl.cu r)
    hi := hi2
    no := s.no.filter fun r => !(keyIn cl.no r)
    od := s.od.filter fun r => !(keyIn cl.od r)
    ol := s.ol.filter fun r => !(keyIn cl.ol r)
    it := s.it.filter fun r => !(keyIn cl.it r)
    st := s.st.filter fun r => !(keyIn cl.st r)
    sd := s.sd.filter fun r => !(keyIn cl.sd r) }

def updNotFound (s : DB) (b : Batch) : List (Bool × Fail) :=
  [(missing s.wh (b.updW.map Keyed.key), .notFound .wh),
   (missing s.di (b.updD.map Keyed.key), .notFound .di),
   (missing s.cu (b.updC.map Keyed.key), .notFound .cu),
   (missing s.no (b.updNO.map Keyed.key), .notFound .no),
   (missing s.od (b.updO.map Keyed.key), .notFound .od),
   (missing s.ol (b.updOL.map Keyed.key), .notFound .ol),
   (missing s.it (b.updI.map Keyed.key), .notFound .it),
   (missing s.st (b.updS.map Keyed.key), .notFound .st),
   (missing s.sd (b.updSD.map Keyed.key), .notFound .sd)]

def replaceAll {α : Type} [Keyed α] (rows upd : List α) : List α :=
  rows.map fun r => (upd.find? fun u => decide (Keyed.key u = Keyed.key r)).getD r

def applyUpd (s : DB) (b : Batch) : DB :=
  { s with wh := replaceAll s.wh b.updW, di := replaceAll s.di b.updD,
           cu := replaceAll s.cu b.updC, no := replaceAll s.no b.updNO,
           od := replaceAll s.od b.updO, ol := replaceAll s.ol b.updOL,
           it := replaceAll s.it b.updI, st := replaceAll s.st b.updS,
           sd := replaceAll s.sd b.updSD }

def present {α : Type} [Keyed α] (rows ins : List α) : Bool :=
  ins.any fun r => hasKey rows (Keyed.key r)

def pkFails (s : DB) (b : Batch) : List (Bool × Fail) :=
  [(present s.wh b.insW, .pk .wh), (present s.di b.insD, .pk .di), (present s.cu b.insC, .pk .cu),
   (present s.no b.insNO, .pk .no), (present s.od b.insO, .pk .od),
   (present s.ol b.insOL, .pk .ol), (present s.it b.insI, .pk .it),
   (present s.st b.insS, .pk .st), (present s.sd b.insSD, .pk .sd)]

def applyIns (s : DB) (b : Batch) : DB :=
  { wh := s.wh ++ b.insW, di := s.di ++ b.insD, cu := s.cu ++ b.insC,
    hi := s.hi ++ (b.insH.map fun p => List.replicate p.2 p.1).flatten,
    no := s.no ++ b.insNO, od := s.od ++ b.insO, ol := s.ol ++ b.insOL,
    it := s.it ++ b.insI, st := s.st ++ b.insS, sd := s.sd ++ b.insSD }

def dml (s : DB) (b : Batch) : Except Fail DB :=
  if badBatch b then .error .badBatch else
  gate (rowFails (batchRows b)) fun _ =>
  gate (delNotFound s b) fun _ =>
  let cl := closure s b
  gate (restrictFails s cl) fun _ =>
  let s1 := applyDel s b cl
  gate (updNotFound s1 b) fun _ =>
  let s2 := applyUpd s1 b
  gate (pkFails s2 b) fun _ =>
  let s3 := applyIns s2 b
  gate (finalFails s3) fun _ => .ok s3

/-! ## 6. General theorems -/

theorem firstFail_none {l : List (Bool × Fail)} (h : firstFail l = none) :
    ∀ p ∈ l, p.1 = false := by
  induction l with
  | nil => simp
  | cons p r ih =>
    obtain ⟨b, f⟩ := p
    cases b with
    | true => simp [firstFail] at h
    | false =>
      simp only [firstFail] at h
      intro q hq
      rcases List.mem_cons.mp hq with e | e
      · rw [e]
      · exact ih h q e

/-- Every successful `dml` ends in a state that passes every final constraint check
(U1, FK1–FK11, N1, CC1–CC10, CC12): SPEC §5.6 phases 7–9 hold by construction. -/
theorem dml_final (s s' : DB) (b : Batch) (h : dml s b = .ok s') :
    (firstFail (finalFails s')).isNone = true := by
  unfold dml at h
  split at h
  · cases h
  · obtain ⟨_, h⟩ := gate_ok h
    obtain ⟨_, h⟩ := gate_ok h
    obtain ⟨_, h⟩ := gate_ok h
    obtain ⟨_, h⟩ := gate_ok h
    obtain ⟨_, h⟩ := gate_ok h
    obtain ⟨h1, h⟩ := gate_ok h
    cases h
    simp [h1]

/-- Payment's effect, read from its code: on success the new state is `payApply`. -/
theorem payment_ok (s s' : DB) (w d : Nat) (sel : Sel) (amt now : Int) (o : PayOut)
    (h : payment s w d sel amt now = .ok (s', o)) :
    ∃ cw cd c hd, s' = payApply s w d cw cd c amt now hd := by
  unfold payment at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_, h⟩ := gate_ok h
      cases h
      exact ⟨_, _, _, _, rfl⟩

theorem filter_append_single {α : Type} (p : α → Bool) (l : List α) (x : α) :
    (l ++ [x]).filter p = l.filter p ++ (if p x then [x] else []) := by
  simp [List.filter_append, List.filter_cons]

/-- Payment preserves CC8 (warehouse YTD = Σ its history), in every state. -/
theorem payApply_cc8 (s : DB) (w d cw cd c : Nat) (amt now : Int) (hd : Str)
    (h : cc8 s = true) : cc8 (payApply s w d cw cd c amt now hd) = true := by
  unfold cc8 at *
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro r' hr'
  simp only [payApply, List.mem_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  have e := h r hr
  simp only [payApply, filter_append_single, sumBy_append]
  by_cases hw : r.w = w
  · simp [hw, sumBy, e]
  · have : ¬ (w = r.w) := fun a => hw a.symm
    simp [hw, sumBy, e, this]

/-- Payment preserves CC9 (district YTD = Σ its history), in every state. -/
theorem payApply_cc9 (s : DB) (w d cw cd c : Nat) (amt now : Int) (hd : Str)
    (h : cc9 s = true) : cc9 (payApply s w d cw cd c amt now hd) = true := by
  unfold cc9 at *
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro r' hr'
  simp only [payApply, List.mem_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  have e := h r hr
  simp only [payApply, filter_append_single, sumBy_append]
  by_cases hw : r.w = w ∧ r.d = d
  · simp [hw, sumBy, e]
  · simp only [hw, ite_false]
    have : ¬ (w = r.w ∧ d = r.d) := fun ⟨a, b⟩ => hw ⟨a.symm, b.symm⟩
    simp [sumBy, e, this]

theorem histSumC_pay (hi : List HRow) (w d c cw cd cc : Nat) (x : HRow)
    (hx : x.cref = some (cw, cd, cc)) :
    histSumC (hi ++ [x]) w d c =
      histSumC hi w d c + (if (w, d, c) = (cw, cd, cc) then x.amt else 0) := by
  unfold histSumC
  rw [filter_append_single, sumBy_append]
  by_cases e : (w, d, c) = (cw, cd, cc)
  · simp [hx, e, sumBy]
  · have : ¬ (some (cw, cd, cc) = some (w, d, c)) := by
      intro h'; exact e (Option.some.inj h').symm
    simp [hx, e, sumBy, this]

/-- Payment preserves CC10 (balance = delivered Σ − history Σ), in every state. -/
theorem payApply_cc10 (s : DB) (w d cw cd c : Nat) (amt now : Int) (hd : Str)
    (h : cc10 s = true) : cc10 (payApply s w d cw cd c amt now hd) = true := by
  unfold cc10 at *
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro r' hr'
  simp only [payApply, List.mem_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  have e := h r hr
  simp only [payApply]
  rw [histSumC_pay s.hi _ _ _ cw cd c _ rfl]
  by_cases hk : r.w = cw ∧ r.d = cd ∧ r.c = c
  · obtain ⟨h1, h2, h3⟩ := hk
    subst h1 h2 h3
    simp [e]
    omega
  · have : ¬ ((r.w, r.d, r.c) = (cw, cd, c)) := by
      intro h'; simp only [Prod.mk.injEq] at h'; exact hk h'
    simp only [hk, ite_false, this]
    simp [e]

/-- Payment preserves CC12 (balance + YTD payment = delivered Σ), in every state. -/
theorem payApply_cc12 (s : DB) (w d cw cd c : Nat) (amt now : Int) (hd : Str)
    (h : cc12 s = true) : cc12 (payApply s w d cw cd c amt now hd) = true := by
  unfold cc12 at *
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro r' hr'
  simp only [payApply, List.mem_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  have e := h r hr
  by_cases hk : r.w = cw ∧ r.d = cd ∧ r.c = c
  · simp only [hk, and_self, ite_true]
    obtain ⟨h1, h2, h3⟩ := hk
    subst h1 h2 h3
    simp only [payApply] at *
    rw [← e]; omega
  · simp only [hk, ite_false]
    exact e

theorem payment_cc (s s' : DB) (w d : Nat) (sel : Sel) (amt now : Int) (o : PayOut)
    (h : payment s w d sel amt now = .ok (s', o)) (h8 : cc8 s) (h9 : cc9 s) (h10 : cc10 s)
    (h12 : cc12 s) : cc8 s' ∧ cc9 s' ∧ cc10 s' ∧ cc12 s' := by
  obtain ⟨cw, cd, c, hd, rfl⟩ := payment_ok s s' w d sel amt now o h
  exact ⟨payApply_cc8 _ _ _ _ _ _ _ _ _ h8, payApply_cc9 _ _ _ _ _ _ _ _ _ h9,
    payApply_cc10 _ _ _ _ _ _ _ _ _ h10, payApply_cc12 _ _ _ _ _ _ _ _ _ h12⟩

/-! ## 7. The example run (SPEC §10), `D_MAX = 2` -/

section Run

def sWHONE : Str := [87, 72, 45, 79, 78, 69]  -- "WH-ONE"
def sWHTWO : Str := [87, 72, 45, 84, 87, 79]  -- "WH-TWO"
def sNORTH : Str := [78, 79, 82, 84, 72]  -- "NORTH"
def sSOUTH : Str := [83, 79, 85, 84, 72]  -- "SOUTH"
def sANN : Str := [65, 78, 78]  -- "ANN"
def sBOB : Str := [66, 79, 66]  -- "BOB"
def sCY : Str := [67, 89]  -- "CY"
def sDI : Str := [68, 73]  -- "DI"
def sEVE : Str := [69, 86, 69]  -- "EVE"
def sSMITH : Str := [83, 77, 73, 84, 72]  -- "SMITH"
def sJONES : Str := [74, 79, 78, 69, 83]  -- "JONES"
def sLEE : Str := [76, 69, 69]  -- "LEE"
def sKIM : Str := [75, 73, 77]  -- "KIM"
def sA : Str := [97]  -- "a"
def sHIST : Str := [104, 105, 115, 116]  -- "hist"
def sC : Str := [99]  -- "c"
def sD : Str := [100]  -- "d"
def sE : Str := [101]  -- "e"
def sINIT : Str := [105, 110, 105, 116]  -- "init"
def sPLAIN : Str := [112, 108, 97, 105, 110]  -- "plain"
def sXORIGY : Str := [120, 79, 82, 73, 71, 73, 78, 65, 76, 121]  -- "xORIGINALy"
def sITEMA : Str := [73, 84, 69, 77, 45, 65]  -- "ITEM-A"
def sITEMB : Str := [73, 84, 69, 77, 45, 66]  -- "ITEM-B"
def sITEMC : Str := [73, 84, 69, 77, 45, 67]  -- "ITEM-C"
def sS : Str := [115]  -- "s"
def sORIGZ : Str := [79, 82, 73, 71, 73, 78, 65, 76, 122]  -- "ORIGINALz"
def sHD : Str := [87, 72, 45, 79, 78, 69, 32, 32, 32, 32, 78, 79, 82, 84, 72]  -- "WH-ONE    NORTH"
def sBOBDATA : Str := [50, 32, 49, 32, 49, 32, 49, 32, 49, 32, 51, 48, 48, 32, 104, 105, 115, 116]  -- "2 1 1 1 1 300 hist"

def info (w i d : Nat) : Str := [87, 48 + w, 73, 48 + i, 68, 48 + d]

def hInit (w d c : Nat) : HRow := ⟨some (w, d, c), d, w, 0, 1000, sINIT⟩

def sdAll : List SDRow :=
  [1, 2].flatMap fun w => [1, 2, 3].flatMap fun i => [1, 2].map fun d => ⟨w, i, d, info w i d⟩

/-- Instance `I₀`. -/
def I0 : DB where
  wh := [⟨1, sWHONE, 1000, 4000⟩, ⟨2, sWHTWO, 0, 1000⟩]
  di := [⟨1, 1, sNORTH, 500, 3000, 3⟩, ⟨1, 2, sSOUTH, 0, 1000, 1⟩, ⟨2, 1, sNORTH, 200, 1000, 1⟩]
  cu := [⟨1, 1, 1, sANN, sSMITH, sGC, 0, -1000, 1000, 1, 0, sA⟩,
         ⟨1, 1, 2, sBOB, sSMITH, sBC, 1000, -1000, 1000, 1, 0, sHIST⟩,
         ⟨1, 1, 3, sCY, sJONES, sGC, 0, -1000, 1000, 1, 0, sC⟩,
         ⟨1, 2, 1, sDI, sLEE, sGC, 0, -1000, 1000, 1, 0, sD⟩,
         ⟨2, 1, 1, sEVE, sKIM, sGC, 0, -1000, 1000, 1, 0, sE⟩]
  hi := [hInit 1 1 1, hInit 1 1 2, hInit 1 1 3, hInit 1 2 1, hInit 2 1 1]
  no := [⟨1, 1, 2⟩]
  od := [⟨1, 1, 1, 1, 0, some 3, 1, 1⟩, ⟨1, 1, 2, 2, 0, none, 1, 1⟩]
  ol := [⟨1, 1, 1, 1, 1, 1, some 0, 5, 0, info 1 1 1⟩,
         ⟨1, 1, 2, 1, 2, 1, none, 5, 1250, info 1 2 1⟩]
  it := [⟨1, sITEMA, 100, sPLAIN⟩, ⟨2, sITEMB, 250, sXORIGY⟩, ⟨3, sITEMC, 999, sORIG⟩]
  st := [⟨1, 1, 50, 0, 0, 0, sS⟩, ⟨1, 2, 12, 0, 0, 0, sORIGZ⟩, ⟨1, 3, 20, 0, 0, 0, sS⟩,
         ⟨2, 1, 30, 0, 0, 0, sS⟩, ⟨2, 2, 30, 0, 0, 0, sS⟩, ⟨2, 3, 30, 0, 0, 0, sS⟩]
  sd := sdAll

def K11 (w d : Nat) : Int := if w = 1 ∧ d = 1 then 1 else 0

def errOf {α : Type} : Except Fail α → Option Fail
  | .error f => some f
  | .ok _ => none

def outOf {α β : Type} : Except Fail (α × β) → Option β
  | .ok p => some p.2
  | .error _ => none

/-- Next state: unchanged on failure (FS-13 deterministic failure). -/
def nx {α : Type} (s : DB) : Except Fail (DB × α) → DB
  | .ok p => p.1
  | .error _ => s

def nxD (s : DB) : Except Fail DB → DB
  | .ok s' => s'
  | .error _ => s

def selId (w d c : Nat) : Sel := ⟨false, w, d, c, []⟩
def selLast (w d : Nat) (l : Str) : Sel := ⟨true, w, d, 0, l⟩

def r1 := newOrder I0 1 1 1 [(2, 1, 4), (3, 2, 2)] 100
def t1 := nx I0 r1
def r2 := newOrder t1 1 1 2 [(1, 1, 1), (9, 1, 1)] 105
def t2 := nx t1 r2
def r3 := payment t2 1 1 (selLast 1 1 sSMITH) 500 110
def t3 := nx t2 r3
def r4 := payment t3 1 1 (selId 1 1 2) 300 120
def t4 := nx t3 r4
def r5 := payment t4 1 1 (selId 1 1 3) 0 125
def t5 := nx t4 r5
def r6 := delivery t5 1 7 130
def t6 := nx t5 r6
def r9 := dml t6 { delI := [[1]] }
def t9 := nxD t6 r9
def r10 := dml t9 { delC := [[1, 2, 1]] }
def t10 := nxD t9 r10
def r11 := dml t10 { insD := [⟨2, 2, sNORTH, 0, 0, 1⟩] }
def t11 := nxD t10 r11
def r12 := dml t11 { insNO := [⟨1, 1, 1⟩] }
def t12 := nxD t11 r12

/-- `I₀` satisfies `Inv_S` and CC11 with `KCC11`. -/
theorem I0_inv : invAll I0 = true ∧ cc11 K11 I0 = true := by decide +kernel

/-- Step 1. -/
theorem step1 : outOf r1 = some
    ⟨3, 2, sSMITH, sGC, 0, 1000, 500, 100, 344770000000, 3448,
     [⟨1, 2, sITEMB, 4, 99, sB, 250, 1000⟩, ⟨2, 3, sITEMC, 2, 28, sG, 999, 1998⟩]⟩ ∧
    invAll t1 = true := by decide +kernel

/-- Step 2: the 1% rollback; state unchanged. -/
theorem step2 : errOf r2 = some .itemNotFound ∧ t2 = t1 := by decide +kernel

theorem step3 : outOf r3 = some ⟨1, -1500, sGC, []⟩ ∧ invAll t3 = true := by decide +kernel

theorem step4 : outOf r4 = some ⟨2, -1300, sBC, sBOBDATA⟩ ∧ invAll t4 = true := by
  decide +kernel

theorem step5 : errOf r5 = some (.check .hi 9) ∧ t5 = t4 := by decide +kernel

theorem step6 : outOf r6 = some ([(1, 2)], [2]) ∧ invAll t6 = true := by decide +kernel

/-- **CC11 counterexample** (SPEC obligation 11): CC11 holds before Delivery and fails after it,
while every other invariant holds. -/
theorem cc11_counterexample :
    cc11 K11 t5 = true ∧ cc11 K11 t6 = false ∧ invAll t6 = true ∧
    ((ordersOf t6 1 1).length, (nosOf t6 1 1).length) = (3, 1) := by decide +kernel

/-- Step 7(a)'s expected `order_status` result (SPEC §10). -/
def os7 : List (Nat × Str × Str × Int) × List (Nat × Int × Option Nat) ×
    List (Nat × Nat × Nat × Nat × Int × Option Int) :=
  ([(1, sANN, sSMITH, -1500)], [(3, 100, none)],
   [(1, 2, 1, 4, 1000, none), (2, 3, 2, 2, 1998, none)])

def cbl7 : List (Nat × Str) := [(1, sANN), (2, sBOB)]

/-- Step 7 (observers on the state after step 6). Tuple results are compared component by
component; the line tuples through `ln7`. -/
def ln7 (x : Nat × Nat × Nat × Nat × Int × Option Int) : List Int :=
  [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.getD (-1)]

def osKey (r : List (Nat × Str × Str × Int) × List (Nat × Int × Option Nat) ×
    List (Nat × Nat × Nat × Nat × Int × Option Int)) : List (List Int) × List Str × List Int :=
  (r.2.2.map ln7, (r.1.map fun x => x.2.1) ++ (r.1.map fun x => x.2.2.1),
   (r.1.map fun x => (x.1 : Int)) ++ (r.1.map fun x => x.2.2.2) ++
   (r.2.1.map fun x => (x.1 : Int)) ++ (r.2.1.map fun x => x.2.1) ++
   (r.2.1.map fun x => ((x.2.2.getD 0 : Nat) : Int)) ++ (r.2.1.map fun x => if x.2.2.isNone then 1 else 0))

theorem step7a : osKey (orderStatus t6 1 1 (selId 1 1 1)) = osKey os7 := by decide +kernel
theorem step7b : osKey (orderStatus t6 1 1 (selLast 1 1 sSMITH)) = osKey os7 := by decide +kernel
theorem step7c : (range t6.od [1, 1] 1 4 true 2).map (·.o) = [3, 2] := by decide +kernel
theorem step7d : (customersByLast t6 1 1 sSMITH).map (·.1) = [1, 2] ∧
    (customersByLast t6 1 1 sSMITH).map (·.2) = [sANN, sBOB] := by decide +kernel

/-- Step 8. -/
theorem step8 : stockLevel t6 1 1 25 = 1 := by decide +kernel

theorem step9 : errOf r9 = some (.restrict 8) ∧ t9 = t6 := by decide +kernel

theorem step10 : errOf r10 = none ∧ invAll t10 = true := by decide +kernel

theorem step11 : errOf r11 = some .unique ∧ t11 = t10 := by decide +kernel

theorem step12 : errOf r12 = some (.consistency 3) ∧ t12 = t11 := by decide +kernel

/-- The final state of SPEC §10 (step 13 recovers the state after step 10). -/
def finalS : DB :=
  { I0 with
    hi := []
    wh := [⟨1, sWHONE, 1000, 4800⟩, ⟨2, sWHTWO, 0, 1000⟩]
    di := [⟨1, 1, sNORTH, 500, 3800, 4⟩, ⟨1, 2, sSOUTH, 0, 1000, 1⟩, ⟨2, 1, sNORTH, 200, 1000, 1⟩]
    cu := [⟨1, 1, 1, sANN, sSMITH, sGC, 0, -1500, 1500, 2, 0, sA⟩,
           ⟨1, 1, 2, sBOB, sSMITH, sBC, 1000, -50, 1300, 2, 1, sBOBDATA⟩,
           ⟨1, 1, 3, sCY, sJONES, sGC, 0, -1000, 1000, 1, 0, sC⟩,
           ⟨2, 1, 1, sEVE, sKIM, sGC, 0, -1000, 1000, 1, 0, sE⟩]
    no := [⟨1, 1, 3⟩]
    od := [⟨1, 1, 1, 1, 0, some 3, 1, 1⟩, ⟨1, 1, 2, 2, 0, some 7, 1, 1⟩,
           ⟨1, 1, 3, 1, 100, none, 2, 0⟩]
    ol := [⟨1, 1, 1, 1, 1, 1, some 0, 5, 0, info 1 1 1⟩,
           ⟨1, 1, 2, 1, 2, 1, some 130, 5, 1250, info 1 2 1⟩,
           ⟨1, 1, 3, 1, 2, 1, none, 4, 1000, info 1 2 1⟩,
           ⟨1, 1, 3, 2, 3, 2, none, 2, 1998, info 2 3 1⟩]
    st := [⟨1, 1, 50, 0, 0, 0, sS⟩, ⟨1, 2, 99, 4, 1, 0, sORIGZ⟩, ⟨1, 3, 20, 0, 0, 0, sS⟩,
           ⟨2, 1, 30, 0, 0, 0, sS⟩, ⟨2, 2, 30, 0, 0, 0, sS⟩, ⟨2, 3, 28, 2, 1, 1, sS⟩] }

/-- SPEC's HISTORY listing for the final state, in SPEC's order (a multiset). -/
def finalHist : List HRow :=
  [hInit 1 1 1, hInit 1 1 2, hInit 1 1 3, hInit 2 1 1, ⟨none, 2, 1, 0, 1000, sINIT⟩,
   ⟨some (1, 1, 1), 1, 1, 110, 500, sHD⟩, ⟨some (1, 1, 2), 1, 1, 120, 300, sHD⟩]

theorem step13_final : { t12 with hi := [] } = finalS ∧ t12.hi.isPerm finalHist = true ∧
    invAll t12 = true := by decide +kernel

end Run

end Quintessence.Validation.Real.TPCC

#print axioms Quintessence.Validation.Real.TPCC.dml_final
#print axioms Quintessence.Validation.Real.TPCC.payment_cc
#print axioms Quintessence.Validation.Real.TPCC.cc11_counterexample
#print axioms Quintessence.Validation.Real.TPCC.step13_final
#print axioms Quintessence.Validation.Real.TPCC.step7a
#print axioms Quintessence.Validation.Real.TPCC.step7b
#print axioms Quintessence.Validation.Real.TPCC.step7c
#print axioms Quintessence.Validation.Real.TPCC.step7d
#print axioms Quintessence.Validation.Real.TPCC.I0_inv
