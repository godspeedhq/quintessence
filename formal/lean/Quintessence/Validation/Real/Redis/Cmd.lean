/-!
# Real-structure test R-3 (Redis): command semantics, expiry and records, S-level model

Status: S-level (FS-13) model of `validation/real-structures/redis-zset/SPEC.md` §2–§4, §6 and
§11 part A. Standalone: it does **not** import the C-5 machine. Kernel-checked (`decide +kernel`)
on the stated finite instances, and **in general** (proofs) where a theorem has free variables.

What is modelled. Scores are SPEC §2.1's extended integers `{−∞} ∪ ℤ ∪ {+∞}` (§10.1); members are
byte lists with `memcmp` order, a proper prefix smaller; the database is a list of
`(key, entry)` with an entry's value a sorted set or a string and its absolute expiry. Keys are
`Nat` (their identity only). Every write command returns its reply, the post-state and its
**records** (SPEC §2.5): effect records (`put`, `rem`, `del`, `setexp` with an **absolute**
time, `persist`, `setstr`) chosen so that `applyAll` replays them. Every observer reads the
logical view (live keys at `now`) only.

Declared choices (each is SPEC text, cited in RESULT): errors in SPEC's priority order, an
error returns the **unchanged** state and no record; lazy expiry inside a write (`reclaim1`)
removes the named key's non-live entries and emits `del`; liveness is `now ≤ exp`; `ttl`
rounds half up (§10.3); `NaN` is raised whenever `incr` and `old ⊕ s` is undefined, before
the NX/XX/GT/LT checks, exactly as SPEC §4.1's error column orders it (RESULT records that
Redis may order this differently).
-/

namespace Quintessence.Validation.Real.Redis.Cmd

/-! ## Values -/

inductive Sc where
  | ninf
  | fin (z : Int)
  | pinf
  deriving DecidableEq, Repr

def Sc.lt : Sc → Sc → Bool
  | .ninf, .ninf => false
  | .ninf, _ => true
  | .fin _, .ninf => false
  | .fin a, .fin b => decide (a < b)
  | .fin _, .pinf => true
  | .pinf, _ => false

/-- `⊕`; `none` is `NaN` (`+∞ ⊕ −∞`). -/
def Sc.add : Sc → Sc → Option Sc
  | .fin a, .fin b => some (.fin (a + b))
  | .pinf, .ninf => none
  | .ninf, .pinf => none
  | .pinf, _ => some .pinf
  | _, .pinf => some .pinf
  | .ninf, _ => some .ninf
  | _, .ninf => some .ninf

abbrev Mem := List Nat

/-- `memcmp` order with a proper prefix smaller (SPEC §2.1). -/
def blt : Mem → Mem → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else blt as bs

/-- Element order `≺`: score, then member bytes. -/
def prec (x y : Mem × Sc) : Bool := x.2.lt y.2 || (decide (x.2 = y.2) && blt x.1 y.1)

def insE (x : Mem × Sc) : List (Mem × Sc) → List (Mem × Sc)
  | [] => [x]
  | y :: ys => if prec x y then x :: y :: ys else y :: insE x ys

def sortE (l : List (Mem × Sc)) : List (Mem × Sc) := l.foldr insE []

inductive V where
  | z (l : List (Mem × Sc))
  | s (v : Nat)
  deriving DecidableEq, Repr

structure Ent where
  v : V
  exp : Option Int
  deriving DecidableEq, Repr

abbrev DB := List (Nat × Ent)

def get (d : DB) (k : Nat) : Option Ent := (d.find? (fun p => p.1 == k)).map Prod.snd

def put (d : DB) (k : Nat) (o : Option Ent) : DB :=
  let d' := d.filter (fun p => p.1 != k)
  match o with
  | none => d'
  | some e => (k, e) :: d'

def liveAt (now : Int) (e : Ent) : Bool :=
  match e.exp with
  | none => true
  | some x => decide (now ≤ x)

structure St where
  db : DB
  now : Int
  up : Bool
  deriving DecidableEq, Repr

/-- SPEC §3 `view`: the live entries. -/
def view (s : St) : DB := s.db.filter (fun p => liveAt s.now p.2)

def lv (s : St) (k : Nat) : Option Ent := get (view s) k

def zget (l : List (Mem × Sc)) (m : Mem) : Option Sc := (l.find? (fun p => p.1 == m)).map Prod.snd
def zset (l : List (Mem × Sc)) (m : Mem) (x : Sc) : List (Mem × Sc) := (m, x) :: l.filter (fun p => p.1 != m)

/-! ## Records (SPEC §2.5) -/

inductive Rec where
  | put (k : Nat) (m : Mem) (x : Sc)
  | rem (k : Nat) (m : Mem)
  | del (k : Nat)
  | setexp (k : Nat) (e : Int)
  | persist (k : Nat)
  | setstr (k : Nat) (v : Nat)
  deriving DecidableEq, Repr

def apply (d : DB) : Rec → DB
  | .put k m x => match get d k with
    | some ⟨.z l, ex⟩ => put d k (some ⟨.z (zset l m x), ex⟩)
    | _ => put d k (some ⟨.z [(m, x)], none⟩)
  | .rem k m => match get d k with
    | some ⟨.z l, ex⟩ =>
      let l' := l.filter (fun p => p.1 != m)
      if l'.isEmpty then put d k none else put d k (some ⟨.z l', ex⟩)
    | _ => d
  | .del k => put d k none
  | .setexp k e => match get d k with
    | some en => put d k (some { en with exp := some e })
    | none => d
  | .persist k => match get d k with
    | some en => put d k (some { en with exp := none })
    | none => d
  | .setstr k v => put d k (some ⟨.s v, none⟩)

def applyAll (d : DB) (rs : List Rec) : DB := rs.foldl apply d

/-! ## Write commands (SPEC §4.1) -/

inductive Err where
  | syntax | wrongType | nan | down
  deriving DecidableEq, Repr

inductive Ret where
  | int (n : Int)
  | sc (x : Sc)
  | nil
  | ok
  | pairs (l : List (Mem × Sc))
  deriving DecidableEq, Repr

inductive Out where
  | err (e : Err)
  | ret (r : Ret)
  deriving DecidableEq, Repr

abbrev Res := Out × St × List Rec

/-- Lazy expiry of one key (SPEC §4 "Lazy expiry inside writes"): drop its non-live entries,
emit `del k` if there was one. -/
def reclaim1 (s : St) (k : Nat) : St × List Rec :=
  let bad := fun (p : Nat × Ent) => p.1 == k && !liveAt s.now p.2
  if s.db.any bad then ({ s with db := s.db.filter (fun p => !bad p) }, [.del k]) else (s, [])

/-- The environment action `reclaim(K)` (SPEC §5.1). -/
def reclaimK (s : St) (K : List Nat) : St :=
  { s with db := s.db.filter (fun p => !(K.contains p.1 && !liveAt s.now p.2)) }

inductive Cond where
  | none | nx | xx
  deriving DecidableEq, Repr

inductive Cmp where
  | none | gt | lt
  deriving DecidableEq, Repr

/-- One `(score, member)` pair: `none` is `NaN`; otherwise (new set, added, updated, reply score). -/
def zstep (cond : Cond) (cmp : Cmp) (incr : Bool) (l : List (Mem × Sc)) (p : Sc × Mem) :
    Option (List (Mem × Sc) × Nat × Nat × Option Sc) :=
  match zget l p.2 with
  | none =>
    match (if incr then (Sc.fin 0).add p.1 else some p.1) with
    | none => none
    | some nw => if cond = .xx then some (l, 0, 0, none) else some (zset l p.2 nw, 1, 0, some nw)
  | some old =>
    match (if incr then old.add p.1 else some p.1) with
    | none => none
    | some nw =>
      if cond = .nx || (cmp = .gt && !(old.lt nw)) || (cmp = .lt && !(nw.lt old)) then
        some (l, 0, 0, none)
      else some (zset l p.2 nw, 0, (if nw = old then 0 else 1), some nw)

def zloop (k : Nat) (cond : Cond) (cmp : Cmp) (incr : Bool) :
    List (Mem × Sc) → List (Sc × Mem) → Option (List (Mem × Sc) × Nat × Nat × Option Sc × List Rec)
  | l, [] => some (l, 0, 0, none, [])
  | l, p :: ps =>
    match zstep cond cmp incr l p with
    | none => none
    | some (l1, a, u, r) =>
      match zloop k cond cmp incr l1 ps with
      | none => none
      | some (l2, a2, u2, _, rs) =>
        some (l2, a + a2, u + u2, r,
          (if a + u = 0 then [] else [Rec.put k p.2 ((zget l1 p.2).getD .ninf)]) ++ rs)

def zadd (s : St) (k : Nat) (cond : Cond) (cmp : Cmp) (ch incr : Bool) (ps : List (Sc × Mem)) : Res :=
  if !s.up then (.err .down, s, []) else
  if (cond = .nx && cmp != .none) || (incr && ps.length != 1) then (.err .syntax, s, []) else
  let (s1, r0) := reclaim1 s k
  match get s1.db k with
  | some ⟨.s _, _⟩ => (.err .wrongType, s, [])
  | o =>
    let l0 := match o with
      | some ⟨.z l, _⟩ => l
      | _ => []
    let ex := match o with
      | some e => e.exp
      | none => none
    match zloop k cond cmp incr l0 ps with
    | none => (.err .nan, s, [])
    | some (l', a, u, r, rs) =>
      let db' := if l'.isEmpty then s1.db else put s1.db k (some ⟨.z l', ex⟩)
      let out : Out :=
        if incr then (match r with
          | some x => .ret (.sc x)
          | none => .ret .nil)
        else .ret (.int (if ch then (a + u : Nat) else (a : Nat)))
      (out, { s1 with db := db' }, r0 ++ rs)

def zincrby (s : St) (k : Nat) (d : Sc) (m : Mem) : Res := zadd s k .none .none false true [(d, m)]

/-- Remove the listed elements of a live sorted set; delete the key if emptied. -/
def removeEls (s1 : St) (k : Nat) (l : List (Mem × Sc)) (ex : Option Int) (rm : List Mem) : St × List Rec :=
  let l' := l.filter (fun p => !(rm.contains p.1))
  let db' := if l'.isEmpty then put s1.db k none else put s1.db k (some ⟨.z l', ex⟩)
  ({ s1 with db := db' }, rm.map (Rec.rem k))

/-- Shared frame of the sorted-set writes that take no options: `Down`, reclaim, `WrongType`,
absent key. -/
def zwrite (s : St) (k : Nat) (absent : Ret)
    (f : St → List (Mem × Sc) → Option Int → Ret × List Mem) : Res :=
  if !s.up then (.err .down, s, []) else
  let (s1, r0) := reclaim1 s k
  match get s1.db k with
  | some ⟨.s _, _⟩ => (.err .wrongType, s, [])
  | some ⟨.z l, ex⟩ =>
    let (ret, rm) := f s1 l ex
    let (s2, rs) := removeEls s1 k l ex rm
    (.ret ret, s2, r0 ++ rs)
  | none => (.ret absent, s1, r0)

def zrem (s : St) (k : Nat) (ms : List Mem) : Res :=
  zwrite s k (.int 0) (fun _ l _ =>
    let present := ms.filter (fun m => (zget l m).isSome)
    (.int present.length, present))

def zpop (s : St) (k : Nat) (max : Bool) (c : Nat) : Res :=
  zwrite s k (.pairs []) (fun _ l _ =>
    let e := if max then (sortE l).reverse else sortE l
    let t := e.take c
    (.pairs t, t.map Prod.fst))

structure SB where
  x : Sc
  ex : Bool
  deriving DecidableEq, Repr

def geLo (b : SB) (x : Sc) : Bool := b.x.lt x || (!b.ex && decide (b.x = x))
def leHi (b : SB) (x : Sc) : Bool := x.lt b.x || (!b.ex && decide (x = b.x))

/-- SPEC §4.3 `norm(a, b, n)`. -/
def norm (a b n : Int) : Option (Nat × Nat) :=
  let a1 := if a < 0 then a + n else a
  let b1 := if b < 0 then b + n else b
  let a2 := if a1 < 0 then 0 else a1
  if b1 < a2 || n ≤ a2 then none else some (a2.toNat, (if n - 1 < b1 then n - 1 else b1).toNat)

def slice {α : Type} (l : List α) : Option (Nat × Nat) → List α
  | none => []
  | some (i, j) => (l.drop i).take (j + 1 - i)

def zremrangebyscore (s : St) (k : Nat) (lo hi : SB) : Res :=
  zwrite s k (.int 0) (fun _ l _ =>
    let rm := (l.filter (fun p => geLo lo p.2 && leHi hi p.2)).map Prod.fst
    (.int rm.length, rm))

def zremrangebyrank (s : St) (k : Nat) (i j : Int) : Res :=
  zwrite s k (.int 0) (fun _ l _ =>
    let rm := (slice (sortE l) (norm i j l.length)).map Prod.fst
    (.int rm.length, rm))

inductive EOpt where
  | none | nx | xx | gt | lt
  deriving DecidableEq, Repr

/-- The EXPIRE family (SPEC §4.1): options first (`none` read as `+∞`), then a non-positive
timeout or a past time deletes and returns 1, else the absolute `new` is stored. -/
def expGen (s : St) (k : Nat) (new : Int) (nonpos : Bool) (o : EOpt) : Res :=
  if !s.up then (.err .down, s, []) else
  let (s1, r0) := reclaim1 s k
  match get s1.db k with
  | none => (.ret (.int 0), s1, r0)
  | some e =>
    let skip := match o, e.exp with
      | .nx, some _ => true
      | .xx, none => true
      | .gt, none => true
      | .gt, some c => !(decide (c < new))
      | .lt, none => false
      | .lt, some c => !(decide (new < c))
      | _, _ => false
    if skip then (.ret (.int 0), s1, r0)
    else if nonpos then (.ret (.int 1), { s1 with db := put s1.db k none }, r0 ++ [.del k])
    else (.ret (.int 1), { s1 with db := put s1.db k (some { e with exp := some new }) }, r0 ++ [.setexp k new])

def expire (s : St) (k : Nat) (sec : Int) (o : EOpt) : Res := expGen s k (s.now + 1000 * sec) (decide (sec ≤ 0)) o
def pexpire (s : St) (k : Nat) (ms : Int) (o : EOpt) : Res := expGen s k (s.now + ms) (decide (ms ≤ 0)) o
def pexpireat (s : St) (k : Nat) (at_ : Int) (o : EOpt) : Res := expGen s k at_ (decide (at_ < s.now)) o

def persist (s : St) (k : Nat) : Res :=
  if !s.up then (.err .down, s, []) else
  let (s1, r0) := reclaim1 s k
  match get s1.db k with
  | some e =>
    if e.exp.isSome then (.ret (.int 1), { s1 with db := put s1.db k (some { e with exp := none }) }, r0 ++ [.persist k])
    else (.ret (.int 0), s1, r0)
  | none => (.ret (.int 0), s1, r0)

def delStep (acc : Nat × St × List Rec) (k : Nat) : Nat × St × List Rec :=
  let (s1, r0) := reclaim1 acc.2.1 k
  match get s1.db k with
  | some _ => (acc.1 + 1, { s1 with db := put s1.db k none }, acc.2.2 ++ r0 ++ [.del k])
  | none => (acc.1, s1, acc.2.2 ++ r0)

def del (s : St) (ks : List Nat) : Res :=
  if !s.up then (.err .down, s, []) else
  let (n, s', rs) := ks.foldl delStep (0, s, [])
  (.ret (.int n), s', rs)

def set (s : St) (k : Nat) (v : Nat) : Res :=
  if !s.up then (.err .down, s, []) else
  let (s1, r0) := reclaim1 s k
  (.ret .ok, { s1 with db := put s1.db k (some ⟨.s v, none⟩) }, r0 ++ [.setstr k v])

/-- `tick(t)`; its domain `t ≥ now` (A-clock) is a precondition, not checked here, so that
obligation 9(d) can use the same function. -/
def tick (s : St) (t : Int) : St := { s with now := t }

/-! ## Observers (SPEC §4.2): functions of `(view, now, up)` -/

inductive Ob where
  | wrongtype | syntax | down | nil
  | int (n : Int)
  | sc (x : Sc)
  | rk (r : Int) (x : Sc)
  | ms (l : List Mem)
  | ps (l : List (Mem × Sc))
  | typ (t : Nat)
  deriving DecidableEq, Repr

def withZ (s : St) (k : Nat) (f : List (Mem × Sc) → Ob) (absent : Ob) : Ob :=
  if !s.up then .down else
  match lv s k with
  | some ⟨.s _, _⟩ => .wrongtype
  | some ⟨.z l, _⟩ => f l
  | none => absent

def zscore (s : St) (k : Nat) (m : Mem) : Ob :=
  withZ s k (fun l => match zget l m with
    | some x => .sc x
    | none => .nil) .nil

def zcard (s : St) (k : Nat) : Ob := withZ s k (fun l => .int l.length) (.int 0)

def rankOf (l : List (Mem × Sc)) (m : Mem) : Option Nat := (sortE l).findIdx? (fun p => p.1 == m)

def zrank (s : St) (k : Nat) (m : Mem) (rev ws : Bool) : Ob :=
  withZ s k (fun l => match zget l m, rankOf l m with
    | some x, some r =>
      let r' : Int := if rev then (l.length : Int) - 1 - r else r
      if ws then .rk r' x else .int r'
    | _, _ => .nil) .nil

def zcount (s : St) (k : Nat) (lo hi : SB) : Ob :=
  withZ s k (fun l => .int (l.filter (fun p => geLo lo p.2 && leHi hi p.2)).length) (.int 0)

inductive LB where
  | neg | pos
  | b (m : Mem) (ex : Bool)
  deriving DecidableEq, Repr

def lexGe (lo : LB) (m : Mem) : Bool :=
  match lo with
  | .neg => true
  | .pos => false
  | .b x e => blt x m || (!e && x == m)

def lexLe (hi : LB) (m : Mem) : Bool :=
  match hi with
  | .neg => false
  | .pos => true
  | .b x e => blt m x || (!e && x == m)

inductive By where
  | index (a b : Int)
  | score (a b : SB)
  | lex (a b : LB)
  deriving DecidableEq, Repr

def zrange (s : St) (k : Nat) (by_ : By) (rev : Bool) (lim : Option (Nat × Int)) (ws : Bool) : Ob :=
  match by_, lim, ws with
  | .index .., some _, _ => .syntax
  | .lex .., _, true => .syntax
  | _, _, _ => withZ s k (fun l =>
      let e := if rev then (sortE l).reverse else sortE l
      let sel := match by_ with
        | .index a b => slice e (norm a b e.length)
        | .score a b => e.filter (fun p => if rev then leHi a p.2 && geLo b p.2 else geLo a p.2 && leHi b p.2)
        | .lex a b => e.filter (fun p => if rev then lexLe a p.1 && lexGe b p.1 else lexGe a p.1 && lexLe b p.1)
      let sel := match lim with
        | none => sel
        | some (o, c) => if c < 0 then sel.drop o else (sel.drop o).take c.toNat
      if ws then .ps sel else .ms (sel.map Prod.fst)) (if ws then .ps [] else .ms [])

def pttl (s : St) (k : Nat) : Ob :=
  if !s.up then .down else
  match lv s k with
  | none => .int (-2)
  | some e => match e.exp with
    | none => .int (-1)
    | some x => .int (x - s.now)

/-- SPEC §4.2 / §10.3: `⌊(exp − now + 500)/1000⌋`. Under liveness the numerator is ≥ 500. -/
def ttl (s : St) (k : Nat) : Ob :=
  if !s.up then .down else
  match lv s k with
  | none => .int (-2)
  | some e => match e.exp with
    | none => .int (-1)
    | some x => .int ((x - s.now + 500) / 1000)

def existsK (s : St) (k : Nat) : Ob := if !s.up then .down else .int (if (lv s k).isSome then 1 else 0)

def typeK (s : St) (k : Nat) : Ob :=
  if !s.up then .down else
  match lv s k with
  | none => .typ 0
  | some ⟨.z _, _⟩ => .typ 1
  | some ⟨.s _, _⟩ => .typ 2

/-! ## Normalised comparison of databases (key order and member order are unobservable) -/

def normE : Option Ent → Option Ent
  | some ⟨.z l, ex⟩ => some ⟨.z (sortE l), ex⟩
  | o => o

def dbEq (ks : List Nat) (d1 d2 : DB) : Bool := ks.all (fun k => normE (get d1 k) == normE (get d2 k))

/-! ## SPEC §11 part A (pm = NONE), every reply kernel-checked -/

def Z : Nat := 0
def S : Nat := 1
def ma : Mem := [97]
def mb : Mem := [98]
def mc : Mem := [99]
def md : Mem := [100]
def me : Mem := [101]
def mf : Mem := [102]
def mg : Mem := [103]
def mh : Mem := [104]
def mm : Mem := [109]

def f (z : Int) : Sc := .fin z
def incl (z : Int) : SB := ⟨.fin z, false⟩
def excl (z : Int) : SB := ⟨.fin z, true⟩

def A0 : St := ⟨[], 1000000, true⟩
def A1 := zadd A0 Z .none .none false false [(f 1, ma), (f 2, mb), (f 3, mc)]
def A2 := zadd A1.2.1 Z .nx .none false false [(f 10, ma), (f 4, md)]
def A3 := zadd A2.2.1 Z .xx .none true false [(f 5, ma), (f 7, me)]
def A4 := zadd A3.2.1 Z .none .gt true false [(f 1, mb), (f 6, mc), (f 0, mf)]
def A5 := zadd A4.2.1 Z .none .lt false true [(f 3, md)]
def A6 := zincrby A5.2.1 Z (f (-10)) ma
def sA6 : St := A6.2.1
def A8a := zadd sA6 Z .none .none false false [(.pinf, mg)]
def A8b := zincrby A8a.2.1 Z .ninf mg
def A9a := set A8b.2.1 S 7
def A9b := zadd A9a.2.1 S .none .none false false [(f 1, mm)]
def A10a := pexpire A9b.2.1 Z 1500 .none
def A10b := zadd A10a.2.1 Z .none .none false false [(f 1, mh)]
def A10c := expire A10b.2.1 Z 100 .nx
def A10d := expire A10c.2.1 Z 1 .lt
def A10e := persist A10d.2.1 S
def sA10 : St := A10e.2.1
def sA11a : St := tick sA10 1001000
def sA11b : St := tick sA11a 1001001
def sA11c : St := reclaimK sA11b [Z]
def A12 := pexpire sA11c S 0 .none

/-- Steps 1–6 and 8–10, 12: every reply of SPEC §11 part A. -/
theorem partA_writes :
    [A1.1, A2.1, A3.1, A4.1, A5.1, A6.1, A8a.1, A8b.1, A9a.1, A9b.1,
      A10a.1, A10b.1, A10c.1, A10d.1, A10e.1, A12.1] =
    [.ret (.int 3), .ret (.int 1), .ret (.int 1), .ret (.int 2), .ret .nil, .ret (.sc (f (-5))),
      .ret (.int 1), .err .nan, .ret .ok, .err .wrongType,
      .ret (.int 1), .ret (.int 1), .ret (.int 0), .ret (.int 1), .ret (.int 0), .ret (.int 1)] := by
  decide +kernel

/-- Step 7: the observers on the state after step 6. -/
theorem partA_observers :
    zrange sA6 Z (.index 0 (-1)) false none true =
      .ps [(ma, f (-5)), (mf, f 0), (mb, f 2), (md, f 4), (mc, f 6)] ∧
    zrank sA6 Z md false false = .int 3 ∧
    zrank sA6 Z md true false = .int 1 ∧
    zcount sA6 Z (excl 0) (incl 4) = .int 2 ∧
    zrange sA6 Z (.score (excl 0) ⟨.pinf, false⟩) false (some (1, 2)) false = .ms [md, mc] ∧
    zrange sA6 Z (.score (incl 10) (incl 0)) true none false = .ms [mc, md, mb, mf] ∧
    zrange sA6 Z (.index 1 3) true none false = .ms [md, mb, mf] ∧
    zrange sA6 Z (.index 0 1) false (some (0, 1)) false = .syntax := by
  decide +kernel

/-- Steps 8–12: scores at `+∞`, WRONGTYPE, TTL rounding (the [PEXP] example), the boundary
`now ≤ exp`, invisibility of reclaim, non-positive timeout. -/
theorem partA_expiry :
    zscore A8b.2.1 Z mg = .sc .pinf ∧
    zscore A9b.2.1 S mm = .wrongtype ∧ typeK A9b.2.1 S = .typ 2 ∧
    ttl A10a.2.1 Z = .int 2 ∧ pttl A10a.2.1 Z = .int 1500 ∧
    pttl A10b.2.1 Z = .int 1500 ∧
    (get sA10.db Z).map Ent.exp = some (some 1001000) ∧
    zcard sA11a Z = .int 7 ∧
    zcard sA11b Z = .int 0 ∧ ttl sA11b Z = .int (-2) ∧ existsK sA11b Z = .int 0 ∧
    zscore sA11b Z ma = .nil ∧ (get sA11b.db Z).isSome = true ∧
    (get sA11c.db Z).isSome = false ∧ zcard sA11c Z = .int 0 ∧
    existsK A12.2.1 S = .int 0 := by
  decide +kernel

/-! ## Records replay the history (I5, obligation 6) on part A -/

def recsA : List Rec :=
  A1.2.2 ++ A2.2.2 ++ A3.2.2 ++ A4.2.2 ++ A5.2.2 ++ A6.2.2 ++ A8a.2.2 ++ A8b.2.2 ++ A9a.2.2 ++
    A9b.2.2 ++ A10a.2.2 ++ A10b.2.2 ++ A10c.2.2 ++ A10d.2.2 ++ A10e.2.2

/-- Replaying every record of part A from `∅` gives the physical database after step 10;
failed commands (A5's Nil, A8b's NaN, A9b's WrongType) wrote none. -/
theorem partA_replay :
    dbEq [Z, S] (applyAll [] recsA) sA10.db = true ∧
    A5.2.2 = [] ∧ A8b.2.2 = [] ∧ A9b.2.2 = [] ∧ A10c.2.2 = [] := by
  decide +kernel

/-! ## Obligation 3: the ZADD option table, exhaustively -/

/-- How a single pair relates to the member's current state. -/
inductive Rel where
  | absent | up | same | down
  deriving DecidableEq, Repr

inductive Kind where
  | add | upd | same | skip | syntax
  deriving DecidableEq, Repr

/-- SPEC §4.1 / [ZADD], written as an explicit table (rows by hand). -/
def table : Cond → Cmp → Rel → Kind
  | .nx, .gt, _ => .syntax
  | .nx, .lt, _ => .syntax
  | .nx, .none, .absent => .add
  | .nx, .none, _ => .skip
  | .none, .none, .absent => .add
  | .none, .none, .up => .upd
  | .none, .none, .same => .same
  | .none, .none, .down => .upd
  | .none, .gt, .absent => .add
  | .none, .gt, .up => .upd
  | .none, .gt, _ => .skip
  | .none, .lt, .absent => .add
  | .none, .lt, .down => .upd
  | .none, .lt, _ => .skip
  | .xx, _, .absent => .skip
  | .xx, .none, .same => .same
  | .xx, .none, _ => .upd
  | .xx, .gt, .up => .upd
  | .xx, .gt, _ => .skip
  | .xx, .lt, .down => .upd
  | .xx, .lt, _ => .skip

def relOf (old : Option Sc) (nw : Sc) : Rel :=
  match old with
  | none => .absent
  | some o => if o.lt nw then .up else if o = nw then .same else .down

def tKey : Nat := 5
def tm : Mem := [120]
def tn : Mem := [121]

/-- The key holds `{tn: 0}` plus `tm: old` if present. -/
def tState (old : Option Sc) : St :=
  ⟨[(tKey, ⟨.z ((match old with | some o => [(tm, o)] | none => []) ++ [(tn, f 0)]), some 2000000⟩)], 1000000, true⟩

/-- Expected reply, member score and record count from the table. -/
def expect (cond : Cond) (cmp : Cmp) (ch incr : Bool) (old : Option Sc) (s : Sc) :
    Option (Out × Option Sc × Nat) :=
  let nw := if incr then (old.getD (f 0)).add s else some s
  match nw with
  | none => some (.err .nan, old, 0)
  | some nw =>
    match table cond cmp (relOf old nw) with
    | .syntax => some (.err .syntax, old, 0)
    | .add => some ((if incr then .ret (.sc nw) else .ret (.int 1)), some nw, 1)
    | .upd => some ((if incr then .ret (.sc nw) else .ret (.int (if ch then 1 else 0))), some nw, 1)
    | .same => some ((if incr then .ret (.sc nw) else .ret (.int 0)), old, 0)
    | .skip => some ((if incr then .ret .nil else .ret (.int 0)), old, 0)

def checkOne (cond : Cond) (cmp : Cmp) (ch incr : Bool) (old : Option Sc) (s : Sc) : Bool :=
  let st := tState old
  let (o, st', rs) := zadd st tKey cond cmp ch incr [(s, tm)]
  match expect cond cmp ch incr old s with
  | none => false
  | some (eo, esc, nrec) =>
    -- `NaN` is checked before the syntax rule only in `expect`; the command checks syntax first
    let eo := if cond = .nx && cmp != .none then Out.err .syntax else eo
    let esc := if cond = .nx && cmp != .none then old else esc
    let nrec := if cond = .nx && cmp != .none then 0 else nrec
    decide (o = eo) &&
      (match get st'.db tKey with
        | some ⟨.z l, ex⟩ => decide (zget l tm = esc) && decide (zget l tn = some (f 0)) &&
            decide (ex = some 2000000)
        | _ => false) &&
      decide (rs.length = nrec) &&
      dbEq [tKey] (applyAll st.db rs) st'.db

def conds : List Cond := [.none, .nx, .xx]
def cmps : List Cmp := [.none, .gt, .lt]
def bools : List Bool := [false, true]
def olds : List (Option Sc) := [none, some (f 4), some (f 5), some (f 6), some .pinf]
def scs : List Sc := [f 5, f (-1), f 0, f 1, .ninf]

/-- **Obligation 3** [MC-bounded]: 3 × 3 × 2 × 2 option combinations × 5 member states × 5
scores (absent, below, equal, above the new score, `+∞`; increments of either sign, zero and
`−∞`, which gives `NaN` against `+∞`). Reply, resulting score, untouched other member, kept
expiry, record count and replay all match the table. -/
theorem zadd_table :
    conds.all (fun c => cmps.all (fun p => bools.all (fun ch => bools.all (fun i =>
      olds.all (fun o => scs.all (fun s => checkOne c p ch i o s)))))) = true := by
  decide +kernel

/-! ## Obligation 2: order and ranges on every small sorted set -/

def scores3 : List Sc := [.ninf, f 0, .pinf]
def mems3 : List Mem := [[97], [97, 98], [98]]

/-- Every sorted set over the members `a`, `ab`, `b` (a proper prefix pair included) with
scores in `{−∞, 0, +∞}`: `4³ − 1 = 63` non-empty sets. -/
def sets3 : List (List (Mem × Sc)) :=
  let opts : List (Option Sc) := none :: scores3.map some
  (opts.flatMap (fun x => opts.flatMap (fun y => opts.map (fun z => [x, y, z])))).filterMap (fun os =>
    let l := (mems3.zip os).filterMap (fun p => p.2.map (fun x => (p.1, x)))
    if l.isEmpty then none else some l)

def stOf (l : List (Mem × Sc)) : St := ⟨[(0, ⟨.z l, none⟩)], 0, true⟩

def bounds : List SB := scores3.flatMap (fun x => [⟨x, false⟩, ⟨x, true⟩])

def sortedStrict : List (Mem × Sc) → Bool
  | x :: y :: t => prec x y && sortedStrict (y :: t)
  | _ => true

def lemmasOn (l : List (Mem × Sc)) : Bool :=
  let s := stOf l
  let n : Int := l.length
  -- I9: the full listing is strictly ≺-sorted and is a permutation of the set
  (match zrange s 0 (.index 0 (-1)) false none true with
    | .ps e => sortedStrict e && decide (e.length = l.length) && l.all (fun p => e.contains p)
    | _ => false) &&
  -- zrank + zrevrank = card − 1
  l.all (fun p => match zrank s 0 p.1 false false, zrank s 0 p.1 true false with
    | .int r, .int r' => decide (r + r' = n - 1)
    | _, _ => false) &&
  -- zrange(r, r) is the member whose rank is r (normalised)
  ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int).all (fun r =>
    let r' := if r < 0 then r + n else r
    decide (zrange s 0 (.index r r) false none false =
      .ms ((l.filter (fun p => zrank s 0 p.1 false false == .int r')).map Prod.fst))) &&
  -- zcount = |zrange BYSCORE|; REV with swapped bounds is the reverse; LIMIT composes with REV
  bounds.all (fun lo => bounds.all (fun hi =>
    match zcount s 0 lo hi, zrange s 0 (.score lo hi) false none false,
        zrange s 0 (.score hi lo) true none false with
    | .int c, .ms fwd, .ms bwd =>
      decide (c = fwd.length) && decide (bwd = fwd.reverse) &&
      ([(0, (-1 : Int)), (1, 1), (0, 2)] : List (Nat × Int)).all (fun oc =>
        decide (zrange s 0 (.score hi lo) true (some oc) false =
          .ms (if oc.2 < 0 then fwd.reverse.drop oc.1 else (fwd.reverse.drop oc.1).take oc.2.toNat)))
    | _, _, _ => false))

/-- **Obligation 2** [MC-bounded] on all 63 sets: I9 ordering, `zrank + zrevrank = card − 1`,
`zrange(r, r)` is the member of rank `r`, `zcount = |zrange BYSCORE|`, REV and LIMIT compose. -/
theorem order_lemmas : sets3.all lemmasOn = true := by decide +kernel

/-- `norm` against an independent reading: index `i ∈ [0, n)` is selected iff
`a₁ ≤ i ≤ b₁`, with `a₁`, `b₁` the negative-index translations (SPEC §4.3, [ZRANGE]'s three
sentences), for `a, b ∈ [−6, 6]`, `n ∈ [0, 4]` [MC-bounded]. -/
theorem norm_ok :
    (List.range 13).all (fun i => (List.range 13).all (fun j => (List.range 5).all (fun n =>
      let a : Int := (i : Int) - 6
      let b : Int := (j : Int) - 6
      let a1 := if a < 0 then a + n else a
      let b1 := if b < 0 then b + n else b
      slice (List.range n) (norm a b n) ==
        (List.range n).filter (fun (x : Nat) => decide (a1 ≤ (x : Int)) && decide ((x : Int) ≤ b1))))) = true := by
  decide +kernel

/-! ## Obligation 4: key lifecycle and the EXPIRE option table -/

def L0 : St := ⟨[], 5000, true⟩
def L1 := zadd L0 Z .none .none false false [(f 1, ma), (f 2, mb)]
def L2 := pexpire L1.2.1 Z 3000 .none
def L3 := zadd L2.2.1 Z .none .none false false [(f 3, mc)]
def L4 := zrem L3.2.1 Z [ma, mb, mc, md]
def L5 := zadd L4.2.1 Z .none .none false false [(f 1, ma)]
def L6 := pexpire L5.2.1 Z 3000 .none
def L7 := set L6.2.1 Z 9
def L8 := zadd L7.2.1 S .none .none false false [(f 1, ma)]
def L9 := pexpire L8.2.1 S 3000 .none
def L10 := zpop L9.2.1 S false 5
def L11 := zadd L10.2.1 S .none .none false false [(f 1, ma)]

/-- [MC] on one trace: `zadd` keeps the timeout; emptying by `zrem` or `zpop` deletes the key
and its timeout (`zrem` counts only present members); `set` clears the timeout. -/
theorem lifecycle :
    pttl L3.2.1 Z = .int 3000 ∧ L4.1 = .ret (.int 3) ∧ existsK L4.2.1 Z = .int 0 ∧
    ttl L5.2.1 Z = .int (-1) ∧ ttl L7.2.1 Z = .int (-1) ∧ typeK L7.2.1 Z = .typ 2 ∧
    L10.1 = .ret (.pairs [(ma, f 1)]) ∧ existsK L10.2.1 S = .int 0 ∧ ttl L11.2.1 S = .int (-1) := by
  decide +kernel

/-- The EXPIRE options, written as a table by hand: `cur` (none = no timeout) against
`new`; `true` = set. -/
def etable : EOpt → Option Int → Int → Bool
  | .none, _, _ => true
  | .nx, none, _ => true
  | .nx, some _, _ => false
  | .xx, none, _ => false
  | .xx, some _, _ => true
  | .gt, none, _ => false
  | .gt, some c, n => decide (c < n)
  | .lt, none, _ => true
  | .lt, some c, n => decide (n < c)

def eState (cur : Option Int) : St := ⟨[(tKey, ⟨.s 1, cur⟩)], 10000, true⟩

def echeck (o : EOpt) (cur : Option Int) (ms : Int) : Bool :=
  let st := eState cur
  let (out, st', rs) := pexpire st tKey ms o
  let setp := etable o cur (10000 + ms)
  decide (out = .ret (.int (if setp then 1 else 0))) &&
    (if !setp then decide (get st'.db tKey = get st.db tKey) && rs.isEmpty
     else if ms ≤ 0 then decide (get st'.db tKey = none) && decide (rs = [.del tKey])
     else decide ((get st'.db tKey).map Ent.exp = some (some (10000 + ms))) &&
       decide (rs = [.setexp tKey (10000 + ms)]))

/-- **Obligation 4** [MC-bounded]: every option × `cur ∈ {none, 14000, 15000, 16000}` ×
`ms ∈ {−5, 0, 4000, 5000, 6000}`: reply, effect (non-positive deletes, returns 1) and record
(absolute time) match; an absent key gives 0. -/
theorem expire_table :
    ([.none, .nx, .xx, .gt, .lt] : List EOpt).all (fun o =>
      ([none, some 14000, some 15000, some 16000] : List (Option Int)).all (fun c =>
        ([-5, 0, 4000, 5000, 6000] : List Int).all (fun ms => echeck o c ms))) = true ∧
    (pexpire L0 Z 100 .none).1 = .ret (.int 0) := by
  decide +kernel

/-! ## Obligation 5: expiry, in general -/

/-- **Reclaim is invisible** (I4) [MC, general]: `reclaim(K)` leaves the view unchanged, and
`now`, `up`; every observer above reads only `lv`, `now` and `up`. -/
theorem view_reclaimK (s : St) (K : List Nat) : view (reclaimK s K) = view s := by
  simp only [view, reclaimK, List.filter_filter]
  apply List.filter_congr
  intro p _
  cases h : liveAt s.now p.2 <;> simp

theorem lv_reclaimK (s : St) (K : List Nat) (k : Nat) : lv (reclaimK s K) k = lv s k := by
  unfold lv; rw [view_reclaimK]

theorem reclaimK_now_up (s : St) (K : List Nat) :
    (reclaimK s K).now = s.now ∧ (reclaimK s K).up = s.up := ⟨rfl, rfl⟩

/-- The same for the lazy reclaim inside a write. -/
theorem view_reclaim1 (s : St) (k : Nat) : view (reclaim1 s k).1 = view s := by
  unfold reclaim1
  dsimp only
  split
  · simp only [view, List.filter_filter]
    apply List.filter_congr
    intro p _
    cases h : liveAt s.now p.2 <;> simp
  · rfl

/-! ### P2: `ttl` without division (the split-time representation) -/

/-- The three-way case of PREDICTION P2. -/
def delta (d : Int) : Int := if d < 0 then -1 else if d < 1000 then 0 else 1

/-- [MC, general] With `e = 1000·e₁ + e₀`, `t = 1000·t₁ + t₀` and `0 ≤ e₀, t₀ < 1000`:
`⌊(e − t + 500)/1000⌋ = e₁ − t₁ + δ(e₀ − t₀ + 500)`. No division is needed at query time. -/
theorem ttl_split (e t e1 e0 t1 t0 : Int) (he : e = 1000 * e1 + e0) (h0 : 0 ≤ e0) (h1 : e0 < 1000)
    (ht : t = 1000 * t1 + t0) (h2 : 0 ≤ t0) (h3 : t0 < 1000) :
    (e - t + 500) / 1000 = e1 - t1 + delta (e0 - t0 + 500) := by
  unfold delta
  split
  · omega
  · split <;> omega

/-- [MC, general] The witnessed quotient of `tick`/`pexpire`: the guard
`1000·q ≤ t < 1000·q + 1000` admits exactly `q = t / 1000`. -/
theorem quot_guard (t q : Int) : (1000 * q ≤ t ∧ t < 1000 * q + 1000) ↔ q = t / 1000 := by
  omega

/-- [MC, general] `expire(k, s)` needs no witness: `e₁ = t₁ + s`, `e₀ = t₀`. -/
theorem expire_split (t t1 t0 sec : Int) (ht : t = 1000 * t1 + t0) :
    t + 1000 * sec = 1000 * (t1 + sec) + t0 := by
  omega

/-! ## Obligation 6: absolute expiry in records; time flows while down (part B step 4) -/

def B0 : St := ⟨[(2, ⟨.z [(ma, f 1)], none⟩)], 2000950, true⟩
def B4 := pexpire B0 2 5000 .none

/-- [MC] The record holds the absolute time 2 005 950; replay after a restart at 2 010 000
gives a non-live key (`zcard` 0, `ttl` −2). -/
theorem partB_absolute :
    B4.2.2 = [.setexp 2 2005950] ∧
    zcard ⟨applyAll B0.db B4.2.2, 2010000, true⟩ 2 = .int 0 ∧
    ttl ⟨applyAll B0.db B4.2.2, 2010000, true⟩ 2 = .int (-2) := by
  decide +kernel

/-! ## Obligation 9(c): relative expiry in records would be wrong -/

/-- The rejected design: the record keeps the **relative** timeout, applied at replay time. -/
def applyRel (now : Int) (d : DB) (k : Nat) (ms : Int) : DB :=
  match get d k with
  | some en => put d k (some { en with exp := some (now + ms) })
  | none => d

/-- [MC] Counterexample 9(c): replayed at 2 010 000, the relative record makes the key live
again (`zcard` 1), while the key expired at 2 005 950 ([EXP]: "the time is flowing even when
the Redis instance is not active"). -/
theorem cex_relative_expiry :
    zcard ⟨applyRel 2010000 B0.db 2 5000, 2010000, true⟩ 2 = .int 1 ∧
    zcard ⟨applyAll B0.db B4.2.2, 2010000, true⟩ 2 = .int 0 := by
  decide +kernel

/-! ## Obligation 9(d): without A-clock, reclaim becomes observable -/

def D0 : St := ⟨[(3, ⟨.z [(ma, f 1)], some 1000⟩), (4, ⟨.z [(mb, f 1)], some 1000⟩)], 500, true⟩
def D1 : St := tick D0 2000
def D2 : St := reclaimK D1 [3]
def D3 : St := tick D2 900

/-- [MC] Counterexample 9(d): two keys expire at 1000; at 2000 one of them is reclaimed. If the
clock then moves back to 900 (violating A-clock), the unreclaimed key is live again and the
reclaimed one is not, so the replies depend on `reclaim`, which I4 says they never do. -/
theorem cex_clock_regression :
    zcard D1 3 = .int 0 ∧ zcard D1 4 = .int 0 ∧
    zcard D3 3 = .int 0 ∧ zcard D3 4 = .int 1 ∧
    zcard (tick D1 900) 3 = .int 1 := by
  decide +kernel

#print axioms partA_writes
#print axioms zadd_table
#print axioms order_lemmas
#print axioms view_reclaimK
#print axioms ttl_split
#print axioms quot_guard

end Quintessence.Validation.Real.Redis.Cmd
