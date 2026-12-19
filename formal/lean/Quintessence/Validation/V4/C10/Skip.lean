/-!
# V4-C10: indexable skip list, span bookkeeping (reference model)

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

A list with `M` levels is `List (List (Nat × Nat))` (level 1 first). Each level is the
sequence of `(key, span)` where `span` is the span of the pointer **into** that node
(`pos(node) − pos(previous node at this level)`; the header has position 0). Spans of pointers
to NIL are derived (`n + 1 − pos(last)`), as in the construction.

`canon c` is the list determined by a sorted key/level assignment `c` (I1, I2 by definition).
The operations below are the **incremental** algorithms the construction uses: each level is
updated locally from the old spans and the rank, never rebuilt.

Machine-checked:
* `exhaustive`: for every assignment of levels {absent, 1, 2, 3} to the keys {1, 2, 3, 4}
  (256 configurations): incremental `insert` (each absent key, each level), `delete` (each
  present key), `split` (each cut point 1..5) and `concat` of the split halves give exactly
  `canon` of the changed assignment (so I1–I4 and the spans are maintained); the top-down
  walks `rankW` and `selW` agree with the specification; `select(rank(k)+1) = k` for every
  present key (obligation 4).
* `example_run`: the challenge's example (MaxLevel 3), every pointer list, span and answer.
-/

namespace Quintessence.Validation.V4.C10

abbrev Lvl := List (Nat × Nat)
abbrev SL := List Lvl

def M : Nat := 3

/-- Positions-and-levels assignment → canonical structure. `c` is sorted by key. -/
def canonLvl (c : List (Nat × Nat)) (i : Nat) : Lvl :=
  let rec go : List (Nat × Nat) → Nat → Nat → Lvl
    | [], _, _ => []
    | (k, l) :: t, pos, last =>
      if i ≤ l then (k, pos + 1 - last) :: go t (pos + 1) (pos + 1) else go t (pos + 1) last
  go c 0 0

def canon (c : List (Nat × Nat)) : SL := (List.range M).map fun j => canonLvl c (j + 1)

/-- Incremental insert into one level; `r` = rank of `k`; `here` iff `lvl(k) ≥ i`;
`acc` = position of the previous node. -/
def insLvl (k r : Nat) (here : Bool) : Lvl → Nat → Lvl
  | [], acc => if here then [(k, r + 1 - acc)] else []
  | (b, s) :: t, acc =>
    if k < b then
      (if here then (k, r + 1 - acc) :: (b, acc + s - r) :: t else (b, s + 1) :: t)
    else (b, s) :: insLvl k r here t (acc + s)

/-- Incremental delete from one level. -/
def delLvl (k : Nat) : Lvl → Lvl
  | [] => []
  | (b, s) :: t =>
    if b = k then (match t with
      | [] => []
      | (c, s2) :: t2 => (c, s + s2 - 1) :: t2)
    else if k < b then (b, s - 1) :: t
    else (b, s) :: delLvl k t

def rankSpec (sl : SL) (k : Nat) : Nat := ((sl.headD []).filter (fun p => p.1 < k)).length

def insert (sl : SL) (k l : Nat) : SL :=
  let r := rankSpec sl k
  (List.range M).map fun j => insLvl k r (decide (j + 1 ≤ l)) (sl.getD j []) 0

def delete (sl : SL) (k : Nat) : SL := sl.map (delLvl k)

/-- Split one level at `k` (keys `< k` stay, the rest move); the first moved node's span is
re-based on the new header: `pos(b) − r`. -/
def splitR (k r : Nat) : Lvl → Nat → Lvl
  | [], _ => []
  | (b, s) :: t, acc => if k ≤ b then (b, acc + s - r) :: t else splitR k r t (acc + s)

def split (sl : SL) (k : Nat) : SL × SL :=
  let r := rankSpec sl k
  (sl.map (fun lv => lv.filter (fun p => p.1 < k)), sl.map (fun lv => splitR k r lv 0))

def sumS (lv : Lvl) : Nat := (lv.map Prod.snd).foldl (· + ·) 0

/-- Concatenate one level: `R`'s first span is re-based by `nL − pos(last of L at this level)`. -/
def catLvl (nL : Nat) (a b : Lvl) : Lvl :=
  match b with
  | [] => a
  | (x, s) :: t => a ++ (x, s + nL - sumS a) :: t

def concat (L R : SL) : SL :=
  let nL := (L.headD []).length
  (List.range M).map fun j => catLvl nL (L.getD j []) (R.getD j [])

/-- Top-down rank walk. At each level from the top, move right while the next node's key is
`< k`, accumulating positions; return the final position and the number of right moves. -/
def advR (k p : Nat) : Lvl → Nat → Nat × Nat
  | [], _ => (p, 0)
  | (b, s) :: t, acc =>
    let q := acc + s
    if q ≤ p then advR k p t q
    else if b < k then let r := advR k q t q; (r.1, r.2 + 1)
    else (p, 0)

def rankW (sl : SL) (k : Nat) : Nat :=
  (sl.reverse).foldl (fun p lv => (advR k p lv 0).1) 0

/-- Top-down select walk: move right while the accumulated position stays `≤ i`. -/
def advS (i : Nat) (p : Nat × Option Nat) : Lvl → Nat → Nat × Option Nat
  | [], _ => p
  | (b, s) :: t, acc =>
    let q := acc + s
    if q ≤ p.1 then advS i p t q
    else if q ≤ i then advS i (q, some b) t q
    else p

def selW (sl : SL) (i : Nat) : Option Nat :=
  let r := (sl.reverse).foldl (fun p lv => advS i p lv 0) (0, none)
  if r.1 = i ∧ 1 ≤ i then r.2 else none

/-! ## Exhaustive check over keys {1,2,3,4}, levels {absent,1,2,3} -/

def cfg (m : Nat) : List (Nat × Nat) :=
  ([1, 2, 3, 4].filterMap fun k =>
    let d := (m / 4 ^ (k - 1)) % 4
    if d = 0 then none else some (k, d))

def keys (c : List (Nat × Nat)) : List Nat := c.map Prod.fst

def insC (c : List (Nat × Nat)) (k l : Nat) : List (Nat × Nat) :=
  (c.filter (fun p => p.1 < k)) ++ [(k, l)] ++ (c.filter (fun p => k < p.1))

def chk1 (m : Nat) : Bool :=
  let c := cfg m
  let s := canon c
  let ks := keys c
  let n := ks.length
  -- insert / delete
  ([1, 2, 3, 4].all fun k =>
    if ks.contains k then delete s k == canon (c.filter (fun p => p.1 ≠ k))
    else [1, 2, 3].all fun l => insert s k l == canon (insC c k l)) &&
  -- split and concat
  ([1, 2, 3, 4, 5].all fun k =>
    let p := split s k
    p.1 == canon (c.filter (fun q => q.1 < k)) &&
    p.2 == canon (c.filter (fun q => k ≤ q.1)) &&
    concat p.1 p.2 == s) &&
  -- rank and select walks
  ([0, 1, 2, 3, 4, 5].all fun k => rankW s k == (ks.filter (· < k)).length) &&
  ((List.range (n + 2)).all fun i =>
    selW s i == (if 1 ≤ i ∧ i ≤ n then ks[i - 1]? else none)) &&
  (ks.all fun k => selW s (rankW s k + 1) == some k)

set_option maxRecDepth 100000 in
theorem exhaustive : (List.range 256).all chk1 = true := by decide

/-! ## The example run -/

def ex : SL := canon [(10, 1), (20, 3), (30, 1), (40, 2), (50, 1)]

/-- Built incrementally in the challenge's insertion order. -/
def exInc : SL :=
  insert (insert (insert (insert (insert (canon []) 10 1) 20 3) 30 1) 40 2) 50 1

/-- Spans of a level including the derived span to NIL. -/
def withNil (n : Nat) (lv : Lvl) : List Nat := (lv.map Prod.snd) ++ [n + 1 - sumS lv]

def rangeCount (s : SL) (a b : Nat) : Nat := rankW s (b + 1) - rankW s a

theorem example_run :
    exInc = ex ∧
    -- steps 1-3: pointer lists and spans (with the derived NIL span), each summing to n + 1 = 6
    (ex.getD 0 []).map Prod.fst = [10, 20, 30, 40, 50] ∧ withNil 5 (ex.getD 0 []) = [1, 1, 1, 1, 1, 1] ∧
    (ex.getD 1 []).map Prod.fst = [20, 40] ∧ withNil 5 (ex.getD 1 []) = [2, 2, 2] ∧
    (ex.getD 2 []).map Prod.fst = [20] ∧ withNil 5 (ex.getD 2 []) = [2, 4] ∧
    -- step 4
    rankW ex 30 = 2 ∧ rankW ex 35 = 3 ∧ selW ex 4 = some 40 ∧ rangeCount ex 15 45 = 3 ∧
    selW ex 6 = none ∧ (ex.getD 0 []).any (fun p => p.1 = 30) = true ∧
    -- step 5: delete(20)
    ((delete ex 20).getD 0 []).map Prod.fst = [10, 30, 40, 50] ∧
    withNil 4 ((delete ex 20).getD 0 []) = [1, 1, 1, 1, 1] ∧
    ((delete ex 20).getD 1 []).map Prod.fst = [40] ∧ withNil 4 ((delete ex 20).getD 1 []) = [3, 2] ∧
    (delete ex 20).getD 2 [] = [] ∧ withNil 4 ((delete ex 20).getD 2 []) = [5] ∧
    selW (delete ex 20) 2 = some 30 ∧ ((delete ex 20).getD 0 []).any (fun p => p.1 = 20) = false ∧
    -- step 6: split(35), concat in the wrong and the right order
    ((split (delete ex 20) 35).1.getD 0 []).map Prod.fst = [10, 30] ∧
    ((split (delete ex 20) 35).2.getD 0 []).map Prod.fst = [40, 50] ∧
    ¬ (50 < 10) ∧
    concat (split (delete ex 20) 35).1 (split (delete ex 20) 35).2 = delete ex 20 := by decide

#print axioms exhaustive
#print axioms example_run

end Quintessence.Validation.V4.C10
