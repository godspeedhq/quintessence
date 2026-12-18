/-!
# Real-structure test R-3 (RocksDB): read function = replay; compaction preservation; §11

Status: standalone S-level model of `validation/real-structures/rocksdb/SPEC.md` §3.1, §4.9 and
§11 for **one column family** (families are independent: every head carries the family id, and
the cross-family facts are in `Recovery.lean`). Keys are `Nat` (only their order matters for
range tombstones), values are byte strings with `UInt64AddOperator` (`Merge.lean`, whose definitions are repeated here).

* `walk`: the read function of SPEC §3.1 — newest first, stack merge operands, stop at the first
  base (`Put`, `Del`, `SDel`, a covering range tombstone) or the end.
* `replay`: the replay denotation — apply every command oldest first to the empty map.
* `read_eq_replay` (general): they agree, for every key and every snapshot point `p`.
* `collapse_ok` (general): replacing a segment of one key's point entries by one base entry
  carrying the segment's value, at the segment's top seq, preserves every read at every `p`
  that does not split the segment (the snapshot-stripe rule of SPEC §4.9 / [MOI]).
* the counterexamples of obligations 2 and 3, and SPEC §11 part A, by `decide`.
-/

namespace Quintessence.Validation.Real.RocksDB.Read

/-! The merge operator, repeated verbatim from `Merge.lean` (that file is not built into an
`.olean`; each file here is checked standalone). -/

abbrev Bytes := List Nat

def W : Nat := 18446744073709551616

def encN : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => (n % 256) :: encN k (n / 256)

def enc (n : Nat) : Bytes := encN 8 n

def decLE : Bytes → Nat
  | [] => 0
  | b :: t => b + 256 * decLE t

def dec (s : Bytes) : Nat := if s.length = 8 then decLE s else 0

def decO : Option Bytes → Nat
  | none => 0
  | some s => dec s

def mergeOp (e : Option Bytes) (v : Bytes) : Bytes := enc (decO e + dec v)

def foldOps : Option Bytes → List Bytes → Option Bytes
  | b, [] => b
  | b, d :: ds => foldOps (some (mergeOp b d)) ds

inductive Cmd
  | put (k : Nat) (v : Bytes)
  | del (k : Nat)
  | sdel (k : Nat)
  | merge (k : Nat) (d : Bytes)
  | rdel (b e : Nat)
  deriving DecidableEq, Repr

/-- One replay step for key `k`. `SDel` in its defined use acts as `Del` ([SD]). -/
def step (k : Nat) (r : Option Bytes) : Cmd → Option Bytes
  | .put k' v => if k' = k then some v else r
  | .del k' => if k' = k then none else r
  | .sdel k' => if k' = k then none else r
  | .merge k' d => if k' = k then some (mergeOp r d) else r
  | .rdel b e => if b ≤ k ∧ k < e then none else r

def replay (k : Nat) (l : List Cmd) : Option Bytes := l.foldl (step k) none

/-- The read function of SPEC §3.1 over a newest-first list, with the operand stack `acc`
(oldest first). -/
def walk (k : Nat) : List Cmd → List Bytes → Option Bytes
  | [], acc => foldOps none acc
  | c :: cs, acc =>
    match c with
    | .put k' v => if k' = k then foldOps (some v) acc else walk k cs acc
    | .del k' => if k' = k then foldOps none acc else walk k cs acc
    | .sdel k' => if k' = k then foldOps none acc else walk k cs acc
    | .merge k' d => if k' = k then walk k cs (d :: acc) else walk k cs acc
    | .rdel b e => if b ≤ k ∧ k < e then foldOps none acc else walk k cs acc

theorem walk_eq (k : Nat) : ∀ (l : List Cmd) (acc : List Bytes),
    walk k l acc = foldOps (replay k l.reverse) acc
  | [], acc => rfl
  | c :: cs, acc => by
    have hr : replay k (c :: cs).reverse = step k (replay k cs.reverse) c := by
      simp [replay, List.foldl_append]
    rw [hr]
    cases c with
    | put k' v => by_cases h : k' = k <;> simp [walk, step, h, walk_eq k cs]
    | del k' => by_cases h : k' = k <;> simp [walk, step, h, walk_eq k cs]
    | sdel k' => by_cases h : k' = k <;> simp [walk, step, h, walk_eq k cs]
    | merge k' d =>
      by_cases h : k' = k
      · simp only [walk, step, h, ite_true, walk_eq k cs]; rfl
      · simp [walk, step, h, walk_eq k cs]
    | rdel b e => by_cases h : b ≤ k ∧ k < e <;> simp [walk, step, h, walk_eq k cs]

/-- A log: the command with seq `s` is at position `s − 1`. `read k p log` reads at snapshot
point `p` (only seqs `≤ p`). -/
def read (k p : Nat) (log : List Cmd) : Option Bytes := walk k (log.take p).reverse []

/-- **Obligation 1 (core), in general:** the read function equals the replay denotation, at
every key and every snapshot point. -/
theorem read_eq_replay (k p : Nat) (log : List Cmd) : read k p log = replay k (log.take p) := by
  simp [read, walk_eq, foldOps]

/-! ## Entries with explicit seqs, and the stripe-collapse rule -/

abbrev Entry := Nat × Cmd

def readE (k p : Nat) (h : List Entry) : Option Bytes :=
  replay k ((h.filter (fun e => decide (e.1 ≤ p))).map Prod.snd)

def pointOf : Cmd → Option Nat
  | .put k _ => some k
  | .del k => some k
  | .sdel k => some k
  | .merge k _ => some k
  | .rdel _ _ => none

def baseOf (k : Nat) : Option Bytes → Cmd
  | none => .del k
  | some v => .put k v

theorem step_other {k k' : Nat} {c : Cmd} (hc : pointOf c = some k) (hk : k' ≠ k)
    (r : Option Bytes) : step k' r c = r := by
  cases c <;> simp_all [pointOf, step] <;> omega

theorem foldl_other {k k' : Nat} (hk : k' ≠ k) : ∀ (l : List Cmd), (∀ c ∈ l, pointOf c = some k) →
    ∀ r, l.foldl (step k') r = r
  | [], _, r => rfl
  | c :: cs, h, r => by
    simp only [List.foldl_cons]
    rw [step_other (h c (by simp)) hk, foldl_other hk cs (fun c hc => h c (by simp [hc]))]

theorem pointOf_base (k : Nat) (v : Option Bytes) : pointOf (baseOf k v) = some k := by
  cases v <;> rfl

theorem step_base (k : Nat) (r v : Option Bytes) : step k r (baseOf k v) = v := by
  cases v <;> simp [baseOf, step]

/-- **Stripe collapse (obligation 3, general):** `seg` holds only point entries of key `k`;
it is replaced by the single entry `(s, base)` carrying the value of `pre ++ seg` for `k`. Every
key's read at every `p` that does not split the segment is unchanged: either the whole of
`pre`, `seg` and `s` is `≤ p`, or nothing of `seg` and not `s`. -/
theorem collapse_ok (k s p k' : Nat) (pre seg post : List Entry)
    (hseg : ∀ e ∈ seg, pointOf e.2 = some k)
    (hp : ((∀ e ∈ pre, e.1 ≤ p) ∧ (∀ e ∈ seg, e.1 ≤ p) ∧ s ≤ p) ∨
          ((∀ e ∈ seg, ¬ e.1 ≤ p) ∧ ¬ s ≤ p)) :
    readE k' p (pre ++ seg ++ post) =
      readE k' p (pre ++ (s, baseOf k (replay k ((pre ++ seg).map Prod.snd))) :: post) := by
  unfold readE
  rcases hp with ⟨hpre, hsg, hs⟩ | ⟨hsg, hs⟩
  · have e1 : pre.filter (fun e => decide (e.1 ≤ p)) = pre := List.filter_eq_self.2 (by simpa using hpre)
    have e2 : seg.filter (fun e => decide (e.1 ≤ p)) = seg := List.filter_eq_self.2 (by simpa using hsg)
    simp only [List.filter_append, List.filter_cons, e1, e2, decide_eq_true hs, ite_true,
      List.map_append, List.map_cons, replay, List.foldl_append, List.foldl_cons]
    congr 1
    by_cases hk : k' = k
    · subst hk; rw [step_base]
    · rw [step_other (pointOf_base _ _) hk,
        foldl_other hk _ (by
          intro c hc
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
          exact hseg e he)]
  · have e2 : seg.filter (fun e => decide (e.1 ≤ p)) = [] := List.filter_eq_nil_iff.2 (by simpa using hsg)
    simp [List.filter_append, e2, hs]

/-! ## SPEC §11, family 0 (keys `a = 1`, `b = 2`, `c = 3`, range end `"c"` = 3)

Seqs as in SPEC §11 (seq 3 belongs to family 1 and is a no-op here). -/

def a : Nat := 1
def b : Nat := 2
def c : Nat := 3

def zz : Bytes := [122, 122]

/-- Family 0's commands by seq 1..9 (seq 3 is family 1's `put "m" "x"`: absent here; it is
modelled as a range delete of the empty range, a no-op for every key). -/
def log0 : List Cmd :=
  [.put a (enc 1), .merge a (enc 2), .rdel 0 0, .merge b (enc 5), .rdel a c, .merge a (enc 7),
   .merge a (enc (W - 1)), .put c zz, .merge c (enc 1)]

def withSeq (l : List Cmd) : List Entry := (l.zipIdx 1).map (fun x => (x.2, x.1))

/-- Keys visible at `p` in `[lo, hi)`, over the key universe `0..4`, in key order. -/
def scanAt (p lo hi : Nat) (h : List Entry) : List (Nat × Bytes) :=
  ((List.range 5).filter (fun k => lo ≤ k ∧ k < hi)).filterMap
    (fun k => (readE k p h).map (fun v => (k, v)))

theorem example_partA :
    -- step 2: a = 3; step 3: b = 5 (no base)
    read a 2 log0 = some (enc 3) ∧ read b 4 log0 = some (enc 5) ∧
    -- step 5: after delete_range [a, c): a, b gone; at S (p = 4): 3 and 5
    read a 5 log0 = none ∧ read b 5 log0 = none ∧
    read a 4 log0 = some (enc 3) ∧ read b 4 log0 = some (enc 5) ∧
    -- step 6: the range tombstone is the base: 0 + 7
    read a 6 log0 = some (enc 7) ∧
    -- step 8: wrap: 7 + (2⁶⁴ − 1) ≡ 6
    read a 8 log0 = some (enc 6) ∧
    -- step 9: malformed base "zz" counts 0
    read c 9 log0 = some (enc 1) ∧
    -- step 10: scan [0, 4) at p = 9
    scanAt 9 0 4 (withSeq log0) = [(a, enc 6), (c, enc 1)] := by
  decide +kernel

/-- Step 11: the L0 file holds seqs 1, 2, 4, 5, 6 of family 0 (seq 3 is family 1's); after
`release_snapshot(S)` the only live points are the iterator `I` (p = 9) and `last_seq`. The
compaction output is the single entry `(6, Put a [7])`. Every key's read is preserved at every
`p ≥ 6` (checked for `p ∈ {6, …, 9}`, the points that exist), and the collapse is **not** sound
across the released snapshot (p = 4): obligation 2's cross-stripe counterexample. -/
def before : List Entry :=
  [(1, .put a (enc 1)), (2, .merge a (enc 2)), (4, .merge b (enc 5)), (5, .rdel a c),
   (6, .merge a (enc 7)), (7, .merge a (enc (W - 1))), (8, .put c zz), (9, .merge c (enc 1))]

def after : List Entry :=
  [(6, .put a (enc 7)), (7, .merge a (enc (W - 1))), (8, .put c zz), (9, .merge c (enc 1))]

theorem compaction_step11 :
    (∀ p ∈ [6, 7, 8, 9], ∀ k ∈ [0, 1, 2, 3, 4], readE k p after = readE k p before) ∧
    -- across the stripe (S at p = 4 still live): a and b change
    readE a 4 before = some (enc 3) ∧ readE a 4 after = none ∧
    readE b 4 before = some (enc 5) ∧ readE b 4 after = none := by
  decide +kernel

/-- Obligation 3's counterexamples. (i) Dropping a point tombstone that is **not** bottom-most
resurrects the value below it. (ii) Dropping a version visible to a live snapshot changes
`snap`. (iii) Collapsing operands across a snapshot changes `snap` (merge-only stripe). -/
theorem cex_drop :
    -- (i) L1 holds (1, Put a [1]); L0 holds (2, Del a); a compaction of L0 alone drops the Del
    readE a 2 [(1, .put a (enc 1)), (2, .del a)] = none ∧
    readE a 2 [(1, .put a (enc 1))] = some (enc 1) ∧
    -- (ii) snapshot at p = 1 sees (1, Put a [1]); dropping it as "overwritten" changes snap
    readE a 1 [(1, .put a (enc 1)), (2, .put a (enc 2))] = some (enc 1) ∧
    readE a 1 [(2, .put a (enc 2))] = none ∧
    -- (iii) operands [1] @1 and [1] @2 combined to [2] @2 with a snapshot at 1
    readE a 1 [(1, .merge a (enc 1)), (2, .merge a (enc 1))] = some (enc 1) ∧
    readE a 1 [(2, .merge a (enc 2))] = none := by
  decide +kernel

#print axioms read_eq_replay
#print axioms collapse_ok
#print axioms example_partA
#print axioms compaction_step11
#print axioms cex_drop

end Quintessence.Validation.Real.RocksDB.Read
