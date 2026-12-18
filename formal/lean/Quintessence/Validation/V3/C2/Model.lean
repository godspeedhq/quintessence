/-!
# V3-C2: cuckoo filter with deletion and victim slot — S-level model

Status: **Machine-checked** (no `sorry`, no `native_decide`). This file is challenge-specific and
does **not** import the C-5 machine: it is the S-level (FS-13) semantics of the construction in
`validation/results/round3/V3-C2.md`, used to discharge the challenge's own obligations 1–3, 5
and the counting part of 6, and to reproduce the example run.

* `alt` and the involution (obligation 2, invariant 2): `alt_invol`, `alt_lt`.
* The candidate pair is closed under `alt` (`cand_alt`) and is determined by any one member and
  the fingerprint (`cands_iff`, `cands_eq`). These are what eviction and deletion need.
* A **ghost** model: the physical filter is the multiset of entries `(vic, loc, fp)`; the ghost
  additionally labels each entry with the inserted item that owns it. Steps: `place` (insert a
  new copy at a candidate, in a bucket or as the victim), `move` (an eviction kick, victim
  parking, victim re-insertion: a copy moves between its two candidates), `del` (a
  contract-respecting delete that physically removes *any* entry matching `x`, relabelling if
  that entry belonged to a colliding item). `inv_reach`: every reachable ghost state satisfies
  invariant 1. `no_false_negatives`: every represented copy is found by `lookup`
  (obligations 1 and 3). `lookup_phys`: `lookup` reads only the physical entries; `lookup_perm`:
  slot order is not observable (obligation 5).
* The example run (concrete, `decide`): `ex_*`. The contract-violation trace of step 9
  (`ex_violation_false_negative`) and the duplicate-capacity instance (`dup_*`).
-/

namespace Quintessence.Validation.V3.C2

/-! ## Partial-key cuckoo hashing: `alt` and the involution -/

/-- `alt(i, a) = i XOR (a mod m)` with `m = 2^k`; `a` stands for `g(φ)`. -/
def alt (k i a : Nat) : Nat := i ^^^ (a % 2 ^ k)

theorem alt_invol (k i a : Nat) : alt k (alt k i a) a = i := by
  unfold alt; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem alt_lt {k i : Nat} (a : Nat) (h : i < 2 ^ k) : alt k i a < 2 ^ k :=
  Nat.xor_lt_two_pow h (Nat.mod_lt _ (Nat.two_pow_pos k))

/-- Hash parameters of S (h, fp, g are parameters of the challenge). -/
structure Hash (U : Type) where
  h : U → Nat
  fp : U → Nat
  g : Nat → Nat

variable {U : Type} (k : Nat) (hs : Hash U)

def i1 (x : U) : Nat := hs.h x % 2 ^ k
def i2 (x : U) : Nat := alt k (i1 k hs x) (hs.g (hs.fp x))

/-- `j ∈ {i1(x), i2(x)}`. -/
def cands (x : U) (j : Nat) : Prop := j = i1 k hs x ∨ j = i2 k hs x

/-- The candidate pair is closed under `alt` with the item's own fingerprint. -/
theorem cand_alt {x : U} {j : Nat} (h : cands k hs x j) :
    cands k hs x (alt k j (hs.g (hs.fp x))) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (alt_invol _ _ _)

/-- Any member of the pair, with the fingerprint, determines the pair. -/
theorem cands_iff {x : U} {j : Nat} (h : cands k hs x j) (j' : Nat) :
    cands k hs x j' ↔ (j' = j ∨ j' = alt k j (hs.g (hs.fp x))) := by
  unfold cands i2 at *
  rcases h with rfl | rfl
  · exact Iff.rfl
  · rw [alt_invol]; exact Or.comm

/-- Two items with equal fingerprints that share one candidate bucket share both. This is why a
delete may remove a colliding item's entry without breaking that item's lookup (obligation 3). -/
theorem cands_eq {x y : U} {j : Nat} (hf : hs.fp x = hs.fp y) (hx : cands k hs x j)
    (hy : cands k hs y j) (j' : Nat) : cands k hs x j' ↔ cands k hs y j' := by
  rw [cands_iff k hs hx, cands_iff k hs hy, hf]

/-! ## Ghost model (invariant 1, obligations 1, 3, 5) -/

/-- One represented copy: its owner (ghost), its index, and whether it sits in the victim slot. -/
structure Copy (U : Type) where
  item : U
  loc : Nat
  vic : Bool

/-- The physical entry of a copy: what the filter stores. -/
def Copy.phys (c : Copy U) : Bool × Nat × Nat := (c.vic, c.loc, hs.fp c.item)

/-- `lookup(x)` on physical entries: `fp(x)` in `B[i1] ∪ B[i2]`, or victim `(i, fp(x))` with
`i ∈ {i1, i2}`. -/
def lookupP (P : List (Bool × Nat × Nat)) (x : U) : Prop :=
  ∃ e ∈ P, e.2.2 = hs.fp x ∧ cands k hs x e.2.1

/-- Invariant 1: every copy sits at one of its owner's candidates. -/
def GInv (cs : List (Copy U)) : Prop := ∀ c ∈ cs, cands k hs c.item c.loc

/-- Ghost steps. Every S-outcome of insert (placement, an eviction chain of kicks, victim
parking) and of delete (removal of one matching entry, then victim re-insertion) is a sequence of
these steps on the ghost; the physical projection of each is the corresponding change of the
filter [IA; see V3-C2.md §3]. Capacity is irrelevant to invariant 1 and is not modelled here. -/
inductive GStep : List (Copy U) → List (Copy U) → Prop where
  /-- insert a new copy of `x` at a candidate, in a bucket or parked as the victim -/
  | place (cs : List (Copy U)) (x : U) (j : Nat) (v : Bool) (hj : cands k hs x j) :
      GStep cs (⟨x, j, v⟩ :: cs)
  /-- an eviction kick / victim parking / victim re-insertion: a copy moves to its own index or
  to `alt` of it, possibly changing slot kind -/
  | move (pre post : List (Copy U)) (c : Copy U) (j : Nat) (v : Bool)
      (hj : j = c.loc ∨ j = alt k c.loc (hs.g (hs.fp c.item))) :
      GStep (pre ++ c :: post) (pre ++ ⟨c.item, j, v⟩ :: post)
  /-- contract-respecting delete of `c.item`, which physically removes the matching entry `c`
  itself -/
  | delSelf (pre post : List (Copy U)) (c : Copy U) :
      GStep (pre ++ c :: post) (pre ++ post)
  /-- contract-respecting delete of `x := c.item` that physically removes the entry of another
  copy `d` with `fp(d.item) = fp(x)` at a candidate of `x`: the ghost hands `x`'s own entry to
  `d`'s owner. Physically: one entry `(d.vic, d.loc, fp x)` disappears. -/
  | delOther (a b e : List (Copy U)) (c d : Copy U) (hf : hs.fp d.item = hs.fp c.item)
      (hd : cands k hs c.item d.loc) :
      GStep (a ++ c :: b ++ d :: e) (a ++ ⟨d.item, c.loc, c.vic⟩ :: b ++ e)

theorem ginv_step {cs cs' : List (Copy U)} (hI : GInv k hs cs) (hS : GStep k hs cs cs') :
    GInv k hs cs' := by
  cases hS with
  | place cs x j v hj =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hj
    · exact hI c hc
  | move pre post c j v hj =>
    intro c' hc'
    have hc : cands k hs c.item c.loc := hI c (by simp)
    rcases List.mem_append.1 hc' with h | h
    · exact hI c' (List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · rcases hj with rfl | rfl
        · exact hc
        · exact cand_alt k hs hc
      · exact hI c' (by simp [h])
  | delSelf pre post c =>
    intro c' hc'
    rcases List.mem_append.1 hc' with h | h
    · exact hI c' (by simp [h])
    · exact hI c' (by simp [h])
  | delOther a b e c d hf hd =>
    intro c' hc'
    have hcI : cands k hs c.item c.loc := hI c (by simp)
    have hdI : cands k hs d.item d.loc := hI d (by simp)
    simp only [List.mem_append, List.mem_cons] at hc'
    rcases hc' with (h | rfl | h) | h
    · exact hI c' (by simp [h])
    · exact (cands_eq k hs hf.symm hd hdI c.loc).1 hcI
    · exact hI c' (by simp [h])
    · exact hI c' (by simp [h])

/-- Ghost states reachable from the empty filter. -/
inductive Reach : List (Copy U) → Prop where
  | nil : Reach []
  | step {cs cs'} : Reach cs → GStep k hs cs cs' → Reach cs'

theorem inv_reach {cs : List (Copy U)} (h : Reach k hs cs) : GInv k hs cs := by
  induction h with
  | nil => intro c hc; cases hc
  | step _ hS ih => exact ginv_step k hs ih hS

/-- `lookup` reads only the physical entries. -/
theorem lookup_phys (cs : List (Copy U)) (x : U) :
    lookupP k hs (cs.map (Copy.phys hs)) x ↔ ∃ c ∈ cs, hs.fp c.item = hs.fp x ∧ cands k hs x c.loc := by
  unfold lookupP
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Copy.phys hs c, List.mem_map.2 ⟨c, hc, rfl⟩, h⟩

/-- **Obligations 1 and 3 (no false negatives).** In every state reachable with only
contract-respecting deletes, every represented copy's owner is found, including after eviction
chains, with a parked victim, and after deletes of colliding items. -/
theorem no_false_negatives {cs : List (Copy U)} (h : Reach k hs cs) {c : Copy U} (hc : c ∈ cs) :
    lookupP k hs (cs.map (Copy.phys hs)) c.item :=
  (lookup_phys k hs cs c.item).2 ⟨c, hc, rfl, inv_reach k hs h c hc⟩

/-- **Obligation 5.** Slot order is not observable: `lookup` is invariant under any permutation
of the physical entries (in particular, within a bucket). -/
theorem lookup_perm {P P' : List (Bool × Nat × Nat)} (hp : P.Perm P') (x : U) :
    lookupP k hs P x ↔ lookupP k hs P' x := by
  unfold lookupP
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, hp.mem_iff.1 he, h⟩, fun ⟨e, he, h⟩ => ⟨e, hp.mem_iff.2 he, h⟩⟩

/-! ## Executable filter (one demonic resolution) and the example run

Buckets are lists (read as multisets: `cntB`), the victim is optional. Choices: placement tries
`i1` then `i2`; a kick evicts the **head** of the bucket (one admissible resolution of "a random
slot"); delete removes from `i1` first, then `i2`, then the victim, and then re-inserts the victim
by the same insertion procedure. -/

structure Flt where
  B : List (List Nat)
  vic : Option (Nat × Nat)
  deriving DecidableEq, Repr

structure Par where
  k : Nat
  b : Nat
  maxKicks : Nat

def getB (F : Flt) (i : Nat) : List Nat := F.B.getD i []
def setB (F : Flt) (i : Nat) (l : List Nat) : Flt := { F with B := F.B.set i l }
def cntB (F : Flt) (i φ : Nat) : Nat := (getB F i).count φ

def empty (p : Par) : Flt := ⟨List.replicate (2 ^ p.k) [], none⟩

/-- Eviction chain from bucket `i` carrying fingerprint `φ`, at most `n` kicks. -/
def kick (p : Par) (g : Nat → Nat) : Nat → Flt → Nat → Nat → Flt
  | 0, F, i, φ => { F with vic := some (i, φ) }
  | n + 1, F, i, φ =>
    match getB F i with
    | [] => setB F i [φ]
    | e :: rest =>
      let F' := setB F i (rest ++ [φ])
      let j := alt p.k i (g e)
      if (getB F' j).length < p.b then setB F' j (getB F' j ++ [e]) else kick p g n F' j e

/-- Place `φ` with first candidate `a` (and `alt a`); evict if both are full. -/
def place (p : Par) (g : Nat → Nat) (F : Flt) (a φ : Nat) : Flt :=
  let c := alt p.k a (g φ)
  if (getB F a).length < p.b then setB F a (getB F a ++ [φ])
  else if (getB F c).length < p.b then setB F c (getB F c ++ [φ])
  else kick p g p.maxKicks F a φ

inductive IRes where
  | ok (F : Flt)
  | full
  deriving DecidableEq, Repr

def insert (p : Par) (hs : Hash Nat) (F : Flt) (x : Nat) : IRes :=
  if F.vic.isSome then .full else .ok (place p hs.g F (i1 p.k hs x) (hs.fp x))

def lookup (p : Par) (hs : Hash Nat) (F : Flt) (x : Nat) : Bool :=
  let a := i1 p.k hs x; let c := i2 p.k hs x; let φ := hs.fp x
  (getB F a).contains φ || (getB F c).contains φ ||
    (match F.vic with | some (i, ψ) => ψ == φ && (i == a || i == c) | none => false)

inductive DRes where
  | ok (F : Flt)
  | notPresent
  deriving DecidableEq, Repr

/-- Re-insert a parked victim after a delete freed a slot (same procedure as insert). -/
def reinsert (p : Par) (g : Nat → Nat) (F : Flt) : Flt :=
  match F.vic with
  | none => F
  | some (i, ψ) => place p g { F with vic := none } i ψ

def delete (p : Par) (hs : Hash Nat) (F : Flt) (x : Nat) : DRes :=
  let a := i1 p.k hs x; let c := i2 p.k hs x; let φ := hs.fp x
  if (getB F a).contains φ then .ok (reinsert p hs.g (setB F a ((getB F a).erase φ)))
  else if (getB F c).contains φ then .ok (reinsert p hs.g (setB F c ((getB F c).erase φ)))
  else match F.vic with
    | some (i, ψ) => if ψ == φ && (i == a || i == c) then .ok { F with vic := none } else .notPresent
    | none => .notPresent

/-- The alternative resolution of step 7: remove from `i2` first. -/
def deleteAlt (p : Par) (hs : Hash Nat) (F : Flt) (x : Nat) : DRes :=
  let a := i1 p.k hs x; let c := i2 p.k hs x; let φ := hs.fp x
  if (getB F c).contains φ then .ok (reinsert p hs.g (setB F c ((getB F c).erase φ)))
  else if (getB F a).contains φ then .ok (reinsert p hs.g (setB F a ((getB F a).erase φ)))
  else .notPresent

/-! ### The challenge's parameters and assumed hashes

`m = 4` (`k = 2`), `b = 2`, `f = 4`. Items: `x = 0`, `y = 1`, `z = 2`, `u = 3`, `w = 4`.
`g(φ) mod 4`: `g(3) = 2`, `g(5) = 1`, `g(9) = 3`, `g(12) = 2`. -/

def P0 : Par := ⟨2, 2, 3⟩
def hEx : Hash Nat where
  h := fun x => match x with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 3 | _ => 0
  fp := fun x => match x with | 0 => 3 | 1 => 5 | 2 => 9 | 3 => 12 | 4 => 3 | _ => 1
  g := fun φ => match φ with | 3 => 2 | 5 => 1 | 9 => 3 | 12 => 2 | _ => 0

/-- The table of the challenge: `(fp, i1, i2)` for x, y, z, u. -/
theorem ex_table :
    (hEx.fp 0, i1 2 hEx 0, i2 2 hEx 0) = (3, 1, 3) ∧ (hEx.fp 1, i1 2 hEx 1, i2 2 hEx 1) = (5, 1, 0) ∧
    (hEx.fp 2, i1 2 hEx 2, i2 2 hEx 2) = (9, 1, 2) ∧ (hEx.fp 3, i1 2 hEx 3, i2 2 hEx 3) = (12, 3, 1) := by
  decide

def IRes.isOk : IRes → Bool
  | .ok _ => true
  | .full => false
def DRes.isOk : DRes → Bool
  | .ok _ => true
  | .notPresent => false

def okF : IRes → Flt
  | .ok F => F
  | .full => ⟨[], none⟩
def okD : DRes → Flt
  | .ok F => F
  | .notPresent => ⟨[], none⟩

def s1 := okF (insert P0 hEx (empty P0) 0)
def s2 := okF (insert P0 hEx s1 1)
def s3 := okF (insert P0 hEx s2 2)
def s4 := okF (insert P0 hEx s3 3)
def s6 := okF (insert P0 hEx s4 0)

theorem ex_step1 : getB s1 1 = [3] := by decide
theorem ex_step2 : getB s2 1 = [3, 5] := by decide
theorem ex_step3 : getB s3 1 = [3, 5] ∧ getB s3 2 = [9] := by decide
theorem ex_step4 : getB s4 3 = [12] := by decide
/-- Step 5: `w` (fp 3, i1 = 3, i2 = 1) was never inserted; `lookup(w)` is a false positive. -/
theorem ex_step5_false_positive : (hEx.fp 4, i1 2 hEx 4, i2 2 hEx 4) = (3, 3, 1) ∧ lookup P0 hEx s4 4 = true := by
  decide
/-- Step 6: B1 is full, so the second copy of `x` goes to B3. -/
theorem ex_step6 : getB s6 1 = [3, 5] ∧ getB s6 3 = [12, 3] := by decide
/-- Step 7, both resolutions: one copy of 3 is removed (from B1 or from B3); `lookup(x)` is
still true in both. -/
theorem ex_step7 :
    (getB (okD (delete P0 hEx s6 0)) 1 = [5] ∧ getB (okD (delete P0 hEx s6 0)) 3 = [12, 3] ∧
      lookup P0 hEx (okD (delete P0 hEx s6 0)) 0 = true) ∧
    (getB (okD (deleteAlt P0 hEx s6 0)) 1 = [3, 5] ∧ getB (okD (deleteAlt P0 hEx s6 0)) 3 = [12] ∧
      lookup P0 hEx (okD (deleteAlt P0 hEx s6 0)) 0 = true) := by decide
/-- Step 8: a second `delete(x)` leaves no 3 at buckets 1 and 3 (both resolutions agree), and
`lookup(x)` is false; a third delete is `NotPresent`. -/
theorem ex_step8 :
    let F := okD (delete P0 hEx (okD (delete P0 hEx s6 0)) 0)
    let F' := okD (deleteAlt P0 hEx (okD (deleteAlt P0 hEx s6 0)) 0)
    cntB F 1 3 = 0 ∧ cntB F 3 3 = 0 ∧ lookup P0 hEx F 0 = false ∧ F = F' ∧
      delete P0 hEx F 0 = .notPresent := by decide
/-- Step 9: after step 6, `delete(w)` (contract violation: w ∉ S) succeeds and removes one of
x's fingerprints; a later `delete(x)` removes the other, and then `lookup(x)` is **false**
although `x` was inserted twice and deleted once: a false negative. -/
theorem ex_violation_false_negative :
    let F := okD (delete P0 hEx s6 4)
    (delete P0 hEx s6 4).isOk = true ∧ cntB F 3 3 = 0 ∧ cntB F 1 3 = 1 ∧
      lookup P0 hEx (okD (delete P0 hEx F 0)) 0 = false := by decide

/-! ### Duplicate capacity (obligation 6, counting part)

With `b = 2`, the four first inserts of `x` fill B1 and B3 with 3s; the fifth (the `2b+1`-th)
runs out of kicks (`MaxKicks = 3`) and parks a victim, returning `Ok`; `x` is still found; the
sixth fails with `Full`, and `Full` changes nothing. -/

def d4 := (List.range 4).foldl (fun F _ => okF (insert P0 hEx F 0)) (empty P0)
def d5 := okF (insert P0 hEx d4 0)

theorem dup_fill : getB d4 1 = [3, 3] ∧ getB d4 3 = [3, 3] ∧ d4.vic = none := by decide
theorem dup_park : (insert P0 hEx d4 0).isOk = true ∧ d5.vic.isSome = true ∧ lookup P0 hEx d5 0 = true := by
  decide
theorem dup_full : insert P0 hEx d5 0 = .full := by decide
/-- After a delete frees a slot, the victim is re-inserted. -/
theorem dup_reinsert : (okD (delete P0 hEx d5 0)).vic = none ∧
    cntB (okD (delete P0 hEx d5 0)) 1 3 + cntB (okD (delete P0 hEx d5 0)) 3 3 = 4 := by decide

#print axioms alt_invol
#print axioms cands_eq
#print axioms inv_reach
#print axioms no_false_negatives
#print axioms lookup_perm
#print axioms ex_violation_false_negative
#print axioms dup_full

end Quintessence.Validation.V3.C2
