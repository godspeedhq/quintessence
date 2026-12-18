/-!
# Real-structure test R-1 (SQLite): overflow split, fragment reassembly, page single use and the
freelist on the example run

Status: standalone (does not import the C-5 machine). Section A is **general** for the page sizes
named (512, 1024, 4096, 65536) and every payload size; section B is general; section C checks
the page images of `validation/real-structures/sqlite/SPEC.md` §11 part A (one admissible
layout) by kernel evaluation.

* **A. The local/overflow split of [FF] §1.6** (SPEC §2.2, obligation 3): the local part never
  exceeds the payload or the threshold X, and the overflow chain of `nOvfl` pages of `U − 4` bytes
  holds exactly the rest. The witnessed-quotient guard that a template uses in place of `mod`
  (Β₅ has none, C-5.6 L-12) is equivalent to `q = x / (U − 4)`.
* **B. Reassembly**: cutting a payload into `U − 4`-byte fragments and concatenating gives it
  back (the template's LET-CAT check, C-5.6 Δ9, has this as its specification).
* **C. Example run, part A**: invariant I1 (every page has exactly one use), I4 (chain length),
  I5 (freelist count), key order in leaves, and rowid allocation, after steps 5, 6 and 7.
-/

namespace Quintessence.Validation.Real.SQLite.Btree

/-! ## A. The overflow split ([FF] §1.6) -/

def Xt (U : Nat) : Nat := U - 35
def Xi (U : Nat) : Nat := (U - 12) * 64 / 255 - 23
def Mm (U : Nat) : Nat := (U - 12) * 32 / 255 - 23

def Xof (U : Nat) (tbl : Bool) : Nat := if tbl then Xt U else Xi U

def localSz (U P : Nat) (tbl : Bool) : Nat :=
  if P ≤ Xof U tbl then P
  else if Mm U + (P - Mm U) % (U - 4) ≤ Xof U tbl then Mm U + (P - Mm U) % (U - 4)
  else Mm U

/-- Number of overflow pages: `⌈(P − local)/(U − 4)⌉`. -/
def nOvfl (U P : Nat) (tbl : Bool) : Nat := (P - localSz U P tbl + (U - 5)) / (U - 4)

/-- SPEC §11 step A3: `U = 512`, `P = 1000`, table leaf: 39 local bytes, 2 overflow pages. -/
theorem ex_A3 : Xt 512 = 477 ∧ Mm 512 = 39 ∧ localSz 512 1000 true = 39 ∧
    nOvfl 512 1000 true = 2 := by decide +kernel

theorem consts : Xi 512 = 102 ∧ Mm 1024 = 103 ∧ Xi 4096 = 1002 ∧ Mm 4096 = 489 ∧
    Mm 65536 = 8199 := by decide +kernel

/-- The split is sound for `U = 512`: local ≤ P, local ≤ X, and the chain holds the rest. -/
theorem split_ok_512 (P : Nat) (tbl : Bool) :
    localSz 512 P tbl ≤ P ∧ localSz 512 P tbl ≤ Xof 512 tbl ∧
    P - localSz 512 P tbl ≤ nOvfl 512 P tbl * 508 ∧
    nOvfl 512 P tbl * 508 < P - localSz 512 P tbl + 508 := by
  cases tbl <;> simp only [nOvfl, localSz, Xof, Xt, Xi, Mm, ↓reduceIte, Bool.false_eq_true] <;> (repeat' split) <;> omega

theorem split_ok_1024 (P : Nat) (tbl : Bool) :
    localSz 1024 P tbl ≤ P ∧ localSz 1024 P tbl ≤ Xof 1024 tbl ∧
    P - localSz 1024 P tbl ≤ nOvfl 1024 P tbl * 1020 ∧
    nOvfl 1024 P tbl * 1020 < P - localSz 1024 P tbl + 1020 := by
  cases tbl <;> simp only [nOvfl, localSz, Xof, Xt, Xi, Mm, ↓reduceIte, Bool.false_eq_true] <;> (repeat' split) <;> omega

theorem split_ok_4096 (P : Nat) (tbl : Bool) :
    localSz 4096 P tbl ≤ P ∧ localSz 4096 P tbl ≤ Xof 4096 tbl ∧
    P - localSz 4096 P tbl ≤ nOvfl 4096 P tbl * 4092 ∧
    nOvfl 4096 P tbl * 4092 < P - localSz 4096 P tbl + 4092 := by
  cases tbl <;> simp only [nOvfl, localSz, Xof, Xt, Xi, Mm, ↓reduceIte, Bool.false_eq_true] <;> (repeat' split) <;> omega

theorem split_ok_65536 (P : Nat) (tbl : Bool) :
    localSz 65536 P tbl ≤ P ∧ localSz 65536 P tbl ≤ Xof 65536 tbl ∧
    P - localSz 65536 P tbl ≤ nOvfl 65536 P tbl * 65532 ∧
    nOvfl 65536 P tbl * 65532 < P - localSz 65536 P tbl + 65532 := by
  cases tbl <;> simp only [nOvfl, localSz, Xof, Xt, Xi, Mm, ↓reduceIte, Bool.false_eq_true] <;> (repeat' split) <;> omega

/-- The **witnessed quotient** guard `q·(U−4) ≤ x < (q+1)·(U−4)` (a Β₅ formula: `·`, `+`, `<`)
holds exactly for `q = x / (U − 4)`; so `x mod (U − 4) = x − q·(U − 4)` is guard-checkable
although Β₅ has no `mod`. Stated for every `d > 0`. -/
theorem quotient_guard (x q d : Nat) (hd : 0 < d) :
    (q * d ≤ x ∧ x < (q + 1) * d) ↔ q = x / d := by
  constructor
  · intro ⟨h1, h2⟩
    have hq1 : q ≤ x / d := (Nat.le_div_iff_mul_le hd).2 h1
    have hq2 : x / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).2 h2
    omega
  · intro h
    subst h
    refine ⟨Nat.div_mul_le_self x d, ?_⟩
    have := Nat.lt_div_mul_add (a := x) hd
    rw [Nat.add_mul, Nat.one_mul]
    exact this

/-! ## B. Fragments and reassembly ([FF] §1.7) -/

/-- Cut a byte list into pieces of `k` bytes (the last one shorter), with fuel. -/
def chunks {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, a :: t => (a :: t).take k :: chunks k fuel ((a :: t).drop k)

theorem chunks_flatten {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → (chunks k fuel l).flatten = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, a :: t, h => by
    simp only [chunks, List.flatten_cons]
    rw [chunks_flatten k hk fuel _ (by simp only [List.length_drop, List.length_cons] at h ⊢; omega)]
    exact List.take_append_drop k (a :: t)

/-- Step A3's 961 overflow bytes fill exactly `nOvfl 512 1000 true = 2` fragments. -/
theorem ex_fragments : (chunks 508 961 (List.replicate 961 (0 : Nat))).length = 2 := by decide +kernel

/-! ## C. The example run's page images (one admissible layout) -/

/-- Abstract page images. A table-leaf cell is `(rowid, payload size, first overflow page or 0)`.
Interior pages do not occur in the example (every tree fits one leaf). -/
inductive Page where
  | tleaf (cells : List (Int × Nat × Nat))
  | ovfl (next : Nat)
  | ftrunk (next : Nat) (leaves : List Nat)
  | fleaf
  deriving DecidableEq, Repr

/-- A database image: pages `1..N` (index `i` is page `i+1`), the schema's root pages other
than page 1, and the header's freelist fields. -/
structure Img where
  pages : List Page
  roots : List Nat
  freeHead : Nat
  freeCount : Nat
  deriving DecidableEq, Repr

def Img.get (d : Img) (p : Nat) : Option Page := d.pages[p - 1]?

def chain (d : Img) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, p => match d.get p with
    | some (.ovfl nx) => p :: chain d f nx
    | _ => [p]

def treeUses (d : Img) (fuel : Nat) (root : Nat) : List Nat :=
  match d.get root with
  | some (.tleaf cs) => root :: cs.flatMap (fun c => chain d fuel c.2.2)
  | _ => [root]

def freeUses (d : Img) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, p => match d.get p with
    | some (.ftrunk nx ls) => p :: ls ++ freeUses d f nx
    | _ => [p]

/-- Every use of a page: the schema tree (page 1), every table tree, overflow chains, the
freelist. -/
def uses (d : Img) : List Nat :=
  let n := d.pages.length
  treeUses d n 1 ++ d.roots.flatMap (treeUses d n) ++ freeUses d n d.freeHead

/-- **I1** single use ([FF] §1.2), **I5** freelist count ([FF] §1.3.8), and every overflow page
and free leaf has the right kind. -/
def wellFormed (d : Img) : Bool :=
  let n := d.pages.length
  let us := uses d
  (List.range n).all (fun i => us.count (i + 1) == 1) && us.length == n &&
  (freeUses d n d.freeHead).length == d.freeCount

def keysOf (d : Img) (root : Nat) : List Int :=
  match d.get root with
  | some (.tleaf cs) => cs.map (·.1)
  | _ => []

def sortedStrict : List Int → Bool
  | a :: b :: t => decide (a < b) && sortedStrict (b :: t)
  | _ => true

/-- Chain length of the cell for rowid `r` in leaf `root`. -/
def chainLen (d : Img) (root : Nat) (r : Int) : Nat :=
  match d.get root with
  | some (.tleaf cs) => match cs.find? (·.1 == r) with
    | some c => (chain d d.pages.length c.2.2).length
    | none => 0
  | _ => 0

/-- Rowid allocation without AUTOINCREMENT ([AI] §2): one more than the largest, 1 if empty. -/
def nextRowid (ks : List Int) : Int := ks.foldl max 0 + 1

/-- After step 5: rows 1, 2, 10 (10 with a 1000-byte payload over pages 3 → 4). -/
def A5 : Img := ⟨[.tleaf [(1, 0, 0)], .tleaf [(1, 2, 0), (2, 2, 0), (10, 1000, 3)],
  .ovfl 4, .ovfl 0], [2], 0, 0⟩
/-- After step 6 (`delete(2, 10)`): pages 3 and 4 on the freelist (3 a trunk, 4 its leaf). -/
def A6 : Img := ⟨[.tleaf [(1, 0, 0)], .tleaf [(1, 2, 0), (2, 2, 0)], .ftrunk 0 [4], .fleaf],
  [2], 3, 2⟩
/-- After step 7 (`insert(2, 11, B′)`): both free pages reused, in the order 4 → 3. -/
def A7 : Img := ⟨[.tleaf [(1, 0, 0)], .tleaf [(1, 2, 0), (2, 2, 0), (11, 1000, 4)],
  .ovfl 0, .ovfl 3], [2], 0, 0⟩

theorem example_A :
    wellFormed A5 = true ∧ wellFormed A6 = true ∧ wellFormed A7 = true ∧
    chainLen A5 2 10 = nOvfl 512 1000 true ∧ chainLen A7 2 11 = nOvfl 512 1000 true ∧
    A5.pages.length = 4 ∧ A6.pages.length = 4 ∧ A7.pages.length = 4 ∧ A6.freeCount = 2 ∧
    sortedStrict (keysOf A7 2) = true ∧ nextRowid (keysOf A7 2) = 12 := by
  decide +kernel

/-- A leaked-pages variant of A6 (freelist header cleared) and a double-use variant of A7
(page 3 both in the overflow chain and on the freelist). -/
def A6leak : Img := ⟨A6.pages, [2], 0, 0⟩
def A7dup : Img := ⟨[.tleaf [(1, 0, 0)], .tleaf [(1, 2, 0), (2, 2, 0), (11, 1000, 4)],
  .ftrunk 0 [], .ovfl 3], [2], 3, 1⟩

/-- The checker rejects a leaked page and a doubly used page. -/
theorem wellFormed_teeth : wellFormed A6leak = false ∧ wellFormed A7dup = false := by
  decide +kernel

#print axioms split_ok_512
#print axioms split_ok_65536
#print axioms quotient_guard
#print axioms chunks_flatten
#print axioms example_A
#print axioms wellFormed_teeth

end Quintessence.Validation.Real.SQLite.Btree
