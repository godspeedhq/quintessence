/-!
# Stage D round 3, V3-C1: the finger-tree algorithm that template `K_FT` encodes (algorithm level)

Status: see `validation/results/round3/V3-C1.md` §6 for the check record.

**What this file is.** A pure-Lean model of the *eager* (strict, non-lazy) 2-3 finger tree of
Hinze–Paterson, over an arbitrary monoid given by **associativity and the two unit laws only**
(no commutativity anywhere), with a cached measure in every `n2`/`n3` node and every `deep` node.
It is the algorithm whose per-level rewrite rules template `K_FT` (V3-C1.md §2) states as L₅
programs. It is **not** a model of `K_FT` on the C5 machine: the L₅ encoding and FS-14's clauses
A0–A6 for `K_FT` are informal (V3-C1.md §3). A theorem here is evidence about the algorithm, not
about the accommodation.

What is proved, for every monoid and every measure `μ`, at every level `k`:
* `meas_sound`: the cache invariant `FI k t` implies `t.meas = ‖toList t‖` (obligation 2, using
  associativity only);
* `cons_spec`, `snoc_spec`, `viewl_spec`, `viewr_spec`, `app3_spec`, `append_spec`: denotation and
  preservation of the invariant (cache, non-empty digits, uniform depth) for every deque operation
  and for `append` (obligations 1, 2);
* `splitTree_spec`, `split_ok`, `split_trivial`, `split_nosplit`: the returned element is a flip
  point (`¬p ‖l‖`, `p (‖l‖ ⊕ μ x)`), the denotation splits exactly, and the failures are exactly
  as stated (obligation 3);
* `flip_unique`: for monotone `p` the flip point is unique, so `split` depends only on the sequence
  (`split_shape_free`), as does `measure` (`measure_shape_free`) (obligation 4);
* the challenge's example run, by `decide` (size, max-priority and free monoids).

Persistence (obligation 5) holds by construction in a pure model (no value is mutated). Digit-size
upper bounds (4) and every cost claim (obligation 6) are **not** modelled here.
-/

namespace Quintessence.Validation.V3.C1

/-- A monoid: associativity and both unit laws. No commutativity. -/
class Mon (M : Type) where
  op : M → M → M
  e : M
  assoc : ∀ a b c : M, op (op a b) c = op a (op b c)
  e_op : ∀ a : M, op e a = a
  op_e : ∀ a : M, op a e = a

infixr:65 " ⊞ " => Mon.op

variable {A M : Type} [Mon M]

/-- `‖[x₁..xₙ]‖ = x₁ ⊕ … ⊕ xₙ` on a list of monoid values. -/
def mf (l : List M) : M := l.foldr Mon.op Mon.e

@[simp] theorem mf_nil : mf ([] : List M) = Mon.e := rfl
@[simp] theorem mf_cons (a : M) (l : List M) : mf (a :: l) = a ⊞ mf l := rfl
@[simp] theorem mf_append (l₁ l₂ : List M) : mf (l₁ ++ l₂) = mf l₁ ⊞ mf l₂ := by
  induction l₁ with
  | nil => simp [Mon.e_op]
  | cons a l ih => simp [ih, Mon.assoc]

/-- The last element of a list, structurally. -/
def unsnoc {α : Type} : List α → Option (List α × α)
  | [] => none
  | [a] => some ([], a)
  | a :: b :: rest => (unsnoc (b :: rest)).map fun r => (a :: r.1, r.2)

theorem unsnoc_none {α : Type} : ∀ {l : List α}, unsnoc l = none → l = []
  | [], _ => rfl
  | [_], h => by simp [unsnoc] at h
  | _ :: b :: rest, h => by
    simp only [unsnoc, Option.map_eq_none_iff] at h
    exact absurd (unsnoc_none h) (by simp)

theorem unsnoc_some {α : Type} : ∀ {l l' : List α} {z : α}, unsnoc l = some (l', z) → l = l' ++ [z]
  | [], _, _, h => by simp [unsnoc] at h
  | [_], _, _, h => by simp [unsnoc] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | a :: b :: rest, l', z, h => by
    simp only [unsnoc, Option.map_eq_some_iff] at h
    obtain ⟨⟨l'', z'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
    rw [unsnoc_some h1]; rfl

/-- Items: level 0 holds elements, level `k+1` holds 2-3 nodes with a cached measure. -/
inductive Tr (A M : Type) where
  | leaf (a : A)
  | n2 (m : M) (x y : Tr A M)
  | n3 (m : M) (x y z : Tr A M)
  deriving Repr

inductive FT (A M : Type) where
  | empty
  | single (x : Tr A M)
  | deep (m : M) (pr : List (Tr A M)) (mid : FT A M) (sf : List (Tr A M))
  deriving Repr

section defs
variable (μ : A → M)

def Tr.meas : Tr A M → M
  | .leaf a => μ a
  | .n2 m _ _ => m
  | .n3 m _ _ _ => m

def Tr.toList : Tr A M → List A
  | .leaf a => [a]
  | .n2 _ x y => x.toList ++ y.toList
  | .n3 _ x y z => x.toList ++ y.toList ++ z.toList

/-- Measure of a digit (≤ 4 items, so a fixed combination of cached values). -/
def dm (l : List (Tr A M)) : M := mf (l.map (Tr.meas μ))

def dl (l : List (Tr A M)) : List A := l.flatMap Tr.toList

def FT.meas : FT A M → M
  | .empty => Mon.e
  | .single x => x.meas μ
  | .deep m _ _ _ => m

def FT.toList : FT A M → List A
  | .empty => []
  | .single x => x.toList
  | .deep _ pr mid sf => dl pr ++ mid.toList ++ dl sf

def node2 (x y : Tr A M) : Tr A M := .n2 (x.meas μ ⊞ y.meas μ) x y
def node3 (x y z : Tr A M) : Tr A M := .n3 (x.meas μ ⊞ (y.meas μ ⊞ z.meas μ)) x y z

/-- Invariant of an item at level `k`: uniform depth `k`, and every cache equal to the ordered
fold of its children. -/
def TI : Nat → Tr A M → Prop
  | 0, .leaf _ => True
  | k + 1, .n2 m x y => m = x.meas μ ⊞ y.meas μ ∧ TI k x ∧ TI k y
  | k + 1, .n3 m x y z => m = x.meas μ ⊞ (y.meas μ ⊞ z.meas μ) ∧ TI k x ∧ TI k y ∧ TI k z
  | _, _ => False

def DI (k : Nat) (l : List (Tr A M)) : Prop := l ≠ [] ∧ ∀ x ∈ l, TI μ k x

/-- Invariant of a tree at level `k` (invariants 1–3 of the challenge, without the digit-size
upper bound 4, which matters only for cost). -/
def FI : Nat → FT A M → Prop
  | _, .empty => True
  | k, .single x => TI μ k x
  | k, .deep m pr mid sf => m = dm μ pr ⊞ (mid.meas μ ⊞ dm μ sf) ∧ DI μ k pr ∧ FI (k + 1) mid ∧ DI μ k sf

/-! ### The operations (eager) -/

def consT : Tr A M → FT A M → FT A M
  | x, .empty => .single x
  | x, .single y => .deep (x.meas μ ⊞ y.meas μ) [x] .empty [y]
  | x, .deep m pr mid sf =>
    match pr with
    | [a, b, c, d] => .deep (x.meas μ ⊞ m) [x, a] (consT (node3 μ b c d) mid) sf
    | _ => .deep (x.meas μ ⊞ m) (x :: pr) mid sf

def snocT : FT A M → Tr A M → FT A M
  | .empty, x => .single x
  | .single y, x => .deep (y.meas μ ⊞ x.meas μ) [y] .empty [x]
  | .deep m pr mid sf, x =>
    match sf with
    | [a, b, c, d] => .deep (m ⊞ x.meas μ) pr (snocT mid (node3 μ a b c)) [d, x]
    | _ => .deep (m ⊞ x.meas μ) pr mid (sf ++ [x])

def digitToTree (l : List (Tr A M)) : FT A M := l.foldr (consT μ) .empty

def digitToTreeR (l : List (Tr A M)) : FT A M := (l.reverse).foldr (fun x t => snocT μ t x) .empty

def nodeToDigit : Tr A M → List (Tr A M)
  | .leaf a => [.leaf a]
  | .n2 _ x y => [x, y]
  | .n3 _ x y z => [x, y, z]

/-- The borrow step, given the view of the middle tree. -/
def rotLwith (v : Option (Tr A M × FT A M)) (mid : FT A M) (sf : List (Tr A M)) : FT A M :=
  match v with
  | none => digitToTree μ sf
  | some (n, mid') => .deep (mid.meas μ ⊞ dm μ sf) (nodeToDigit n) mid' sf

def rotRwith (v : Option (FT A M × Tr A M)) (pr : List (Tr A M)) (mid : FT A M) : FT A M :=
  match v with
  | none => digitToTreeR μ pr
  | some (mid', n) => .deep (dm μ pr ⊞ mid.meas μ) pr mid' (nodeToDigit n)

def viewl : FT A M → Option (Tr A M × FT A M)
  | .empty => none
  | .single x => some (x, .empty)
  | .deep _ pr mid sf =>
    match pr with
    | [] => none
    | [a] => some (a, rotLwith μ (viewl mid) mid sf)
    | a :: b :: rest => some (a, .deep (dm μ (b :: rest) ⊞ (mid.meas μ ⊞ dm μ sf)) (b :: rest) mid sf)

def viewr : FT A M → Option (FT A M × Tr A M)
  | .empty => none
  | .single x => some (.empty, x)
  | .deep _ pr mid sf =>
    match unsnoc sf with
    | none => none
    | some (l, a) =>
      match l with
      | [] => some (rotRwith μ (viewr mid) pr mid, a)
      | b :: rest => some (.deep (dm μ pr ⊞ (mid.meas μ ⊞ dm μ (b :: rest))) pr mid (b :: rest), a)

/-- `rotL`/`rotR`: the borrow step used by `deepL`/`deepR` (and by `viewl`/`viewr`). -/
def rotL (mid : FT A M) (sf : List (Tr A M)) : FT A M := rotLwith μ (viewl μ mid) mid sf

def rotR (pr : List (Tr A M)) (mid : FT A M) : FT A M := rotRwith μ (viewr μ mid) pr mid

def deepL (pr : List (Tr A M)) (mid : FT A M) (sf : List (Tr A M)) : FT A M :=
  match pr with
  | [] => rotL μ mid sf
  | _ => .deep (dm μ pr ⊞ (mid.meas μ ⊞ dm μ sf)) pr mid sf

def deepR (pr : List (Tr A M)) (mid : FT A M) (sf : List (Tr A M)) : FT A M :=
  match sf with
  | [] => rotR μ pr mid
  | _ => .deep (dm μ pr ⊞ (mid.meas μ ⊞ dm μ sf)) pr mid sf

def nodes : List (Tr A M) → List (Tr A M)
  | [a, b] => [node2 μ a b]
  | [a, b, c] => [node3 μ a b c]
  | [a, b, c, d] => [node2 μ a b, node2 μ c d]
  | a :: b :: c :: rest => node3 μ a b c :: nodes rest
  | l => l

def app3 : FT A M → List (Tr A M) → FT A M → FT A M
  | .empty, ts, t => ts.foldr (consT μ) t
  | .single x, ts, t => consT μ x (ts.foldr (consT μ) t)
  | .deep m₁ pr₁ mid₁ sf₁, ts, t =>
    match t with
    | .empty => ts.foldl (snocT μ) (.deep m₁ pr₁ mid₁ sf₁)
    | .single x => snocT μ (ts.foldl (snocT μ) (.deep m₁ pr₁ mid₁ sf₁)) x
    | .deep m₂ pr₂ mid₂ sf₂ =>
      .deep (m₁ ⊞ (dm μ ts ⊞ m₂)) pr₁ (app3 mid₁ (nodes μ (sf₁ ++ ts ++ pr₂)) mid₂) sf₂

def append (t₁ t₂ : FT A M) : FT A M := app3 μ t₁ [] t₂

def splitDigit (p : M → Bool) (acc : M) : List (Tr A M) → Option (List (Tr A M) × Tr A M × List (Tr A M))
  | [] => none
  | [a] => some ([], a, [])
  | a :: b :: rest =>
    if p (acc ⊞ a.meas μ) then some ([], a, b :: rest)
    else (splitDigit p (acc ⊞ a.meas μ) (b :: rest)).map fun r => (a :: r.1, r.2.1, r.2.2)

def splitTree (p : M → Bool) (acc : M) : FT A M → Option (FT A M × Tr A M × FT A M)
  | .empty => none
  | .single x => some (.empty, x, .empty)
  | .deep _ pr mid sf =>
    if p (acc ⊞ dm μ pr) then
      (splitDigit μ p acc pr).map fun r => (digitToTree μ r.1, r.2.1, deepL μ r.2.2 mid sf)
    else if p ((acc ⊞ dm μ pr) ⊞ mid.meas μ) then
      match splitTree p (acc ⊞ dm μ pr) mid with
      | none => none
      | some (ml, xs, mr) =>
        (splitDigit μ p ((acc ⊞ dm μ pr) ⊞ ml.meas μ) (nodeToDigit xs)).map
          fun r => (deepR μ pr ml r.1, r.2.1, deepL μ r.2.2 mr sf)
    else
      (splitDigit μ p ((acc ⊞ dm μ pr) ⊞ mid.meas μ) sf).map
        fun r => (deepR μ pr mid r.1, r.2.1, digitToTree μ r.2.2)

/-- The challenge's `split` result: `TrivialPredicate`, `NoSplitPoint`, or `Ok (l, x, r)`. -/
inductive SplitRes (A M : Type) where
  | trivial
  | noSplit
  | ok (l : FT A M) (x : Tr A M) (r : FT A M)

/-- `split(p, t)`: `TrivialPredicate` if `p ε`; `NoSplitPoint` if `t` is empty or `¬p(measure t)`
(when `p ε` is false, an empty `t` has `measure t = ε`, so this is one test); otherwise `Ok`. -/
def ftSplit (p : M → Bool) (t : FT A M) : SplitRes A M :=
  if p Mon.e then .trivial
  else if p (t.meas μ) then
    match splitTree μ p Mon.e t with
    | some (l, x, r) => .ok l x r
    | none => .noSplit
  else .noSplit

def fromList (l : List A) : FT A M := l.foldl (fun t a => snocT μ t (.leaf a)) .empty

end defs

/-! ### Measure soundness (obligation 2): caches are ordered folds, by associativity only -/

section proofs
variable {μ : A → M}

@[simp] theorem Tr.meas_leaf (a : A) : (Tr.leaf a : Tr A M).meas μ = μ a := rfl
@[simp] theorem Tr.meas_n2 (m : M) (x y : Tr A M) : (Tr.n2 m x y).meas μ = m := rfl
@[simp] theorem Tr.meas_n3 (m : M) (x y z : Tr A M) : (Tr.n3 m x y z).meas μ = m := rfl
@[simp] theorem FT.meas_empty : (FT.empty : FT A M).meas μ = Mon.e := rfl
@[simp] theorem FT.meas_single (x : Tr A M) : (FT.single x).meas μ = x.meas μ := rfl
@[simp] theorem FT.meas_deep (m : M) (pr : List (Tr A M)) (mid : FT A M) (sf : List (Tr A M)) :
    (FT.deep m pr mid sf).meas μ = m := rfl

theorem tmeas_sound : ∀ {k : Nat} {x : Tr A M}, TI μ k x → x.meas μ = mf ((x.toList).map μ)
  | 0, .leaf a, _ => by simp [Tr.meas_leaf, Tr.meas_n2, Tr.meas_n3, Tr.toList, Mon.op_e]
  | k + 1, .n2 m x y, h => by
    obtain ⟨hm, hx, hy⟩ := h
    show m = _
    rw [hm, tmeas_sound hx, tmeas_sound hy]
    simp [Tr.toList]
  | k + 1, .n3 m x y z, h => by
    obtain ⟨hm, hx, hy, hz⟩ := h
    show m = _
    rw [hm, tmeas_sound hx, tmeas_sound hy, tmeas_sound hz]
    simp [Tr.toList, Mon.assoc]
  | 0, .n2 .., h | 0, .n3 .., h | _ + 1, .leaf _, h => by simp [TI] at h

theorem dm_sound {k : Nat} : ∀ {l : List (Tr A M)}, (∀ x ∈ l, TI μ k x) → dm μ l = mf ((dl l).map μ)
  | [], _ => rfl
  | x :: l, h => by
    have hx := tmeas_sound (h x (by simp))
    have hl := dm_sound (l := l) (fun y hy => h y (by simp [hy]))
    simp only [dm, dl, List.map_cons, mf_cons, List.flatMap_cons, List.map_append, mf_append] at hl ⊢
    rw [hx, hl]

theorem meas_sound : ∀ {k : Nat} {t : FT A M}, FI μ k t → t.meas μ = mf ((t.toList).map μ)
  | _, .empty, _ => rfl
  | _, .single x, h => tmeas_sound h
  | k, .deep m pr mid sf, h => by
    obtain ⟨hm, hpr, hmid, hsf⟩ := h
    simp only [FT.meas_empty, FT.meas_single, FT.meas_deep, FT.toList, List.map_append, mf_append]
    rw [hm, dm_sound hpr.2, dm_sound hsf.2, meas_sound hmid, Mon.assoc]

/-! ### Helper lemmas -/

theorem node3_TI {k : Nat} {b c d : Tr A M} (hb : TI μ k b) (hc : TI μ k c) (hd : TI μ k d) :
    TI μ (k + 1) (node3 μ b c d) := ⟨rfl, hb, hc, hd⟩

theorem node2_TI {k : Nat} {b c : Tr A M} (hb : TI μ k b) (hc : TI μ k c) :
    TI μ (k + 1) (node2 μ b c) := ⟨rfl, hb, hc⟩

/-! ### cons / snoc -/

theorem cons_spec : ∀ {k : Nat} (t : FT A M) {x : Tr A M}, FI μ k t → TI μ k x →
    FI μ k (consT μ x t) ∧ (consT μ x t).meas μ = x.meas μ ⊞ t.meas μ ∧
    (consT μ x t).toList = x.toList ++ t.toList
  | k, .empty, x, _, hx => ⟨hx, by simp [consT, FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.op_e], by simp [consT, FT.toList]⟩
  | k, .single y, x, hy, hx => by
    refine ⟨⟨?_, ⟨by simp, fun z hz => by simp at hz; subst hz; exact hx⟩, trivial, ⟨by simp, fun z hz => by simp at hz; subst hz; exact hy⟩⟩, rfl, ?_⟩
    · simp [dm, FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.op_e, Mon.e_op]
    · simp [consT, FT.toList, dl]
  | k, .deep m pr mid sf, x, h, hx => by
    obtain ⟨hm, hpr, hmid, hsf⟩ := h
    match pr, hm, hpr with
    | [a, b, c, d], hm, hpr =>
      have ha := hpr.2 a (by simp); have hb := hpr.2 b (by simp)
      have hc := hpr.2 c (by simp); have hd := hpr.2 d (by simp)
      obtain ⟨ih1, ih2, ih3⟩ := cons_spec mid hmid (node3_TI hb hc hd)
      refine ⟨⟨?_, ⟨by simp, ?_⟩, ih1, hsf⟩, rfl, ?_⟩
      · rw [ih2, hm]; simp [dm, node3, Tr.meas_leaf, Tr.meas_n2, Tr.meas_n3, Mon.assoc, Mon.op_e]
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      · simp only [consT, FT.toList]; rw [ih3]; simp [dl, node3, Tr.toList]
    | [], hm, hpr => exact absurd rfl hpr.1
    | [a], hm, hpr | [a, b], hm, hpr | [a, b, c], hm, hpr | a :: b :: c :: d :: e :: rest, hm, hpr =>
      refine ⟨⟨?_, ⟨by simp, ?_⟩, hmid, hsf⟩, rfl, ?_⟩
      · show x.meas μ ⊞ m = _
        rw [hm]; simp [dm, Mon.assoc]
      · intro z hz; simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact hpr.2 z (by simpa using hz)
      · show (FT.deep _ (x :: _) mid sf).toList = _; simp [FT.toList, dl]

theorem snoc_spec : ∀ {k : Nat} (t : FT A M) {x : Tr A M}, FI μ k t → TI μ k x →
    FI μ k (snocT μ t x) ∧ (snocT μ t x).meas μ = t.meas μ ⊞ x.meas μ ∧
    (snocT μ t x).toList = t.toList ++ x.toList
  | k, .empty, x, _, hx => ⟨hx, by simp [snocT, FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.e_op], by simp [snocT, FT.toList]⟩
  | k, .single y, x, hy, hx => by
    refine ⟨⟨?_, ⟨by simp, fun z hz => by simp at hz; subst hz; exact hy⟩, trivial, ⟨by simp, fun z hz => by simp at hz; subst hz; exact hx⟩⟩, rfl, ?_⟩
    · simp [dm, FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.op_e, Mon.e_op]
    · simp [snocT, FT.toList, dl]
  | k, .deep m pr mid sf, x, h, hx => by
    obtain ⟨hm, hpr, hmid, hsf⟩ := h
    match sf, hm, hsf with
    | [a, b, c, d], hm, hsf =>
      have ha := hsf.2 a (by simp); have hb := hsf.2 b (by simp)
      have hc := hsf.2 c (by simp); have hd := hsf.2 d (by simp)
      obtain ⟨ih1, ih2, ih3⟩ := snoc_spec mid hmid (node3_TI ha hb hc)
      refine ⟨⟨?_, hpr, ih1, ⟨by simp, ?_⟩⟩, rfl, ?_⟩
      · rw [ih2, hm]; simp [dm, node3, Tr.meas_leaf, Tr.meas_n2, Tr.meas_n3, Mon.assoc, Mon.op_e]
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      · simp only [snocT, FT.toList]; rw [ih3]; simp [dl, node3, Tr.toList]
    | [], hm, hsf => exact absurd rfl hsf.1
    | [a], hm, hsf | [a, b], hm, hsf | [a, b, c], hm, hsf | a :: b :: c :: d :: e :: rest, hm, hsf =>
      refine ⟨⟨?_, hpr, hmid, ⟨by simp, ?_⟩⟩, rfl, ?_⟩
      · show m ⊞ x.meas μ = _
        rw [hm]; simp [dm, Mon.assoc, Mon.op_e]
      · intro z hz; simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hz
        rcases hz with hz | hz
        · exact hsf.2 z (by simpa using hz)
        · rcases hz with rfl | hz
          · exact hx
          · simp at hz
      · show (FT.deep _ pr mid (_ ++ [x])).toList = _; simp [FT.toList, dl]

theorem digitToTree_spec {k : Nat} : ∀ {l : List (Tr A M)}, (∀ x ∈ l, TI μ k x) →
    FI μ k (digitToTree μ l) ∧ (digitToTree μ l).toList = dl l
  | [], _ => ⟨trivial, rfl⟩
  | x :: l, h => by
    obtain ⟨ih1, ih2⟩ := digitToTree_spec (l := l) (fun y hy => h y (by simp [hy]))
    obtain ⟨c1, _, c3⟩ := cons_spec (digitToTree μ l) ih1 (h x (by simp))
    refine ⟨c1, ?_⟩
    simp only [digitToTree, List.foldr_cons] at c3 ⊢
    rw [c3]; simp only [digitToTree] at ih2; rw [ih2]; simp [dl]

theorem foldr_snoc_spec {k : Nat} : ∀ {l : List (Tr A M)}, (∀ x ∈ l, TI μ k x) →
    FI μ k (l.foldr (fun x t => snocT μ t x) .empty) ∧
      (l.foldr (fun x t => snocT μ t x) .empty).toList = dl l.reverse
  | [], _ => ⟨trivial, rfl⟩
  | x :: l, h => by
    obtain ⟨ih1, ih2⟩ := foldr_snoc_spec (l := l) (fun y hy => h y (by simp [hy]))
    obtain ⟨c1, _, c3⟩ := snoc_spec _ ih1 (h x (by simp))
    refine ⟨c1, ?_⟩
    simp only [List.foldr_cons]; rw [c3, ih2]; simp [dl]

theorem digitToTreeR_spec {k : Nat} (l : List (Tr A M)) (h : ∀ x ∈ l, TI μ k x) :
    FI μ k (digitToTreeR μ l) ∧ (digitToTreeR μ l).toList = dl l := by
  have := foldr_snoc_spec (μ := μ) (k := k) (l := l.reverse) (fun y hy => h y (by simpa using hy))
  simpa [digitToTreeR] using this

theorem nodeToDigit_spec {k : Nat} : ∀ {n : Tr A M}, TI μ (k + 1) n →
    DI μ k (nodeToDigit n) ∧ dl (nodeToDigit n) = n.toList ∧ dm μ (nodeToDigit n) = n.meas μ
  | .n2 m x y, ⟨hm, hx, hy⟩ => by
    refine ⟨⟨by simp [nodeToDigit], ?_⟩, by simp [nodeToDigit, dl, Tr.toList], ?_⟩
    · intro z hz; simp [nodeToDigit] at hz; rcases hz with rfl | rfl <;> assumption
    · simp [nodeToDigit, dm, Tr.meas_leaf, Tr.meas_n2, Tr.meas_n3, hm, Mon.op_e]
  | .n3 m x y z, ⟨hm, hx, hy, hz⟩ => by
    refine ⟨⟨by simp [nodeToDigit], ?_⟩, by simp [nodeToDigit, dl, Tr.toList], ?_⟩
    · intro w hw; simp [nodeToDigit] at hw; rcases hw with rfl | rfl | rfl <;> assumption
    · simp [nodeToDigit, dm, Tr.meas_leaf, Tr.meas_n2, Tr.meas_n3, hm, Mon.op_e]
  | .leaf _, h => by simp [TI] at h

/-! ### viewl / viewr -/

/-- The two halves of a `viewl` specification for one tree. -/
def VLspec (μ : A → M) (k : Nat) (t : FT A M) : Prop :=
  (viewl μ t = none → t.toList = []) ∧
  (∀ x t', viewl μ t = some (x, t') → TI μ k x ∧ FI μ k t' ∧ t.toList = x.toList ++ t'.toList)

def VRspec (μ : A → M) (k : Nat) (t : FT A M) : Prop :=
  (viewr μ t = none → t.toList = []) ∧
  (∀ t' x, viewr μ t = some (t', x) → TI μ k x ∧ FI μ k t' ∧ t.toList = t'.toList ++ x.toList)

theorem rotL_of {k : Nat} {mid : FT A M} {sf : List (Tr A M)} (ih : VLspec μ (k + 1) mid)
    (hmid : FI μ (k + 1) mid) (hsf : DI μ k sf) :
    FI μ k (rotL μ mid sf) ∧ (rotL μ mid sf).toList = mid.toList ++ dl sf := by
  unfold rotL
  rcases hv : viewl μ mid with _ | ⟨n, mid'⟩ <;> simp only [rotLwith]
  · obtain ⟨d1, d2⟩ := digitToTree_spec hsf.2
    exact ⟨d1, by simp [ih.1 hv, d2]⟩
  · obtain ⟨hn, hmid', hl⟩ := ih.2 n mid' hv
    obtain ⟨nd1, nd2, nd3⟩ := nodeToDigit_spec hn
    refine ⟨⟨?_, nd1, hmid', hsf⟩, ?_⟩
    · rw [meas_sound hmid, meas_sound hmid', hl, nd3, tmeas_sound hn]; simp [Mon.assoc]
    · simp only [FT.toList, nd2, hl, List.append_assoc]

theorem rotR_of {k : Nat} {pr : List (Tr A M)} {mid : FT A M} (ih : VRspec μ (k + 1) mid)
    (hpr : DI μ k pr) (hmid : FI μ (k + 1) mid) :
    FI μ k (rotR μ pr mid) ∧ (rotR μ pr mid).toList = dl pr ++ mid.toList := by
  unfold rotR
  rcases hv : viewr μ mid with _ | ⟨mid', n⟩ <;> simp only [rotRwith]
  · obtain ⟨d1, d2⟩ := digitToTreeR_spec pr hpr.2
    exact ⟨d1, by simp [ih.1 hv, d2]⟩
  · obtain ⟨hn, hmid', hl⟩ := ih.2 mid' n hv
    obtain ⟨nd1, nd2, nd3⟩ := nodeToDigit_spec hn
    refine ⟨⟨?_, hpr, hmid', nd1⟩, ?_⟩
    · rw [meas_sound hmid, meas_sound hmid', hl, nd3, tmeas_sound hn]; simp [Mon.assoc]
    · simp only [FT.toList, nd2, hl, List.append_assoc]

theorem viewl_spec : ∀ {k : Nat} (t : FT A M), FI μ k t → VLspec μ k t
  | k, .empty, _ => ⟨fun _ => rfl, fun _ _ h => by simp [viewl] at h⟩
  | k, .single x, h => ⟨fun hv => by simp [viewl] at hv, fun y t' hv => by
      simp [viewl] at hv; obtain ⟨rfl, rfl⟩ := hv; exact ⟨h, trivial, by simp [FT.toList]⟩⟩
  | k, .deep m pr mid sf, h => by
    obtain ⟨hm, hpr, hmid, hsf⟩ := h
    match pr, hm, hpr with
    | [], _, hpr => exact absurd rfl hpr.1
    | [a], hm, hpr =>
      have ha := hpr.2 a (by simp)
      have hr : viewl μ (.deep m [a] mid sf) = some (a, rotL μ mid sf) := by simp only [viewl]; rfl
      obtain ⟨r1, r2⟩ := rotL_of (viewl_spec mid hmid) hmid hsf
      refine ⟨(fun hv => by rw [hr] at hv; cases hv), fun x t' hv => ?_⟩
      rw [hr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
      exact ⟨ha, r1, by simp [FT.toList, dl, r2]⟩
    | a :: b :: rest, hm, hpr =>
      have ha := hpr.2 a (by simp)
      refine ⟨fun hv => by simp [viewl] at hv, fun x t' hv => ?_⟩
      simp only [viewl, Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
      refine ⟨ha, ⟨rfl, ⟨by simp, fun z hz => hpr.2 z (List.mem_cons_of_mem _ hz)⟩, hmid, hsf⟩, ?_⟩
      simp [FT.toList, dl]

theorem viewr_spec : ∀ {k : Nat} (t : FT A M), FI μ k t → VRspec μ k t
  | k, .empty, _ => ⟨fun _ => rfl, fun _ _ h => by simp [viewr] at h⟩
  | k, .single x, h => ⟨fun hv => by simp [viewr] at hv, fun t' y hv => by
      simp [viewr] at hv; obtain ⟨rfl, rfl⟩ := hv; exact ⟨h, trivial, by simp [FT.toList]⟩⟩
  | k, .deep m pr mid sf, h => by
    obtain ⟨hm, hpr, hmid, hsf⟩ := h
    rcases hu : unsnoc sf with _ | ⟨l, a⟩
    · exact absurd (unsnoc_none hu) hsf.1
    · have hs := unsnoc_some hu
      have ha := hsf.2 a (by rw [hs]; simp)
      match l, hu, hs with
      | [], hu, hs =>
        have hr : viewr μ (.deep m pr mid sf) = some (rotR μ pr mid, a) := by
          simp only [viewr, hu]; rfl
        obtain ⟨r1, r2⟩ := rotR_of (viewr_spec mid hmid) hpr hmid
        refine ⟨(fun hv => by rw [hr] at hv; cases hv), fun t' x hv => ?_⟩
        rw [hr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
        refine ⟨ha, r1, ?_⟩
        rw [hs]; simp [FT.toList, dl, r2]
      | b :: rest, hu, hs =>
        have hr : viewr μ (.deep m pr mid sf) =
            some (.deep (dm μ pr ⊞ (mid.meas μ ⊞ dm μ (b :: rest))) pr mid (b :: rest), a) := by
          simp only [viewr, hu]
        refine ⟨(fun hv => by rw [hr] at hv; cases hv), fun t' x hv => ?_⟩
        rw [hr] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
        refine ⟨ha, ⟨rfl, hpr, hmid, ⟨by simp, fun z hz => hsf.2 z (by rw [hs]; exact List.mem_append_left _ hz)⟩⟩, ?_⟩
        rw [hs]; simp [FT.toList, dl]

/-! ### append -/

theorem nodes_spec {k : Nat} : ∀ (l : List (Tr A M)), 2 ≤ l.length → (∀ x ∈ l, TI μ k x) →
    (∀ y ∈ nodes μ l, TI μ (k + 1) y) ∧ dl (nodes μ l) = dl l
  | [a, b], _, h => ⟨by
        intro y hy; simp [nodes] at hy; subst hy; exact node2_TI (h a (by simp)) (h b (by simp)),
      by simp [nodes, dl, node2, Tr.toList]⟩
  | [a, b, c], _, h => ⟨by
        intro y hy; simp [nodes] at hy; subst hy
        exact node3_TI (h a (by simp)) (h b (by simp)) (h c (by simp)),
      by simp [nodes, dl, node3, Tr.toList]⟩
  | [a, b, c, d], _, h => ⟨by
        intro y hy; simp [nodes] at hy
        rcases hy with rfl | rfl
        · exact node2_TI (h a (by simp)) (h b (by simp))
        · exact node2_TI (h c (by simp)) (h d (by simp)),
      by simp [nodes, dl, node2, Tr.toList]⟩
  | a :: b :: c :: d :: e :: rest, _, h => by
    have ih := nodes_spec (d :: e :: rest) (by simp) (fun y hy => h y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))))
    have hn : nodes μ (a :: b :: c :: d :: e :: rest) = node3 μ a b c :: nodes μ (d :: e :: rest) := by
      simp [nodes]
    rw [hn]
    refine ⟨?_, ?_⟩
    · intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl | hy
      · exact node3_TI (h a (by simp)) (h b (by simp)) (h c (by simp))
      · exact ih.1 y hy
    · have := ih.2; simp only [dl, List.flatMap_cons] at this ⊢; rw [this]; simp [node3, Tr.toList]
  | [], hl, _ | [_], hl, _ => by simp at hl

theorem foldr_cons_spec {k : Nat} : ∀ (ts : List (Tr A M)) {t : FT A M}, (∀ x ∈ ts, TI μ k x) → FI μ k t →
    FI μ k (ts.foldr (consT μ) t) ∧ (ts.foldr (consT μ) t).toList = dl ts ++ t.toList
  | [], t, _, ht => ⟨ht, by simp [dl]⟩
  | x :: ts, t, h, ht => by
    obtain ⟨i1, i2⟩ := foldr_cons_spec ts (fun y hy => h y (by simp [hy])) ht
    obtain ⟨c1, _, c3⟩ := cons_spec _ i1 (h x (by simp))
    exact ⟨c1, by simp [c3, i2, dl]⟩

theorem foldl_snoc_spec {k : Nat} : ∀ (ts : List (Tr A M)) {t : FT A M}, (∀ x ∈ ts, TI μ k x) → FI μ k t →
    FI μ k (ts.foldl (snocT μ) t) ∧ (ts.foldl (snocT μ) t).toList = t.toList ++ dl ts
  | [], t, _, ht => ⟨ht, by simp [dl]⟩
  | x :: ts, t, h, ht => by
    obtain ⟨c1, _, c3⟩ := snoc_spec t ht (h x (by simp))
    obtain ⟨i1, i2⟩ := foldl_snoc_spec ts (fun y hy => h y (by simp [hy])) c1
    exact ⟨i1, by simp [i2, c3, dl]⟩

theorem app3_spec : ∀ {k : Nat} (t₁ : FT A M) (ts : List (Tr A M)) (t₂ : FT A M),
    FI μ k t₁ → (∀ x ∈ ts, TI μ k x) → FI μ k t₂ →
    FI μ k (app3 μ t₁ ts t₂) ∧ (app3 μ t₁ ts t₂).toList = t₁.toList ++ dl ts ++ t₂.toList
  | k, .empty, ts, t, _, hts, ht => by
    obtain ⟨a, b⟩ := foldr_cons_spec ts hts ht
    exact ⟨a, by simp [app3, b, FT.toList]⟩
  | k, .single x, ts, t, hx, hts, ht => by
    obtain ⟨a, b⟩ := foldr_cons_spec ts hts ht
    obtain ⟨c1, _, c3⟩ := cons_spec _ a hx
    exact ⟨c1, by simp [app3, c3, b, FT.toList]⟩
  | k, .deep m₁ pr₁ mid₁ sf₁, ts, t, h₁, hts, ht => by
    cases t with
    | empty =>
      obtain ⟨a, b⟩ := foldl_snoc_spec ts hts h₁
      exact ⟨a, by simp [app3, b, FT.toList]⟩
    | single x =>
      obtain ⟨a, b⟩ := foldl_snoc_spec ts hts h₁
      obtain ⟨c1, _, c3⟩ := snoc_spec _ a ht
      exact ⟨c1, by simp [app3, c3, b, FT.toList]⟩
    | deep m₂ pr₂ mid₂ sf₂ =>
      have h₁' := h₁
      have ht' := ht
      obtain ⟨hm₁, hpr₁, hmid₁, hsf₁⟩ := h₁
      obtain ⟨hm₂, hpr₂, hmid₂, hsf₂⟩ := ht
      have hlen : 2 ≤ (sf₁ ++ ts ++ pr₂).length := by
        have h1 : 0 < sf₁.length := List.length_pos_iff.mpr hsf₁.1
        have h2 : 0 < pr₂.length := List.length_pos_iff.mpr hpr₂.1
        simp; omega
      have hall : ∀ x ∈ sf₁ ++ ts ++ pr₂, TI μ k x := by
        intro x hx; simp only [List.mem_append] at hx; rcases hx with (hx | hx) | hx
        · exact hsf₁.2 x hx
        · exact hts x hx
        · exact hpr₂.2 x hx
      obtain ⟨n1, n2⟩ := nodes_spec (sf₁ ++ ts ++ pr₂) hlen hall
      obtain ⟨i1, i2⟩ := app3_spec mid₁ (nodes μ (sf₁ ++ ts ++ pr₂)) mid₂ hmid₁ n1 hmid₂
      have e₁ := meas_sound h₁'
      have e₂ := meas_sound ht'
      simp only [FT.meas_empty, FT.meas_single, FT.meas_deep, FT.toList] at e₁ e₂
      refine ⟨⟨?_, hpr₁, i1, hsf₂⟩, ?_⟩
      · rw [meas_sound i1, i2, n2, e₁, e₂, dm_sound hpr₁.2, dm_sound hsf₂.2, dm_sound hts]
        simp [dl, Mon.assoc]
      · simp only [app3, FT.toList]; rw [i2, n2]; simp [dl]

theorem append_spec {k : Nat} (t₁ t₂ : FT A M) (h₁ : FI μ k t₁) (h₂ : FI μ k t₂) :
    FI μ k (append μ t₁ t₂) ∧ (append μ t₁ t₂).toList = t₁.toList ++ t₂.toList ∧
    (append μ t₁ t₂).meas μ = t₁.meas μ ⊞ t₂.meas μ := by
  obtain ⟨a, b⟩ := app3_spec t₁ [] t₂ h₁ (by simp) h₂
  have b' : (append μ t₁ t₂).toList = t₁.toList ++ t₂.toList := by simpa [append, dl] using b
  refine ⟨a, b', ?_⟩
  show FT.meas μ (app3 μ t₁ [] t₂) = _
  rw [meas_sound a, meas_sound h₁, meas_sound h₂, b]; simp [dl]

/-! ### split (obligation 3) -/

theorem deepL_spec {k : Nat} (pr : List (Tr A M)) (mid : FT A M) (sf : List (Tr A M))
    (hpr : ∀ x ∈ pr, TI μ k x) (hmid : FI μ (k + 1) mid) (hsf : DI μ k sf) :
    FI μ k (deepL μ pr mid sf) ∧ (deepL μ pr mid sf).toList = dl pr ++ mid.toList ++ dl sf := by
  match pr, hpr with
  | [], _ =>
    obtain ⟨r1, r2⟩ := rotL_of (viewl_spec mid hmid) hmid hsf
    exact ⟨r1, by simp [deepL, r2, dl]⟩
  | x :: pr', hpr => exact ⟨⟨rfl, ⟨by simp, hpr⟩, hmid, hsf⟩, rfl⟩

theorem deepR_spec {k : Nat} (pr : List (Tr A M)) (mid : FT A M) (sf : List (Tr A M))
    (hpr : DI μ k pr) (hmid : FI μ (k + 1) mid) (hsf : ∀ x ∈ sf, TI μ k x) :
    FI μ k (deepR μ pr mid sf) ∧ (deepR μ pr mid sf).toList = dl pr ++ mid.toList ++ dl sf := by
  match sf, hsf with
  | [], _ =>
    obtain ⟨r1, r2⟩ := rotR_of (viewr_spec mid hmid) hpr hmid
    exact ⟨r1, by simp [deepR, r2, dl]⟩
  | x :: sf', hsf => exact ⟨⟨rfl, hpr, hmid, ⟨by simp, hsf⟩⟩, rfl⟩

theorem splitDigit_spec (p : M → Bool) : ∀ (l : List (Tr A M)) (acc : M), l ≠ [] →
    p acc = false → p (acc ⊞ dm μ l) = true →
    ∃ l₁ x r, splitDigit μ p acc l = some (l₁, x, r) ∧ l = l₁ ++ x :: r ∧
      p (acc ⊞ dm μ l₁) = false ∧ p ((acc ⊞ dm μ l₁) ⊞ x.meas μ) = true
  | [], _, h, _, _ => absurd rfl h
  | [a], acc, _, h0, h1 => ⟨[], a, [], rfl, rfl, by simpa [dm, Mon.op_e] using h0,
      by simpa [dm, Mon.op_e] using h1⟩
  | a :: b :: rest, acc, _, h0, h1 => by
    by_cases hp : p (acc ⊞ a.meas μ) = true
    · exact ⟨[], a, b :: rest, by simp [splitDigit, hp], rfl, by simpa [dm, Mon.op_e] using h0,
        by simpa [dm, Mon.op_e] using hp⟩
    · have hp' : p (acc ⊞ a.meas μ) = false := by simpa using hp
      have h1' : p ((acc ⊞ a.meas μ) ⊞ dm μ (b :: rest)) = true := by
        simpa [dm, Mon.assoc] using h1
      obtain ⟨l₁, x, r, hs, he, hq0, hq1⟩ := splitDigit_spec p (b :: rest) _ (by simp) hp' h1'
      refine ⟨a :: l₁, x, r, ?_, by simp [he], ?_, ?_⟩
      · simp [splitDigit, hp', hs]
      · simpa [dm, Mon.assoc] using hq0
      · simpa [dm, Mon.assoc] using hq1

theorem splitTree_spec (p : M → Bool) : ∀ {k : Nat} (t : FT A M) (acc : M), FI μ k t →
    p acc = false → p (acc ⊞ t.meas μ) = true →
    ∃ l x r, splitTree μ p acc t = some (l, x, r) ∧ FI μ k l ∧ TI μ k x ∧ FI μ k r ∧
      t.toList = l.toList ++ x.toList ++ r.toList ∧
      p (acc ⊞ l.meas μ) = false ∧ p ((acc ⊞ l.meas μ) ⊞ x.meas μ) = true
  | k, .empty, acc, _, h0, h1 => by simp [FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.op_e, h0] at h1
  | k, .single x, acc, hx, h0, h1 =>
    ⟨.empty, x, .empty, rfl, trivial, hx, trivial, by simp [FT.toList],
      by simpa [FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.op_e] using h0, by simpa [FT.meas_empty, FT.meas_single, FT.meas_deep, Mon.op_e] using h1⟩
  | k, .deep m pr mid sf, acc, h, h0, h1 => by
    obtain ⟨hm, hpr, hmid, hsf⟩ := h
    have h1' : p ((((acc ⊞ dm μ pr) ⊞ mid.meas μ)) ⊞ dm μ sf) = true := by
      simpa [FT.meas_empty, FT.meas_single, FT.meas_deep, hm, Mon.assoc] using h1
    by_cases hA : p (acc ⊞ dm μ pr) = true
    · obtain ⟨l₁, x, r, hs, he, hq0, hq1⟩ := splitDigit_spec p pr acc hpr.1 h0 hA
      have hl1 : ∀ y ∈ l₁, TI μ k y := fun y hy => hpr.2 y (by rw [he]; simp [hy])
      have hx : TI μ k x := hpr.2 x (by rw [he]; simp)
      have hr : ∀ y ∈ r, TI μ k y := fun y hy => hpr.2 y (by rw [he]; simp [hy])
      obtain ⟨d1, d2⟩ := digitToTree_spec hl1
      obtain ⟨e1, e2⟩ := deepL_spec r mid sf hr hmid hsf
      refine ⟨digitToTree μ l₁, x, deepL μ r mid sf, by simp [splitTree, hA, hs], d1, hx, e1, ?_, ?_, ?_⟩
      · simp [FT.toList, d2, e2, he, dl]
      · rw [meas_sound d1, d2, ← dm_sound hl1]; exact hq0
      · rw [meas_sound d1, d2, ← dm_sound hl1]; exact hq1
    · have hA' : p (acc ⊞ dm μ pr) = false := by simpa using hA
      by_cases hB : p ((acc ⊞ dm μ pr) ⊞ mid.meas μ) = true
      · obtain ⟨ml, xs, mr, hs, hml, hxs, hmr, hl, hq0, hq1⟩ :=
          splitTree_spec p mid (acc ⊞ dm μ pr) hmid hA' hB
        obtain ⟨nd1, nd2, nd3⟩ := nodeToDigit_spec hxs
        have hq1' : p (((acc ⊞ dm μ pr) ⊞ ml.meas μ) ⊞ dm μ (nodeToDigit xs)) = true := by
          rw [nd3]; exact hq1
        obtain ⟨l₁, x, r, hs2, he, hr0, hr1⟩ := splitDigit_spec p (nodeToDigit xs) _ nd1.1 hq0 hq1'
        have hl1 : ∀ y ∈ l₁, TI μ k y := fun y hy => nd1.2 y (by rw [he]; simp [hy])
        have hx : TI μ k x := nd1.2 x (by rw [he]; simp)
        have hr : ∀ y ∈ r, TI μ k y := fun y hy => nd1.2 y (by rw [he]; simp [hy])
        obtain ⟨f1, f2⟩ := deepR_spec pr ml l₁ hpr hml hl1
        obtain ⟨e1, e2⟩ := deepL_spec r mr sf hr hmr hsf
        refine ⟨deepR μ pr ml l₁, x, deepL μ r mr sf, ?_, f1, hx, e1, ?_, ?_, ?_⟩
        · simp [splitTree, hA', hB, hs, hs2]
        · have : xs.toList = dl l₁ ++ x.toList ++ dl r := by rw [← nd2, he]; simp [dl]
          simp [FT.toList, f2, e2, hl, this]
        · rw [meas_sound f1, f2]
          rw [dm_sound hl1, meas_sound hml] at hr0
          rw [dm_sound hpr.2] at hr0
          simpa [Mon.assoc] using hr0
        · rw [meas_sound f1, f2]
          rw [dm_sound hl1, meas_sound hml] at hr1
          rw [dm_sound hpr.2] at hr1
          simpa [Mon.assoc] using hr1
      · have hB' : p ((acc ⊞ dm μ pr) ⊞ mid.meas μ) = false := by simpa using hB
        obtain ⟨l₁, x, r, hs, he, hq0, hq1⟩ := splitDigit_spec p sf _ hsf.1 hB' h1'
        have hl1 : ∀ y ∈ l₁, TI μ k y := fun y hy => hsf.2 y (by rw [he]; simp [hy])
        have hx : TI μ k x := hsf.2 x (by rw [he]; simp)
        have hr : ∀ y ∈ r, TI μ k y := fun y hy => hsf.2 y (by rw [he]; simp [hy])
        obtain ⟨d1, d2⟩ := digitToTree_spec hr
        obtain ⟨f1, f2⟩ := deepR_spec pr mid l₁ hpr hmid hl1
        refine ⟨deepR μ pr mid l₁, x, digitToTree μ r, by simp [splitTree, hA', hB', hs], f1, hx, d1, ?_, ?_, ?_⟩
        · simp [FT.toList, f2, d2, he, dl]
        · rw [meas_sound f1, f2]
          rw [dm_sound hl1, meas_sound hmid] at hq0
          rw [dm_sound hpr.2] at hq0
          simpa [Mon.assoc] using hq0
        · rw [meas_sound f1, f2]
          rw [dm_sound hl1, meas_sound hmid] at hq1
          rw [dm_sound hpr.2] at hq1
          simpa [Mon.assoc] using hq1

/-! ### `split` at level 0: failures exactly as stated, and the flip point -/

theorem split_trivial (p : M → Bool) (t : FT A M) (h : p Mon.e = true) : ftSplit μ p t = .trivial := by
  simp [ftSplit, h]

theorem split_nosplit (p : M → Bool) (t : FT A M) (h0 : p Mon.e = false) (h : p (t.meas μ) = false) :
    ftSplit μ p t = .noSplit := by
  simp [ftSplit, h0, h]

/-- At level 0 an item is an element. -/
theorem TI0_leaf : ∀ {x : Tr A M}, TI μ 0 x → ∃ a, x = .leaf a
  | .leaf a, _ => ⟨a, rfl⟩
  | .n2 .., h | .n3 .., h => by simp [TI] at h

theorem split_ok (p : M → Bool) (t : FT A M) (ht : FI μ 0 t) (h0 : p Mon.e = false)
    (h1 : p (t.meas μ) = true) :
    ∃ l a r, ftSplit μ p t = .ok l (.leaf a) r ∧ FI μ 0 l ∧ FI μ 0 r ∧
      t.toList = l.toList ++ a :: r.toList ∧
      p (mf (l.toList.map μ)) = false ∧ p (mf (l.toList.map μ) ⊞ μ a) = true := by
  have h1' : p (Mon.e ⊞ t.meas μ) = true := by simpa [Mon.e_op] using h1
  obtain ⟨l, x, r, hs, hl, hx, hr, he, hq0, hq1⟩ := splitTree_spec p t Mon.e ht h0 h1'
  obtain ⟨a, rfl⟩ := TI0_leaf hx
  refine ⟨l, a, r, by simp [ftSplit, h0, h1, hs], hl, hr, by simpa [Tr.toList] using he, ?_, ?_⟩
  · rw [← meas_sound hl]; simpa [Mon.e_op] using hq0
  · rw [← meas_sound hl]; simpa [Mon.e_op, Tr.meas_leaf, Tr.meas_n2, Tr.meas_n3] using hq1

/-! ### Obligation 4: uniqueness of the flip point for monotone `p`, hence shape-freedom -/

def Monotone (p : M → Bool) : Prop := ∀ x y, p x = true → p (x ⊞ y) = true

theorem flip_unique : ∀ (p : M → Bool), Monotone p →
    ∀ (l₁ r₁ l₂ r₂ : List A) (a₁ a₂ : A), l₁ ++ a₁ :: r₁ = l₂ ++ a₂ :: r₂ →
    p (mf (l₁.map μ)) = false → p (mf (l₁.map μ) ⊞ μ a₁) = true →
    p (mf (l₂.map μ)) = false → p (mf (l₂.map μ) ⊞ μ a₂) = true →
    l₁ = l₂ ∧ a₁ = a₂ ∧ r₁ = r₂
  | _, _, [], r₁, [], r₂, a₁, a₂, he, _, _, _, _ => by
    simp at he; exact ⟨rfl, he.1, he.2⟩
  | p, hp, [], r₁, b :: l₂, r₂, a₁, a₂, he, _, h1, h2, _ => by
    simp at he; obtain ⟨rfl, rfl⟩ := he
    have := hp (μ a₁) (mf (l₂.map μ)) (by simpa [Mon.e_op] using h1)
    simp [this] at h2
  | p, hp, b :: l₁, r₁, [], r₂, a₁, a₂, he, h1, _, _, h2 => by
    simp at he; obtain ⟨rfl, rfl⟩ := he
    have := hp (μ b) (mf (l₁.map μ)) (by simpa [Mon.e_op] using h2)
    simp [this] at h1
  | p, hp, b :: l₁, r₁, c :: l₂, r₂, a₁, a₂, he, h0, h1, h2, h3 => by
    simp only [List.cons_append, List.cons.injEq] at he; obtain ⟨rfl, he⟩ := he
    have p' : Monotone (fun x => p (μ b ⊞ x)) := fun x y hx => by simpa [Mon.assoc] using hp _ y hx
    have := flip_unique (fun x => p (μ b ⊞ x)) p' l₁ r₁ l₂ r₂ a₁ a₂ he
      (by simpa using h0) (by simpa [Mon.assoc] using h1) (by simpa using h2) (by simpa [Mon.assoc] using h3)
    exact ⟨by rw [this.1], this.2⟩

/-- **Shape is not observable through `split`** (monotone `p`): two well-formed trees with the
same sequence give results with the same element and the same sequences on each side. -/
theorem split_shape_free (p : M → Bool) (hp : Monotone p) (t₁ t₂ : FT A M) (h₁ : FI μ 0 t₁)
    (h₂ : FI μ 0 t₂) (he : t₁.toList = t₂.toList) (h0 : p Mon.e = false) (h1 : p (t₁.meas μ) = true) :
    ∃ l₁ r₁ l₂ r₂ a, ftSplit μ p t₁ = .ok l₁ (.leaf a) r₁ ∧ ftSplit μ p t₂ = .ok l₂ (.leaf a) r₂ ∧
      l₁.toList = l₂.toList ∧ r₁.toList = r₂.toList := by
  have h1₂ : p (t₂.meas μ) = true := by rw [meas_sound h₂, ← he, ← meas_sound h₁]; exact h1
  obtain ⟨l₁, a₁, r₁, s₁, -, -, e₁, p₁, q₁⟩ := split_ok p t₁ h₁ h0 h1
  obtain ⟨l₂, a₂, r₂, s₂, -, -, e₂, p₂, q₂⟩ := split_ok p t₂ h₂ h0 h1₂
  obtain ⟨u1, u2, u3⟩ := flip_unique p hp _ _ _ _ _ _ (e₁.symm.trans (he.trans e₂)) p₁ q₁ p₂ q₂
  subst u2
  exact ⟨l₁, r₁, l₂, r₂, a₁, s₁, s₂, u1, u3⟩

/-- `measure` is a function of the sequence (shape-free). -/
theorem measure_shape_free {t₁ t₂ : FT A M} (h₁ : FI μ 0 t₁) (h₂ : FI μ 0 t₂)
    (he : t₁.toList = t₂.toList) : t₁.meas μ = t₂.meas μ := by
  rw [meas_sound h₁, meas_sound h₂, he]

end proofs

/-! ### The challenge's example run (by `decide`) -/

section examples

instance : Mon Nat where
  op := (· + ·)
  e := 0
  assoc := Nat.add_assoc
  e_op := Nat.zero_add
  op_e := Nat.add_zero

/-- Max-priority monoid `(ℤ ∪ {−∞}, max, −∞)`. -/
inductive MaxI where
  | negInf
  | v (z : Int)
  deriving DecidableEq, Repr

def MaxI.max : MaxI → MaxI → MaxI
  | .negInf, b => b
  | a, .negInf => a
  | .v x, .v y => .v (Max.max x y)

instance : Mon MaxI where
  op := MaxI.max
  e := .negInf
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [MaxI.max, Int.max_assoc]
  e_op := by intro a; cases a <;> rfl
  op_e := by intro a; cases a <;> rfl

/-- Free monoid `(A*, ++, [])`, here over `Nat`. Non-commutative. -/
instance : Mon (List Nat) where
  op := (· ++ ·)
  e := []
  assoc := List.append_assoc
  e_op := List.nil_append
  op_e := List.append_nil

/-- Size measure `μ ≡ 1`; elements a..e are 1..5. -/
def one : Nat → Nat := fun _ => 1
def tS : FT Nat Nat := fromList one [1, 2, 3, 4, 5]

def splitView {A M : Type} [Mon M] : SplitRes A M → Option (List A × A × List A)
  | .ok l (.leaf a) r => some (l.toList, a, r.toList)
  | _ => none

def isTrivial {A M : Type} : SplitRes A M → Bool
  | .trivial => true
  | _ => false

def isNoSplit {A M : Type} : SplitRes A M → Bool
  | .noSplit => true
  | _ => false

theorem ex_tS_list : tS.toList = [1, 2, 3, 4, 5] := by decide

/-- `split(λn. n>2, t) = Ok([a,b], c, [d,e])`. -/
theorem ex_split_gt2 : splitView (ftSplit one (fun n => decide (n > 2)) tS) = some ([1, 2], 3, [4, 5]) := by
  decide
/-- `split(λn. n>9, t) = Err(NoSplitPoint)`. -/
theorem ex_split_gt9 : isNoSplit (ftSplit one (fun n => decide (n > 9)) tS) = true := by decide
/-- `split(λn. n≥0, t) = Err(TrivialPredicate)`. -/
theorem ex_split_ge0 : isTrivial (ftSplit one (fun n => decide (n ≥ 0)) tS) = true := by decide

/-- Max-priority: a:3, b:7, c:7, d:1 (elements 1..4). -/
def prio : Nat → MaxI
  | 1 => .v 3 | 2 => .v 7 | 3 => .v 7 | 4 => .v 1 | _ => .negInf
def ge7 : MaxI → Bool
  | .v z => decide (z ≥ 7)
  | .negInf => false
def uM : FT Nat MaxI := fromList prio [1, 2, 3, 4]

/-- `split(λp. p≥7, u) = Ok([a], b, [c,d])`: the first maximum, not `c`. -/
theorem ex_split_max : splitView (ftSplit prio ge7 uM) = some ([1], 2, [3, 4]) := by decide

/-- Free monoid: `measure(append(fromList[a,b], fromList[c])) = [a,b,c]` (not `[c,a,b]`). -/
def single1 : Nat → List Nat := fun x => [x]
theorem ex_free_measure :
    (append single1 (fromList single1 [1, 2]) (fromList single1 [3])).meas single1 = [1, 2, 3] := by
  decide

/-- `viewl(empty) = EmptyL`. -/
theorem ex_viewl_empty : (viewl one (FT.empty : FT Nat Nat)).isNone = true := by decide

/-- Persistence: after `t' = cons(z, t)`, `toList t` is unchanged and `toList t' = z :: toList t`. -/
theorem ex_persist :
    tS.toList = [1, 2, 3, 4, 5] ∧ (consT one (.leaf 26) tS).toList = [26, 1, 2, 3, 4, 5] := by decide

/-- `lookup_index` on the size instance (`μ ≡ 1`): the element at index `i` is the split point of
`λn. n > i`; `IndexOutOfRange` iff `i ≥ measure t`. -/
def lookupIndex (i : Nat) (t : FT Nat Nat) : Option Nat :=
  match ftSplit one (fun n => decide (n > i)) t with
  | .ok _ (.leaf a) _ => some a
  | _ => none

theorem ex_lookup : lookupIndex 2 tS = some 3 ∧ lookupIndex 5 tS = none ∧ lookupIndex 0 tS = some 1 := by
  decide

end examples

end Quintessence.Validation.V3.C1

#print axioms Quintessence.Validation.V3.C1.meas_sound
#print axioms Quintessence.Validation.V3.C1.cons_spec
#print axioms Quintessence.Validation.V3.C1.snoc_spec
#print axioms Quintessence.Validation.V3.C1.viewl_spec
#print axioms Quintessence.Validation.V3.C1.viewr_spec
#print axioms Quintessence.Validation.V3.C1.append_spec
#print axioms Quintessence.Validation.V3.C1.split_ok
#print axioms Quintessence.Validation.V3.C1.split_shape_free
#print axioms Quintessence.Validation.V3.C1.measure_shape_free
#print axioms Quintessence.Validation.V3.C1.ex_split_max
#print axioms Quintessence.Validation.V3.C1.ex_free_measure
