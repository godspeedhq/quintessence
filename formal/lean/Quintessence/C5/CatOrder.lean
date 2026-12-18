import Quintessence.C5.L5
import Quintessence.C43.LogicInv

/-!
# C-5.4 Δ9 / Fix 52: CAT and LET-Σ do not depend on the enumeration order (RC-4, spec issue 4)

Status: **Machine-checked** (phase 2). Spec: `foundations/candidates/C-5.4.md` (draft 5) (C-5.4's Δ numbering is C-5.2's and C-5.3's; M-2), Δ9
"`[y := CAT_{x̄; k}[u : φ]] ψ`" and "`[y := Σ_{x̄}[u : φ]] ψ`", FS-1.3 `<`, Fix 61 `≤_val`.

**Result: CAT is order-independent as written.** C-5.4 (as C-5.3) defines LET-CAT's value from the
**set** `P` of (key, piece) pairs: `⊥` on a `⊥`/ill-sorted key or piece, on keys of two sorts,
or on two distinct pairs of `P` with equal keys; otherwise the pieces of `P` in increasing
key order under FS-1.3's `<`. The model (`L5.catAgg`) computes this from a **list** of
generated pairs, deduplicates it, and sorts it by insertion (`sortByKey`). Here:

* `catAgg_setEq` — **`catAgg` depends only on the set of generated pairs**: two lists with the
  same members (any order, any multiplicities) give the same value, `⊥` included;
  `catAgg_perm` is the permutation special case;
* `catOf_setEq` — LET-CAT's value depends only on the **set** of candidate bindings;
  `sumOf_perm` — LET-Σ's value depends only on the candidate list up to permutation (Σ counts
  each binding once, so the right notion for Σ is a duplicate-free enumeration, which
  `tuples D N s̄` is when `D` is; see `GenericSet`);
* `sortByKey_sorted`, `sortByKey_perm`, `eq_of_perm_sorted` — the order lemma: under the
  conditions that survive the strictness tests (keys of one sort among `Int`/`Str`, distinct
  pairs with distinct keys), `<` is a strict total order on the keys of `P`, and any two
  enumerations of `P` sort to the same list;
* `ltVal_eq_ltV_key` — on keys that pass Fix 52's tests, Fix 61's `≤_val`-strict order and
  FS-1.3's `<` coincide; so reading the key order as Fix 61's (the cost-side order) or as
  FS-1.3's (Δ9's text) gives the same CAT;
* `mixed_sorts_order_dependent`, `equal_keys_order_dependent` — concrete witnesses that the
  two strictness clauses "keys not all of one sort" and "two distinct pairs with equal keys"
  are **necessary** for order-independence: without them, insertion sort gives different
  strings on the two enumerations of the same two-element set.

So RC-4's CAT obligation holds under the C-5.4 (= C-5.3) definition, and spec issue 4 is settled in the
positive (the spec should still *state* the lemma, since its proof uses the one-sort clause).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Str dedup SetEq ltV mem_dedup nodup_dedup dedup_perm sumI)

/-! ## FS-1.3 `<` on keys -/

theorem ltV_irrefl (v : Val) : ltV v v = false := by
  cases v <;> simp [ltV, List.lt_irrefl]

theorem ltV_trans {a b c : Val} (h1 : ltV a b = true) (h2 : ltV b c = true) : ltV a c = true := by
  cases a <;> cases b <;> cases c <;> simp [ltV] at h1 h2 ⊢
  all_goals first | omega | exact List.lt_trans h1 h2

/-- Two good keys of one sort that differ are `<`-comparable. -/
theorem key_tri {a b : Val} (ha : goodKey a = true) (hb : goodKey b = true)
    (hs : keySort b = keySort a) (hne : a ≠ b) : ltV a b = true ∨ ltV b a = true := by
  cases a <;> cases b <;> simp [goodKey, keySort] at ha hb hs
  case int.int x y =>
    have : x ≠ y := fun e => hne (congrArg Val.int e)
    simp only [ltV, decide_eq_true_eq]; omega
  case str.str x y =>
    have : x ≠ y := fun e => hne (congrArg Val.str e)
    simp only [ltV, decide_eq_true_eq]
    rcases str_tri x y with h | h | h
    · exact Or.inl h
    · exact absurd h this
    · exact Or.inr h

/-- **Fix 61 vs FS-1.3.** On keys that pass Fix 52 (both `Int` or both `Str`), Fix 61's strict
order `<_val` is FS-1.3's `<`. -/
theorem ltVal_eq_ltV_key {a b : Val} (ha : goodKey a = true) (hb : goodKey b = true)
    (hs : keySort b = keySort a) : ltVal a b = ltV a b := by
  cases a <;> cases b <;> simp [goodKey, keySort] at ha hb hs <;> rfl

/-! ## Insertion sort by key -/

theorem insertByKey_perm (p : Val × Val) : ∀ l, (insertByKey p l).Perm (p :: l)
  | [] => List.Perm.refl _
  | q :: qs => by
    unfold insertByKey
    split
    · exact List.Perm.refl _
    · exact ((insertByKey_perm p qs).cons q).trans (List.Perm.swap p q qs)

theorem sortByKey_cons (p : Val × Val) (l : List (Val × Val)) :
    sortByKey (p :: l) = insertByKey p (sortByKey l) := rfl

theorem sortByKey_perm : ∀ l : List (Val × Val), (sortByKey l).Perm l
  | [] => List.Perm.refl _
  | p :: l => (insertByKey_perm p _).trans ((sortByKey_perm l).cons p)

/-- The key order on pairs. -/
abbrev KLt (a b : Val × Val) : Prop := ltV a.1 b.1 = true

theorem insertByKey_sorted (p : Val × Val) : ∀ l : List (Val × Val), l.Pairwise KLt →
    (∀ q ∈ l, KLt p q ∨ KLt q p) → (insertByKey p l).Pairwise KLt
  | [], _, _ => List.pairwise_singleton _ _
  | q :: qs, hs, hc => by
    have hs' := List.pairwise_cons.1 hs
    unfold insertByKey
    split
    · rename_i h
      refine List.Pairwise.cons ?_ hs
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h
      · exact ltV_trans h (hs'.1 r hr)
    · rename_i h
      have hqp : KLt q p := by
        rcases hc q List.mem_cons_self with h' | h'
        · exact absurd h' h
        · exact h'
      refine List.Pairwise.cons ?_
        (insertByKey_sorted p qs hs'.2 (fun r hr => hc r (List.mem_cons_of_mem _ hr)))
      intro r hr
      rcases List.mem_cons.1 ((insertByKey_perm p qs).mem_iff.1 hr) with rfl | hr
      · exact hqp
      · exact hs'.1 r hr

/-- On a duplicate-free list whose distinct members have comparable keys, `sortByKey` is
strictly increasing in the key. -/
theorem sortByKey_sorted : ∀ l : List (Val × Val), l.Nodup →
    (∀ p ∈ l, ∀ q ∈ l, p ≠ q → KLt p q ∨ KLt q p) → (sortByKey l).Pairwise KLt
  | [], _, _ => List.Pairwise.nil
  | p :: l, hn, hc => by
    have hn' := List.nodup_cons.1 hn
    rw [sortByKey_cons]
    apply insertByKey_sorted p _ (sortByKey_sorted l hn'.2 (fun a ha b hb =>
      hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))
    intro q hq
    have hq' := (sortByKey_perm l).mem_iff.1 hq
    exact hc p List.mem_cons_self q (List.mem_cons_of_mem _ hq') (fun e => hn'.1 (by subst e; exact hq'))

/-- Two strictly sorted permutations of each other are equal (irreflexive transitive `R`). -/
theorem eq_of_perm_sorted {α : Type} {R : α → α → Prop} (hirr : ∀ a, ¬ R a a)
    (htr : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l1 l2 : List α}, l1.Perm l2 → l1.Pairwise R → l2.Pairwise R → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h _ _; exact (List.perm_nil.1 h.symm).symm
  | cons a t1 ih =>
    intro l2 h h1 h2
    cases l2 with
    | nil => exact absurd (List.perm_nil.1 h) (by simp)
    | cons b t2 =>
      have h1' := List.pairwise_cons.1 h1
      have h2' := List.pairwise_cons.1 h2
      by_cases e : a = b
      · subst e
        rw [ih (List.perm_cons a |>.1 h) h1'.2 h2'.2]
      · have ha : a ∈ t2 := by
          have := h.mem_iff.1 List.mem_cons_self
          rcases List.mem_cons.1 this with h' | h'
          · exact absurd h' e
          · exact h'
        have hb : b ∈ t1 := by
          have := h.mem_iff.2 List.mem_cons_self
          rcases List.mem_cons.1 this with h' | h'
          · exact absurd h'.symm e
          · exact h'
        exact absurd (htr a b a (h1'.1 b hb) (h2'.1 a ha)) (hirr a)

theorem sortByKey_eq_of_perm {l1 l2 : List (Val × Val)} (hp : l1.Perm l2) (hn : l1.Nodup)
    (hc : ∀ p ∈ l1, ∀ q ∈ l1, p ≠ q → KLt p q ∨ KLt q p) : sortByKey l1 = sortByKey l2 := by
  have hn2 : l2.Nodup := hp.nodup_iff.1 hn
  have hc2 : ∀ p ∈ l2, ∀ q ∈ l2, p ≠ q → KLt p q ∨ KLt q p := fun p hp' q hq' =>
    hc p (hp.mem_iff.2 hp') q (hp.mem_iff.2 hq')
  apply eq_of_perm_sorted (R := KLt) (fun a h => by simp [KLt, ltV_irrefl] at h)
    (fun a b c h1 h2 => ltV_trans h1 h2)
  · exact (sortByKey_perm l1).trans (hp.trans (sortByKey_perm l2).symm)
  · exact sortByKey_sorted l1 hn hc
  · exact sortByKey_sorted l2 hn2 hc2

/-! ## The strictness tests read only the set -/

/-- `catOK` with the one-sort test stated pairwise (no reference to the first element). -/
def catOK' (ps : List (Val × Val)) : Bool :=
  ps.all (fun p => goodKey p.1 && goodPiece p.2) &&
    ps.all (fun p => ps.all (fun q => decide (keySort q.1 = keySort p.1)))

theorem catOK_eq : ∀ ps : List (Val × Val), catOK ps = catOK' ps
  | [] => rfl
  | p :: ps => by
    dsimp only [catOK, catOK']
    congr 1
    apply Bool.eq_iff_iff.2
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h r hr
      apply List.all_eq_true.2
      intro q hq
      have h1 := of_decide_eq_true (h q hq)
      have h2 := of_decide_eq_true (h r hr)
      exact decide_eq_true (h1.trans h2.symm)
    · intro h q hq
      exact List.all_eq_true.1 (h p List.mem_cons_self) q hq

theorem catOK'_setEq {l1 l2 : List (Val × Val)} (h : SetEq l1 l2) : catOK' l1 = catOK' l2 := by
  unfold catOK'
  have e1 : l1.all (fun p => goodKey p.1 && goodPiece p.2) =
      l2.all (fun p => goodKey p.1 && goodPiece p.2) := h.all _
  have e2 : ∀ p : Val × Val, l1.all (fun q => decide (keySort q.1 = keySort p.1)) =
      l2.all (fun q => decide (keySort q.1 = keySort p.1)) := fun p => h.all _
  have e3 : l1.all (fun p => l2.all (fun q => decide (keySort q.1 = keySort p.1))) =
      l2.all (fun p => l2.all (fun q => decide (keySort q.1 = keySort p.1))) := h.all _
  rw [e1]
  simp only [e2]
  rw [e3]

/-- Fix 52's "two distinct pairs of `P` with equal keys" test. -/
def uniqB (P : List (Val × Val)) : Bool :=
  P.all (fun p => P.all (fun q => decide (p = q) || !decide (p.1 = q.1)))

theorem uniqB_perm {l1 l2 : List (Val × Val)} (h : l1.Perm l2) : uniqB l1 = uniqB l2 := by
  unfold uniqB
  have e2 : ∀ p : Val × Val, l1.all (fun q => decide (p = q) || !decide (p.1 = q.1)) =
      l2.all (fun q => decide (p = q) || !decide (p.1 = q.1)) := fun p => h.all_eq
  simp only [e2]
  exact h.all_eq

theorem catAgg_eq (ps : List (Val × Val)) : catAgg ps =
    if catOK ps then
      (if uniqB (dedup ps) then .str ((sortByKey (dedup ps)).flatMap (fun p => pieceStr p.2)) else .bot)
    else .bot := rfl

/-- After the strictness tests pass, distinct members of `P` have comparable keys. -/
theorem key_tri_of_ok {l : List (Val × Val)} (hc : catOK l = true) (hu : uniqB (dedup l) = true) :
    ∀ p ∈ dedup l, ∀ q ∈ dedup l, p ≠ q → KLt p q ∨ KLt q p := by
  intro p hp q hq hne
  rw [catOK_eq] at hc
  simp only [catOK', Bool.and_eq_true] at hc
  have hp' := mem_dedup.1 hp
  have hq' := mem_dedup.1 hq
  have hkp := List.all_eq_true.1 hc.1 p hp'
  have hkq := List.all_eq_true.1 hc.1 q hq'
  simp only [Bool.and_eq_true] at hkp hkq
  have hs := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hc.2 p hp') q hq')
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hu p hp) q hq
  have hne1 : p.1 ≠ q.1 := by
    intro e
    simp [e, hne] at h1
  exact key_tri hkp.1 hkq.1 hs hne1

/-- **RC-4, CAT half: CAT reads its pairs as a set.** Two lists of generated (key, piece)
pairs with the same members give the same CAT value (`⊥` included), whatever the order and
the multiplicities. -/
theorem catAgg_setEq {ps qs : List (Val × Val)} (h : SetEq ps qs) : catAgg ps = catAgg qs := by
  have hok : catOK ps = catOK qs := by rw [catOK_eq, catOK_eq]; exact catOK'_setEq h
  have hP : (dedup ps).Perm (dedup qs) := dedup_perm h
  have hu : uniqB (dedup ps) = uniqB (dedup qs) := uniqB_perm hP
  rw [catAgg_eq, catAgg_eq, hok, hu]
  split
  · rename_i hc
    split
    · rename_i hv
      rw [sortByKey_eq_of_perm hP.symm (nodup_dedup qs) (key_tri_of_ok hc hv)]
    · rfl
  · rfl

theorem catAgg_perm {ps qs : List (Val × Val)} (h : ps.Perm qs) : catAgg ps = catAgg qs :=
  catAgg_setEq (fun _ => h.mem_iff)

/-- **LET-CAT's value depends only on the set of candidate bindings.** -/
theorem catOf_setEq (H : Str → Str) (P : Params) {c1 c2 : List (List Val)} (h : SetEq c1 c2)
    (xs : List Nat) (env : Nat → Val) (k u : Term) (sat : List Val → Bool) :
    catOf H P c1 xs env k u sat = catOf H P c2 xs env k u sat := by
  unfold catOf
  exact catAgg_setEq (SetEq.map _ (SetEq.filter sat h))

/-- **LET-Σ's value depends only on the candidate enumeration up to permutation.** -/
theorem sumOf_perm (H : Str → Str) (P : Params) {c1 c2 : List (List Val)} (h : c1.Perm c2)
    (xs : List Nat) (env : Nat → Val) (u : Term) (sat : List Val → Bool) :
    sumOf H P c1 xs env u sat = sumOf H P c2 xs env u sat := by
  unfold sumOf
  rw [C43.sumI_perm (h.map _)]

/-! ## The two strictness clauses are necessary for order-independence -/

/-- Without "keys all of one sort": an `Int` key and a `Str` key are `<`-incomparable, and
insertion sort returns the two enumerations of `{(1, "a"), ("x", "b")}` in different orders. -/
theorem mixed_sorts_order_dependent :
    (sortByKey [(.int 1, .str [97]), (.str [120], .str [98])]).flatMap (fun p => pieceStr p.2) ≠
      (sortByKey [(.str [120], .str [98]), (.int 1, .str [97])]).flatMap (fun p => pieceStr p.2) := by
  decide

/-- Without "distinct pairs have distinct keys": `{(1, "a"), (1, "b")}` sorts to `"ab"` or
`"ba"` depending on the enumeration. -/
theorem equal_keys_order_dependent :
    (sortByKey [(.int 1, .str [97]), (.int 1, .str [98])]).flatMap (fun p => pieceStr p.2) ≠
      (sortByKey [(.int 1, .str [98]), (.int 1, .str [97])]).flatMap (fun p => pieceStr p.2) := by
  decide

/-- With the clauses, Fix 52 makes both instances `⊥` on either enumeration. -/
theorem strict_instances_bot :
    catAgg [(.int 1, .str [97]), (.str [120], .str [98])] = .bot ∧
      catAgg [(.int 1, .str [97]), (.int 1, .str [98])] = .bot := by
  decide

end Quintessence.C5
