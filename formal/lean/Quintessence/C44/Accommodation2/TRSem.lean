import Quintessence.C44.Accommodation2.TRDefs

/-!
# `S_TR`: the semantic invariant and its preservation (F-015, MC-T24)

Status: **Machine-checked.** Pure combinatorics on row lists (no L₀).

* `TInv N R C`: `Inv_TR` (1)–(8) on typed `Node`/`Root`/`Child` rows, read
  semantically (`isN`, `AncR`).
* `AncR` toolkit: `ancR_mono`, `ancR_trans`, `ancR_split` (a path either avoids `x`
  or passes through it).
* Positions: `deg_iff` (on a contiguous child list, `i ≤ deg(p) ↔ i = 0 ∨
  position i−1 is occupied`), from `nodup_down_iff`.
* `detach` / `attach` on rows (`mem_detach`, `mem_attach`) and the preservation lemmas
  `tinv_ins`, `tinv_del`, `tinv_mv`: the three §3.4 operations keep `Inv_TR`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## Basic definitions -/

def isN (N : List (List Val)) (x : Nat) : Prop := ∃ l, [Val.id x, Val.str l] ∈ N

def occ (C : List (List Val)) (p : Nat) (j : Int) : Prop := ∃ y, [Val.id p, Val.int j, Val.id y] ∈ C

def TyN (N : List (List Val)) : Prop := ∀ t ∈ N, ∃ x l, t = [Val.id x, Val.str l]
def TyR (R : List (List Val)) : Prop := ∀ t ∈ R, ∃ x, t = [Val.id x]
def TyC (C : List (List Val)) : Prop := ∀ t ∈ C, ∃ p i x, t = [Val.id p, Val.int i, Val.id x]

/-- Clauses (6), (7) of `Inv_TR` (the `Child` part). -/
structure CInv (C : List (List Val)) : Prop where
  ty : TyC C
  s6 : ∀ p i x p' i', [Val.id p, Val.int i, Val.id x] ∈ C → [Val.id p', Val.int i', Val.id x] ∈ C → p = p' ∧ i = i'
  s7a : ∀ p i x y, [Val.id p, Val.int i, Val.id x] ∈ C → [Val.id p, Val.int i, Val.id y] ∈ C → x = y
  s7b : ∀ p i x, [Val.id p, Val.int i, Val.id x] ∈ C → 0 ≤ i ∧ (i = 0 ∨ occ C p (i - 1))

/-- **`Inv_TR`, semantically**, on typed rows. -/
structure TInv (N R C : List (List Val)) : Prop where
  tyN : TyN N
  tyR : TyR R
  ci : CInv C
  s1 : ∀ x l l', [Val.id x, Val.str l] ∈ N → [Val.id x, Val.str l'] ∈ N → l = l'
  s2a : ∃ x, [Val.id x] ∈ R
  s2b : ∀ x y, [Val.id x] ∈ R → [Val.id y] ∈ R → x = y
  s3 : ∀ x, [Val.id x] ∈ R → isN N x
  s4 : ∀ p i x, [Val.id p, Val.int i, Val.id x] ∈ C → isN N p ∧ isN N x
  s5a : ∀ x, isN N x → [Val.id x] ∉ R → ∃ p i, [Val.id p, Val.int i, Val.id x] ∈ C
  s5b : ∀ x, [Val.id x] ∈ R → ∀ p i, [Val.id p, Val.int i, Val.id x] ∉ C
  s8 : ∀ x, isN N x → [Val.id x] ∉ R → ∃ r, [Val.id r] ∈ R ∧ AncR C x r

/-! ## `ents`, `parOf` -/

theorem mem_entsTR {s : SSt} {x : Nat} : x ∈ entsTR s ↔ ∃ l, [Val.id x, l] ∈ s NODE := by
  unfold entsTR
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, he⟩
    unfold entOf at he
    split at he
    · cases he; exact ⟨_, ht⟩
    · cases he
  · rintro ⟨l, h⟩
    exact ⟨_, h, rfl⟩

theorem ents_isN {s : SSt} (hT : TyN (s NODE)) {x : Nat} : x ∈ entsTR s ↔ isN (s NODE) x := by
  rw [mem_entsTR]
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨_, l', he⟩ := hT _ h
    simp only [List.cons.injEq] at he
    obtain ⟨_, rfl, _⟩ := he
    exact ⟨_, h⟩
  · rintro ⟨l, h⟩; exact ⟨_, h⟩

theorem parStep_some {x p : Nat} {i : Int} {t : List Val} (h : parStep x t = some (p, i)) :
    t = [Val.id p, Val.int i, Val.id x] := by
  unfold parStep at h
  split at h
  · split at h
    · cases h; subst_vars; rfl
    · cases h
  · cases h

theorem parOf_some {C : List (List Val)} {x p : Nat} {i : Int} (h : parOf C x = some (p, i)) :
    [Val.id p, Val.int i, Val.id x] ∈ C := by
  induction C with
  | nil => simp [parOf] at h
  | cons t C ih =>
    unfold parOf at h
    rw [List.findSome?_cons] at h
    split at h
    · rename_i b hb
      cases h
      rw [parStep_some hb]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem parOf_none {C : List (List Val)} {x : Nat} (h : parOf C x = none) :
    ∀ p i, [Val.id p, Val.int i, Val.id x] ∉ C := by
  induction C with
  | nil => intro p i h'; cases h'
  | cons t C ih =>
    unfold parOf at h
    rw [List.findSome?_cons] at h
    split at h
    · cases h
    · rename_i hb
      intro p i hm
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [parStep] at hb
      · exact ih h p i hm

/-- On `CInv`, a row `Child(p, i, x)` determines `parOf`. -/
theorem parOf_eq {C : List (List Val)} (hC : CInv C) {x p : Nat} {i : Int}
    (h : [Val.id p, Val.int i, Val.id x] ∈ C) : parOf C x = some (p, i) := by
  cases hp : parOf C x with
  | none => exact absurd h (parOf_none hp p i)
  | some q =>
    obtain ⟨p', i'⟩ := q
    have := hC.s6 _ _ _ _ _ (parOf_some hp) h
    rw [this.1, this.2]

/-! ## `AncR` -/

def PP (C : List (List Val)) (P y : Nat) : Prop := ∃ j : Int, [Val.id P, Val.int j, Val.id y] ∈ C

theorem ancR_mono {C C' : List (List Val)} (h : ∀ P j y, [Val.id P, Val.int j, Val.id y] ∈ C → PP C' P y)
    {b a : Nat} (ha : AncR C b a) : AncR C' b a := by
  induction ha with
  | par hm => obtain ⟨j, hj⟩ := h _ _ _ hm; exact .par hj
  | up _ hm ih => obtain ⟨j, hj⟩ := h _ _ _ hm; exact .up ih hj

theorem ancR_trans {C : List (List Val)} {b m a : Nat} (h1 : AncR C b m) (h2 : AncR C m a) : AncR C b a := by
  induction h2 with
  | par hm => exact .up h1 hm
  | up _ hm ih => exact .up ih hm

theorem ancR_parent {C : List (List Val)} {b m : Nat} (h : AncR C b m) : ∃ i w, [Val.id m, Val.int i, Val.id w] ∈ C := by
  cases h with
  | par hm => exact ⟨_, _, hm⟩
  | up _ hm => exact ⟨_, _, hm⟩

/-- A path from `y` either avoids `x` (as a child) or reaches `x`. -/
theorem ancR_split {C C1 : List (List Val)} {x : Nat}
    (h : ∀ P j y, [Val.id P, Val.int j, Val.id y] ∈ C → y ≠ x → PP C1 P y)
    {y a : Nat} (ha : AncR C y a) (hy : y ≠ x) : AncR C1 y a ∨ AncR C1 y x := by
  induction ha with
  | par hm => obtain ⟨j, hj⟩ := h _ _ _ hm hy; exact Or.inl (.par hj)
  | @up m a i h1 hm ih =>
    rcases ih with h1 | h1
    · by_cases hmx : m = x
      · subst hmx; exact Or.inr h1
      · obtain ⟨j, hj⟩ := h _ _ _ hm hmx; exact Or.inl (.up h1 hj)
    · exact Or.inr h1

/-! ## Positions -/

theorem nodup_sub_length {α : Type} [DecidableEq α] : ∀ {l1 l2 : List α}, l1.Nodup → l1 ⊆ l2 → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hs => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hs List.mem_cons_self
    have hs' : l1 ⊆ l2.erase a := by
      intro b hb
      have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hba).2 (hs (List.mem_cons_of_mem _ hb))
    have := nodup_sub_length hnd.2 hs'
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem down_closed {S : List Int} (hdc : ∀ j ∈ S, j = 0 ∨ j - 1 ∈ S) :
    ∀ (n : Nat) (j : Int), j ∈ S → 0 ≤ j - n → j - n ∈ S := by
  intro n
  induction n with
  | zero => intro j hj _; simpa using hj
  | succ n ih =>
    intro j hj hn
    have h1 := ih j hj (by omega)
    rcases hdc _ h1 with h | h
    · omega
    · have : j - n - 1 = j - ↑(n + 1) := by push_cast; omega
      rw [← this]; exact h

theorem range_sub {S : List Int} (hdc : ∀ j ∈ S, j = 0 ∨ j - 1 ∈ S) {j : Int} (hj : j ∈ S) (h0 : 0 ≤ j) :
    ((List.range (j.toNat + 1)).map (fun k : Nat => (k : Int))) ⊆ S := by
  intro k hk
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
  rw [List.mem_range] at hm
  have := down_closed hdc (j.toNat - m) j hj (by omega)
  have e : j - ↑(j.toNat - m) = (m : Int) := by omega
  rw [e] at this; exact this

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, h => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on f hnd.2 (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have := h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) he.symm
    subst this; exact hnd.1 hb

theorem nodup_range_int (n : Nat) : ((List.range n).map (fun k : Nat => (k : Int))).Nodup := by
  exact nodup_map_on _ List.nodup_range (fun a _ b _ h => by exact_mod_cast h)

/-- A duplicate-free, non-negative, downward-closed list of integers is `0, …, len−1`. -/
theorem nodup_down_iff {S : List Int} (hnd : S.Nodup) (hnn : ∀ j ∈ S, 0 ≤ j)
    (hdc : ∀ j ∈ S, j = 0 ∨ j - 1 ∈ S) {j : Int} (h0 : 0 ≤ j) : j ∈ S ↔ j < S.length := by
  constructor
  · intro hj
    have := nodup_sub_length (nodup_range_int _) (range_sub hdc hj h0)
    simp only [List.length_map, List.length_range] at this
    omega
  · intro hj
    refine Classical.byContradiction fun hn => ?_
    have hlt : ∀ e ∈ S, e < j := by
      intro e he
      refine Classical.byContradiction fun hc => hn ?_
      have := down_closed hdc (e - j).toNat e he (by omega)
      have e' : e - ↑(e - j).toNat = j := by omega
      rw [e'] at this; exact this
    have hsub : S ⊆ (List.range j.toNat).map (fun k : Nat => (k : Int)) := by
      intro e he
      refine List.mem_map.2 ⟨e.toNat, List.mem_range.2 (by have := hlt e he; have := hnn e he; omega), ?_⟩
      have := hnn e he; omega
    have := nodup_sub_length hnd hsub
    simp only [List.length_map, List.length_range] at this
    omega

def posOf (t : List Val) : Int := (t.getD 1 .bot).toInt

theorem mem_dedup_filter {C : List (List Val)} {p : Nat} {t : List Val} :
    t ∈ (dedup C).filter (fun t => t.head? = some (.id p)) ↔ t ∈ C ∧ t.head? = some (.id p) := by
  rw [List.mem_filter, mem_dedup]; simp

theorem nodup_filter_dedup (C : List (List Val)) (p : Nat) :
    ((dedup C).filter (fun t => t.head? = some (.id p))).Nodup :=
  (nodup_dedup C).filter _

/-- **Degree and positions.** On a contiguous child list, for `0 ≤ i`:
`i ≤ deg(p) ↔ i = 0 ∨ position i−1 of p is occupied`. -/
theorem deg_iff {C : List (List Val)} (hC : CInv C) (p : Nat) {i : Int} (hi : 0 ≤ i) :
    (i ≤ (degS C p : Int)) ↔ (i = 0 ∨ occ C p (i - 1)) := by
  let L := (dedup C).filter (fun t => t.head? = some (.id p))
  have hL : ∀ t ∈ L, ∃ j y, t = [Val.id p, Val.int j, Val.id y] ∧ t ∈ C := by
    intro t ht
    obtain ⟨hm, hh⟩ := mem_dedup_filter.1 ht
    obtain ⟨q, j, y, rfl⟩ := hC.ty t hm
    simp at hh; subst hh
    exact ⟨j, y, rfl, hm⟩
  have hpos : ∀ j, j ∈ L.map posOf ↔ occ C p j := by
    intro j
    rw [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j', y, rfl, hm⟩ := hL t ht
      exact ⟨y, by simpa [posOf, Val.toInt] using hm⟩
    · rintro ⟨y, hy⟩
      exact ⟨_, mem_dedup_filter.2 ⟨hy, rfl⟩, by simp [posOf, Val.toInt]⟩
  have hnd : (L.map posOf).Nodup := by
    apply nodup_map_on _ (nodup_filter_dedup C p)
    intro a ha b hb he
    obtain ⟨j, y, rfl, hma⟩ := hL a ha
    obtain ⟨j', y', rfl, hmb⟩ := hL b hb
    simp [posOf, Val.toInt] at he; subst he
    rw [hC.s7a _ _ _ _ hma hmb]
  have hnn : ∀ j ∈ L.map posOf, 0 ≤ j := by
    intro j hj
    obtain ⟨y, hy⟩ := (hpos j).1 hj
    exact (hC.s7b _ _ _ hy).1
  have hdc : ∀ j ∈ L.map posOf, j = 0 ∨ j - 1 ∈ L.map posOf := by
    intro j hj
    obtain ⟨y, hy⟩ := (hpos j).1 hj
    rcases (hC.s7b _ _ _ hy).2 with h | h
    · exact Or.inl h
    · exact Or.inr ((hpos _).2 h)
  have key := fun j (h0 : 0 ≤ j) => nodup_down_iff hnd hnn hdc (j := j) h0
  have hdeg : (degS C p : Int) = ((L.map posOf).length : Int) := by simp [degS, L]
  rw [hdeg]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [← hpos, key (i - 1) (by omega)]
    constructor
    · intro h; right; omega
    · rintro (h | h)
      · exact absurd h h0
      · omega

theorem occ_down {C : List (List Val)} (hC : CInv C) {p : Nat} {j k : Int} (hj : occ C p j) (hk : 0 ≤ k) (hkj : k ≤ j) :
    occ C p k := by
  have : ∀ n : Nat, ∀ j, occ C p j → 0 ≤ j - n → occ C p (j - n) := by
    intro n
    induction n with
    | zero => intro j hj _; simpa using hj
    | succ n ih =>
      intro j hj hn
      obtain ⟨y, hy⟩ := ih j hj (by omega)
      rcases (hC.s7b _ _ _ hy).2 with h | h
      · omega
      · have e : j - ↑n - 1 = j - ↑(n + 1) := by push_cast; omega
        rw [← e]; exact h
  have := this (j - k).toNat j hj (by omega)
  have e : j - ↑(j - k).toNat = k := by omega
  rw [e] at this; exact this

/-- `deg(p) = 0` iff `p` has no children. -/
theorem deg_zero {C : List (List Val)} {p : Nat} : degS C p = 0 ↔ ∀ t ∈ C, t.head? ≠ some (.id p) := by
  unfold degS
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h t ht he; exact h t (mem_dedup.2 ht) (by simpa using he)
  · intro h t ht he; exact h t (mem_dedup.1 ht) (by simpa using he)

/-! ## `detach` and `attach` on rows -/

theorem sdR_eq (p0 : Nat) (i0 : Int) (P : Nat) (j : Int) (y : Val) :
    sdR p0 i0 [Val.id P, Val.int j, y] = [Val.id P, Val.int (if P = p0 ∧ i0 < j then j - 1 else j), y] := by
  unfold sdR; by_cases h : P = p0 ∧ i0 < j <;> simp [h]

theorem suR_eq (p : Nat) (i : Int) (P : Nat) (j : Int) (y : Val) :
    suR p i [Val.id P, Val.int j, y] = [Val.id P, Val.int (if P = p ∧ i ≤ j then j + 1 else j), y] := by
  unfold suR; by_cases h : P = p ∧ i ≤ j <;> simp [h]

theorem mem_detach {C : List (List Val)} {x p0 : Nat} {i0 : Int} (hp : parOf C x = some (p0, i0)) {t : List Val} :
    t ∈ detachL C x ↔ ∃ u ∈ C, u ≠ [Val.id p0, Val.int i0, Val.id x] ∧ t = sdR p0 i0 u := by
  unfold detachL
  rw [hp]
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨u, ⟨hu, hne⟩, rfl⟩; exact ⟨u, hu, hne, rfl⟩
  · rintro ⟨u, hu, hne, rfl⟩; exact ⟨u, ⟨hu, hne⟩, rfl⟩

/-- Typed membership in `detach`. -/
theorem mem_detach' {C : List (List Val)} (hC : CInv C) {x p0 : Nat} {i0 : Int} (hp : parOf C x = some (p0, i0))
    {P y : Nat} {j : Int} :
    [Val.id P, Val.int j, Val.id y] ∈ detachL C x ↔
      ∃ j0, [Val.id P, Val.int j0, Val.id y] ∈ C ∧ y ≠ x ∧ j = (if P = p0 ∧ i0 < j0 then j0 - 1 else j0) := by
  rw [mem_detach hp]
  have hrow := parOf_some hp
  constructor
  · rintro ⟨u, hu, hne, he⟩
    obtain ⟨P', j0, y', rfl⟩ := hC.ty u hu
    rw [sdR_eq] at he
    simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨j0, hu, fun hyx => hne ?_, rfl⟩
    subst hyx
    obtain ⟨rfl, rfl⟩ := hC.s6 _ _ _ _ _ hu hrow
    rfl
  · rintro ⟨j0, hm, hyx, rfl⟩
    refine ⟨_, hm, fun he => hyx ?_, by rw [sdR_eq]⟩
    simp only [List.cons.injEq, Val.id.injEq] at he
    exact he.2.2.1

theorem mem_attach {C : List (List Val)} {x p : Nat} {i : Int} {t : List Val} :
    t ∈ attachL C x p i ↔ (∃ u ∈ C, t = suR p i u) ∨ t = [Val.id p, Val.int i, Val.id x] := by
  unfold attachL
  simp only [List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro (⟨u, hu, rfl⟩ | rfl)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨u, hu, rfl⟩ | rfl)
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr rfl

theorem mem_attach' {C : List (List Val)} (hT : TyC C) {x p : Nat} {i : Int} {P y : Nat} {j : Int} :
    [Val.id P, Val.int j, Val.id y] ∈ attachL C x p i ↔
      (∃ j0, [Val.id P, Val.int j0, Val.id y] ∈ C ∧ j = (if P = p ∧ i ≤ j0 then j0 + 1 else j0)) ∨
      (P = p ∧ j = i ∧ y = x) := by
  rw [mem_attach]
  constructor
  · rintro (⟨u, hu, he⟩ | he)
    · obtain ⟨P', j0, y', rfl⟩ := hT u hu
      rw [suR_eq] at he
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact Or.inl ⟨j0, hu, rfl⟩
    · simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
      exact Or.inr he
  · rintro (⟨j0, hm, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl ⟨_, hm, by rw [suR_eq]⟩
    · exact Or.inr rfl

theorem tyC_detach {C : List (List Val)} (hT : TyC C) {x : Nat} : TyC (detachL C x) := by
  intro t ht
  unfold detachL at ht
  split at ht
  · exact hT t ht
  · rename_i p0 i0 _
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨P, j, y, rfl⟩ := hT u (List.mem_filter.1 hu).1
    rw [sdR_eq]; exact ⟨_, _, _, rfl⟩

theorem tyC_attach {C : List (List Val)} (hT : TyC C) {x p : Nat} {i : Int} : TyC (attachL C x p i) := by
  intro t ht
  rcases mem_attach.1 ht with ⟨u, hu, rfl⟩ | rfl
  · obtain ⟨P, j, y, rfl⟩ := hT u hu
    rw [suR_eq]; exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

/-- **Detach keeps clauses (6), (7)**, and `x` loses its parent. -/
theorem cinv_detach {C : List (List Val)} (hC : CInv C) {x p0 : Nat} {i0 : Int} (hp : parOf C x = some (p0, i0)) :
    CInv (detachL C x) ∧ (∀ P j, [Val.id P, Val.int j, Val.id x] ∉ detachL C x) := by
  have hrow := parOf_some hp
  have hm := fun {P y : Nat} {j : Int} => mem_detach' hC hp (P := P) (y := y) (j := j)
  refine ⟨⟨tyC_detach hC.ty, ?_, ?_, ?_⟩, ?_⟩
  · intro P j y P' j' h1 h2
    obtain ⟨j0, m1, _, rfl⟩ := hm.1 h1
    obtain ⟨j0', m2, _, rfl⟩ := hm.1 h2
    obtain ⟨rfl, rfl⟩ := hC.s6 _ _ _ _ _ m1 m2
    exact ⟨rfl, rfl⟩
  · intro P j y y' h1 h2
    obtain ⟨j0, m1, ny, e1⟩ := hm.1 h1
    obtain ⟨j0', m2, ny', e2⟩ := hm.1 h2
    by_cases hP : P = p0
    · subst hP
      -- the row at position `i0` of `p0` is `x`
      have hx0 : ∀ z, [Val.id P, Val.int i0, Val.id z] ∈ C → z = x := fun z hz => hC.s7a _ _ _ _ hz hrow
      by_cases c1 : i0 < j0 <;> by_cases c2 : i0 < j0'
      · simp [c1] at e1; simp [c2] at e2
        have : j0 = j0' := by omega
        subst this; exact hC.s7a _ _ _ _ m1 m2
      · simp [c1] at e1; simp [c2] at e2
        have : j0' = i0 := by omega
        subst this; exact absurd (hx0 _ m2) ny'
      · simp [c1] at e1; simp [c2] at e2
        have : j0 = i0 := by omega
        subst this; exact absurd (hx0 _ m1) ny
      · simp [c1] at e1; simp [c2] at e2
        have : j0 = j0' := by omega
        subst this; exact hC.s7a _ _ _ _ m1 m2
    · simp [hP] at e1 e2
      subst e1; subst e2
      exact hC.s7a _ _ _ _ m1 m2
  · intro P j y h
    obtain ⟨j0, m1, ny, rfl⟩ := hm.1 h
    obtain ⟨hnn, hpred⟩ := hC.s7b _ _ _ m1
    have hx0 : ∀ z, [Val.id p0, Val.int i0, Val.id z] ∈ C → z = x := fun z hz => hC.s7a _ _ _ _ hz hrow
    by_cases hP : P = p0
    · subst hP
      by_cases c1 : i0 < j0
      · simp only [c1, and_self, ↓reduceIte]
        have hi0 := (hC.s7b _ _ _ hrow).1
        refine ⟨by omega, ?_⟩
        by_cases e : j0 - 1 = 0
        · exact Or.inl e
        · right
          by_cases c2 : i0 < j0 - 1
          · -- position `j0 - 1` (≠ i0) shifts to `j0 - 2`
            obtain ⟨w, hw⟩ := occ_down hC ⟨y, m1⟩ (k := j0 - 1) (by omega) (by omega)
            have hwx : w ≠ x := by
              intro hwx; subst hwx
              have := (hC.s6 _ _ _ _ _ hw hrow).2; omega
            exact ⟨w, hm.2 ⟨j0 - 1, hw, hwx, by simp [c2]⟩⟩
          · -- `j0 - 1 = i0`: the new position `i0` needs `i0 - 1`, which is not shifted
            have he : j0 - 1 = i0 := by omega
            rcases (hC.s7b _ _ _ hrow).2 with h0 | ⟨w, hw⟩
            · omega
            · have hwx : w ≠ x := by
                intro hwx; subst hwx
                have := (hC.s6 _ _ _ _ _ hw hrow).2; omega
              refine ⟨w, hm.2 ⟨i0 - 1, hw, hwx, ?_⟩⟩
              simp only [show ¬ (i0 < i0 - 1) by omega, and_false, ↓reduceIte]; omega
      · simp only [c1, and_false, ↓reduceIte]
        refine ⟨hnn, ?_⟩
        rcases hpred with h0 | ⟨w, hw⟩
        · exact Or.inl h0
        · right
          have hwx : w ≠ x := by
            intro hwx; subst hwx
            have := (hC.s6 _ _ _ _ _ hw hrow).2
            have : j0 = i0 := by omega
            subst this; exact ny (hx0 _ m1)
          exact ⟨w, hm.2 ⟨j0 - 1, hw, hwx, by simp [show ¬ (i0 < j0 - 1) by omega]⟩⟩
    · simp only [hP, false_and, ↓reduceIte]
      refine ⟨hnn, ?_⟩
      rcases hpred with h0 | ⟨w, hw⟩
      · exact Or.inl h0
      · right
        have hwx : w ≠ x := by
          intro hwx; subst hwx
          exact hP (hC.s6 _ _ _ _ _ hw hrow).1
        exact ⟨w, hm.2 ⟨j0 - 1, hw, hwx, by simp [hP]⟩⟩
  · intro P j h
    obtain ⟨_, _, ny, _⟩ := hm.1 h
    exact ny rfl

/-- **Attach keeps clauses (6), (7)** when `x` has no parent and `i` is a valid position. -/
theorem cinv_attach {C : List (List Val)} (hC : CInv C) {x p : Nat} {i : Int}
    (hx : ∀ P j, [Val.id P, Val.int j, Val.id x] ∉ C) (hi : 0 ≤ i) (hocc : i = 0 ∨ occ C p (i - 1)) :
    CInv (attachL C x p i) := by
  have hm := fun {P y : Nat} {j : Int} => mem_attach' hC.ty (x := x) (p := p) (i := i) (P := P) (y := y) (j := j)
  refine ⟨tyC_attach hC.ty, ?_, ?_, ?_⟩
  · intro P j y P' j' h1 h2
    rcases hm.1 h1 with ⟨j0, m1, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hm.1 h2 with ⟨j0', m2, rfl⟩ | ⟨rfl, rfl, e⟩
    · obtain ⟨rfl, rfl⟩ := hC.s6 _ _ _ _ _ m1 m2; exact ⟨rfl, rfl⟩
    · exact absurd m1 (e ▸ hx _ _)
    · exact absurd m2 (hx _ _)
    · exact ⟨rfl, rfl⟩
  · intro P j y y' h1 h2
    rcases hm.1 h1 with ⟨j0, m1, e1⟩ | ⟨hP1, hj1, hy1⟩ <;> rcases hm.1 h2 with ⟨j0', m2, e2⟩ | ⟨hP2, hj2, hy2⟩
    · by_cases c1 : P = p ∧ i ≤ j0 <;> by_cases c2 : P = p ∧ i ≤ j0'
      · simp [c1] at e1; simp [c2] at e2
        have : j0 = j0' := by omega
        subst this; exact hC.s7a _ _ _ _ m1 m2
      · simp [c1] at e1; simp [c2] at e2
        exact absurd ⟨c1.1, by omega⟩ c2
      · simp [c1] at e1; simp [c2] at e2
        exact absurd ⟨c2.1, by omega⟩ c1
      · simp [c1] at e1; simp [c2] at e2
        rw [e1] at e2; subst e2; exact hC.s7a _ _ _ _ m1 m2
    · exfalso
      by_cases c1 : P = p ∧ i ≤ j0
      · simp [c1] at e1; omega
      · simp [c1] at e1
        exact c1 ⟨hP2, by omega⟩
    · exfalso
      by_cases c2 : P = p ∧ i ≤ j0'
      · simp [c2] at e2; omega
      · simp [c2] at e2
        exact c2 ⟨hP1, by omega⟩
    · rw [hy1, hy2]
  · intro P j y h
    rcases hm.1 h with ⟨j0, m1, rfl⟩ | ⟨hP, hj, hy⟩
    · obtain ⟨hnn, hpred⟩ := hC.s7b _ _ _ m1
      by_cases c1 : P = p ∧ i ≤ j0
      · obtain ⟨rfl, c1⟩ := c1
        simp only [and_self, c1, ↓reduceIte]
        refine ⟨by omega, Or.inr ?_⟩
        by_cases e : j0 = i
        · subst e; exact ⟨x, hm.2 (Or.inr ⟨rfl, by omega, rfl⟩)⟩
        · rcases hpred with h0 | ⟨w, hw⟩
          · omega
          · exact ⟨w, hm.2 (Or.inl ⟨j0 - 1, hw, by simp; omega⟩)⟩
      · simp only [c1, ↓reduceIte]
        refine ⟨hnn, ?_⟩
        rcases hpred with h0 | ⟨w, hw⟩
        · exact Or.inl h0
        · right
          refine ⟨w, hm.2 (Or.inl ⟨j0 - 1, hw, ?_⟩)⟩
          by_cases hP : P = p
          · subst hP; have : ¬ i ≤ j0 := fun h => c1 ⟨rfl, h⟩
            simp; omega
          · simp [hP]
    · subst hP hj hy
      refine ⟨hi, ?_⟩
      rcases hocc with h0 | ⟨w, hw⟩
      · exact Or.inl h0
      · right
        refine ⟨w, hm.2 (Or.inl ⟨_, hw, ?_⟩)⟩
        simp; omega

end Quintessence.C44.AccTR
