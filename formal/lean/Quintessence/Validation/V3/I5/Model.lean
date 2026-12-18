/-!
# V3-I5: Tolerance-Chained Identity Store — S-level lemmas (general `d`)

Status: challenge-specific, standalone (does **not** import the C-5 machine). No `sorry`, no
`native_decide`, no new axiom. See `validation/results/round3/V3-I5.md`.

* `orth`: two points of the closed `L∞` ε-ball around `x` that lie in the same closed orthant
  (same sign vector relative to `x`) are within ε of each other.
* `nodup_bool_lists`: a duplicate-free list of Boolean vectors of length `d` has at most `2^d`
  members.
* `split_bound` (**I5 PO3, geometric core, every `d`**): points that are pairwise more than ε
  apart and all within ε of `x` number at most `2^d`. With "every new cell after `del(x)`
  contains a point within ε of `x`" (one representative per new cell, pairwise > ε apart because
  they are in distinct cells), `del(x)` splits a cell into at most `2^d` cells.
* `put_del` (**I5 PO1 on the representation**): `put(x, m); del(x)` restores `ρ` exactly when
  `x ∉ dom ρ`; since cells are a function of `ρ`, the cell structure is restored.
* `sum_partition` (**I5 PO4, conservation**): for any partition of the stored contributions into
  groups, the sum of the group sums is the total (stated for `(ℤ, +)`; any commutative monoid is
  the same argument).
-/

namespace Quintessence.Validation.V3.I5M

/-- `‖x − y‖∞ ≤ ε` for points of equal dimension (`false` on a dimension mismatch). -/
def near (ε : Int) : List Int → List Int → Bool
  | [], [] => true
  | a :: x, b :: y => decide (a - b ≤ ε ∧ b - a ≤ ε) && near ε x y
  | _, _ => false

/-- The closed orthant of `y` relative to `x`. -/
def sv : List Int → List Int → List Bool
  | a :: x, b :: y => decide (a ≤ b) :: sv x y
  | _, _ => []

theorem near_len (ε : Int) : ∀ (x y : List Int), near ε x y = true → x.length = y.length
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
      simp only [near, Bool.and_eq_true] at h
      simp [near_len ε x y h.2]
  | [], _ :: _, h => by simp [near] at h
  | _ :: _, [], h => by simp [near] at h

theorem sv_len : ∀ (x y : List Int), x.length = y.length → (sv x y).length = x.length
  | [], [], _ => rfl
  | a :: x, b :: y, h => by simp only [sv, List.length_cons] at h ⊢; rw [sv_len x y (by omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Same closed orthant inside the ε-ball ⇒ within ε. -/
theorem orth (ε : Int) : ∀ (x y z : List Int), near ε x y = true → near ε x z = true →
    sv x y = sv x z → near ε y z = true
  | [], [], [], _, _, _ => rfl
  | a :: x, b :: y, c :: z, h1, h2, h3 => by
      simp only [near, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      simp only [sv, List.cons.injEq] at h3
      refine ⟨?_, orth ε x y z h1.2 h2.2 h3.2⟩
      have e := h3.1
      by_cases hb : a ≤ b <;> by_cases hc : a ≤ c <;> simp_all <;> omega
  | [], _ :: _, _, h1, _, _ => by simp [near] at h1
  | _ :: _, [], _, h1, _, _ => by simp [near] at h1
  | [], [], _ :: _, _, h2, _ => by simp [near] at h2
  | _ :: _, _ :: _, [], _, h2, _ => by simp [near] at h2

theorem filter_len_add {α : Type} (p : α → Bool) : ∀ (L : List α),
    (L.filter p).length + (L.filter (fun a => !p a)).length = L.length
  | [] => rfl
  | a :: L => by
      have ih := filter_len_add p L
      by_cases h : p a = true
      · simp [h]; omega
      · simp [h]; omega

/-- At most `2^d` distinct Boolean vectors of length `d`. -/
theorem nodup_bool_lists : ∀ (d : Nat) (L : List (List Bool)), L.Nodup → (∀ l ∈ L, l.length = d) →
    L.length ≤ 2 ^ d
  | 0, L, hn, hl => by
      have hall : ∀ l ∈ L, l = [] := fun l hm => List.eq_nil_of_length_eq_zero (hl l hm)
      match L, hn, hall with
      | [], _, _ => simp
      | [a], _, _ => simp
      | a :: b :: L', hn, hall =>
          have ha := hall a (by simp); have hb := hall b (by simp)
          simp [List.nodup_cons, ha, hb] at hn
  | d + 1, L, hn, hl => by
      let hd : List Bool → Bool := fun l => l.head?.getD false
      have key : ∀ (c : Bool), ((L.filter (fun l => hd l == c)).map List.tail).length ≤ 2 ^ d := by
        intro c
        apply nodup_bool_lists d
        · rw [List.Nodup, List.pairwise_map]
          refine (List.Pairwise.filter _ hn).imp_of_mem ?_
          intro a b ha hb hab heq
          apply hab
          have ha' := (List.mem_filter.1 ha); have hb' := (List.mem_filter.1 hb)
          have la := hl a ha'.1; have lb := hl b hb'.1
          match a, b, la, lb with
          | x :: xs, y :: ys, _, _ =>
              simp [hd] at ha' hb' heq
              simp [heq, ha'.2, hb'.2]
        · intro l hm
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
          have := hl a (List.mem_filter.1 ha).1
          simp [this]
      have e := filter_len_add (fun l => hd l == true) L
      have k1 := key true; have k2 := key false
      simp only [List.length_map] at k1 k2
      have e2 : (L.filter (fun l => !(hd l == true))).length = (L.filter (fun l => hd l == false)).length := by
        congr 1
      rw [Nat.pow_succ]; omega

/-- **PO3 (geometric core).** Pairwise more than ε apart, all within ε of `x` ⇒ at most `2^d`. -/
theorem split_bound (ε : Int) (x : List Int) (S : List (List Int))
    (hball : ∀ y ∈ S, near ε x y = true) (hsep : S.Pairwise (fun y z => near ε y z = false)) :
    S.length ≤ 2 ^ x.length := by
  have hlen := nodup_bool_lists x.length (S.map (sv x)) ?_ ?_
  · simpa using hlen
  · rw [List.Nodup, List.pairwise_map]
    refine hsep.imp_of_mem ?_
    intro y z hy hz hyz heq
    have := orth ε x y z (hball y hy) (hball z hz) heq
    rw [this] at hyz; exact Bool.noConfusion hyz
  · intro l hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    exact sv_len x y (near_len ε x y (hball y hy))

/-! ## The store `ρ` and PO1 -/

abbrev Store := List (List Int × Int)

def keys (ρ : Store) : List (List Int) := ρ.map Prod.fst
def put (x : List Int) (m : Int) (ρ : Store) : Store := ρ ++ [(x, m)]
def del (x : List Int) (ρ : Store) : Store := ρ.filter (fun e => !(e.1 == x))

theorem put_del (x : List Int) (m : Int) (ρ : Store) (h : x ∉ keys ρ) : del x (put x m ρ) = ρ := by
  unfold del put
  rw [List.filter_append]
  have h1 : ρ.filter (fun e => !(e.1 == x)) = ρ := by
    apply List.filter_eq_self.2
    intro e he
    have : e.1 ≠ x := fun hx => h (by rw [keys, List.mem_map]; exact ⟨e, he, hx⟩)
    simp [this]
  rw [h1]; simp

/-! ## PO4 (conservation) -/

def total (ρ : Store) : Int := (ρ.map Prod.snd).sum

/-- Any partition of `ρ` into groups (a permutation of the concatenation) has group sums adding
up to the total. -/
theorem total_flatten : ∀ (G : List Store), (G.map total).sum = total G.flatten
  | [] => by simp [total]
  | g :: G => by
      have ih := total_flatten G
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, total, List.map_append,
        List.sum_append] at ih ⊢
      rw [ih]

theorem sum_partition (ρ : Store) (G : List Store) (hp : (G.flatten).Perm ρ) :
    (G.map total).sum = total ρ := by
  rw [total_flatten, total, total, List.sum_eq_foldr, List.sum_eq_foldr]
  exact (hp.map Prod.snd).foldr_eq' (fun x _ y _ z => by omega) 0

/-! ## Instances -/

/-- `d = 2`, `ε = 2`: the four diagonal neighbours of the origin are pairwise > 2 apart and all
within 2: the bound `2^2` is attained. -/
example : [[2, 2], [-2, 2], [2, -2], [-2, -2]].length ≤ 2 ^ [0, 0].length :=
  split_bound 2 [0, 0] [[2, 2], [-2, 2], [2, -2], [-2, -2]] (by decide) (by decide)

/-- I5's example: after `del(5)`, the representatives 3 and 7 are within 2 of 5 and 4 apart. -/
example : [[3], [7]].length ≤ 2 ^ [5].length := split_bound 2 [5] [[3], [7]] (by decide) (by decide)

end Quintessence.Validation.V3.I5M

#print axioms Quintessence.Validation.V3.I5M.split_bound
#print axioms Quintessence.Validation.V3.I5M.put_del
#print axioms Quintessence.Validation.V3.I5M.sum_partition
