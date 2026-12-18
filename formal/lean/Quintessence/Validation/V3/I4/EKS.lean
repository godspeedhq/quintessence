/-!
# V3-I4: Equitable Kempe-Coloured Store EKS(G, q) — S-level model

Status: challenge-specific, standalone (does **not** import the C-5 machine). S-level (FS-13)
semantics of `validation/results/round3/V3-I4.md`. No `sorry`, no `native_decide`.

Colourings are `f : ℕ → ℕ` read on `V = [0, n)`. The store keeps only the **canonical** form
(each vertex mapped to the least vertex of its class), so the abstract state is the partition.

* `kempe_proper` (PO1): swapping `A ∩ K` and `B ∩ K` for **any** `K ⊆ A ∪ B` closed under
  adjacency inside `A ∪ B` (the Kempe component is one) preserves properness.
* `canon_perm`, `canon_same` (PO2, PO6): the canonical form, and with it the canonical labels and
  every operation and observation defined from it, is the same for `f` and `π ∘ f` (π injective),
  and depends only on the partition.
* `profile_det` (PO3): under K2, exactly `n mod q` classes have size `⌈n/q⌉`.
* `swap_sizes` (PO5): `swap_vertices` never changes a class size, so never fails `Unbalanced`.
* `kempe_balance_iff`: I4's `Unbalanced` test `|(|A|−|B|) − 2(|A∩K|−|B∩K|)| > 1` is exactly
  "K2 breaks" (given K2 before).
* PO4 (failure atomicity) holds by construction: every failing operation returns `.error` and no
  state.
* `ex_*`: the example run on C₆, q = 3.
-/

namespace Quintessence.Validation.V3.I4

deriving instance DecidableEq for Except

def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x = k then v else f x

/-! ## PO1: Kempe swaps preserve properness -/

def proper (E : List (Nat × Nat)) (f : Nat → Nat) : Prop := ∀ e ∈ E, f e.1 ≠ f e.2

/-- Kempe swap of the set `K` between colours `A` and `B`. -/
def kswap (f : Nat → Nat) (K : Nat → Bool) (A B : Nat) : Nat → Nat :=
  fun x => if K x then (if f x = A then B else A) else f x

theorem kempe_proper (E : List (Nat × Nat)) (f : Nat → Nat) (K : Nat → Bool) (A B : Nat)
    (hAB : A ≠ B) (hp : proper E f)
    (hK : ∀ x, K x = true → f x = A ∨ f x = B)
    (hcl : ∀ e ∈ E, (K e.1 = true ∧ (f e.2 = A ∨ f e.2 = B) → K e.2 = true) ∧
                    (K e.2 = true ∧ (f e.1 = A ∨ f e.1 = B) → K e.1 = true)) :
    proper E (kswap f K A B) := by
  intro e he
  have hne := hp e he
  have hc := hcl e he
  unfold kswap
  by_cases h1 : K e.1 = true <;> by_cases h2 : K e.2 = true
  · have a1 := hK _ h1; have a2 := hK _ h2
    simp only [h1, h2, if_true]
    split <;> split <;> omega
  · have a1 := hK _ h1
    have : ¬ (f e.2 = A ∨ f e.2 = B) := fun h => h2 (hc.1 ⟨h1, h⟩)
    simp only [h1, h2, if_true, Bool.false_eq_true, if_false]
    split <;> omega
  · have a2 := hK _ h2
    have : ¬ (f e.1 = A ∨ f e.1 = B) := fun h => h1 (hc.2 ⟨h2, h⟩)
    simp only [h1, h2, if_true, Bool.false_eq_true, if_false]
    split <;> omega
  · simp only [h1, h2, Bool.false_eq_true, if_false]; exact hne

/-! ## PO2 and PO6: canonical form -/

theorem find?_congr {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := find?_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.find?_cons, List.find?_cons, ha, ih]

/-- The canonical form: each vertex ↦ the least vertex of its class. -/
def canon (n : Nat) (f : Nat → Nat) (v : Nat) : Nat :=
  ((List.range n).find? (fun u => f u == f v)).getD v

/-- **PO6**: the canonical form depends only on the partition (the relation "same class"). -/
theorem canon_same (n : Nat) (f g : Nat → Nat) (h : ∀ u < n, ∀ v < n, f u = f v ↔ g u = g v) :
    ∀ v < n, canon n f v = canon n g v := by
  intro v hv
  unfold canon
  rw [find?_congr (q := fun u => g u == g v)]
  intro u hu
  have := h u (List.mem_range.mp hu) v hv
  by_cases e : f u = f v
  · simp [e, this.mp e]
  · have e2 : ¬ g u = g v := fun e' => e (this.mpr e')
    rw [beq_false_of_ne e, beq_false_of_ne e2]

/-- **PO2**: palette permutations do not change the canonical form. -/
theorem canon_perm (n : Nat) (f : Nat → Nat) (π : Nat → Nat) (hπ : ∀ a b, π a = π b → a = b) :
    ∀ v < n, canon n (π ∘ f) v = canon n f v :=
  canon_same n (π ∘ f) f (fun _ _ _ _ => ⟨fun e => hπ _ _ e, fun e => by simp [Function.comp, e]⟩)

/-- Canonical label of a vertex's class: rank of its least vertex among the class minima. -/
def labelOf (n : Nat) (f : Nat → Nat) (v : Nat) : Nat :=
  ((List.range n).filter (fun u => canon n f u == u && decide (u ≤ canon n f v))).length

/-! ## Sizes, K2, PO3 and PO5 -/

def size (n : Nat) (f : Nat → Nat) (c : Nat) : Nat := ((List.range n).map f).countP (· == c)

def equitable (n q : Nat) (f : Nat → Nat) : Bool :=
  (List.range q).all fun c => size n f c == n / q || (n % q != 0 && size n f c == n / q + 1)

/-- Σ_{c<m} size(c), by recursion. -/
def S (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => S n f m + size n f m

/-- Number of colours `c < m` whose class has size `a + 1`. -/
def big (n : Nat) (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => big n f a m + (if size n f m = a + 1 then 1 else 0)

theorem countP_lt_succ (M : List Nat) (q : Nat) :
    M.countP (fun x => decide (x < q + 1)) = M.countP (fun x => decide (x < q)) + M.countP (· == q) := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : x < q
    · have : x ≠ q := by omega
      simp [h1, this, show x < q + 1 by omega] <;> omega
    · by_cases h2 : x = q
      · subst h2; simp <;> omega
      · simp [h1, h2, show ¬ x < q + 1 by omega]

theorem S_eq (n : Nat) (f : Nat → Nat) (m : Nat) :
    S n f m = ((List.range n).map f).countP (fun x => decide (x < m)) := by
  induction m with
  | zero => simp [S]
  | succ m ih => rw [S, ih, countP_lt_succ]; rfl

/-- The class sizes add up to `n` when every colour is `< q`. -/
theorem S_total (n q : Nat) (f : Nat → Nat) (hf : ∀ v < n, f v < q) : S n f q = n := by
  rw [S_eq, List.countP_eq_length.mpr]
  · simp
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨v, hv, rfl⟩ := hx; simpa using hf v hv

theorem S_big (n : Nat) (f : Nat → Nat) (a : Nat) :
    ∀ m, (∀ c < m, size n f c = a ∨ size n f c = a + 1) → S n f m = m * a + big n f a m
  | 0, _ => by simp [S, big]
  | m + 1, h => by
    have ih := S_big n f a m (fun c hc => h c (by omega))
    rw [S, big, ih, Nat.succ_mul]
    rcases h m (by omega) with e | e <;> simp [e] <;> omega

/-- **PO3**: under K2 (sizes in `{⌊n/q⌋, ⌈n/q⌉}`) exactly `n mod q` classes have size `⌊n/q⌋ + 1`. -/
theorem profile_det (n q : Nat) (f : Nat → Nat) (hf : ∀ v < n, f v < q)
    (hK2 : ∀ c < q, size n f c = n / q ∨ size n f c = n / q + 1) :
    big n f (n / q) q = n % q := by
  have h1 := S_big n f (n / q) q hK2
  rw [S_total n q f hf] at h1
  have h2 := Nat.div_add_mod n q
  generalize q * (n / q) = X at h1 h2
  omega

theorem countP_upd {p : Nat → Bool} {f : Nat → Nat} {k v : Nat} :
    ∀ {l : List Nat}, l.Nodup → k ∈ l →
      (l.map (upd f k v)).countP p + (if p (f k) then 1 else 0) =
        (l.map f).countP p + (if p v then 1 else 0)
  | [], _, h => by simp at h
  | a :: l, hnd, hk => by
    have ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.countP_cons]
    by_cases hak : a = k
    · subst hak
      have : l.map (upd f a v) = l.map f :=
        List.map_congr_left (fun x hx => by
          have : x ≠ a := fun e => ha (e ▸ hx)
          simp [upd, this])
      rw [this]; simp [upd] <;> omega
    · have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with e | e
        · exact absurd e.symm hak
        · exact e
      have ih := countP_upd (p := p) (f := f) (k := k) (v := v) hl hk'
      simp only [upd, hak, if_false]
      omega

def swapV (f : Nat → Nat) (u v : Nat) : Nat → Nat := upd (upd f u (f v)) v (f u)

/-- **PO5**: `swap_vertices` preserves every class size. -/
theorem swap_sizes (n : Nat) (f : Nat → Nat) {u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (c : Nat) : size n (swapV f u v) c = size n f c := by
  unfold size swapV
  have nd := List.nodup_range (n := n)
  have m1 := countP_upd (p := (· == c)) (f := upd f u (f v)) (k := v) (v := f u) nd
    (List.mem_range.mpr hv)
  have m2 := countP_upd (p := (· == c)) (f := f) (k := u) (v := f v) nd (List.mem_range.mpr hu)
  have : upd f u (f v) v = f v := by simp [upd, Ne.symm huv]
  rw [this] at m1
  omega

/-- I4's `Unbalanced` test is exactly "K2 breaks" (others unchanged, `x + y` fixed). -/
theorem kempe_balance_iff (a x y : Nat) (hs : 2 * a ≤ x + y ∧ x + y ≤ 2 * a + 2) :
    ((x = a ∨ x = a + 1) ∧ (y = a ∨ y = a + 1)) ↔ (x ≤ y + 1 ∧ y ≤ x + 1) := by omega

/-! ## Operations (computable) and the example run -/

inductive Fail where
  | BadVertex | BadLabel | SameClass | Improper | Unbalanced
deriving DecidableEq, Repr

structure G where
  n : Nat
  q : Nat
  E : List (Nat × Nat)

def adj (g : G) (u v : Nat) : Bool := g.E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

def properB (g : G) (f : Nat → Nat) : Bool := g.E.all fun e => f e.1 != f e.2

def toL (n : Nat) (f : Nat → Nat) : List Nat := (List.range n).map f

/-- Canonical state: vertex ↦ least vertex of its class. -/
def canonL (g : G) (f : Nat → Nat) : List Nat := toL g.n (canon g.n f)

/-- Colour of the class labelled `k`; for an empty-class label, the least unused colour. -/
def colourOfLabel (g : G) (f : Nat → Nat) (k : Nat) : Nat :=
  match (List.range g.n).find? (fun v => labelOf g.n f v == k) with
  | some v => f v
  | none => ((List.range g.q).find? (fun c => (List.range g.n).all (fun v => f v != c))).getD 0

/-- Kempe component of `v` in `G[A ∪ B]`, by `n` rounds of closure. -/
def comp (g : G) (f : Nat → Nat) (A B v : Nat) : Nat → List Nat
  | 0 => [v]
  | r + 1 =>
    let K := comp g f A B v r
    (List.range g.n).filter fun y =>
      K.contains y || ((f y == A || f y == B) && K.any (fun x => adj g x y))

def inK (g : G) (f : Nat → Nat) (A B v : Nat) : Nat → Bool := fun x => (comp g f A B v g.n).contains x

def kempe (g : G) (f : Nat → Nat) (v k : Nat) : Except Fail (Nat → Nat) :=
  if g.n ≤ v then .error .BadVertex
  else if k = 0 ∨ g.q < k then .error .BadLabel
  else
    let A := f v
    let B := colourOfLabel g f k
    if A = B then .error .SameClass
    else
      let f' := kswap f (inK g f A B v) A B
      if equitable g.n g.q f' then .ok f' else .error .Unbalanced

def move (g : G) (f : Nat → Nat) (v k : Nat) : Except Fail (Nat → Nat) :=
  if g.n ≤ v then .error .BadVertex
  else if k = 0 ∨ g.q < k then .error .BadLabel
  else
    let B := colourOfLabel g f k
    if f v = B then .error .SameClass
    else
      let f' := upd f v B
      if !properB g f' then .error .Improper
      else if equitable g.n g.q f' then .ok f' else .error .Unbalanced

def swapVertices (g : G) (f : Nat → Nat) (u v : Nat) : Except Fail (Nat → Nat) :=
  if g.n ≤ u ∨ g.n ≤ v then .error .BadVertex
  else if f u = f v then .error .SameClass
  else
    let f' := swapV f u v
    if !properB g f' then .error .Improper
    else if equitable g.n g.q f' then .ok f' else .error .Unbalanced

def create (g : G) (f : Nat → Nat) : Except Fail (Nat → Nat) :=
  if !properB g f then .error .Improper
  else if equitable g.n g.q f then .ok f else .error .Unbalanced

def sameClass (f : Nat → Nat) (u v : Nat) : Bool := f u == f v

/-- `partition()`: (label, vertex) pairs. -/
def partition (g : G) (f : Nat → Nat) : List (Nat × Nat) := (List.range g.n).map fun v => (labelOf g.n f v, v)

/-- `kempe_components(k1, k2)`: number of components of `G[class k1 ∪ class k2]`
(vertices that are the least of their component). -/
def kempeComponents (g : G) (f : Nat → Nat) (k1 k2 : Nat) : Nat :=
  let A := colourOfLabel g f k1
  let B := colourOfLabel g f k2
  ((List.range g.n).filter fun x =>
    (f x == A || f x == B) && (comp g f A B x g.n).all (fun y => decide (x ≤ y))).length

def okB {α : Type} : Except Fail α → Bool
  | .ok _ => true
  | .error _ => false

def mobility (g : G) (f : Nat → Nat) (v : Nat) : Nat :=
  ((List.range g.q).filter fun k => okB (kempe g f v (k + 1))).length

def profile (g : G) (f : Nat → Nat) : List Nat := (List.range g.q).map (size g.n f)

/-! ### Example: G = C₆, q = 3, f = [A,B,C,A,B,C] -/

def C6 : G := ⟨6, 3, [(0,1), (1,2), (2,3), (3,4), (4,5), (5,0)]⟩
def f0 : Nat → Nat := fun v => v % 3
def f1 : Nat → Nat := match kempe C6 f0 0 2 with | .ok f => f | .error _ => f0

theorem ex_create : okB (create C6 f0) = true ∧ partition C6 f0 = [(1,0),(2,1),(3,2),(1,3),(2,4),(3,5)] ∧
    profile C6 f0 = [2, 2, 2] := by decide
theorem ex_kempe : okB (kempe C6 f0 0 2) = true ∧
    partition C6 f1 = [(1,0),(2,1),(3,2),(2,3),(1,4),(3,5)] := by decide
theorem ex_after :
    sameClass f1 1 3 = true ∧ kempeComponents C6 f1 1 2 = 2 ∧
    (move C6 f1 2 1).map (toL 6) = .error .Unbalanced ∧
    (swapVertices C6 f1 2 4).map (toL 6) = .error .Improper ∧
    (swapVertices C6 f1 0 3).map (toL 6) = .error .Improper := by decide
/-- PO2 on the example: relabelling the palette (A B C) ↦ (C A B) gives the same canonical state. -/
theorem ex_equivariant : canonL C6 ((fun c => (c + 1) % 3) ∘ f0) = canonL C6 f0 ∧
    canonL C6 f1 = [0, 1, 2, 1, 0, 2] := by decide
/-- The computed component is closed (an instance of `kempe_proper`'s hypothesis). -/
theorem ex_comp : comp C6 f0 0 1 0 6 = [0, 1] := by decide

end Quintessence.Validation.V3.I4

#print axioms Quintessence.Validation.V3.I4.kempe_proper
#print axioms Quintessence.Validation.V3.I4.canon_perm
#print axioms Quintessence.Validation.V3.I4.profile_det
#print axioms Quintessence.Validation.V3.I4.swap_sizes
#print axioms Quintessence.Validation.V3.I4.ex_after
