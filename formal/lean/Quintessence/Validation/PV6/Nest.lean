/-!
# Stage D round 2, blind invention B2-6 (nested lineage cells LIC^(n)): the invention's own lemmas

Status: **machine-checked for every level `n`, every index set `J` and every level-0 system**
satisfying B2-1's hypotheses (general theorems), plus the invention's small model. No imports beyond
Lean core. No `sorry`, `admit`, `axiom` or `native_decide`. Result file:
`validation/results/round2/PB2-6.md`.

The trace definitions (`Swap`, `Eqv`, `sem`, `CH`, `sem_eqv`, `move_front`) are a verbatim copy of
`Validation/PV1/Trace.lean` (B2-1). That module has no built `.olean` and Validation modules are not
built, so it is copied rather than imported.

This file checks the *subject*, not the foundation:
* **The family is well formed** (the invention's Lemma): `lift` turns every B2-1 system `L` (symmetric,
  irreflexive `I`, (CH) including definedness) into the level-`n+1` system whose letters are pairs
  `(j, t)` with `t` a **non-empty trace** (a quotient, so `(j, ab)` and `(j, ba)` are the same letter
  when `a I b`), and proves that it again satisfies all three hypotheses. `tower n` is LIC^(n); every
  level is a `Sys`, so every level satisfies (CH) (`tower_CH`).
* **Flattening**: `flatten` sends a level-`n+1` word to a word over `J × Σ_n`; `value_compat` (the value
  is the flat value), `flat_morph` (≡_{n+1} maps into ≡_flat: a monoid morphism on traces).
* **Strict refinement** (`refine_strict`): `(1, x+ y+)` and `(1, x+)(1, y+)` have ≡_flat flattenings and
  equal values but different level-1 identities.
* **The invention's "atomicity difference" bullet is false** (`batch_sem`): for every level and every
  split `t = u·w`, `⟦(j, u·w)⟧ = ⟦(j, u)(j, w)⟧` as partial functions, definedness included. Re-batching
  never changes which histories exist; it changes only identity.
-/

namespace Quintessence.Validation.PV6

/-! ## Traces (copied from `PV1/Trace.lean`) -/

section Traces

variable {α : Type}

inductive Swap (I : α → α → Prop) : List α → List α → Prop
  | mk (x y : List α) (a b : α) (h : I a b) : Swap I (x ++ a :: b :: y) (x ++ b :: a :: y)

inductive Eqv (I : α → α → Prop) : List α → List α → Prop
  | refl (w : List α) : Eqv I w w
  | step {u v w : List α} : Swap I u v → Eqv I v w → Eqv I u w

variable {I : α → α → Prop}

theorem Eqv.trans {u v w : List α} (h1 : Eqv I u v) (h2 : Eqv I v w) : Eqv I u w := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact Eqv.step hs (ih h2)

theorem Eqv.single {u v : List α} (h : Swap I u v) : Eqv I u v := Eqv.step h (Eqv.refl v)

theorem Swap.symm (hI : ∀ a b, I a b → I b a) {u v : List α} (h : Swap I u v) : Swap I v u := by
  cases h with
  | mk x y a b hab => exact Swap.mk x y b a (hI a b hab)

theorem Eqv.symm (hI : ∀ a b, I a b → I b a) {u v : List α} (h : Eqv I u v) : Eqv I v u := by
  induction h with
  | refl => exact Eqv.refl _
  | step hs _ ih => exact ih.trans (Eqv.single (hs.symm hI))

theorem Swap.prefix (z : List α) {u v : List α} (h : Swap I u v) : Swap I (z ++ u) (z ++ v) := by
  cases h with
  | mk x y a b hab =>
    have := Swap.mk (I := I) (z ++ x) y a b hab
    simpa [List.append_assoc] using this

theorem Swap.suffix (z : List α) {u v : List α} (h : Swap I u v) : Swap I (u ++ z) (v ++ z) := by
  cases h with
  | mk x y a b hab =>
    have := Swap.mk (I := I) x (y ++ z) a b hab
    simpa [List.append_assoc] using this

theorem Eqv.prefix (z : List α) {u v : List α} (h : Eqv I u v) : Eqv I (z ++ u) (z ++ v) := by
  induction h with
  | refl => exact Eqv.refl _
  | step hs _ ih => exact Eqv.step (hs.prefix z) ih

theorem eqv_append_right (z : List α) {u v : List α} (h : Eqv I u v) : Eqv I (u ++ z) (v ++ z) := by
  induction h with
  | refl => exact Eqv.refl _
  | step hs _ ih => exact Eqv.step (hs.suffix z) ih

theorem Eqv.cons (a : α) {u v : List α} (h : Eqv I u v) : Eqv I (a :: u) (a :: v) := by
  simpa using h.prefix [a]

def sem {S : Type} (δ : α → S → Option S) : List α → S → Option S
  | [], s => some s
  | a :: w, s => (δ a s).bind (sem δ w)

theorem sem_append {S : Type} (δ : α → S → Option S) (x y : List α) (s : S) :
    sem δ (x ++ y) s = (sem δ x s).bind (sem δ y) := by
  induction x generalizing s with
  | nil => simp [sem]
  | cons a x ih =>
    simp only [List.cons_append, sem]
    cases δ a s with
    | none => rfl
    | some t => simpa using ih t

def CH {S : Type} (δ : α → S → Option S) (I : α → α → Prop) : Prop :=
  ∀ a b, I a b → ∀ s, (δ a s).bind (δ b) = (δ b s).bind (δ a)

theorem sem_two {S : Type} (δ : α → S → Option S) (a b : α) (y : List α) (t : S) :
    sem δ (a :: b :: y) t = ((δ a t).bind (δ b)).bind (sem δ y) := by
  simp only [sem]
  cases δ a t with
  | none => rfl
  | some t1 => rfl

theorem sem_swap {S : Type} {δ : α → S → Option S} (hCH : CH δ I) {u v : List α}
    (h : Swap I u v) (s : S) : sem δ u s = sem δ v s := by
  cases h with
  | mk x y a b hab =>
    rw [sem_append, sem_append]
    congr 1
    funext t
    rw [sem_two, sem_two, hCH a b hab t]

theorem sem_eqv {S : Type} {δ : α → S → Option S} (hCH : CH δ I) {u v : List α}
    (h : Eqv I u v) (s : S) : sem δ u s = sem δ v s := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (sem_swap hCH hs s).trans ih

theorem move_front (a : α) (y : List α) :
    ∀ x : List α, (∀ c ∈ x, I c a) → Eqv I (x ++ a :: y) (a :: (x ++ y))
  | [], _ => Eqv.refl _
  | c :: x, hx => by
    have ih := move_front a y x (fun e he => hx e (List.mem_cons_of_mem c he))
    have h1 : Eqv I (c :: (x ++ a :: y)) (c :: a :: (x ++ y)) := ih.cons c
    have h2 : Swap I (c :: a :: (x ++ y)) (a :: c :: (x ++ y)) := by
      have := Swap.mk (I := I) [] (x ++ y) c a (hx c (List.mem_cons_self))
      simpa using this
    simpa using h1.trans (Eqv.single h2)

/-! ### New general facts -/

theorem Eqv.length {u v : List α} (h : Eqv I u v) : u.length = v.length := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
    cases hs with
    | mk x y a b _ => simpa using ih

theorem Eqv.mem {u v : List α} (h : Eqv I u v) (c : α) : c ∈ u ↔ c ∈ v := by
  induction h with
  | refl => exact Iff.rfl
  | step hs _ ih =>
    refine Iff.trans ?_ ih
    cases hs with
    | mk x y a b _ =>
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))

/-- Two words whose letters are pairwise independent commute as traces. -/
theorem comm_of_indep (hI : ∀ a b, I a b → I b a) :
    ∀ (u w : List α), (∀ a ∈ u, ∀ b ∈ w, I a b) → Eqv I (u ++ w) (w ++ u)
  | [], w, _ => by simpa using Eqv.refl w
  | a :: u, w, h => by
    have ih := comm_of_indep hI u w (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y hy)
    have h1 : Eqv I (a :: (u ++ w)) (a :: (w ++ u)) := ih.cons a
    have h2 : Eqv I (w ++ a :: u) (a :: (w ++ u)) :=
      move_front a u w (fun c hc => hI a c (h a List.mem_cons_self c hc))
    simpa using h1.trans (h2.symm hI)

end Traces

/-! ## B2-1 systems and the lift to the next level -/

/-- A B2-1 system: alphabet, values, partial transitions, independence (symmetric, irreflexive),
and (CH) including definedness. -/
structure Sys where
  A : Type
  S : Type
  δ : A → S → Option S
  I : A → A → Prop
  symm : ∀ a b, I a b → I b a
  irr : ∀ a, ¬ I a a
  ch : CH δ I

namespace Sys

variable (L : Sys)

/-- `≡` as a setoid (an equivalence because `I` is symmetric). -/
def setoid : Setoid (List L.A) :=
  ⟨Eqv L.I, ⟨Eqv.refl, fun h => h.symm L.symm, Eqv.trans⟩⟩

/-- The trace monoid `M = Σ*/≡`. -/
def Tr : Type := Quotient L.setoid

def cls (w : List L.A) : L.Tr := Quotient.mk L.setoid w

/-- `⟦t⟧` on traces: well defined by B2-1's lemma (`sem_eqv`). -/
def semT (t : L.Tr) (s : L.S) : Option L.S :=
  Quotient.lift (s := L.setoid) (fun w => sem L.δ w s) (fun _ _ h => sem_eqv L.ch h s) t

theorem ne_nil_resp {w w' : List L.A} (h : Eqv L.I w w') : (w ≠ []) = (w' ≠ []) := by
  have hl := Eqv.length h
  cases w <;> cases w' <;> simp_all

theorem indep_resp (w₁ w₁' w₂ w₂' : List L.A) (h₁ : Eqv L.I w₁ w₂) (h₂ : Eqv L.I w₁' w₂') :
    (∀ a ∈ w₁, ∀ b ∈ w₁', L.I a b) = (∀ a ∈ w₂, ∀ b ∈ w₂', L.I a b) := by
  apply propext
  constructor
  · intro hh a ha b hb; exact hh a ((Eqv.mem h₁ a).mpr ha) b ((Eqv.mem h₂ b).mpr hb)
  · intro hh a ha b hb; exact hh a ((Eqv.mem h₁ a).mp ha) b ((Eqv.mem h₂ b).mp hb)

/-- `t ≠ 1`. -/
def ne1 (t : L.Tr) : Prop :=
  Quotient.lift (s := L.setoid) (fun w => w ≠ []) (fun _ _ h => L.ne_nil_resp h) t

/-- `∀ a ∈ alph(t), b ∈ alph(t′) : (a, b) ∈ I` (`alph` is invariant under `≡`, `Eqv.mem`). -/
def indep (t t' : L.Tr) : Prop :=
  Quotient.lift₂ (s₁ := L.setoid) (s₂ := L.setoid) (fun w w' => ∀ a ∈ w, ∀ b ∈ w', L.I a b)
    (fun w₁ w₁' w₂ w₂' h₁ h₂ => L.indep_resp w₁ w₁' w₂ w₂' h₁ h₂) t t'

/-- A chosen representative of a trace. -/
noncomputable def rep (t : L.Tr) : List L.A := Classical.choose (Quot.exists_rep t)
theorem mk_rep (t : L.Tr) : L.cls (L.rep t) = t := Classical.choose_spec (Quot.exists_rep t)
theorem rep_mk (w : List L.A) : Eqv L.I (L.rep (L.cls w)) w :=
  Quotient.exact (s := L.setoid) (L.mk_rep (L.cls w))

theorem semT_rep (t : L.Tr) (s : L.S) : L.semT t s = sem L.δ (L.rep t) s := by
  have h : L.semT (L.cls (L.rep t)) s = sem L.δ (L.rep t) s := rfl
  rw [L.mk_rep] at h; exact h

theorem indep_rep (t t' : L.Tr) : L.indep t t' ↔ ∀ a ∈ L.rep t, ∀ b ∈ L.rep t', L.I a b := by
  have h : L.indep (L.cls (L.rep t)) (L.cls (L.rep t')) ↔ ∀ a ∈ L.rep t, ∀ b ∈ L.rep t', L.I a b :=
    Iff.rfl
  rw [L.mk_rep, L.mk_rep] at h; exact h

theorem ne1_rep (t : L.Tr) : L.ne1 t ↔ L.rep t ≠ [] := by
  have h : L.ne1 (L.cls (L.rep t)) ↔ L.rep t ≠ [] := Iff.rfl
  rw [L.mk_rep] at h; exact h

end Sys

section Lift

variable {J : Type} [DecidableEq J]

def upd {S : Type} (σ : J → S) (j : J) (s : S) : J → S := fun i => if i = j then s else σ i

theorem upd_self {S : Type} (σ : J → S) (j : J) (s : S) : upd σ j s j = s := by simp [upd]
theorem upd_other {S : Type} (σ : J → S) {i j : J} (h : i ≠ j) (s : S) : upd σ j s i = σ i := by
  simp [upd, h]
theorem upd_upd {S : Type} (σ : J → S) (j : J) (s s' : S) : upd (upd σ j s) j s' = upd σ j s' := by
  funext i; simp only [upd]; by_cases h : i = j <;> simp [h]
theorem upd_comm {S : Type} (σ : J → S) {j j' : J} (h : j ≠ j') (s s' : S) :
    upd (upd σ j s) j' s' = upd (upd σ j' s') j s := by
  funext i; simp only [upd]
  by_cases h1 : i = j
  · by_cases h2 : i = j'
    · exact absurd (h1.symm.trans h2) h
    · rw [if_pos h1, if_neg h2, if_pos h1]
  · simp [h1]
theorem upd_upd_fn {S : Type} (σ : J → S) (j : J) (s : S) : upd (upd σ j s) j = upd σ j := by
  funext s'; exact upd_upd σ j s s'
theorem upd_eq {S : Type} (σ : J → S) (j : J) : upd σ j (σ j) = σ := by
  funext i; simp only [upd]; by_cases h : i = j <;> simp [h]

variable (L : Sys) (J)

/-- A level-`n+1` letter: `(j, t)` with `t ∈ M_n − {1}`. -/
abbrev Letter : Type := {p : J × L.Tr // L.ne1 p.2}

variable {J}

/-- `⟦(j, t)⟧_{n+1}(σ) = σ[j ↦ ⟦t⟧_n(σ_j)]`, defined iff `⟦t⟧_n(σ_j)` is. -/
def δL (ℓ : Letter J L) (σ : J → L.S) : Option (J → L.S) :=
  (L.semT ℓ.1.2 (σ ℓ.1.1)).map (upd σ ℓ.1.1)

/-- `(j, t) I_{n+1} (j′, t′)` iff `j ≠ j′`, or `j = j′` and the alphabets are pairwise independent. -/
def IL (ℓ ℓ' : Letter J L) : Prop := ℓ.1.1 ≠ ℓ'.1.1 ∨ (ℓ.1.1 = ℓ'.1.1 ∧ L.indep ℓ.1.2 ℓ'.1.2)

theorem IL_symm (ℓ ℓ' : Letter J L) (h : IL L ℓ ℓ') : IL L ℓ' ℓ := by
  rcases h with h | ⟨e, hi⟩
  · exact Or.inl (Ne.symm h)
  · refine Or.inr ⟨e.symm, ?_⟩
    rw [L.indep_rep] at hi ⊢
    exact fun a ha b hb => L.symm _ _ (hi b hb a ha)

theorem IL_irr (ℓ : Letter J L) : ¬ IL L ℓ ℓ := by
  rintro (h | ⟨_, hi⟩)
  · exact h rfl
  · have hne := (L.ne1_rep ℓ.1.2).mp ℓ.2
    rw [L.indep_rep] at hi
    obtain ⟨a, ha⟩ : ∃ a, a ∈ L.rep ℓ.1.2 := by
      cases hr : L.rep ℓ.1.2 with
      | nil => exact absurd hr hne
      | cons a _ => exact ⟨a, List.mem_cons_self⟩
    exact L.irr a (hi a ha a ha)

theorem δL_fun (j : J) (t : L.Tr) (ht : L.ne1 (j, t).2) :
    δL L ⟨(j, t), ht⟩ = fun σ => (sem L.δ (L.rep t) (σ j)).map (upd σ j) := by
  funext σ
  show (L.semT t (σ j)).map (upd σ j) = _
  rw [L.semT_rep]

theorem bind_upd (σ : J → L.S) (j : J) (u w : List L.A) :
    ((sem L.δ u (σ j)).map (upd σ j)).bind (fun σ' => (sem L.δ w (σ' j)).map (upd σ' j)) =
      ((sem L.δ u (σ j)).bind (sem L.δ w)).map (upd σ j) := by
  cases sem L.δ u (σ j) with
  | none => rfl
  | some s1 => simp [upd_self, upd_upd_fn]

/-- **(CH) at level `n+1`**, including definedness. -/
theorem CH_L : CH (δL L (J := J)) (IL L) := by
  rintro ⟨⟨j, t⟩, ht⟩ ⟨⟨j', t'⟩, ht'⟩ h σ
  rcases h with hj | ⟨e, hi⟩
  · -- different sub-cells: coordinatewise
    change j ≠ j' at hj
    simp only [δL_fun]
    cases h1 : sem L.δ (L.rep t) (σ j) <;> cases h2 : sem L.δ (L.rep t') (σ j') <;>
      simp [upd_other σ hj, upd_other σ (Ne.symm hj), h1, h2, upd_comm σ hj]
  · -- the same sub-cell, pairwise-independent alphabets: `t t′ ≡ t′ t`
    change j = j' at e
    change L.indep t t' at hi
    subst e
    rw [L.indep_rep] at hi
    have hc := sem_eqv L.ch (comm_of_indep L.symm _ _ hi) (σ j)
    rw [sem_append, sem_append] at hc
    simp only [δL_fun]
    rw [bind_upd, bind_upd, hc]

variable (J)

/-- **The family is well formed:** level `n+1` is again a B2-1 system. -/
def lift : Sys :=
  { A := Letter J L, S := J → L.S, δ := δL L, I := IL L, symm := IL_symm L, irr := IL_irr L, ch := CH_L L }

/-- LIC^(n): level 0 is any B2-1 system; level `n+1` is `lift` of level `n`. -/
def tower (L0 : Sys) : Nat → Sys
  | 0 => L0
  | n + 1 => lift J (tower L0 n)

/-- By induction, **every level satisfies (CH)**, with a symmetric, irreflexive independence. -/
theorem tower_CH (L0 : Sys) (n : Nat) :
    CH (tower J L0 n).δ (tower J L0 n).I ∧ (∀ a b, (tower J L0 n).I a b → (tower J L0 n).I b a) ∧
      ∀ a, ¬ (tower J L0 n).I a a :=
  ⟨(tower J L0 n).ch, (tower J L0 n).symm, (tower J L0 n).irr⟩

/-! ## Flattening -/

/-- `Flat`: alphabet `J × Σ_n`; `(j, a) I (j′, b)` iff `j ≠ j′` or `(a, b) ∈ I_n`. -/
def δF (p : J × L.A) (σ : J → L.S) : Option (J → L.S) := (L.δ p.2 (σ p.1)).map (upd σ p.1)
def IF (p q : J × L.A) : Prop := p.1 ≠ q.1 ∨ L.I p.2 q.2

def tag (j : J) (w : List L.A) : List (J × L.A) := w.map (fun a => (j, a))

/-- `φ`: a level-`n+1` word to a flat word (through chosen representatives; `flat_morph` and
`tag_eqv` show the choice does not matter up to ≡_flat). -/
noncomputable def flatten (U : List (Letter J L)) : List (J × L.A) :=
  U.flatMap (fun ℓ => tag J L ℓ.1.1 (L.rep ℓ.1.2))

variable {J}

theorem sem_tag (j : J) : ∀ (w : List L.A) (σ : J → L.S),
    sem (δF J L) (tag J L j w) σ = (sem L.δ w (σ j)).map (upd σ j)
  | [], σ => by simp [tag, sem, upd_eq]
  | a :: w, σ => by
    simp only [tag, List.map_cons, sem, δF]
    cases h : L.δ a (σ j) with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Option.bind_some]
      have := sem_tag j w (upd σ j s)
      simp only [tag] at this
      rw [this, upd_self, upd_upd_fn]

/-- **Value compatibility:** `value_{n+1}(c) = value_flat(φ̂(c))`. -/
theorem value_compat : ∀ (U : List (Letter J L)) (σ : J → L.S),
    sem (δL L) U σ = sem (δF J L) (flatten J L U) σ
  | [], σ => rfl
  | ℓ :: U, σ => by
    simp only [flatten, List.flatMap_cons, sem]
    rw [sem_append, sem_tag]
    simp only [δL, L.semT_rep]
    cases sem L.δ (L.rep ℓ.1.2) (σ ℓ.1.1) with
    | none => rfl
    | some s => exact value_compat U (upd σ ℓ.1.1 s)

/-- `tag_j` maps `I_n`-swaps to `I_flat`-swaps. -/
theorem tag_eqv (j : J) {w w' : List L.A} (h : Eqv L.I w w') : Eqv (IF J L) (tag J L j w) (tag J L j w') := by
  induction h with
  | refl => exact Eqv.refl _
  | step hs _ ih =>
    cases hs with
    | mk x y a b hab =>
      refine Eqv.step ?_ ih
      have := Swap.mk (I := IF J L) (tag J L j x) (tag J L j y) (j, a) (j, b) (Or.inr hab)
      simpa [tag] using this

theorem IF_symm (p q : J × L.A) (h : IF J L p q) : IF J L q p := by
  rcases h with h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (L.symm _ _ h)

/-- **`φ` is a morphism of trace monoids:** ≡_{n+1}-equivalent words have ≡_flat-equivalent
flattenings. -/
theorem flat_morph {U V : List (Letter J L)} (h : Eqv (IL L) U V) :
    Eqv (IF J L) (flatten J L U) (flatten J L V) := by
  induction h with
  | refl => exact Eqv.refl _
  | step hs _ ih =>
    refine Eqv.trans ?_ ih
    cases hs with
    | mk x y ℓ ℓ' hll =>
      simp only [flatten, List.flatMap_append, List.flatMap_cons]
      apply Eqv.prefix
      rw [← List.append_assoc, ← List.append_assoc]
      apply eqv_append_right
      apply comm_of_indep (IF_symm L)
      intro p hp q hq
      simp only [tag, List.mem_map] at hp hq
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, rfl⟩ := hq
      rcases hll with hj | ⟨_, hi⟩
      · exact Or.inl hj
      · exact Or.inr ((L.indep_rep _ _).mp hi a ha b hb)

/-- **Batching never changes the semantics:** `⟦(j, u·w)⟧ = ⟦(j, u)(j, w)⟧`, definedness included.
This refutes the invention's "atomicity difference" bullet: `(j, ab)` is applicable exactly when
`(j, a)(j, b)` is. -/
theorem batch_sem (j : J) (u w : List L.A) (hu : u ≠ []) (hw : w ≠ []) (huw : u ++ w ≠ [])
    (σ : J → L.S) :
    sem (δL L) [⟨(j, L.cls (u ++ w)), huw⟩] σ =
      sem (δL L) [⟨(j, L.cls u), hu⟩, ⟨(j, L.cls w), hw⟩] σ := by
  rw [value_compat, value_compat]
  simp only [flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [sem_tag, sem_append, sem_tag]
  rw [sem_eqv L.ch (L.rep_mk (u ++ w)), sem_append]
  cases h1 : sem L.δ (L.rep (L.cls u)) (σ j) with
  | none =>
    rw [sem_eqv L.ch (L.rep_mk u)] at h1
    simp [h1]
  | some s =>
    rw [sem_eqv L.ch (L.rep_mk u)] at h1
    simp only [h1, Option.bind_some, Option.map_some, sem_tag, upd_self, upd_upd_fn]
    rw [sem_eqv L.ch (L.rep_mk w)]

end Lift

/-! ## The invention's small model: `L0` = B2-1's counter model, `J = ℕ` (sub-cells 1, 2) -/

section Small

inductive L0A where
  | xp | xm | yp
  deriving DecidableEq, Repr

def I0 : L0A → L0A → Prop
  | .xp, .yp | .yp, .xp | .xm, .yp | .yp, .xm => True
  | _, _ => False

def δ0 : L0A → Nat × Nat → Option (Nat × Nat)
  | .xp, (x, y) => some (x + 1, y)
  | .xm, (x, y) => if x = 0 then none else some (x - 1, y)
  | .yp, (x, y) => some (x, y + 1)

theorem CH0 : CH δ0 I0 := by
  intro a b hab s
  obtain ⟨x, y⟩ := s
  cases a <;> cases b <;> simp [I0] at hab <;> by_cases hx : x = 0 <;> simp [δ0, hx]

def L0 : Sys :=
  { A := L0A, S := Nat × Nat, δ := δ0, I := I0,
    symm := by intro a b; cases a <;> cases b <;> simp [I0],
    irr := by intro a; cases a <;> simp [I0], ch := CH0 }

/-- LIC^(1) over the counter model. -/
def L1 : Sys := lift Nat L0

def lt (j : Nat) (w : List L0A) (h : w ≠ []) : Letter Nat L0 := ⟨(j, L0.cls w), h⟩

def σ00 : Nat → Nat × Nat := fun _ => (0, 0)
def at12 (o : Option (Nat → Nat × Nat)) : Option ((Nat × Nat) × (Nat × Nat)) := o.map fun σ => (σ 1, σ 2)

def lxy := lt 1 [.xp, .yp] (by simp)
def lx := lt 1 [.xp] (by simp)
def ly := lt 1 [.yp] (by simp)
def l2x := lt 2 [.xp] (by simp)

/-- `(1, x+ y+)(2, x+) ≡ (2, x+)(1, x+ y+)`: different sub-cells. -/
theorem sm_diff_cells : Eqv (IL L0) [lxy, l2x] [l2x, lxy] :=
  Eqv.single (by simpa using Swap.mk (I := IL L0) [] [] lxy l2x (Or.inl (by decide)))

/-- `(1, x+)(1, y+) ≡ (1, y+)(1, x+)`: alphabets `{x+}` and `{y+}` are independent. -/
theorem sm_same_cell : Eqv (IL L0) [lx, ly] [ly, lx] := by
  have hI : IL L0 lx ly := Or.inr ⟨rfl, by
    show ∀ a ∈ [L0A.xp], ∀ b ∈ [L0A.yp], I0 a b
    simp [I0]⟩
  exact Eqv.single (by simpa using Swap.mk (I := IL L0) [] [] lx ly hI)

/-- **Strict refinement:** `(1, x+ y+)` and `(1, x+)(1, y+)` have ≡_flat flattenings and the same
value `((1, 1), (0, 0))`, but different level-1 identities (one letter versus two). -/
theorem refine_strict :
    Eqv (IF Nat L0) (flatten Nat L0 [lxy]) (flatten Nat L0 [lx, ly]) ∧
    at12 (sem (δL L0) [lxy] σ00) = some ((1, 1), (0, 0)) ∧
    at12 (sem (δL L0) [lx, ly] σ00) = some ((1, 1), (0, 0)) ∧
    ¬ Eqv (IL L0) [lxy] [lx, ly] := by
  have hxy : Eqv (IF Nat L0) (flatten Nat L0 [lxy]) (tag Nat L0 1 [.xp, .yp]) := by
    have h := tag_eqv L0 1 (L0.rep_mk [.xp, .yp])
    simp only [flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil, lxy, lt]
    exact h
  have hx : Eqv (IF Nat L0) (flatten Nat L0 [lx, ly]) (tag Nat L0 1 [.xp] ++ tag Nat L0 1 [.yp]) := by
    simp only [flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil, lx, ly, lt]
    exact (eqv_append_right _ (tag_eqv L0 1 (L0.rep_mk [.xp]))).trans
      (Eqv.prefix _ (tag_eqv L0 1 (L0.rep_mk [.yp])))
  have hsame : tag Nat L0 1 [L0A.xp] ++ tag Nat L0 1 [L0A.yp] = tag Nat L0 1 [.xp, .yp] := rfl
  refine ⟨hxy.trans (hsame ▸ hx.symm (IF_symm L0)), rfl, rfl, fun h => ?_⟩
  exact absurd h.length (by decide)

/-- `(1, x+ x-)` is a single letter whose net effect on value is the identity, and it succeeds from
`0`, while `(1, x-)` fails. Re-batching it as `(1, x+)(1, x-)` gives the same value (`batch_sem`). -/
theorem sm_atomic :
    at12 (sem (δL L0) [lt 1 [.xp, .xm] (by simp)] σ00) = some ((0, 0), (0, 0)) ∧
    sem (δL L0) [lt 1 [.xm] (by simp)] σ00 = none ∧
    at12 (sem (δL L0) [lt 1 [.xp] (by simp), lt 1 [.xm] (by simp)] σ00) = some ((0, 0), (0, 0)) :=
  ⟨rfl, rfl, rfl⟩

/-- The re-batching instance of `batch_sem` on the small model. -/
theorem sm_batch : sem (δL L0) [lt 1 [.xp, .xm, .xm] (by simp)] σ00 =
    sem (δL L0) [lt 1 [.xp, .xm] (by simp), lt 1 [.xm] (by simp)] σ00 :=
  batch_sem L0 1 [.xp, .xm] [.xm] (by simp) (by simp) (by simp) σ00

end Small

#print axioms CH_L
#print axioms tower_CH
#print axioms value_compat
#print axioms flat_morph
#print axioms batch_sem
#print axioms sm_diff_cells
#print axioms sm_same_cell
#print axioms refine_strict
#print axioms sm_atomic
#print axioms sm_batch

end Quintessence.Validation.PV6
