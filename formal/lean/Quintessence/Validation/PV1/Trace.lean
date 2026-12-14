/-!
# Stage D round 2, blind invention B2-1 (lineage-identified cells): the invention's own lemmas

Status: **Machine-checked, for every parameter** `(α, S, δ, I)` (general theorems), plus the
invention's small model (closed computations). No imports beyond Lean core. No `sorry`, `admit`,
`axiom` or `native_decide`. Result file: `validation/results/round2/PB2-1.md`.

This file checks the *subject*, not the foundation. It closes the two points the invention's author
flagged as least certain:
* **Well-definedness** (`sem_eqv`): under the commutation hypothesis (CH), trace-equivalent words have
  the same partial semantics, as `Option` values, so "defined iff defined, and then equal".
* **The projection lemma** (`eqv_iff_proj`), stated "from memory" in the invention: for a symmetric,
  irreflexive `I`, `u ≡ v` iff `u` and `v` have equal projections onto every dependent pair `{c, d}`
  (`¬ I c d`, including `c = d`). Both directions are proved here.

Consequences: `occurs` is an invariant of `≡` (`count_eqv`); `apply` respects `≡` (`eqv_append_right`);
`value` factors through `id` (`sem_eqv`).

Words are read left to right: `sem (a :: w) s = δ a s >>= sem w` (the first letter acts first).
-/

namespace Quintessence.Validation.PV1

section General

variable {α : Type} [DecidableEq α]

/-- One swap of adjacent independent letters, anywhere in the word. -/
inductive Swap (I : α → α → Prop) : List α → List α → Prop
  | mk (x y : List α) (a b : α) (h : I a b) : Swap I (x ++ a :: b :: y) (x ++ b :: a :: y)

/-- Trace equivalence `≡`: the reflexive-transitive closure of `Swap`. (With `I` symmetric it is
symmetric, `Eqv.symm`, hence the least congruence of the invention.) -/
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

/-- `apply` respects `≡`: `w ≡ w'` implies `w·u ≡ w'·u`. -/
theorem eqv_append_right (z : List α) {u v : List α} (h : Eqv I u v) : Eqv I (u ++ z) (v ++ z) := by
  induction h with
  | refl => exact Eqv.refl _
  | step hs _ ih => exact Eqv.step (hs.suffix z) ih

theorem Eqv.cons (a : α) {u v : List α} (h : Eqv I u v) : Eqv I (a :: u) (a :: v) := by
  simpa using h.prefix [a]

/-! ## Semantics and well-definedness -/

/-- `⟦w⟧`: partial transitions composed left to right. -/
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

/-- The commutation hypothesis (CH), including definedness: equality of `Option`s. -/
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

/-- **Well-definedness** (the invention's lemma): if `w ≡ w'` then `⟦w⟧(s)` is defined iff `⟦w'⟧(s)`
is, and then they are equal. So `value` factors through `id`. -/
theorem sem_eqv {S : Type} {δ : α → S → Option S} (hCH : CH δ I) {u v : List α}
    (h : Eqv I u v) (s : S) : sem δ u s = sem δ v s := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (sem_swap hCH hs s).trans ih

/-! ## Projections -/

/-- Membership in the pair `{c, d}` (a singleton when `c = d`). -/
def pr (c d : α) (x : α) : Bool := decide (x = c) || decide (x = d)

/-- The projection of `w` onto `{c, d}`. -/
def proj (c d : α) (w : List α) : List α := w.filter (pr c d)

theorem proj_swap (hIrr : ∀ a, ¬ I a a) (hI : ∀ a b, I a b → I b a) {c d : α} (hcd : ¬ I c d)
    {u v : List α} (h : Swap I u v) : proj c d u = proj c d v := by
  cases h with
  | mk x y a b hab =>
    simp only [proj, List.filter_append, List.filter_cons]
    have hab' : a ≠ b := fun e => hIrr a (e ▸ hab)
    by_cases ha : pr c d a = true <;> by_cases hb : pr c d b = true
    · exfalso
      simp only [pr, Bool.or_eq_true, decide_eq_true_eq] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab' rfl
      · exact hcd hab
      · exact hcd (hI _ _ hab)
      · exact hab' rfl
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]

/-- Easy direction: `≡` preserves every dependent projection. -/
theorem proj_eqv (hIrr : ∀ a, ¬ I a a) (hI : ∀ a b, I a b → I b a) {c d : α} (hcd : ¬ I c d)
    {u v : List α} (h : Eqv I u v) : proj c d u = proj c d v := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (proj_swap hIrr hI hcd hs).trans ih

/-- `occurs(c, a)` is an invariant of `≡`. -/
theorem count_eqv (hIrr : ∀ a, ¬ I a a) (hI : ∀ a b, I a b → I b a) {u v : List α}
    (h : Eqv I u v) (a : α) : u.count a = v.count a := by
  have hp := proj_eqv hIrr hI (hIrr a) h (c := a) (d := a)
  have hpr : pr a a = fun x => decide (x = a) := by funext x; simp [pr]
  simp only [proj, hpr] at hp
  rw [List.count_eq_length_filter, List.count_eq_length_filter]
  have e1 : ∀ w : List α, w.filter (fun x => x == a) = w.filter (fun x => decide (x = a)) := by
    intro w; congr 1
  rw [e1, e1, hp]

/-! ## The hard direction -/

/-- Split at the first occurrence. -/
theorem first_split {a : α} : ∀ {v : List α}, a ∈ v → ∃ x y, v = x ++ a :: y ∧ a ∉ x
  | [], h => by simp at h
  | b :: v, h => by
    by_cases hb : b = a
    · subst hb; exact ⟨[], v, rfl, by simp⟩
    · have : a ∈ v := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨x, y, rfl, hx⟩ := first_split this
      exact ⟨b :: x, y, rfl, by simp [hx, Ne.symm hb]⟩

/-- A letter commutes to the front past letters independent of it. -/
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

theorem filter_nil_of_mem {p : α → Bool} {x : List α} {c : α} (hc : c ∈ x) (hp : p c = true)
    (h : x.filter p = []) : False := by
  have : c ∈ x.filter p := List.mem_filter.mpr ⟨hc, hp⟩
  rw [h] at this; simp at this

/-- **Projection lemma, hard direction.** Equal projections onto every dependent pair imply `≡`. -/
theorem eqv_of_proj (hIrr : ∀ a, ¬ I a a) (hI : ∀ a b, I a b → I b a)
    [DecidableRel I] : ∀ (u v : List α), (∀ c d, ¬ I c d → proj c d u = proj c d v) → Eqv I u v
  | [], v, h => by
    cases v with
    | nil => exact Eqv.refl _
    | cons c v =>
      exfalso
      have := h c c (hIrr c)
      simp [proj, pr] at this
  | a :: u, v, h => by
    -- `a ∈ v`
    have haa := h a a (hIrr a)
    have hav : a ∈ v := by
      have : a ∈ proj a a (a :: u) := by simp [proj, pr]
      rw [haa] at this
      exact (List.mem_filter.mp this).1
    obtain ⟨x, y, rfl, hax⟩ := first_split hav
    -- every letter before the first `a` is independent of `a`
    have hind : ∀ c ∈ x, I c a := by
      intro c hc
      by_cases hca : I c a
      · exact hca
      · exfalso
        have hcne : c ≠ a := fun e => hax (e ▸ hc)
        have hp := h a c (fun hac => hca (hI _ _ hac))
        simp only [proj, List.filter_cons, List.filter_append] at hp
        have hpa : pr a c a = true := by simp [pr]
        rw [if_pos hpa, if_pos hpa] at hp
        cases hfx : x.filter (pr a c) with
        | nil => exact filter_nil_of_mem hc (by simp [pr]) hfx
        | cons e es =>
          rw [hfx] at hp
          have he : e = a := by
            have := congrArg List.head? hp
            simpa using this.symm
          have : e ∈ x := (List.mem_filter.mp (hfx ▸ List.mem_cons_self : e ∈ x.filter (pr a c))).1
          exact hax (he ▸ this)
    have hmove := move_front (I := I) a y x hind
    -- the tails have equal projections
    have htail : ∀ c d, ¬ I c d → proj c d u = proj c d (x ++ y) := by
      intro c d hcd
      have h1 := h c d hcd
      have h2 := proj_eqv hIrr hI hcd hmove
      have h3 := h1.trans h2
      simp only [proj, List.filter_cons] at h3
      by_cases hp : pr c d a = true
      · rw [if_pos hp, if_pos hp] at h3
        exact List.cons.inj h3 |>.2
      · rw [if_neg hp, if_neg hp] at h3
        exact h3
    have ih := eqv_of_proj hIrr hI u (x ++ y) htail
    exact (ih.cons a).trans (hmove.symm hI)
termination_by u => u.length

/-- **The projection lemma** (both directions). -/
theorem eqv_iff_proj (hIrr : ∀ a, ¬ I a a) (hI : ∀ a b, I a b → I b a) [DecidableRel I]
    (u v : List α) : Eqv I u v ↔ ∀ c d, ¬ I c d → proj c d u = proj c d v :=
  ⟨fun h _ _ hcd => proj_eqv hIrr hI hcd h, eqv_of_proj hIrr hI u v⟩

end General

/-! ## The invention's small model: `S = ℕ²`, `Σ = {x+, x-, y+}` -/

inductive L where
  | xp | xm | yp
  deriving DecidableEq, Repr

/-- `I = {(x±, y+), (y+, x±)}`. -/
def Ism : L → L → Prop
  | .xp, .yp | .yp, .xp | .xm, .yp | .yp, .xm => True
  | _, _ => False

instance : DecidableRel Ism := fun a b => by
  cases a <;> cases b <;> simp [Ism] <;> infer_instance

theorem Ism_irr : ∀ a, ¬ Ism a a := by intro a; cases a <;> simp [Ism]
theorem Ism_symm : ∀ a b, Ism a b → Ism b a := by intro a b; cases a <;> cases b <;> simp [Ism]

def δsm : L → Nat × Nat → Option (Nat × Nat)
  | .xp, (x, y) => some (x + 1, y)
  | .xm, (x, y) => if x = 0 then none else some (x - 1, y)
  | .yp, (x, y) => some (x, y + 1)

/-- (CH) holds for the small model, including failure behaviour. -/
theorem CH_sm : CH δsm Ism := by
  intro a b hab s
  obtain ⟨x, y⟩ := s
  cases a <;> cases b <;> simp [Ism] at hab <;> by_cases hx : x = 0 <;> simp [δsm, hx]

def s0 : Nat × Nat := (0, 0)

/-- `x+ y+ ≡ y+ x+`: the same object. -/
theorem sm_same : Eqv Ism [L.xp, L.yp] [L.yp, L.xp] :=
  Eqv.single (by simpa using Swap.mk (I := Ism) [] [] L.xp L.yp trivial)

/-- `ε` and `x+ x-` have equal value and different identity (`occurs(x+)` is 0 versus 1). -/
theorem sm_value_not_id : sem δsm [] s0 = sem δsm [L.xp, L.xm] s0 ∧ ¬ Eqv Ism [] [L.xp, L.xm] := by
  refine ⟨by decide, fun h => ?_⟩
  have := count_eqv Ism_irr Ism_symm h L.xp
  simp at this

/-- `x- x+` is not a cell. -/
theorem sm_not_cell : sem δsm [L.xm, L.xp] s0 = none := by decide

/-- `apply(c, x+ x- x-)` from `(0,0)` fails as a whole, although its prefix `x+ x-` succeeds. -/
theorem sm_apply_fails : sem δsm [L.xp, L.xm, L.xm] s0 = none ∧ sem δsm [L.xp, L.xm] s0 = some s0 := by
  decide

/-- `x+ x- ≢ x- x+` (dependent letters do not commute), via the projection onto `{x+, x-}`. -/
theorem sm_dep : ¬ Eqv Ism [L.xp, L.xm] [L.xm, L.xp] := by
  intro h
  have := proj_eqv Ism_irr Ism_symm (c := L.xp) (d := L.xm) (by simp [Ism]) h
  simp [proj, pr] at this

/-- A longer equivalence found through the projection lemma: `x+ y+ x- y+ ≡ y+ y+ x+ x-`. -/
theorem sm_long : Eqv Ism [L.xp, L.yp, L.xm, L.yp] [L.yp, L.yp, L.xp, L.xm] := by
  apply eqv_of_proj Ism_irr Ism_symm
  intro c d hcd
  cases c <;> cases d <;> first | decide | exact absurd trivial hcd

#print axioms sem_eqv
#print axioms eqv_iff_proj
#print axioms count_eqv
#print axioms eqv_append_right
#print axioms CH_sm
#print axioms sm_value_not_id
#print axioms sm_apply_fails
#print axioms sm_long

end Quintessence.Validation.PV1
