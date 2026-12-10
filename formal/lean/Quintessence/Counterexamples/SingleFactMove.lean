/-!
# Stage-01 §2.20 / LT-1: single-fact commits cannot move a subtree (extensional
encoding), and the irreducibility claim needs that encoding assumption

Status: **LT-1 machine-checked (Confirmed as stated); the informal irreducibility
conclusion is Refuted as stated** (it needs an extra, unstated assumption).

Informal claim (`research/stages/stage-01-reduction.md` §2.20):
  "Take the tree invariants: unique parent (FD) and every non-root node has a
   parent. Consider `move(c, p → p′)`. … Every path of single-fact commits between
   them passes through a state with either two parents for `c` … or no parent ….
   So, with **Rq-ENF** checked at every commit and **Rq-REF** (`c` keeps its
   identity), `move` is impossible. … **Result: irreducible relative to {Rq-ENF,
   Rq-REF, Rq-EXPR(tree move)}**."
LT-1 (same file): "`TreeInv_N E → |E ∆ E₁| = 1 → ¬ TreeInv_N E₁`", over a fixed node
set `N`, where `E` is the stored child relation.

Part 1 (`no_single_fact_step`, `LT1_no_move`): over a fixed node type, with the
child relation stored extensionally (one fact per edge), no single-fact change
leads from a tree to a tree; hence no enforced path of single-fact commits
realises any non-trivial move. Only the parent-count clauses of the tree invariant
are used, so the result holds for every stronger invariant.

Part 2 (`versioned_move`): the same move *is* realisable by two single-fact
commits, each checked against an enforced invariant, keeping `c`'s identity, if
the parent relation is stored as versioned facts `PA(c, p, v)` and the tree is the
derived view "parent = the `p` with the largest version". Readers of the derived
view see the move atomically (both intermediate and final derived trees equal the
moved tree). So {Rq-ENF, Rq-REF, tree move} does **not** by itself force atomic
multi-fact commits: the argument also assumes that the invariant is stated over
the *stored* edge relation (no derived current-state view). The versioned encoding
needs an ordered atom sort and `max` (available in C-D2's `L`; not in C-D1⁻, whose
`Num` is not storable).
-/

namespace Quintessence.Counterexamples.SingleFact

variable {α : Type} [DecidableEq α]

/-- Tree invariant on a child relation `E p c` ("`c` is a child of `p`") over a
fixed node type: a root without parent that every other node descends from
parent-wise, unique parents, and acyclicity witnessed by a rank function. -/
def TreeInv (E : α → α → Prop) : Prop :=
  (∃ r, (∀ q, ¬ E q r) ∧ ∀ x, x ≠ r → ∃ q, E q x) ∧
  (∀ q q' x, E q x → E q' x → q = q') ∧
  (∃ rank : α → Nat, ∀ q x, E q x → rank q < rank x)

/-- `S'` differs from `S` by exactly one fact (one insertion of an absent fact, or
one deletion of a present fact). Generic in the fact type. -/
def Diff1 {β : Type} (S S' : β → Prop) : Prop :=
  (∃ f, ¬ S f ∧ ∀ g, S' g ↔ S g ∨ g = f) ∨
  (∃ f, S f ∧ ∀ g, S' g ↔ S g ∧ g ≠ f)

/-- Stored edges as a set of facts. -/
def facts (E : α → α → Prop) : α × α → Prop := fun e => E e.1 e.2

/-- **LT-1 (lemma form).** From a tree, no single-fact change of the stored child
relation yields a tree. -/
theorem no_single_fact_step {E E₁ : α → α → Prop} (hE : TreeInv E)
    (hd : Diff1 (facts E) (facts E₁)) : ¬ TreeInv E₁ := by
  obtain ⟨⟨r, hr0, hr1⟩, hu, _⟩ := hE
  rintro ⟨⟨r₁, hr₁0, hr₁1⟩, hu₁, _⟩
  rcases hd with ⟨⟨x, y⟩, hn, hS⟩ | ⟨⟨x, y⟩, hp, hS⟩
  · -- insertion of the absent edge `x → y`
    have ins : ∀ u v, E u v → E₁ u v := fun u v h => (hS (u, v)).2 (Or.inl h)
    have new : E₁ x y := (hS (x, y)).2 (Or.inr rfl)
    by_cases hy : y = r
    · -- the root receives a parent: no parentless node remains
      subst hy
      by_cases h : r₁ = y
      · subst h; exact hr₁0 x new
      · obtain ⟨q, hq⟩ := hr1 r₁ h
        exact hr₁0 q (ins _ _ hq)
    · -- `y` already had a parent `q ≠ x`: now it has two
      obtain ⟨q, hq⟩ := hr1 y hy
      have hqx : q ≠ x := fun e => hn (e ▸ hq)
      exact hqx (hu₁ q x y (ins _ _ hq) new)
  · -- deletion of the present edge `x → y`
    have sub : ∀ u v, E₁ u v → E u v ∧ (u, v) ≠ (x, y) := fun u v h => (hS (u, v)).1 h
    have hyr : y ≠ r := fun e => hr0 x (e ▸ hp)
    have orphan : ∀ q, ¬ E₁ q y := by
      intro q hq
      obtain ⟨hq, hne⟩ := sub q y hq
      exact hne (by rw [hu q x y hq hp])
    by_cases h : r₁ = y
    · subst h
      obtain ⟨q, hq⟩ := hr₁1 r (fun e => hyr e.symm)
      exact hr0 q (sub q r hq).1
    · obtain ⟨q, hq⟩ := hr₁1 y (fun e => h e.symm)
      exact orphan q hq

/-- Paths of single-fact commits with the invariant enforced at every commit. -/
inductive EnforcedPath : (α → α → Prop) → (α → α → Prop) → Prop where
  | refl (E) : EnforcedPath E E
  | step {E E₁ E₂} : Diff1 (facts E) (facts E₁) → TreeInv E₁ → EnforcedPath E₁ E₂ →
      EnforcedPath E E₂

/-- Every enforced single-fact path from a tree is trivial. -/
theorem enforced_path_trivial {E E' : α → α → Prop} (hE : TreeInv E)
    (hp : EnforcedPath E E') : E' = E := by
  cases hp with
  | refl => rfl
  | step hd h₁ _ => exact absurd h₁ (no_single_fact_step hE hd)

/-- `move(c, p → p')` on the stored child relation. -/
def moveRel (E : α → α → Prop) (c p p' : α) : α → α → Prop :=
  fun u v => (E u v ∧ ¬ (u = p ∧ v = c)) ∨ (u = p' ∧ v = c)

/-- **LT-1.** With the child relation stored extensionally and the tree invariant
enforced at every commit, no sequence of single-fact commits moves `c` from `p` to
a different parent `p'` (identity of `c` is fixed because the node type is fixed). -/
theorem LT1_no_move {E : α → α → Prop} (hE : TreeInv E) {c p p' : α}
    (hpc : E p c) (hne : p ≠ p') : ¬ EnforcedPath E (moveRel E c p p') := by
  intro hp
  have h := enforced_path_trivial hE hp
  have : moveRel E c p p' p c := by rw [h]; exact hpc
  rcases this with ⟨_, hn⟩ | ⟨e, _⟩
  · exact hn ⟨rfl, rfl⟩
  · exact hne e

/-! ### The hypotheses of LT-1 are satisfiable: a concrete valid move -/

/-- Root `0` with children `1`, `2`; node `3` under `1`. -/
def ex : Fin 4 → Fin 4 → Prop := fun u v => (u.val, v.val) ∈ [(0, 1), (0, 2), (1, 3)]

instance : DecidableRel (ex) := fun u v => inferInstanceAs (Decidable ((u.val, v.val) ∈ _))

def rk (x : Fin 4) : Nat := if x.val = 0 then 0 else if x.val = 3 then 2 else 1

theorem ex_tree : TreeInv ex :=
  ⟨⟨0, by decide, by decide⟩, by decide, ⟨rk, by decide⟩⟩

theorem ex_moved_tree : TreeInv (moveRel ex 3 1 2) := by
  refine ⟨⟨0, ?_, ?_⟩, ?_, ⟨rk, ?_⟩⟩ <;> unfold moveRel <;> decide

/-- A valid move (both endpoints are trees) that no enforced single-fact path realises. -/
theorem LT1_instance : TreeInv ex ∧ TreeInv (moveRel ex 3 1 2) ∧
    ¬ EnforcedPath ex (moveRel ex 3 1 2) :=
  ⟨ex_tree, ex_moved_tree, LT1_no_move ex_tree (by decide) (by decide)⟩

/-! ## Part 2: the versioned encoding realises the move with single-fact commits -/

/-- Raw state: versioned parent facts `PA(c, p, v)`. -/
abbrev Raw (α : Type) := α × α × Nat → Prop

/-- Derived child relation: `p` is the parent of `c` iff `PA(c, p, v)` holds for the
largest version `v` among `c`'s facts. -/
def derived (S : Raw α) : α → α → Prop :=
  fun p c => ∃ v, S (c, p, v) ∧ ∀ p' v', S (c, p', v') → v' ≤ v

/-- Enforced invariant on raw states: the derived view is a tree, and versions are
unique per node (FD `(c, v) → p`). -/
def RawInv (S : Raw α) : Prop :=
  TreeInv (derived S) ∧ ∀ c p p' v, S (c, p, v) → S (c, p', v) → p = p'

def encode (E : α → α → Prop) : Raw α := fun x => E x.2.1 x.1 ∧ x.2.2 = 0

omit [DecidableEq α] in
theorem TreeInv_congr {E E' : α → α → Prop} (h : ∀ u v, E u v ↔ E' u v) :
    TreeInv E → TreeInv E' := by
  rintro ⟨⟨r, h0, h1⟩, hu, ⟨rk, hrk⟩⟩
  refine ⟨⟨r, fun q hq => h0 q ((h q r).2 hq), fun x hx => ?_⟩,
    fun q q' x a b => hu q q' x ((h _ _).2 a) ((h _ _).2 b),
    ⟨rk, fun q x hq => hrk q x ((h _ _).2 hq)⟩⟩
  obtain ⟨q, hq⟩ := h1 x hx
  exact ⟨q, (h _ _).1 hq⟩

omit [DecidableEq α] in
theorem derived_encode (E : α → α → Prop) : ∀ u v, derived (encode E) u v ↔ E u v := by
  intro u v
  constructor
  · rintro ⟨_, ⟨h, _⟩, _⟩; exact h
  · intro h
    exact ⟨0, ⟨h, rfl⟩, fun _ _ ⟨_, e⟩ => Nat.le_of_eq e⟩

section Move
variable (E : α → α → Prop) (c p p' : α)

/-- Commit 1: insert the single fact `PA(c, p', 1)`. -/
def raw1 : Raw α := fun x => encode E x ∨ x = (c, p', 1)

/-- Commit 2: delete the single fact `PA(c, p, 0)`. -/
def raw2 : Raw α := fun x => raw1 E c p' x ∧ x ≠ (c, p, 0)

variable {E c p p'}

theorem derived_raw1 (hu : ∀ q q' x, E q x → E q' x → q = q') (hpc : E p c) :
    ∀ u w, derived (raw1 E c p') u w ↔ moveRel E c p p' u w := by
  intro u w
  simp only [derived, raw1, encode, moveRel, Prod.mk.injEq]
  by_cases hw : w = c
  · subst hw
    constructor
    · rintro ⟨v, (⟨_, rfl⟩ | ⟨_, rfl, rfl⟩), hmax⟩
      · have := hmax p' 1 (Or.inr ⟨rfl, rfl, rfl⟩); omega
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨h, hn⟩ | ⟨rfl, _⟩)
      · exact absurd ⟨hu u p w h hpc, rfl⟩ hn
      · refine ⟨1, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
        rintro q v' (⟨_, rfl⟩ | ⟨_, _, rfl⟩) <;> omega
  · constructor
    · rintro ⟨v, (⟨h, _⟩ | ⟨e, _⟩), _⟩
      · exact Or.inl ⟨h, fun ⟨_, e⟩ => hw e⟩
      · exact absurd e hw
    · rintro (⟨h, _⟩ | ⟨_, e⟩)
      · refine ⟨0, Or.inl ⟨h, rfl⟩, ?_⟩
        rintro q v' (⟨_, rfl⟩ | ⟨e, _⟩)
        · exact Nat.le_refl 0
        · exact absurd e hw
      · exact absurd e hw

theorem derived_raw2 (hu : ∀ q q' x, E q x → E q' x → q = q') (hpc : E p c) :
    ∀ u w, derived (raw2 E c p p') u w ↔ moveRel E c p p' u w := by
  intro u w
  simp only [derived, raw2, raw1, encode, moveRel, ne_eq, Prod.mk.injEq]
  by_cases hw : w = c
  · subst hw
    constructor
    · rintro ⟨v, ⟨(⟨h, rfl⟩ | ⟨_, rfl, rfl⟩), hn⟩, _⟩
      · exact absurd ⟨rfl, hu u p w h hpc, rfl⟩ hn
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨h, hn⟩ | ⟨rfl, _⟩)
      · exact absurd ⟨hu u p w h hpc, rfl⟩ hn
      · refine ⟨1, ⟨Or.inr ⟨rfl, rfl, rfl⟩, fun ⟨_, _, e⟩ => by omega⟩, ?_⟩
        rintro q v' ⟨(⟨_, rfl⟩ | ⟨_, _, rfl⟩), _⟩ <;> omega
  · constructor
    · rintro ⟨v, ⟨(⟨h, _⟩ | ⟨e, _⟩), _⟩, _⟩
      · exact Or.inl ⟨h, fun ⟨_, e⟩ => hw e⟩
      · exact absurd e hw
    · rintro (⟨h, _⟩ | ⟨_, e⟩)
      · refine ⟨0, ⟨Or.inl ⟨h, rfl⟩, fun ⟨e, _⟩ => hw e⟩, ?_⟩
        rintro q v' ⟨(⟨_, rfl⟩ | ⟨e, _⟩), _⟩
        · exact Nat.le_refl 0
        · exact absurd e hw
      · exact absurd e hw

/-- **Theorem (versioned move).** If `E` and the moved relation are trees and
`E p c`, then the raw states `encode E → raw1 → raw2` form a path of two
single-fact commits, each satisfying the enforced invariant `RawInv`; the derived
tree is `E` at the start and the moved tree at both later states (readers of the
view see one atomic switch); and `c` is the same node throughout. -/
theorem versioned_move (hE : TreeInv E) (hE' : TreeInv (moveRel E c p p')) (hpc : E p c) :
    RawInv (encode E) ∧ RawInv (raw1 E c p') ∧ RawInv (raw2 E c p p') ∧
    Diff1 (encode E) (raw1 E c p') ∧ Diff1 (raw1 E c p') (raw2 E c p p') ∧
    (∀ u w, derived (encode E) u w ↔ E u w) ∧
    (∀ u w, derived (raw1 E c p') u w ↔ moveRel E c p p' u w) ∧
    (∀ u w, derived (raw2 E c p p') u w ↔ moveRel E c p p' u w) := by
  have hu := hE.2.1
  have d1 := derived_raw1 (p' := p') hu hpc
  have d2 := derived_raw2 (p' := p') hu hpc
  -- version uniqueness
  have fd0 : ∀ x q q' v, encode E (x, q, v) → encode E (x, q', v) → q = q' :=
    fun x q q' v h h' => hu q q' x h.1 h'.1
  have fd1 : ∀ x q q' v, raw1 E c p' (x, q, v) → raw1 E c p' (x, q', v) → q = q' := by
    intro x q q' v h h'
    simp only [raw1, encode, Prod.mk.injEq] at h h'
    rcases h with ⟨h, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases h' with ⟨h', e⟩ | ⟨_, rfl, e⟩
    · exact hu q q' x h h'
    · omega
    · omega
    · rfl
  refine ⟨⟨TreeInv_congr (fun u w => (derived_encode E u w).symm) hE, fd0⟩,
    ⟨TreeInv_congr (fun u w => (d1 u w).symm) hE', fd1⟩,
    ⟨TreeInv_congr (fun u w => (d2 u w).symm) hE',
      fun x q q' v h h' => fd1 x q q' v h.1 h'.1⟩,
    Or.inl ⟨(c, p', 1), fun h => by simp [encode] at h, fun _ => Iff.rfl⟩,
    Or.inr ⟨(c, p, 0), Or.inl ⟨hpc, rfl⟩, fun _ => Iff.rfl⟩,
    derived_encode E, d1, d2⟩

end Move

/-- The concrete move of `LT1_instance` is realised by the versioned encoding. -/
theorem versioned_instance :
    RawInv (encode ex) ∧ RawInv (raw1 ex 3 2) ∧ RawInv (raw2 ex 3 1 2) ∧
    Diff1 (encode ex) (raw1 ex 3 2) ∧ Diff1 (raw1 ex 3 2) (raw2 ex 3 1 2) ∧
    (∀ u w, derived (raw2 ex 3 1 2) u w ↔ moveRel ex 3 1 2 u w) := by
  obtain ⟨a, b, c, d, e, _, _, f⟩ := versioned_move ex_tree ex_moved_tree (p := 1) (by decide)
  exact ⟨a, b, c, d, e, f⟩

end Quintessence.Counterexamples.SingleFact
