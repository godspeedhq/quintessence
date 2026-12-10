/-!
# Generic list lemmas for Model-C4.2

Status: **Machine-checked** helpers. Model-C4.2 stores the finite *sets* of
FS″ (facts, rows, label payloads) as lists (accepted encoding F4/F19). Every
statement about sets is made through `SetEq` (same members), `dedup`, and
sums over duplicate-free lists, so that the lemmas here are the only place where
list order and multiplicity are handled.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C42

/-- Remove duplicates (keeps the last occurrence). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

/-- Two lists denote the same finite set. -/
def SetEq {α : Type} (l1 l2 : List α) : Prop := ∀ x, x ∈ l1 ↔ x ∈ l2

/-- `Σ_{a ∈ l} F a` (over a list; over a set when `l` is duplicate-free). -/
def sumL {α : Type} (l : List α) (F : α → Nat) : Nat := (l.map F).sum

/-- Pointwise relation of two lists (core Lean has no `Forall₂`). -/
inductive LRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : LRel R [] []
  | cons {a b l1 l2} : R a b → LRel R l1 l2 → LRel R (a :: l1) (b :: l2)

section
variable {α β : Type}

theorem SetEq.refl (l : List α) : SetEq l l := fun _ => Iff.rfl
theorem SetEq.symm {l1 l2 : List α} (h : SetEq l1 l2) : SetEq l2 l1 := fun x => (h x).symm
theorem SetEq.trans {l1 l2 l3 : List α} (h1 : SetEq l1 l2) (h2 : SetEq l2 l3) : SetEq l1 l3 :=
  fun x => (h1 x).trans (h2 x)
theorem SetEq.of_perm {l1 l2 : List α} (h : l1.Perm l2) : SetEq l1 l2 := fun _ => h.mem_iff

theorem SetEq.append {a1 a2 b1 b2 : List α} (ha : SetEq a1 a2) (hb : SetEq b1 b2) :
    SetEq (a1 ++ b1) (a2 ++ b2) := by
  intro x; simp only [List.mem_append, ha x, hb x]

theorem SetEq.map {l1 l2 : List α} (f : α → β) (h : SetEq l1 l2) : SetEq (l1.map f) (l2.map f) := by
  intro x; simp only [List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, (h a).1 ha, he⟩, fun ⟨a, ha, he⟩ => ⟨a, (h a).2 ha, he⟩⟩

theorem SetEq.filter {l1 l2 : List α} (p : α → Bool) (h : SetEq l1 l2) :
    SetEq (l1.filter p) (l2.filter p) := by
  intro x; simp only [List.mem_filter, h x]

theorem SetEq.flatMap {l1 l2 : List α} (f : α → List β) (h : SetEq l1 l2) :
    SetEq (l1.flatMap f) (l2.flatMap f) := by
  intro x; simp only [List.mem_flatMap]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, (h a).1 ha, he⟩, fun ⟨a, ha, he⟩ => ⟨a, (h a).2 ha, he⟩⟩

theorem SetEq.filterMap {l1 l2 : List α} (f : α → Option β) (h : SetEq l1 l2) :
    SetEq (l1.filterMap f) (l2.filterMap f) := by
  intro x; simp only [List.mem_filterMap]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, (h a).1 ha, he⟩, fun ⟨a, ha, he⟩ => ⟨a, (h a).2 ha, he⟩⟩

theorem SetEq.any {l1 l2 : List α} (h : SetEq l1 l2) (q : α → Bool) : l1.any q = l2.any q := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hq⟩ => ⟨x, (h x).1 hx, hq⟩, fun ⟨x, hx, hq⟩ => ⟨x, (h x).2 hx, hq⟩⟩

theorem SetEq.all {l1 l2 : List α} (h : SetEq l1 l2) (q : α → Bool) : l1.all q = l2.all q := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  exact ⟨fun hh x hx => hh x ((h x).2 hx), fun hh x hx => hh x ((h x).1 hx)⟩

theorem SetEq.nil_iff {l1 l2 : List α} (h : SetEq l1 l2) : l1 = [] ↔ l2 = [] := by
  constructor
  · intro e; subst e; exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (h x).2 hx
  · intro e; subst e; exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (h x).1 hx

@[simp] theorem dedup_nil [DecidableEq α] : dedup ([] : List α) = [] := rfl

theorem mem_dedup [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: l => by
    unfold dedup
    split
    · rename_i h; rw [mem_dedup]; constructor
      · intro h'; exact List.mem_cons_of_mem _ h'
      · intro h'; rcases List.mem_cons.1 h' with rfl | h'; exact h; exact h'
    · simp [mem_dedup]

theorem nodup_dedup [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => by simp [dedup]
  | b :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · rename_i h
      exact List.nodup_cons.2 ⟨fun h' => h (mem_dedup.1 h'), nodup_dedup l⟩

theorem dedup_seteq [DecidableEq α] (l : List α) : SetEq (dedup l) l := fun _ => mem_dedup

theorem dedup_eq_nil [DecidableEq α] {l : List α} : dedup l = [] ↔ l = [] := by
  constructor
  · intro h; apply List.eq_nil_iff_forall_not_mem.2; intro a ha
    have := mem_dedup.2 ha; rw [h] at this; simp at this
  · intro h; subst h; rfl

theorem dedup_perm [DecidableEq α] {l1 l2 : List α} (h : SetEq l1 l2) :
    (dedup l1).Perm (dedup l2) := by
  apply (List.perm_ext_iff_of_nodup (nodup_dedup _) (nodup_dedup _)).2
  intro x; rw [mem_dedup, mem_dedup]; exact h x

theorem mem_map_inj {f : α → β} (hf : ∀ a b, f a = f b → a = b) {a : α} {l : List α} :
    f a ∈ l.map f ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.1 h
    rw [hf _ _ he] at hb; exact hb
  · exact List.mem_map_of_mem

theorem dedup_map [DecidableEq α] [DecidableEq β] {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, dedup (l.map f) = (dedup l).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hm : (f a ∈ l.map f) ↔ a ∈ l := mem_map_inj hf
    by_cases h : a ∈ l
    · simp only [List.map_cons, dedup, hm, h, ite_true, ih]
    · simp only [List.map_cons, dedup, hm, h, ite_false, ih, List.map_cons]

/-- Set equality with a mapped list gives a permutation of the deduplicated lists. -/
theorem dedup_perm_map [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) {l' : List β} {l : List α} (h : SetEq l' (l.map f)) :
    (dedup l').Perm ((dedup l).map f) := by
  rw [← dedup_map hf]; exact dedup_perm h

theorem card_seteq_map [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) {l' : List β} {l : List α} (h : SetEq l' (l.map f)) :
    (dedup l').length = (dedup l).length := by
  rw [(dedup_perm_map hf h).length_eq, List.length_map]

theorem card_filter_seteq_map [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) {l' : List β} {l : List α} (h : SetEq l' (l.map f))
    (p' : β → Bool) (p : α → Bool) (hp : ∀ a, p' (f a) = p a) :
    ((dedup l').filter p').length = ((dedup l).filter p).length := by
  have := ((dedup_perm_map hf h).filter p').length_eq
  rw [this, List.filter_map, List.length_map]
  congr 2; funext a; exact hp a

theorem sumL_nil (F : α → Nat) : sumL [] F = 0 := rfl
theorem sumL_cons (a : α) (l : List α) (F : α → Nat) : sumL (a :: l) F = F a + sumL l F := by
  simp [sumL]
theorem sumL_append (l1 l2 : List α) (F : α → Nat) : sumL (l1 ++ l2) F = sumL l1 F + sumL l2 F := by
  simp [sumL, List.sum_append]
theorem sumL_map (l : List α) (g : α → β) (F : β → Nat) : sumL (l.map g) F = sumL l (F ∘ g) := by
  simp [sumL, List.map_map]
theorem sumL_perm {l1 l2 : List α} (h : l1.Perm l2) (F : α → Nat) : sumL l1 F = sumL l2 F :=
  (h.map F).sum_nat
theorem sumL_congr {l : List α} {F G : α → Nat} (h : ∀ a ∈ l, F a = G a) : sumL l F = sumL l G := by
  unfold sumL; congr 1; exact List.map_congr_left h
theorem sumL_flatMap (l : List α) (g : α → List β) (F : β → Nat) :
    sumL (l.flatMap g) F = sumL l (fun a => sumL (g a) F) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, sumL_append, sumL_cons, ih]
theorem sumL_add (l : List α) (F G : α → Nat) : sumL l (fun a => F a + G a) = sumL l F + sumL l G := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons, ih]; omega
theorem sumL_const_mul (l : List α) (c : Nat) (F : α → Nat) :
    sumL l (fun a => c * F a) = c * sumL l F := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => simp only [sumL_cons, ih, Nat.mul_add]

/-- Sum over a list permuted onto a mapped list. -/
theorem sumL_perm_map {l' : List β} {l : List α} {f : α → β} (h : l'.Perm (l.map f))
    (F' : β → Nat) (F : α → Nat) (hF : ∀ a ∈ l, F' (f a) = F a) : sumL l' F' = sumL l F := by
  rw [sumL_perm h, sumL_map]; exact sumL_congr hF

/-- `(∀ a, g a ~ g' a) → l.flatMap g ~ l.flatMap g'`. -/
theorem perm_flatMap_left {l : List α} {g g' : α → List β} (h : ∀ a ∈ l, (g a).Perm (g' a)) :
    (l.flatMap g).Perm (l.flatMap g') := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem LRel.length {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : LRel R l1 l2) :
    l1.length = l2.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem LRel.getLastD {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : LRel R l1 l2)
    {d1 : α} {d2 : β} (hd : R d1 d2) : R (l1.getLastD d1) (l2.getLastD d2) := by
  induction h generalizing d1 d2 with
  | nil => exact hd
  | @cons a b l1 l2 hab _ ih =>
    cases l1 with
    | nil =>
      cases l2 with
      | nil => exact hab
      | cons _ _ => rename_i hl; cases hl
    | cons c l1 =>
      cases l2 with
      | nil => rename_i hl; cases hl
      | cons d l2 =>
        have h2 := ih hab
        simp only [List.getLastD_cons] at h2 ⊢
        exact h2

theorem LRel.mem {R : α → β → Prop} {l1 : List α} {l2 : List β} (h : LRel R l1 l2) :
    (∀ a ∈ l1, ∃ b ∈ l2, R a b) ∧ (∀ b ∈ l2, ∃ a ∈ l1, R a b) := by
  induction h with
  | nil => simp
  | @cons a b l1 l2 hab _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, by simp, hab⟩
      · obtain ⟨b', hb', hr⟩ := ih.1 x hx; exact ⟨b', List.mem_cons_of_mem _ hb', hr⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, by simp, hab⟩
      · obtain ⟨a', ha', hr⟩ := ih.2 y hy; exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- A list that is set-equal to a singleton after deduplication. -/
theorem dedup_singleton_congr [DecidableEq α] {l1 l2 : List α} (h : SetEq l1 l2) (x : α) :
    dedup l1 = [x] ↔ dedup l2 = [x] := by
  have p := dedup_perm h
  constructor
  · intro e; rw [e] at p; exact List.perm_singleton.1 p.symm
  · intro e; rw [e] at p; exact List.perm_singleton.1 p

end

/-- `uniq? l`: the unique element of `l` (as a set), or `none` if there are zero
or several. This is FS-2.4's "unique-or-undefined" reading. -/
def uniq? {α : Type} [DecidableEq α] (l : List α) : Option α :=
  match dedup l with
  | [x] => some x
  | _ => none

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem uniq?_congr {l1 l2 : List α} (h : SetEq l1 l2) : uniq? l1 = uniq? l2 := by
  have p := dedup_perm h
  unfold uniq?
  cases e1 : dedup l1 with
  | nil =>
    rw [e1] at p
    have : dedup l2 = [] := List.Perm.nil_eq p |>.symm
    rw [this]
  | cons a t =>
    cases t with
    | nil =>
      rw [e1] at p
      have : dedup l2 = [a] := List.perm_singleton.1 p.symm
      rw [this]
    | cons b t =>
      rw [e1] at p
      have hl := p.length_eq
      cases e2 : dedup l2 with
      | nil => rfl
      | cons c t2 =>
        cases t2 with
        | nil => rw [e2] at hl; simp at hl
        | cons d t2 => rfl

theorem uniq?_map {f : α → β} (hf : ∀ a b, f a = f b → a = b) (l : List α) :
    uniq? (l.map f) = (uniq? l).map f := by
  unfold uniq?
  rw [dedup_map hf]
  cases dedup l with
  | nil => rfl
  | cons a t => cases t <;> rfl

theorem uniq?_mem {l : List α} {x : α} (h : uniq? l = some x) : x ∈ l := by
  unfold uniq? at h
  split at h
  · rename_i y hy; cases h; exact mem_dedup.1 (by rw [hy]; simp)
  · cases h

theorem uniq?_of_unique {l : List α} {x : α} (hx : x ∈ l) (hu : ∀ y ∈ l, y = x) :
    uniq? l = some x := by
  have : SetEq l [x] := by
    intro y; constructor
    · intro hy; rw [hu y hy]; simp
    · intro hy; simp at hy; rw [hy]; exact hx
  rw [uniq?_congr this]; rfl

theorem uniq?_some_unique {l : List α} {x : α} (h : uniq? l = some x) : ∀ y ∈ l, y = x := by
  unfold uniq? at h
  split at h
  · rename_i z hz; cases h
    intro y hy
    have : y ∈ dedup l := mem_dedup.2 hy
    rw [hz] at this; simpa using this
  · cases h

end

end Quintessence.C42
