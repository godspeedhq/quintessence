import Quintessence.Persistence.Device

/-!
# Multi-block state layout helpers (F-010)

An abstract state is a list of pages, stored one page per block at addresses
`addr 0, addr 1, …`. A state of more than one page cannot be written by a
single atomic block write; that is what makes the mechanisms non-trivial.
-/

namespace Quintessence.Persistence

variable {B V : Type}

/-- Writes that store pages `xs` at `addr j, addr (j+1), …`. -/
def writesAt (addr : Nat → Nat) (mk : B → V) (j : Nat) : List B → List (Nat × V)
  | [] => []
  | x :: xs => (addr j, mk x) :: writesAt addr mk (j + 1) xs

/-- Read `n` pages starting at `addr j`; `none` if some block is not a page. -/
def readAt (addr : Nat → Nat) (get : V → Option B) (img : Img V) (j : Nat) :
    Nat → Option (List B)
  | 0 => some []
  | n + 1 =>
    match get (img (addr j)) with
    | some x => (readAt addr get img (j + 1) n).map (x :: ·)
    | none => none

theorem readAt_congr (addr : Nat → Nat) (get : V → Option B) {img img' : Img V}
    (h : ∀ i, img (addr i) = img' (addr i)) :
    ∀ j n, readAt addr get img j n = readAt addr get img' j n := by
  intro j n
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [readAt, h j, ih (j + 1)]

theorem mem_writesAt (addr : Nat → Nat) (mk : B → V) :
    ∀ (xs : List B) (j : Nat) (w : Nat × V), w ∈ writesAt addr mk j xs →
      ∃ i x, j ≤ i ∧ w = (addr i, mk x) := by
  intro xs
  induction xs with
  | nil => intro j w h; simp [writesAt] at h
  | cons x xs ih =>
    intro j w h
    simp only [writesAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, x, Nat.le_refl _, rfl⟩
    · obtain ⟨i, y, hi, rfl⟩ := ih (j + 1) w h
      exact ⟨i, y, by omega, rfl⟩

theorem readAt_writesAt (addr : Nat → Nat) (mk : B → V) (get : V → Option B)
    (hinj : ∀ a b, addr a = addr b → a = b) (hget : ∀ x, get (mk x) = some x) :
    ∀ (xs : List B) (d : Img V) (j : Nat),
      readAt addr get (applyW d (writesAt addr mk j xs)) j xs.length = some xs := by
  intro xs
  induction xs with
  | nil => intro d j; rfl
  | cons x xs ih =>
    intro d j
    simp only [writesAt, applyW, List.length_cons, readAt]
    have hval : applyW (upd d (addr j) (mk x)) (writesAt addr mk (j + 1) xs) (addr j) = mk x := by
      rw [applyW_other]
      · exact upd_same _ _ _
      · intro w hw
        obtain ⟨i, y, hi, rfl⟩ := mem_writesAt addr mk xs (j + 1) w hw
        intro e; have := hinj _ _ e; omega
    rw [hval, hget, ih]
    rfl

theorem readAt_length (addr : Nat → Nat) (get : V → Option B) (img : Img V) :
    ∀ (n j : Nat) (xs : List B), readAt addr get img j n = some xs → xs.length = n := by
  intro n
  induction n with
  | zero => intro j xs h; simp [readAt] at h; subst h; rfl
  | succ n ih =>
    intro j xs h
    simp only [readAt] at h
    split at h
    · cases e : readAt addr get img (j + 1) n with
      | none => rw [e] at h; simp at h
      | some ys =>
        rw [e] at h; simp at h; subst h
        simp [ih (j + 1) ys e]
    · simp at h

/-- Writes all of whose addresses avoid `P` leave every `P`-address unchanged. -/
theorem applyW_avoid (d : Img V) (s : List (Nat × V)) (P : Nat → Prop)
    (h : ∀ w ∈ s, ¬ P w.1) (x : Nat) (hx : P x) : applyW d s x = d x :=
  applyW_other d s x (fun w hw e => h w hw (e ▸ hx))

end Quintessence.Persistence
