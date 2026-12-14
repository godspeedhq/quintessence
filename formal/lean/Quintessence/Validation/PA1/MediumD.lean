import Quintessence.Persistence.Device

/-!
# Stage D round 2: the challenge medium model D is the spec's FA-2 crash model (block granularity)

Status: **Machine-checked** (no `sorry`, `admit`, `axiom` or `native_decide`). Used by
`validation/results/round2/P-A1.md`, `P-A2.md`, `P-A3.md`. Adds nothing to the frozen core.

Challenge set v2 §0.1 (model D): at a crash, every address independently holds either its content at
the start of the epoch or the value of ANY ONE write to it issued in the epoch (not necessarily the
last). With the persistence model's `Dev` (`dur` = image at the last completed barrier, `pend` = the
epoch's writes), that is `DCrash d p img := ∀ a, img a = d a ∨ (a, img a) ∈ p`.

`D_iff_crashSubset`: `DCrash d p img ↔ ∃ s ⊆ p, img = applyW d s`, i.e. D's crash relation **is**
the reorder crash relation of FA-2 (`reorderCrash`, failure model `fmReorder`), and `barrier()` with
D's semantics is `HonestFlush` (FA-1). So every theorem proved for a `Correct (fmReorder _) M`
backend holds under D **at block granularity**. Tearing (D_T, `S > 1`) is NOT covered: FA-2 has no
torn blocks; with the challenge's declared assumption SA it is covered only if every backend block is
one sector (see the result files, §persistence).
-/

set_option linter.unusedSectionVars false

namespace Quintessence.Validation.PA1

open Quintessence.Persistence

variable {V : Type} [DecidableEq V]

/-- Model D's crash relation for one epoch. -/
def DCrash (d : Img V) (p : List (Nat × V)) (img : Img V) : Prop :=
  ∀ a, img a = d a ∨ (a, img a) ∈ p

theorem applyW_cases (d : Img V) (s : List (Nat × V)) (x : Nat) :
    applyW d s x = d x ∨ (x, applyW d s x) ∈ s := by
  induction s generalizing d with
  | nil => exact Or.inl rfl
  | cons w s ih =>
    show applyW (upd d w.1 w.2) s x = d x ∨ (x, applyW (upd d w.1 w.2) s x) ∈ w :: s
    rcases ih (upd d w.1 w.2) with h | h
    · rw [h]
      unfold upd
      by_cases hx : x = w.1
      · subst hx; simp
      · simp [hx]
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem applyW_agree (d f : Img V) (s : List (Nat × V)) (hs : ∀ w ∈ s, f w.1 = w.2) (x : Nat) :
    applyW d s x = if s.any (fun w => decide (w.1 = x)) then f x else d x := by
  induction s generalizing d with
  | nil => simp [applyW]
  | cons w s ih =>
    show applyW (upd d w.1 w.2) s x = _
    rw [ih (upd d w.1 w.2) (fun w' h => hs w' (List.mem_cons_of_mem _ h))]
    have hw := hs w (List.mem_cons_self ..)
    by_cases h1 : s.any (fun w => decide (w.1 = x)) = true
    · simp [h1]
    · by_cases hx : w.1 = x
      · simp [upd, hx, ← hw]
      · have hx' : x ≠ w.1 := fun e => hx e.symm
        simp only [Bool.not_eq_true] at h1
        simp [upd, hx', hx, h1]

/-- **Model D = FA-2's crash relation.** -/
theorem D_iff_crashSubset (d : Img V) (p : List (Nat × V)) (img : Img V) :
    DCrash d p img ↔ ∃ s : List (Nat × V), (∀ w ∈ s, w ∈ p) ∧ img = applyW d s := by
  constructor
  · intro hD
    refine ⟨p.filter (fun w => decide (img w.1 = w.2)), fun w hw => (List.mem_filter.1 hw).1, ?_⟩
    funext x
    rw [applyW_agree d img _ (fun w hw => of_decide_eq_true (List.mem_filter.1 hw).2)]
    split
    · rfl
    · rename_i hn
      rcases hD x with h | h
      · exact h
      · exfalso; apply hn
        exact List.any_eq_true.2 ⟨(x, img x), List.mem_filter.2 ⟨h, by simp⟩, by simp⟩
  · rintro ⟨s, hs, rfl⟩ a
    rcases applyW_cases d s a with h | h
    · exact Or.inl h
    · exact Or.inr (hs _ h)

/-- Hence D is exactly the crash relation of `fmReorder` (FM-R), whose flush is honest. -/
theorem D_is_fmReorder (d : Img V) (p : List (Nat × V)) (img : Img V) :
    DCrash d p img ↔ (fmReorder V).crashes d p img :=
  D_iff_crashSubset d p img

theorem fmReorder_FA1 : HonestFlush (fmReorder V) := fmReorder_honest V
theorem fmReorder_FA2 : CrashSubset (fmReorder V) := fmReorder_subset V

end Quintessence.Validation.PA1
