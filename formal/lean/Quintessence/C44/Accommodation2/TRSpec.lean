import Quintessence.C44.Accommodation2.TRDefs

/-!
# `S_TR`: FS-13 obligations proved so far (F-015)

Status: **Machine-checked**: `STR_total` (FS-13 totality), `STR_detFail` (FS-13 deterministic failure: the §3.4
failure labels are checked in priority order, so the failure cases of `trOps` are
mutually exclusive and exclusive with success).
-/

set_option linter.unusedVariables false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-- **FS-13 Deterministic failure for `S_TR`.** -/
theorem STR_detFail : STR.detFail := by
  intro s o arg ℓ out h1 h2
  cases o with
  | insertChild =>
    obtain ⟨p, i, l, rfl, h1⟩ := h1
    obtain ⟨p', i', l', he, h2⟩ := h2
    simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, Val.str.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases h1 with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨_, _, _, _, _, e1, _⟩
    · cases e1
      rcases h2 with ⟨_, rfl⟩ | ⟨a2, _⟩ | ⟨a2, _⟩
      · rfl
      · exact absurd a2 a1
      · exact absurd a2 a1
    · cases e1
      rcases h2 with ⟨a2, _⟩ | ⟨_, _, rfl⟩ | ⟨_, b2, _⟩
      · exact absurd a1 a2
      · rfl
      · exact absurd b1 b2
    · cases e1
  | deleteLeaf =>
    obtain ⟨x, rfl, h1⟩ := h1
    obtain ⟨x', he, h2⟩ := h2
    simp only [List.cons.injEq, Val.id.injEq, and_true] at he
    subst he
    rcases h1 with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, c1, e1⟩ | ⟨_, _, _, _, e1, _⟩
    · cases e1
      rcases h2 with ⟨_, rfl⟩ | ⟨a2, _⟩ | ⟨a2, _⟩ | ⟨a2, _⟩
      · rfl
      all_goals exact absurd a2 a1
    · cases e1
      rcases h2 with ⟨a2, _⟩ | ⟨_, _, rfl⟩ | ⟨_, b2, _⟩ | ⟨_, b2, _⟩
      · exact absurd a1 a2
      · rfl
      all_goals exact absurd b1 b2
    · cases e1
      rcases h2 with ⟨a2, _⟩ | ⟨_, b2, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, c2, _⟩
      · exact absurd a1 a2
      · exact absurd b2 b1
      · rfl
      · omega
    · cases e1
  | move =>
    obtain ⟨x, p, i, rfl, h1⟩ := h1
    obtain ⟨x', p', i', he, h2⟩ := h2
    simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases h1 with ⟨a1, e1⟩ | ⟨a1, a1', b1, e1⟩ | ⟨a1, a1', b1, c1, e1⟩ | ⟨a1, a1', b1, c1, d1, e1⟩ |
        ⟨_, _, _, _, _, _, e1, _⟩
    · cases e1
      rcases h2 with ⟨_, rfl⟩ | ⟨a2, a2', _⟩ | ⟨a2, a2', _⟩ | ⟨a2, a2', _⟩ | ⟨a2, a2', _⟩
      · rfl
      all_goals exact absurd ⟨a2, a2'⟩ a1
    · cases e1
      rcases h2 with ⟨a2, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, b2, _⟩ | ⟨_, _, b2, _⟩ | ⟨_, _, b2, _⟩
      · exact absurd ⟨a1, a1'⟩ a2
      · rfl
      all_goals exact absurd b1 b2
    · cases e1
      rcases h2 with ⟨a2, _⟩ | ⟨_, _, b2, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, c2, _⟩ | ⟨_, _, _, c2, _⟩
      · exact absurd ⟨a1, a1'⟩ a2
      · exact absurd b2 b1
      · rfl
      all_goals exact absurd c1 c2
    · cases e1
      rcases h2 with ⟨a2, _⟩ | ⟨_, _, b2, _⟩ | ⟨_, _, _, c2, _⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, d2, _⟩
      · exact absurd ⟨a1, a1'⟩ a2
      · exact absurd b2 b1
      · exact absurd c2 c1
      · rfl
      · exact absurd d1 d2
    · cases e1

theorem trSm1 {s : Srt} {args : List Val} (h : sortsMatch [s] args = true) : ∃ a, args = [a] ∧ a.srt? = some s := by
  match args, h with
  | [a], h => exact ⟨a, rfl, by simpa [sortsMatch] using h⟩
  | [], h => simp [sortsMatch] at h
  | _ :: _ :: _, h => simp [sortsMatch] at h

theorem trSm3 {s1 s2 s3 : Srt} {args : List Val} (h : sortsMatch [s1, s2, s3] args = true) :
    ∃ a b c, args = [a, b, c] ∧ a.srt? = some s1 ∧ b.srt? = some s2 ∧ c.srt? = some s3 := by
  match args, h with
  | [a, b, c], h => simp [sortsMatch] at h; exact ⟨a, b, c, rfl, h.1, h.2.1, h.2.2⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | [_, _], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem trSrtId {v : Val} (h : v.srt? = some .ident) : ∃ i, v = .id i := by
  cases v <;> simp [Val.srt?] at h ⊢
theorem trSrtInt {v : Val} (h : v.srt? = some .int) : ∃ z, v = .int z := by
  cases v <;> simp [Val.srt?] at h ⊢
theorem trSrtStr {v : Val} (h : v.srt? = some .str) : ∃ z, v = .str z := by
  cases v <;> simp [Val.srt?] at h ⊢

/-- A fresh Ident: larger than every member. -/
theorem fresh_not_mem (l : List Nat) : l.foldr max 0 + 1 ∉ l := by
  have : ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro x hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  intro h; have := this _ h; omega

/-- **FS-13 Totality for `S_TR`** (every `(s, arg)` with `arg ∈ Arg_o` has an outcome;
`Σ_S` membership is not even needed). -/
theorem STR_total : STR.total := by
  classical
  intro s _ o arg hsort
  cases o with
  | insertChild =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := trSm3 hsort
    obtain ⟨p, rfl⟩ := trSrtId ha
    obtain ⟨i, rfl⟩ := trSrtInt hb
    obtain ⟨l, rfl⟩ := trSrtStr hc
    by_cases hn : p ∈ entsTR s
    · by_cases hb : i < 0 ∨ (degS (s CHILD) p : Int) < i
      · exact ⟨_, p, i, l, rfl, Or.inr (Or.inl ⟨hn, hb, rfl⟩)⟩
      · exact ⟨_, p, i, l, rfl, Or.inr (Or.inr ⟨hn, hb, _, _, fresh_not_mem _, rfl, SEq.refl _⟩)⟩
    · exact ⟨_, p, i, l, rfl, Or.inl ⟨hn, rfl⟩⟩
  | deleteLeaf =>
    obtain ⟨a, rfl, ha⟩ := trSm1 hsort
    obtain ⟨x, rfl⟩ := trSrtId ha
    by_cases hn : x ∈ entsTR s
    · by_cases hr : [Val.id x] ∈ s ROOT
      · exact ⟨_, x, rfl, Or.inr (Or.inl ⟨hn, hr, rfl⟩)⟩
      · by_cases hd : 0 < degS (s CHILD) x
        · exact ⟨_, x, rfl, Or.inr (Or.inr (Or.inl ⟨hn, hr, hd, rfl⟩))⟩
        · exact ⟨_, x, rfl, Or.inr (Or.inr (Or.inr ⟨hn, hr, by omega, _, rfl, SEq.refl _⟩))⟩
    · exact ⟨_, x, rfl, Or.inl ⟨hn, rfl⟩⟩
  | move =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := trSm3 hsort
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨p, rfl⟩ := trSrtId hb
    obtain ⟨i, rfl⟩ := trSrtInt hc
    by_cases hn : x ∈ entsTR s ∧ p ∈ entsTR s
    · by_cases hr : [Val.id x] ∈ s ROOT
      · exact ⟨_, x, p, i, rfl, Or.inr (Or.inl ⟨hn.1, hn.2, hr, rfl⟩)⟩
      · by_cases hc : p = x ∨ AncR (s CHILD) p x
        · exact ⟨_, x, p, i, rfl, Or.inr (Or.inr (Or.inl ⟨hn.1, hn.2, hr, hc, rfl⟩))⟩
        · by_cases hb : i < 0 ∨ (degS (detachL (s CHILD) x) p : Int) < i
          · exact ⟨_, x, p, i, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hn.1, hn.2, hr, hc, hb, rfl⟩)))⟩
          · exact ⟨_, x, p, i, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨hn.1, hn.2, hr, hc, hb, _, rfl, SEq.refl _⟩)))⟩
    · exact ⟨_, x, p, i, rfl, Or.inl ⟨hn, rfl⟩⟩

end Quintessence.C44.AccTR
