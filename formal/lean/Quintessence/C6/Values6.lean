import Quintessence.C5.Values

/-!
# C-6.2 Δ-A1 / FS-1.3: the value algebra Β₆ = Β₅ + `div`, `mod` (phase M6-1)

Status: **Definitions + machine-checked lemmas.** Spec: `foundations/candidates/C-6.2.md` (draft 2)
Δ-A1 (Fix 63; unchanged from draft 1).

* `divV`, `modV` — floor division and `v mod v′ := v − v′·(v div v′)`; `⊥` if the divisor is
  `0`, on `⊥`, and on every non-`Int` operand (`Ident`, `Prin`, `Num`, `Str`, `Bool` included).

Machine-checked here:
* `modV_range_pos`, `modV_range_neg` — `0 ≤ v mod v′ < v′` (`v′ > 0`), `v′ < v mod v′ ≤ 0`
  (`v′ < 0`); `divV_mod_recompose` — `v′·(v div v′) + v mod v′ = v`; `divV_eq_fdiv` — `div`
  is Lean's `Int.fdiv` (floor);
* `divV_natAbs_le`, `modV_natAbs_lt` — Δ-A1's 𝓛2 claim: `|a div b| ≤ |a|` and `|a mod b| < |b|`;
* `build_bot_of_identPrin6`, `ops_ren_invariant6`, `divV_ren`, `modV_ren` — the new operations are
  `⊥` on `Ident`/`Prin` and invariant under every Ident renaming (F-7).

Draft 1's `iser` (Δ-A2) is **not in C-6.2's scope**; its lemmas are kept, unimported, in
`C6/NotInScope/Iser6.lean`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6

open Quintessence.C43 (Val Str addV subV lenV ltV)
open Quintessence.C5 (identPrin)

/-! ## Δ-A1: `div`, `mod` (Fix 63) -/

/-- **`v div v′`**: `⌊v / v′⌋` if both are `Int` and `v′ ≠ 0`; `⊥` otherwise. -/
def divV : Val → Val → Val
  | .int a, .int b => if b = 0 then .bot else .int (Int.fdiv a b)
  | _, _ => .bot

/-- **`v mod v′ := v − v′·(v div v′)`** if both are `Int` and `v′ ≠ 0`; `⊥` otherwise. -/
def modV : Val → Val → Val
  | .int a, .int b => if b = 0 then .bot else .int (a - b * Int.fdiv a b)
  | _, _ => .bot

theorem divV_zero (a : Int) : divV (.int a) (.int 0) = .bot := by simp [divV]
theorem modV_zero (a : Int) : modV (.int a) (.int 0) = .bot := by simp [modV]

theorem divV_eq_fdiv (a b : Int) (hb : b ≠ 0) : divV (.int a) (.int b) = .int (Int.fdiv a b) := by
  simp [divV, hb]

/-- `v′·(v div v′) + v mod v′ = v`. -/
theorem divV_mod_recompose (a b q r : Int) (hq : divV (.int a) (.int b) = .int q)
    (hr : modV (.int a) (.int b) = .int r) : b * q + r = a := by
  by_cases hb : b = 0
  · simp [divV, hb] at hq
  · simp only [divV, modV, hb, if_false, Val.int.injEq] at hq hr
    subst hq hr; omega

theorem fdiv_floor (a b : Int) (hb : b ≠ 0) :
    (0 < b → 0 ≤ a - b * Int.fdiv a b ∧ a - b * Int.fdiv a b < b) ∧
    (b < 0 → b < a - b * Int.fdiv a b ∧ a - b * Int.fdiv a b ≤ 0) := by
  have hdef := @Int.fdiv_eq_ediv a b
  have he := Int.emod_nonneg a hb
  have hl := Int.emod_lt a hb
  have hdm : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  constructor
  · intro hpos
    have : (0 ≤ b ∨ b ∣ a) := Or.inl (by omega)
    rw [if_pos this, Int.sub_zero] at hdef
    rw [hdef]; omega
  · intro hneg
    by_cases hd : b ∣ a
    · rw [if_pos (Or.inr hd), Int.sub_zero] at hdef
      have h0 : a % b = 0 := Int.dvd_iff_emod_eq_zero.1 hd
      rw [hdef]; omega
    · have hn : ¬ (0 ≤ b ∨ b ∣ a) := by omega
      rw [if_neg hn] at hdef
      have h0 : a % b ≠ 0 := fun h => hd (Int.dvd_iff_emod_eq_zero.2 h)
      rw [hdef]
      have : b * (a / b - 1) = b * (a / b) - b := by rw [Int.mul_sub, Int.mul_one]
      omega

/-- `0 ≤ v mod v′ < v′` when `v′ > 0`. -/
theorem modV_range_pos (a b : Int) (hb : 0 < b) :
    ∃ r, modV (.int a) (.int b) = .int r ∧ 0 ≤ r ∧ r < b := by
  have := (fdiv_floor a b (by omega)).1 hb
  exact ⟨_, by simp [modV, show b ≠ 0 by omega], this.1, this.2⟩

/-- `v′ < v mod v′ ≤ 0` when `v′ < 0`. -/
theorem modV_range_neg (a b : Int) (hb : b < 0) :
    ∃ r, modV (.int a) (.int b) = .int r ∧ b < r ∧ r ≤ 0 := by
  have := (fdiv_floor a b (by omega)).2 hb
  exact ⟨_, by simp [modV, show b ≠ 0 by omega], this.1, this.2⟩

/-- Concrete values (Fix 63's examples): `(−1) div 3 = −1`, `(−1) mod 3 = 2`, `7 div (−2) = −4`,
`7 mod (−2) = −1`. -/
theorem div_mod_examples :
    divV (.int (-1)) (.int 3) = .int (-1) ∧ modV (.int (-1)) (.int 3) = .int 2 ∧
    divV (.int 7) (.int (-2)) = .int (-4) ∧ modV (.int 7) (.int (-2)) = .int (-1) := by decide

/-! ## 𝓛2: `|a div b| ≤ |a|`, `|a mod b| < |b|` (Δ-A1 "Effects") -/

theorem mul_sign (x y : Int) : (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧ (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧ (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) := by
  refine ⟨fun hx hy => Int.mul_nonneg hx hy, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_⟩
  · have := Int.mul_nonneg (a := -x) (b := y) (by omega) hy; rw [Int.neg_mul] at this; omega
  · have := Int.mul_nonneg (a := x) (b := -y) hx (by omega); rw [Int.mul_neg] at this; omega
  · have := Int.mul_nonneg (a := -x) (b := -y) (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; omega

theorem divV_natAbs_le (a b q : Int) (h : divV (.int a) (.int b) = .int q) : q.natAbs ≤ a.natAbs := by
  by_cases hb : b = 0
  · simp [divV, hb] at h
  simp only [divV, hb, if_false, Val.int.injEq] at h
  subst h
  have hf := fdiv_floor a b hb
  generalize Int.fdiv a b = q at hf
  have e1 : (b - 1) * q = b * q - q := by rw [Int.sub_mul, Int.one_mul]
  have e2 : (b - 1) * (q + 1) = b * q + b - q - 1 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have e3 : (b + 1) * q = b * q + q := by rw [Int.add_mul, Int.one_mul]
  have e4 : (b + 1) * (q + 1) = b * q + b + q + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  rcases Int.lt_or_gt_of_ne hb with hn | hp
  · have hr := hf.2 hn
    by_cases hq : 0 ≤ q
    · have := (mul_sign (b + 1) q).2.1 (by omega) hq; omega
    · have := (mul_sign (b + 1) (q + 1)).2.2.2 (by omega) (by omega); omega
  · have hr := hf.1 hp
    by_cases hq : 0 ≤ q
    · have := (mul_sign (b - 1) q).1 (by omega) hq; omega
    · have := (mul_sign (b - 1) (q + 1)).2.2.1 (by omega) (by omega); omega

theorem modV_natAbs_lt (a b r : Int) (h : modV (.int a) (.int b) = .int r) : r.natAbs < b.natAbs := by
  by_cases hb : b = 0
  · simp [modV, hb] at h
  rcases Int.lt_or_gt_of_ne hb with hn | hp
  · obtain ⟨r', h', h1, h2⟩ := modV_range_neg a b hn
    rw [h] at h'; cases h'; omega
  · obtain ⟨r', h', h1, h2⟩ := modV_range_pos a b hp
    rw [h] at h'; cases h'; omega

/-! ## F-7: only `=` reads an Ident or a Prin -/

theorem build_bot_of_identPrin6 (v w : Val) (h : identPrin v = true) :
    divV v w = .bot ∧ divV w v = .bot ∧ modV v w = .bot ∧ modV w v = .bot := by
  cases v <;> simp [identPrin] at h <;> cases w <;> simp [divV, modV]

theorem ops_ren_invariant6 (π : Nat → Nat) (a b : Val) :
    divV (a.ren π) (b.ren π) = divV a b ∧ modV (a.ren π) (b.ren π) = modV a b := by
  cases a <;> cases b <;> simp [Val.ren, divV, modV]

theorem divV_ren (π : Nat → Nat) (a b : Val) : divV (a.ren π) (b.ren π) = (divV a b).ren π := by
  cases a <;> cases b <;> simp [Val.ren, divV] <;> split <;> rfl
theorem modV_ren (π : Nat → Nat) (a b : Val) : modV (a.ren π) (b.ren π) = (modV a b).ren π := by
  cases a <;> cases b <;> simp [Val.ren, modV] <;> split <;> rfl

end Quintessence.C6
