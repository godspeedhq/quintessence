import Quintessence.Spec

/-!
# Stage-01 LT-2: state invariants cannot enforce transition constraints

Status: **Machine-checked** (Confirmed; trivial, as stage-01 says).

Informal claim (`research/stages/stage-01-reduction.md` §2.15): "Take the
specification 'Int register, may only increase'. The states `{v=1}` and `{v=2}`
are both valid. Any set of state invariants that admits the transition 1→2 also
admits 2→1, because admission depends only on the target state. Fails
**Rq-TRANS**." LT-2: `∃ (S : Spec) (T : S.State → S.State → Prop),
¬ ∃ I : S.State → Prop, ∀ s s', S.inv s → (I s' ↔ T s s')`.

`stateOnly_admits_reverse` is the content: an admission rule that reads only the
post-state (C-D2 guards mentioning only `post`; C-D1 invariants) and admits every
increasing transition also admits the decreasing transition `2 → 1`. (Minor
correction to the informal text: admitting `1 → 2` alone constrains only `I 2`;
what forces `2 → 1` is admitting some transition *into* `1`, e.g. `0 → 1`.)
-/

namespace Quintessence.Counterexamples.LT2

/-- A natural-number register: `set v` always succeeds. -/
def register : Spec where
  State := Nat
  Op := Nat
  Obs := Unit
  Out := Nat
  init := 0
  step _ v := some v
  observe s _ := s
  inv _ := True

/-- The transition constraint "may only increase". -/
def increasing : register.State → register.State → Prop := fun (s s' : Nat) => s ≤ s'

/-- Post-state-only admission that accepts every increasing transition accepts
`2 → 1`. -/
theorem stateOnly_admits_reverse (I : Nat → Prop) (h : ∀ s s' : Nat, s ≤ s' → I s') :
    I 1 ∧ ¬ (2 : Nat) ≤ 1 := ⟨h 0 1 (by decide), by decide⟩

/-- **LT-2.** No state predicate `I` makes "admit `s → s'` iff `I s'`" coincide
with the transition constraint `increasing` on valid states. -/
theorem LT2 : ∃ (S : Spec) (T : S.State → S.State → Prop),
    ¬ ∃ I : S.State → Prop, ∀ s s', S.inv s → (I s' ↔ T s s') := by
  refine ⟨register, increasing, ?_⟩
  rintro ⟨I, hI⟩
  have h1 : I (1 : Nat) := (hI (0 : Nat) (1 : Nat) trivial).2 (show (0 : Nat) ≤ 1 by decide)
  exact (show ¬ (2 : Nat) ≤ 1 by decide) ((hI (2 : Nat) (1 : Nat) trivial).1 h1)

end Quintessence.Counterexamples.LT2
