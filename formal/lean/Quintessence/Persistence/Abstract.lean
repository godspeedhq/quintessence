import Quintessence.Spec

/-!
# Abstract committed-state model (F-010)

Status: **Definition** + machine-checked theorems. Candidate-neutral.

Persistent state is a sequence of committed states `S₀ → S₁ → …`, each step an
*admissible* transition. Nothing here mentions storage: this is the part of the
persistence question that belongs to the abstract model.

Also here: the abstract single-commit recovery contracts, and the
machine-checked fact that the illustrative atomicity contract
`Recover(Crash(Commit(S₀,S₁))) ∈ {S₀, S₁}` does **not** imply acknowledged
durability.
-/

namespace Quintessence.Persistence

/-- A transition system with a validity predicate and an admissibility guard. -/
structure TSys where
  State : Type
  Tx : Type
  Valid : State → Prop
  Admissible : Tx → State → Prop
  apply : Tx → State → State

namespace TSys

variable (T : TSys)

/-- `Valid(S) ∧ Admissible(T,S) ⇒ Valid(T(S))`. -/
def Preserves : Prop :=
  ∀ t s, T.Valid s → T.Admissible t s → T.Valid (T.apply t s)

/-- Committed-state histories: committing the admissible transitions `ts` in
order from `s` yields `s'`. -/
inductive Chain : T.State → List T.Tx → T.State → Prop
  | nil (s : T.State) : Chain s [] s
  | cons {s : T.State} {t : T.Tx} {ts : List T.Tx} {s' : T.State} :
      T.Admissible t s → Chain (T.apply t s) ts s' → Chain s (t :: ts) s'

variable {T}

/-- **Theorem (a): invariant preservation, inductively, along any committed
history.** -/
theorem chain_valid (hp : T.Preserves) :
    ∀ {s : T.State} {ts : List T.Tx} {s' : T.State},
      T.Chain s ts s' → T.Valid s → T.Valid s' := by
  intro s ts s' h
  induction h with
  | nil => exact id
  | cons ha _ ih => exact fun hv => ih (hp _ _ hv ha)

theorem chain_snoc :
    ∀ {s : T.State} {ts : List T.Tx} {s' : T.State} {t : T.Tx},
      T.Chain s ts s' → T.Admissible t s' → T.Chain s (ts ++ [t]) (T.apply t s') := by
  intro s ts s' t h ha
  induction h with
  | nil s => exact .cons ha (.nil _)
  | cons ha' _ ih => exact .cons ha' (ih ha)

theorem chain_trans :
    ∀ {s : T.State} {ts : List T.Tx} {s' : T.State} {us : List T.Tx} {s'' : T.State},
      T.Chain s ts s' → T.Chain s' us s'' → T.Chain s (ts ++ us) s'' := by
  intro s ts s' us s'' h1 h2
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha (ih h2)

/-- `s` is a committed successor of `s₀` (possibly `s₀` itself). -/
def Committed (s₀ s : T.State) : Prop := ∃ ts, T.Chain s₀ ts s

theorem committed_refl (s : T.State) : T.Committed s s := ⟨[], .nil s⟩

theorem committed_step {s₀ s : T.State} {t : T.Tx} (h : T.Committed s₀ s)
    (ha : T.Admissible t s) : T.Committed s₀ (T.apply t s) :=
  let ⟨ts, hc⟩ := h; ⟨ts ++ [t], chain_snoc hc ha⟩

theorem committed_trans {a b c : T.State} (h1 : T.Committed a b) (h2 : T.Committed b c) :
    T.Committed a c :=
  let ⟨ts, h1⟩ := h1; let ⟨us, h2⟩ := h2; ⟨ts ++ us, chain_trans h1 h2⟩

theorem committed_valid (hp : T.Preserves) {s₀ s : T.State} (h : T.Committed s₀ s)
    (hv : T.Valid s₀) : T.Valid s :=
  let ⟨_, hc⟩ := h; chain_valid hp hc hv

end TSys

/-- Bridge from the repository's `Spec`: admissible = accepted by `step`. -/
def ofSpec (S : Spec) : TSys where
  State := S.State
  Tx := S.Op
  Valid := S.inv
  Admissible o s := (S.step s o).isSome
  apply o s := (S.step s o).getD s

theorem ofSpec_preserves (S : Spec) (h : S.InvInductive) : (ofSpec S).Preserves := by
  intro o s hv ha
  show S.inv ((S.step s o).getD s)
  cases e : S.step s o with
  | none => simp [ofSpec, e] at ha
  | some s' => exact h.2 s o s' hv e

/-! ## Abstract single-commit recovery contracts

`R s s' acked r` reads: "after a crash during the commit `s → s'`, where
`acked` records whether the commit had been acknowledged, recovery may return
`r`". -/

/-- Atomicity: recovery yields the pre-state or the post-state. -/
def AbsAtomic {σ : Type} (R : σ → σ → Bool → σ → Prop) : Prop :=
  ∀ s s' a r, R s s' a r → r = s ∨ r = s'

/-- Acknowledged durability (single commit): once acknowledged, recovery yields
the post-state. -/
def AbsDurable {σ : Type} (R : σ → σ → Bool → σ → Prop) : Prop :=
  ∀ s s' r, R s s' true r → r = s'

/-- The refined contract: atomic, and durable once acknowledged. -/
def AbsContract {σ : Type} (R : σ → σ → Bool → σ → Prop) : Prop :=
  AbsAtomic R ∧ AbsDurable R

/-- **Theorem (c, abstract half).** Atomicity alone does not imply acknowledged
durability: "always recover the pre-state" is atomic and loses every
acknowledged commit. -/
theorem atomic_not_durable :
    ∃ R : Nat → Nat → Bool → Nat → Prop, AbsAtomic R ∧ ¬ AbsDurable R := by
  refine ⟨fun s _ _ r => r = s, fun s s' a r h => Or.inl h, ?_⟩
  intro hd
  have := hd 0 1 0 rfl
  exact absurd this (by decide)

/-- Durability is not vacuous either: the *complete* recovery relation
`r = s'` is durable and atomic. -/
theorem contract_satisfiable :
    ∃ R : Nat → Nat → Bool → Nat → Prop, AbsContract R :=
  ⟨fun _ s' _ r => r = s', fun _ _ _ _ h => Or.inr h, fun _ _ _ h => h⟩

/-! ## History-level contract with several in-flight transitions

`hist` is the linearised commit order `[S₀, S₁, …, Sₙ]` (in-flight commits
included); `acked` is the index of the newest acknowledged state. Durable-prefix
recovery: recovery returns *some* state of the history at an index no smaller
than `acked`. Every recovered state is therefore the result of a *prefix* of
the commit order (no "holes"), and no acknowledged commit is lost. -/
def PrefixRecovery {σ : Type} (hist : List σ) (acked : Nat) (r : σ) : Prop :=
  ∃ j, acked ≤ j ∧ hist[j]? = some r

/-- Serial instance: with history `[…, S, S']`, `S` acknowledged at index
`n`, and `S'` in flight at index `n+1`, `PrefixRecovery` is exactly
`r = S ∨ r = S'`. -/
theorem prefixRecovery_serial {σ : Type} (pre : List σ) (s s' r : σ) :
    PrefixRecovery (pre ++ [s, s']) pre.length r ↔ (r = s ∨ r = s') := by
  constructor
  · rintro ⟨j, hj, hr⟩
    have hlt : j < pre.length + 2 := by
      have := (List.getElem?_eq_some_iff.mp hr).1; simpa using this
    have hj' : j = pre.length ∨ j = pre.length + 1 := by omega
    rcases hj' with rfl | rfl
    · left; simp at hr; exact hr.symm
    · right
      rw [List.getElem?_append_right (by omega)] at hr
      simp at hr; exact hr.symm
  · rintro (rfl | rfl)
    · exact ⟨pre.length, Nat.le_refl _, by simp⟩
    · exact ⟨pre.length + 1, by omega, by
        rw [List.getElem?_append_right (by omega)]; simp⟩

end Quintessence.Persistence
