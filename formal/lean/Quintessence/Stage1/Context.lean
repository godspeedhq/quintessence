import Quintessence.Stage1.Accommodation

/-!
# Stage 1: context sensitivity (R1-X7, R1-X8)

Status: **Machine-checked theorems.**

* `Simulates.extend_iff`: for a fixed translation and representation, adding
  a guard `g` to the context preserves the simulation **iff** `g` vetoes no
  commit that the simulation actually performs from a related state for a
  successful source step (`NoVeto`). This is the exact monotonicity condition;
  the R1 "no veto over `V_K`" side condition is a sufficient syntactic proxy
  for it.
* `Acc.extend`: the corresponding statement for `Acc`.
* `rejectAll_destroys`: a context that rejects every commit (e.g. two
  jointly unsatisfiable guards, R1-X8) destroys accommodation of every
  structure that has at least one successful operation from its initial state,
  whatever the translation, representation or mechanisms.

The concrete R1-X7 instance (a bridge guard that vetoes deleting a referenced
key) is in `Stage1/KV.lean` (`kv_x7_guard_breaks`).
-/

namespace Quintessence
namespace Stage1

variable {F S : Spec}

/-- `g` vetoes none of the commits the simulation performs. -/
def NoVeto (Γ : Ctx F) (tr : Translation F S) (R : S.State → F.State → Prop)
    (g : Guard F) : Prop :=
  ∀ s t o s' t', R s t → S.step s o = some s' →
    execIn Γ (tr.opMap o) t = some t' → g t t' = true

theorem execIn_cons_eq_some {Γ : Ctx F} {g : Guard F} {p : Prog F} {t t' : F.State} :
    execIn (g :: Γ) p t = some t' ↔ execIn Γ p t = some t' ∧ g t t' = true := by
  rw [execIn_eq_some, execIn_eq_some]
  simp only [List.all_cons, Bool.and_eq_true]
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  · intro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩

theorem isNone_iff_forall {α : Type} (x : Option α) : x.isNone ↔ ∀ a, x ≠ some a := by
  cases x <;> simp

/-- **Theorem (exact context monotonicity).** -/
theorem Simulates.extend_iff {Γ : Ctx F} {tr : Translation F S}
    {R : S.State → F.State → Prop} (h : Simulates F Γ S tr R) (g : Guard F) :
    Simulates F (g :: Γ) S tr R ↔ NoVeto Γ tr R g := by
  constructor
  · intro h' s t o s' t' hR hs he
    have hf := h'.step_fail s t o hR
    rw [hs] at hf
    cases he' : execIn (g :: Γ) (tr.opMap o) t with
    | none => rw [he'] at hf; simp at hf
    | some t'' =>
      have ⟨he2, hg⟩ := execIn_cons_eq_some.mp he'
      rw [he] at he2; cases he2; exact hg
  · intro hnv
    refine ⟨h.init_rel, ?_, ?_, h.obs_rel⟩
    · intro s t o hR
      have hf := h.step_fail s t o hR
      cases hs : S.step s o with
      | none =>
        rw [hs] at hf
        simp only [Option.isNone_none, true_iff] at hf ⊢
        rw [isNone_iff_forall] at hf ⊢
        intro a ha
        exact hf a (execIn_cons_eq_some.mp ha).1
      | some s' =>
        rw [hs] at hf
        simp only [Option.isNone_some, Bool.false_eq_true, false_iff] at hf ⊢
        cases he : execIn Γ (tr.opMap o) t with
        | none => rw [he] at hf; simp at hf
        | some t' =>
          have := execIn_cons_eq_some.mpr ⟨he, hnv s t o s' t' hR hs he⟩
          rw [this]; simp
    · intro s t o s' t' hR hs he
      exact h.step_rel s t o s' t' hR hs (execIn_cons_eq_some.mp he).1

/-- **Theorem.** An accommodation survives installing a non-vetoing guard. -/
def Acc.extend {M : Mech F} {Γ : Ctx F} (A : Acc F M Γ S) (g : Guard F)
    (hnv : NoVeto Γ A.tr A.R g) : Acc F M (g :: Γ) S where
  tr := A.tr
  R := A.R
  admits := A.admits
  sim := (A.sim.extend_iff g).mpr hnv

/-- **Theorem (R1-X8, brick).** If every commit is rejected by some guard of
`Γ`, no structure with a successful operation from its initial state is
accommodated in `Γ`, under any mechanisms. -/
theorem rejectAll_destroys (M : Mech F) (Γ : Ctx F)
    (hrej : ∀ t t', Γ.all (fun g => g t t') = false)
    (hS : ∃ o s', S.step S.init o = some s') :
    ¬ Nonempty (Acc F M Γ S) := by
  intro ⟨A⟩
  obtain ⟨o, s', hs⟩ := hS
  have hf := A.sim.step_fail S.init F.init o A.sim.init_rel
  rw [hs] at hf
  cases he : execIn Γ (A.tr.opMap o) F.init with
  | none => rw [he] at hf; simp at hf
  | some t' =>
    have := (execIn_eq_some.mp he).2
    rw [hrej] at this; cases this

/-- Two individually satisfiable guards on a Boolean-valued primitive
observation whose conjunction rejects every commit (R1-X8 shape). -/
def evenGuard (F : Spec) (q : F.Obs) (b : F.Out → Bool) : Guard F :=
  fun _ t' => b (F.observe t' q)

def oddGuard (F : Spec) (q : F.Obs) (b : F.Out → Bool) : Guard F :=
  fun _ t' => !b (F.observe t' q)

theorem evenOdd_rejectAll (F : Spec) (q : F.Obs) (b : F.Out → Bool) (Γ : Ctx F) :
    ∀ t t', (evenGuard F q b :: oddGuard F q b :: Γ).all (fun g => g t t') = false := by
  intro t t'
  simp only [List.all_cons, evenGuard, oddGuard]
  cases b (F.observe t' q) <;> rfl

/-- **Theorem (R1-X8 instance).** Installing the two guards destroys every
accommodation of every structure with a successful initial operation. -/
theorem evenOdd_destroys (M : Mech F) (q : F.Obs) (b : F.Out → Bool) (Γ : Ctx F)
    (hS : ∃ o s', S.step S.init o = some s') :
    ¬ Nonempty (Acc F M (evenGuard F q b :: oddGuard F q b :: Γ) S) :=
  rejectAll_destroys M _ (evenOdd_rejectAll F q b Γ) hS

end Stage1
end Quintessence
