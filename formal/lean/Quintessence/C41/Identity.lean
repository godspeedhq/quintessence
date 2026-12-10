import Quintessence.C41.Preservation

/-!
# MC-T2 on Model-C4.1: Inv-ID, Inv-ENT, Inv-FRESH, Inv-NOABA, Inv-NORES; and
MC-T2b(b) Inv-ORDER

Status: **Machine-checked**, for every logic, every principal behaviour and every
admissible allocator choice, with **no repair switch**: C-4.1's FS-6 H1/H2 are
part of the model. The concrete F-006 runs are rejected (`C41/Checks.lean`).
-/

set_option linter.unusedSectionVars false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem Steps.alloc_mono {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Steps L σ σ')
    (hG : Good L σ.F σ.alloc) : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun x hx => hx
  | tail hs st ih => exact fun x hx => (step_good st (hs.good hG)).2.1 x (ih x hx)

/-- **Inv-ID (MC-T2).** "`live(F) ⊆ Alloc`" in every reachable state. -/
theorem inv_id {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ i ∈ live L σ.F, i ∈ σ.alloc :=
  (good_reachable h).liveA

/-- **Inv-ENT (MC-T2), state form.** "Every Ident at a value position of a user
fact is either a registered head or … never a program, guard, grant or genesis
Ident": in every reachable state, each such Ident is a registered head, or it is
not a genesis Ident and no `OP`, `GUARD` or `GRANT` fact has it as its Ident.
(Since object Idents are minted once and are in `Alloc`, which only grows, and
value Idents are allocated, such an Ident can also never *become* an object.) -/
theorem inv_ent {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ f ∈ σ.F, f.isUser = true → ∀ v ∈ f.vals,
      (∃ q m s, Fact.rel v q m s ∈ σ.F) ∨ (v ∉ genesisIds ∧ NotObj σ.F v) :=
  (good_reachable h).ent

/-- **Inv-FRESH / `minted_not_in_state` (MC-T2).** "A commit's minted Idents do
not occur in `live(F)` of its pre-state": every Ident added to `Alloc` by a step
from a reachable state is not live there. -/
theorem minted_not_in_state {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    (hr : Reachable L σ) (_ : Step L σ σ') {z : Nat} (_ : z ∈ σ'.alloc) (hz : z ∉ σ.alloc) :
    z ∉ live L σ.F :=
  fun hl => hz (inv_id hr z hl)

/-- **Inv-NOABA (MC-T2).** "`Alloc` grows monotonically. An Ident is minted at most
once" (minting requires `z ∉ Alloc`). -/
theorem never_reminted {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable L σ)
    (h : Steps L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  Steps.alloc_mono h (good_reachable hr)

/-- **Inv-NORES (MC-T2), exactly as restated in C-4.1 FS-8.** "For
`i ∈ Alloc_t \ Gen`: `i ∉ live(F_t)` ⇒ `i ∉ live(F_u)` for every `u ≥ t`." This
covers meta-operations (H1) as well as invocations (per-Rd `dead`). -/
theorem no_resurrection {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    (hr : Reachable L σ) (h : Steps L σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L σ.F) : i ∉ live L σ'.F := by
  have hG := good_reachable hr
  induction h with
  | refl => exact hl
  | @tail σ1 σ2 hs st ih =>
    intro hl2
    have hG1 := hs.good hG
    rcases (step_good st hG1).2.2 i hl2 with h1 | h1 | h1
    · exact ih h1
    · exact h1 (Steps.alloc_mono hs hG i ha)
    · exact hg h1

/-- **Inv-ORDER (MC-T2b(b)).** "Distinct present `GUARD` facts have distinct
sequence numbers" — and distinct guard Idents. -/
theorem inv_order {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g n code c' q' g' n' code', Fact.guard c q g n code ∈ σ.F →
      Fact.guard c' q' g' n' code' ∈ σ.F → n = n' →
      (Fact.guard c q g n code : Fact Fm Qm) = Fact.guard c' q' g' n' code' := by
  intro c q g n code c' q' g' n' code' h1 h2 hn
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := (good_reachable h).guardU _ _ _ _ _ _ _ _ _ _ h1 h2 (Or.inr hn)
  rfl

/-- Uniqueness of program and grant facts per Ident (used by MC-T6′). -/
theorem op_unique {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ o q c q' c', Fact.op o q c ∈ σ.F → Fact.op o q' c' ∈ σ.F → q = q' ∧ c = c' :=
  (good_reachable h).opU

theorem grant_unique {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev',
      Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F → Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∈ σ.F →
      (Fact.grant g a b H Cs k b0 b1 rev : Fact Fm Qm) = Fact.grant g a' b' H' Cs' k' b0' b1' rev' := by
  intro g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' h1 h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (good_reachable h).grantU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
  rfl

end Quintessence.C41
