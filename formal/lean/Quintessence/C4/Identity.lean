import Quintessence.C4.Invariants

/-!
# MC-T2: identifier hygiene (Inv-ID, Inv-NOABA, Inv-FRESH, Inv-NORES)

Status: **Machine-checked** for every logic, every principal behaviour and every
admissible allocator, **under the repair R-ID** (`C.metaDead = true`) where
stated. `Counterexamples.lean` shows Inv-ID, Inv-FRESH and Inv-NORES are false
for FS-6/FS-8 as written; Inv-NORES additionally needs the hypotheses
`i ∈ Alloc_t` and `i ∉ genesisIds` (the seven distinguished Idents), which FS-8
omits.
-/

set_option linter.unusedSectionVars false

namespace Quintessence.C4

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem Steps.alloc_mono {C : Core Fm Qm} {σ σ' : State Fm Qm} (h : Steps C σ σ')
    (hG : Good C σ.F σ.alloc) : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun x hx => hx
  | tail hs st ih => exact fun x hx => (step_good st (hs.good hG)).2.1 x (ih x hx)

/-- **Inv-ID (MC-T2), repaired.** `live(F) ⊆ Alloc` in every reachable state. -/
theorem inv_id {C : Core Fm Qm} (hd : C.metaDead = true) {σ : State Fm Qm} (h : Reachable C σ) :
    ∀ i ∈ live C.L σ.F, i ∈ σ.alloc :=
  (good_reachable h).liveA hd

/-- **Inv-FRESH / `minted_not_in_state` (MC-T2), repaired.** Every Ident a commit
allocates (by any commit kind) occurs in no fact of its pre-state. -/
theorem minted_not_in_state {C : Core Fm Qm} (hd : C.metaDead = true) {σ σ' : State Fm Qm}
    (hr : Reachable C σ) (_ : Step C σ σ') {z : Nat} (hz : z ∉ σ.alloc) :
    z ∉ live C.L σ.F :=
  fun hl => hz (inv_id hd hr z hl)

/-- **Inv-NOABA.** An Ident in `Alloc` stays in `Alloc` (and so is never minted
again: minting requires `z ∉ Alloc`). Holds without the repair. -/
theorem never_reminted {C : Core Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable C σ)
    (h : Steps C σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  Steps.alloc_mono h (good_reachable hr)

/-- **Inv-NORES (MC-T2), repaired and corrected.** If an allocated,
non-distinguished Ident is not live at `t`, it is not live at any later `u`. -/
theorem no_resurrection {C : Core Fm Qm} (hd : C.metaDead = true) {σ σ' : State Fm Qm}
    (hr : Reachable C σ) (h : Steps C σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live C.L σ.F) : i ∉ live C.L σ'.F := by
  have hG := good_reachable hr
  induction h with
  | refl => exact hl
  | @tail σ1 σ2 hs st ih =>
    intro hl2
    have hG1 := hs.good hG
    rcases (step_good st hG1).2.2 hd i hl2 with h1 | h1 | h1
    · exact ih h1
    · exact h1 (Steps.alloc_mono hs hG i ha)
    · exact hg h1

end Quintessence.C4
