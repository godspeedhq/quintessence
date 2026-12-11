import Quintessence.C48.PortTR
import Quintessence.C45.Acc.Vectors

/-!
# C-11.2 side-condition vector and `slotsDisjoint` for `K_tr` (F-021)

Status: **Machine-checked.** As `C45/Acc/Vectors.lean` (F-017) does for `K_map`,
`K_tb`, `K_gr`: the FS-11.2 side conditions `TauInj`, `InpStructural`, `WKMatches`,
`QHeads`, and S9/S18 `slotsDisjoint`, for the template of MC-T24, bundled with its
Model-C4.5 accommodation `accRK_tr5`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C48

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C45 (mrun5 instantiate_mrun5)
open Quintessence.C45.Acc (AccRK TauInj InpStructural WKMatches QHeads qHeads_of_B wkMatches_of_nil)
open Quintessence.C44.AccTR (KTR STR TROp TROb)

theorem ktr_tauInj : TauInj KTR genesis := by
  intro A hA θ σ₀ hI
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, -, -, -, hI'⟩ :=
    C44.AccTR.instantiate_KTR hA
  rw [instantiate_mrun5, hI'] at hI
  simp only [Option.some.injEq, Prod.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := C44.AccTR.gd_ne hg
  intro a b e
  cases a <;> cases b <;> first | rfl | (exfalso; revert e; show _ ≠ _; first
    | exact h1 | exact h2 | exact h3 | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3)

theorem ktr_inpStructural : InpStructural KTR := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem ktr_wkMatches (codeOf : TROp → Code Formula Query) : WKMatches KTR codeOf :=
  wkMatches_of_nil KTR (fun _ _ _ _ => rfl) codeOf

theorem ktr_qHeads : QHeads KTR := qHeads_of_B KTR (fun q => by cases q <;> decide)

/-- **S9/S18 for `K_tr`**: its batch-slot keys (1000–1002) are pairwise distinct, not
script slots (2000–2007) and not genesis Idents. (`κ₂` is an invocation.) -/
theorem ktr_slotsDisjoint : KTR.slotsDisjoint := by
  intro c hc p ops he
  simp only [KTR, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · cases he; decide
  · cases he

/-- **MC-T24 vectors.** -/
theorem tmpl_vectors_tr :
    AccRK mrun5 .frozen .strict .strict genesis STR KTR ∧ TauInj KTR genesis ∧ InpStructural KTR ∧
      (∀ codeOf, WKMatches KTR codeOf) ∧ QHeads KTR ∧ KTR.slotsDisjoint :=
  ⟨accRK_tr5, ktr_tauInj, ktr_inpStructural, ktr_wkMatches, ktr_qHeads, ktr_slotsDisjoint⟩

end Quintessence.C48
