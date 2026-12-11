import Quintessence.C412.CostSpec

/-!
# MC-T14′(e) vectors for the corrected cost (row B-T14e)

Status: **Machine-checked.** C43's `Cex.tc_cost_check` (57/84) and R5 P8's instance (260) evaluated
with `costC` (FS-12.7 with FS-4.3's satisfaction) and `evalC`: the values are unchanged (the TC
start terms are bound at the TC's sort, so the correction is invisible there), while
`Cex.costC_differs` (`CostSpec.lean`) shows a sentence whose cost does change.
-/

namespace Quintessence.C412.Cex

open Quintessence.C43 hiding tcFree
open Quintessence.C48

theorem tc_cost_checkC :
    costC Quintessence.C43.Cex.tcPhi (stS Quintessence.C43.Cex.gF) (conParams 1 0) = 57 ∧
    evalC Quintessence.C43.Cex.tcPhi (stS Quintessence.C43.Cex.gF) (conParams 1 0) = true ∧
    costC Quintessence.C43.Cex.tcPhi (stS (Quintessence.C43.Cex.gF ++ [.user 7 [.id 12, .int 3, .id 10]]))
      (conParams 1 0) = 84 := by
  decide

set_option maxHeartbeats 0 in
theorem p8_instanceC :
    costC Quintessence.C43.Cex.p8κ (stS (Quintessence.C43.Cex.p8F 26)) (conParams 1 0) = 260 ∧
    evalC Quintessence.C43.Cex.p8κ (stS (Quintessence.C43.Cex.p8F 26)) (conParams 1 0) = false := by
  decide

end Quintessence.C412.Cex
