import Quintessence.C5.EvalIxTestDefs

/-!
# E1: kernel check of the TC observer scan on `evalQIx`, transferred to `evalQ`

`scanTC` (SQLite R-1: a key-constrained TC descent and a TC along leaf adjacency, no witness)
on the small instance `mkT 0`, `scan(0, 1, 4)`, and on `mkT 2`, `mkR 4`. On `C5.evalQ` this was `#eval` only (R-1
RESULT §10 item 3); no kernel check had been attempted on it.
-/

set_option maxRecDepth 100000

namespace Quintessence.C5.IxTest

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5
open Quintessence.C5.Ix

theorem scanTC_ix :
    evalQIx id scanTC (mkT 0) PT = [[.int 2, .str ra], [.int 3, .str ra], [.int 1, .str ra]] := by
  decide +kernel

/-- **Transferred**: the TC observer scan on `C5.evalQ`. -/
theorem scanTC_out :
    evalQ id scanTC (mkT 0) PT = [[.int 2, .str ra], [.int 3, .str ra], [.int 1, .str ra]] := by
  rw [← evalQIx_eq_evalQ]; exact scanTC_ix

/-- The same answer with two more leaves (`mkT 2`) and with four more rows in the out-of-range
leaf (`mkR 4`). -/
theorem scanTC_ix_more :
    evalQIx id scanTC (mkT 2) PT = [[.int 2, .str ra], [.int 3, .str ra], [.int 1, .str ra]] ∧
    evalQIx id scanTC (mkR 4) PT = [[.int 2, .str ra], [.int 3, .str ra], [.int 1, .str ra]] := by
  decide +kernel

theorem scanTC_out_more :
    evalQ id scanTC (mkT 2) PT = [[.int 2, .str ra], [.int 3, .str ra], [.int 1, .str ra]] ∧
    evalQ id scanTC (mkR 4) PT = [[.int 2, .str ra], [.int 3, .str ra], [.int 1, .str ra]] := by
  simp only [← evalQIx_eq_evalQ]; exact scanTC_ix_more

#print axioms scanTC_out
#print axioms scanTC_out_more

end Quintessence.C5.IxTest
