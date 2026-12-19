import Quintessence.C5.EvalIxTestDefs

/-!
# E1: kernel checks on `evalQIx`, transferred to `evalQ`

The witnessed scan `scanWit` and its guards `gFirst`, `gLast`, `vAdj` of the SQLite real-structure
test (R-1). Their `decide +kernel` checks on `C5.evalQ` were killed by the memory watchdog at
about 12.4 GB (2026-12-18, `validation/real-structures/sqlite/RESULT.md`). Here the kernel
evaluates `evalQIx`, and `evalQIx_eq_evalQ` transfers each fact to `evalQ`.
-/

set_option maxRecDepth 100000

namespace Quintessence.C5.IxTest

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5
open Quintessence.C5.Ix

theorem scanWit_ix :
    evalQIx id scanWit (mk rowsBase) (P wOk) = [[.int 2, .str x2], [.int 11, .str Bp]] := by
  decide +kernel

theorem guards_ix :
    evalQIx id gFirst (mk rowsBase) (P wOk) = [[.bool true]] ∧
    evalQIx id gLast (mk rowsBase) (P wOk) = [[.bool true]] ∧
    evalQIx id vAdj (mk rowsBase) (P wOk) = [] ∧
    evalQIx id gLast (mk rowsBase) (P wShort) = [] ∧
    evalQIx id vAdj (mk rowsBase) (P wSkip) = [[.bool true]] := by
  decide +kernel

/-- **Transferred**: the witnessed scan on `C5.evalQ` (previously not machine-checked). -/
theorem scanWit_out :
    evalQ id scanWit (mk rowsBase) (P wOk) = [[.int 2, .str x2], [.int 11, .str Bp]] := by
  rw [← evalQIx_eq_evalQ]; exact scanWit_ix

/-- **Transferred**: the guards accept the honest witness, `gLast` rejects the short one, and
`vAdj` reports a violation for the skipping one. -/
theorem guards_out :
    evalQ id gFirst (mk rowsBase) (P wOk) = [[.bool true]] ∧
    evalQ id gLast (mk rowsBase) (P wOk) = [[.bool true]] ∧
    evalQ id vAdj (mk rowsBase) (P wOk) = [] ∧
    evalQ id gLast (mk rowsBase) (P wShort) = [] ∧
    evalQ id vAdj (mk rowsBase) (P wSkip) = [[.bool true]] := by
  simp only [← evalQIx_eq_evalQ]; exact guards_ix

#print axioms evalIx_eq_evalD
#print axioms evalIxS_eq_eval
#print axioms evalQIx_eq_evalQ
#print axioms scanWit_out
#print axioms guards_out

end Quintessence.C5.IxTest
