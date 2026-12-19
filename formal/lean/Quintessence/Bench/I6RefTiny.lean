import Quintessence.Bench.I6States
import Quintessence.Bench.EvalIxEq6

/-!
# Bench B1 cross-check: the reference evaluator, directly, on a tiny state

Status: **Machine-checked** (`decide +kernel` on the C-6 model's reference `evalQ6`, with no
use of the indexed evaluator or of the equality theorem). An independent cross-check of
`I6Read.lean`: on the empty state (key 1, `NotFound`), the reference evaluator and the
equality-guarded evaluator are each decided by the kernel and agree with the expected answer.
-/

namespace Quintessence.Bench.I6.RefTiny

open Quintessence.C43 (Val Struct)
open Quintessence.C6
open Quintessence.Bench.IxEq (evalQE6)
open Quintessence.Validation.V4.I6.Queries (readQ i P mkS)

def S0 : Struct := mkS [] [] [] [] []

theorem readRef_S0 : evalQ6 id readQ S0 (P [i 1]) = [[i 0, E, i 0, E, i 0]] := by
  decide +kernel

theorem readE_S0 : evalQE6 id readQ S0 (P [i 1]) = [[i 0, E, i 0, E, i 0]] := by
  decide +kernel

end Quintessence.Bench.I6.RefTiny
