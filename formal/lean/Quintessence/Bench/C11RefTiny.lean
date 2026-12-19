import Quintessence.Bench.C11Defs
import Quintessence.Bench.EvalIxEq6

/-!
# Bench B2 cross-check: the reference evaluator, directly, on a tiny state

Status: **Machine-checked** (`decide +kernel` on the C-6 model's reference `evalQ6`, with no
use of the indexed evaluator or of the equality theorem), and the same answer from `evalQE6`.
Tiny state (3 facts): `DEnt(1, a, 10)`, pending `rename`-half `PO(1, 0, a, ∅)`, choice
`J(1, 0)`: the name is removed, so the answer is empty; with choice `J(1, -1)` it survives.
-/

namespace Quintessence.Bench.C11.RefTiny

open Quintessence.C43 (Val Struct)
open Quintessence.C6
open Quintessence.Bench.IxEq (evalQE6)

def T0 : Struct := mkS [[d 1, nm 'a', d 10]] [[d 1, z 0, nm 'a', none']] [[d 1, z 0]]
def T1 : Struct := mkS [[d 1, nm 'a', d 10]] [[d 1, z 0, nm 'a', none']] [[d 1, z (-1)]]

theorem durRef_T0 : evalQ6 id durQ T0 P0 = [] := by decide +kernel
theorem durRef_T1 : evalQ6 id durQ T1 P0 = [[d 1, nm 'a', d 10]] := by decide +kernel
theorem durE_T0 : evalQE6 id durQ T0 P0 = [] := by decide +kernel
theorem durE_T1 : evalQE6 id durQ T1 P0 = [[d 1, nm 'a', d 10]] := by decide +kernel

end Quintessence.Bench.C11.RefTiny
