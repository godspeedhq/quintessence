import Quintessence.Bench.C11Defs
import Quintessence.Bench.EvalIxEq6

/-!
# Bench B2: V4-C11's post-crash durable-entry query on 21-fact states, kernel-checked

Status: **Machine-checked** (`decide +kernel` on `evalQE6`, transferred to the C-6 model's
reference `evalQ6` by `evalQE6_eq_evalQ6`; no `sorry`, no `native_decide`, no added axiom).

For three crash choices on the same 21-fact state (two directories with pending renames,
creates and unlinks, one directory with none), `durQ`'s answer is, as a set and with no
duplicate, exactly the durable namespace that V4-C11's crash rule gives (`expA`, `expB`,
`expC`, by hand).
-/

namespace Quintessence.Bench.C11.Durable

open Quintessence.C43 (Val Struct)
open Quintessence.C6
open Quintessence.Bench.IxEq (evalQE6 evalQE6_eq_evalQ6)

theorem durE_A : sameSet (evalQE6 id durQ SA P0) expA = true ∧ (evalQE6 id durQ SA P0).length = 7 := by
  decide +kernel
theorem durE_B : sameSet (evalQE6 id durQ SB P0) expB = true ∧ (evalQE6 id durQ SB P0).length = 6 := by
  decide +kernel
theorem durE_C : sameSet (evalQE6 id durQ SC P0) expC = true ∧ (evalQE6 id durQ SC P0).length = 9 := by
  decide +kernel

theorem durQ_A : sameSet (evalQ6 id durQ SA P0) expA = true ∧ (evalQ6 id durQ SA P0).length = 7 := by
  simpa only [evalQE6_eq_evalQ6] using durE_A
theorem durQ_B : sameSet (evalQ6 id durQ SB P0) expB = true ∧ (evalQ6 id durQ SB P0).length = 6 := by
  simpa only [evalQE6_eq_evalQ6] using durE_B
theorem durQ_C : sameSet (evalQ6 id durQ SC P0) expC = true ∧ (evalQ6 id durQ SC P0).length = 9 := by
  simpa only [evalQE6_eq_evalQ6] using durE_C

end Quintessence.Bench.C11.Durable
