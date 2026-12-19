import Lean
import Quintessence.Bench.EvalIxEq6
import Quintessence.Bench.I6Read
import Quintessence.Bench.I6RefTiny
import Quintessence.Bench.C11Durable
import Quintessence.Bench.C11RefTiny
import Quintessence.Bench.I6A4

/-!
# Bench: axioms used by the Bench theorems

Writes, for each main theorem, the axioms it depends on (`Lean.collectAxioms`) to a log file
(the check script does not print messages). Expected: a subset of `propext`,
`Classical.choice`, `Quot.sound`; in particular no `sorryAx` and no `Lean.ofReduceBool`
(which `native_decide` would introduce).
-/

open Lean in
def Quintessence.Bench.logAxioms (names : List Name) : CoreM Unit := do
  let h ← IO.FS.Handle.mk ".lake/bench_axioms.log" .append
  for n in names do
    let axs ← Lean.collectAxioms n
    h.putStrLn s!"{n}: {axs.toList}"

#eval Quintessence.Bench.logAxioms [
  ``Quintessence.Bench.IxEq.evalQE6_eq_evalQ6,
  ``Quintessence.Bench.I6.Read.readQ_S20, ``Quintessence.Bench.I6.Read.readQ_S20b,
  ``Quintessence.Bench.I6.Read.readQ_S20o,
  ``Quintessence.Bench.I6.RefTiny.readRef_S0, ``Quintessence.Bench.I6.RefTiny.readE_S0,
  ``Quintessence.Bench.C11.Durable.durQ_A, ``Quintessence.Bench.C11.Durable.durQ_B,
  ``Quintessence.Bench.C11.Durable.durQ_C,
  ``Quintessence.Bench.C11.RefTiny.durRef_T0, ``Quintessence.Bench.C11.RefTiny.durRef_T1,
  ``Quintessence.Bench.I6A4.Check.a4_K1_init_ref, ``Quintessence.Bench.I6A4.Check.a4_K1_d2_0_ref,
  ``Quintessence.Bench.I6A4.Check.a4_K1_d2_13_ref, ``Quintessence.Bench.I6A4.Check.a4_K2_d1_ref,
  ``Quintessence.Bench.I6A4.Check.a4_nonvacuous]
