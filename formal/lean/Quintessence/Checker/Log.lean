import Lean

/-!
# A0–A6 checker: axiom log

`logAxioms names` appends, for each theorem, the axioms it depends on (`Lean.collectAxioms`, the
function behind `#print axioms`) to `.lake/checker_axioms.log` (relative to `formal/lean`, the
check script's working directory). Expected: a subset of `propext`, `Classical.choice`,
`Quot.sound`; no `sorryAx`, no `Lean.ofReduceBool` (which `native_decide` would introduce).
-/

open Lean in
def Quintessence.Checker.logAxioms (names : List Name) : CoreM Unit := do
  let h ← IO.FS.Handle.mk ".lake/checker_axioms.log" .append
  for n in names do
    let axs ← Lean.collectAxioms n
    h.putStrLn s!"{n}: {axs.toList}"
