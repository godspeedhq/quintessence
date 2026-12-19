import Quintessence.Bench.C11Defs
import Quintessence.Bench.EvalIxEq6
import Quintessence.C6.EvalIx6

/-!
# Bench B2 (experimental, `#eval`): V4-C11 `durQ` under three evaluators

**Experimental result**, not a theorem: timings of `evalQE6`, `evalQIx6` (E1) and `evalQ6`
(reference) in Lean's interpreter, and agreement with the expected sets.
-/

namespace Quintessence.Bench.C11.Eval

open Quintessence.C43 (Val Struct)
open Quintessence.C6

def logPath : System.FilePath := ".lake/bench_c11.log"

def logLn (msg : String) : IO Unit := do
  IO.println msg
  let h ← IO.FS.Handle.mk logPath .append
  h.putStrLn msg

def timeIt (label : String) (f : Unit → List (List Val)) (exp : Option (List (List Val))) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let n := r.length
  let t1 ← IO.monoMsNow
  logLn s!"{label}: rows={n} ms={t1 - t0} matchExpected={exp.map (sameSet r)}"

#eval logLn s!"facts = {nfacts}"
#eval timeIt "E-guard SA" (fun _ => Quintessence.Bench.IxEq.evalQE6 id durQ SA P0) (some expA)
#eval timeIt "E-guard SB" (fun _ => Quintessence.Bench.IxEq.evalQE6 id durQ SB P0) (some expB)
#eval timeIt "E-guard SC" (fun _ => Quintessence.Bench.IxEq.evalQE6 id durQ SC P0) (some expC)
#eval timeIt "E1 SA" (fun _ => Quintessence.C6.Ix.evalQIx6 id durQ SA P0) (some expA)
#eval timeIt "ref SA" (fun _ => evalQ6 id durQ SA P0) (some expA)
#eval timeIt "E-guard bigS 10 (90 facts)" (fun _ => Quintessence.Bench.IxEq.evalQE6 id durQ (bigS 10) P0) none
#eval timeIt "E-guard bigS 50 (450 facts)" (fun _ => Quintessence.Bench.IxEq.evalQE6 id durQ (bigS 50) P0) none
#eval timeIt "E1 bigS 50 (450 facts)" (fun _ => Quintessence.C6.Ix.evalQIx6 id durQ (bigS 50) P0) none

end Quintessence.Bench.C11.Eval
