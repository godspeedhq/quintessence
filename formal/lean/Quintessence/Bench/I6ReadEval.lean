import Quintessence.Bench.I6States
import Quintessence.Bench.EvalIxEq6
import Quintessence.C6.EvalIx6

/-!
# Bench (experimental, `#eval`): V4-I6 `readQ` under three evaluators

**Experimental result**, not a theorem: `#eval` (Lean's interpreter) of `evalQE6` (equality
guards), `evalQIx6` (E1) and `evalQ6` (reference). Prints the answers, the comparison with the
expected answers, and wall-clock milliseconds. Kernel-checked counterparts: `I6Read.lean`.
-/

namespace Quintessence.Bench.I6.Eval

open Quintessence.C43 (Val Struct)
open Quintessence.C6
open Quintessence.Validation.V4.I6.Queries (readQ i P)

def runE (S : Struct) (ks : List Int) : List (List (List Val)) :=
  ks.map fun k => Quintessence.Bench.IxEq.evalQE6 id readQ S (P [i k])
def runIx (S : Struct) (ks : List Int) : List (List (List Val)) :=
  ks.map fun k => Quintessence.C6.Ix.evalQIx6 id readQ S (P [i k])
def runRef (S : Struct) (ks : List Int) : List (List (List Val)) :=
  ks.map fun k => evalQ6 id readQ S (P [i k])

/-- Where the `#eval` lines append their output (the check script does not print it). -/
def logPath : System.FilePath := ".lake/bench_i6.log"

def logLn (msg : String) : IO Unit := do
  IO.println msg
  let h ← IO.FS.Handle.mk logPath .append
  h.putStrLn msg

def timeIt (label : String) (f : Unit → List (List (List Val))) (exp : Option (List (List (List Val)))) :
    IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let n := r.length + (r.map List.length).sum
  let t1 ← IO.monoMsNow
  logLn s!"{label}: answers={n} ms={t1 - t0} matchExpected={exp.map (· == r)}"

#eval logLn s!"S20 facts = {nfacts20}"
#eval timeIt "E-guard S20" (fun _ => runE S20 keys20) (some exp20)
#eval timeIt "E-guard S20b" (fun _ => runE S20b keys20) (some exp20b)
#eval timeIt "E-guard S20o" (fun _ => runE S20o keys20) (some exp20o)
#eval logLn s!"{repr (runE S20 keys20)}"
#eval timeIt "E1 S20 key 1" (fun _ => runIx S20 [1]) (some (exp20.take 1))
#eval timeIt "ref S20 key 1" (fun _ => runRef S20 [1]) (some (exp20.take 1))
#eval timeIt "ref S20 all keys" (fun _ => runRef S20 keys20) (some exp20)
#eval timeIt "ref S20b all keys" (fun _ => runRef S20b keys20) (some exp20b)
#eval timeIt "ref S20o all keys" (fun _ => runRef S20o keys20) (some exp20o)
-- scaling (E-guard only): keys 1, 2, 3, 4 of bigS n, 10n facts
#eval timeIt "E-guard bigS 10 (100 facts)" (fun _ => runE (bigS 10) [1, 2, 3, 4, 40]) none
#eval timeIt "E-guard bigS 50 (500 facts)" (fun _ => runE (bigS 50) [1, 2, 3, 4, 200]) none
#eval timeIt "E-guard bigS 200 (2000 facts)" (fun _ => runE (bigS 200) [1, 2, 3, 4, 800]) none
#eval logLn s!"{repr (runE (bigS 10) [1, 2, 3, 4, 40])}"

end Quintessence.Bench.I6.Eval
