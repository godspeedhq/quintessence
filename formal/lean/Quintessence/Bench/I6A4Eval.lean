import Quintessence.Bench.I6A4Defs
import Quintessence.Bench.EvalIxEq6

/-!
# Bench B3 (experimental, `#eval`): bounded A4 for V4-I6 `read`, deeper bounds

**Experimental result**: `#eval` of `exploreA4 evalQE6` beyond the kernel-checked bounds of
`I6A4.lean`. Output appended to a log file (the check script does not print it).
-/

namespace Quintessence.Bench.I6A4.Eval

open Quintessence.Validation.V4.I6 (St)

def logPath : System.FilePath := ".lake/bench_a4.log"

def logLn (msg : String) : IO Unit := do
  IO.println msg
  let h ← IO.FS.Handle.mk logPath .append
  h.putStrLn msg

def ev : Ev := Quintessence.Bench.IxEq.evalQE6 id

def run (label : String) (K d : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := exploreA4 ev d (St.init K)
  let n := visits d (St.init K)
  let t1 ← IO.monoMsNow
  logLn s!"{label}: K={K} depth={d} states={n} reads={n * K} ok={r} ms={t1 - t0}"

#eval run "A4 read" 1 2
#eval run "A4 read" 1 3
#eval run "A4 read" 2 1
#eval run "A4 read" 2 2

end Quintessence.Bench.I6A4.Eval
