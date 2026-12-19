import Quintessence.C5.EvalIxTestDefs

/-!
# E1 measurement: `#eval` of the SQLite R-1 queries on `evalQIx` (new)

**`#eval` only, not machine-checked.** Wall-clock per query is printed in ms
(`IO.monoMsNow`; closed-term extraction is off so each query is computed inside its timer).
-/

set_option maxRecDepth 100000
set_option compiler.extract_closed false

namespace Quintessence.C5.IxTest

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5
open Quintessence.C5.Ix

def timed (name : String) (f : Unit → List (List Val)) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{name}: {repr r}"
  let t1 ← IO.monoMsNow
  IO.println s!"{name}: {r.length} rows, {t1 - t0} ms"

#eval timed "new scanWit" (fun _ => evalQIx id scanWit (mk rowsBase) (P wOk))
#eval timed "new gFirst" (fun _ => evalQIx id gFirst (mk rowsBase) (P wOk))
#eval timed "new gLast" (fun _ => evalQIx id gLast (mk rowsBase) (P wOk))
#eval timed "new vAdj" (fun _ => evalQIx id vAdj (mk rowsBase) (P wOk))
#eval timed "new gLast short" (fun _ => evalQIx id gLast (mk rowsBase) (P wShort))
#eval timed "new vAdj skip" (fun _ => evalQIx id vAdj (mk rowsBase) (P wSkip))
#eval timed "new scanObs" (fun _ => evalQIx id scanObs (mk rowsBase) (P []))
#eval timed "new getQ" (fun _ => evalQIx id getQ (mk rowsBase) (Pget 11))
#eval timed "new scanTC mkT0" (fun _ => evalQIx id scanTC (mkT 0) PT)
#eval timed "new scanTC mkT2" (fun _ => evalQIx id scanTC (mkT 2) PT)
#eval timed "new scanTC mkR4" (fun _ => evalQIx id scanTC (mkR 4) PT)

end Quintessence.C5.IxTest
