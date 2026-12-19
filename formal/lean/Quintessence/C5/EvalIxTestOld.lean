import Quintessence.C5.EvalIxTestDefs

/-!
# E1 measurement: `#eval` of the SQLite R-1 queries on `evalQ` (old, for comparison)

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

#eval timed "old scanWit" (fun _ => evalQ id scanWit (mk rowsBase) (P wOk))
#eval timed "old gFirst" (fun _ => evalQ id gFirst (mk rowsBase) (P wOk))
#eval timed "old gLast" (fun _ => evalQ id gLast (mk rowsBase) (P wOk))
#eval timed "old vAdj" (fun _ => evalQ id vAdj (mk rowsBase) (P wOk))
#eval timed "old gLast short" (fun _ => evalQ id gLast (mk rowsBase) (P wShort))
#eval timed "old vAdj skip" (fun _ => evalQ id vAdj (mk rowsBase) (P wSkip))
#eval timed "old scanObs" (fun _ => evalQ id scanObs (mk rowsBase) (P []))
#eval timed "old getQ" (fun _ => evalQ id getQ (mk rowsBase) (Pget 11))
#eval timed "old scanTC mkT0" (fun _ => evalQ id scanTC (mkT 0) PT)
#eval timed "old scanTC mkT2" (fun _ => evalQ id scanTC (mkT 2) PT)
#eval timed "old scanTC mkR4" (fun _ => evalQ id scanTC (mkR 4) PT)

end Quintessence.C5.IxTest
