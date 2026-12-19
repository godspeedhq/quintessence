import Quintessence.Checker.I6Tmpl

/-!
# A0–A6 checker: V4-I6, interpreter runs (experimental timings and diagnostics)

**Experimental** (`#eval`, interpreter): not part of any proof. Each `#eval` raises an error whose
message is the result, because the check script prints only error lines; an "error" here is a
report, not a failure, when its text starts with `RESULT`.
-/

namespace Quintessence.Checker.I6.Eval

open Quintessence.C6
open Quintessence.Checker

def LE := L6E id (cost6 id)

def showR : Res6 → String
  | .ok _ _ _ => "ok" | .unknown => "unknown" | .malformed => "malformed" | .tooLarge => "tooLarge"
  | .forged => "forged" | .fail l => s!"fail {l}" | .inadmissible => "inadmissible"
  | .sealed H => s!"sealed {H}" | .dead I => s!"dead {I}" | .veto _ _ => "veto"

def eqA (a b : Option I6.Ans) : Bool := decide (a = b)
def showRr (r : Quintessence.Validation.V4.I6.R) : String := toString (repr r)
def showOp (o : Quintessence.Validation.V4.I6.Op) : String := toString (repr o)

/-- First failure below depth `d`, as text. -/
partial def diag (K : Nat) : Nat → St6 → List String → Option String
  | d, σ, path =>
    match alpha K σ with
    | none => some s!"alpha undefined after {path}"
    | some s =>
      let qs : List I6.Ob := ((List.range K).map I6.Ob.read ++ [I6.Ob.orphans]).filter
        (fun q => !eqA (obsAns LE (tmpl K) σ q) (some (sobs s q)))
      if !qs.isEmpty then some s!"A4 fails after {path}: {repr qs}" else
      let bad := (Quintessence.Validation.V4.I6.ops s).filter
        (fun o => !opCheckR (tmpl K) s o (inv LE (tmpl K) σ o))
      match bad with
      | o :: _ => some s!"op fails after {path}: {showOp o} -> {showR (inv LE (tmpl K) σ o)}; S: {showRr (Quintessence.Validation.V4.I6.step s o).1}"
      | [] =>
        if d = 0 then none else
        (Quintessence.Validation.V4.I6.ops s).findSome? fun o =>
          match inv LE (tmpl K) σ o with
          | .ok σ' _ _ => diag K (d - 1) σ' (path ++ [showOp o])
          | _ => none

def report (K d : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := diag K d σ₀ []
  let t1 ← IO.monoMsNow
  let e := explore LE (tmpl K) d σ₀
  let t2 ← IO.monoMsNow
  throw (IO.userError s!"RESULT K={K} d={d}: diag={r} ({t1 - t0} ms); explore={e} ({t2 - t1} ms)")

#eval report 2 1
#eval report 1 3

end Quintessence.Checker.I6.Eval
