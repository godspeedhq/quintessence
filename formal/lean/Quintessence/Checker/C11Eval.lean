import Quintessence.Checker.C11Tmpl

/-!
# A0–A6 checker: V4-C11 namespace fragment, interpreter runs (experimental timings, diagnostics)

**Experimental** (`#eval`, interpreter): not part of any proof. Each `#eval` raises an error whose
message is the result (the check script prints only error lines); a message that starts with
`RESULT` is a report.
-/

namespace Quintessence.Checker.C11.Eval

open Quintessence.C6
open Quintessence.Checker

def LE := L6E id (cost6 id)

def showR : Res6 → String
  | .ok _ _ _ => "ok" | .unknown => "unknown" | .malformed => "malformed" | .tooLarge => "tooLarge"
  | .forged => "forged" | .fail l => s!"fail {l}" | .inadmissible => "inadmissible"
  | .sealed H => s!"sealed {H}" | .dead I => s!"dead {I}" | .veto _ _ => "veto"

def eqA (a b : Option (Option Nat)) : Bool := decide (a = b)
def showOp (o : C11.Op) : String := toString (repr o)
def showOb (o : C11.Ob) : String := toString (repr o)
def showS (s : FS) : String := toString (repr s)

partial def diag (N : Nat) : Nat → St6 → List String → Option String
  | d, σ, path =>
    match alpha N σ with
    | none => some s!"alpha undefined after {path}"
    | some s =>
      let qs : List C11.Ob := ((List.range N).map C11.Ob.look ++
        (List.range (s.pend.length + 1)).flatMap (fun j => (List.range N).map (C11.Ob.crash j))).filter
        (fun q => !eqA (obsAns LE (tmpl N) σ q) (some (sobs s q)))
      match qs with
      | q :: _ => some s!"A4 fails after {path}: {showOb q}; S-state {showS s}"
      | [] =>
      let bad := (opsN N).filter (fun o => !opCheckR (tmpl N) s o (inv LE (tmpl N) σ o))
      match bad with
      | o :: _ => some s!"op fails after {path}: {showOp o} -> {showR (inv LE (tmpl N) σ o)}; S-state {showS s}"
      | [] =>
        if d = 0 then none else
        (opsN N).findSome? fun o =>
          match inv LE (tmpl N) σ o with
          | .ok σ' _ _ => diag N (d - 1) σ' (path ++ [showOp o])
          | _ => none

def report (N d : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := diag N d σ₀ []
  let t1 ← IO.monoMsNow
  let e := explore LE (tmpl N) d σ₀
  let t2 ← IO.monoMsNow
  throw (IO.userError s!"RESULT N={N} d={d}: diag={r} ({t1 - t0} ms); explore={e} ({t2 - t1} ms)")

#eval report 2 2
#eval report 2 3

end Quintessence.Checker.C11.Eval
