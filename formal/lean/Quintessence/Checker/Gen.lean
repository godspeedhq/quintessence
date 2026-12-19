import Quintessence.Checker.Table

/-!
# A0–A6 checker: table generator (untrusted; interpreter)

**Engineering tool**, not part of any proof. `genTable` explores the checked invocations
breadth-first up to depth `d`, merges equal states, and returns the table of `Table.lean` with
every state written as `⟨σ₀.F ++ U, σ₀.alloc⟩` (it fails if a reached state does not have that
form: the templates checked here never mint and never change meta facts). `render` prints the
table as Lean source. The kernel re-checks every entry (`table_sound`), so nothing produced here
is trusted.
-/

namespace Quintessence.Checker.Gen

open Quintessence.C43 (Val)
open Quintessence.C5 (Logic5 Fact)
open Quintessence.C6

variable {S : TSys} (L : Logic5 Formula6 Query6) (K : Template6 S)

/-- The user-fact suffix of a state of the form `⟨σ₀.F ++ U, σ₀.alloc⟩`. -/
def suffix (σ : St6) : Option (List (Fact Formula6 Query6)) :=
  if σ.F.take K.σ₀.F.length = K.σ₀.F ∧ σ.alloc = K.σ₀.alloc then some (σ.F.drop K.σ₀.F.length)
  else none

def succs (σ : St6) : List (Option St6) :=
  match K.alpha σ with
  | none => []
  | some s => (K.dom s).map fun o => match inv L K σ o with
    | .ok σ' _ _ => some σ'
    | _ => none

/-- Breadth-first table: (depth, state) list, plus successor indices filled in a second pass. -/
partial def bfs (d : Nat) (frontier : List St6) (k : Nat) (acc : Array (Nat × St6)) : Array (Nat × St6) :=
  if k ≥ d then acc else
  let next := frontier.foldl (fun (fr, acc) σ =>
    (succs L K σ).foldl (fun (fr, acc) x => match x with
      | some σ' => if acc.any (fun e => decide (e.2 = σ')) then (fr, acc) else (fr ++ [σ'], acc.push (k + 1, σ'))
      | none => (fr, acc)) (fr, acc)) (([] : List St6), acc)
  bfs d next.1 (k + 1) next.2

def genTable (d : Nat) : Except String (List (Nat × List (Fact Formula6 Query6) × List (Option Nat))) := do
  let tab := bfs L K d [K.σ₀] 0 #[(0, K.σ₀)]
  tab.toList.mapM fun (k, σ) => do
    let U ← (suffix K σ).elim (.error "state not of the form σ₀.F ++ U") pure
    let sc := if k < d then (succs L K σ).map (fun x => x.bind fun σ' => tab.findIdx? (fun e => decide (e.2 = σ'))) else []
    pure (k, U, sc)

def rVal : Val → String
  | .int z => s!"(.int ({z}))"
  | .str l => s!"(.str {l.map UInt8.toNat})"
  | .id n => s!"(.id {n})"
  | _ => "(UNSUPPORTED)"

def rFact : Fact Formula6 Query6 → String
  | .user h vs => s!"Fact.user {h} [{", ".intercalate (vs.map rVal)}]"
  | _ => "UNSUPPORTED"

def rOpt : Option Nat → String
  | some j => s!"some {j}"
  | none => "none"

def render (name : String) (rows : List (Nat × List (Fact Formula6 Query6) × List (Option Nat))) : String :=
  let es := rows.map fun (k, U, sc) =>
    s!"  ⟨{k}, mkSt [{", ".intercalate (U.map rFact)}], [{", ".intercalate (sc.map rOpt)}]⟩"
  s!"def {name} : List Entry := [\n{",\n".intercalate es}]\n"

end Quintessence.Checker.Gen
