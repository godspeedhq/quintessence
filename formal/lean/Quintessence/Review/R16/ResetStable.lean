import Quintessence.C5.L5

/-!
# R16: C-6's MO5 reset-stability test is not sound (review counterexample)

C-6 draft 1, Δ-P3 (ii), accepts an installed state constraint that mentions a volatile head
if every volatile reference is negative and lies outside IFP, TC, `#`, `Σ` and lets, and
claims `holds(c, F) → holds(c, reset(F))`. FS-4.3's local domain (R-DOM) is
`vals(S, refs(c)) ∪ consts ∪ mvals`, so deleting the volatile facts can shrink the domain
that `∃` ranges over.

Checked on the C-5 evaluator (`Quintessence.C5.eval`, R-DOM via `dom`), which C-6 leaves
unchanged for these constructs. Head 7 plays the volatile head `V`, head 8 a durable head `R`.
Evidence only about the C-5 evaluator; C-6 has no Lean model.
-/

namespace Quintessence.Review.R16

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def Hs (v : Str) : Str := (v ++ List.replicate 32 0).take 32

def P0 : Params := ⟨[], [], [], .prin 0, none⟩

/-- `c₁ := ∃x:Int. ¬V^post(x, x)`: one volatile reference, under one `¬`. -/
def c1 : Formula := .ex 0 .int (.neg (.rel (.post 7) [.var 0, .var 0]))

/-- `c₂ := (∃y:Int. ¬R^post(y)) ∧ ∀x:Int. ¬V^post(x, x)`: the volatile reference is
universal and negative; the domain loss hits the durable conjunct. -/
def c2 : Formula :=
  .conj (.ex 1 .int (.neg (.rel (.post 8) [.var 1])))
        (.all 0 .int (.neg (.rel (.post 7) [.var 0, .var 0])))

/-- Before the crash: `V = {(1, 2)}`. -/
def S1 : Struct := fun r => if r = .post 7 then [[.int 1, .int 2]] else []
/-- After `reset`: `V = ∅`. -/
def S1r : Struct := fun _ => []

/-- Before: `R = {(1)}`, `V = {(2, 3)}`. -/
def S2 : Struct := fun r =>
  if r = .post 7 then [[.int 2, .int 3]] else if r = .post 8 then [[.int 1]] else []
/-- After `reset`: `R = {(1)}`, `V = ∅`. -/
def S2r : Struct := fun r => if r = .post 8 then [[.int 1]] else []

theorem c1_not_reset_stable : eval Hs c1 S1 P0 = true ∧ eval Hs c1 S1r P0 = false :=
  ⟨rfl, rfl⟩

theorem c2_not_reset_stable : eval Hs c2 S2 P0 = true ∧ eval Hs c2 S2r P0 = false :=
  ⟨rfl, rfl⟩

end Quintessence.Review.R16
