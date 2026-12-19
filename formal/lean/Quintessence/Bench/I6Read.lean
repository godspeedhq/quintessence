import Quintessence.Bench.I6States
import Quintessence.Bench.EvalIxEq6

/-!
# Bench B1: V4-I6 `readQ` on a 21-fact state, kernel-checked

Status: **Machine-checked** (`decide +kernel` on `evalQE6`, then the proved equality
`evalQE6_eq_evalQ6`; no `sorry`, no `native_decide`, no added axiom).

* `readE_S20`, `readE_S20b`, `readE_S20o`: the equality-guarded evaluator returns, for each of
  the eight keys of `S20` (21 facts; `S20b`/`S20o`: 22 facts), exactly the expected `read`
  tuple (`I6States.exp20*`, derived by hand from the template's `read` clauses).
* `readQ_S20`, `readQ_S20b`, `readQ_S20o`: **the same statements for the C-6 model's reference
  evaluator `evalQ6`**, by rewriting with `evalQE6_eq_evalQ6`. No `#eval` result is used.

So the template's eight-row `read` query, evaluated by the C-6 model's own semantics, returns
the template's intended answer on every outcome class, including both availability rows.
-/

namespace Quintessence.Bench.I6.Read

open Quintessence.C43 (Val Struct)
open Quintessence.C6
open Quintessence.Bench.IxEq (evalQE6 evalQE6_eq_evalQ6)
open Quintessence.Validation.V4.I6.Queries (readQ i P)

theorem readE_S20 : keys20.map (fun k => evalQE6 id readQ S20 (P [i k])) = exp20 := by
  decide +kernel

theorem readE_S20b : keys20.map (fun k => evalQE6 id readQ S20b (P [i k])) = exp20b := by
  decide +kernel

theorem readE_S20o : keys20.map (fun k => evalQE6 id readQ S20o (P [i k])) = exp20o := by
  decide +kernel

theorem readQ_S20 : keys20.map (fun k => evalQ6 id readQ S20 (P [i k])) = exp20 := by
  simpa only [evalQE6_eq_evalQ6] using readE_S20

theorem readQ_S20b : keys20.map (fun k => evalQ6 id readQ S20b (P [i k])) = exp20b := by
  simpa only [evalQE6_eq_evalQ6] using readE_S20b

theorem readQ_S20o : keys20.map (fun k => evalQ6 id readQ S20o (P [i k])) = exp20o := by
  simpa only [evalQE6_eq_evalQ6] using readE_S20o

end Quintessence.Bench.I6.Read
