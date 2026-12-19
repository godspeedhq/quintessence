import Quintessence.Checker.C11Data
import Quintessence.Checker.Log

/-!
# A0–A6 checker: V4-C11 namespace template, kernel-checked bounded result (bound 2)

Status: **Machine-checked** (`decide +kernel` on the table of `C11Data.lean`, then `table_sound`;
`evalQE6` replaced by the reference `evalQ6` through `L6E_eq`). No `sorry`, no `native_decide`,
no added axiom.

* **`c11_N2_d2`**: two names; every run of at most 2 checked invocations from `σ₀` (13 distinct
  states, 17 enumerated operations per state, observers `look(n)` and `crash(j, n)` for every
  `j ≤` the number of pending ops) satisfies `ClausesAt` for `L6 id (cost6 id)`.
-/

set_option maxHeartbeats 0

namespace Quintessence.Checker.C11.Check

open Quintessence.C6
open Quintessence.Checker Quintessence.Checker.C11 Quintessence.Checker.C11.Data

abbrev LE := L6E id (cost6 id)
abbrev LR := L6 id (cost6 id)

theorem n2d2_head : headOK (tmpl 2) tN2d2 = true := by decide +kernel
theorem n2d2_len : tN2d2.length = 13 := by decide +kernel
theorem n2d2_0 : entriesOK LE (tmpl 2) 2 tN2d2 0 5 = true := by decide +kernel
theorem n2d2_1 : entriesOK LE (tmpl 2) 2 tN2d2 5 5 = true := by decide +kernel
theorem n2d2_2 : entriesOK LE (tmpl 2) 2 tN2d2 10 3 = true := by decide +kernel

/-- **V4-C11 namespace template, two names, bound 2** (reference evaluator). -/
theorem c11_N2_d2 : ∀ n σ, n ≤ 2 → Runs LR (tmpl 2) (tmpl 2).σ₀ n σ → ClausesAt LR (tmpl 2) σ := by
  rw [show LR = LE from (L6E_eq _ _).symm]
  exact table_sound LE (tmpl 2) (tableCheck_of _ _ n2d2_head (n2d2_len ▸ (entriesOK_append _ _ (entriesOK_append _ _ n2d2_0 n2d2_1) n2d2_2)))

end Quintessence.Checker.C11.Check

#eval Quintessence.Checker.logAxioms [``Quintessence.Checker.C11.Check.c11_N2_d2]
