import Quintessence.Checker.I6Data
import Quintessence.Checker.Log

/-!
# A0–A6 checker: V4-I6, kernel-checked bounded results

Status: **Machine-checked** (`decide +kernel` on the table of `I6Data.lean`, then
`table_sound`; the evaluator `evalQE6` is replaced by the C-6 model's reference `evalQ6` through
`L6E_eq`). No `sorry`, no `native_decide`, no added axiom.

* **`i6_K1_d2`**: one key; every run of at most 2 checked invocations from `σ₀` (38 distinct
  states) satisfies `ClausesAt` (restricted A1(ii), A2, A3(a)(b), A4, A5) for the C-6 model's
  logic `L6 id (cost6 id)`.
* **`i6_K2_d1`**: two keys, every run of at most 1 invocation (11 distinct states).
-/

set_option maxHeartbeats 0

namespace Quintessence.Checker.I6.Check

open Quintessence.C6
open Quintessence.Checker Quintessence.Checker.I6 Quintessence.Checker.I6.Data

abbrev LE := L6E id (cost6 id)
abbrev LR := L6 id (cost6 id)

theorem k1d2_head : headOK (tmpl 1) tK1d2 = true := by decide +kernel
theorem k1d2_len : tK1d2.length = 38 := by decide +kernel
theorem k1d2_a : entriesOK LE (tmpl 1) 2 tK1d2 0 5 = true := by decide +kernel
theorem k1d2_b : entriesOK LE (tmpl 1) 2 tK1d2 5 5 = true := by decide +kernel
theorem k1d2_c : entriesOK LE (tmpl 1) 2 tK1d2 10 5 = true := by decide +kernel
theorem k1d2_d : entriesOK LE (tmpl 1) 2 tK1d2 15 5 = true := by decide +kernel
theorem k1d2_e : entriesOK LE (tmpl 1) 2 tK1d2 20 5 = true := by decide +kernel
theorem k1d2_f : entriesOK LE (tmpl 1) 2 tK1d2 25 5 = true := by decide +kernel
theorem k1d2_g : entriesOK LE (tmpl 1) 2 tK1d2 30 5 = true := by decide +kernel
theorem k1d2_h : entriesOK LE (tmpl 1) 2 tK1d2 35 3 = true := by decide +kernel

theorem k1d2_table : tableCheck LE (tmpl 1) 2 tK1d2 = true :=
  tableCheck_of _ _ k1d2_head (k1d2_len ▸
    entriesOK_append _ _ (entriesOK_append _ _ (entriesOK_append _ _ (entriesOK_append _ _
      (entriesOK_append _ _ (entriesOK_append _ _ (entriesOK_append _ _ k1d2_a k1d2_b) k1d2_c) k1d2_d)
        k1d2_e) k1d2_f) k1d2_g) k1d2_h)

/-- **V4-I6, one key, bound 2** (reference evaluator). -/
theorem i6_K1_d2 : ∀ n σ, n ≤ 2 → Runs LR (tmpl 1) (tmpl 1).σ₀ n σ → ClausesAt LR (tmpl 1) σ := by
  rw [show LR = LE from (L6E_eq _ _).symm]; exact table_sound LE (tmpl 1) k1d2_table

theorem k2d1_head : headOK (tmpl 2) tK2d1 = true := by decide +kernel
theorem k2d1_len : tK2d1.length = 11 := by decide +kernel
theorem k2d1_a : entriesOK LE (tmpl 2) 1 tK2d1 0 6 = true := by decide +kernel
theorem k2d1_b : entriesOK LE (tmpl 2) 1 tK2d1 6 5 = true := by decide +kernel

/-- **V4-I6, two keys, bound 1** (reference evaluator). -/
theorem i6_K2_d1 : ∀ n σ, n ≤ 1 → Runs LR (tmpl 2) (tmpl 2).σ₀ n σ → ClausesAt LR (tmpl 2) σ := by
  rw [show LR = LE from (L6E_eq _ _).symm]; exact table_sound LE (tmpl 2) (tableCheck_of _ _ k2d1_head (k2d1_len ▸ entriesOK_append _ _ k2d1_a k2d1_b))

end Quintessence.Checker.I6.Check

#eval Quintessence.Checker.logAxioms [``Quintessence.Checker.I6.Check.i6_K1_d2, ``Quintessence.Checker.I6.Check.i6_K2_d1]
