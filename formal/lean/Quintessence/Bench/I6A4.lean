import Quintessence.Bench.I6A4Defs
import Quintessence.Bench.EvalIxEq6

/-!
# Bench B3: bounded A4 for V4-I6's `read`, kernel-checked

Status: **Machine-checked** (`decide +kernel`; no `sorry`, no `native_decide`, no added axiom).
For the evaluator `evalQE6` and then, by `evalQE6_eq_evalQ6`, for the C-6 model's reference
evaluator `evalQ6`:
* `a4_K1_d2_i` (i = 0..13) and `a4_K1_init`: on one key, at every state reached by at most 2
  operations (217 states), the decoded answer of the template's `readQ` on `gam s` equals the
  S-level `read s k`;
* `a4_K2_d1`: the same on two keys, every state reached by at most 1 operation (25 states, 50 reads);
* `a4_*_ref`: the same statements with `evalQ6`;
* `a4_nonvacuous`: an evaluator that answers nothing fails the check.
What this does and does not establish against FS-14 A4: see `I6A4Defs.lean`.
-/

namespace Quintessence.Bench.I6A4.Check

open Quintessence.C6
open Quintessence.Validation.V4.I6 (St)
open Quintessence.Bench.IxEq (evalQE6 evalQE6_eq_evalQ6)

theorem evE : (evalQE6 id : Ev) = evalQ6 id := by
  funext q S P; exact evalQE6_eq_evalQ6 id q S P

theorem a4_nonvacuous : exploreA4 (fun _ _ _ => []) 0 (St.init 1) = false := by decide +kernel

theorem a4_K1_init : a4ok (evalQE6 id) (St.init 1) = true := by decide +kernel
theorem a4_K1_d2_0 : exploreA4At (evalQE6 id) 1 (St.init 1) 0 = true := by decide +kernel
theorem a4_K1_d2_1 : exploreA4At (evalQE6 id) 1 (St.init 1) 1 = true := by decide +kernel
theorem a4_K1_d2_2 : exploreA4At (evalQE6 id) 1 (St.init 1) 2 = true := by decide +kernel
theorem a4_K1_d2_3 : exploreA4At (evalQE6 id) 1 (St.init 1) 3 = true := by decide +kernel
theorem a4_K1_d2_4 : exploreA4At (evalQE6 id) 1 (St.init 1) 4 = true := by decide +kernel
theorem a4_K1_d2_5 : exploreA4At (evalQE6 id) 1 (St.init 1) 5 = true := by decide +kernel
theorem a4_K1_d2_6 : exploreA4At (evalQE6 id) 1 (St.init 1) 6 = true := by decide +kernel
theorem a4_K1_d2_7 : exploreA4At (evalQE6 id) 1 (St.init 1) 7 = true := by decide +kernel
theorem a4_K1_d2_8 : exploreA4At (evalQE6 id) 1 (St.init 1) 8 = true := by decide +kernel
theorem a4_K1_d2_9 : exploreA4At (evalQE6 id) 1 (St.init 1) 9 = true := by decide +kernel
theorem a4_K1_d2_10 : exploreA4At (evalQE6 id) 1 (St.init 1) 10 = true := by decide +kernel
theorem a4_K1_d2_11 : exploreA4At (evalQE6 id) 1 (St.init 1) 11 = true := by decide +kernel
theorem a4_K1_d2_12 : exploreA4At (evalQE6 id) 1 (St.init 1) 12 = true := by decide +kernel
theorem a4_K1_d2_13 : exploreA4At (evalQE6 id) 1 (St.init 1) 13 = true := by decide +kernel

theorem a4_K2_d1 : exploreA4 (evalQE6 id) 1 (St.init 2) = true := by decide +kernel

theorem a4_K1_init_ref : a4ok (evalQ6 id) (St.init 1) = true := evE ▸ a4_K1_init
theorem a4_K1_d2_0_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 0 = true := evE ▸ a4_K1_d2_0
theorem a4_K1_d2_1_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 1 = true := evE ▸ a4_K1_d2_1
theorem a4_K1_d2_2_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 2 = true := evE ▸ a4_K1_d2_2
theorem a4_K1_d2_3_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 3 = true := evE ▸ a4_K1_d2_3
theorem a4_K1_d2_4_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 4 = true := evE ▸ a4_K1_d2_4
theorem a4_K1_d2_5_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 5 = true := evE ▸ a4_K1_d2_5
theorem a4_K1_d2_6_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 6 = true := evE ▸ a4_K1_d2_6
theorem a4_K1_d2_7_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 7 = true := evE ▸ a4_K1_d2_7
theorem a4_K1_d2_8_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 8 = true := evE ▸ a4_K1_d2_8
theorem a4_K1_d2_9_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 9 = true := evE ▸ a4_K1_d2_9
theorem a4_K1_d2_10_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 10 = true := evE ▸ a4_K1_d2_10
theorem a4_K1_d2_11_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 11 = true := evE ▸ a4_K1_d2_11
theorem a4_K1_d2_12_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 12 = true := evE ▸ a4_K1_d2_12
theorem a4_K1_d2_13_ref : exploreA4At (evalQ6 id) 1 (St.init 1) 13 = true := evE ▸ a4_K1_d2_13
theorem a4_K2_d1_ref : exploreA4 (evalQ6 id) 1 (St.init 2) = true := evE ▸ a4_K2_d1

/-- The 14 first operations cover every branch of depth 2 from the one-key initial state. -/
theorem ops_K1_len : (Quintessence.Validation.V4.I6.ops (St.init 1)).length = 14 := by decide +kernel

end Quintessence.Bench.I6A4.Check
