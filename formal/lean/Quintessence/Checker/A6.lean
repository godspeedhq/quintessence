import Quintessence.Checker.I6Tmpl
import Quintessence.Checker.Log
import Quintessence.C6.RunLen6

/-!
# A0–A6 checker: A6 wiring to `gradeCoop6L`

Status: **Machine-checked** wiring and soundness; the demonstration is **Machine-checked** for the
stated toy inputs only.

FS-14 A6 is FS-12.9 against **every** reference R (A6-w, observer bound), in μ and χ. A checker
can only grade given pairs (R, run). This file wires C-6's faithful per-run check for μ = wc,
χ = coop, `C6.Coop.gradeCoop6L` (Fix 99's run-length test included), to a `Template6`:

* `A6Wire K` — a coop template `CoopT6` for K (its `σ₀`, principal and `V_K` must be K's), a
  reference model R, the constants `cw`, `c`, `g`, and a finite list of S-runs;
* `a6check`, **`a6check_sound`**: the wiring agrees with K, and every listed run passes
  `gradeCoop6L` (so `gradeCoop6L_sound`/`gradeCoop6_sound` give the per-record bounds).
* `i6Coop`, `unitRef`, **`a6_I6_demo`**: V4-I6 with a toy unit-cost reference (time = wlive =
  space = 1 per step) on two one-step runs (kernel); the two-run list `i6Wire` (a two-step run
  included) only by `#eval` [Experimental]: the kernel check of the two-step run was killed at
  8000 MB (the post-state is passed on unevaluated, as in `Table.lean`'s note). The reference is not V4-I6's challenge reference, which
  the repository does not have as a `RefModel`; the demonstration shows that the wiring runs
  end to end in the kernel, not that V4-I6 meets A6.
Not covered: μ ≠ wc, χ = nc (`gradeNc6L` exists and can be wired the same way), "every R".
-/

set_option maxHeartbeats 0

namespace Quintessence.Checker.A6

open Quintessence.C43 (Val)
open Quintessence.C5 (AVal Res)
open Quintessence.C6
open Quintessence.C6.Coop
open Quintessence.C45Cost (SStep SRun RefModel StepCharge wRep SArg)
open Quintessence.Checker

variable {S : TSys}

structure A6Wire (K : Template6 S) where
  coop : CoopT6
  R : RefModel
  cw : Nat
  c : Nat
  g : Nat → Nat
  runs : List SRun

def a6check {K : Template6 S} (W : A6Wire K) : Bool :=
  decide (W.coop.σ₀ = K.σ₀) && decide (W.coop.p = K.p) && decide (W.coop.VK = K.VK) &&
  W.runs.all (gradeCoop6L id W.R W.coop W.cw W.c W.g)

/-- **Soundness of the A6 wiring.** -/
theorem a6check_sound {K : Template6 S} {W : A6Wire K} (h : a6check W = true) :
    W.coop.σ₀ = K.σ₀ ∧ W.coop.p = K.p ∧ W.coop.VK = K.VK ∧
    ∀ ρ ∈ W.runs,
      (W.R.exec (wRep W.R (induced6 id W.coop W.coop.σ₀ ρ)) (induced6 id W.coop W.coop.σ₀ ρ)).length =
        (induced6 id W.coop W.coop.σ₀ ρ).length ∧
      gradeCoop6 id W.R W.coop W.cw W.c W.g ρ = true := by
  simp only [a6check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun ρ hρ => gradeCoop6L_sound id (h4 ρ hρ)⟩

/-! ## Demonstration on V4-I6 (toy reference) -/

/-- Operation indices: `0 B.put`, `1 B.delete`, `2 override`, `3 hide`, `4 retether`,
`5 release`, `6..9` the toggles (programs `21..30`); arguments are passed as atoms. -/
def i6Coop : CoopT6 where
  σ₀ := I6.σ₀
  p := I6.pK
  tau := fun n => if n < 10 then some (21 + n) else none
  obsQ := fun _ => none
  inp := fun _ vs => vs.map AVal.atom
  WK := fun _ _ _ => []
  VK := I6.heads
  aSize := fun σ => σ.F.length
  labelIn := fun _ r => match r with | .fail _ => true | _ => false

/-- A toy reference: one unit of time, live words and space per step. -/
def unitRef : RefModel := ⟨fun _ ρ => ρ.map (fun _ => ⟨1, 1, 1, 1⟩)⟩

def runA : SRun := [⟨6, []⟩, ⟨7, []⟩]
def runB : SRun := [⟨0, [.val (.int 1), .val (.str [1])]⟩]

def i6Wire : A6Wire (I6.tmpl 1) := ⟨i6Coop, unitRef, 64, 1000000, fun _ => 1, [runA, runB]⟩
def i6Wire1 : A6Wire (I6.tmpl 1) := ⟨i6Coop, unitRef, 64, 1000000, fun _ => 1, [[⟨6, []⟩], runB]⟩

/-- [Experimental] interpreter value of the two-run wiring check (not used in any proof). -/
def demoEval : IO Unit := do
  let t0 ← IO.monoMsNow
  let b := a6check i6Wire
  let t1 ← IO.monoMsNow
  throw (IO.userError s!"RESULT a6check i6Wire = {b} ({t1 - t0} ms)")

-- `#eval demoEval` (diagnostic; it reports through an error line, so it is disabled in this proof file)

theorem a6check_I6_demo : a6check i6Wire1 = true := by decide +kernel

/-- **A6 wiring, V4-I6, toy reference, two one-step runs** (`downB`; `B.put(0, 1)`), kernel. -/
theorem a6_I6_demo : ∀ ρ ∈ i6Wire1.runs,
    gradeCoop6 id i6Wire1.R i6Wire1.coop i6Wire1.cw i6Wire1.c i6Wire1.g ρ = true :=
  fun ρ h => ((a6check_sound a6check_I6_demo).2.2.2 ρ h).2

end Quintessence.Checker.A6

#eval Quintessence.Checker.logAxioms [``Quintessence.Checker.A6.a6check_sound, ``Quintessence.Checker.A6.a6_I6_demo]
