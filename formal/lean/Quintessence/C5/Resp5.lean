import Quintessence.C5.Vec5

/-!
# MC-T28(b) meta half / MC-T28(c) on C-5's Lean model: a fidelity gap (phase 7, RC-12/RC-30)

Status: **Machine-checked** counterexample (kernel `rfl`/`decide`) on `L5 Hs (cost5 Hs)`.

C-4.12 FS-6 (unchanged by C-5.4, §3.3 "Not affected") says a failed installation check returns
**`install(I)`, `I` a set of operation indices**, and that the label "carries no Ident" (C-4.5 S1,
repairing C-4.4's `install(C′)`, which revealed rolled-back guard Idents, R6 §3.1). MC-T28(b), meta
half, then says the whole failed result is the same for all admissible choices.

`C5/Core.lean`'s `installFails` returns the **guard Idents** `c` of the failing new guards (the
C-4.4 form). So on the current C5 model the meta half of MC-T28(b) is **false**: from the reachable
`ρG`, principal 2 installs a guard that is false at install time; the two admissible choices `[9]`
and `[10]` give `install [9]` and `install [10]`. The repair is the one C-4.12 made: return
operation indices (`guardIdx`). This is a model defect, not a spec defect (RECHECK spec issue 31).
-/

namespace Quintessence.C5.Resp
open Quintessence.C43 (Val Srt Str Ref PH SELF Kind Mode Struct genesisIds)
open Quintessence.C5.Vec (Lv St tt ρG ρG_step)

/-- A guard that is false at install time: `∃x:Ident. #7^post(x)` with relation 7 empty. -/
def post7 : Formula := .ex 0 .ident (.rel (.post 7) [.var 0])

/-- **MC-T28(b) meta half fails on the C5 model** (install label carries the rolled-back guard
Ident, which depends on the allocator choice). -/
theorem install_label_choice_dep5 :
    Reachable Lv ρG ∧ (∀ i ∈ genesisIds, i ∈ ρG.alloc) ∧
    admissibleMP Lv ρG [.installGuard post7 (.lit 8)] [9] = true ∧
    admissibleMP Lv ρG [.installGuard post7 (.lit 8)] [10] = true ∧
    metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [9] = .install [9] ∧
    metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [10] = .install [10] ∧
    9 ∉ ρG.alloc ∧
    metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [9] ≠
      metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [10] :=
  ⟨.tail (.refl _) (.mc 1 _ _ ρG_step), by decide, rfl, rfl, rfl, rfl, by decide, fun h => by rw [show metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [9] = .install [9] from rfl,
    show metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [10] = .install [10] from rfl] at h; cases h⟩

end Quintessence.C5.Resp
