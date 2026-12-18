import Quintessence.C5.Vec5

/-!
# RC-31: MC-T9′(a)–(c) vectors B-T9a, B-T9b, B-T9c on L₅/E₅ (phase 10)

Spec: `foundations/candidates/C-5.4.md` §3.3 RC-31 (FS-6 text unchanged; model rebuild). The
generic statements are the phase-6 ports `G.removal_admitted` (MC-T9′(a)), `G.removal_by_grantor`
(MC-T9′(b)) and `G.no_store_wide_brick` (MC-T9′(c)) in `Frozen.lean`; their hypotheses and
conclusions are C-4.12's `C44.removal_admitted`, `C44.removal_by_grantor`,
`C44.no_store_wide_brick` with C-4.12's repaired `metaCommitR` replaced by C-5's `metaCommitP`
(same FS-6 text; `[.base (.removeGuard (.lit c))]` ↦ `[.removeGuard (.lit c)]`).

Vectors, from the reachable state `ρG1` of B-T8g-i (relation 7 owned by principal 1, revocable
transition grant 8 from 1 to 2 over `[7]`, guard 9 installed by 2 under grant 8):

* **B-T9a**: the installer 2 removes guard 9 (`removal_admitted`), by `rfl` and via the generic
  theorem;
* **B-T9b**: the grantor 1, who owns head 7 of the guard's scope, removes guard 9
  (`removal_by_grantor`); revoking grant 8 removes the grant and its guard (MC-T7);
* a third principal 3 is refused (`unauthorized 0`);
* **B-T9c**: some admitted commit changes `ρG1` (`no_store_wide_brick`).
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Quintessence.C5.Vec

open Quintessence.C43 (Val Srt Str Ref PH SELF Kind Mode GrantP)

def ρG0 : St := ⟨ρG.F, ρG1.alloc⟩

theorem ρG1_reachable : Reachable Lv ρG1 :=
  .tail (.tail (.refl _) (.mc 1 _ _ ρG_step)) (.mc 2 _ _ p11_second_guard5.2.1)

/-- **B-T9a, B-T9b, B-T9c on C-5/E₅.** -/
theorem t9_vectors5 :
    Reachable Lv ρG1 ∧
    metaCommitP Lv ρG1 2 [.removeGuard (.lit 9)] [] = .ok ρG0 [] ∧
    metaCommitP Lv ρG1 1 [.removeGuard (.lit 9)] [] = .ok ρG0 [] ∧
    metaCommitP Lv ρG1 3 [.removeGuard (.lit 9)] [] = .unauthorized 0 ∧
    metaCommitP Lv ρG1 1 [.revoke (.lit 8)] [] = .ok ⟨[.rel 7 1 .owner [.ident]], ρG1.alloc⟩ [] ∧
    ∃ σ', Step Lv ρG1 σ' ∧ σ' ≠ ρG1 :=
  ⟨ρG1_reachable, rfl, rfl, rfl, rfl, G.no_store_wide_brick Lv ρG1⟩

/-- B-T9a through the generic MC-T9′(a) (`G.removal_admitted`): its hypotheses hold at `ρG1`. -/
theorem t9a_generic5 :
    metaCommitP Lv ρG1 2 [.removeGuard (.lit 9)] [] =
      .ok ⟨ρG1.F.filter (fun f => decide (f ≠ .guard 9 2 8 noPost7)), ρG1.alloc⟩ [] :=
  G.removal_admitted Lv ρG1 (q := 2) (g := 8) (κ := noPost7) rfl (Or.inl (by decide))

/-- B-T9b through the generic MC-T9′(b) (`G.removal_by_grantor`). -/
theorem t9b_generic5 :
    metaCommitP Lv ρG1 1 [.removeGuard (.lit 9)] [] =
      .ok ⟨ρG1.F.filter (fun f => decide (f ≠ .guard 9 2 8 noPost7)), ρG1.alloc⟩ [] :=
  G.removal_by_grantor Lv ρG1 (q := 2) (g := 8) (κ := noPost7) (e := ⟨1, 2, [7], .transition, 100, 0, true⟩)
    rfl (by decide) rfl rfl (x := 7) (by decide) (by decide) rfl

end Quintessence.C5.Vec
