import Quintessence.C44.Persist

/-!
# Model-C4.4: non-vacuity of the re-checked theorems (F-012)

Status: **Machine-checked** (kernel evaluation plus small proofs).

For each Model-C4.4 theorem with hypotheses, a **Model-C4.4-reachable** state (or
an admitted commit) on which every hypothesis holds and the conclusion has
content. The witnesses are F-011's `K_map` state `σK` (frozen `Map = 7`, sealed
with `put = 8`, `remove = 9`, own transition guard `T_KV = 10`), its `put`
successor, and the F-006/F-007/R4/R5 states re-run in `Checks.lean`.
-/

set_option maxRecDepth 100000

namespace Quintessence.C44.NV

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 Quintessence.C43.P2.KMapRun Quintessence.C43.Cex
open Quintessence.C44 (Step Steps Reachable)
open Quintessence.Persistence Quintessence.C44.Persist Quintessence.C44.Persist.Cex

/-- The state after `put(k, v)` on `σK`. -/
def σP : State Formula Query := tsys.apply tPut σK

theorem σP_step : Step σK σP := step_iff_tx.2 ⟨tPut, tPut_admissible, rfl⟩
theorem σP_reachable : Reachable σP := C44.Cex.σK_reachable.step σP_step

/-- **Inv-SEAL, Inv-FROZEN, `frozen_writer_set_fixed`, `frozen_noninterference`
(B-T3-seal, B-T3-frz, B-T8f) are not vacuous.** On the reachable `σK`: `Map = 7` is
frozen and has two `SEAL` facts; an own guard (`T_KV`) has `7` in its scope; and
the admitted step `σK → σP` changes `F|{7}` (a user fact of head 7 is inserted),
so every hypothesis of those theorems holds with a non-empty writer set. -/
theorem nv_frozen :
    Reachable σK ∧ Step σK σP ∧
    Fact.rel 7 1 .frozen [.str, .str] ∈ σK.F ∧ Fact.seal 7 8 ∈ σK.F ∧ Fact.seal 7 9 ∈ σK.F ∧
    Fact.guard 10 1 SELF (Formula.ren (substF [(MAPS, 7)]) TKV) ∈ σK.F ∧
    7 ∈ scope L0 (Formula.ren (substF [(MAPS, 7)]) TKV) ∧
    Fact.user 7 [sv 107, sv 118] ∈ σP.F ∧ Fact.user 7 [sv 107, sv 118] ∉ σK.F := by
  obtain ⟨_, _, h1, h2, h3, _⟩ := kmap_repaired_runs
  exact ⟨C44.Cex.σK_reachable, σP_step, h1, h2, h3, by decide, by decide, by decide, by decide⟩

/-- **Inv-STATE / MC-T21(c) (B-T5b, B-T21c) are not vacuous**: the reachable `s1`
holds an installed **state** constraint. -/
theorem nv_inv_state :
    Reachable s1 ∧ Fact.guard 9 1 SELF cState ∈ s1.F ∧ cState.stateC = true ∧
    C44.holds cState s1.F = true :=
  ⟨(C44.Cex.inv_state_attack_blocked_R).2.1, by decide, rfl,
    C44.inv_state_holds' (C44.Cex.inv_state_attack_blocked_R).2.1 (c := 9) (q := 1) (g := SELF)
      (by decide) rfl⟩

/-- **Inv-NORES (B-T2-nores) is not vacuous**: on the reachable `τ2`, the Ident
`8` is allocated, not genesis, and dead (its grant was revoked). -/
theorem nv_no_resurrection :
    Reachable τ2 ∧ 8 ∈ τ2.alloc ∧ 8 ∉ genesisIds ∧ 8 ∉ live L0 τ2.F :=
  ⟨(C44.Cex.nores_attack_blocked_R).2.2.2, by decide, by decide, by decide⟩

/-- **Inv-CONSENT, Inv-GPG, MC-T8′(b) (B-T8a, B-T8g-i, B-T8b) are not vacuous**:
the reachable `ρE2` holds a foreign guard `10` under the defined grant `9`. -/
theorem nv_foreign :
    Reachable ρE2 ∧ Fact.guard 10 2 9 noPost7 ∈ ρE2.F ∧ (9 : Nat) ≠ SELF ∧
    grantOf ρE2.F 9 = some ⟨1, 2, [7], .transition, 0, 0, true⟩ :=
  ⟨C44.Cex.ρE2_reachable_R, by decide, by decide, rfl⟩

/-- **MC-T7, MC-T9′(a, b) (B-T7, B-T9a, B-T9b) are not vacuous**: on the reachable
`Q1`, grant `10` is defined and revocable (so `sovereignty` applies to it), and on
`ρG1` guard `9` is defined under a foreign grant whose grantor owns the scope head
(so `removal_admitted` and `removal_by_grantor` apply). -/
theorem nv_sovereignty_removal :
    Reachable Q1 ∧ grantOf Q1.F 10 = some ⟨1, 2, [8], .transition, 100, 0, true⟩ ∧
    guardOf ρG1.F 9 = some (2, 8, noPost7) ∧ grantOf ρG1.F 8 = some ⟨1, 2, [7], .transition, 100, 0, true⟩ ∧
    owns ρG1.F 1 7 = true :=
  ⟨C44.Cex.Q1_reachable, rfl, rfl, rfl, rfl⟩

/-- **Inv-FRESH / Inv-NOABA for repaired meta-commits (B-T2-fresh, B-T2-noaba)
are not vacuous**: an admitted repaired batch with placeholders inside codes mints
four Idents. -/
theorem nv_minted : metaCommitR genesis 1 script [7, 8, 9, 10] = .ok σK [7, 8, 9, 10] :=
  C44.Cex.kmap_step

/-- **MC-T25 reachable form (B-T25) is not vacuous**: on the reachable `σK`,
`REL[7]` is defined with sorts `[Str, Str]`, and an `Int` tuple does not match. -/
theorem nv_atom_illsorted :
    Reachable σK ∧ relOf σK.F 7 = some (1, .frozen, [.str, .str]) ∧
    sortsMatch [.str, .str] [.int 0, .int 0] = false :=
  ⟨C44.Cex.σK_reachable, by decide, rfl⟩

/-- **MC-T26 (B-T26a–e) is not vacuous**: see `persist_kmap_crash` (a crash in
the commit after the `K_map` installation, on two concrete backends, recovering a
reachable state with a sealed frozen head) and `persist_cow_redo_same`. -/
theorem nv_persist :
    (∃ dK d r, SysReach tsys (fmReorder _) cowSt cowInit genesis dK σK ∧
      Quintessence.Persistence.SysReach tsys (fmReorder _) cowSt dK σK d r ∧ Reachable r ∧
      Fact.seal 7 8 ∈ r.F) :=
  let ⟨⟨dK, d, r, h1, h2, _, h3, _, h4⟩, _⟩ := persist_kmap_crash
  ⟨dK, d, r, h1, h2, h3, h4⟩

end Quintessence.C44.NV
