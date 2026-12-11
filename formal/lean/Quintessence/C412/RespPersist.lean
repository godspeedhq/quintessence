import Quintessence.C411.Persist

/-!
# C-4.12: the FA-7 and FS-16.4-fifth-bullet necessity vectors on the corrected machine (`tsysC`)

Status: **Machine-checked.**

C45's `Cex.rollback_loses_ack`, `Cex.background_loses_ack` are stated on `tsys5` (L0 machine).
Here they are re-instantiated on F-024's `C411.Persist.tsysC` (`invoke L0C`, `metaCommitRL L0C`,
`Valid := C410.Reachable`). The committed state is `C49.Cex.sV` (principal 1 registers `V = 7`,
admitted on the corrected machine, `C411.Persist.Cex.tReg_res`); `genesis` is not a corrected-machine
successor of it (`7 ∈ sV.alloc`, Alloc only grows: `C411.Persist.steps_alloc_monoC`).

* `rollback_loses_ackC` — rows C-16.5-FA7, B-FA7;
* `background_loses_ackC` — rows C-16.4-SERIAL, B-S4.
Both hold for **every** `Correct` backend; `rollback_loses_ackC_instance` discharges the
hypotheses for copy-on-write under FM-R (non-vacuity).
-/

namespace Quintessence.C412.Persist

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.Persistence
open Quintessence.C411.Persist
open Quintessence.C411.Persist.Cex (tReg tReg_res)
open Quintessence.C49.Cex (sV)
open Quintessence.C44.Persist (cowSt cowInit fmReorder_flush)

theorem tReg_adm : tsysC.Admissible tReg genesis := (tsysC_admissible_iff _ _).2 ⟨_, tReg_res⟩
theorem tReg_apply : tsysC.apply tReg genesis = sV := tsysC_apply_ok tReg_res

theorem sV_alloc : 7 ∈ sV.alloc := by decide

theorem genesis_not_after_sV : ¬ Quintessence.C410.Steps sV genesis := by
  intro h
  have := steps_alloc_monoC h 7 sV_alloc
  simp [genesis, genesisIds] at this

/-- **FA-7 is necessary, on the corrected machine** (C45 `Cex.rollback_loses_ack` on `tsysC`). -/
theorem rollback_loses_ackC {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ sV) dev) :
    SysReach tsysC fm M d₀ genesis dev.dur sV ∧ M.recover dev.dur = some sV ∧
    M.recover d₀ = some genesis ∧ ¬ Quintessence.C410.Steps sV genesis := by
  have r1 : SysReach tsysC fm M d₀ genesis dev.dur sV := by
    have := SysReach.commit (T := tsysC) (fm := fm) (M := M) .init tReg_adm (by rw [tReg_apply]; exact hx)
    rwa [tReg_apply] at this
  exact ⟨r1, (persist_safeC hC h0c h0r r1).2.1, h0r, genesis_not_after_sV⟩

/-- **The FS-16.4 fifth bullet is necessary, on the corrected machine** (C45
`Cex.background_loses_ack` on `tsysC`). -/
theorem background_loses_ackC {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ sV) dev)
    {bg : Dev V} (hbg : Exec fm ⟨dev.dur, []⟩ (M.prog dev.dur genesis) bg) :
    SysReach tsysC fm M d₀ genesis dev.dur sV ∧ M.clean bg.dur ∧ M.recover bg.dur = some genesis ∧
    ¬ Quintessence.C410.Steps sV genesis := by
  obtain ⟨r1, h1, _, h3⟩ := rollback_loses_ackC hC h0c h0r hx
  obtain ⟨_, _, hcl⟩ := persist_safeC hC h0c h0r r1
  obtain ⟨_, h4, h5⟩ := hC.complete _ _ _ _ hcl h1 hbg
  exact ⟨r1, h4, h5, h3⟩

/-- Non-vacuity: copy-on-write under FM-R reaches the configuration `(dev, sV)`. -/
theorem rollback_loses_ackC_instance :
    ∃ dev, Exec (fmReorder _) ⟨cowInit, []⟩ (cowSt.prog cowInit sV) dev ∧
      SysReach tsysC (fmReorder _) cowSt cowInit genesis dev.dur sV := by
  obtain ⟨dev, hx⟩ := exec_exists (fmReorder_flush _) (cowSt.prog cowInit sV) ⟨cowInit, []⟩
  refine ⟨dev, hx, ?_⟩
  have := SysReach.commit (T := tsysC) (fm := fmReorder _) (M := cowSt) .init tReg_adm (by rw [tReg_apply]; exact hx)
  rwa [tReg_apply] at this

end Quintessence.C412.Persist
