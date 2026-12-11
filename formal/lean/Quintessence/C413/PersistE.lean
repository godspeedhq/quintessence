import Quintessence.C413.PersistL
import Quintessence.C413.DepE
import Quintessence.C412.CostCex
import Quintessence.C411.Setext

/-!
# F-026, part 3: MC-T26 (a)–(h′) on the **L0E machine** (`tsysE := tsysL L0E`), closing L-91

Status: **Machine-checked.**

* `tsysE` — C-4.5's `T44` over `invoke L0E`, `metaCommitRL L0E`, `Valid := C412.E.Reachable`;
  `committed_iff_reachableE`, `step_iff_txE`;
* MC-T2b(b′)/(c) on L0E (L-87, partly): `meta_setextRE`, `same_state_same_resultE`,
  `same_state_same_result_metaE`; hence `setextL_L0E`, and `tsysE_respects`;
* (a) `persist_safeE`; (b) `persist_ack_durableE`; (c) `persist_no_reABAE`, `persist_minted_freshE`,
  `persist_no_resurrectionE`; (d) `persist_reachable_iffE`, `persist_backend_independentE`;
  (e) `persist_cow_instanceE`, `persist_redo_instanceE`; (f) `persist_crash_eventE`;
  (g) `persist_safe_eqE`, `persist_no_reABA_eqE`, `persist_crash_event_eqE`;
  (h) `serial_D2E'`, `trace_sysReachE`; (h′) `serial_D2_eqE`;
* FA-7 / FS-16.4 fifth bullet on L0E: `rollback_loses_ackE`, `background_loses_ackE`,
  `rollback_loses_ackE_instance`;
* non-vacuity: `Cex.tsysE_run_sS` (a cow/FM-R run reaching F-023's `sS`), `Cex.tsysE_ne_tsys5`,
  and **`Cex.tsysE_ne_tsysC`**: at the L0E-reachable state `o3` (R10 O-1) the honest `put(5)` is
  admissible in `tsysE` and not in `tsysC`; `Cex.tsysE_run_o4` is a cow/FM-R run of `tsysE`
  that commits it. So the L0E instance is not the L0C one renamed, and (a)–(h′) are exercised on
  a state where the two machines differ.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C413.PersistE

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.Persistence
open Quintessence.C48
open Quintessence.C45.Persist (Respects StEq stEq_equiv CorrectEq RecE Trace)
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL)
open Quintessence.C412 (L0E)
open Quintessence.C413.PersistL

/-! ## MC-T2b(b′), (c) on L0E -/

/-- **MC-T2b(b′), meta-commits, on L0E** (FS-6 reads no cost: `metaCommitRL_L0E`). -/
theorem meta_setextRE {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (metaCommitRL L0E σ1 p ops M) (metaCommitRL L0E σ2 p ops M) := by
  rw [Quintessence.C412.WC.metaCommitRL_L0E]
  exact Quintessence.C411.meta_setextRC hF hA p ops M

/-- **MC-T2b(c), invocations, on L0E.** -/
theorem same_state_same_resultE {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : ReachableL L0E σ1) (_h2 : ReachableL L0E σ2) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0E σ1 p o args w zf) (invoke L0E σ2 p o args w zf) :=
  DepE.invoke_setextE hF hA p o args w zf

/-- **MC-T2b(c), meta-commits, on L0E.** -/
theorem same_state_same_result_metaE {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : ReachableL L0E σ1) (_h2 : ReachableL L0E σ2) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (metaCommitRL L0E σ1 p ops M) (metaCommitRL L0E σ2 p ops M) :=
  meta_setextRE hF hA p ops M

theorem setextL_L0E : SetextL L0E :=
  ⟨fun hF hA p o args w zf => DepE.invoke_setextE hF hA p o args w zf,
   fun hF hA p ops M => meta_setextRE hF hA p ops M⟩

/-! ## The transition system -/

/-- **`tsysE`**: C-4.5's `T44` over the L0E machine. -/
abbrev tsysE : TSys := tsysL L0E
abbrev resultE := resultL L0E
abbrev mintsOfE := mintsOfL L0E

theorem step_iff_txE {σ σ' : St} : Quintessence.C412.E.Step σ σ' ↔ ∃ t, tsysE.Admissible t σ ∧ tsysE.apply t σ = σ' :=
  step_iff_txL

theorem committed_iff_stepsE {σ σ' : St} : tsysE.Committed σ σ' ↔ Quintessence.C412.E.Steps σ σ' :=
  committed_iff_stepsL

/-- `tsysE.Committed genesis σ ↔ C412.E.Reachable σ`. -/
theorem committed_iff_reachableE (σ : St) : tsysE.Committed genesis σ ↔ Quintessence.C412.E.Reachable σ :=
  committed_iff_reachableL σ

theorem tsysE_preserves : tsysE.Preserves := tsysL_preserves

theorem tsysE_respects : Respects tsysE StEq := tsysL_respects setextL_L0E

section Mech
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(a)** on L0E. -/
theorem persist_safeE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysE fm M d₀ genesis d σ) :
    Quintessence.C412.E.Reachable σ ∧ M.recover d = some σ ∧ M.clean d :=
  persist_safeL hC h0c h0r h

/-- **MC-T26(b)** on L0E. -/
theorem persist_ack_durableE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysE fm M d₀ genesis d σ)
    (h' : SysReach tsysE fm M d σ d' σ') : Quintessence.C412.E.Steps σ σ' :=
  persist_ack_durableL hC h0c h0r h h'

/-- **MC-T26(c), external no-ABA**, on L0E. -/
theorem persist_no_reABAE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysE fm M d₀ genesis d σ)
    (h' : SysReach tsysE fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  persist_no_reABAL hC h0c h0r h h'

/-- **MC-T26(c), minted fresh**, on L0E. -/
theorem persist_minted_freshE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ σ1 σ2 σ' : St} (h : SysReach tsysE fm M d₀ genesis d σ)
    {t : Tx} (h1 : Quintessence.C412.E.Steps σ σ1) (ht : resultE t σ1 = some σ2)
    (h2 : Quintessence.C412.E.Steps σ2 σ') :
    ∀ z ∈ mintsOfE t σ1, z ∉ σ.alloc ∧ z ∈ σ'.alloc :=
  persist_minted_freshL hC h0c h0r h h1 ht h2

/-- **MC-T26(c), external no-resurrection**, on L0E (`live L0E = live L0`). -/
theorem persist_no_resurrectionE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysE fm M d₀ genesis d σ)
    (h' : SysReach tsysE fm M d σ d' σ') {i : Nat} (ha : i ∈ σ.alloc) (hg : i ∉ genesisIds)
    (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F := by
  rw [← Quintessence.C412.WC.live_L0E] at hl ⊢
  exact persist_no_resurrectionL hC h0c h0r h h' ha hg hl

/-- **MC-T26(d), completeness**, on L0E. -/
theorem persist_reachable_iffE (hC : Correct fm M) (hs : FlushCanSucceed fm)
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis) (σ : St) :
    (∃ d, SysReach tsysE fm M d₀ genesis d σ) ↔ Quintessence.C412.E.Reachable σ :=
  persist_reachable_iffL hC hs h0c h0r σ

/-- **MC-T26(f)** on L0E. -/
theorem persist_crash_eventE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysE fm M d₀ genesis d σ) :
    (∀ t, tsysE.Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d (tsysE.apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (M.recover dev.dur = some σ ∨ M.recover dev.dur = some (tsysE.apply t σ)) ∧
      (M.ackAt d (tsysE.apply t σ) ≤ k → M.recover dev.dur = some (tsysE.apply t σ)) ∧
      ∀ r, M.recover dev.dur = some r → SysReach tsysE fm M d₀ genesis dev.dur r ∧
        Quintessence.C412.E.Reachable r) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ M.recover dev.dur = some σ ∧ SysReach tsysE fm M d₀ genesis dev.dur σ) :=
  persist_crash_eventL hC h0c h0r h

/-- **MC-T26(h)** (`serial_D2`) on L0E. -/
theorem serial_D2E' (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsysE) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ M.clean d ∧ M.recover d = some σ ∧ Quintessence.C412.E.Reachable σ ∧
      a ≤ rest.length :=
  serial_D2L hC h0c h0r h

/-- **Projection** (`trace_sysReach`) on L0E. -/
theorem trace_sysReachE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsysE) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach tsysE fm M d₀ genesis d σ ∧ M.clean d ∧
      M.recover d = some σ ∧ Quintessence.C412.E.Reachable σ ∧ a ≤ rest.length :=
  trace_sysReachL hC h0c h0r h

/-- **MC-T26(g)(ii) `persist_safe_eq`** on L0E. -/
theorem persist_safe_eqE (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysE fm M d₀ genesis d σ) :
    M.clean d ∧ RecE StEq M d σ ∧ ∃ σ₁, StEq σ σ₁ ∧ Quintessence.C412.E.Reachable σ₁ :=
  persist_safe_eqL setextL_L0E hC h0c h0r h

/-- **MC-T26(g)(ii) `persist_no_reABA_eq`** on L0E. -/
theorem persist_no_reABA_eqE (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysE fm M d₀ genesis d σ)
    (h' : SysReach tsysE fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  persist_no_reABA_eqL setextL_L0E hC h0c h0r h h'

/-- **MC-T26(g)(ii) `persist_crash_event_eq`** on L0E. -/
theorem persist_crash_event_eqE (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysE fm M d₀ genesis d σ) :
    (∀ t, tsysE.Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d (tsysE.apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (RecE StEq M dev.dur σ ∨ RecE StEq M dev.dur (tsysE.apply t σ)) ∧
      (M.ackAt d (tsysE.apply t σ) ≤ k → RecE StEq M dev.dur (tsysE.apply t σ))) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ RecE StEq M dev.dur σ) :=
  persist_crash_event_eqL setextL_L0E hC h0c h0r h

/-- **MC-T26(h′) `serial_D2_eq`** on L0E. -/
theorem serial_D2_eqE (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat}
    (h : Quintessence.C47.Block.TraceE (T := tsysE) StEq fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach tsysE fm M d₀ genesis d σ ∧ M.clean d ∧ RecE StEq M d σ ∧
      (∃ σ₁, StEq σ σ₁ ∧ Quintessence.C412.E.Reachable σ₁) ∧ a ≤ rest.length :=
  serial_D2_eqL setextL_L0E hC h0c h0r h

end Mech

/-- **MC-T26(d), backend independence**, on L0E. -/
theorem persist_backend_independentE {V₁ V₂ : Type} {fm₁ : FailureModel V₁} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism St V₁} {M₂ : Mechanism St V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁) (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V₁} {d₂ : Img V₂} (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some genesis)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some genesis) (σ : St) :
    (∃ d, SysReach tsysE fm₁ M₁ d₁ genesis d σ) ↔ (∃ d, SysReach tsysE fm₂ M₂ d₂ genesis d σ) :=
  persist_backend_independentL h₁ hs₁ h₂ hs₂ c₁ r₁ c₂ r₂ σ

open Quintessence.C44.Persist (cowSt redoSt cowInit redoInit cowSt_correct redoSt_correct fmReorder_flush)

/-- **MC-T26(e)**, copy-on-write, on L0E. -/
theorem persist_cow_instanceE :
    Correct (fmReorder _) cowSt ∧ FlushCanSucceed (fmReorder (CBlk C44.Persist.Blk)) ∧
    cowSt.clean cowInit ∧ cowSt.recover cowInit = some genesis ∧
    ∀ σ, (∃ d, SysReach tsysE (fmReorder _) cowSt cowInit genesis d σ) ↔ Quintessence.C412.E.Reachable σ :=
  persist_cow_instanceL

/-- **MC-T26(e)**, redo log, on L0E. -/
theorem persist_redo_instanceE :
    Correct (fmReorder _) redoSt ∧ FlushCanSucceed (fmReorder (RBlk C44.Persist.Blk)) ∧
    redoSt.clean redoInit ∧ redoSt.recover redoInit = some genesis ∧
    ∀ σ, (∃ d, SysReach tsysE (fmReorder _) redoSt redoInit genesis d σ) ↔ Quintessence.C412.E.Reachable σ :=
  persist_redo_instanceL

/-! ## Non-vacuity and the FA-7 / FS-16.4 vectors on L0E -/

namespace Cex

open Quintessence.C49.Cex (sV gTC l0c_admission_differs)
open Quintessence.C410.Cex (sS κs κs_admission)
open Quintessence.C411.Persist.Cex (tReg tKs tG)

theorem mcE : metaCommitRL L0E = metaCommitRL L0C := Quintessence.C412.WC.metaCommitRL_L0E

theorem tReg_resE : resultE tReg genesis = some sV :=
  resultL_mc_iff.2 (by rw [mcE]; exact l0c_admission_differs.2.1)
theorem tKs_resE : resultE tKs sV = some sS := resultL_mc_iff.2 (by rw [mcE]; exact κs_admission.1)

theorem tReg_admE : tsysE.Admissible tReg genesis := (tsysL_admissible_iff _ _).2 ⟨_, tReg_resE⟩
theorem tReg_applyE : tsysE.apply tReg genesis = sV := tsysL_apply_ok tReg_resE

/-- `tG` is admissible at `sV` in `tsys5` (L0 machine) and not in `tsysE`. -/
theorem tsysE_ne_tsys5 :
    Quintessence.C45.Persist.tsys5.Admissible tG sV ∧ ¬ tsysE.Admissible tG sV := by
  refine ⟨(Quintessence.C411.Persist.Cex.tsysC_ne_tsys5).1, ?_⟩
  intro h
  obtain ⟨σ', h'⟩ := (tsysL_admissible_iff _ _).1 h
  have := resultL_mc_iff.1 h'
  rw [mcE, show metaCommitRL L0C sV 1 [.base (.installGuard gTC (.lit SELF))] [8] = .install [0] from
    l0c_admission_differs.2.2.2] at this
  cases this

/-- **A cow/FM-R run of `tsysE` reaching `sS`** (F-023's state where `eval`-Inv-STATE fails). -/
theorem tsysE_run_sS : ∃ d, SysReach tsysE (fmReorder _) cowSt cowInit genesis d sS := by
  have a2 : tsysE.Admissible tKs sV := (tsysL_admissible_iff _ _).2 ⟨_, tKs_resE⟩
  obtain ⟨dev1, hx1⟩ := exec_exists (fmReorder_flush _)
    (cowSt.prog cowInit (tsysE.apply tReg genesis)) ⟨cowInit, []⟩
  have r1 := SysReach.commit (T := tsysE) (fm := fmReorder _) (M := cowSt) .init tReg_admE hx1
  rw [tReg_applyE] at r1
  obtain ⟨dev2, hx2⟩ := exec_exists (fmReorder_flush _)
    (cowSt.prog dev1.dur (tsysE.apply tKs sV)) ⟨dev1.dur, []⟩
  have r2 := SysReach.commit r1 a2 hx2
  rw [tsysL_apply_ok tKs_resE] at r2
  exact ⟨_, r2⟩

open Quintessence.C412.Cex (setupO o1 o2 o3 o4 κo o1_step o2_step o3_step uncorrected_cost_vetoes)

def tO1 : Tx := .mc 1 setupO [7, 9]
def tO2 : Tx := .mc 1 [.base (.grant 2 [.lit 7] .transition 8 0 true)] [10]
def tO3 : Tx := .mc 2 [.base (.installGuard κo (.lit 10))] [11]
/-- The honest `put(5)` of R10 O-1. -/
def tPut : Tx := .inv 1 9 [.int 5] [] Quintessence.C43.Cex.z0

theorem tO1_res : resultE tO1 genesis = some o1 := resultL_mc_iff.2 (by rw [mcE]; exact o1_step)
theorem tO2_res : resultE tO2 o1 = some o2 := resultL_mc_iff.2 (by rw [mcE]; exact o2_step)
theorem tO3_res : resultE tO3 o2 = some o3 := resultL_mc_iff.2 (by rw [mcE]; exact o3_step)
theorem tPut_res : resultE tPut o3 = some o4 := resultL_inv_iff.2 ⟨_, _, uncorrected_cost_vetoes.2.2.2⟩

/-- **The L0E and L0C transition systems differ on a state reachable on both**: at `o3` the
honest `put(5)` is admissible in `tsysE` and not in `tsysC` (the uncorrected cost vetoes it). -/
theorem tsysE_ne_tsysC :
    Quintessence.C412.E.Reachable o3 ∧ Quintessence.C410.Reachable o3 ∧
    tsysE.Admissible tPut o3 ∧ ¬ Quintessence.C411.Persist.tsysC.Admissible tPut o3 := by
  refine ⟨uncorrected_cost_vetoes.2.1, uncorrected_cost_vetoes.1,
    (tsysL_admissible_iff _ _).2 ⟨_, tPut_res⟩, ?_⟩
  intro h
  have h : (tsysL L0C).Admissible tPut o3 := h
  obtain ⟨σ', h'⟩ := (tsysL_admissible_iff _ _).1 h
  obtain ⟨Z, outs, hI⟩ := resultL_inv_iff.1 h'
  rw [uncorrected_cost_vetoes.2.2.1] at hI
  cases hI

/-- **A cow/FM-R run of `tsysE` that commits the invocation `tsysC` refuses** (ends at `o4`). -/
theorem tsysE_run_o4 : ∃ d, SysReach tsysE (fmReorder _) cowSt cowInit genesis d o4 := by
  have step : ∀ {d : Img (CBlk C44.Persist.Blk)} {σ σ' : St} {t : Tx},
      SysReach tsysE (fmReorder _) cowSt cowInit genesis d σ → resultE t σ = some σ' →
      ∃ d', SysReach tsysE (fmReorder _) cowSt cowInit genesis d' σ' := by
    intro d σ σ' t hr hres
    obtain ⟨dev, hx⟩ := exec_exists (fmReorder_flush _) (cowSt.prog d (tsysE.apply t σ)) ⟨d, []⟩
    have r := SysReach.commit hr ((tsysL_admissible_iff _ _).2 ⟨_, hres⟩) hx
    rw [tsysL_apply_ok hres] at r
    exact ⟨_, r⟩
  obtain ⟨_, r1⟩ := step (SysReach.init) tO1_res
  obtain ⟨_, r2⟩ := step r1 tO2_res
  obtain ⟨_, r3⟩ := step r2 tO3_res
  exact step r3 tPut_res

/-- `o4` is L0E-reachable (through `persist_safeE` on the run above). -/
theorem o4_reachableE : Quintessence.C412.E.Reachable o4 := by
  obtain ⟨d, h⟩ := tsysE_run_o4
  exact (persist_safeE cowSt_correct C44.Persist.cowInit_clean C44.Persist.cowInit_recover h).1

theorem sV_alloc : 7 ∈ sV.alloc := by decide

theorem genesis_not_after_sVE : ¬ Quintessence.C412.E.Steps sV genesis := by
  intro h
  have := stepsL_alloc_mono h 7 sV_alloc
  simp [genesis, genesisIds] at this

end Cex

open Cex in
/-- **FA-7 is necessary, on L0E** (C45 `Cex.rollback_loses_ack` on `tsysE`). -/
theorem rollback_loses_ackE {V : Type} {fm : FailureModel V} {M : Mechanism P2.St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ Quintessence.C49.Cex.sV) dev) :
    SysReach tsysE fm M d₀ genesis dev.dur Quintessence.C49.Cex.sV ∧
    M.recover dev.dur = some Quintessence.C49.Cex.sV ∧
    M.recover d₀ = some genesis ∧ ¬ Quintessence.C412.E.Steps Quintessence.C49.Cex.sV genesis := by
  have r1 : SysReach tsysE fm M d₀ genesis dev.dur Quintessence.C49.Cex.sV := by
    have := SysReach.commit (T := tsysE) (fm := fm) (M := M) .init tReg_admE (by rw [tReg_applyE]; exact hx)
    rwa [tReg_applyE] at this
  exact ⟨r1, (persist_safeE hC h0c h0r r1).2.1, h0r, genesis_not_after_sVE⟩

open Cex in
/-- **The FS-16.4 fifth bullet is necessary, on L0E** (C45 `Cex.background_loses_ack` on `tsysE`). -/
theorem background_loses_ackE {V : Type} {fm : FailureModel V} {M : Mechanism P2.St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ Quintessence.C49.Cex.sV) dev)
    {bg : Dev V} (hbg : Exec fm ⟨dev.dur, []⟩ (M.prog dev.dur genesis) bg) :
    SysReach tsysE fm M d₀ genesis dev.dur Quintessence.C49.Cex.sV ∧ M.clean bg.dur ∧
    M.recover bg.dur = some genesis ∧ ¬ Quintessence.C412.E.Steps Quintessence.C49.Cex.sV genesis := by
  obtain ⟨r1, h1, _, h3⟩ := rollback_loses_ackE hC h0c h0r hx
  obtain ⟨_, _, hcl⟩ := persist_safeE hC h0c h0r r1
  obtain ⟨_, h4, h5⟩ := hC.complete _ _ _ _ hcl h1 hbg
  exact ⟨r1, h4, h5, h3⟩

open Cex in
/-- Non-vacuity: copy-on-write under FM-R reaches the configuration `(dev, sV)` on `tsysE`. -/
theorem rollback_loses_ackE_instance :
    ∃ dev, Exec (fmReorder _) ⟨cowInit, []⟩ (cowSt.prog cowInit Quintessence.C49.Cex.sV) dev ∧
      SysReach tsysE (fmReorder _) cowSt cowInit genesis dev.dur Quintessence.C49.Cex.sV := by
  obtain ⟨dev, hx⟩ := exec_exists (fmReorder_flush _) (cowSt.prog cowInit Quintessence.C49.Cex.sV) ⟨cowInit, []⟩
  refine ⟨dev, hx, ?_⟩
  have := SysReach.commit (T := tsysE) (fm := fmReorder _) (M := cowSt) .init tReg_admE (by rw [tReg_applyE]; exact hx)
  rwa [tReg_applyE] at this

end Quintessence.C413.PersistE
