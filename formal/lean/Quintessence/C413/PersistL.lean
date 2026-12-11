import Quintessence.C411.Persist
import Quintessence.C412.CoreInv
import Quintessence.C412.AccEMach

/-!
# F-026, part 1: MC-T26 (a)–(h′) **for every logic `L`** (`tsysL L`), hence on the L0E machine

Status: **Machine-checked.**

F-024's `C411.Persist.tsysC` is C-4.5's `T44` over `invoke L0C` / `metaCommitRL L0C`. Nothing in
its proofs reads `L0C` except through the step relation, `never_reminted`, `no_resurrection`,
the mint lemmas and (for (g)) set-extensionality of the two result functions. Here the
transition system is built for an **arbitrary** logic `L` over F-022's parameterised machine
(`C49.StepL L`, `ReachableL L`):

* `tsysL L`, `resultL`, `mintsOfL`; `step_iff_txL`, `committed_iff_stepsL`,
  `committed_iff_reachableL` (`(tsysL L).Committed genesis σ ↔ ReachableL L σ`), `tsysL_preserves`;
* (a) `persist_safeL`; (b) `persist_ack_durableL`; (c) `persist_no_reABAL`, `persist_minted_freshL`,
  `persist_no_resurrectionL`; (d) `persist_reachable_iffL`, `persist_backend_independentL`;
  (e) `persist_cow_instanceL`, `persist_redo_instanceL`; (f) `persist_crash_eventL`;
  (h) `serial_D2L`, `trace_sysReachL`;
* (g) and (h′) from a **set-extensionality hypothesis** on `L`'s two result functions
  (`SetextL L`): `tsysL_respects`, `persist_safe_eqL`, `persist_no_reABA_eqL`,
  `persist_crash_event_eqL`, `serial_D2_eqL`.

The L0E instance (`tsysE := tsysL L0E`) is `PersistE.lean`; `tsysL_L0C : tsysL L0C = tsysC` is `rfl`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C413.PersistL

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.Persistence
open Quintessence.C48
open Quintessence.C45.Persist (Respects StEq stEq_equiv CorrectEq RecE sys_safeE crash_eventE
  interrupted_preservesE sys_crash_event Trace serial_D2 CorrectE)
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL stepL_stepG stepsL_stepsG reachL_reachG)

abbrev Tx := C44.Persist.Tx

section Machine
variable (L : Logic Formula Query)

/-- The result function of `L`'s machine. -/
def resultL : Tx → St → Option St
  | .inv p o args w zf, σ => match invoke L σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops M, σ => match metaCommitRL L σ p ops M with
    | .ok σ' _ => some σ'
    | _ => none

def mintsOfL : Tx → St → List Nat
  | .inv p o args w zf, σ => match invoke L σ p o args w zf with
    | .ok _ Z _ => Z.map (fun e => e.2.2)
    | _ => []
  | .mc _ _ M, _ => M

/-- **`tsysL L`**: C-4.5's `T44` over `L`'s machine. -/
def tsysL : TSys where
  State := St
  Tx := Tx
  Valid := ReachableL L
  Admissible t σ := (resultL L t σ).isSome = true
  apply t σ := (resultL L t σ).getD σ

end Machine

/-- At `L0C` it **is** F-024's `tsysC` (definitionally). -/
theorem tsysL_L0C : tsysL L0C = Quintessence.C411.Persist.tsysC := rfl

section Generic
variable {L : Logic Formula Query}

/-- An `ok` of `metaCommitRL L` returns the batch's choice (any `L`). -/
theorem metaCommitRL_okL {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitRL L σ p ops M = .ok σ' M') :
    ∃ ops', resolveR ops M = .ok ops' ∧ metaCommit L σ p ops' = .ok σ' M' ∧ M' = M ∧
      admissibleMR σ ops M = true := by
  obtain ⟨ops', hres, h', hadm⟩ := Quintessence.C412.metaCommitRL_ok_meta h
  refine ⟨ops', hres, h', ?_, hadm⟩
  obtain ⟨ws, _, _, hM, _, _⟩ := Quintessence.C410.metaCommit_ok_shape h'
  rw [hM]; exact resolveGoR_mints ops [] 0 M ops' hres (admissibleMR_iff.1 hadm).2

theorem tsysL_admissible_iff (t : Tx) (σ : St) : (tsysL L).Admissible t σ ↔ ∃ σ', resultL L t σ = some σ' := by
  show (resultL L t σ).isSome = true ↔ _
  cases resultL L t σ <;> simp

theorem tsysL_apply_ok {t : Tx} {σ σ' : St} (h : resultL L t σ = some σ') : (tsysL L).apply t σ = σ' := by
  show (resultL L t σ).getD σ = σ'; rw [h]; rfl

theorem resultL_inv_iff {p o args w zf} {σ σ' : St} :
    resultL L (.inv p o args w zf) σ = some σ' ↔ ∃ Z outs, invoke L σ p o args w zf = .ok σ' Z outs := by
  simp only [resultL]
  split <;> simp_all

theorem resultL_mc_iff {p ops M} {σ σ' : St} :
    resultL L (.mc p ops M) σ = some σ' ↔ metaCommitRL L σ p ops M = .ok σ' M := by
  simp only [resultL]
  constructor
  · intro h
    split at h
    · rename_i σ1 M1 hm
      cases h
      obtain ⟨_, _, _, rfl, _⟩ := metaCommitRL_okL hm
      exact hm
    · cases h
  · intro h; rw [h]

theorem step_iff_txL {σ σ' : St} : StepL L σ σ' ↔ ∃ t, (tsysL L).Admissible t σ ∧ (tsysL L).apply t σ = σ' := by
  constructor
  · intro h
    cases h with
    | inv p o args w zf Z outs h =>
      have hr : resultL L (.inv p o args w zf) σ = some σ' := resultL_inv_iff.2 ⟨Z, outs, h⟩
      exact ⟨.inv p o args w zf, (tsysL_admissible_iff _ _).2 ⟨_, hr⟩, tsysL_apply_ok hr⟩
    | mc p ops M h =>
      have hr : resultL L (.mc p ops M) σ = some σ' := resultL_mc_iff.2 h
      exact ⟨.mc p ops M, (tsysL_admissible_iff _ _).2 ⟨_, hr⟩, tsysL_apply_ok hr⟩
  · rintro ⟨t, ha, rfl⟩
    obtain ⟨σ1, hr⟩ := (tsysL_admissible_iff _ _).1 ha
    rw [tsysL_apply_ok hr]
    cases t with
    | inv p o args w zf =>
      obtain ⟨Z, outs, h⟩ := resultL_inv_iff.1 hr
      exact .inv p o args w zf Z outs h
    | mc p ops M => exact .mc p ops M (resultL_mc_iff.1 hr)

theorem stepsL_trans {a b c : St} (h1 : StepsL L a b) (h2 : StepsL L b c) : StepsL L a c := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

theorem chain_stepsL {σ σ' : (tsysL L).State} {ts : List (tsysL L).Tx} (h : (tsysL L).Chain σ ts σ') :
    StepsL L σ σ' := by
  induction h with
  | nil => exact .refl _
  | cons ha _ ih => exact stepsL_trans (.tail (.refl _) (step_iff_txL.2 ⟨_, ha, rfl⟩)) ih

theorem steps_committedL {σ σ' : St} (h : StepsL L σ σ') : (tsysL L).Committed σ σ' := by
  induction h with
  | refl => exact TSys.committed_refl _
  | tail _ st ih =>
    obtain ⟨t, ha, rfl⟩ := step_iff_txL.1 st
    exact TSys.committed_step ih ha

theorem committed_iff_stepsL {σ σ' : St} : (tsysL L).Committed σ σ' ↔ StepsL L σ σ' :=
  ⟨fun ⟨_, h⟩ => chain_stepsL h, steps_committedL⟩

/-- `(tsysL L).Committed genesis σ ↔ ReachableL L σ`. -/
theorem committed_iff_reachableL (σ : St) : (tsysL L).Committed genesis σ ↔ ReachableL L σ :=
  committed_iff_stepsL

theorem tsysL_preserves : (tsysL L).Preserves := by
  intro t s hv ha
  exact StepsL.tail hv (step_iff_txL.2 ⟨t, ha, rfl⟩)

theorem never_remintedL {σ σ' : St} (hr : ReachableL L σ) (h : StepsL L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  Quintessence.C44.never_remintedG (reachL_reachG hr) (stepsL_stepsG h)

theorem minted_once_metaL {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitRL L σ p ops M = .ok σ' M') : M'.Nodup ∧ ∀ z ∈ M', z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  obtain ⟨ops', hres, hmc, rfl, hadm⟩ := metaCommitRL_okL h
  obtain ⟨ws, hws, rfl, hM, _, _⟩ := metaCommit_ok hmc
  have hA := admissibleMR_iff.1 hadm
  refine ⟨hA.1.1, fun z hz => ⟨(hA.1.2 z hz).1, ?_⟩⟩
  rw [applyOps_alloc hws]
  first | exact List.mem_append_right _ hz | (rw [← hM]; exact List.mem_append_right _ hz)

theorem mints_freshL {t : Tx} {σ1 σ2 : St} (h : resultL L t σ1 = some σ2) :
    ∀ z ∈ mintsOfL L t σ1, z ∉ σ1.alloc ∧ z ∈ σ2.alloc := by
  cases t with
  | inv p o args w zf =>
    obtain ⟨Z, outs, hI⟩ := resultL_inv_iff.1 h
    intro z hz
    simp only [mintsOfL, hI] at hz
    exact (minted_once_invoke hI).2 z hz
  | mc p ops M =>
    intro z hz
    exact (minted_once_metaL (resultL_mc_iff.1 h)).2 z hz

section Mech
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(a)**, every logic. -/
theorem persist_safeL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ) :
    ReachableL L σ ∧ M.recover d = some σ ∧ M.clean d := by
  obtain ⟨hcl, hr, hc⟩ := sys_safe hC h0c h0r h
  exact ⟨(committed_iff_reachableL σ).1 hc, hr, hcl⟩

/-- **MC-T26(b)**, every logic. -/
theorem persist_ack_durableL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ)
    (h' : SysReach (tsysL L) fm M d σ d' σ') : StepsL L σ σ' := by
  obtain ⟨_, hr, hcl⟩ := persist_safeL hC h0c h0r h
  exact committed_iff_stepsL.1 (sys_ack_durable hC hcl hr h')

/-- **MC-T26(c), external no-ABA**, every logic. -/
theorem persist_no_reABAL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ)
    (h' : SysReach (tsysL L) fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  never_remintedL (persist_safeL hC h0c h0r h).1 (persist_ack_durableL hC h0c h0r h h')

/-- **MC-T26(c), minted fresh**, every logic. -/
theorem persist_minted_freshL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ σ1 σ2 σ' : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ)
    {t : Tx} (h1 : StepsL L σ σ1) (ht : resultL L t σ1 = some σ2) (h2 : StepsL L σ2 σ') :
    ∀ z ∈ mintsOfL L t σ1, z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  have hr := (persist_safeL hC h0c h0r h).1
  intro z hz
  obtain ⟨hz1, hz2⟩ := mints_freshL ht z hz
  refine ⟨fun hm => hz1 (never_remintedL hr h1 z hm), ?_⟩
  have hr2 : ReachableL L σ2 := StepsL.tail (stepsL_trans hr h1)
    (step_iff_txL.2 ⟨t, (tsysL_admissible_iff _ _).2 ⟨_, ht⟩, tsysL_apply_ok ht⟩)
  exact never_remintedL hr2 h2 z hz2

/-- **MC-T26(c), external no-resurrection**, every logic (`live L`). -/
theorem persist_no_resurrectionL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ)
    (h' : SysReach (tsysL L) fm M d σ d' σ') {i : Nat} (ha : i ∈ σ.alloc) (hg : i ∉ genesisIds)
    (hl : i ∉ live L σ.F) : i ∉ live L σ'.F :=
  Quintessence.C44.no_resurrectionG (reachL_reachG (persist_safeL hC h0c h0r h).1)
    (stepsL_stepsG (persist_ack_durableL hC h0c h0r h h')) ha hg hl

/-- **MC-T26(d), completeness**, every logic. -/
theorem persist_reachable_iffL (hC : Correct fm M) (hs : FlushCanSucceed fm)
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis) (σ : St) :
    (∃ d, SysReach (tsysL L) fm M d₀ genesis d σ) ↔ ReachableL L σ :=
  (reachable_iff_committed (T := tsysL L) (M := M) hC hs h0c h0r σ).trans (committed_iff_reachableL σ)

/-- **MC-T26(f)**, every logic. -/
theorem persist_crash_eventL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ) :
    (∀ t, (tsysL L).Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d ((tsysL L).apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (M.recover dev.dur = some σ ∨ M.recover dev.dur = some ((tsysL L).apply t σ)) ∧
      (M.ackAt d ((tsysL L).apply t σ) ≤ k → M.recover dev.dur = some ((tsysL L).apply t σ)) ∧
      ∀ r, M.recover dev.dur = some r → SysReach (tsysL L) fm M d₀ genesis dev.dur r ∧ ReachableL L r) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ M.recover dev.dur = some σ ∧ SysReach (tsysL L) fm M d₀ genesis dev.dur σ) := by
  obtain ⟨hi, hii⟩ := sys_crash_event hC h0c h0r h
  refine ⟨fun t ha k img e dev hcr hI hx => ?_, hii⟩
  obtain ⟨h1, h2, h3, h4⟩ := hi t ha k img e dev hcr hI hx
  exact ⟨h1, h2, h3, fun r hr => ⟨(h4 r hr).1, (persist_safeL hC h0c h0r (h4 r hr).1).1⟩⟩

/-- **MC-T26(h)** (`serial_D2`), every logic. -/
theorem serial_D2L (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsysL L) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ M.clean d ∧ M.recover d = some σ ∧ ReachableL L σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, h1, h2, h3, h4⟩ := serial_D2 (T := tsysL L) fm M d₀ genesis hC h0c h0r h
  exact ⟨σ, rest, he, h1, h2, (committed_iff_reachableL σ).1 h3, h4⟩

/-- **Projection** (`trace_sysReach`), every logic. -/
theorem trace_sysReachL (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsysL L) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach (tsysL L) fm M d₀ genesis d σ ∧ M.clean d ∧
      M.recover d = some σ ∧ ReachableL L σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hs, h1, h2, h3, h4⟩ := Quintessence.C47.Block.trace_sysReach_full hC h0c h0r h
  exact ⟨σ, rest, he, hs, h1, h2, committed_iff_stepsL.1 h3, h4⟩

end Mech

/-- **MC-T26(d), backend independence**, every logic. -/
theorem persist_backend_independentL {V₁ V₂ : Type} {fm₁ : FailureModel V₁} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism St V₁} {M₂ : Mechanism St V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁) (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V₁} {d₂ : Img V₂} (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some genesis)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some genesis) (σ : St) :
    (∃ d, SysReach (tsysL L) fm₁ M₁ d₁ genesis d σ) ↔ (∃ d, SysReach (tsysL L) fm₂ M₂ d₂ genesis d σ) :=
  backend_independent (T := tsysL L) (M₁ := M₁) (M₂ := M₂) h₁ hs₁ h₂ hs₂ c₁ r₁ c₂ r₂ σ

open Quintessence.C44.Persist (cowSt redoSt cowInit redoInit cowSt_correct redoSt_correct fmReorder_flush)

/-- **MC-T26(e)**, copy-on-write, every logic. -/
theorem persist_cow_instanceL :
    Correct (fmReorder _) cowSt ∧ FlushCanSucceed (fmReorder (CBlk C44.Persist.Blk)) ∧
    cowSt.clean cowInit ∧ cowSt.recover cowInit = some genesis ∧
    ∀ σ, (∃ d, SysReach (tsysL L) (fmReorder _) cowSt cowInit genesis d σ) ↔ ReachableL L σ :=
  ⟨cowSt_correct, fmReorder_flush _, C44.Persist.cowInit_clean, C44.Persist.cowInit_recover,
    persist_reachable_iffL cowSt_correct (fmReorder_flush _) C44.Persist.cowInit_clean C44.Persist.cowInit_recover⟩

/-- **MC-T26(e)**, redo log, every logic. -/
theorem persist_redo_instanceL :
    Correct (fmReorder _) redoSt ∧ FlushCanSucceed (fmReorder (RBlk C44.Persist.Blk)) ∧
    redoSt.clean redoInit ∧ redoSt.recover redoInit = some genesis ∧
    ∀ σ, (∃ d, SysReach (tsysL L) (fmReorder _) redoSt redoInit genesis d σ) ↔ ReachableL L σ :=
  ⟨redoSt_correct, fmReorder_flush _, C44.Persist.redoInit_clean, C44.Persist.redoInit_recover,
    persist_reachable_iffL redoSt_correct (fmReorder_flush _) C44.Persist.redoInit_clean C44.Persist.redoInit_recover⟩

/-! ## MC-T26(g), (h′): set states, from set-extensionality of `L`'s result functions -/

/-- `L`'s two result functions are set-extensional (MC-T2b(b′)). -/
def SetextL (L : Logic Formula Query) : Prop :=
  (∀ {σ1 σ2 : St}, SetEq σ1.F σ2.F → SetEq σ1.alloc σ2.alloc → ∀ p o args w zf,
    ResEquiv (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf)) ∧
  (∀ {σ1 σ2 : St}, SetEq σ1.F σ2.F → SetEq σ1.alloc σ2.alloc → ∀ p ops M,
    MResEquiv (metaCommitRL L σ1 p ops M) (metaCommitRL L σ2 p ops M))

theorem resultL_respects (hS : SetextL L) {t : Tx} {σ1 σ2 : St} (he : StEq σ1 σ2) :
    ((resultL L t σ1).isSome = true ↔ (resultL L t σ2).isSome = true) ∧
    ∀ a, resultL L t σ1 = some a → ∃ b, resultL L t σ2 = some b ∧ StEq a b := by
  cases t with
  | inv p o args w zf =>
    have hq := hS.1 he.1 he.2 p o args w zf
    simp only [resultL]
    revert hq
    cases invoke L σ1 p o args w zf <;> cases invoke L σ2 p o args w zf <;>
      simp [ResEquiv] <;> intro h1 h2 _ _ <;> exact ⟨h1, h2⟩
  | mc p ops M =>
    have hq := hS.2 he.1 he.2 p ops M
    simp only [resultL]
    revert hq
    cases metaCommitRL L σ1 p ops M <;> cases metaCommitRL L σ2 p ops M <;>
      simp [MResEquiv] <;> intro h1 h2 _ <;> exact ⟨h1, h2⟩

theorem tsysL_respects (hS : SetextL L) : Respects (tsysL L) StEq := by
  intro t s s' he
  obtain ⟨h1, h2⟩ := resultL_respects hS (t := t) he
  have hadm : ∀ σ, (tsysL L).Admissible t σ ↔ (resultL L t σ).isSome = true := fun _ => Iff.rfl
  refine ⟨(hadm s).trans (h1.trans (hadm s').symm), fun ha => ?_⟩
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.1 ((hadm s).1 ha)
  obtain ⟨b, hb, hab⟩ := h2 a ha'
  show StEq ((tsysL L).apply t s) ((tsysL L).apply t s')
  rw [tsysL_apply_ok ha', tsysL_apply_ok hb]; exact hab

/-- Alloc grows along every step of `L`'s machine, from **any** state. -/
theorem stepL_alloc_mono {σ σ' : St} (h : StepL L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  cases h with
  | inv p o args w zf Z outs h =>
    obtain ⟨_, _, _, hI⟩ := invoke_ok h
    intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx
  | mc p ops M h =>
    obtain ⟨ops', _, hmc, _, _⟩ := metaCommitRL_okL h
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok hmc
    intro x hx; rw [applyOps_alloc hws]; exact List.mem_append_left _ hx

theorem stepsL_alloc_mono {σ σ' : St} (h : StepsL L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ s ih => exact fun x hx => stepL_alloc_mono s x (ih x hx)

section SetGeneral
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(g)(ii) `persist_safe_eq`**, every set-extensional logic. -/
theorem persist_safe_eqL (hS : SetextL L) (hC : CorrectEq fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ) :
    M.clean d ∧ RecE StEq M d σ ∧ ∃ σ₁, StEq σ σ₁ ∧ ReachableL L σ₁ := by
  obtain ⟨h1, h2, σ₁, he, hc⟩ := sys_safeE stEq_equiv (tsysL_respects hS) hC h0c
    ⟨genesis, h0r, stEq_equiv.refl _⟩ h
  exact ⟨h1, h2, σ₁, he, committed_iff_stepsL.1 hc⟩

/-- **MC-T26(g)(ii) `persist_no_reABA_eq`**, every set-extensional logic. -/
theorem persist_no_reABA_eqL (hS : SetextL L) (hC : CorrectEq fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ)
    (h' : SysReach (tsysL L) fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eqL hS hC h0c h0r h
  obtain ⟨_, _, σ₁, he, hc⟩ := sys_safeE stEq_equiv (tsysL_respects hS) hC hcl hrec h'
  intro x hx
  exact (he.2 x).2 (stepsL_alloc_mono (committed_iff_stepsL.1 hc) x hx)

/-- **MC-T26(g)(ii) `persist_crash_event_eq`**, every set-extensional logic. -/
theorem persist_crash_event_eqL (hS : SetextL L) (hC : CorrectEq fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach (tsysL L) fm M d₀ genesis d σ) :
    (∀ t, (tsysL L).Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d ((tsysL L).apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (RecE StEq M dev.dur σ ∨ RecE StEq M dev.dur ((tsysL L).apply t σ)) ∧
      (M.ackAt d ((tsysL L).apply t σ) ≤ k → RecE StEq M dev.dur ((tsysL L).apply t σ))) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ RecE StEq M dev.dur σ) := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eqL hS hC h0c h0r h
  refine ⟨fun t _ k img e dev hcr hi hx => crash_eventE hC hcl hrec hcr hi hx,
    fun k img e dev hcr hi hx => ?_⟩
  have h1 := hC.idle _ _ _ _ hcl hrec hcr
  obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h1) hx
  exact ⟨h2, h3⟩

/-- **MC-T26(h′) `serial_D2_eq`**, every set-extensional logic. -/
theorem serial_D2_eqL (hS : SetextL L) (hC : CorrectEq fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat}
    (h : Quintessence.C47.Block.TraceE (T := tsysL L) StEq fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach (tsysL L) fm M d₀ genesis d σ ∧ M.clean d ∧ RecE StEq M d σ ∧
      (∃ σ₁, StEq σ σ₁ ∧ ReachableL L σ₁) ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hcl, hrec, ⟨σ₁, hss, hc⟩, hle⟩ :=
    Quintessence.C47.Block.serial_D2E stEq_equiv (tsysL_respects hS) hC h0c ⟨genesis, h0r, stEq_equiv.refl _⟩ h
  obtain ⟨σ', rest', he', hs⟩ := Quintessence.C47.Block.traceE_sysReach h
  rw [he] at he'
  cases he'
  exact ⟨σ, rest, he, hs, hcl, hrec, ⟨σ₁, hss, committed_iff_stepsL.1 hc⟩, hle⟩

end SetGeneral

end Generic

end Quintessence.C413.PersistL
