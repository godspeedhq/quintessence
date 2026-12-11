import Quintessence.C411.Setext
import Quintessence.C47.Block.Trace

/-!
# F-024, part 5: MC-T26 (a)–(h) on the corrected machine (`tsysC`)

Status: **Machine-checked.**

`C45.Persist.tsys5` is built on the Model-C4.5 (`L0`) result function. Here `tsysC` is the same
transition system with `L0C`'s result: `invoke L0C`, `metaCommitRL L0C`, `Valid := C410.Reachable`.
One `tsysC` transition is one corrected-machine step (`step_iff_txC`), and
`tsysC.Committed genesis σ ↔ C410.Reachable σ` (`committed_iff_reachableC`). The F-010 theorems
are generic in the transition system, so:

* (a) `persist_safeC`; (b) `persist_ack_durableC`; (c) `persist_no_reABAC`, `persist_minted_freshC`,
  `persist_no_resurrectionC`; (d) `persist_reachable_iffC`, `persist_backend_independentC`;
* (e) the mechanisms and their `Correct` proofs (`cowSt_correct`, `redoSt_correct`, `comap`) read no
  machine: verbatim; instances on `tsysC`: `persist_cow_instanceC`, `persist_redo_instanceC`;
* (f) `persist_crash_eventC`;
* (g) `tsysC_respects` (from `Dep.invoke_setext`, `meta_setextRC`), `persist_safe_eqC`,
  `persist_no_reABA_eqC`, `persist_crash_event_eqC`;
* (h) `serial_D2C`, `trace_sysReachC`; (h′) `serial_D2_eqC`;
* non-vacuity: `Cex.tsysC_run_sS` (a `cow`/FM-R run reaching F-023's `sS`, the state where the
  `eval` form of Inv-STATE fails), `Cex.tsysC_ne_tsys5` (one transaction admissible in `tsys5`
  and not in `tsysC`: the two transition systems differ).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C411.Persist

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
open Quintessence.C410 (Step Steps Reachable)

abbrev Tx := C44.Persist.Tx
abbrev mcC : St → Nat → List MetaOpR → List Nat → MRes Formula Query := Quintessence.C49.metaCommitRL L0C

/-! ## The transition system -/

def resultC : Tx → St → Option St
  | .inv p o args w zf, σ => match invoke L0C σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops M, σ => match mcC σ p ops M with
    | .ok σ' _ => some σ'
    | _ => none

def mintsOfC : Tx → St → List Nat
  | .inv p o args w zf, σ => match invoke L0C σ p o args w zf with
    | .ok _ Z _ => Z.map (fun e => e.2.2)
    | _ => []
  | .mc _ _ M, _ => M

/-- **`tsysC`**: C-4.5's `T44` over the corrected machine. -/
def tsysC : TSys where
  State := St
  Tx := Tx
  Valid := Reachable
  Admissible t σ := (resultC t σ).isSome = true
  apply t σ := (resultC t σ).getD σ

theorem tsysC_admissible_iff (t : Tx) (σ : St) : tsysC.Admissible t σ ↔ ∃ σ', resultC t σ = some σ' := by
  show (resultC t σ).isSome = true ↔ _
  cases resultC t σ <;> simp

theorem tsysC_apply_ok {t : Tx} {σ σ' : St} (h : resultC t σ = some σ') : tsysC.apply t σ = σ' := by
  show (resultC t σ).getD σ = σ'; rw [h]; rfl

theorem resultC_inv_iff {p o args w zf} {σ σ' : St} :
    resultC (.inv p o args w zf) σ = some σ' ↔ ∃ Z outs, invoke L0C σ p o args w zf = .ok σ' Z outs := by
  simp only [resultC]
  split <;> simp_all

theorem resultC_mc_iff {p ops M} {σ σ' : St} :
    resultC (.mc p ops M) σ = some σ' ↔ mcC σ p ops M = .ok σ' M := by
  simp only [resultC]
  constructor
  · intro h
    split at h
    · rename_i σ1 M1 hm
      cases h
      obtain ⟨_, _, _, rfl, _⟩ := Quintessence.C410.metaCommitR_ok hm
      exact hm
    · cases h
  · intro h; rw [h]

theorem step_iff_txC {σ σ' : St} : Step σ σ' ↔ ∃ t, tsysC.Admissible t σ ∧ tsysC.apply t σ = σ' := by
  constructor
  · intro h
    cases h with
    | inv p o args w zf Z outs h =>
      have hr : resultC (.inv p o args w zf) σ = some σ' := resultC_inv_iff.2 ⟨Z, outs, h⟩
      exact ⟨.inv p o args w zf, (tsysC_admissible_iff _ _).2 ⟨_, hr⟩, tsysC_apply_ok hr⟩
    | mc p ops M h =>
      have hr : resultC (.mc p ops M) σ = some σ' := resultC_mc_iff.2 h
      exact ⟨.mc p ops M, (tsysC_admissible_iff _ _).2 ⟨_, hr⟩, tsysC_apply_ok hr⟩
  · rintro ⟨t, ha, rfl⟩
    obtain ⟨σ1, hr⟩ := (tsysC_admissible_iff _ _).1 ha
    rw [tsysC_apply_ok hr]
    cases t with
    | inv p o args w zf =>
      obtain ⟨Z, outs, h⟩ := resultC_inv_iff.1 hr
      exact .inv p o args w zf Z outs h
    | mc p ops M => exact .mc p ops M (resultC_mc_iff.1 hr)

theorem chain_stepsC {σ σ' : tsysC.State} {ts : List tsysC.Tx} (h : tsysC.Chain σ ts σ') : Steps σ σ' := by
  induction h with
  | nil => exact .refl _
  | cons ha _ ih => exact Quintessence.C410.Steps.trans (.single (step_iff_txC.2 ⟨_, ha, rfl⟩)) ih

theorem steps_committedC {σ σ' : St} (h : Steps σ σ') : tsysC.Committed σ σ' := by
  induction h with
  | refl => exact TSys.committed_refl _
  | tail _ st ih =>
    obtain ⟨t, ha, rfl⟩ := step_iff_txC.1 st
    exact TSys.committed_step ih ha

theorem committed_iff_stepsC {σ σ' : St} : tsysC.Committed σ σ' ↔ Steps σ σ' :=
  ⟨fun ⟨_, h⟩ => chain_stepsC h, steps_committedC⟩

/-- `tsysC.Committed genesis σ ↔ Reachable σ` (corrected machine). -/
theorem committed_iff_reachableC (σ : St) : tsysC.Committed genesis σ ↔ Reachable σ := committed_iff_stepsC

theorem tsysC_preserves : tsysC.Preserves := by
  intro t s hv ha
  exact Quintessence.C410.Reachable.step hv (step_iff_txC.2 ⟨t, ha, rfl⟩)

theorem minted_once_metaC {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : mcC σ p ops M = .ok σ' M') : M'.Nodup ∧ ∀ z ∈ M', z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  obtain ⟨ops', hres, hmc, rfl, hadm⟩ := Quintessence.C410.metaCommitR_ok h
  obtain ⟨ws, hws, rfl, hM, _, _⟩ := metaCommit_ok hmc
  have hA := admissibleMR_iff.1 hadm
  refine ⟨hA.1.1, fun z hz => ⟨(hA.1.2 z hz).1, ?_⟩⟩
  rw [applyOps_alloc hws]
  first | exact List.mem_append_right _ hz | (rw [← hM]; exact List.mem_append_right _ hz)

theorem mints_freshC {t : Tx} {σ1 σ2 : St} (h : resultC t σ1 = some σ2) :
    ∀ z ∈ mintsOfC t σ1, z ∉ σ1.alloc ∧ z ∈ σ2.alloc := by
  cases t with
  | inv p o args w zf =>
    obtain ⟨Z, outs, hI⟩ := resultC_inv_iff.1 h
    intro z hz
    simp only [mintsOfC, hI] at hz
    exact (minted_once_invoke hI).2 z hz
  | mc p ops M =>
    intro z hz
    exact (minted_once_metaC (resultC_mc_iff.1 h)).2 z hz

/-! ## MC-T26 (a)–(d) on the corrected machine -/

section General
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(a)** on the corrected machine. -/
theorem persist_safeC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysC fm M d₀ genesis d σ) :
    Reachable σ ∧ M.recover d = some σ ∧ M.clean d := by
  obtain ⟨hcl, hr, hc⟩ := sys_safe hC h0c h0r h
  exact ⟨(committed_iff_reachableC σ).1 hc, hr, hcl⟩

/-- **MC-T26(b)** on the corrected machine. -/
theorem persist_ack_durableC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysC fm M d₀ genesis d σ)
    (h' : SysReach tsysC fm M d σ d' σ') : Steps σ σ' := by
  obtain ⟨_, hr, hcl⟩ := persist_safeC hC h0c h0r h
  exact committed_iff_stepsC.1 (sys_ack_durable hC hcl hr h')

/-- **MC-T26(c), external no-ABA**, corrected machine. -/
theorem persist_no_reABAC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysC fm M d₀ genesis d σ)
    (h' : SysReach tsysC fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  Quintessence.C410.never_reminted (persist_safeC hC h0c h0r h).1 (persist_ack_durableC hC h0c h0r h h')

/-- **MC-T26(c), minted fresh**, corrected machine. -/
theorem persist_minted_freshC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ σ1 σ2 σ' : St} (h : SysReach tsysC fm M d₀ genesis d σ)
    {t : Tx} (h1 : Steps σ σ1) (ht : resultC t σ1 = some σ2) (h2 : Steps σ2 σ') :
    ∀ z ∈ mintsOfC t σ1, z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  have hr := (persist_safeC hC h0c h0r h).1
  intro z hz
  obtain ⟨hz1, hz2⟩ := mints_freshC ht z hz
  refine ⟨fun hm => hz1 (Quintessence.C410.never_reminted hr h1 z hm), ?_⟩
  have hr2 : Reachable σ2 := Quintessence.C410.Reachable.step (Quintessence.C410.reachable_steps hr h1)
    (step_iff_txC.2 ⟨t, (tsysC_admissible_iff _ _).2 ⟨_, ht⟩, tsysC_apply_ok ht⟩)
  exact Quintessence.C410.never_reminted hr2 h2 z hz2

/-- **MC-T26(c), external no-resurrection**, corrected machine. -/
theorem persist_no_resurrectionC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysC fm M d₀ genesis d σ)
    (h' : SysReach tsysC fm M d σ d' σ') {i : Nat} (ha : i ∈ σ.alloc) (hg : i ∉ genesisIds)
    (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F :=
  Quintessence.C410.no_resurrection (persist_safeC hC h0c h0r h).1 (persist_ack_durableC hC h0c h0r h h') ha hg hl

/-- **MC-T26(d), completeness**, corrected machine. -/
theorem persist_reachable_iffC (hC : Correct fm M) (hs : FlushCanSucceed fm)
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis) (σ : St) :
    (∃ d, SysReach tsysC fm M d₀ genesis d σ) ↔ Reachable σ :=
  (reachable_iff_committed (T := tsysC) (M := M) hC hs h0c h0r σ).trans (committed_iff_reachableC σ)

/-- **MC-T26(f)** on the corrected machine. -/
theorem persist_crash_eventC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysC fm M d₀ genesis d σ) :
    (∀ t, tsysC.Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d (tsysC.apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (M.recover dev.dur = some σ ∨ M.recover dev.dur = some (tsysC.apply t σ)) ∧
      (M.ackAt d (tsysC.apply t σ) ≤ k → M.recover dev.dur = some (tsysC.apply t σ)) ∧
      ∀ r, M.recover dev.dur = some r → SysReach tsysC fm M d₀ genesis dev.dur r ∧ Reachable r) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ M.recover dev.dur = some σ ∧ SysReach tsysC fm M d₀ genesis dev.dur σ) := by
  obtain ⟨hi, hii⟩ := sys_crash_event hC h0c h0r h
  refine ⟨fun t ha k img e dev hcr hI hx => ?_, hii⟩
  obtain ⟨h1, h2, h3, h4⟩ := hi t ha k img e dev hcr hI hx
  exact ⟨h1, h2, h3, fun r hr => ⟨(h4 r hr).1, (persist_safeC hC h0c h0r (h4 r hr).1).1⟩⟩

/-- **MC-T26(h)** (`serial_D2`) on the corrected machine. -/
theorem serial_D2C (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsysC) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ M.clean d ∧ M.recover d = some σ ∧ Reachable σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, h1, h2, h3, h4⟩ := serial_D2 (T := tsysC) fm M d₀ genesis hC h0c h0r h
  exact ⟨σ, rest, he, h1, h2, committed_iff_reachableC σ |>.1 h3, h4⟩

/-- **Projection** (`trace_sysReach`) on the corrected machine. -/
theorem trace_sysReachC (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsysC) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach tsysC fm M d₀ genesis d σ ∧ M.clean d ∧
      M.recover d = some σ ∧ Reachable σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hs, h1, h2, h3, h4⟩ := Quintessence.C47.Block.trace_sysReach_full hC h0c h0r h
  exact ⟨σ, rest, he, hs, h1, h2, committed_iff_stepsC.1 h3, h4⟩

end General

/-- **MC-T26(d), backend independence**, corrected machine. -/
theorem persist_backend_independentC {V₁ V₂ : Type} {fm₁ : FailureModel V₁} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism St V₁} {M₂ : Mechanism St V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁) (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V₁} {d₂ : Img V₂} (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some genesis)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some genesis) (σ : St) :
    (∃ d, SysReach tsysC fm₁ M₁ d₁ genesis d σ) ↔ (∃ d, SysReach tsysC fm₂ M₂ d₂ genesis d σ) :=
  backend_independent (T := tsysC) (M₁ := M₁) (M₂ := M₂) h₁ hs₁ h₂ hs₂ c₁ r₁ c₂ r₂ σ

/-! ## MC-T26(e): the two mechanisms, on `tsysC` -/

open Quintessence.C44.Persist (cowSt redoSt cowInit redoInit cowSt_correct redoSt_correct fmReorder_flush)

theorem persist_cow_instanceC :
    Correct (fmReorder _) cowSt ∧ FlushCanSucceed (fmReorder (CBlk C44.Persist.Blk)) ∧
    cowSt.clean cowInit ∧ cowSt.recover cowInit = some genesis ∧
    ∀ σ, (∃ d, SysReach tsysC (fmReorder _) cowSt cowInit genesis d σ) ↔ Reachable σ :=
  ⟨cowSt_correct, fmReorder_flush _, C44.Persist.cowInit_clean, C44.Persist.cowInit_recover,
    persist_reachable_iffC cowSt_correct (fmReorder_flush _) C44.Persist.cowInit_clean C44.Persist.cowInit_recover⟩

theorem persist_redo_instanceC :
    Correct (fmReorder _) redoSt ∧ FlushCanSucceed (fmReorder (RBlk C44.Persist.Blk)) ∧
    redoSt.clean redoInit ∧ redoSt.recover redoInit = some genesis ∧
    ∀ σ, (∃ d, SysReach tsysC (fmReorder _) redoSt redoInit genesis d σ) ↔ Reachable σ :=
  ⟨redoSt_correct, fmReorder_flush _, C44.Persist.redoInit_clean, C44.Persist.redoInit_recover,
    persist_reachable_iffC redoSt_correct (fmReorder_flush _) C44.Persist.redoInit_clean C44.Persist.redoInit_recover⟩

/-! ## MC-T26(g): set states -/

theorem resultC_respects {t : Tx} {σ1 σ2 : St} (he : StEq σ1 σ2) :
    ((resultC t σ1).isSome = true ↔ (resultC t σ2).isSome = true) ∧
    ∀ a, resultC t σ1 = some a → ∃ b, resultC t σ2 = some b ∧ StEq a b := by
  cases t with
  | inv p o args w zf =>
    have hq := Dep.invoke_setext he.1 he.2 p o args w zf
    simp only [resultC]
    revert hq
    cases invoke L0C σ1 p o args w zf <;> cases invoke L0C σ2 p o args w zf <;>
      simp [ResEquiv] <;> intro h1 h2 _ _ <;> exact ⟨h1, h2⟩
  | mc p ops M =>
    have hq : MResEquiv (mcC σ1 p ops M) (mcC σ2 p ops M) := meta_setextRC he.1 he.2 p ops M
    simp only [resultC]
    revert hq
    cases mcC σ1 p ops M <;> cases mcC σ2 p ops M <;>
      simp [MResEquiv] <;> intro h1 h2 _ <;> exact ⟨h1, h2⟩

theorem tsysC_respects : Respects tsysC StEq := by
  intro t s s' he
  obtain ⟨h1, h2⟩ := resultC_respects (t := t) he
  have hadm : ∀ σ, tsysC.Admissible t σ ↔ (resultC t σ).isSome = true := fun _ => Iff.rfl
  refine ⟨(hadm s).trans (h1.trans (hadm s').symm), fun ha => ?_⟩
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.1 ((hadm s).1 ha)
  obtain ⟨b, hb, hab⟩ := h2 a ha'
  show StEq (tsysC.apply t s) (tsysC.apply t s')
  rw [tsysC_apply_ok ha', tsysC_apply_ok hb]; exact hab

theorem step_alloc_monoC {σ σ' : St} (h : Step σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  cases h with
  | inv p o args w zf Z outs h =>
    obtain ⟨_, _, _, hI⟩ := invoke_ok h
    intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx
  | mc p ops M h =>
    obtain ⟨ops', _, hmc, _, _⟩ := Quintessence.C410.metaCommitR_ok h
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok hmc
    intro x hx; rw [applyOps_alloc hws]; exact List.mem_append_left _ hx

theorem steps_alloc_monoC {σ σ' : St} (h : Steps σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ s ih => exact fun x hx => step_alloc_monoC s x (ih x hx)

section SetGeneral
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(g)(ii) `persist_safe_eq`** on the corrected machine. -/
theorem persist_safe_eqC (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysC fm M d₀ genesis d σ) :
    M.clean d ∧ RecE StEq M d σ ∧ ∃ σ₁, StEq σ σ₁ ∧ Reachable σ₁ := by
  obtain ⟨h1, h2, σ₁, he, hc⟩ := sys_safeE stEq_equiv tsysC_respects hC h0c
    ⟨genesis, h0r, stEq_equiv.refl _⟩ h
  exact ⟨h1, h2, σ₁, he, committed_iff_stepsC.1 hc⟩

/-- **MC-T26(g)(ii) `persist_no_reABA_eq`** on the corrected machine. -/
theorem persist_no_reABA_eqC (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsysC fm M d₀ genesis d σ)
    (h' : SysReach tsysC fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eqC hC h0c h0r h
  obtain ⟨_, _, σ₁, he, hc⟩ := sys_safeE stEq_equiv tsysC_respects hC hcl hrec h'
  intro x hx
  exact (he.2 x).2 (steps_alloc_monoC (committed_iff_stepsC.1 hc) x hx)

/-- **MC-T26(g)(ii) `persist_crash_event_eq`** on the corrected machine. -/
theorem persist_crash_event_eqC (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsysC fm M d₀ genesis d σ) :
    (∀ t, tsysC.Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d (tsysC.apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (RecE StEq M dev.dur σ ∨ RecE StEq M dev.dur (tsysC.apply t σ)) ∧
      (M.ackAt d (tsysC.apply t σ) ≤ k → RecE StEq M dev.dur (tsysC.apply t σ))) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ RecE StEq M dev.dur σ) := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eqC hC h0c h0r h
  refine ⟨fun t _ k img e dev hcr hi hx => crash_eventE hC hcl hrec hcr hi hx,
    fun k img e dev hcr hi hx => ?_⟩
  have h1 := hC.idle _ _ _ _ hcl hrec hcr
  obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h1) hx
  exact ⟨h2, h3⟩

/-- **MC-T26(h′) `serial_D2_eq`** on the corrected machine. -/
theorem serial_D2_eqC (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat}
    (h : Quintessence.C47.Block.TraceE (T := tsysC) StEq fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach tsysC fm M d₀ genesis d σ ∧ M.clean d ∧ RecE StEq M d σ ∧
      (∃ σ₁, StEq σ σ₁ ∧ Reachable σ₁) ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hcl, hrec, ⟨σ₁, hss, hc⟩, hle⟩ :=
    Quintessence.C47.Block.serial_D2E stEq_equiv tsysC_respects hC h0c ⟨genesis, h0r, stEq_equiv.refl _⟩ h
  obtain ⟨σ', rest', he', hs⟩ := Quintessence.C47.Block.traceE_sysReach h
  rw [he] at he'
  cases he'
  exact ⟨σ, rest, he, hs, hcl, hrec, ⟨σ₁, hss, committed_iff_stepsC.1 hc⟩, hle⟩

end SetGeneral

/-! ## Non-vacuity -/

namespace Cex

open Quintessence.C49.Cex (sV gTC l0c_admission_differs)
open Quintessence.C410.Cex (sS κs κs_admission)

def tReg : Tx := .mc 1 [.base (.register [[.ident]] .owner)] [7]
def tKs : Tx := .mc 1 [.base (.installGuard κs (.lit SELF))] [8]
def tG : Tx := .mc 1 [.base (.installGuard gTC (.lit SELF))] [8]

theorem tReg_res : resultC tReg genesis = some sV := resultC_mc_iff.2 l0c_admission_differs.2.1
theorem tKs_res : resultC tKs sV = some sS := resultC_mc_iff.2 κs_admission.1

/-- **The two transition systems differ**: `tG` is admissible at `sV` in `tsys5`, not in `tsysC`. -/
theorem tsysC_ne_tsys5 :
    Quintessence.C45.Persist.tsys5.Admissible tG sV ∧ ¬ tsysC.Admissible tG sV := by
  refine ⟨?_, ?_⟩
  · rw [Quintessence.C45.Persist.tsys5_admissible_iff]
    simp only [Quintessence.C45.Persist.result5, tG]
    rw [show Quintessence.C45.metaCommitR5 sV 1 [.base (.installGuard gTC (.lit SELF))] [8] =
        .ok ⟨sV.F ++ [.guard 8 1 SELF gTC], sV.alloc ++ [8]⟩ [8] from l0c_admission_differs.2.2.1]
    rfl
  · intro h
    obtain ⟨σ', h'⟩ := (tsysC_admissible_iff _ _).1 h
    have := resultC_mc_iff.1 h'
    rw [show mcC sV 1 [.base (.installGuard gTC (.lit SELF))] [8] = .install [0] from
      l0c_admission_differs.2.2.2] at this
    cases this

/-- **A cow/FM-R run of the corrected machine reaching `sS`** (F-023's state where the `eval`
form of Inv-STATE fails), so (a)–(h) are not vacuous on the states where the machines differ. -/
theorem tsysC_run_sS : ∃ d, SysReach tsysC (fmReorder _) cowSt cowInit genesis d sS := by
  have a1 : tsysC.Admissible tReg genesis := (tsysC_admissible_iff _ _).2 ⟨_, tReg_res⟩
  have a2 : tsysC.Admissible tKs sV := (tsysC_admissible_iff _ _).2 ⟨_, tKs_res⟩
  obtain ⟨dev1, hx1⟩ := exec_exists (fmReorder_flush _)
    (cowSt.prog cowInit (tsysC.apply tReg genesis)) ⟨cowInit, []⟩
  have r1 := SysReach.commit (T := tsysC) (fm := fmReorder _) (M := cowSt) .init a1 hx1
  rw [tsysC_apply_ok tReg_res] at r1
  obtain ⟨dev2, hx2⟩ := exec_exists (fmReorder_flush _)
    (cowSt.prog dev1.dur (tsysC.apply tKs sV)) ⟨dev1.dur, []⟩
  have r2 := SysReach.commit r1 a2 hx2
  rw [tsysC_apply_ok tKs_res] at r2
  exact ⟨_, r2⟩

end Cex

end Quintessence.C411.Persist
